package omega

import (
	"slices"
	"sync"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

// The degree-2 products of the context — the step Lean's `nlinarith` adds to
// `linarith`. Every inequality the refutation holds, the negated goal
// included, is a nonnegative DIFFERENCE (`l ≤ r` is `&0 ≤ r − l`, `l < r` is
// `&0 < r − l`), and the product of two nonnegative quantities is
// nonnegative (LessEqMul; MulPos when both are strict). An equation is no
// factor: it is read at the cofactors the monomials in sight give it
// (equationMultiples) — `l·k = r·k` where a monomial of the equation times
// k is a monomial of the context or of a product, in either of the two
// readings a square over a difference has (the one unknown and its
// expansion, subneg.go) — which is what a product with an equation comes
// to, one monomial of the other factor at a time.
// The products and the multiples are injected as hypotheses for a single
// linear run and cut back afterwards (enrichAndCut), so the result rests on
// the context's own hypotheses. The hypothesis-side signed normalizer reads
// a product (the FOIL over `P + (−N)`), so a product of differences and an
// equation times a cofactor are the polynomial rows the linear layer
// combines: `x·y = &1 ∧ &0 < x ⊢ &0 < y` closes from `(&0 − y)·x ≥ 0`, the
// negated goal's difference times the sign of x, beside the equation;
// `a ≤ b ∧ c ≤ d ⊢ a·d + b·c ≤ a·c + b·d` from `(b − a)·(d − c) ≥ 0`;
// `a + b = c ∧ &0 ≤ e ∧ c·e ≤ &1 ⊢ a·e + b·e ≤ &1` from the equation
// times e.
//
// The sign rows (real_sign_rows.go) are the special case of this where the
// factors are the context's own sign facts and the product is a monomial; the
// products pass reaches a product of two arbitrary linear differences, so it
// runs last in the decide chain, only once every cheaper handler has
// declined, and only where some constraint carries a product monomial — a
// context with nothing nonlinear in it gains nothing from a quadratic row.
//
// It runs in two halves. The model is untrusted: every product row and
// every multiple is read as a linear form with no proof (productsModel),
// beside the context's rows, and a simplex decides whether they refute
// (lp_refute.go) — complete at any number of rows, so every inequality of
// the context is a factor, every equation is read at every cofactor in
// sight, and none is left out for its place in the context. The model's
// refutation names the rows it combines, a handful where the rows are
// hundreds, and those are the ones proved: a product is a FOIL of its own
// and a sign row for every monomial it brings, a multiple a congruence, and
// the linear layer replays the refutation over the context beside them. The
// arith step asks a wide context hundreds of questions that decline, and
// each of those costs one model run and no proof (the engine's
// TestInspect_ArithProbeOnWideRealContext is such a context).
// A strict difference meets a non-strict one through the weakening
// `l < r ⊢ l ≤ r` (realWeakenLt), which reads neither side.
//
// What stays out: products of three or more facts, products with a
// variable that no fact bounds (`a ≤ b ⊢ a·c ≤ b·c` needs the sign of c) —
// the Positivstellensatz degree is two and the multipliers are the facts —
// and an equation at a cofactor that brings no monomial in sight, so two
// equations that meet only at a monomial neither the context nor a product
// holds. A context whose pairs are more than productPairBound, or whose
// multiples are more than productMultipleBound, is not multiplied at all.

// productPairBound bounds the pairs of differences the products pass
// multiplies, and productMultipleBound the equations at cofactors it reads.
// Past either the pass declines the question whole: which rows to leave
// out is not a thing the order of the context decides.
const (
	productPairBound     = 600
	productMultipleBound = 4096
)

// productDifferences is the base differences of the products pass, in the
// order of cs: the inequalities reads admits, each by its place in cs.
func productDifferences(cs []LinConstraint, reads func(LinConstraint) bool) []int {
	var out []int
	for i, c := range cs {
		if (c.Op == opLE || c.Op == opLT) && reads(c) {
			out = append(out, i)
		}
	}
	return out
}

// productPairs is the pairs of differences the pass multiplies, the first
// of a pair not after the second in differences: every pair of them, each
// with itself included. ok=false where the pairs are more than
// productPairBound.
func productPairs(differences []int) (pairs []productPair, ok bool) {
	for i, a := range differences {
		for _, b := range differences[i:] {
			if len(pairs) == productPairBound {
				return nil, false
			}
			pairs = append(pairs, productPair{a: a, b: b})
		}
	}
	return pairs, true
}

// realReadsConstraint reports a constraint whose two sides have linear
// forms: one the products pass reads a difference off.
func realReadsConstraint(c LinConstraint) bool {
	return realDomain.isLinear(c.Lhs) && realDomain.isLinear(c.Rhs)
}

// A productRow is a row of the model as it is multiplied out: `l ⋈ r` over
// the monomial basis, for the product of two differences (strict when both
// are) or for an equation times a cofactor. ok=false where the domain
// declines the product.
type productRow struct {
	l, r   linForm
	strict bool
	ok     bool
}

// constraintKey names a comparison by its two sides, up to α, and its
// relation.
type constraintKey struct {
	lhs, rhs core.TermKey
	op       relOp
}

// multipleKey names an equation at a cofactor.
type multipleKey struct {
	equation constraintKey
	cofactor core.TermKey
}

// productsMemo holds the rows of the products model of one arith step. The
// step asks the products pass hundreds of questions over one context, the
// negated goal the only difference from one to the next, so nearly every
// product and every multiple of one question is one of the question
// before: multiplied out once, it is read from here after. A row is
// proof-free and depends on the two differences, or on the equation and
// the cofactor, alone. Released with the step's other memos
// (ReleaseStepMemos), each table emptied at productRowMemoCap entries.
type productsMemo struct {
	products  rowMemo[[2]constraintKey]
	multiples rowMemo[multipleKey]
}

// productRowMemoCap bounds a table of a productsMemo.
const productRowMemoCap = 1 << 16

var realProductsMemo, intProductsMemo productsMemo

func (m *productsMemo) reset() {
	m.products.reset()
	m.multiples.reset()
}

// rowMemo is one table of a productsMemo: the rows by their names.
type rowMemo[K comparable] struct {
	mu      sync.Mutex
	entries map[K]productRow
}

func (m *rowMemo[K]) reset() {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.entries = nil
}

func (m *rowMemo[K]) lookup(k K) (productRow, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	row, ok := m.entries[k]
	return row, ok
}

func (m *rowMemo[K]) store(k K, row productRow) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if len(m.entries) >= productRowMemoCap {
		m.entries = nil
	}
	if m.entries == nil {
		m.entries = make(map[K]productRow)
	}
	m.entries[k] = row
}

// productsModel is the untrusted half of the products pass, over either
// carrier, with NO proof: the context's rows; the product row of each pair
// as a linear constraint over the monomial basis (`Rᵢ·Lⱼ + Lᵢ·Rⱼ ⋈ Rᵢ·Rⱼ +
// Lᵢ·Lⱼ` for the differences Rᵢ − Lᵢ and Rⱼ − Lⱼ, strict when both are);
// the sign rows of the monomials of those rows (signRowsAt, from the signs
// the context states), among them the expansion of a square that the
// linear reader keeps as one unknown; and every equation of the context at
// the cofactors the monomials of all those rows give it
// (equationMultiples), `L·k = R·k` — read for a ℚ-Farkas refutation by the
// simplex (lpRefute). An expansion is the second reading of a monomial the
// context or a product holds, so the monomials it spells are in sight as
// the first reading's are: under `f = h` the square `(f − h)·(f − h)` is
// the unknown `(f − h)^2` and, by its expansion, `f·f − 2·f·h + h·h`,
// where the equation has its cofactors. A monomial an equation's multiple
// brings is in sight of no reading: it has no sign row, no equation is
// read at it, and it cancels against another multiple or not at all.
// products and multiples are the rows the refutation combines, each by its
// name: the ones the proving half proves. The rows are built
// on one atom table straight from the linear forms — none is spelled as a
// term and read back — and a row is multiplied out once for the step
// (memo). refutable=false also where the multiples are more than
// productMultipleBound.
func (d *Domain) productsModel(cs []LinConstraint, pairs []productPair, memo *productsMemo,
	signRowsAt func(facts []LinConstraint, atoms []Term) []LinConstraint) (products []productPair, multiples []equationMultiple, refutable bool) {
	tbl := &atomTable{}
	var rows []lpRow
	// An equation is one row, combined at either sign.
	add := func(c LinConstraint) bool {
		lf, ok1 := d.linOf(c.Lhs)
		rf, ok2 := d.linOf(c.Rhs)
		if !ok1 || !ok2 || (c.Op != opLE && c.Op != opLT && c.Op != opEQ) {
			return false
		}
		r := sparseDifference(tbl, lf, rf)
		r.strict, r.free = c.Op == opLT, c.Op == opEQ
		rows = append(rows, r)
		return true
	}
	for _, c := range cs {
		if !add(c) {
			return nil, nil, false
		}
	}
	type difference struct {
		l, r linForm
		ok   bool
		key  constraintKey
	}
	read := map[int]difference{}
	sidesOf := func(i int) difference {
		if diff, seen := read[i]; seen {
			return diff
		}
		c := cs[i]
		lf, ok1 := d.linOf(c.Lhs)
		rf, ok2 := d.linOf(c.Rhs)
		diff := difference{l: lf, r: rf, ok: ok1 && ok2,
			key: constraintKey{lhs: c.Lhs.AlphaKey(), rhs: c.Rhs.AlphaKey(), op: c.Op}}
		read[i] = diff
		return diff
	}
	// The product rows follow the context's, one row each.
	firstProduct := len(rows)
	var namedProducts []productPair
	for _, pair := range pairs {
		a, b := sidesOf(pair.a), sidesOf(pair.b)
		if !a.ok || !b.ok {
			continue
		}
		key := [2]constraintKey{a.key, b.key}
		product, held := memo.products.lookup(key)
		if !held {
			rl, ok1 := d.polyMul(a.r, b.l)
			lr, ok2 := d.polyMul(a.l, b.r)
			rr, ok3 := d.polyMul(a.r, b.r)
			ll, ok4 := d.polyMul(a.l, b.l)
			if ok1 && ok2 && ok3 && ok4 {
				product = productRow{l: linAdd(rl, lr), r: linAdd(rr, ll), strict: a.key.op == opLT && b.key.op == opLT, ok: true}
			}
			memo.products.store(key, product)
		}
		if !product.ok {
			continue
		}
		r := sparseDifference(tbl, product.l, product.r)
		r.strict = product.strict
		rows = append(rows, r)
		namedProducts = append(namedProducts, pair)
	}
	// The signs are read of the context's and the products' monomials. A
	// sign row that is an expansion spells the monomials of a second
	// reading of one of them, and the equations are read at the cofactors
	// that every monomial so far gives them.
	for _, c := range signRowsAt(cs, slices.Clone(tbl.atoms)) {
		if !add(c) {
			return nil, nil, false
		}
	}
	firstMultiple := len(rows)
	at, ok := d.equationMultiples(cs, slices.Clone(tbl.atoms), productMultipleBound)
	if !ok {
		return nil, nil, false
	}
	var namedMultiples []equationMultiple
	for _, m := range at {
		eq := sidesOf(m.constraint)
		key := multipleKey{equation: eq.key, cofactor: m.cofactor.AlphaKey()}
		multiple, held := memo.multiples.lookup(key)
		if !held {
			if kf, ok := d.linOf(m.cofactor); ok {
				l, ok1 := d.polyMul(eq.l, kf)
				r, ok2 := d.polyMul(eq.r, kf)
				if ok1 && ok2 {
					multiple = productRow{l: l, r: r, ok: true}
				}
			}
			memo.multiples.store(key, multiple)
		}
		if !multiple.ok {
			continue
		}
		r := sparseDifference(tbl, multiple.l, multiple.r)
		r.free = true
		rows = append(rows, r)
		namedMultiples = append(namedMultiples, m)
	}
	if len(namedProducts)+len(namedMultiples) == 0 {
		return nil, nil, false
	}
	lambda, ok := lpRefute(rows)
	if !ok {
		return nil, nil, false
	}
	for k, pair := range namedProducts {
		if lambda[firstProduct+k].sign() > 0 {
			products = append(products, pair)
		}
	}
	for k, m := range namedMultiples {
		if !lambda[firstMultiple+k].isZero() {
			multiples = append(multiples, m)
		}
	}
	return products, multiples, true
}

// realNonnegFact is `{…} ⊢ &0 ⋈ d` for a linear difference d, strict for `<`.
// weak is the non-strict reading of a strict fact, derived once on demand.
type realNonnegFact struct {
	d      Term
	proof  *prop.PropWrapper
	strict bool
	weak   *prop.PropWrapper
}

// realProveProducts decides `{hs} ⊢ goal` with the pairwise products of the
// context's differences added to the refutation. `>`/`≥` go through the
// swapped comparison and `=` through antisymmetry, as realProveWith.
func realProveProducts(hs []Term, goal Term) (*prop.PropWrapper, bool) {
	if a, b, ok := realDomain.matchGt(goal); ok {
		inner, iok := realProveProducts(hs, realLtT(b, a))
		if !iok {
			return nil, false
		}
		return realGtBridge(a, b).EqSym().EqMP(inner), true
	}
	if a, b, ok := realDomain.matchGe(goal); ok {
		inner, iok := realProveProducts(hs, realLeT(b, a))
		if !iok {
			return nil, false
		}
		return realGeBridge(a, b).EqSym().EqMP(inner), true
	}
	if a, b, ok := ext.MatchesEQ(goal); ok && realDomain.isElem(a) {
		if !realDomain.isLinear(a) || !realDomain.isLinear(b) {
			return nil, false
		}
		g1, ok1 := realProveProducts(hs, realLeT(a, b))
		if !ok1 {
			return nil, false
		}
		g2, ok2 := realProveProducts(hs, realLeT(b, a))
		if !ok2 {
			return nil, false
		}
		return mp(mp(realLessEqAntisym(a, b), g1), g2), true
	}
	_, nTerm, finish, ok := realNegateGoal(goal)
	if !ok {
		return nil, false
	}
	// The comparisons that hold a divisor of known sign are hypotheses a
	// second time, multiplied through by it (real_clear.go): a cleared
	// comparison is a row here and a factor of a product like any other.
	cleared := realClear(hs, nTerm)
	all := append(slices.Concat(hs, cleared.terms), nTerm)
	cs := realDomain.hypConstraints(slices.Values(all))
	if !realHasProductContent(cs) {
		return nil, false
	}
	// The untrusted model first: the products and the equations' multiples
	// as linear forms, no proof, beside the context's rows — a refutation
	// found there is the only reason to prove one of them and replay.
	pairs, ok := productPairs(productDifferences(cs, realReadsConstraint))
	if !ok {
		return nil, false
	}
	products, multiples, refutable := realProductsModel(cs, pairs)
	if !refutable {
		return nil, false
	}
	// The rows the model's refutation combines, and no other. A model that
	// combines none of them refutes from the context's rows beside the
	// negated goal, which is read here as a hypothesis is.
	facts := realProductFacts(cs, products)
	if len(facts) != len(products) {
		return nil, false
	}
	facts = append(facts, realRing.multipleFacts(cs, multiples)...)
	R, ok := realRefuteWithProducts(all, facts)
	if !ok {
		return nil, false
	}
	if R, ok = cleared.cut(R); !ok {
		return nil, false
	}
	return finish(R.NegHyp(nTerm)), true // R: {hs', nTerm} ⊢ ⊥
}

// realRefuteWithProducts is `{…} ⊢ ⊥` from the context all with the facts —
// products and equations at cofactors — added for one linear run and cut
// back (enrichAndCut): the result rests on hypotheses of all.
func realRefuteWithProducts(all []Term, facts []*prop.PropWrapper) (*prop.PropWrapper, bool) {
	return enrichAndCut(func(enriched []Term) (*prop.PropWrapper, bool) {
		return RealLinRefuteProof(realDomain.hypConstraints(slices.Values(enriched)))
	}, all, facts)
}

// realHasProductContent reports whether some constraint side carries a
// product monomial — the only contexts where a quadratic row can matter.
func realHasProductContent(cs []LinConstraint) bool {
	for _, c := range cs {
		if !realDomain.genuinelyLinear(c.Lhs) || !realDomain.genuinelyLinear(c.Rhs) {
			return true
		}
	}
	return false
}

// productPair names a product by its two base differences, each the place
// of its inequality in the constraint set, in the order the pass
// multiplies them.
type productPair struct{ a, b int }

// realProductFacts proves the products of pairs, in their order: `{…} ⊢ &0
// ≤ dᵢ·dⱼ` (LessEqMul), strict when both differences are strict (MulPos).
// A pair with a difference that has no fact is left out.
func realProductFacts(cs []LinConstraint, pairs []productPair) []*prop.PropWrapper {
	base := map[int]*realNonnegFact{}
	difference := func(i int) *realNonnegFact {
		if f, ok := base[i]; ok {
			return f
		}
		c := cs[i]
		w := realCanonAssume(c.Lhs, c.Rhs, c.Op, c.Hyp, c.HypProof) // {…} ⊢ Lhs ⋈ Rhs
		fact, ok := realDiffFact(c.Lhs, c.Rhs, w, c.Op == opLT)
		if !ok {
			base[i] = nil
			return nil
		}
		base[i] = &fact
		return &fact
	}
	var facts []*prop.PropWrapper
	for _, pair := range pairs {
		fi, fj := difference(pair.a), difference(pair.b)
		if fi == nil || fj == nil {
			continue
		}
		strict := fi.strict && fj.strict
		relT, thm := realLeT, realLessEqMulThm()
		pi, pj := fi.proof, fj.proof
		if strict {
			relT, thm = realLtT, realMulPosThm()
		} else {
			pi, pj = fi.weakened(), fj.weakened()
		}
		imp := realImplyLeaf(thm, []Term{fi.d, fj.d},
			imply(relT(realLit(0), fi.d), imply(relT(realLit(0), fj.d), relT(realLit(0), realStarT(fi.d, fj.d)))))
		facts = append(facts, mp(mp(imp, pi), pj)) // {…} ⊢ &0 ⋈ dᵢ·dⱼ
	}
	return facts
}

// weakened is the fact's non-strict reading `{…} ⊢ &0 ≤ d`: itself when the
// fact is non-strict, else the weakening of `{…} ⊢ &0 < d`, derived once.
func (f *realNonnegFact) weakened() *prop.PropWrapper {
	if !f.strict {
		return f.proof
	}
	if f.weak == nil {
		f.weak = realWeakenLt(realLit(0), f.d, f.proof)
	}
	return f.weak
}

// realWeakenLt turns `Γ ⊢ l < r` into `Γ ⊢ l ≤ r`. The linear prover answers
// `a < b ⊢ a ≤ b` over two variables and the answer is instantiated at l and
// r, so the sides are read by no normalizer: a difference `y − x`, which the
// linear prover does not take as a goal side, weakens as an atom does.
func realWeakenLt(l, r Term, w *prop.PropWrapper) *prop.PropWrapper {
	a, b := ext.Var("a", dsl.RealType), ext.Var("b", dsl.RealType)
	lin, ok := RealLinProve(slices.Values([]Term{realLtT(a, b)}), realLeT(a, b))
	if !ok {
		panic("omega: the real linear prover declined a < b ⊢ a ≤ b")
	}
	at := lin.TermInst(core.MakeTermSubst(a.AssertVar(), l), core.MakeTermSubst(b.AssertVar(), r)) // {l < r} ⊢ l ≤ r
	return prop.WrapProp(w.MaybeDeriveTrans(at))
}

// realDiffFact turns `{…} ⊢ L ⋈ R` into the nonnegative difference `{…} ⊢ &0
// ⋈ R − L` — through LessEqSubAddLeft / LessThanSubAddLeft at `(&0 ⋈ R − L) ⇔
// (&0 + L ⋈ R)` and the ring identity `&0 + L = L`. A fact that already
// states a sign (`&0 ⋈ R`) is its own difference.
func realDiffFact(L, R Term, w *prop.PropWrapper, strict bool) (realNonnegFact, bool) {
	if isRealZero(L) {
		return realNonnegFact{d: R, proof: w, strict: strict}, true
	}
	zl, ok := RealRingProveFull(realPlusT(realLit(0), L), L) // ⊢ &0 + L = L
	if !ok {
		return realNonnegFact{}, false
	}
	rel, ladd := realLe, realLessEqSubAddLeft
	if strict {
		rel, ladd = realLt, realLessThanSubAddLeft
	}
	cong := zl.LeftApply(rel).RightApply(R) // ⊢ (&0 + L ⋈ R) = (L ⋈ R)
	w2 := cong.EqSym().EqMP(w)              // {…} ⊢ &0 + L ⋈ R
	bridge := ladd(realLit(0), R, L)        // ⊢ (&0 ⋈ R − L) ⇔ (&0 + L ⋈ R)
	return realNonnegFact{d: realSubT(R, L), proof: bridge.EqSym().EqMP(w2), strict: strict}, true
}

// realProductsModel is the untrusted half of the products pass over ℝ
// (productsModel): the product rows of pairs and the equations of cs at
// their cofactors, as linear constraints over the monomial basis with NO
// proof, read for a ℚ-Farkas refutation beside the context's rows and the
// sign rows of the context's and the products' monomials, by the simplex
// (lpRefute): the rows
// are every pair of the context's inequalities and every equation at every
// cofactor, more than Fourier–Motzkin eliminates through, and a refutation
// that exists among them is found. A context whose products refute nothing
// costs one model run and never a kernel FOIL.
//
// The sign rows are the proving half's own (realMonomialSignRows): of the
// monomials of the model's rows, from the signs the context states. So the
// model refutes what the proving half would. A refutation that needs a
// square's unconditional sign and a product is found here, in the context
// that states it, and is not left to a case split whose branch happens to
// open the model another way. One reading of the sign rules serves both
// halves; the model pays for it one pass over its own rows per run, and a
// larger table to refute over. The signs themselves are folded once for
// the step (monomialSignMemo): the model's rows are the products of the
// same differences from one question to the next. The signs are the
// context's and not the product rows': a product row that states a sign is
// a row the refutation combines under its own pair, and the proving half
// is told of it.
//
// products and multiples are the rows the refutation found combines, each
// by its name: the ones the proving half proves.
func realProductsModel(cs []LinConstraint, pairs []productPair) (products []productPair, multiples []equationMultiple, refutable bool) {
	return realDomain.productsModel(cs, pairs, &realProductsMemo, realMonomialSignRowsAt)
}
