package omega

import (
	"slices"

	"github.com/euc-ai/xugo/ext/prop"
)

// Clearing a divisor: a comparison that holds a quotient, read multiplied
// through by the divisor.
//
// The quotient basis (quotient_basis.go) reads `u / v` as the monomial
// u·inv(v), so to the linear layer a row that holds a quotient is a row over
// the unknown inv(v), and the row a proof wants — the same comparison with
// the divisor on the other side — is that row times v. A refutation combines
// its rows with numbers; it never multiplies one by a variable. So the
// multiplying is done here, once per row, for every row of the refutation:
// the hypotheses' and the negated goal's alike. A quotient is read the same
// way on either side of the turnstile, and wherever it stands in its
// comparison — a whole side, a factor, a summand.
//
// For a row `L ⋈ R` (⋈ one of ≤, <) the product
//
//	&0 ⋈ (R − L) · g
//
// is a fact once g is positive (LessEqMul, MulPos): g is the product of the
// row's divisors, each as often as a monomial of the row divides by it — as
// often as it holds the inverse beyond the copies of the divisor it holds
// itself — negated where an odd number of them are negative. The sign of
// each divisor is the hypotheses' — stated, or a linear consequence of them
// — and must be strict. Where a monomial's divisors have no sign of their
// own, their product may: `&0 < σ·s` is the sign a quotient by σ·s needs,
// and the comparison is multiplied through by the product. A divisor with
// no sign in sight, alone or in a product, is left where it stands. An
// EQUATION is multiplied through on weaker evidence, that the divisor is not
// zero: `L · t = R · t` follows from `L = R` for every t, and the evidence
// is what the cancellation below needs.
//
// A divisor may hold a quotient of its own, `a / (p / q)`: multiplying
// through by it leaves that quotient's divisor in the comparison, which is
// multiplied through again, a few rounds at the most (realClearRounds).
//
// The product is read by the signed normalizer as every row is, which leaves
// a divisor beside its own inverse in each monomial the quotient stood in,
// and those pairs cancel by the unit facts (unit_facts.go). What the product
// and its unit facts come to is the CLEARED comparison: each monomial of
// R − L with its inverses dropped against as many copies of the divisor and
// multiplied by the copies left over (realClearedRow).
//
// The cleared comparison is added to the hypotheses of the refutation as a
// fact of its own (realClear), beside the comparison it came from, and what
// reads the hypotheses reads it as it reads any of them: the linear
// refutation here (realRefuteCleared), and the products pass
// (real_products.go), where it is a row and a factor of a product like any
// premise — so a cleared comparison meets a branch's pin, a product of two
// others, and another comparison multiplied by the same divisor's sign.
//
// A decision that declines pays for this and gains nothing, and the arith
// step decides every hypothesis under the others, so the cleared comparison
// is read off the row with no proof, as linear forms, and assumed. Only a
// refutation that rests on it has it proved (realClearing.proveCleared: the
// product, its unit facts, and one linear step) and cut back.
//
// An equation GOAL has no negation the linear layer reads as one row, so it
// is cleared from the outside: `l = r` follows from `t · l = t · r` where t
// is not zero (MulEqCancel), and the scaled equation is two orderings, each
// refuted as above.
//
// What stays out: an ordering whose divisor is only known not to be zero —
// its direction is the sign's — and a divisor with no evidence at all.

// realClearRowCap bounds the rows one decision clears.
const realClearRowCap = 12

// realDivisorEvidence is what the hypotheses show of a divisor t: its
// strict sign, where one is shown, and that it is not zero.
type realDivisorEvidence struct {
	t    Term
	hyps []Term
	sign *realSignFact // {hyps} ⊢ &0 < t, or t < &0; nil where neither is shown
	// stated: a hypothesis states the sign; else the linear prover gave it.
	stated bool

	// {hyps} ⊢ ¬(t = &0), derived on first use; nil where not shown.
	neq      *prop.PropWrapper
	neqAsked bool
	// within is the strict sign the linear prover gave a product t is a
	// factor of: evidence that t is not zero which no hypothesis states.
	within *realSignFact
	// t as the signed normalizer reads it, p − n, read on first use.
	p, n   linForm
	read   bool
	formed bool
}

// nonzero is `{hyps} ⊢ ¬(t = &0)`: from the sign where one is shown, else
// from whatever the hypotheses hold (realProveNeqZero). nil where they show
// nothing.
func (d *realDivisorEvidence) nonzero() *prop.PropWrapper {
	if d.neqAsked {
		return d.neq
	}
	d.neqAsked = true
	switch {
	case d.sign == nil:
		d.neq = realProveNeqZero(d.hyps, d.t)
		if d.neq == nil && d.within != nil {
			// {&0 < P} ⊢ ¬(t = &0) for the product P, and P's sign cut back.
			strict := d.within.proof.Conclusion()
			if w := realNeqZeroFromStrict(strict, d.t, eqT(d.t, realLit(0))); w != nil {
				d.neq = prop.WrapProp(d.within.proof.MaybeDeriveTrans(w))
			}
		}
	case d.sign.nonneg:
		d.neq = realNeqZeroFromPos(d.t, d.sign.proof)
	default:
		d.neq = realNeqZeroFromNeg(d.t, d.sign.proof)
	}
	return d.neq
}

// form is t's signed form p − n, as the signed normalizer reads t;
// ok=false where it declines t.
func (d *realDivisorEvidence) form() (p, n linForm, ok bool) {
	if !d.read {
		d.read = true
		d.p, d.n, d.formed = realSignedForm(d.t)
	}
	return d.p, d.n, d.formed
}

// realSignedForm is the signed normalizer's reading of t, p − n, with no
// proof built where t is a sum or a difference of terms the positive
// reading takes whole (subnegVocab.signedNorm's own cases for those); any
// other term is read by the normalizer itself.
func realSignedForm(t Term) (p, n linForm, ok bool) {
	d := realDomain
	if !realSubneg.hasSubNeg(t) {
		if lf, ok := d.linOf(t); ok {
			return lf, linForm{}, true
		}
	} else if a, ok := d.matchNeg(t); ok {
		if pa, na, ok := realSignedForm(a); ok {
			return na, pa, true
		}
	} else if a, b, ok := d.matchSub(t); ok {
		pa, na, ok1 := realSignedForm(a)
		pb, nb, ok2 := realSignedForm(b)
		if ok1 && ok2 {
			return linAdd(pa, nb), linAdd(na, pb), true
		}
	} else if a, b, ok := d.matchPlus(t); ok {
		pa, na, ok1 := realSignedForm(a)
		pb, nb, ok2 := realSignedForm(b)
		if ok1 && ok2 {
			return linAdd(pa, pb), linAdd(na, nb), true
		}
	}
	p, n, _, ok = realSubneg.signedNorm(t)
	return p, n, ok
}

// realClearing is one decision's clearing: the hypotheses the divisors'
// evidence is read from, the signs they state outright, and the evidence
// found so far.
type realClearing struct {
	hyps     []Term
	stated   []realSignFact
	divisors []*realDivisorEvidence
}

// evidence is what the hypotheses show of t, asked once per decision: a
// strict sign they state, before one the linear prover derives.
func (cl *realClearing) evidence(t Term) *realDivisorEvidence {
	for _, d := range cl.divisors {
		if d.t.AlphaEquals(t) {
			return d
		}
	}
	d := &realDivisorEvidence{t: t, hyps: cl.hyps}
	if f, ok := realLookupSign(cl.stated, t); ok && f.strict {
		d.sign, d.stated = &f, true
	} else if pos := realSignPos(cl.hyps, t); pos != nil {
		d.sign = &realSignFact{term: t, proof: pos, nonneg: true, strict: true}
	} else if neg := realSignNeg(cl.hyps, t); neg != nil {
		d.sign = &realSignFact{term: t, proof: neg, nonneg: false, strict: true}
	}
	cl.divisors = append(cl.divisors, d)
	return d
}

// realMonomialDivisors is the divisors of one monomial, sorted: the
// arguments of the inverse atoms it holds, each as often as it holds the
// inverse (gross), and as often as it holds the inverse beyond the copies
// of the divisor it holds itself (net) — `k / (σ·σ) · σ` holds the inverse
// of σ twice and divides by σ once.
type realMonomialDivisors struct {
	gross, net []Term
}

// realRowDivisors is the divisors of the comparison of l with r, one entry
// for each monomial that holds an inverse.
func realRowDivisors(l, r Term) []realMonomialDivisors {
	var out []realMonomialDivisors
	for _, side := range []Term{l, r} {
		lf, ok := realDomain.linOf(side)
		if !ok {
			continue
		}
		for _, mono := range lf.monos {
			factors := realRing.sortedFactors(mono.atom)
			var divisors realMonomialDivisors
			for i := 0; i < len(factors); {
				j := i + 1
				for j < len(factors) && factors[j].Compare(factors[i]) == 0 {
					j++
				}
				if t, ok := MatchesRealInv(factors[i]); ok {
					held := 0
					for _, f := range factors {
						if f.Compare(t) == 0 {
							held++
						}
					}
					for k := range j - i {
						divisors.gross = append(divisors.gross, t)
						if k >= held {
							divisors.net = append(divisors.net, t)
						}
					}
				}
				i = j
			}
			if len(divisors.gross) > 0 {
				byTerm := func(a, b Term) int { return a.Compare(b) }
				slices.SortStableFunc(divisors.gross, byTerm)
				slices.SortStableFunc(divisors.net, byTerm)
				out = append(out, divisors)
			}
		}
	}
	return out
}

// realMultiplier is one factor a comparison is multiplied through by, and
// how many times: a divisor, or the product of the divisors of one monomial
// where the hypotheses give the sign of the product and of no factor of it
// — `&0 < σ·s` is the sign a quotient by σ·s needs, and says nothing of σ
// or of s.
type realMultiplier struct {
	t       Term                   // what the comparison is multiplied by
	atoms   []*realDivisorEvidence // the divisors t is the product of; itself, for a divisor
	sign    *realSignFact          // {hyps} ⊢ &0 < t, or t < &0; nil for an equation's multiplier
	derived bool                   // the linear prover gave the sign: no hypothesis states it
	count   int
}

// multipliers is what the comparison of l with r is multiplied through by.
// An equation: each divisor shown not zero, as often as a monomial divides
// by it. An ordering: each divisor of strict sign likewise, and for a
// monomial that divides by one with no sign of its own, the product of its
// divisors that have none, where the hypotheses give the product's sign.
//
// The sign of such a product is also the evidence that each of its factors
// is not zero, which the unit facts of the monomial's own pairs need and no
// hypothesis may state (`&1 ≤ σ·s`).
func (cl *realClearing) multipliers(l, r Term, equation bool) []realMultiplier {
	var out []realMultiplier
	// divisor adds d, count times at the least.
	divisor := func(d *realDivisorEvidence, count int) {
		for i := range out {
			if len(out[i].atoms) == 1 && out[i].atoms[0] == d {
				out[i].count = max(out[i].count, count)
				return
			}
		}
		m := realMultiplier{t: d.t, atoms: []*realDivisorEvidence{d}, count: count}
		if !equation {
			m.sign, m.derived = d.sign, !d.stated
		}
		out = append(out, m)
	}
	for _, mono := range realRowDivisors(l, r) {
		// The monomial's divisors with no sign of their own, as the one
		// product they are: the monomial the linear layer reads a stated
		// `&0 < σ·s` over.
		var unsigned []*realDivisorEvidence
		wanted := false // a factor of the product still lacks its evidence
		for _, t := range mono.gross {
			if d := cl.evidence(t); d.sign == nil {
				unsigned = append(unsigned, d)
				wanted = wanted || d.nonzero() == nil
			}
		}
		for _, t := range mono.net {
			wanted = wanted || !equation && cl.evidence(t).sign == nil
		}
		var product *realDivisorEvidence
		if wanted && len(unsigned) >= 2 {
			terms := make([]Term, len(unsigned))
			for i, d := range unsigned {
				terms[i] = d.t
			}
			if p := cl.evidence(realRing.monoProductOf(terms)); p.sign != nil {
				product = p
				for _, d := range unsigned {
					if d.neq == nil {
						d.within, d.neqAsked = p.sign, false
					}
				}
			}
		}
		dividesByUnsigned := false
		for i := 0; i < len(mono.net); {
			j := i + 1
			for j < len(mono.net) && mono.net[j].Compare(mono.net[i]) == 0 {
				j++
			}
			d := cl.evidence(mono.net[i])
			switch {
			case equation:
				if d.nonzero() != nil {
					divisor(d, j-i)
				}
			case d.sign != nil:
				divisor(d, j-i)
			default:
				dividesByUnsigned = true
			}
			i = j
		}
		if dividesByUnsigned && product != nil &&
			!slices.ContainsFunc(out, func(m realMultiplier) bool { return m.t.AlphaEquals(product.t) }) {
			out = append(out, realMultiplier{t: product.t, atoms: unsigned, sign: product.sign, derived: !product.stated, count: 1})
		}
	}
	return out
}

// realClearRounds bounds the rounds of one clearing: a divisor that holds a
// quotient of its own leaves that quotient's divisor to the next round.
const realClearRounds = 3

// clearing is what the comparison `l ⋈ r` is multiplied through by until it
// holds no divisor with the evidence, or realClearRounds rounds are spent,
// and the comparison so cleared (realClearedRow). ok=false where nothing
// clears, and where a round's comparison is not read.
func (cl *realClearing) clearing(l, r Term, op relOp) ([]realMultiplier, LinConstraint, bool) {
	var by []realMultiplier
	row := LinConstraint{Lhs: l, Rhs: r, Op: op}
	for range realClearRounds {
		more := cl.multipliers(row.Lhs, row.Rhs, op == opEQ)
		if len(more) == 0 {
			break
		}
		for _, m := range more {
			at := slices.IndexFunc(by, func(have realMultiplier) bool { return have.t.AlphaEquals(m.t) })
			if at < 0 {
				by = append(by, m)
			} else {
				by[at].count += m.count
			}
		}
		var ok bool
		if row, ok = realClearedRow(l, r, op, by, op != opEQ && realProductNegative(by)); !ok {
			return nil, LinConstraint{}, false
		}
	}
	return by, row, len(by) > 0
}

// realProductNegative reports whether the product of the multipliers is
// negative: an odd number of them are.
func realProductNegative(by []realMultiplier) bool {
	negative := false
	for _, m := range by {
		if !m.sign.nonneg && m.count%2 == 1 {
			negative = !negative
		}
	}
	return negative
}

// realClearedRow is the comparison `l ⋈ r` multiplied through by the
// multipliers and read with every pair cancelled, proof-free: what the row
// `&0 ⋈ (r − l) · g` comes to beside its unit facts, g the product of the
// multipliers, or its negative where turned is set. Each monomial of r − l
// drops its inverses of a divisor against as many copies of the divisor and
// is multiplied by the copies left over, the divisor read as the signed
// normalizer reads it. ok=false where a side or a divisor is not read, and
// at the monomial fuse.
func realClearedRow(l, r Term, op relOp, by []realMultiplier, turned bool) (LinConstraint, bool) {
	var plus, minus linForm
	monomial := func(coeff _Integer, factors []Term, negated bool) bool {
		factors = slices.Clone(factors)
		var left []*realDivisorEvidence // the copies of a divisor that no inverse cancels
		for _, m := range by {
			for range m.count {
				for _, d := range m.atoms {
					at := slices.IndexFunc(factors, func(atom Term) bool {
						t, isInverse := MatchesRealInv(atom)
						return isInverse && t.AlphaEquals(d.t)
					})
					if at < 0 {
						left = append(left, d)
						continue
					}
					factors = slices.Delete(factors, at, at+1)
				}
			}
		}
		p, n := linConst(coeff), linForm{}
		if len(factors) > 0 {
			p = linScale(coeff, linAtom(realRing.monoProductOf(factors)))
		}
		for _, d := range left {
			tp, tn, ok := d.form()
			if !ok {
				return false
			}
			if p, n, ok = realMulSignedForms(p, n, tp, tn); !ok {
				return false
			}
		}
		if negated {
			p, n = n, p
		}
		plus, minus = linAdd(plus, p), linAdd(minus, n)
		return true
	}
	side := func(t Term, negated bool) bool {
		lf, ok := realDomain.linOf(t)
		if !ok {
			return false
		}
		if !lf.konst.isZero() && !monomial(lf.konst, nil, negated) {
			return false
		}
		for _, mono := range lf.monos {
			if !monomial(mono.coeff, realRing.sortedFactors(mono.atom), negated) {
				return false
			}
		}
		return true
	}
	if !side(r, turned) || !side(l, !turned) {
		return LinConstraint{}, false
	}
	return LinConstraint{Lhs: realDomain.buildTerm(minus), Rhs: realDomain.buildTerm(plus), Op: op}, true
}

// realMulSignedForms is the product of two signed forms, (p − n) · (q − m)
// = (p·q + n·m) − (p·m + n·q), over the monomial basis; ok=false at the
// monomial fuse.
func realMulSignedForms(p, n, q, m linForm) (linForm, linForm, bool) {
	pq, ok1 := realDomain.polyMul(p, q)
	nm, ok2 := realDomain.polyMul(n, m)
	pm, ok3 := realDomain.polyMul(p, m)
	nq, ok4 := realDomain.polyMul(n, q)
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return linForm{}, linForm{}, false
	}
	return linAdd(pq, nm), linAdd(pm, nq), true
}

// realClearedFact proves the row c multiplied through by the multipliers,
// from the row's own proof: `{…} ⊢ L · t = R · t` for an equation, t the
// product of the divisors, and `{…} ⊢ &0 ⋈ (R − L) · g` for an ordering, g
// that product, negated where it is negative. nil where a leaf declines.
func realClearedFact(c LinConstraint, by []realMultiplier) *prop.PropWrapper {
	if c.Op == opEQ {
		var t Term
		for _, m := range by {
			for range m.count {
				if t == nil {
					t = m.t
				} else {
					t = realStarT(t, m.t)
				}
			}
		}
		return c.assumeEq().LeftApply(realStar).RightApply(t)
	}
	var sign realSignFact
	first := true
	for _, m := range by {
		for range m.count {
			if first {
				sign, first = *m.sign, false
				continue
			}
			var ok bool
			if sign, ok = realMulSigns(sign, *m.sign); !ok {
				return nil
			}
		}
	}
	strict := c.Op == opLT
	row := realCanonAssume(c.Lhs, c.Rhs, c.Op, c.Hyp, c.HypProof) // {…} ⊢ L ⋈ R
	diff, ok := realDiffFact(c.Lhs, c.Rhs, row, strict)           // {…} ⊢ &0 ⋈ R − L
	if !ok {
		return nil
	}
	g, positive := realNonnegForm(sign) // {…} ⊢ &0 < g
	if !strict {
		positive = realWeakenLt(realLit(0), g, positive)
	}
	return realMulPosFromProofs(diff.proof, positive, diff.d, g, strict) // {…} ⊢ &0 ⋈ (R − L)·g
}

// proveCleared proves the cleared comparison `row`, the row c multiplied
// through by the multipliers and read with its pairs cancelled, on the
// hypotheses c and the divisors' signs rest on: the product fact
// (realClearedFact), the unit facts of the pairs it holds, and the one
// linear step from those to row. nil where a step declines.
func (cl *realClearing) proveCleared(c LinConstraint, by []realMultiplier, row Term) *prop.PropWrapper {
	fact := realClearedFact(c, by)
	if fact == nil {
		return nil
	}
	var sides []Term
	for _, read := range realDomain.hypConstraintsOf(fact.Conclusion()) {
		sides = append(sides, read.Lhs, read.Rhs)
	}
	units := unitFactsOf(cl.unitPairs(sides), realUnitFact, func(Term) bool { return false })
	from := []Term{fact.Conclusion()}
	for _, u := range units {
		from = append(from, u.Conclusion())
	}
	w, ok := RealLinProve(slices.Values(from), row) // {fact, units} ⊢ row
	if !ok {
		return nil
	}
	for _, u := range units {
		w = prop.WrapProp(u.MaybeDeriveTrans(w))
	}
	return prop.WrapProp(fact.MaybeDeriveTrans(w))
}

// unitPairs is the pairs of a divisor and its inverse the sides hold, for
// the divisors the hypotheses show not zero.
func (cl *realClearing) unitPairs(sides []Term) []unitPair {
	return unitCofactors(sides, realSubneg, MatchesRealInv,
		func(t Term) *prop.PropWrapper { return cl.evidence(t).nonzero() })
}

// realCleared is what clearing adds to the hypotheses of one refutation:
// each term a fact of the hypotheses and the negated goal, proved where a
// refutation rests on it.
type realCleared struct {
	terms  []Term
	proofs []func() *prop.PropWrapper // {…} ⊢ terms[i]; nil where a step declines
}

// realClear reads what clearing adds to the hypotheses hs beside the negated
// goal nTerm, with no proof built for a cleared comparison:
//
//   - the strict sign of each divisor multiplied by, where the hypotheses
//     give it without stating it — a fact the products pass multiplies by
//     and the sign rows read, as they would a stated one;
//   - each comparison of hs and nTerm that holds a divisor with the
//     evidence, multiplied through and read with its pairs cancelled
//     (realClearedRow), up to realClearRowCap of them;
//   - the unit facts of the pairs the cleared comparisons and the negated
//     goal still hold — a divisor's own quotient, a goal this pass scaled —
//     which the chain's own unit facts were not read off.
//
// A term the hypotheses hold already is not added.
func realClear(hs []Term, nTerm Term) *realCleared {
	cl := &realClearing{hyps: hs, stated: realFactorSigns(realDomain.hypConstraints(slices.Values(hs)))}
	out := &realCleared{}
	add := func(term Term, proof func() *prop.PropWrapper) {
		held := func(t Term) bool { return t.AlphaEquals(term) }
		if nTerm.AlphaEquals(term) || slices.ContainsFunc(hs, held) || slices.ContainsFunc(out.terms, held) {
			return
		}
		out.terms = append(out.terms, term)
		out.proofs = append(out.proofs, proof)
	}
	type clearedRow struct {
		term  Term
		proof func() *prop.PropWrapper
	}
	var rows []clearedRow
	var sides []Term
	var signs []*realSignFact
	clear := func(h Term) {
		if realIsUnitFact(h) {
			return
		}
		for _, c := range realDomain.hypConstraintsOf(h) {
			if len(rows) >= realClearRowCap {
				return
			}
			by, row, ok := cl.clearing(c.Lhs, c.Rhs, c.Op)
			if !ok {
				continue
			}
			term := eqT(row.Lhs, row.Rhs)
			switch c.Op {
			case opLE:
				term = realLeT(row.Lhs, row.Rhs)
			case opLT:
				term = realLtT(row.Lhs, row.Rhs)
			}
			rows = append(rows, clearedRow{term: term, proof: func() *prop.PropWrapper { return cl.proveCleared(c, by, term) }})
			sides = append(sides, row.Lhs, row.Rhs)
			for _, m := range by {
				if m.derived && !slices.Contains(signs, m.sign) {
					signs = append(signs, m.sign)
				}
			}
		}
	}
	for _, h := range hs {
		clear(h)
	}
	clear(nTerm)
	for _, sign := range signs {
		g, positive := realNonnegForm(*sign) // {hs} ⊢ &0 < g
		add(realLtT(realLit(0), g), func() *prop.PropWrapper { return positive })
	}
	for _, row := range rows {
		add(row.term, row.proof)
	}
	for _, c := range realDomain.hypConstraintsOf(nTerm) {
		sides = append(sides, c.Lhs, c.Rhs)
	}
	for _, u := range unitFactsOf(cl.unitPairs(sides), realUnitFact, func(Term) bool { return false }) {
		add(u.Conclusion(), func() *prop.PropWrapper { return u })
	}
	return out
}

// cut derives each added term R rests on, so that what is left rests on
// the hypotheses and the negated goal alone. ok=false where a term's proof
// declines.
func (r *realCleared) cut(R *prop.PropWrapper) (*prop.PropWrapper, bool) {
	for i, term := range r.terms {
		if !R.HasHyp(term) {
			continue
		}
		w := r.proofs[i]()
		if w == nil {
			return nil, false
		}
		R = w.DeriveTrans(R)
	}
	return R, true
}

// realRefuteCleared is `{…} ⊢ ⊥` from the hypotheses hs beside the negated
// goal nTerm and what clearing adds to them, by one linear refutation. The
// result rests on hs and nTerm alone. ok=false where clearing adds nothing
// — the linear prover has then read every row there is — and where the
// rows refute nothing.
func realRefuteCleared(hs []Term, nTerm Term) (*prop.PropWrapper, bool) {
	cleared := realClear(hs, nTerm)
	if len(cleared.terms) == 0 {
		return nil, false
	}
	all := append(slices.Concat(hs, cleared.terms), nTerm)
	R, ok := RealLinRefuteProof(realDomain.hypConstraints(slices.Values(all)))
	if !ok {
		return nil, false
	}
	return cleared.cut(R)
}

// realProveCleared decides `{hs} ⊢ goal` with the divisors cleared: an
// ordering or a disequation by refuting its negation beside the cleared
// rows, an equation through realProveClearedEquation. It reads the
// hypotheses and proves without re-entering the decide chain.
func realProveCleared(hs []Term, goal Term) (*prop.PropWrapper, bool) {
	if a, b, ok := realDomain.matchGt(goal); ok {
		inner, iok := realProveCleared(hs, realLtT(b, a))
		if !iok {
			return nil, false
		}
		return realGtBridge(a, b).EqSym().EqMP(inner), true
	}
	if a, b, ok := realDomain.matchGe(goal); ok {
		inner, iok := realProveCleared(hs, realLeT(b, a))
		if !iok {
			return nil, false
		}
		return realGeBridge(a, b).EqSym().EqMP(inner), true
	}
	if l, r, ok := matchRealEq(goal); ok {
		return realProveClearedEquation(hs, l, r)
	}
	_, nTerm, finish, ok := realNegateGoal(goal)
	if !ok {
		return nil, false
	}
	R, ok := realRefuteCleared(hs, nTerm)
	if !ok {
		return nil, false
	}
	return finish(R.NegHyp(nTerm)), true
}

// realProveClearedEquation proves `{hs} ⊢ l = r` through the equation
// multiplied by each divisor of its sides that hs shows not zero,
// `t · l = t · r`: the two orderings of the scaled equation are refuted
// beside the cleared rows, and the divisors are cancelled back off, last
// one first (MulEqCancel).
func realProveClearedEquation(hs []Term, l, r Term) (*prop.PropWrapper, bool) {
	if !realDomain.isLinear(l) || !realDomain.isLinear(r) {
		return nil, false
	}
	type scaling struct {
		by     *realDivisorEvidence
		l, r   Term // the sides before this divisor was multiplied on
		sl, sr Term // by.t · l, by.t · r
	}
	// An equation's multipliers are divisors, one evidence each.
	var steps []scaling
	sl, sr := l, r
	if realMulEqCancelThm() != nil {
		by, _, _ := (&realClearing{hyps: hs}).clearing(l, r, opEQ)
		for _, m := range by {
			for range m.count {
				step := scaling{by: m.atoms[0], l: sl, r: sr, sl: realStarT(m.t, sl), sr: realStarT(m.t, sr)}
				steps = append(steps, step)
				sl, sr = step.sl, step.sr
			}
		}
	}
	// The scaled sides hold each divisor beside its own inverse; the unit
	// facts of those pairs are what realClear adds for the negated goal.
	le, ok := realProveCleared(hs, realLeT(sl, sr))
	if !ok {
		return nil, false
	}
	ge, ok := realProveCleared(hs, realLeT(sr, sl))
	if !ok {
		return nil, false
	}
	eq := mp(mp(realLessEqAntisym(sl, sr), le), ge) // {…} ⊢ sl = sr
	for i := len(steps) - 1; i >= 0; i-- {
		s := steps[i]
		law := realEqLeaf(realMulEqCancelThm(), []Term{s.by.t, s.l, s.r},
			eqT(s.sl, s.sr), or(eqT(s.by.t, realLit(0)), eqT(s.l, s.r)))
		eq = disjSyllogism(law.EqMP(eq), s.by.nonzero()) // {…} ⊢ l = r, one divisor fewer
		if eq == nil {
			return nil, false
		}
	}
	return eq, true
}
