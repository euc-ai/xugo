package omega

import (
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

// The degree-2 products of the context over ℤ — real_products.go's twin, on
// the int vocabulary and the ℤ refuter (IntLinRefuteProof, so a product row
// meets discreteness and the gcd cuts like any other). Same shape, same
// pairs (productPairs), the equations at the same cofactors
// (equationMultiples), same place in the decide chain, and the same two
// halves: the model's refutation names the products and the multiples the
// proving half proves.

// intNonnegFact is `{…} ⊢ &0 ⋈ d` for a linear difference d, strict for `<`.
// weak is the non-strict reading of a strict fact, derived once on demand.
type intNonnegFact struct {
	d      Term
	proof  *prop.PropWrapper
	strict bool
	weak   *prop.PropWrapper
}

// intProveProducts decides `{hs} ⊢ goal` with the pairwise products of the
// context's differences added to the refutation. `>`/`≥` go through the
// swapped comparison and `=` through antisymmetry, as intProveWith.
func intProveProducts(hs []Term, goal Term) (*prop.PropWrapper, bool) {
	if a, b, ok := intDomain.matchGt(goal); ok {
		inner, iok := intProveProducts(hs, intLtT(b, a))
		if !iok {
			return nil, false
		}
		return intGtBridge(a, b).EqSym().EqMP(inner), true
	}
	if a, b, ok := intDomain.matchGe(goal); ok {
		inner, iok := intProveProducts(hs, intLeT(b, a))
		if !iok {
			return nil, false
		}
		return intGeBridge(a, b).EqSym().EqMP(inner), true
	}
	if a, b, ok := ext.MatchesEQ(goal); ok && intDomain.isElem(a) {
		if !intDomain.isLinear(a) || !intDomain.isLinear(b) {
			return nil, false
		}
		g1, ok1 := intProveProducts(hs, intLeT(a, b))
		if !ok1 {
			return nil, false
		}
		g2, ok2 := intProveProducts(hs, intLeT(b, a))
		if !ok2 {
			return nil, false
		}
		return mp(mp(intLessEqAntisym(a, b), g1), g2), true
	}
	_, nTerm, finish, ok := intNegateGoal(goal)
	if !ok {
		return nil, false
	}
	all := append(slices.Clone(hs), nTerm)
	cs := intDomain.hypConstraints(slices.Values(all))
	if !intHasProductContent(cs) {
		return nil, false
	}
	// The untrusted model first: the products and the equations' multiples
	// as linear forms, no proof, beside the context's rows — a refutation
	// found there is the only reason to prove one of them and replay.
	pairs, ok := productPairs(productDifferences(cs, intReadsConstraint))
	if !ok {
		return nil, false
	}
	products, multiples, refutable := intProductsModel(cs, pairs)
	if !refutable {
		return nil, false
	}
	// The rows the model's refutation combines, and no other, as in the
	// real twin.
	facts := intProductFacts(cs, products)
	if len(facts) != len(products) {
		return nil, false
	}
	facts = append(facts, intRing.multipleFacts(cs, multiples)...)
	R, ok := intRefuteWithProducts(all, facts)
	if !ok {
		return nil, false
	}
	return finish(R.NegHyp(nTerm)), true // R: {hs', nTerm} ⊢ ⊥
}

// intReadsConstraint reports a constraint whose two sides have linear
// forms: one the products pass reads a difference off.
func intReadsConstraint(c LinConstraint) bool {
	return intDomain.isLinear(c.Lhs) && intDomain.isLinear(c.Rhs)
}

// intRefuteWithProducts is `{…} ⊢ ⊥` from the context all with the facts —
// products and equations at cofactors — added for one linear run and cut
// back (enrichAndCut): the result rests on hypotheses of all.
func intRefuteWithProducts(all []Term, facts []*prop.PropWrapper) (*prop.PropWrapper, bool) {
	return enrichAndCut(func(enriched []Term) (*prop.PropWrapper, bool) {
		return IntLinRefuteProof(intDomain.hypConstraints(slices.Values(enriched)))
	}, all, facts)
}

// intHasProductContent reports whether some constraint side carries a
// product monomial — the only contexts where a quadratic row can matter.
func intHasProductContent(cs []LinConstraint) bool {
	for _, c := range cs {
		if !intDomain.genuinelyLinear(c.Lhs) || !intDomain.genuinelyLinear(c.Rhs) {
			return true
		}
	}
	return false
}

// intProductFacts proves the products of pairs, in their order: `{…} ⊢ &0
// ≤ dᵢ·dⱼ` (LessEqMul), strict when both differences are strict (MulPos).
// A pair with a difference that has no fact is left out.
func intProductFacts(cs []LinConstraint, pairs []productPair) []*prop.PropWrapper {
	base := map[int]*intNonnegFact{}
	difference := func(i int) *intNonnegFact {
		if f, ok := base[i]; ok {
			return f
		}
		c := cs[i]
		w := intCanonAssume(c.Lhs, c.Rhs, c.Op, c.Hyp, c.HypProof) // {…} ⊢ Lhs ⋈ Rhs
		fact, ok := intDiffFact(c.Lhs, c.Rhs, w, c.Op == opLT)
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
		relT, thm := intLeT, intLessEqMulThm()
		pi, pj := fi.proof, fj.proof
		if strict {
			relT, thm = intLtT, intMulPosThm()
		} else {
			pi, pj = fi.weakened(), fj.weakened()
		}
		imp := intImplyLeaf(thm, []Term{fi.d, fj.d},
			imply(relT(intLit(0), fi.d), imply(relT(intLit(0), fj.d), relT(intLit(0), intStarT(fi.d, fj.d)))))
		facts = append(facts, mp(mp(imp, pi), pj)) // {…} ⊢ &0 ⋈ dᵢ·dⱼ
	}
	return facts
}

// weakened is the fact's non-strict reading `{…} ⊢ &0 ≤ d`: itself when the
// fact is non-strict, else the weakening of `{…} ⊢ &0 < d`, derived once.
func (f *intNonnegFact) weakened() *prop.PropWrapper {
	if !f.strict {
		return f.proof
	}
	if f.weak == nil {
		f.weak = intWeakenLt(intLit(0), f.d, f.proof)
	}
	return f.weak
}

// intWeakenLt turns `Γ ⊢ l < r` into `Γ ⊢ l ≤ r`. The linear prover answers
// `a < b ⊢ a ≤ b` over two variables and the answer is instantiated at l and
// r, so the sides are read by no normalizer: a difference `y − x`, which the
// linear prover does not take as a goal side, weakens as an atom does.
func intWeakenLt(l, r Term, w *prop.PropWrapper) *prop.PropWrapper {
	a, b := ext.Var("a", dsl.IntType), ext.Var("b", dsl.IntType)
	lin, ok := IntLinProve(slices.Values([]Term{intLtT(a, b)}), intLeT(a, b))
	if !ok {
		panic("omega: the integer linear prover declined a < b ⊢ a ≤ b")
	}
	at := lin.TermInst(core.MakeTermSubst(a.AssertVar(), l), core.MakeTermSubst(b.AssertVar(), r)) // {l < r} ⊢ l ≤ r
	return prop.WrapProp(w.MaybeDeriveTrans(at))
}

// intDiffFact turns `{…} ⊢ L ⋈ R` into the nonnegative difference `{…} ⊢ &0
// ⋈ R − L` — through LessEqSubAddLeft / LessThanSubAddLeft at `(&0 ⋈ R − L) ⇔
// (&0 + L ⋈ R)` and the ring identity `&0 + L = L`. A fact that already
// states a sign (`&0 ⋈ R`) is its own difference.
func intDiffFact(L, R Term, w *prop.PropWrapper, strict bool) (intNonnegFact, bool) {
	if isIntZero(L) {
		return intNonnegFact{d: R, proof: w, strict: strict}, true
	}
	zl, ok := IntRingProveFull(intPlusT(intLit(0), L), L) // ⊢ &0 + L = L
	if !ok {
		return intNonnegFact{}, false
	}
	rel, ladd := intLe, intLessEqSubAddLeft
	if strict {
		rel, ladd = intLt, intLessThanSubAddLeft
	}
	cong := zl.LeftApply(rel).RightApply(R) // ⊢ (&0 + L ⋈ R) = (L ⋈ R)
	w2 := cong.EqSym().EqMP(w)              // {…} ⊢ &0 + L ⋈ R
	bridge := ladd(intLit(0), R, L)         // ⊢ (&0 ⋈ R − L) ⇔ (&0 + L ⋈ R)
	return intNonnegFact{d: intSubT(R, L), proof: bridge.EqSym().EqMP(w2), strict: strict}, true
}

// intProductsModel is the untrusted half of the products pass over ℤ
// (productsModel): the product rows of pairs and the equations of cs at
// their cofactors, as linear constraints over the monomial basis with NO
// proof, read by the simplex (lpRefute) for a ℚ-Farkas refutation beside
// the context's rows and the sign rows of the context's and the products'
// monomials, the proving half's own from the context's signs
// (intMonomialSignRows), as in the real twin. A context whose products refute nothing costs one model
// run and never a kernel FOIL. The check is ℚ-Farkas only, so a refutation
// that needs the integer cuts AND a product is declined here.
//
// products and multiples are the rows the refutation found combines, each
// by its name: the ones the proving half proves.
func intProductsModel(cs []LinConstraint, pairs []productPair) (products []productPair, multiples []equationMultiple, refutable bool) {
	return intDomain.productsModel(cs, pairs, &intProductsMemo, intMonomialSignRowsAt)
}
