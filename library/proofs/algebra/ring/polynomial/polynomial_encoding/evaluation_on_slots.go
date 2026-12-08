package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pv "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ParameterEvaluationOnSlots — the value of a polynomial in the variables
// of S depends only on the values of those variables: every monomial of
// its support uses variables of S alone, so the two points give each
// monomial one value.
var ParameterEvaluationOnSlots = parameterEvaluationOnSlotsThm{family.Add(registry.ProofEntry{
	Name: "ParameterEvaluationOnSlots",
	Key:  "prop_ac75fdf448aacf41",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:set(num). ∀p:((num→num)→A). ∀u v:(num→A).",
		Hypotheses: []string{
			"p∈polynomial_algebra(R,S)",
			"∀i:num. i∈S ⇒ u(i)=v(i)",
		},
		Conclusion: "polynomial_value(R,p,u)=polynomial_value(R,p,v)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[Nat]],
		p *Arrow[Fun[Nat, Nat], A],
		u, v *Arrow[Nat, A],
		poly, agree Fact,
	) {
		support := a.TermAs[Set[Fun[Nat, Nat]]]("fun_support(R.zero,p)")
		inside := a.Have(
			"the polynomial is supported on monomials of the variables of S",
			"fun_support(R.zero,p) ⊆ monomials(S)",
			By(poly, pa.PolynomialAlgebraMember.At(R, S, p)))
		monomials := a.Have(
			"each monomial of the support takes one value at the two points",
			"∀w:(num → num). w ∈ fun_support(R.zero, p) ⇒ monomial_eval(R, u, w) = monomial_eval(R, v, w)",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Nat, Nat]]()
				member := b.Assume()
				variables := b.Have(
					"the monomial uses variables of S alone",
					"fun_support(0,w) ⊆ S",
					By(inside, member, set_basic.SubsetDef, pa.MonomialsMember.At(S, w)))
				b.Show(
					"its factors agree at the two points",
					Simp(Fwd(pv.MonomialEvalDef)),
					BySets(
						Normalized,
						agree,
						variables,
						finite_sum.ModuleSumCongruence.At(b.TermAs[Op[A]]("R.mul"), b.TermAs[A]("R.one"),
							b.TermAs[Set[Nat]]("fun_support(0,w)"),
							b.TermAs[Fun[Nat, A]]("λi:num. monoid_pow(R.mul,R.one,u(i),w(i))"),
							b.TermAs[Fun[Nat, A]]("λi:num. monoid_pow(R.mul,R.one,v(i),w(i))"))))
			}))
		a.Show(
			"the two values sum the same coefficients times the same monomial values",
			Simp(Fwd(PolynomialValueDef), Fwd(pv.PolynomialAlgebraEvalDef)),
			By(
				monomials,
				finite_sum.ModuleSumCongruence.At(a.TermAs[Op[A]]("R.add"), a.TermAs[A]("R.zero"), support,
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λw:(num → num). p(w) * monomial_eval(R,u,w)"),
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λw:(num → num). p(w) * monomial_eval(R,v,w)"))))
	}),
})}
