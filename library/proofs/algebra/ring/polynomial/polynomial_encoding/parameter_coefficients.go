package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	fm "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ParameterCoefficientFamily — a polynomial over a subring admitting a
// polynomial lift gives a polynomial over the scalar polynomials in the
// parameters, whose coefficients give each coefficient of that lift after
// evaluating the parameters.
var ParameterCoefficientFamily = parameterCoefficientFamilyThm{family.Add(registry.ProofEntry{
	Name: "ParameterCoefficientFamily",
	Key:  "prop_3c0a0e177a1f6963",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "univar", Text: "polynomial_ring(restrict_ring(R, k))"},
			{Name: "M", Text: "restrict_module(regular_module(R), B)"},
			{Name: "N", Text: "restrict_module(regular_module(R), k)"},
			{Name: "const", Text: "λc:A. vec_scalar_mul(R.mul, c, basis_vector(R.zero, R.one, 0))"},
			{Name: "coeff", Text: "λj:num. λm:(num → num). h(P(m), j)"},
			{Name: "atParameters", Text: "λx:(num → A). polynomial_value(restrict_ring(R, B), P, x)"},
		},
		Binders: "∀R:ring_ops(A). ∀k B:set(A). ∀h:(A → num → A). ∀S:set(num). ∀P:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"subring(R, k)",
			"subring(R, B)",
			"k ⊆ B",
			"module_on(restrict_ring(R, k), «M»)",
			"ring_homomorphism(restrict_ring(R, B), «univar», h)",
			"∀c:A. c ∈ k ⇒ h(c) = «const»(c)",
			"P ∈ polynomial_algebra(restrict_ring(R, B), S)",
		},
		Conclusion: "«coeff» ∈ " +
			"polynomial_ring(polynomial_algebra_ring(restrict_ring(R, k), S)).carrier ∧ " +
			"(∀x:(num → A). ∀j:num. " +
			"    (∀i:num. i ∈ S ⇒ x(i) ∈ k) ⇒ " +
			"    polynomial_value(restrict_ring(R, k), «coeff»(j), x) = h(«atParameters»(x), j))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k, B *Expr[Set[A]],
		h *Arrow[A, Fun[Nat, A]],
		S *Expr[Set[Nat]],
		P *Arrow[Fun[Nat, Nat], A],
		ring, sub, baseRing, kB, moduleOn, hom, constant, poly Fact,
	) {
		type mon = Fun[Nat, Nat]
		K := a.TermAs[RingOps[A]]("restrict_ring(R, k)")
		base := a.TermAs[RingOps[A]]("restrict_ring(R, B)")
		u := a.TermAs[RingOps[Fun[Nat, A]]]("«univar»")
		sup := a.TermAs[Set[mon]]("fun_support(R.zero, P)")
		zero := a.TermAs[A]("R.zero")
		ops := a.Have(
			"the rings use the scalar and base carriers with the original zero",
			"restrict_ring(R, k).carrier = k ∧ "+
				"restrict_ring(R, B).carrier = B ∧ "+
				"restrict_ring(R, k).zero = R.zero ∧ "+
				"restrict_ring(R, B).zero = R.zero",
			Simp(Fwd(mr.RestrictRingDef)),
			Basic())
		support := a.Have(
			"only finitely many source monomials have nonzero coefficients",
			"finite(fun_support(R.zero, P)) ∧ (∀m:(num → num). P(m) ∈ B)",
			By(
				ops,
				poly,
				pa.PolynomialAlgebraDef.At(base, S),
				fm.FiniteSuppMember.At(zero, B, a.TermAs[Set[mon]]("monomials(S)"), P)))
		kk := a.Have(
			"the scalars lie in themselves",
			"k ⊆ k",
			BySets())
		rows := a.Have(
			"each lifted coefficient is represented by a scalar polynomial in the parameters",
			"∀j:num. "+
				"    «coeff»(j) ∈ polynomial_algebra(restrict_ring(R, k), S) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀i:num. i ∈ S ⇒ x(i) ∈ k) ⇒ "+
				"        h(«atParameters»(x), j) = polynomial_value(restrict_ring(R, k), «coeff»(j), x))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				q := b.TermAs[Fun[A, A]]("λz:A. h(z, j)")
				linear := b.Have(
					"the j-th coefficient of the lift is scalar-linear",
					"module_homomorphism(restrict_ring(R, k), «M», «N», λz:A. h(z, j))",
					By(ring, sub, kB, moduleOn, hom, constant, At(pe.LiftCoefficientLinear, R, k, B, h, j)))
				b.Show(
					"apply the linear coefficient theorem to this lift",
					By(
						ring,
						sub,
						baseRing,
						kB,
						kk,
						poly,
						linear,
						At(coefficientwiseLinearEvaluation, R, k, B, k, q, S, P)))
			}))
		exists := a.Have(
			"every lifted scalar coefficient is supported below some index",
			"∀m:(num → num). m ∈ fun_support(R.zero, P) ⇒ ∃n:num. vec⟨n⟩(R.zero, h(P(m)))",
			Derive(func(b *Argument) {
				m := b.FixAs[mon]("m")
				b.Assume()
				v := b.TermAs[Fun[Nat, A]]("h(P(m))")
				value := b.Have(
					"each lifted scalar is a univariate polynomial",
					"polynomial_over(R.zero, k, h(P(m)))",
					BySets(ops, support, hom, rh.MapIn.At(base, u, h, P.Apply(m)), polynomial.PolynomialRingDef.At(K)))
				b.Show(
					"a polynomial is eventually zero",
					By(value, polynomial.PolynomialOverDef.At(zero, k, v)))
			}))
		length, bounds := a.ObtainAs[Fun[mon, Nat]](
			"choose an index bound for each used monomial",
			"∃l:((num → num) → num). ∀m:(num → num). m ∈ fun_support(R.zero, P) ⇒ vec⟨l(m)⟩(R.zero, h(P(m)))",
			By(
				exists,
				functions.ChooseOn.At(
					a.TermAs[Fun[mon, Fun[Nat, Bool]]]("λm:(num → num). λn:num. vec⟨n⟩(R.zero, h(P(m)))"), sup)),
			Named("l"))
		hzero := a.Have(
			"the lift sends zero to the zero coefficient sequence",
			"h(R.zero) = vec_zero(R.zero)",
			By(ops, hom, rh.MapZero.At(base, u, h), polynomial.PolynomialRingDef.At(K)))
		cutoff := a.Have(
			"the sum of the individual bounds is a common cutoff",
			"∃N:num. ∀j:num. N ≤ j ⇒ «coeff»(j) = λm:(num → num). R.zero",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Nat]("nat_sum(fun_support(R.zero, P), l)"))
				j := b.FixAs[Nat]("j")
				large := b.Assume()
				b.Do(Funext())
				m := b.FixAs[mon]("m")
				b.Cases(b.TermAs[Bool]("m ∈ fun_support(R.zero, P)"))
				b.When(
					"at a used monomial its individual cutoff is no larger",
					func(d *Argument, used Fact) {
						le := d.Have(
							"the chosen cutoff is bounded by their finite sum",
							"l(m) ≤ j",
							ByArith(large, support, used, nat_sum.TermLeSum.At(length, sup, m)))
						d.Show(
							"the coefficient vanishes above its cutoff",
							By(
								bounds.At(m),
								used,
								le,
								At(vec_space.VecDef, zero, d.TermAs[Nat]("l(m)"), d.TermAs[Fun[Nat, A]]("h(P(m))"))))
					})
				b.Otherwise(
					"off the support the lift is zero",
					func(d *Argument, unused Fact) {
						empty := d.Have(
							"the original coefficient vanishes",
							"P(m) = R.zero",
							BySets(unused, functions.FunSupportDef.At(zero, P)))
						d.Show(
							"the zero polynomial has only zero coefficients",
							By(empty, hzero, vec_space.VecZeroDef.At(zero, j)))
					})
			}))
		a.Show(
			"the coefficient polynomials are uniform in the parameters and vanish beyond one cutoff",
			By(
				rows,
				cutoff,
				ops,
				polynomial.PolynomialRingCarrier.At(
					a.TermAs[RingOps[Fun[mon, A]]]("polynomial_algebra_ring(restrict_ring(R, k), S)"),
					a.TermAs[Fun[Nat, Fun[mon, A]]]("«coeff»")),
				pa.PolynomialAlgebraRingDef.At(K, S),
				fm.FunZeroDef))
	}),
})}
