package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	mh "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// BasisCoordinateOfParametricPolynomial — the coordinate of a chart-valued
// polynomial at scalar parameters is the evaluation of the polynomial of its
// basis coordinates, with coefficients in the algebra's base ring.
var BasisCoordinateOfParametricPolynomial = basisCoordinateOfParametricPolynomialThm{family.Add(registry.ProofEntry{
	Name: "BasisCoordinateOfParametricPolynomial",
	Key:  "prop_3e68262cc3710e16",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "chartSpace", Text: "restrict_module(regular_module(R), U)"},
			{Name: "baseSpace", Text: "restrict_module(regular_module(R), B)"},
			{Name: "component", Text: "λz:A. " +
				"    module_basis_coordinates(restrict_ring(R, B), «chartSpace», E, z, e)"},
			{Name: "imagePoly", Text: "λm:(num → num). «component»(P(m))"},
		},
		Binders: "∀R:ring_ops(A). ∀k B U E:set(A). ∀e:A. ∀S:set(num). ∀P:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"subring(R, k)",
			"subring(R, B)",
			"subring(R, U)",
			"k ⊆ B",
			"B ⊆ U",
			"module_on(restrict_ring(R, B), «chartSpace»)",
			"module_basis(restrict_ring(R, B), «chartSpace», E)",
			"finite(E)",
			"e ∈ E",
			"P ∈ polynomial_algebra(restrict_ring(R, U), S)",
		},
		Conclusion: "«imagePoly» ∈ polynomial_algebra(restrict_ring(R, B), S) ∧ " +
			"(∀x:(num → A). " +
			"    (∀i:num. i ∈ S ⇒ x(i) ∈ k) ⇒ " +
			"    «component»(polynomial_value(restrict_ring(R, U), P, x)) = " +
			"    polynomial_value(restrict_ring(R, B), «imagePoly», x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k, B, U, E *Expr[Set[A]],
		e *Expr[A],
		S *Expr[Set[Nat]],
		P *Arrow[Fun[Nat, Nat], A],
		ring, subs, subB, subU, kB, BU, moduleOn, basis, finite, member, poly Fact,
	) {
		base := a.TermAs[RingOps[A]]("restrict_ring(R, B)")
		M := a.TermAs[mr.ModuleOps[A, A]]("«chartSpace»")
		N := a.TermAs[mr.ModuleOps[A, A]]("«baseSpace»")
		linear := a.TermAs[Fun[A, A]]("«component»")
		overBase := a.Have(
			"a basis coordinate is linear over the base ring",
			"module_homomorphism(restrict_ring(R, B), «chartSpace», «baseSpace», «component»)",
			By(
				moduleOn,
				finite,
				basis,
				member,
				mr.RegularModuleRestrict.At(R, B),
				At(module_dimension.BasisCoordinateLinear, base, M, E, e)))
		overScalars := a.Have(
			"restricting scalars gives linearity over the parameter ring",
			"module_homomorphism(restrict_ring(R, k), «chartSpace», «baseSpace», «component»)",
			By(overBase, subs, kB, mh.HomRestrictSubring.At(R, M, N, linear, B, k)))
		incl := a.Have(
			"the parameter ring lies in the chart",
			"k ⊆ U",
			BySets(kB, BU))
		a.Show(
			"apply the scalar-linear map to the coefficients",
			By(
				ring,
				subs,
				subU,
				subB,
				incl,
				kB,
				overScalars,
				poly,
				At(coefficientwiseLinearEvaluation, R, k, U, B, linear, S, P)))
	}),
})}
