package multivariate_rational_function

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialFractionZero follows by applying the coefficient embedding
// to zero and using preservation of zero by ring homomorphisms.
var PolynomialFractionZero = polynomialFractionZeroThm{family.Add(registry.ProofEntry{
	Name: "PolynomialFractionZero",
	Key:  "prop_8971b2a7ce2c76e8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀n:num.",
		Hypotheses: []string{
			"field_on(F)",
		},
		Conclusion: "polynomial_fraction(F, n, polynomial_algebra_const(field_ring(F), F.zero)) = " +
			"multivariate_rational_field(F, n).zero",
	},
		func(a *Argument, F *Expr[FieldOps[A]], n *Expr[Nat], h field.FieldFact[on.F]) {
			hom := a.Have(
				"The constants map into the rational function field by a ring homomorphism",
				"ring_homomorphism(field_ring(F), "+
					"    field_ring(multivariate_rational_field(F, n)), "+
					"    rational_function_constant(F, n))",
				By(h, At(RationalField.Inst[A](), F, n)))
			a.Show(
				"The constant map carries zero to zero",
				By(
					ring_homomorphism.MapZero.Read(hom),
					field.FieldRingDef,
					At(rationalConstantDef.Inst[A](), F, n, a.TermAs[A]("F.zero"))))
		}),
})}

// ConstantFractionNonzero embeds a nonzero coefficient as a nonzero
// rational function. The coefficient homomorphism reflects zero by injectivity.
var ConstantFractionNonzero = constantFractionNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ConstantFractionNonzero",
	Key:  "prop_a0bd343b96f1a567",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"x ∈ F.carrier",
			"x ≠ F.zero",
		},
		Conclusion: "«constant» ∈ multivariate_rational_field(F, n).carrier ∧ " +
			"«constant» ≠ multivariate_rational_field(F, n).zero",
		Abbrev: Abbrev{
			{Name: "constant", Text: "polynomial_fraction(F, n, polynomial_algebra_const(field_ring(F), x))"},
		},
	}, func(a *Argument, F field.FieldFact[on.F], n *Expr[Nat], x *Member[A, on.F], nonzero Fact) {
		embedding := a.Conjuncts(
			RationalField.Read(F).At(n),
			"The rational functions form a field",
			"The coefficient map is a ring homomorphism",
			"The coefficient map is injective")
		hom, injective := embedding[1], embedding[2]
		a.Show(
			"The image belongs to the field and only the image of zero vanishes",
			By(
				x,
				nonzero,
				injective,
				At(ring_homomorphism.MapIn.Read(hom), x),
				At(ring_homomorphism.ZeroIffImageZero.Read(hom), x),
				field.FieldRingDef,
				rationalConstantDef.At(a.TermAs[FieldOps[A]]("F"), n, x)))
	}),
})}
