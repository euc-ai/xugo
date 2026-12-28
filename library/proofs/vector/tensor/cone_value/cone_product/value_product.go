package cone_product

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueProduct — the product of two contexts is a context; its value at every positive radius
// is the sum of theirs, and so is its cone value. ν is the logarithm of an absolute value, so the
// product is a context (ConeProductContext). From a level of C, of D and of the product on, the
// three truncations are contexts, and at every radius the value of the product truncated at the
// level is the sum of those of C and D (ConeProductLevelValue); values that add from some level on
// add at every positive radius and in the limit (cone_value.ConeValueLevelSum).
var ConeValueProduct = coneValueProductThm{family.Add(registry.ProofEntry{
	Name: "ConeValueProduct",
	Key:  "prop_65cf58d1cb96d957",
	Reading: "The product of two contexts, the variables and legs of the " +
		"second numbered after the first's, is a context; its value at every " +
		"positive radius is the sum of theirs, and so is its cone value.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
		},
		Conclusion: "cone_context_on(K, ν, cone_product(K, C, D)) ∧ " +
			"(∀r:real. " +
			"    &0 < r ⇒ " +
			"    cone_rear_value(K, p, cone_product(K, C, D), r) = " +
			"    cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)) ∧ " +
			"cone_value(K, p, cone_product(K, C, D)) = cone_value(K, p, C) + cone_value(K, p, D)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		left, right cone_context.ConeContextFact[on.K],
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		product := a.Have(
			"the product of the two contexts is a context, ν being the logarithm of an absolute value",
			"cone_context_on(K, ν, cone_product(K, C, D))",
			By(valuation, left, right, At(ConeProductContext, K, ν, C, D)))
		_, levelsC := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(left), "N₁")
		_, levelsD := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(right), "N₂")
		_, levelsP := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(product), "N₃")
		levelSums := a.Have(
			"from the level N₁ + N₂ + N₃ on, at every positive radius, the "+
				"value of the product's truncation is the sum of those of C's and D's",
			Statement{
				Binders: "∀n:num. ∀r:real.",
				Hypotheses: []string{
					"N₁ + N₂ + N₃ ≤ n",
					"&0 < r",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_product(K, C, D)), r) = " +
					"cone_backed_value(K, p, cone_truncate(K, n, C), r) + " +
					"cone_backed_value(K, p, cone_truncate(K, n, D), r)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				r := b.FixAs[Real]("r")
				beyond := b.Assume()
				past := b.Have(
					"n is past the three levels",
					"N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n",
					ByArith(beyond))
				levels := b.Have(
					"so it is a level of C, of D and of the product",
					"cone_level(K, C, n) ∧ cone_level(K, D, n) ∧ cone_level(K, cone_product(K, C, D), n)",
					By(past, levelsC, levelsD, levelsP))
				b.Show(
					"where the product's value at r is the sum of theirs",
					By(functional, left, right, product, levels, At(ConeProductLevelValue, K, ν, p, C, D, n, r)))
			}))
		sums := a.Conjuncts(
			GroupPremises(
				functional,
				left,
				right,
				product,
				levelSums,
				At(
					cone_value.ConeValueLevelSum,
					K,
					ν,
					p,
					C,
					D,
					a.TermAs[ConeContext[A]]("cone_product(K, C, D)"),
					a.TermAs[Nat]("N₁ + N₂ + N₃"))),
			"so the product's value at every positive radius is the sum of theirs",
			"and so is its cone value")
		radiusSum, limitSum := sums[0], sums[1]
		a.Show(
			"the product is a context whose value at every positive "+
				"radius, and whose cone value, is the sum of theirs",
			By(product, radiusSum, limitSum))
	}),
})}
