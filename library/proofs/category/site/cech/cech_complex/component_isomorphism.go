package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// cechComponentIsomorphism — restriction to the components of a
// decomposition, padded with zeros elsewhere, identifies a degree of the
// Čech complex with the product of the section modules over the
// components: evaluation at a component is linear, a cochain is determined
// by its values at the components, and any values there extend to a
// cochain.
var cechComponentIsomorphism = cechComponentIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "cechComponentIsomorphism",
	Key:  "prop_b605f29f831f1223",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C, S, n, N)",
		},
		Conclusion: "module_isomorphism(R, «degree», «components», «evaluate»)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "site_cech_terms(C, F, res, S, n)"},
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
			{Name: "degree", Text: "complex_module(site_cech_complex(R, C, F, res, S), n)"},
			{Name: "components", Text: "indexed_product_module(N, «factor»)"},
			{Name: "evaluate", Text: "λα:(prod(num, num → prod(M, M)) → D). λc:prod(num, num → prod(M, M)). " +
				"    COND(c ∈ N, α(c), «factor»(c).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"the module presheaf",
			"the family of morphisms",
			"the decomposition")
		tuples := b.Have(
			"the components are tuples",
			"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ t ∈ overlap_tuples(C, S, n)",
			BySets(parts[2], OverlapDecompositionDef.At(C, S, n, N), set_basic.SubsetDef))
		evaluations := b.Have(
			"evaluation at each component is linear",
			Statement{
				Binders:    "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{"t ∈ N"},
				Conclusion: "module_homomorphism(R, " +
					"    «degree», " +
					"    «factor»(t), " +
					"    λα:(prod(num, num → prod(M, M)) → D). α(t))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Show(
					"a component is a tuple of degree n, where evaluation is linear",
					By(parts[0], parts[1], c.Assume(), tuples.At(t), CechEvaluationLinear.At(R, C, F, res, S, n, t)))
			}))
		carrier := b.Have(
			"the degree's carrier is the cochains of degree n",
			"«degree».carrier = «terms»",
			By(CechDegreeOperations.At(R, C, F, res, S, n)))
		determined := b.Have(
			"cochains agreeing at the components are equal",
			Statement{
				Binders: "∀α β:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"α ∈ «degree».carrier",
					"β ∈ «degree».carrier",
					"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ α(t) = β(t)",
				},
				Conclusion: "α = β",
			},
			By(parts[2], carrier, CechComponentsDetermine))
		attained := b.Have(
			"values in the sections at the components extend to a cochain",
			Statement{
				Binders: "∀v:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ v(t) ∈ «factor»(t).carrier",
				},
				Conclusion: "∃w:(prod(num, num → prod(M, M)) → D). " +
					"    w ∈ «degree».carrier ∧ (∀t:prod(num, num → prod(M, M)). t ∈ N ⇒ w(t) = v(t))",
			},
			By(carrier, parts[1], parts[2], site.ModulePresheafSets.Read(parts[0]), CechExtendComponentValues))
		b.Show(
			"restriction to the components identifies the degree with their product",
			By(
				parts[0],
				parts[1],
				evaluations,
				determined,
				attained,
				CechDegreeModuleOn.At(R, C, F, res, S, n),
				function_module.IndexedRestrictionIsomorphism.At(R,
					b.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«degree»"),
					N,
					b.TermAs[Fun[overlapTuple, ModuleOps[B, D]]]("«factor»"))))
	}),
})}
