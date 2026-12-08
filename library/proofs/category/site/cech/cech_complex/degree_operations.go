// degree_operations.go — a degree of the Čech complex as a module: its
// carrier is the cochains of that degree and its operations are computed at
// each tuple; a cocycle is a cochain of its degree.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/registry"
)

// CechDegreeOperations — a degree of the Čech complex has the natural
// cochains of that degree as carrier, and its zero, sum, negative and
// scalar multiple are computed at each tuple of the degree in the module
// of sections over the tuple's source.
var CechDegreeOperations = cechDegreeOperationsThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeOperations",
	Key:  "prop_62bfbd0d28d2aefd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num.",
		Conclusion: "«degree».carrier = site_cech_terms(C, F, res, S, n) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). «degree».zero(t) = «factor»(t).zero) ∧ " +
			"(∀t:prod(num, num → prod(M, M)). " +
			"    t ∈ overlap_tuples(C, S, n) ⇒ " +
			"    (∀α β:(prod(num, num → prod(M, M)) → D). " +
			"        «degree».add(α, β)(t) = «factor»(t).add(α(t), β(t))) ∧ " +
			"    (∀α:(prod(num, num → prod(M, M)) → D). «degree».neg(α)(t) = «factor»(t).neg(α(t))) ∧ " +
			"    (∀r:B. ∀α:(prod(num, num → prod(M, M)) → D). " +
			"        «degree».smul(r, α)(t) = «factor»(t).smul(r, α(t))))",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
			{Name: "degree", Text: "complex_module(site_cech_complex(R, C, F, res, S), n)"},
			{Name: "all", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D], S *Expr[Set[M]], n *Expr[Nat]) {
		b.Do(SplitConjAll(
			Case(
				"the degree has the natural cochain carrier",
				By(
					SiteCechDegreeModule.At(R, C, F, res, S, n),
					module_record.RestrictModuleDef,
					module_record.ModCarrierDef)),
			Case(
				"zero is the coordinate zero",
				By(
					SiteCechDegreeModule.At(R, C, F, res, S, n),
					module_record.RestrictModuleDef,
					function_module.IndexedProductModuleDef,
					module_record.ModZeroDef)),
			Case(
				"the active coordinate operations are the local section operations",
				Derive(func(c *Argument) {
					c.FixAs[overlapTuple]("t")
					valid := c.Assume()
					records := c.Have(
						"the degree reads the ambient record operations",
						"«degree» = "+
							"restrict_module(indexed_product_module(«all», «factor»), site_cech_terms(C, F, res, S, n))",
						By(SiteCechDegreeModule.At(R, C, F, res, S, n)))
					isDegree := c.Have(
						"the tuple records the given degree",
						"fst(t) = n",
						BySets(valid, OverlapTuplesDef.At(C, S, n)))
					active := c.Have(
						"the tuple is an ambient index",
						"t ∈ «all»",
						BySets(valid, isDegree))
					c.Show(
						"the packed operations evaluate at the given tuple",
						Simp(
							Fwd(records),
							Fwd(module_record.RestrictModuleDef),
							Fwd(function_module.IndexedProductModuleDef),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef),
							Fwd(module_record.ModSmulDef)),
						By(active))
				})),
		))
	}),
})}

// CechDegreeModuleOn — Each degree of the Čech complex is a module.
var CechDegreeModuleOn = cechDegreeModuleOnThm{family.Add(registry.ProofEntry{
	Name: "CechDegreeModuleOn",
	Key:  "prop_e532ebfca6422d2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num.",
		Hypotheses: []string{"module_site_presheaf(R, C, F, res)", "S ⊆ C.morphisms"},
		Conclusion: "module_on(R, complex_module(site_cech_complex(R, C, F, res, S), n))",
		Abbrev: Abbrev{
			{Name: "ambient", Text: "indexed_product_module( " +
				"    {t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}, " +
				"    λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)))"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D], S *Expr[Set[M]], n *Expr[Nat], given Fact) {
		b.Show(
			"a submodule with the restricted record is a module",
			By(
				given,
				SiteCechAmbientModule.At(R, C, F, res, S),
				SiteCechDegreeModule.At(R, C, F, res, S, n),
				CechDegreeSubmodule.At(R, C, F, res, S, n),
				submodule.SubmoduleModuleOn.At(R, b.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("«ambient»"),
					b.TermAs[Set[Fun[overlapTuple, D]]]("site_cech_terms(C, F, res, S, n)"))))
	}),
})}

// CechCocycleTerms — a cocycle of the Čech complex is a cochain of its degree.
var CechCocycleTerms = cechCocycleTermsThm{family.Add(registry.ProofEntry{
	Name: "CechCocycleTerms",
	Key:  "prop_30d849f9c6c1d5f7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{"α ∈ cocycles(site_cech_complex(R, C, F, res, S), n)"},
		Conclusion: "α ∈ site_cech_terms(C, F, res, S, n)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		n *Expr[Nat],
		α *Arrow[overlapTuple, D],
		given Fact,
	) {
		terms := b.Have(
			"a cocycle lies in the corresponding term of the complex",
			"α ∈ site_cech_complex(R, C, F, res, S).terms(n)",
			BySets(given, At(cochain_complex.CocyclesDef, b.Term("site_cech_complex(R, C, F, res, S)"), n)))
		b.Show(
			"read the term of the Čech complex as the presheaf cochains",
			By(b.Simplified(terms, Fwd(SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef))))
	}),
})}
