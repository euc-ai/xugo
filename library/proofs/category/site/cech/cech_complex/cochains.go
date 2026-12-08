// Coordinate modules and determination of a cochain by its component values.

package cech_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// SiteCechAmbientModule — All overlap tuples together index a product of section modules.
var SiteCechAmbientModule = siteCechAmbientModuleThm{family.Add(registry.ProofEntry{
	Name: "SiteCechAmbientModule", Key: "prop_f6fed89d6d825413",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M).",
		Hypotheses: []string{"module_site_presheaf(R, C, F, res)"},
		Conclusion: "module_on(R, «coordinates»)",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "{t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}"},
			{Name: "sections", Text: "λt:prod(num, num → prod(M, M)). F(overlap_source(C, t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		presheaf Fact,
	) {
		ring := site.ModulePresheafRing.Read(presheaf)
		sets := site.ModulePresheafSets.Read(presheaf).AsFact()
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		underlying := a.Unfolded(sets, site.SitePresheafDef)
		factors := a.Have(
			"the source of each tuple is an object, so its sections form a module",
			"∀t:prod(num, num → prod(M, M)). t ∈ «tuples» ⇒ module_on(R, F(overlap_source(C, t)))",
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				b.Show(
					"apply the presheaf's module law at the source",
					BySets(
						b.Assume(),
						underlying,
						OverlapSourceObject.At(C, S, b.TermAs[Nat]("fst(t)"), t),
						modules.At(b.TermAs[A]("overlap_source(C, t)"))))
			}))
		a.Show(
			"take the indexed product over those tuples",
			By(
				ring,
				factors,
				function_module.IndexedProductModule.At(
					R,
					a.TermAs[Set[overlapTuple]]("«tuples»"),
					a.TermAs[Fun[overlapTuple, ModuleOps[B, D]]]("«sections»"))))
	}),
})}

// SiteCechDegreeModule — In each degree the complex restricts the ambient operations to the natural cochains.
var SiteCechDegreeModule = siteCechDegreeModuleThm{family.Add(registry.ProofEntry{
	Name: "SiteCechDegreeModule",
	Key:  "prop_b6461e695da4e6d6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀n:num.",
		Conclusion: "complex_module(site_cech_complex(R, C, F, res, S), n) = " +
			"restrict_module(«coordinates», site_cech_terms(C, F, res, S, n))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			S *Expr[Set[M]],
			n *Expr[Nat],
		) {
			a.Show(
				"the complex and the restriction have identical operations and carrier",
				Simp(
					Fwd(SiteCechComplexDef),
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(module_record.RestrictModuleDef)),
				Refl(),
			)
		}),
})}

// CechComponentsDetermine — Two cochains agreeing on the components of a decomposition coincide.
var CechComponentsDetermine = cechComponentsDetermineThm{family.Add(registry.ProofEntry{
	Name: "CechComponentsDetermine", Key: "prop_fe1489b846f5e273",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀p:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"∀α β:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"overlap_decomposition(C, S, p, N)",
			"α ∈ «cochains»",
			"β ∈ «cochains»",
			"∀c:prod(num, num → prod(M, M)). c ∈ N ⇒ α(c) = β(c)",
		},
		Conclusion: "α = β",
		Abbrev:     Abbrev{{Name: "cochains", Text: "site_cech_terms(C, F, res, S, p)"}},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		p *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		α, β *Arrow[overlapTuple, D],
		decomposition, alpha, beta, agree Fact,
	) {
		alphaLaws := a.Conjuncts(
			a.Unfolded(alpha, SiteCechTermsDef),
			"α is a normalized family of sections",
			"α commutes with restriction")
		betaLaws := a.Conjuncts(
			a.Unfolded(beta, SiteCechTermsDef),
			"β is a normalized family of sections",
			"β commutes with restriction")
		components := a.Conjuncts(
			a.Unfolded(decomposition, OverlapDecompositionDef),
			"components are tuples",
			"each tuple factors through a unique component")
		everywhere := a.Have(
			"every tuple reads the restriction of a component value",
			"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, p) ⇒ α(t) = β(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				tuple := b.Assume()
				c, k, factor := b.Obtain2As[overlapTuple, M](
					"choose a component and its factorization morphism",
					"∃c:prod(num, num → prod(M, M)). ∃k:M. "+
						"    c ∈ N ∧ k ∈ C.morphisms ∧ C.target(k) = overlap_source(C, c) ∧ t = overlap_pull(C, c, k)",
					By(components[1].At(t), tuple))
				b.Show(
					"the common value at c restricts along k to both values at t",
					BySets(alphaLaws[1].At(c, k), betaLaws[1].At(c, k), agree.At(c), components[0], factor))
			}))
		a.Show(
			"normalization fixes the values off the overlap tuples",
			By(
				alphaLaws[0],
				betaLaws[0],
				everywhere,
				indexed_functions.IndexedFunctionsExtensional.At(
					a.TermAs[Set[overlapTuple]]("overlap_tuples(C, S, p)"),
					a.TermAs[Fun[overlapTuple, D]]("λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)).zero"),
					a.TermAs[Fun2[overlapTuple, D, Bool]](
						"λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)).carrier"),
					α,
					β)))
	}),
})}
