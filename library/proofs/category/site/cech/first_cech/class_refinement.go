// class_refinement.go — refining the covering family of a first Čech cocycle.
// A refinement of S by T reads a cochain of S at the refined tuples of T.
// Refining a cocycle keeps it a cocycle and its class: any two refinements
// of one family agree on cohomology, and refining along a composite is
// refining twice. Refining commutes with a map of coefficients and carries
// the augmentation of a section to its augmentation.

package first_cech

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

// CechRefinementCoset — refinement carries a 1-cocycle to a 1-cocycle, and
// its induced map on first cohomology carries the cocycle's class to the
// refined cocycle's class.
var CechRefinementCoset = cechRefinementCosetThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementCoset",
	Key:  "prop_1d940a25d28325ba",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S T:set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"T⊆C.morphisms",
			"site_refinement(C,S,T,ρ)",
			"c∈cocycles(«source»,1)",
		},
		Conclusion: "«pull»(ρ,c)∈cocycles(«target»,1) ∧ " +
			"cohomology_map(«target»,«maps»(ρ),1,«source coset»(c))=«target coset»(«pull»(ρ,c))",
		Abbrev: Abbrev{
			{Name: "source", Text: "site_cech_complex(R,C,F,res,S)"},
			{Name: "target", Text: "site_cech_complex(R,C,F,res,T)"},
			{Name: "pull", Text: "λρ:(M→prod(M,M)). site_cech_refinement(C,F,T,ρ)"},
			{Name: "maps", Text: "λρ:(M→prod(M,M)). λn:num. «pull»(ρ)"},
			{Name: "source coset", Text: "λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«source».add,c,coboundaries(«source»,1))"},
			{Name: "target coset", Text: "λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«target».add,c,coboundaries(«target»,1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«source»")
		W := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«target»")
		f := b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«maps»(ρ)")
		one := b.Ctx().Nat(1)
		complexes := b.Have(
			"both Čech complexes are cochain complexes",
			"cochain_complex(R,«source») ∧ cochain_complex(R,«target»)",
			By(
				given,
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, F, res, T)))
		mapFact := b.Have(
			"refinement is a cochain map",
			"cochain_map(R,«source»,«target»,«maps»(ρ))",
			By(given, cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, ρ)))
		b.Show(
			"the cochain map takes a cocycle and its coset to the pulled cocycle and its coset",
			By(
				given,
				complexes,
				mapFact,
				cochain_complex.CochainMapCocycles.At(R, Q, W, f, one),
				cochain_complex.CohomologyMapCoset.At(R, Q, W, f, one, c)))
	}),
})}

// cechRefinementCosetsAgree — two refinements of one family into another
// give the same class on first cohomology, being homotopic.
var cechRefinementCosetsAgree = cechRefinementCosetsAgreeThm{family.Add(registry.ProofEntry{
	Name: "cechRefinementCosetsAgree",
	Key:  "prop_a708bce6d80589a1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S T:set(M). " +
			"∀ρ σ:(M→prod(M,M)). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{"module_site_presheaf(R,C,F,res)", "S⊆C.morphisms", "T⊆C.morphisms",
			"site_refinement(C,S,T,ρ)", "site_refinement(C,S,T,σ)", "c∈cocycles(«source»,1)"},
		Conclusion: "«target coset»(«pull»(ρ,c))=«target coset»(«pull»(σ,c))",
		Abbrev: Abbrev{
			{Name: "source", Text: "site_cech_complex(R,C,F,res,S)"},
			{Name: "target", Text: "site_cech_complex(R,C,F,res,T)"},
			{Name: "pull", Text: "λρ:(M→prod(M,M)). site_cech_refinement(C,F,T,ρ)"},
			{Name: "maps", Text: "λρ:(M→prod(M,M)). λn:num. «pull»(ρ)"},
			{Name: "source coset", Text: "λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«source».add,c,coboundaries(«source»,1))"},
			{Name: "target coset", Text: "λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«target».add,c,coboundaries(«target»,1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, T *Expr[Set[M]],
		ρ, σ *Arrow[M, Prod[M, M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		one := b.Ctx().Nat(1)
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«source»")
		W := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«target»")
		f := b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«maps»(ρ)")
		g := b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]]("«maps»(σ)")
		complexes := b.Have(
			"both Čech complexes are cochain complexes",
			"cochain_complex(R,«source») ∧ cochain_complex(R,«target»)",
			By(
				given,
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, F, res, T)))
		maps := b.Have(
			"each refinement defines a cochain map",
			"cochain_map(R,«source»,«target»,«maps»(ρ)) ∧ cochain_map(R,«source»,«target»,«maps»(σ))",
			By(
				given,
				cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, ρ),
				cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, σ)))
		k, hom := b.ObtainAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
			"choose the homotopy between the two refinements",
			"∃k:(num→(prod(num,num→prod(M,M))→D)→(prod(num,num→prod(M,M))→D)). "+
				"    cochain_homotopy(R,«source»,«target»,«maps»(ρ),«maps»(σ),k)",
			By(given, cech_refinement.CechRefinement.At(R, C, F, res, S, T, ρ)))
		coset := b.TermAs[Set[Fun[overlapTuple, D]]]("«source coset»(c)")
		in := b.Have(
			"the cocycle's coset lies in cohomology",
			"«source coset»(c)∈cohomology(«source»,1)",
			By(given, complexes, cochain_complex.InCohomology.At(R, Q, b.Ctx().Nat(1), coset)))
		eq := b.Have(
			"homotopic maps give the same first cohomology class",
			"cohomology_map(«target»,«maps»(ρ),1,«source coset»(c))=cohomology_map( "+
				"    «target»,«maps»(σ),1,«source coset»(c))",
			By(
				in,
				complexes,
				maps,
				hom,
				cochain_complex.HomotopicSameCohomologyMap.At(R, Q, W, f, g, k, one, coset)))
		b.Show(
			"evaluate the maps on the source coset",
			By(
				eq,
				given,
				CechRefinementCoset.At(R, C, F, res, S, T, ρ, c),
				CechRefinementCoset.At(R, C, F, res, S, T, σ, c)))
	}),
})}

// cechCompositeRefinementCoset — refining a class twice is refining it
// along the composite refinement.
var cechCompositeRefinementCoset = cechCompositeRefinementCosetThm{family.Add(registry.ProofEntry{
	Name: "cechCompositeRefinementCoset",
	Key:  "prop_25c43ea2487ea634",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S T V:set(M). " +
			"∀ρ τ:(M→prod(M,M)). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"T⊆C.morphisms",
			"V⊆C.morphisms",
			"site_refinement(C,S,T,ρ)",
			"site_refinement(C,T,V,τ)",
			"c∈cocycles(«cech complex»(S),1)",
		},
		Conclusion: "site_refinement(C,S,V,«composition») ∧ " +
			"site_cech_refinement(C,F,V,«composition»,c)∈cocycles(«cech complex»(V),1) ∧ " +
			"cohomology_map(«cech complex»(V),λn:num. site_cech_refinement(C,F,V,τ),1,«coset»(T,site_cech_refinement(C,F,T,ρ,c)))=«coset»( " +
			"    V,site_cech_refinement(C,F,V,«composition»,c))",
		Abbrev: Abbrev{
			{Name: "composition", Text: "λh:M. «refined leg»(τ(h))"},
			{Name: "cech complex", Text: "site_cech_complex(R,C,F,res)"},
			{Name: "coset", Text: "λW:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech complex»(W).add,c,coboundaries(«cech complex»(W),1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, T, V *Expr[Set[M]],
		ρ, τ *Arrow[M, Prod[M, M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		category := b.Have(
			"the given site forms a category",
			"category(C)",
			By(
				given,
				site.ModuleSitePresheafDef.At(R, C, F, res),
				site.SitePresheafDef.At(C, b.TermAs[Fun[A, Set[D]]]("λU:A. F(U).carrier"), res)))
		composite := b.Have(
			"the composite is a refinement",
			"site_refinement(C,S,V,«composition»)",
			By(given, category, cech_refinement.CechRefinementCompose.At(C, F, S, T, V, ρ, τ)))
		inter := b.Have(
			"the first pullback is a cocycle",
			"site_cech_refinement(C,F,T,ρ,c)∈cocycles(«cech complex»(T),1)",
			By(given, CechRefinementCoset.At(R, C, F, res, S, T, ρ, c)))
		pulled := b.Have(
			"the pullback along the composite is the iterated pullback",
			"site_cech_refinement(C,F,V,τ,site_cech_refinement(C,F,T,ρ,c))=site_cech_refinement( "+
				"    C,F,V,«composition»,c)",
			By(given, category, cech_refinement.CechRefinementCompose.At(C, F, S, T, V, ρ, τ)))
		b.Show(
			"the induced map on the intermediate coset reads the composite pullback",
			By(
				given,
				composite,
				inter,
				pulled,
				At(
					CechRefinementCoset,
					R,
					C,
					F,
					res,
					T,
					V,
					τ,
					b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,T,ρ,c)"))))
	}),
})}

// firstCechRefinementCosetsCarry — equal refined cosets on one common
// refinement stay equal on any further refinement, whatever the refinement
// maps.
var firstCechRefinementCosetsCarry = firstCechRefinementCosetsCarryThm{family.Add(registry.ProofEntry{
	Name: "firstCechRefinementCosetsCarry",
	Key:  "prop_72b70222b2ef056d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S T V W:set(M). " +
			"∀ρ σ τ r₀ s₀:(M→prod(M,M)). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"S⊆C.morphisms",
			"T⊆C.morphisms",
			"V⊆C.morphisms",
			"W⊆C.morphisms",
			"site_refinement(C,S,V,ρ)",
			"site_refinement(C,T,V,σ)",
			"site_refinement(C,V,W,τ)",
			"site_refinement(C,S,W,r₀)",
			"site_refinement(C,T,W,s₀)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(T),1)",
			"«coset»(V,site_cech_refinement(C,F,V,ρ,c))=«coset»(V,site_cech_refinement(C,F,V,σ,d))",
		},
		Conclusion: "«coset»(W,site_cech_refinement(C,F,W,r₀,c))=«coset»(W,site_cech_refinement( " +
			"        C,F,W,s₀,d))",
		Abbrev: Abbrev{
			{Name: "coset", Text: "λY:set(M). λx:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(Y).add,x,coboundaries(«cech»(Y),1))"},
			{Name: "compose", Text: "λr:(M→prod(M,M)). λs:(M→prod(M,M)). λf:M. " +
				"    (fst(r(fst(s(f)))),C.compose(snd(r(fst(s(f)))),snd(s(f))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, T, V, W *Expr[Set[M]],
		ρ, σ, τ, r0, s0 *Arrow[M, Prod[M, M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the presheaf",
			"first cover arrows",
			"second cover arrows",
			"comparison cover arrows",
			"final cover arrows",
			"first comparison refinement",
			"second comparison refinement",
			"further refinement",
			"first final refinement",
			"second final refinement",
			"first cocycle",
			"second cocycle",
			"equality of the comparison cosets")
		presheaf, firstCoverArrows, secondCoverArrows, comparisonCoverArrows, finalCoverArrows, firstComparisonRefinement, secondComparisonRefinement, furtherRefinement, firstFinalRefinement, secondFinalRefinement, firstCocycle, secondCocycle, equalityComparisonCosets :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10],
			hypotheses[11],
			hypotheses[12]
		first := b.Have(
			"the first composite refinement gives the image of the first comparison coset",
			"site_refinement(C,S,W,«compose»(ρ,τ)) ∧ "+
				"cohomology_map(«cech»(W),λn:num. site_cech_refinement(C,F,W,τ),1,«coset»(V,site_cech_refinement(C,F,V,ρ,c)))=«coset»( "+
				"    W,site_cech_refinement(C,F,W,«compose»(ρ,τ),c))",
			By(
				presheaf,
				firstCoverArrows,
				comparisonCoverArrows,
				finalCoverArrows,
				firstComparisonRefinement,
				furtherRefinement,
				firstCocycle,
				cechCompositeRefinementCoset.At(R, C, F, res, S, V, W, ρ, τ, c)))
		second := b.Have(
			"the second composite refinement gives the image of the second comparison coset",
			"site_refinement(C,T,W,«compose»(σ,τ)) ∧ "+
				"cohomology_map(«cech»(W),λn:num. site_cech_refinement(C,F,W,τ),1,«coset»(V,site_cech_refinement(C,F,V,σ,d)))=«coset»( "+
				"    W,site_cech_refinement(C,F,W,«compose»(σ,τ),d))",
			By(
				presheaf,
				secondCoverArrows,
				comparisonCoverArrows,
				finalCoverArrows,
				secondComparisonRefinement,
				furtherRefinement,
				secondCocycle,
				cechCompositeRefinementCoset.At(R, C, F, res, T, V, W, σ, τ, d)))
		equal := b.Have(
			"the images of the comparison cosets agree",
			"«coset»(W,site_cech_refinement(C,F,W,«compose»(ρ,τ),c))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«compose»(σ,τ),d))",
			By(first, second, equalityComparisonCosets))
		firstComp := b.TermAs[Fun[M, Prod[M, M]]]("«compose»(ρ,τ)")
		secondComp := b.TermAs[Fun[M, Prod[M, M]]]("«compose»(σ,τ)")
		firstAgrees := b.Have(
			"the first final refinement gives the first composite coset",
			"«coset»(W,site_cech_refinement(C,F,W,r₀,c))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«compose»(ρ,τ),c))",
			By(
				presheaf,
				firstCoverArrows,
				finalCoverArrows,
				firstFinalRefinement,
				firstCocycle,
				first,
				cechRefinementCosetsAgree.At(R, C, F, res, S, W, r0, firstComp, c)))
		secondAgrees := b.Have(
			"the second final refinement gives the second composite coset",
			"«coset»(W,site_cech_refinement(C,F,W,s₀,d))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«compose»(σ,τ),d))",
			By(
				presheaf,
				secondCoverArrows,
				finalCoverArrows,
				secondFinalRefinement,
				secondCocycle,
				second,
				cechRefinementCosetsAgree.At(R, C, F, res, T, W, s0, secondComp, d)))
		b.Show(
			"both final refinements preserve the equality",
			By(equal, firstAgrees, secondAgrees))
	}),
})}

// CechMapRefinement — the Čech map of a map φ of presheaves commutes with
// refinement: mapping the pullback of a cochain along a refinement ρ of S by
// S' is pulling back its image. At a tuple of S' both sides apply φ, over the
// tuple's object, to the cochain at the refined tuple, a tuple of S of the
// same degree over the same object (OverlapRefineTuple); off the tuples both
// are the zero of the target.
var CechMapRefinement = cechMapRefinementThm{family.Add(registry.ProofEntry{
	Name: "CechMapRefinement",
	Key:  "prop_2b560f5acf7902b3",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀S S':set(M). " +
			"∀ρ:(M → prod(M, M)). " +
			"∀φ:(A → D → E). " +
			"∀α:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"category(C)",
			"S ⊆ C.morphisms",
			"site_refinement(C, S, S', ρ)",
		},
		Conclusion: "site_cech_map(C, G, S', φ, site_cech_refinement(C, F, S', ρ, α)) = " +
			"site_cech_refinement(C, G, S', ρ, site_cech_map(C, G, S, φ, α))",
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		G *Arrow[A, ModuleOps[B, E]],
		S, SPrime *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		φ *Arrow2[A, D, E],
		α *Arrow[overlapTuple, D],
		lawful, arrows, refines Fact,
	) {
		a.Show(
			"the two cochains agree tuple by tuple",
			Funext(),
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				b.Cases(b.Term("t ∈ overlap_tuples(C, S', fst(t))"))
				b.When(
					"a tuple of S'",
					func(c *Argument, tuple Fact) {
						degree := c.Have(
							"refining keeps the degree",
							"fst(overlap_refine(C, ρ, t)) = fst(t)",
							Simp(Fwd(cech_refinement.OverlapRefineDef), Fwd(pairs.Fst)),
							Refl())
						c.Show(
							"both sides apply φ, over the object of t, to α at the refined tuple",
							Simp(
								Fwd(cech_complex.SiteCechMapDef),
								Fwd(cech_refinement.SiteCechRefinementDef),
								Fwd(tuple),
								Fwd(degree)),
							By(
								tuple,
								lawful,
								arrows,
								refines,
								cech_refinement.OverlapRefineTuple.At(C, SPrime, S, ρ, c.TermAs[Nat]("fst(t)"), t)))
					})
				b.Otherwise(
					"off the tuples of S'",
					func(c *Argument, off Fact) {
						c.Show(
							"both sides are the zero of G over the object of t",
							Simp(Fwd(cech_complex.SiteCechMapDef), Fwd(cech_refinement.SiteCechRefinementDef), Fwd(off)),
							Basic())
					})
			}))
	}),
})}

// CechRefinementAugmentation — refinement carries the augmentation of a
// section to its augmentation.
var CechRefinementAugmentation = cechRefinementAugmentationThm{family.Add(registry.ProofEntry{
	Name: "CechRefinementAugmentation",
	Key:  "prop_b6dd78f25a4db3e5",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S T:set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀s:D.",
		Hypotheses: []string{"category(C)", "S⊆C.morphisms", "T⊆C.morphisms", "site_refinement(C,S,T,ρ)",
			"«old augmentation»∈site_cech_terms(C,F,res,S,0)"},
		Conclusion: "site_cech_refinement(C,F,T,ρ,«old augmentation»)=«new augmentation»",
		Abbrev: Abbrev{
			{Name: "old augmentation", Text: "site_cech_augmentation(C,F,res,S,s)"},
			{Name: "new augmentation", Text: "site_cech_augmentation(C,F,res,T,s)"},
			{Name: "u", Text: "λt:prod(num,num→prod(M,M)). overlap_refine(C,ρ,t)"},
			{Name: "member", Text: "λt:prod(num,num→prod(M,M)). fst(snd(t,0))"},
			{Name: "leg", Text: "λt:prod(num,num→prod(M,M)). snd(snd(t,0))"},
			{Name: "base", Text: "λt:prod(num,num→prod(M,M)). C.compose(«member»(t),«leg»(t))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		_ *Expr[D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the original arrows",
			"the refining arrows",
			"the refinement",
			"the original augmentation is a zero cochain")
		category2, originalArrows, refiningArrows, refinement :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		factors := b.Unfolded(refinement, site.SiteRefinementDef)
		inS := b.Unfolded(originalArrows, set_basic.SubsetDef)
		zero := b.Ctx().Nat(0)
		aug := b.TermAs[Fun[overlapTuple, D]]("«old augmentation»")
		b.Show(
			"refining augmented sections preserves the restriction from the base",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				direct := cech_refinement.CechRefinementAtDegree.At(C, F, res, S, T, ρ, zero, aug, t)
				c.Cases(c.Term("t∈overlap_tuples(C,T,0)"))
				c.When(
					"on an active zero tuple",
					func(d *Argument, in Fact) {
						geometry := d.Conjuncts(
							d.Have(
								"the image tuple is active on the original family",
								"«u»(t)∈overlap_tuples(C,S,0) ∧ overlap_source(C,«u»(t))=overlap_source(C,t)",
								By(
									category2,
									originalArrows,
									refiningArrows,
									refinement,
									in,
									cech_refinement.OverlapRefineTuple.At(C, T, S, ρ, zero, t))),
							"the original tuple is active",
							"the source is unchanged")
						condition := d.Have(
							"the stored degree includes its first entry",
							"0≤fst(t)",
							ByArith())
						factor := d.TermAs[M]("snd(ρ(«member»(t)))")
						oldM := d.TermAs[M]("fst(ρ(«member»(t)))")
						member := d.TermAs[M]("«member»(t)")
						leg := d.TermAs[M]("«leg»(t)")
						data := d.Have(
							"the overlap coordinates are a composable pair on the refining family",
							"«member»(t)∈T ∧ «leg»(t)∈C.morphisms ∧ C.target(«leg»(t))=C.source(«member»(t))",
							By(in, cech_complex.OverlapZeroTupleCoordinates.At(C, T, t)))
						split := d.Have(
							"the new covering member factors through the old member",
							"fst(ρ(«member»(t)))∈S ∧ "+
								"snd(ρ(«member»(t)))∈C.morphisms ∧ "+
								"C.source(snd(ρ(«member»(t))))=C.source(«member»(t)) ∧ "+
								"C.target(snd(ρ(«member»(t))))=C.source(fst(ρ(«member»(t)))) ∧ "+
								"C.compose(fst(ρ(«member»(t))),snd(ρ(«member»(t))))=«member»(t)",
							By(data, factors.At(member)))
						composite := d.Have(
							"the base composite stays the same",
							"«base»(«u»(t))=«base»(t)",
							Simp(Fwd(cech_refinement.OverlapRefineDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(condition)),
							By(data, split, inS.At(oldM), category.Assoc.Read(category2).AsFact().At(leg, factor, oldM)))
						pulled := d.Have(
							"the pulled augmentation evaluates at the original tuple",
							"site_cech_refinement(C,F,T,ρ,«old augmentation»,t)=«old augmentation»(«u»(t))",
							By(given, in, direct))
						original := d.Have(
							"the original augmentation is the restriction along the original base composite",
							"«old augmentation»(«u»(t))=res(«base»(«u»(t)),s)",
							Simp(Fwd(cech_complex.SiteCechAugmentationDef), Fwd(geometry[0])),
							Basic())
						newValue := d.Have(
							"the refined augmentation gives the restriction along its base composite",
							"«new augmentation»(t)=res(«base»(t),s)",
							Simp(Fwd(cech_complex.SiteCechAugmentationDef), Fwd(in)),
							Basic())
						d.Show(
							"the two augmentations are the same restriction",
							By(pulled, original, composite, newValue))
					})
				c.Otherwise(
					"outside degree zero",
					func(d *Argument, off Fact) {
						newValue := d.Have(
							"the refined augmentation takes zero off the degree",
							"«new augmentation»(t)=F(overlap_source(C,t)).zero",
							Simp(Fwd(cech_complex.SiteCechAugmentationDef), Fwd(off)),
							Basic())
						d.Show(
							"both normalized augmentations give the local zero",
							By(given, off, direct, newValue))
					})
			}))
	}),
})}

// FirstCechClassRefine — refining a covering 1-cocycle to another covering
// family keeps its class.
var FirstCechClassRefine = firstCechClassRefineThm{family.Add(registry.ProofEntry{
	Name: "FirstCechClassRefine",
	Key:  "prop_6154942ad19bbfda",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"site_refinement(C,S,T,ρ)",
			"c∈cocycles(«cech»(S),1)",
		},
		Conclusion: "site_cech_refinement(C,F,T,ρ,c)∈cocycles(«cech»(T),1) ∧ " +
			"«class»(T,site_cech_refinement(C,F,T,ρ,c))=«class»(S,c)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		ρ *Expr[Fun[M, Prod[M, M]]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module presheaf",
			"the base object",
			"the original cover",
			"the refining cover",
			"the refinement",
			"the given cocycle")
		coverage, modulePresheaf, baseObject, originalCover, refiningCover, refinement, givenCocycle :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"the two coverings consist of morphisms",
			"∀W:set(M). W∈J(U) ⇒ W⊆C.morphisms",
			Derive(func(d *Argument) {
				W := d.FixAs[Set[M]]("W")
				in := d.Assume()
				d.Show(
					"apply the covering arrow rule",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(e *Argument) {
						f := e.FixAs[M]("f")
						e.Show(
							"a covering arrow is a morphism",
							By(coverage, in, baseObject, e.Assume(), site.CoverageArrows.At(C, J, U, W, f)))
					}))
			}))
		id := b.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
		ref := b.Have(
			"the refining family refines itself by identities",
			"site_refinement(C,T,T,«identity refinement»)",
			By(
				siteCategory,
				refiningCover,
				arrows.At(T),
				cech_refinement.CechIdentityRefinement.At(C, F, res, T)))
		one := b.Ctx().Nat(1)
		T0 := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(T)")
		p := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,T,ρ,c)")
		cycle := b.Have(
			"refining carries the original cocycle to a cocycle",
			"site_cech_refinement(C,F,T,ρ,c)∈cocycles(«cech»(T),1)",
			By(
				modulePresheaf,
				originalCover,
				refiningCover,
				refinement,
				givenCocycle,
				arrows.At(S),
				arrows.At(T),
				CechRefinementCoset.At(R, C, F, res, S, T, ρ, c)))
		term := b.Have(
			"the pulled cocycle belongs to degree one",
			"site_cech_refinement(C,F,T,ρ,c)∈site_cech_terms(C,F,res,T,1)",
			By(cycle, cech_complex.CechCocycleTerms.At(R, C, F, res, T, one, p)))
		read := b.Have(
			"the identity refinement leaves the pulled cocycle fixed",
			"site_cech_refinement(C,F,T,«identity refinement»,site_cech_refinement(C,F,T,ρ,c))=site_cech_refinement( "+
				"    C,F,T,ρ,c)",
			By(
				siteCategory,
				refiningCover,
				arrows.At(T),
				term,
				cech_refinement.CechIdentityRefinement.At(C, F, res, T)))
		diff := b.Have(
			"the difference of the pulled cocycle with itself is a boundary",
			"«cech»(T).add(site_cech_refinement(C,F,T,ρ,c),«cech»(T).neg(site_cech_refinement(C,F,T,ρ,c)))∈coboundaries( "+
				"    «cech»(T),1)",
			By(
				modulePresheaf,
				refiningCover,
				arrows.At(T),
				cycle,
				cech_complex.SiteCechComplex.At(R, C, F, res, T),
				cochain_complex.CohomologyClassDifference.At(R, T0, b.Ctx().Nat(1), p, p)))
		merge := b.Have(
			"the common refining cover witnesses compatibility of the two representatives",
			"«compatible»(S,c,T,site_cech_refinement(C,F,T,ρ,c))",
			Derive(func(d *Argument) {
				d.Take(T)
				d.Take(ρ)
				d.Take(id)
				d.Show(
					"use the identical pulled cocycles",
					By(refiningCover, refinement, ref, read, diff))
			}))
		b.Show(
			"the refined cocycle represents the original class",
			By(given, cycle, merge, FirstCechClassEquality.At(R, C, J, F, res, U, S, T, c, p)))
	}),
})}
