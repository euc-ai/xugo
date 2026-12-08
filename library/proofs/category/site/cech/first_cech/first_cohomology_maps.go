// first_cohomology_maps.go — the map a map of presheaves of modules induces
// on first Čech cohomology. It sends the class of a covering cocycle to the
// class of the image cocycle, the images of two compatible cocycles being
// compatible; it is linear, the image of a cocycle being a cocycle and the
// map additive and homogeneous on cocycles, so it carries the first
// cohomology of an object into that of the target; and the map of a
// composite is the composite of the maps.

package first_cech

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstCohomologyMapClass — the map of first Čech cohomology induced by a
// map of presheaves sends the class of a cocycle to the class of its image
// cocycle.
var FirstCohomologyMapClass = firstCohomologyMapClassThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyMapClass",
	Key:  "prop_5b0c3641dac77e11",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀S:set(M). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
			"U∈C.objects",
			"S∈J(U)",
			"c∈cocycles(«cech»(S),1)",
		},
		Conclusion: "site_first_cohomology_map(R,C,J,G,r,U,φ,«class»(S,c))=«image class»(S,c)",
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
			{Name: "target", Text: "site_cech_complex(R,C,G,r)"},
			{Name: "image", Text: "λY:set(M). site_cech_map(C,G,Y,φ)"},
			{Name: "image class", Text: "λY:set(M). λd:(prod(num,num→prod(M,M))→D). " +
				"    site_cech_class(R,C,J,G,r,U,Y,«image»(Y,d))"},
			{Name: "images", Text: "{«image class»(Y,d):set(prod(set(M),(prod(num,num→prod(M,M))→E))) | " +
				"    Y:set(M),d:(prod(num,num→prod(M,M))→D) | " +
				"    (Y,d)∈«class»(S,c)}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the source presheaf",
			"the target presheaf",
			"the coefficient map",
			"the base object",
			"the given cover",
			"the given cocycle")
		coverage, baseObject, givenCover := hypotheses[0], hypotheses[4], hypotheses[5]
		cover := b.Have(
			"the cover consists of site arrows",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"the given cover consists of site morphisms",
					By(coverage, baseObject, givenCover, e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(S)")
		T := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«target»(S)")
		f := b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("λn:num. «image»(S)")
		img := b.Have(
			"the coefficient image is a first cocycle on its cover",
			"«image»(S,c)∈cocycles(«target»(S),1)",
			By(
				given,
				cover,
				cech_complex.CechCochainMap.At(R, C, F, res, G, r, S, φ),
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, G, r, S),
				cochain_complex.CochainMapCocycles.At(R, Q, T, f, b.Ctx().Nat(1))))
		own := b.Have(
			"the original cocycle is a representative of its class",
			"(S,c)∈«class»(S,c)",
			By(given, FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, S, c)))
		all := b.Have(
			"the images of all representatives give the same class",
			Statement{
				Binders: "∀Y:set(M). ∀d:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"(Y, d) ∈ «class»(S, c)",
				},
				Conclusion: "«image class»(Y, d) = «image class»(S, c)",
			},
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				d := e.FixAs[Fun[overlapTuple, D]]("d")
				in := e.Assume()
				rep := e.Have(
					"the representative is a compatible covering cocycle",
					"Y∈J(U) ∧ d∈cocycles(«cech»(Y),1) ∧ «compatible»(S,c,Y,d)",
					By(in, FirstCechClassMembership.At(R, C, J, F, res, U, S, Y, c, d)))
				mapped := e.Have(
					"the mapped representative is still a first cocycle in the image class",
					"«image»(Y,d)∈cocycles(«target»(Y),1) ∧ (Y,«image»(Y,d))∈«image class»(S,c)",
					By(given, rep, firstCechCoefficientCompatible.At(R, C, J, F, res, U, G, r, φ, S, Y, c, d)))
				img0 := e.TermAs[Fun[overlapTuple, E]]("«image»(S,c)")
				img1 := e.TermAs[Fun[overlapTuple, E]]("«image»(Y,d)")
				e.Show(
					"equivalent image cocycles define the same class",
					By(
						given,
						rep,
						img,
						mapped,
						FirstCechClassMembership.At(R, C, J, G, r, U, S, Y, img0, img1),
						FirstCechClassEquality.At(R, C, J, G, r, U, S, Y, img0, img1)))
			}))
		images := b.Have(
			"the set of image classes is the singleton class of the given image",
			"«images»={«image class»(S,c)}",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(e *Argument) {
				e.FixAs[firstCechClass[E]]("A0")
				e.Iff()
				e.Forward(
					"a class in the family is the common image class",
					func(f *Argument, in Fact) {
						Y, d, rep := f.Obtain2As[Set[M], Fun[overlapTuple, D]](
							"read the representative giving the image class",
							"∃Y:set(M). ∃d:(prod(num,num→prod(M,M))→D). A0=«image class»(Y,d) ∧ (Y,d)∈«class»(S,c)",
							BySets(in))
						f.Show(
							"that image class agrees with the specified one",
							BySets(rep, all.At(Y, d)))
					})
				e.Backward(
					"the common class comes from its original representative",
					func(f *Argument, in Fact) {
						f.Show(
							"the original cocycle witnesses membership in the family",
							BySets(in, own))
					})
			}))
		b.Show(
			"the union of the singleton family is the represented class",
			Simp(Fwd(SiteFirstCohomologyMapDef), Fwd(images)),
			BySets())
	}),
})}

// firstCechCoefficientCompatible — a map of presheaves keeps compatibility:
// the images of two compatible covering cocycles are compatible cocycles.
var firstCechCoefficientCompatible = firstCechCoefficientCompatibleThm{family.Add(registry.ProofEntry{
	Name: "firstCechCoefficientCompatible",
	Key:  "prop_313109bfd91e0226",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀S T:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(T),1)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
			"«compatible»(S,c,T,d)",
		},
		Conclusion: "«image»(T,d)∈cocycles(«target»(T),1) ∧ " +
			"«image»(S,c)∈cocycles(«target»(S),1) ∧ " +
			"(T,«image»(T,d))∈site_cech_class(R,C,J,G,r,U,S,«image»(S,c))",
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
			{Name: "target", Text: "site_cech_complex(R,C,G,r)"},
			{Name: "image", Text: "λY:set(M). site_cech_map(C,G,Y,φ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S, T *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the first presheaf",
			"the second presheaf",
			"the object",
			"the initial cover",
			"the final cover",
			"the initial cocycle",
			"the final cocycle",
			"the coefficient map",
			"the agreement on a refinement")
		coverage, object, initialCover, finalCover, initialCocycle, finalCocycle, agreementRefinement :=
			hypotheses[0],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[9]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		one := b.Ctx().Nat(1)
		arrows := b.Have(
			"all covering families consist of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				in := e.Assume()
				e.Show(
					"apply the coverage axiom for members",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(f *Argument) {
						u := f.FixAs[M]("u")
						f.Show(
							"members are morphisms",
							By(coverage, in, object, f.Assume(), site.CoverageArrows.At(C, J, U, Y, u)))
					}))
			}))
		W, ρ, σ, w := b.Unpack3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			agreementRefinement, "W", "ρ", "σ")
		images := b.Have(
			"the coefficient image of a covering cocycle is a cocycle",
			Statement{
				Binders: "∀Y:set(M). ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"Y ∈ J(U)",
					"u ∈ cocycles(«cech»(Y), 1)",
				},
				Conclusion: "«image»(Y, u) ∈ cocycles(«target»(Y), 1)",
			},
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				e.FixAs[Fun[overlapTuple, D]]("u")
				in := e.Assume()
				e.Show(
					"a cochain map keeps cocycles",
					By(
						given,
						in,
						arrows.At(Y),
						cech_complex.CechCochainMap.At(R, C, F, res, G, r, Y, φ),
						cech_complex.SiteCechComplex.At(R, C, F, res, Y),
						cech_complex.SiteCechComplex.At(R, C, G, r, Y),
						cochain_complex.CochainMapCocycles.At(
							R,
							e.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(Y)"),
							e.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«target»(Y)"),
							e.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("λn:num. «image»(Y)"),
							one)))
			}))
		imgC, imgD :=
			GroupPremises(initialCover, initialCocycle, images.At(S, c)),
			GroupPremises(finalCover, finalCocycle, images.At(T, d))
		c1 := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,ρ,c)")
		d1 := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,σ,d)")
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(W)")
		T0 := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, E]]]("«target»(W)")
		f := b.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, E]]]("λn:num. «image»(W)")
		cycles := b.Have(
			"the pullbacks are cocycles on the common refinement",
			"site_cech_refinement(C,F,W,ρ,c)∈cocycles(«cech»(W),1) ∧ "+
				"site_cech_refinement(C,F,W,σ,d)∈cocycles(«cech»(W),1)",
			By(
				given,
				w,
				arrows.At(S),
				arrows.At(T),
				arrows.At(W),
				CechRefinementCoset.At(R, C, F, res, S, W, ρ, c),
				CechRefinementCoset.At(R, C, F, res, T, W, σ, d)))
		mappedDiff := b.Have(
			"the image of the pulled difference is still a boundary",
			"«target»(W).add(«image»(W,site_cech_refinement(C,F,W,ρ,c)),«target»(W).neg(«image»(W,site_cech_refinement(C,F,W,σ,d))))∈coboundaries( "+
				"    «target»(W),1)",
			By(
				given,
				w,
				cycles,
				arrows.At(W),
				cech_complex.CechCochainMap.At(R, C, F, res, G, r, W, φ),
				cech_complex.SiteCechComplex.At(R, C, F, res, W),
				cech_complex.SiteCechComplex.At(R, C, G, r, W),
				cech_complex.CechCocycleTerms.At(R, C, F, res, W, one, c1),
				cech_complex.CechCocycleTerms.At(R, C, F, res, W, one, d1),
				cochain_complex.CochainMapCoboundaryDifference.At(R, Q, T0, f, one, c1, d1)))
		commute := b.Have(
			"the two coefficient images commute with pulling back",
			"«image»(W,site_cech_refinement(C,F,W,ρ,c))=site_cech_refinement(C, G, W,ρ,«image»(S,c)) ∧ "+
				"«image»(W,site_cech_refinement(C,F,W,σ,d))=site_cech_refinement(C, G, W,σ,«image»(T,d))",
			By(
				given,
				w,
				siteCategory,
				arrows.At(S),
				arrows.At(T),
				CechMapRefinement.At(C, F, G, S, W, ρ, φ, c),
				CechMapRefinement.At(C, F, G, T, W, σ, φ, d)))
		agrees := b.Have(
			"the mapped cocycles agree on the same common refinement",
			"∃Y:set(M). ∃p q:(M→prod(M,M)). "+
				"    Y∈J(U) ∧ "+
				"    site_refinement(C,S,Y,p) ∧ "+
				"    site_refinement(C,T,Y,q) ∧ "+
				"    «target»(Y).add(site_cech_refinement(C, G, Y,p,«image»(S,c)),«target»(Y).neg(site_cech_refinement(C, G, Y,q,«image»(T,d))))∈coboundaries( "+
				"        «target»(Y),1)",
			Derive(func(a *Argument) {
				a.Take(W)
				a.Take(ρ)
				a.Take(σ)
				a.Show(
					"use the pulled difference boundary",
					By(w, mappedDiff, commute))
			}))
		b.Show(
			"the coefficient image represents the induced class",
			By(
				given,
				imgC,
				imgD,
				agrees,
				FirstCechClassMembership.At(R, C, J, G, r, U, S, T,
					b.TermAs[Fun[overlapTuple, E]]("«image»(S,c)"), b.TermAs[Fun[overlapTuple, E]]("«image»(T,d)"))))
	}),
})}

// firstCechCoefficientOperations — a map of presheaves of modules carries
// 1-cocycles of a covering family to 1-cocycles and is additive and
// homogeneous on them.
var firstCechCoefficientOperations = firstCechCoefficientOperationsThm{family.Add(registry.ProofEntry{
	Name: "firstCechCoefficientOperations",
	Key:  "prop_7570af45d8bfe9f3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀S:set(M). " +
			"∀a:B. " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
			"S⊆C.morphisms",
			"a∈R.carrier",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(S),1)",
		},
		Conclusion: "«map»(S,c)∈cocycles(«Q»(S),1) ∧ " +
			"«map»(S,d)∈cocycles(«Q»(S),1) ∧ " +
			"«map»(S,«cech»(S).add(c,d))=«Q»(S).add(«map»(S,c),«map»(S,d)) ∧ " +
			"«map»(S,«cech»(S).smul(a,c))=«Q»(S).smul(a,«map»(S,c))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "site_cech_complex(R,C,G,r)"},
			{Name: "map", Text: "λS:set(M). site_cech_map(C,G,S,φ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		a *Expr[B],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Image = Fun[overlapTuple, E]
		hypotheses := b.Conjuncts(
			given,
			"the source presheaf",
			"the target presheaf",
			"the coefficient map",
			"the family of morphisms",
			"the scalar",
			"the first cocycle",
			"the second cocycle")
		sourcePresheaf, targetPresheaf, familyMorphisms, firstCocycle, secondCocycle :=
			hypotheses[0], hypotheses[1], hypotheses[3], hypotheses[5], hypotheses[6]
		one := b.Ctx().Nat(1)
		P := b.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(S)")
		Q := b.TermAs[chain_complex.ComplexOps[B, Image]]("«Q»(S)")
		f := b.TermAs[Fun2[Nat, Co, Image]]("λn:num. «map»(S)")
		complexes := b.Have(
			"the two covers of coefficients give complexes",
			"cochain_complex(R,«cech»(S)) ∧ cochain_complex(R,«Q»(S))",
			By(
				sourcePresheaf,
				targetPresheaf,
				familyMorphisms,
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, G, r, S)))
		mapCochain := b.Have(
			"the coefficient map commutes with the Čech differentials",
			"cochain_map(R,«cech»(S),«Q»(S),λn:num. «map»(S))",
			By(given, cech_complex.CechCochainMap.At(R, C, F, res, G, r, S, φ)))
		degree := b.Have(
			"the degree-one map is linear",
			"module_homomorphism(R,complex_module(«cech»(S),1),complex_module(«Q»(S),1),«map»(S))",
			By(given, cech_complex.CechMapLinear.At(R, C, F, res, G, r, S, φ, one)))
		terms := b.Have(
			"the cocycles belong to the degree-one term module",
			"c∈complex_module(«cech»(S),1).carrier ∧ d∈complex_module(«cech»(S),1).carrier",
			By(
				firstCocycle,
				secondCocycle,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, d),
				cech_complex.CechDegreeOperations.At(R, C, F, res, S, one)))
		b.Show(
			"the coefficient map respects cocycles and term operations",
			By(
				given,
				complexes,
				mapCochain,
				terms,
				cochain_complex.CochainMapCocycles.At(R, P, Q, f, one),
				cech_complex.CechDegreeOperations.At(R, C, F, res, S, one),
				cech_complex.CechDegreeOperations.At(R, C, G, r, S, one),
				module_homomorphism.HomAdd.Read(degree).AsFact().At(c, d),
				module_homomorphism.HomSmul.Read(degree).AsFact().At(a, c)))
	}),
})}

// FirstCohomologyMapLinear — a map of presheaves of modules induces a
// linear map of first Čech cohomology over an object: two classes and a
// scalar have cocycle representatives on one covering family, where the
// map is applied cocycle by cocycle (FirstCohomologyMapClass).
var FirstCohomologyMapLinear = firstCohomologyMapLinearThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyMapLinear",
	Key:  "prop_1e5a3be6b8779f91",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀φ:(A→D→E).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,r)",
			"site_sheaf_map(R,C,F,res,G,r,φ)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,«first»,«target»,«class map»)",
		Abbrev: Abbrev{

			{Name: "Q", Text: "site_cech_complex(R,C,G,r)"},
			{Name: "map", Text: "λS:set(M). site_cech_map(C,G,S,φ)"},
			{Name: "target class", Text: "site_cech_class(R,C,J,G,r,U)"},
			{Name: "target", Text: "site_first_cohomology(R,C,J,G,r,U)"},
			{Name: "class map", Text: "site_first_cohomology_map(R,C,J,G,r,U,φ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Image = Fun[overlapTuple, E]
		type Cl = firstCechClass[D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the source presheaf",
			"the target presheaf",
			"the sheaf map",
			"the base object")
		coverage, p, q, sheafMap, baseObject :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		ring := b.Have(
			"the scalars form a commutative ring",
			"comm_ring_on(R)",
			By(p, site.ModuleSitePresheafDef.At(R, C, F, res)))
		one := b.TermAs[B]("R.one")
		unit := b.Have(
			"the identity is a scalar",
			"R.one∈R.carrier",
			By(comm_ring.OneIn.Read(ring)))
		arrows := b.Have(
			"each cover is a set of morphisms",
			"∀S:set(M). S∈J(U) ⇒ S⊆C.morphisms",
			Derive(func(e *Argument) {
				S := e.FixAs[Set[M]]("S")
				in := e.Assume()
				e.Show(
					"use the covering arrow law",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(f *Argument) {
						g := f.FixAs[M]("g")
						f.Show(
							"the arrow is a site morphism",
							By(coverage, baseObject, in, f.Assume(), site.CoverageArrows.At(C, J, U, S, g)))
					}))
			}))
		data := func(
			e *Argument,
			S *Expr[Set[M]],
			c, d *Expr[Co],
			a *Expr[B],
			rep, scalar Fact,
		) (Fact, Fact) {
			subset := e.Have(
				"the covering family consists of morphisms",
				"S⊆C.morphisms",
				By(rep, arrows.At(S)))
			complex := e.Have(
				"the source cover gives a cochain complex",
				"cochain_complex(R,«cech»(S))",
				By(p, rep, subset, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
			Q := e.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(S)")
			closed := GroupPremises(
				complex, rep, scalar, cochain_complex.CocycleOperations.At(R, Q, b.Ctx().Nat(1), a, c, d))
			v := e.Have(
				"both image representatives are cocycles",
				"«map»(S,c)∈cocycles(«Q»(S),1) ∧ «map»(S,d)∈cocycles(«Q»(S),1)",
				By(
					p,
					q,
					sheafMap,
					subset,
					rep,
					scalar,
					firstCechCoefficientOperations.At(R, C, F, res, G, r, φ, S, a, c, d)))
			return closed,
				GroupPremises(
					p,
					q,
					sheafMap,
					subset,
					rep,
					scalar,
					v,
					firstCechCoefficientOperations.At(R, C, F, res, G, r, φ, S, a, c, d))
		}
		sourceMap := func(S *Expr[Set[M]], c *Expr[Co]) Fact {
			return FirstCohomologyMapClass.At(R, C, J, F, res, U, G, r, φ, S, c)
		}
		b.Show(
			"the coefficient map is linear on first Čech classes",
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"the source classes form a module",
					By(given, p, FirstCechModuleOn.At(R, C, J, F, res, U))),
				Case(
					"the target classes form a module",
					By(given, q, FirstCechModuleOn.At(R, C, J, G, r, U))),
				Case(
					"the map carries classes to classes",
					Derive(func(e *Argument) {
						x := e.FixAs[Cl]("γ")
						in := e.Assume()
						S, c, d, rep := e.Obtain3As[Set[M], Co, Co](
							"represent the class on a covering family",
							"∃S:set(M). ∃c d:(prod(num,num→prod(M,M))→D). "+
								"    S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ d∈cocycles(«cech»(S),1) ∧ «class»(S,c)=γ ∧ «class»(S,d)=γ",
							By(coverage, p, baseObject, in, FirstCechCommonRepresentatives.At(R, C, J, F, res, U, x, x, x)))
						_, image := data(e, S, c, d, one, rep, unit)
						value := e.TermAs[firstCechClass[E]]("«target class»(S,«map»(S,c))")
						represented := e.Have(
							"the mapped representative defines a class in the target",
							"«target class»(S,«map»(S,c))∈«target».carrier",
							By(rep, image, FirstCechRepresented.At(R, C, J, G, r, U, value)))
						e.Show(
							"evaluate the class map on its representative",
							By(given, p, q, rep, represented, sourceMap(S, c)))
					})),
				Case(
					"the map preserves addition",
					Derive(func(e *Argument) {
						x, y := e.FixAs[Cl]("γ"), e.FixAs[Cl]("δ")
						in := e.Assume()
						S, c, d, rep := e.Obtain3As[Set[M], Co, Co](
							"represent both classes on one covering family",
							"∃S:set(M). ∃c d:(prod(num,num→prod(M,M))→D). "+
								"    S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ d∈cocycles(«cech»(S),1) ∧ «class»(S,c)=γ ∧ «class»(S,d)=δ",
							By(coverage, p, baseObject, in, FirstCechCommonRepresentatives.At(R, C, J, F, res, U, x, y, y)))
						closed, image := data(e, S, c, d, one, rep, unit)
						mc, md := e.TermAs[Image]("«map»(S,c)"), e.TermAs[Image]("«map»(S,d)")
						e.Show(
							"on this cover addition and mapping are the cochain operations",
							By(
								given,
								p,
								q,
								rep,
								unit,
								closed,
								image,
								sourceMap(S, c),
								sourceMap(S, d),
								sourceMap(S, e.TermAs[Co]("«cech»(S).add(c,d)")),
								FirstCechAddition.At(R, C, J, F, res, U, S, one, c, d),
								FirstCechAddition.At(R, C, J, G, r, U, S, one, mc, md)))
					})),
				Case(
					"the map preserves scalar multiplication",
					Derive(func(e *Argument) {
						a, x := e.FixAs[B]("a"), e.FixAs[Cl]("γ")
						in := e.Assume()
						S, c, d, rep := e.Obtain3As[Set[M], Co, Co](
							"represent the class on a covering family",
							"∃S:set(M). ∃c d:(prod(num,num→prod(M,M))→D). "+
								"    S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ d∈cocycles(«cech»(S),1) ∧ «class»(S,c)=γ ∧ «class»(S,d)=γ",
							By(coverage, p, baseObject, in, FirstCechCommonRepresentatives.At(R, C, J, F, res, U, x, x, x)))
						closed, image := data(e, S, c, d, a, rep, in)
						mc := e.TermAs[Image]("«map»(S,c)")
						e.Show(
							"on this cover scaling and mapping are the cochain operations",
							By(
								given,
								p,
								q,
								in,
								rep,
								closed,
								image,
								sourceMap(S, c),
								sourceMap(S, e.TermAs[Co]("«cech»(S).smul(a,c)")),
								FirstCechUnaryOperations.At(R, C, J, F, res, U, S, a, c),
								FirstCechUnaryOperations.At(R, C, J, G, r, U, S, a, mc)))
					}))))
	}),
})}

// FirstCohomologyMapInto — a map of presheaves of modules carries the first
// Čech cohomology of an object into that of its target: the induced map is a
// module homomorphism (FirstCohomologyMapLinear).
var FirstCohomologyMapInto = firstCohomologyMapIntoThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyMapInto",
	Key:  "prop_6229841f3ba5914f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"U ∈ C.objects",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_map(R, C, J, G, r, U, φ, γ) ∈ " +
			"site_first_cohomology(R, C, J, G, r, U).carrier",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, fPresheaf, gPresheaf, mapped, object, class Fact,
	) {
		linear := a.Have(
			"the induced map is a module homomorphism",
			"module_homomorphism(R, "+
				"    site_first_cohomology(R, C, J, F, res, U), "+
				"    site_first_cohomology(R, C, J, G, r, U), "+
				"    site_first_cohomology_map(R, C, J, G, r, U, φ))",
			By(
				coverage,
				fPresheaf,
				gPresheaf,
				mapped,
				object,
				FirstCohomologyMapLinear.At(R, C, J, F, res, U, G, r, φ)))
		a.Show(
			"a homomorphism carries its source into its target",
			By(class, module_homomorphism.HomIn.Read(linear)))
	}),
})}

// FirstCohomologyMapCompose — on first Čech cohomology, the map induced by a
// composite of maps of presheaves is the composite of the induced maps: a
// class is the class of a cocycle on a covering family, each induced map
// sends the class of a cocycle to the class of its image
// (FirstCohomologyMapClass), the image of a cocycle under a map of presheaves
// being a cocycle (CechCochainMap), and on cochains the image under ψ of the
// image under φ is the image under the composite.
var FirstCohomologyMapCompose = firstCohomologyMapComposeThm{family.Add(registry.ProofEntry{
	Name: "FirstCohomologyMapCompose",
	Key:  "prop_1df540eeb1b2409a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀r:(M → E → E). " +
			"∀L:(A → module_ops(B, Z)). " +
			"∀v:(M → Z → Z). " +
			"∀φ:(A → D → E). " +
			"∀ψ:(A → E → Z). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, r)",
			"module_site_presheaf(R, C, L, v)",
			"site_sheaf_map(R, C, F, res, G, r, φ)",
			"site_sheaf_map(R, C, G, r, L, v, ψ)",
			"U ∈ C.objects",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_map(R, " +
			"    C, " +
			"    J, " +
			"    L, " +
			"    v, " +
			"    U, " +
			"    ψ, " +
			"    site_first_cohomology_map(R, C, J, G, r, U, φ, γ)) = " +
			"site_first_cohomology_map(R, C, J, L, v, U, λW:A. λx:D. ψ(W, φ(W, x)), γ)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		L *Arrow[A, ModuleOps[B, Z]],
		v *Arrow2[M, Z, Z],
		φ *Arrow2[A, D, E],
		ψ *Arrow2[A, E, Z],
		U *Expr[A],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, fPresheaf, gPresheaf, lPresheaf, first, second, object, class Fact,
	) {
		S, c, represented := a.Obtain2As[Set[M], Fun[overlapTuple, D]](
			"γ is the class of a cocycle c on a covering family S of U",
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). "+
				"    S ∈ J(U) ∧ "+
				"    c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ "+
				"    γ = site_cech_class(R, C, J, F, res, U, S, c)",
			BySets(class))
		parts := a.Conjuncts(
			represented,
			"S covers U",
			"c is a cocycle on S",
			"γ is its class")
		family := a.Have(
			"C is a category and S a family of its morphisms",
			"category(C) ∧ S ⊆ C.morphisms",
			BySets(object, parts[0], a.Unfolded(coverage, site.CoverageDef)))
		complexes := a.Conjuncts(
			a.Have(
				"the Čech complexes of F and of G on S are complexes, and φ a map between them",
				"cochain_complex(R, site_cech_complex(R, C, F, res, S)) ∧ "+
					"cochain_complex(R, site_cech_complex(R, C, G, r, S)) ∧ "+
					"cochain_map(R, "+
					"    site_cech_complex(R, C, F, res, S), "+
					"    site_cech_complex(R, C, G, r, S), "+
					"    λn:num. site_cech_map(C, G, S, φ))",
				By(
					family,
					fPresheaf,
					gPresheaf,
					first,
					cech_complex.SiteCechComplex.At(R, C, F, res, S),
					cech_complex.SiteCechComplex.At(R, C, G, r, S),
					cech_complex.CechCochainMap.At(R, C, F, res, G, r, S, φ))),
			"the complex of F",
			"the complex of G",
			"and the map")
		image := a.Have(
			"so φ carries the cocycle c to a cocycle on S",
			"site_cech_map(C, G, S, φ, c) ∈ cocycles(site_cech_complex(R, C, G, r, S), 1)",
			By(
				complexes[1],
				parts[1],
				complexes[2],
				At(
					Read(cochain_complex.CochainMapCocycles, complexes[0]),
					a.Term("site_cech_complex(R, C, G, r, S)"),
					a.Term("λn:num. site_cech_map(C, G, S, φ)"),
					a.Term("1"))))
		composite := a.Have(
			"the composite is a map of presheaves",
			"site_sheaf_map(R, C, F, res, L, v, λW:A. λx:D. ψ(W, φ(W, x)))",
			By(family, first, second, At(site.SiteSheafMapCompose, R, C, F, res, G, r, L, v, φ, ψ)))
		cochains := a.Have(
			"on cochains, the image under ψ of the image under φ is the image under the composite",
			"site_cech_map(C, L, S, ψ, site_cech_map(C, G, S, φ, c)) = "+
				"site_cech_map(C, L, S, λW:A. λx:D. ψ(W, φ(W, x)), c)",
			Funext(),
			StripQuant(),
			Simp(Fwd(cech_complex.SiteCechMapDef)),
			CnfRefute())
		a.Show(
			"both sides are the class of that cochain on S",
			By(
				parts[2],
				coverage,
				object,
				parts[0],
				parts[1],
				image,
				composite,
				cochains,
				fPresheaf,
				gPresheaf,
				lPresheaf,
				first,
				second,
				At(FirstCohomologyMapClass, R, C, J, F, res, U, G, r, φ, S, c),
				At(
					FirstCohomologyMapClass,
					R,
					C,
					J,
					G,
					r,
					U,
					L,
					v,
					ψ,
					S,
					a.Term("site_cech_map(C, G, S, φ, c)")),
				At(
					FirstCohomologyMapClass,
					R,
					C,
					J,
					F,
					res,
					U,
					L,
					v,
					a.Term("λW:A. λx:D. ψ(W, φ(W, x))"),
					S,
					c)))
	}),
})}
