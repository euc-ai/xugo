// transport_first.go — first Čech cohomology carried along a transport.
// The class of a cocycle c on a covering family S of U goes to the class
// of its transported cocycle on the image of S, a covering family of the
// image of U; compatible cocycles go to compatible ones, because the
// transport commutes with refinements and is a cochain map. The class map
// is linear, transporting along a composite is the composite of the two
// class maps, and with the inverse transport it is a two-sided inverse,
// so it is an isomorphism. It commutes with the maps a map of
// coefficients induces and with the connecting maps, and an automorphism
// of the site with a natural transformation from the identity, the
// identity at U, along which ψ is undone by restriction, fixes every
// class: the image of a covering family refines the family along the
// components of the transformation, and refining the transported cocycle
// gives the cocycle back.

package cech_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// transportFirstClassCompatibility — the transports of two compatible
// cocycles on covering families of U have one class on the image of U:
// the images of a common refinement and of its two refinements witness
// the compatibility of the transports.
var transportFirstClassCompatibility = transportFirstClassCompatibilityThm{family.Add(registry.ProofEntry{
	Name: "transportFirstClassCompatibility",
	Key:  "prop_cb4ed9dced051370",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀c d:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"T ∈ J(U)",
			"c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1)",
			"d ∈ cocycles(site_cech_complex(R, C, F, res, T), 1)",
			"«compatible»(S, c, T, d)",
		},
		Conclusion: "«class image»(S, c) = «class image»(T, d)",
		Abbrev: Abbrev{
			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"λT:set(M). " +
				"λd:(prod(num, num → prod(M, M)) → D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M → prod(M, M)). " +
				"    W ∈ J(U) ∧ " +
				"    site_refinement(C, S, W, ρ) ∧ " +
				"    site_refinement(C, T, W, σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C, F, W, ρ, c), " +
				"        «cech»(W).neg(site_cech_refinement(C, F, W, σ, d))) ∈ " +
				"    coboundaries(«cech»(W), 1)"},
			{Name: "image complex", Text: "λY:set(M). site_cech_complex(R, C', F', res', image(Θ.map, Y))"},
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), 1), " +
				"        θ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "class image", Text: "λY:set(M). λβ:(prod(num, num → prod(M, M)) → D). " +
				"    site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, Y), «transported»(Y, β))"},
			{Name: "refinement image", Text: "λρ:(M → prod(M, M)). λh:M. " +
				"    (Θ.map(fst(ρ(inverse_on(C.morphisms, Θ.map, h)))), " +
				"        Θ.map(snd(ρ(inverse_on(C.morphisms, Θ.map, h)))))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		S, T *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		coverage, presheaf, transport, object, coversS, coversT, cocycleC, cocycleD, compatible Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Im = Fun[overlapTuple, E]
		type Ref = Fun[M, Prod[M, M]]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		oneToOne := category.IsomorphismOfCategoriesMorphisms.Read(iso)
		one := a.Ctx().Nat(1)
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		targetPresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		covers := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		familyS := a.Have(
			"S consists of morphisms, and its image covers the image of U",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ image(Θ.map, S) ⊆ C'.morphisms",
			By(coversS, covers.At(S)))
		familyT := a.Have(
			"T consists of morphisms, and its image covers the image of U",
			"T ⊆ C.morphisms ∧ image(Θ.map, T) ∈ J'(Θ.obj(U)) ∧ image(Θ.map, T) ⊆ C'.morphisms",
			By(coversT, covers.At(T)))
		cocycles := a.Have(
			"the transported cocycles are cocycles",
			"«transported»(S, c) ∈ cocycles(«image complex»(S), 1) ∧ "+
				"«transported»(T, d) ∈ cocycles(«image complex»(T), 1)",
			By(
				presheaf,
				transport,
				familyS,
				familyT,
				cocycleC,
				cocycleD,
				transportCocycles.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, S, one),
				transportCocycles.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, T, one)))
		W, ρ, σ, witness := a.Unpack3As[Set[M], Ref, Ref](compatible, "W", "ρ", "σ")
		w := a.Conjuncts(
			witness,
			"W covers U",
			"W refines S",
			"W refines T",
			"the refined difference is a coboundary")
		WPrime := a.TermAs[Set[M]]("image(Θ.map, W)")
		familyW := a.Have(
			"W consists of morphisms, and its image covers the image of U",
			"W ⊆ C.morphisms ∧ image(Θ.map, W) ∈ J'(Θ.obj(U)) ∧ image(Θ.map, W) ⊆ C'.morphisms",
			By(w[0], covers.At(W)))
		refinements := a.Have(
			"the image of W refines the images of S and T through the images of the factors",
			"site_refinement(C', image(Θ.map, S), image(Θ.map, W), «refinement image»(ρ)) ∧ "+
				"site_refinement(C', image(Θ.map, T), image(Θ.map, W), «refinement image»(σ))",
			By(
				functor,
				oneToOne,
				familyS,
				familyT,
				familyW,
				w[1],
				w[2],
				site.RefinementImage.At(C, CPrime, Θ, S, W, ρ),
				site.RefinementImage.At(C, CPrime, Θ, T, W, σ)))
		Q := a.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(W)")
		QPrime := a.TermAs[chain_complex.ComplexOps[B, Im]]("«image complex»(W)")
		mapW := a.TermAs[Fun2[Nat, Co, Im]](
			"λk:num. λβ:(prod(num, num → prod(M, M)) → D). λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, W), k), " +
				"        θ(overlap_source(C, inverse_on(overlap_tuples(C, W, k), overlap_image(Θ), u)), " +
				"            β(inverse_on(overlap_tuples(C, W, k), overlap_image(Θ), u))), " +
				"        F'(overlap_source(C', u)).zero)")
		complexes := a.Have(
			"the Čech cochains on W and on its image are complexes",
			"cochain_complex(R, «cech»(W)) ∧ cochain_complex(R, «image complex»(W))",
			By(
				presheaf,
				targetPresheaf,
				familyW,
				cech_complex.SiteCechComplex.At(R, C, F, res, W),
				cech_complex.SiteCechComplex.At(R, CPrime, FPrime, resPrime, WPrime)))
		cochainMap := a.Have(
			"the transport on W is a cochain map",
			"cochain_map(R, "+
				"    «cech»(W), "+
				"    «image complex»(W), "+
				"    λk:num. λβ:(prod(num, num → prod(M, M)) → D). λu:prod(num, num → prod(M, M)). "+
				"        COND(u ∈ overlap_tuples(C', image(Θ.map, W), k), "+
				"            θ(overlap_source(C, inverse_on(overlap_tuples(C, W, k), overlap_image(Θ), u)), "+
				"                β(inverse_on(overlap_tuples(C, W, k), overlap_image(Θ), u))), "+
				"            F'(overlap_source(C', u)).zero))",
			By(
				presheaf,
				transport,
				familyW,
				cechTransportCochainMap.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, W)))
		pulled := a.Have(
			"the refinements of c and d are cocycles on W",
			"site_cech_refinement(C, F, W, ρ, c) ∈ cocycles(«cech»(W), 1) ∧ "+
				"site_cech_refinement(C, F, W, σ, d) ∈ cocycles(«cech»(W), 1)",
			By(
				presheaf,
				familyS,
				familyT,
				familyW,
				w[1],
				w[2],
				cocycleC,
				cocycleD,
				first_cech.CechRefinementCoset.At(R, C, F, res, S, W, ρ, c),
				first_cech.CechRefinementCoset.At(R, C, F, res, T, W, σ, d)))
		x, y :=
			a.TermAs[Co]("site_cech_refinement(C, F, W, ρ, c)"),
			a.TermAs[Co]("site_cech_refinement(C, F, W, σ, d)")
		difference := a.Have(
			"the transports of the two refinements differ by a coboundary",
			"«image complex»(W).add(«transported»(W, site_cech_refinement(C, F, W, ρ, c)), "+
				"    «image complex»(W).neg(«transported»(W, site_cech_refinement(C, F, W, σ, d)))) ∈ "+
				"coboundaries(«image complex»(W), 1)",
			By(
				complexes,
				cochainMap,
				pulled,
				w[3],
				cech_complex.CechCocycleTerms.At(R, C, F, res, W, one, x),
				cech_complex.CechCocycleTerms.At(R, C, F, res, W, one, y),
				cochain_complex.CochainMapCoboundaryDifference.At(R, Q, QPrime, mapW, one, x, y)))
		terms := a.Have(
			"c and d are cochains of degree one",
			"c ∈ site_cech_terms(C, F, res, S, 1) ∧ d ∈ site_cech_terms(C, F, res, T, 1)",
			By(
				cocycleC,
				cocycleD,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				cech_complex.CechCocycleTerms.At(R, C, F, res, T, one, d)))
		squares := a.Have(
			"transporting a refinement is refining the transport",
			"«transported»(W, site_cech_refinement(C, F, W, ρ, c)) = "+
				"site_cech_refinement(C', F', image(Θ.map, W), «refinement image»(ρ), «transported»(S, c)) ∧ "+
				"«transported»(W, site_cech_refinement(C, F, W, σ, d)) = "+
				"site_cech_refinement(C', F', image(Θ.map, W), «refinement image»(σ), «transported»(T, d))",
			By(
				transport,
				familyS,
				familyT,
				familyW,
				w[1],
				w[2],
				terms,
				At(
					transportRefinementCochain,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					W,
					ρ,
					one,
					c),
				At(
					transportRefinementCochain,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					T,
					W,
					σ,
					one,
					d)))
		compatiblePrime := a.Have(
			"the image of W witnesses that the transports are compatible",
			"∃V:set(M). ∃ρ' σ':(M → prod(M, M)). "+
				"    V ∈ J'(Θ.obj(U)) ∧ "+
				"    site_refinement(C', image(Θ.map, S), V, ρ') ∧ "+
				"    site_refinement(C', image(Θ.map, T), V, σ') ∧ "+
				"    site_cech_complex(R, C', F', res', V).add( "+
				"        site_cech_refinement(C', F', V, ρ', «transported»(S, c)), "+
				"        site_cech_complex(R, C', F', res', V).neg( "+
				"            site_cech_refinement(C', F', V, σ', «transported»(T, d)))) ∈ "+
				"    coboundaries(site_cech_complex(R, C', F', res', V), 1)",
			Derive(func(e *Argument) {
				e.Take(WPrime)
				e.Take(e.TermAs[Ref]("«refinement image»(ρ)"))
				e.Take(e.TermAs[Ref]("«refinement image»(σ)"))
				e.Show(
					"the images of W and of the refinements",
					By(familyW, refinements, difference, squares))
			}))
		a.Show(
			"compatible cocycles have one class",
			By(
				targetCoverage,
				targetPresheaf,
				imageObject,
				familyS,
				familyT,
				cocycles,
				compatiblePrime,
				first_cech.FirstCechClassEquality.At(
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					a.TermAs[A]("Θ.obj(U)"),
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					a.TermAs[Set[M]]("image(Θ.map, T)"),
					a.TermAs[Im]("«transported»(S, c)"),
					a.TermAs[Im]("«transported»(T, d)"))))
	}),
})}

// transportClassValue — the transport of the class of a cocycle c on a
// covering family S of U is the class of the transported cocycle on the
// image of S, a covering family of the image of U.
var transportClassValue = transportClassValueThm{family.Add(registry.ProofEntry{
	Name: "transportClassValue",
	Key:  "prop_409cc86986eedd11",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1)",
		},
		Conclusion: "site_first_cohomology_transport(R, " +
			"    C, " +
			"    C', " +
			"    J', " +
			"    F', " +
			"    res', " +
			"    Θ, " +
			"    θ, " +
			"    U, " +
			"    site_cech_class(R, C, J, F, res, U, S, c)) = " +
			"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «transported»(S, c)) ∧ " +
			"image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ " +
			"«transported»(S, c) ∈ cocycles(site_cech_complex(R, C', F', res', image(Θ.map, S)), 1)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"λT:set(M). " +
				"λd:(prod(num, num → prod(M, M)) → D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M → prod(M, M)). " +
				"    W ∈ J(U) ∧ " +
				"    site_refinement(C, S, W, ρ) ∧ " +
				"    site_refinement(C, T, W, σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C, F, W, ρ, c), " +
				"        «cech»(W).neg(site_cech_refinement(C, F, W, σ, d))) ∈ " +
				"    coboundaries(«cech»(W), 1)"},
			{Name: "image complex", Text: "λY:set(M). site_cech_complex(R, C', F', res', image(Θ.map, Y))"},
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), 1), " +
				"        θ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "candidate", Text: "λY:set(M). " +
				"λd:(prod(num, num → prod(M, M)) → D). " +
				"λe:(prod(num, num → prod(M, M)) → E). " +
				"    (Y, d) ∈ «class»(S, c) ∧ " +
				"    e ∈ cocycles(«image complex»(Y), 1) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ overlap_tuples(C, Y, 1) ⇒ e(overlap_image(Θ, t)) = θ(overlap_source(C, t), d(t)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		coverage, presheaf, transport, object, covers, cocycle Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Im = Fun[overlapTuple, E]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		one := a.Ctx().Nat(1)
		images := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		family0 := a.Have(
			"S consists of morphisms and its image covers the image of U",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U))",
			By(covers, images.At(S)))
		own := a.Have(
			"c represents its own class",
			"(S, c) ∈ «class»(S, c)",
			By(
				coverage,
				presheaf,
				object,
				covers,
				cocycle,
				first_cech.FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, S, c)))
		cycle := a.Have(
			"the transport of c is a cocycle",
			"«transported»(S, c) ∈ cocycles(«image complex»(S), 1)",
			By(
				presheaf,
				transport,
				family0,
				cocycle,
				transportCocycles.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, S, one)))
		values := a.Have(
			"the transport of c is a candidate image of the representative (S, c)",
			"«candidate»(S, c, «transported»(S, c))",
			By(iso, family0, own, cycle, cechTransportCochainValues.At(C, CPrime, FPrime, Θ, θ, S, one, c)))
		value := a.Have(
			"the union of the classes of the candidates is the class of the transport of c",
			"site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, «class»(S, c)) = "+
				"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «transported»(S, c))",
			Simp(Fwd(SiteFirstCohomologyTransportDef), Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[Prod[Set[M], Im]]("w")
				b.Iff()
				b.Forward(
					"a pair in the class of a candidate is in the class of the transport of c",
					func(e *Argument, inside Fact) {
						Y, d, z, from := e.Obtain3As[Set[M], Co, Im](
							"a candidate whose class holds the pair",
							"∃Y:set(M). ∃d:(prod(num, num → prod(M, M)) → D). ∃z:(prod(num, num → prod(M, M)) → E). "+
								"    «candidate»(Y, d, z) ∧ w ∈ site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, Y), z)",
							BySets(inside))
						representative := e.Have(
							"(Y, d) is a cocycle on a covering family compatible with (S, c)",
							"Y ∈ J(U) ∧ d ∈ cocycles(«cech»(Y), 1) ∧ «compatible»(S, c, Y, d)",
							By(from, first_cech.FirstCechClassMembership.At(R, C, J, F, res, U, S, Y, c, d)))
						familyY := e.Have(
							"Y consists of morphisms",
							"Y ⊆ C.morphisms",
							By(representative, images.At(Y)))
						terms := e.Have(
							"z is a cochain of degree one on the image of Y",
							"z ∈ site_cech_terms(C', F', res', image(Θ.map, Y), 1)",
							By(
								from,
								cech_complex.CechCocycleTerms.At(
									R, CPrime, FPrime, resPrime, e.TermAs[Set[M]]("image(Θ.map, Y)"), one, z)))
						canonical := e.Have(
							"its values make z the transport of d",
							"z = «transported»(Y, d)",
							By(
								iso,
								familyY,
								terms,
								from,
								transportCochainDetermined.At(C, CPrime, FPrime, resPrime, Θ, θ, Y, one, d, z)))
						agree := e.Have(
							"the transports of compatible cocycles have one class",
							"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «transported»(S, c)) = "+
								"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, Y), «transported»(Y, d))",
							By(
								coverage,
								presheaf,
								transport,
								object,
								covers,
								cocycle,
								representative,
								At(
									transportFirstClassCompatibility,
									R,
									C,
									J,
									F,
									res,
									CPrime,
									JPrime,
									FPrime,
									resPrime,
									Θ,
									θ,
									U,
									S,
									Y,
									c,
									d)))
						e.Show(
							"so the pair is in the class of the transport of c",
							By(from, canonical, agree))
					})
				b.Backward(
					"a pair in the class of the transport of c is in the class of a candidate",
					func(e *Argument, inside Fact) {
						e.Show(
							"the transport of c is a candidate",
							BySets(e.Have(
								"the representative (S, c) and the transport of c",
								"∃Y:set(M). ∃d:(prod(num, num → prod(M, M)) → D). ∃z:(prod(num, num → prod(M, M)) → E). "+
									"    «candidate»(Y, d, z) ∧ w ∈ site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, Y), z)",
								Derive(func(f *Argument) {
									f.Take(S)
									f.Take(c)
									f.Take(f.TermAs[Im]("«transported»(S, c)"))
									f.Show(
										"the candidate and its class",
										By(inside, values))
								}))))
					})
			}))
		a.Show(
			"the class of the transport of c, a cocycle on the image of S",
			By(value, family0, cycle))
	}),
})}

// transportCechCycleModule — on the cocycles of degree one the transport
// is a linear map of cocycle modules.
var transportCechCycleModule = transportCechCycleModuleThm{family.Add(registry.ProofEntry{
	Name: "transportCechCycleModule",
	Key:  "prop_2217e9b18c0bc402",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"S ⊆ C.morphisms",
		},
		Conclusion: "module_homomorphism(R, " +
			"    restrict_module(complex_module(«cech»(S), 1), cocycles(«cech»(S), 1)), " +
			"    restrict_module(complex_module(«image complex», 1), cocycles(«image complex», 1)), " +
			"    «transported»)",
		Abbrev: Abbrev{
			{Name: "image complex", Text: "site_cech_complex(R, C', F', res', image(Θ.map, S))"},
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), 1), " +
				"        θ(overlap_source(C, «preimage»(u)), β(«preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		S *Expr[Set[M]],
		presheaf, transport, inMorphisms Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Im = Fun[overlapTuple, E]
		iso := Read(
			site_isomorphism.IsomorphismOfSitesCategories, Read(site_isomorphism.SiteTransportSites, transport))
		one := a.Ctx().Nat(1)
		targetPresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageMorphisms := a.Have(
			"the image family consists of morphisms of C'",
			"image(Θ.map, S) ⊆ C'.morphisms",
			By(
				Normalized,
				category.IsomorphismOfCategoriesMorphismsOnto.Read(iso),
				inMorphisms,
				set_image.ImageSubset.At(a.TermAs[Fun[M, M]]("Θ.map"), S, a.TermAs[Set[M]]("C.morphisms"))))
		source := a.Have(
			"the Čech cochains on S are a complex",
			"cochain_complex(R, «cech»(S))",
			By(presheaf, inMorphisms, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		target := a.Have(
			"the Čech cochains on the image family are a complex",
			"cochain_complex(R, «image complex»)",
			By(
				targetPresheaf,
				imageMorphisms,
				cech_complex.SiteCechComplex.At(R, CPrime, FPrime, resPrime, a.TermAs[Set[M]]("image(Θ.map, S)"))))
		linear := a.Have(
			"the transport of cochains of degree one is linear",
			"module_homomorphism(R, "+
				"    complex_module(«cech»(S), 1), "+
				"    complex_module(«image complex», 1), "+
				"    «transported»)",
			By(
				presheaf,
				transport,
				inMorphisms,
				At(
					cechTransportDegreeLinear,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					S,
					one)))
		into := a.Have(
			"it carries cocycles to cocycles",
			Statement{
				Binders: "∀β:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"β ∈ cocycles(«cech»(S), 1)",
				},
				Conclusion: "«transported»(β) ∈ cocycles(«image complex», 1)",
			},
			By(
				presheaf,
				transport,
				inMorphisms,
				transportCocycles.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, S, one)))
		a.Show(
			"restrict it to the cocycle modules",
			By(
				linear,
				into,
				cochain_complex.CocyclesSubmodule.Read(source).AsFact().At(one),
				cochain_complex.CocyclesSubmodule.Read(target).AsFact().At(one),
				module_homomorphism.HomRestrict.At(
					R,
					a.TermAs[ModuleOps[B, Co]]("complex_module(«cech»(S), 1)"),
					a.TermAs[ModuleOps[B, Im]]("complex_module(«image complex», 1)"),
					a.TermAs[Fun[Co, Im]]("«transported»"),
					a.TermAs[Set[Co]]("cocycles(«cech»(S), 1)"),
					a.TermAs[Set[Im]]("cocycles(«image complex», 1)"))))
	}),
})}

// transportFirstCechLinear — the transport of first Čech classes is
// linear: two classes are represented on one covering family, where the
// classes add and scale as their cocycles do, and the transport of
// cocycles is linear.
var transportFirstCechLinear = transportFirstCechLinearThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechLinear",
	Key:  "prop_c1881497355db636",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
		},
		Conclusion: "module_homomorphism(R, «first», «image first», «transport class»)",
		Abbrev: Abbrev{

			{Name: "image first", Text: "site_first_cohomology(R, C', J', F', res', Θ.obj(U))"},
			{Name: "transport class", Text: "site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U)"},
			{Name: "image complex", Text: "λY:set(M). site_cech_complex(R, C', F', res', image(Θ.map, Y))"},
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), 1), " +
				"        θ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "class image", Text: "λY:set(M). λβ:(prod(num, num → prod(M, M)) → D). " +
				"    site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, Y), «transported»(Y, β))"},
			{Name: "cycles", Text: "λY:set(M). " +
				"    restrict_module(complex_module(«cech»(Y), 1), cocycles(«cech»(Y), 1))"},
			{Name: "image cycles", Text: "λY:set(M). " +
				"    restrict_module(complex_module(«image complex»(Y), 1), cocycles(«image complex»(Y), 1))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		coverage, presheaf, transport, object Fact,
	) {
		type Class = Set[Prod[Set[M], Fun[overlapTuple, D]]]
		type ImageClass = Set[Prod[Set[M], Fun[overlapTuple, E]]]
		type Co = Fun[overlapTuple, D]
		type Im = Fun[overlapTuple, E]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(site_isomorphism.IsomorphismOfSitesCategories, sites))
		UPrime := a.TermAs[A]("Θ.obj(U)")
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		targetPresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		covers := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		source := a.Have(
			"the first Čech cohomology of U is a module",
			"module_on(R, «first»)",
			By(coverage, presheaf, object, first_cech.FirstCechModuleOn.At(R, C, J, F, res, U)))
		target := a.Have(
			"the first Čech cohomology of its image is a module",
			"module_on(R, «image first»)",
			By(
				targetCoverage,
				targetPresheaf,
				imageObject,
				first_cech.FirstCechModuleOn.At(R, CPrime, JPrime, FPrime, resPrime, UPrime)))
		value := func(S *Expr[Set[M]], c Typed[Co]) Fact {
			return At(
				transportClassValue, R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, U, S, c)
		}
		local := func(c *Argument, S *Expr[Set[M]], cover Fact) (Fact, []Fact, []Fact) {
			labels := []string{
				"the cocycles form a module",
				"the zero class",
				"the class of a cocycle",
				"the sum of two classes",
				"the negative of a class",
				"a multiple of a class",
			}
			family0 := c.Have(
				"S consists of morphisms, and its image covers the image of U",
				"S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U))",
				By(cover, covers.At(S)))
			operations := c.Conjuncts(
				GroupPremises(
					coverage, presheaf, object, cover, first_cech.FirstCechCoverOperations.At(R, C, J, F, res, U, S)),
				labels...)
			imageOperations := c.Conjuncts(
				GroupPremises(targetCoverage, targetPresheaf, imageObject, family0,
					At(
						first_cech.FirstCechCoverOperations,
						R,
						CPrime,
						JPrime,
						FPrime,
						resPrime,
						UPrime,
						c.TermAs[Set[M]]("image(Θ.map, S)"))),
				labels...)
			linear := c.Have(
				"on the cocycles on S the transport is linear",
				"module_homomorphism(R, «cycles»(S), «image cycles»(S), «transported»(S))",
				By(
					presheaf,
					transport,
					family0,
					transportCechCycleModule.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, S)))
			return linear, operations, imageOperations
		}
		operations := a.Have(
			"the transport of classes keeps the carriers, sums and multiples",
			"(∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). "+
				"    γ ∈ «first».carrier ⇒ «transport class»(γ) ∈ «image first».carrier) ∧ "+
				"(∀γ δ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). "+
				"    γ ∈ «first».carrier ∧ δ ∈ «first».carrier ⇒ "+
				"    «transport class»(«first».add(γ, δ)) = "+
				"    «image first».add(«transport class»(γ), «transport class»(δ))) ∧ "+
				"(∀r:B. ∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). "+
				"    r ∈ R.carrier ∧ γ ∈ «first».carrier ⇒ "+
				"    «transport class»(«first».smul(r, γ)) = «image first».smul(r, «transport class»(γ)))",
			SplitConjAll(
				Case(
					"the transport of a class is a class",
					Derive(func(c *Argument) {
						γ := c.FixAs[Class]("γ")
						S, x, represented := c.Obtain2As[Set[M], Co](
							"γ is the class of a cocycle x on a covering family S",
							"∃S:set(M). ∃x:(prod(num, num → prod(M, M)) → D). "+
								"    S ∈ J(U) ∧ x ∈ cocycles(«cech»(S), 1) ∧ γ = «class»(S, x)",
							By(c.Assume(), first_cech.FirstCechRepresented.At(R, C, J, F, res, U, γ)))
						c.Show(
							"its transport is the class of a cocycle on a covering family",
							By(
								c.Have(
									"the transport of γ is the class of the transport of x on the image of S",
									"∃V:set(M). ∃y:(prod(num, num → prod(M, M)) → E). "+
										"    V ∈ J'(Θ.obj(U)) ∧ "+
										"    y ∈ cocycles(site_cech_complex(R, C', F', res', V), 1) ∧ "+
										"    «transport class»(γ) = site_cech_class(R, C', J', F', res', Θ.obj(U), V, y)",
									Derive(func(d *Argument) {
										d.Take(d.TermAs[Set[M]]("image(Θ.map, S)"))
										d.Take(d.TermAs[Im]("«transported»(S, x)"))
										d.Show(
											"by the transport of the class of x",
											By(coverage, presheaf, transport, object, represented, value(S, x)))
									})),
								At(
									first_cech.FirstCechRepresented,
									R,
									CPrime,
									JPrime,
									FPrime,
									resPrime,
									UPrime,
									c.TermAs[ImageClass]("«transport class»(γ)"))))
					})),
				Case(
					"the transport of a sum is the sum of the transports",
					Derive(func(c *Argument) {
						γ, δ := c.FixAs[Class]("γ"), c.FixAs[Class]("δ")
						S, x, y, _, data := c.Obtain4As[Set[M], Co, Co, Co](
							"γ and δ are classes of cocycles x and y on one covering family S",
							"∃S:set(M). ∃x y z:(prod(num, num → prod(M, M)) → D). "+
								"    S ∈ J(U) ∧ "+
								"    x ∈ cocycles(«cech»(S), 1) ∧ "+
								"    y ∈ cocycles(«cech»(S), 1) ∧ "+
								"    z ∈ cocycles(«cech»(S), 1) ∧ "+
								"    «class»(S, x) = γ ∧ "+
								"    «class»(S, y) = δ ∧ "+
								"    «class»(S, z) = γ",
							By(
								coverage,
								presheaf,
								object,
								c.Assume(),
								first_cech.FirstCechCommonRepresentatives.At(R, C, J, F, res, U, γ, δ, γ)))
						part := c.Conjuncts(
							data,
							"S covers U",
							"x is a cocycle",
							"y is a cocycle",
							"z is a cocycle",
							"γ is the class of x",
							"δ is the class of y",
							"γ is the class of z")
						linear, ops, imageOps := local(c, S, part[0])
						sum := c.TermAs[Co]("«cycles»(S).add(x, y)")
						xImage, yImage := c.TermAs[Im]("«transported»(S, x)"), c.TermAs[Im]("«transported»(S, y)")
						member := c.Have(
							"x + y is a cocycle",
							"«cycles»(S).add(x, y) ∈ cocycles(«cech»(S), 1)",
							By(part[1], part[2], group.MulIn.Read(module.AddGroupOn.Read(ops[0])).AsFact().At(x, y)))
						inputs := c.Have(
							"γ and δ go to the classes of the transports of x and y",
							"«transport class»(γ) = «class image»(S, x) ∧ "+
								"«transport class»(δ) = «class image»(S, y) ∧ "+
								"«transported»(S, x) ∈ «image cycles»(S).carrier ∧ "+
								"«transported»(S, y) ∈ «image cycles»(S).carrier",
							By(
								coverage,
								presheaf,
								transport,
								object,
								part[0],
								part[1],
								part[2],
								part[4],
								part[5],
								value(S, x),
								value(S, y)))
						sumImage := c.Have(
							"γ + δ goes to the class of the transport of x + y",
							"«transport class»(«first».add(γ, δ)) = «class image»(S, «cycles»(S).add(x, y))",
							By(
								coverage,
								presheaf,
								transport,
								object,
								part[0],
								part[1],
								part[2],
								part[4],
								part[5],
								member,
								ops[3].At(x, y),
								value(S, sum)))
						c.Show(
							"the transport of cocycles is additive",
							By(
								inputs,
								sumImage,
								part[1],
								part[2],
								imageOps[3].At(xImage, yImage),
								module_homomorphism.HomAdd.Read(linear).AsFact().At(x, y)))
					})),
				Case(
					"the transport of a multiple is the multiple of the transport",
					Derive(func(c *Argument) {
						r := c.FixAs[B]("r")
						γ := c.FixAs[Class]("γ")
						guard := c.Conjuncts(
							c.Assume(),
							"r is a scalar",
							"γ is a class")
						S, x, represented := c.Obtain2As[Set[M], Co](
							"γ is the class of a cocycle x on a covering family S",
							"∃S:set(M). ∃x:(prod(num, num → prod(M, M)) → D). "+
								"    S ∈ J(U) ∧ x ∈ cocycles(«cech»(S), 1) ∧ γ = «class»(S, x)",
							By(guard[1], first_cech.FirstCechRepresented.At(R, C, J, F, res, U, γ)))
						part := c.Conjuncts(
							represented,
							"S covers U",
							"x is a cocycle",
							"γ is the class of x")
						linear, ops, imageOps := local(c, S, part[0])
						multiple := c.TermAs[Co]("«cycles»(S).smul(r, x)")
						xImage := c.TermAs[Im]("«transported»(S, x)")
						member := c.Have(
							"r x is a cocycle",
							"«cycles»(S).smul(r, x) ∈ cocycles(«cech»(S), 1)",
							By(guard[0], part[1], module.SmulIn.Read(ops[0]).AsFact().At(r, x)))
						input := c.Have(
							"γ goes to the class of the transport of x",
							"«transport class»(γ) = «class image»(S, x) ∧ «transported»(S, x) ∈ «image cycles»(S).carrier",
							By(coverage, presheaf, transport, object, part[0], part[1], part[2], value(S, x)))
						multipleImage := c.Have(
							"r γ goes to the class of the transport of r x",
							"«transport class»(«first».smul(r, γ)) = «class image»(S, «cycles»(S).smul(r, x))",
							By(
								coverage,
								presheaf,
								transport,
								object,
								guard[0],
								part[0],
								part[1],
								part[2],
								member,
								ops[5].At(r, x),
								value(S, multiple)))
						c.Show(
							"the transport of cocycles commutes with scaling",
							By(
								guard[0],
								part[1],
								input,
								multipleImage,
								imageOps[5].At(r, xImage),
								module_homomorphism.HomSmul.Read(linear).AsFact().At(r, x)))
					}))))
		a.Show(
			"the transport of classes is linear",
			By(
				source,
				target,
				operations,
				module_homomorphism.ModuleHomomorphismDef.At(
					R,
					a.TermAs[ModuleOps[B, Class]]("«first»"),
					a.TermAs[ModuleOps[B, ImageClass]]("«image first»"),
					a.TermAs[Fun[Class, ImageClass]]("«transport class»"))))
	}),
})}

// transportFirstCechComposition — transporting first Čech classes along a
// composite of two transports is transporting along one and then the
// other: on a representative the two transported cocycles are one.
var transportFirstCechComposition = transportFirstCechCompositionThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechComposition",
	Key:  "prop_56186bf879b813f8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ')",
			"U ∈ C.objects",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_transport(R, " +
			"    C, " +
			"    C'', " +
			"    J'', " +
			"    F'', " +
			"    res'', " +
			"    functor_compose(C, Θ', Θ), " +
			"    «composite sections», " +
			"    U, " +
			"    γ) = " +
			"site_first_cohomology_transport(R, " +
			"    C', " +
			"    C'', " +
			"    J'', " +
			"    F'', " +
			"    res'', " +
			"    Θ', " +
			"    θ', " +
			"    Θ.obj(U), " +
			"    site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ))",
		Abbrev: Abbrev{
			{Name: "composite sections", Text: "λW:A. λx:D. θ'(Θ.obj(W), θ(W, x))"},
			{Name: "first preimage", Text: "inverse_on(overlap_tuples(C, S, 1), overlap_image(Θ))"},
			{Name: "first transport", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, S), 1), " +
				"        θ(overlap_source(C, «first preimage»(u)), β(«first preimage»(u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "second preimage", Text: "inverse_on(overlap_tuples(C', image(Θ.map, S), 1), " +
				"    overlap_image(Θ'))"},
			{Name: "second transport", Text: "λβ:(prod(num, num → prod(M, M)) → E). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C'', image(Θ'.map, image(Θ.map, S)), 1), " +
				"        θ'(overlap_source(C', «second preimage»(u)), β(«second preimage»(u))), " +
				"        F''(overlap_source(C'', u)).zero)"},
			{Name: "composite preimage", Text: "inverse_on(overlap_tuples(C, S, 1), " +
				"    overlap_image(functor_compose(C, Θ', Θ)))"},
			{Name: "composite transport", Text: "λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C'', image(functor_compose(C, Θ', Θ).map, S), 1), " +
				"        θ'(Θ.obj(overlap_source(C, «composite preimage»(u))), " +
				"            θ(overlap_source(C, «composite preimage»(u)), β(«composite preimage»(u)))), " +
				"        F''(overlap_source(C'', u)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		CDoublePrime *Expr[CategoryOps[A, M]],
		JDoublePrime *Arrow2[A, Set[M], Bool],
		FDoublePrime *Arrow[A, ModuleOps[B, site.H]],
		resDoublePrime *Arrow2[M, site.H, site.H],
		ΘPrime *Expr[FunctorOps[A, M, A, M]],
		θPrime *Arrow2[A, E, site.H],
		U *Expr[A],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, presheaf, first, second, object, class Fact,
	) {
		firstSites := Read(site_isomorphism.SiteTransportSites, first)
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(site_isomorphism.IsomorphismOfSitesCategories, firstSites))
		S, c, represented := a.Obtain2As[Set[M], Fun[overlapTuple, D]](
			"γ is the class of a cocycle c on a covering family S",
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). "+
				"    S ∈ J(U) ∧ "+
				"    c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ "+
				"    γ = site_cech_class(R, C, J, F, res, U, S, c)",
			By(class, first_cech.FirstCechRepresented.At(R, C, J, F, res, U, γ)))
		w := a.Conjuncts(
			represented,
			"S covers U",
			"c is a cocycle",
			"γ is the class of c")
		once := a.TermAs[Fun[overlapTuple, E]]("«first transport»(c)")
		composite := a.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C, Θ', Θ)")
		compositeSections := a.TermAs[Fun2[A, D, site.H]]("«composite sections»")
		UPrime := a.TermAs[A]("Θ.obj(U)")
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		composed := a.Have(
			"the composite is a transport",
			"site_transport(R, "+
				"    C, "+
				"    J, "+
				"    F, "+
				"    res, "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    functor_compose(C, Θ', Θ), "+
				"    «composite sections»)",
			By(
				coverage,
				first,
				second,
				At(
					site_isomorphism.TransportSiteCompose,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					CDoublePrime,
					JDoublePrime,
					FDoublePrime,
					resDoublePrime,
					ΘPrime,
					θPrime)))
		middlePresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				first,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		middleCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, firstSites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		middleObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		covers := a.Conjuncts(
			GroupPremises(
				coverage,
				firstSites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		inMorphisms := a.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(w[0], covers.At(S)))
		onceClass := a.Have(
			"the first transport of γ is the class of the transport of c on the image of S",
			"site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ) = "+
				"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «first transport»(c)) ∧ "+
				"image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ "+
				"«first transport»(c) ∈ cocycles(site_cech_complex(R, C', F', res', image(Θ.map, S)), 1)",
			w[2].Rw(),
			By(
				coverage,
				presheaf,
				first,
				object,
				w[0],
				w[1],
				transportClassValue.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, U, S, c)))
		parts := a.Conjuncts(
			onceClass,
			"the class of the first transport",
			"the image of S covers",
			"the first transport is a cocycle")
		left := a.Have(
			"the composite transport of γ is the class of the composite transport of c",
			"site_first_cohomology_transport(R, "+
				"    C, "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    functor_compose(C, Θ', Θ), "+
				"    «composite sections», "+
				"    U, "+
				"    γ) = "+
				"site_cech_class(R, "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    functor_compose(C, Θ', Θ).obj(U), "+
				"    image(functor_compose(C, Θ', Θ).map, S), "+
				"    «composite transport»(c))",
			w[2].Rw(),
			By(
				coverage,
				presheaf,
				composed,
				object,
				w[0],
				w[1],
				At(
					transportClassValue,
					R,
					C,
					J,
					F,
					res,
					CDoublePrime,
					JDoublePrime,
					FDoublePrime,
					resDoublePrime,
					composite,
					compositeSections,
					U,
					S,
					c)))
		right := a.Have(
			"the second transport of the first is the class of the second transport of the first",
			"site_first_cohomology_transport(R, "+
				"    C', "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    Θ', "+
				"    θ', "+
				"    Θ.obj(U), "+
				"    site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ)) = "+
				"site_cech_class(R, "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    Θ'.obj(Θ.obj(U)), "+
				"    image(Θ'.map, image(Θ.map, S)), "+
				"    «second transport»(«first transport»(c)))",
			parts[0].Rw(),
			By(
				middleCoverage,
				middlePresheaf,
				second,
				middleObject,
				parts[1],
				parts[2],
				At(
					transportClassValue,
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					CDoublePrime,
					JDoublePrime,
					FDoublePrime,
					resDoublePrime,
					ΘPrime,
					θPrime,
					UPrime,
					imageS,
					once)))
		one := a.Ctx().Nat(1)
		cochain := a.Have(
			"the composite transport of c is the second transport of the first",
			"«composite transport»(c) = «second transport»(«first transport»(c))",
			By(
				first,
				second,
				inMorphisms,
				w[1],
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				At(
					transportCochainComposition,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					CDoublePrime,
					JDoublePrime,
					FDoublePrime,
					resDoublePrime,
					ΘPrime,
					θPrime,
					S,
					one,
					c)))
		values := a.Conjuncts(
			category.FunctorComposeApply.At(C, ΘPrime, Θ),
			"on objects the composite is Θ' after Θ",
			"on morphisms the composite is Θ' after Θ")[0]
		a.Show(
			"the two classes are one",
			By(
				left,
				right,
				object,
				values.At(U),
				inMorphisms,
				category.FunctorComposeImage.At(C, Θ, ΘPrime, S),
				cochain))
	}),
})}

// transportFirstIdentityOnCarriers — an automorphism of a site fixing
// every object, morphism and section fixes every first Čech class: the
// identities are a natural transformation from the identity to it.
var transportFirstIdentityOnCarriers = transportFirstIdentityOnCarriersThm{family.Add(registry.ProofEntry{
	Name: "transportFirstIdentityOnCarriers",
	Key:  "prop_abcd84e7c87e2ccf",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀ψ:(A → D → D). " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"site_transport(R, C, J, F, res, C, J, F, res, Θ, ψ)",
			"∀W:A. W ∈ C.objects ⇒ Θ.obj(W) = W",
			"∀f:M. f ∈ C.morphisms ⇒ Θ.map(f) = f",
			"∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ ψ(W, x) = x",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_transport(R, C, C, J, F, res, Θ, ψ, U, γ) = γ",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		Θ *Expr[FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, presheaf, object, transport, objects, morphisms, sections, class Fact,
	) {
		category0 := a.Have(
			"C is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		identity := a.TermAs[Fun[A, M]]("C.identity")
		identities := a.Conjuncts(
			category.IdentityFunctorApply.At(C),
			"the identity functor on objects",
			"the identity functor on morphisms")
		natural := a.Have(
			"the identities are a natural transformation from the identity functor to Θ",
			"natural_transformation(C, C, identity_functor(C), Θ, C.identity)",
			category.NaturalTransformationDef.Intro(By(
				category.IdentityFunctorFunctor.Read(category0),
				category.IsomorphismOfCategoriesFunctor.Read(
					Read(
						site_isomorphism.IsomorphismOfSitesCategories,
						Read(site_isomorphism.SiteTransportSites, transport))),
				a.Have(
					"the identity of W runs from W to Θ.obj(W)",
					Statement{
						Binders: "∀W:A.",
						Hypotheses: []string{
							"W ∈ C.objects",
						},
						Conclusion: "C.identity(W) ∈ C.morphisms ∧ " +
							"C.source(C.identity(W)) = identity_functor(C).obj(W) ∧ " +
							"C.target(C.identity(W)) = Θ.obj(W)",
					},
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						c.Show(
							"Θ fixes W",
							By(
								Normalized,
								c.Assume(),
								objects.At(W),
								identities[0].At(W),
								category.IdentityMorphism.Read(category0).AsFact().At(W)))
					})),
				a.Have(
					"the squares of the identities commute",
					Statement{
						Binders: "∀f:M.",
						Hypotheses: []string{
							"f ∈ C.morphisms",
						},
						Conclusion: "C.compose(Θ.map(f), C.identity(C.source(f))) = " +
							"C.compose(C.identity(C.target(f)), identity_functor(C).map(f))",
					},
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						c.Show(
							"Θ fixes f, and both composites are f",
							By(
								Normalized,
								c.Assume(),
								morphisms.At(f),
								identities[1].At(f),
								category.LeftUnit.Read(category0).AsFact().At(f),
								category.RightUnit.Read(category0).AsFact().At(f)))
					})))))
		restriction := a.Conjuncts(
			a.Unfolded(site.ModulePresheafSets.Read(presheaf), site.SitePresheafDef),
			"C is a category",
			"restriction keeps sections",
			"the identity restricts to the identity",
			"restrictions compose")[2]
		undone := a.Have(
			"restricting ψ of a section along the identity gives the section",
			"∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ res(C.identity(W), ψ(W, x)) = x",
			Derive(func(c *Argument) {
				W, x := c.FixAs[A]("W"), c.FixAs[D]("x")
				c.Show(
					"ψ and the identity both fix x",
					By(c.Assume(), sections.At(W, x), restriction.At(W, x)))
			}))
		a.Show(
			"an automorphism with the identities as natural transformation fixes the class",
			By(
				coverage,
				presheaf,
				object,
				transport,
				natural,
				undone,
				class,
				transportFirstCechAutomorphism.At(R, C, J, F, res, U, Θ, ψ, identity, γ)))
	}),
})}

// transportFirstCechIsomorphism — the transport of first Čech classes is
// an isomorphism of modules: it is linear, and the transport along the
// inverse is a two-sided inverse, since composing either way is the
// transport along a round trip, which fixes every object, morphism and
// section.
var transportFirstCechIsomorphism = transportFirstCechIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechIsomorphism",
	Key:  "prop_d8a4d03e952d1e69",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, «first», «image first», «transport class»)",
		Abbrev: Abbrev{
			{Name: "image first", Text: "site_first_cohomology(R, C', J', F', res', Θ.obj(U))"},
			{Name: "transport class", Text: "site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U)"},
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse sections", Text: "λV:A. " +
				"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))"},
			{Name: "inverse class", Text: "site_first_cohomology_transport(R, " +
				"    C', " +
				"    C, " +
				"    J, " +
				"    F, " +
				"    res, " +
				"    «inverse», " +
				"    «inverse sections», " +
				"    Θ.obj(U))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		coverage, presheaf, transport, object Fact,
	) {
		type Class = Set[Prod[Set[M], Fun[overlapTuple, D]]]
		type ImageClass = Set[Prod[Set[M], Fun[overlapTuple, E]]]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		UPrime := a.TermAs[A]("Θ.obj(U)")
		inverse := a.TermAs[FunctorOps[A, M, A, M]]("«inverse»")
		inverseSections := a.TermAs[Fun2[A, E, D]]("«inverse sections»")
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		targetPresheaf := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C', F', res')",
			By(
				presheaf,
				transport,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		back := a.Have(
			"the inverse carries the image of U back to U",
			"«inverse».obj(Θ.obj(U)) = U",
			Simp(Fwd(category.FunctorObjDef)),
			By(
				object,
				category.IsomorphismOfCategoriesObjects.Read(iso),
				functions.InverseOnLeft.At(a.TermAs[Set[A]]("C.objects"), a.TermAs[Fun[A, A]]("Θ.obj"), U)))
		inverseTransport := a.Have(
			"the inverse is a transport back",
			"site_transport(R, C', J', F', res', C, J, F, res, «inverse», «inverse sections»)",
			By(
				coverage,
				presheaf,
				transport,
				site_isomorphism.TransportSiteInverse.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)))
		leftTrip := a.Have(
			"the transport followed by its inverse is a transport of F to itself",
			"site_transport(R, "+
				"    C, "+
				"    J, "+
				"    F, "+
				"    res, "+
				"    C, "+
				"    J, "+
				"    F, "+
				"    res, "+
				"    functor_compose(C, «inverse», Θ), "+
				"    λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x)))",
			By(
				coverage,
				transport,
				inverseTransport,
				At(
					site_isomorphism.TransportSiteCompose,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					C,
					J,
					F,
					res,
					inverse,
					inverseSections)))
		rightTrip := a.Have(
			"the inverse followed by the transport is a transport of F' to itself",
			"site_transport(R, "+
				"    C', "+
				"    J', "+
				"    F', "+
				"    res', "+
				"    C', "+
				"    J', "+
				"    F', "+
				"    res', "+
				"    functor_compose(C', Θ, «inverse»), "+
				"    λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y)))",
			By(
				targetCoverage,
				inverseTransport,
				transport,
				At(
					site_isomorphism.TransportSiteCompose,
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					C,
					J,
					F,
					res,
					inverse,
					inverseSections,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ)))
		roundTrips := a.Conjuncts(
			GroupPremises(
				transport,
				site_isomorphism.TransportRoundTrip.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ)),
			"the left round trip fixes objects",
			"the left round trip fixes morphisms",
			"the left round trip fixes sections",
			"the right round trip fixes objects",
			"the right round trip fixes morphisms",
			"the right round trip fixes sections")
		forward := a.Have(
			"the transport of classes is linear",
			"module_homomorphism(R, «first», «image first», «transport class»)",
			By(
				coverage,
				presheaf,
				transport,
				object,
				transportFirstCechLinear.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, U)))
		backward := a.Have(
			"the transport of classes along the inverse is linear",
			"module_homomorphism(R, «image first», «first», «inverse class»)",
			By(
				targetCoverage,
				targetPresheaf,
				inverseTransport,
				imageObject,
				back,
				At(
					transportFirstCechLinear,
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					C,
					J,
					F,
					res,
					inverse,
					inverseSections,
					UPrime)))
		leftInverse := a.Have(
			"the inverse undoes the transport of a class of U",
			Statement{
				Binders: "∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
				Hypotheses: []string{
					"γ ∈ «first».carrier",
				},
				Conclusion: "«inverse class»(«transport class»(γ)) = γ",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[Class]("γ")
				member := c.Assume()
				composite := c.Have(
					"the two transports compose to the transport along the left round trip",
					"site_first_cohomology_transport(R, "+
						"    C, "+
						"    C, "+
						"    J, "+
						"    F, "+
						"    res, "+
						"    functor_compose(C, «inverse», Θ), "+
						"    λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x)), "+
						"    U, "+
						"    γ) = "+
						"«inverse class»(«transport class»(γ))",
					By(
						coverage,
						presheaf,
						transport,
						inverseTransport,
						object,
						member,
						transportFirstCechComposition.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ,
							C, J, F, res, inverse, inverseSections, U, γ)))
				c.Show(
					"the left round trip fixes the class",
					By(
						composite,
						coverage,
						presheaf,
						object,
						leftTrip,
						member,
						roundTrips[0],
						roundTrips[1],
						roundTrips[2],
						transportFirstIdentityOnCarriers.At(R, C, J, F, res, U,
							c.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C, «inverse», Θ)"),
							c.TermAs[Fun2[A, D, D]]("λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x))"),
							γ)))
			}))
		rightInverse := a.Have(
			"the transport undoes the inverse on a class of the image of U",
			Statement{
				Binders: "∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → E)).",
				Hypotheses: []string{
					"γ ∈ «image first».carrier",
				},
				Conclusion: "«transport class»(«inverse class»(γ)) = γ",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[ImageClass]("γ")
				member := c.Assume()
				composite := c.Have(
					"the two transports compose to the transport along the right round trip",
					"site_first_cohomology_transport(R, "+
						"    C', "+
						"    C', "+
						"    J', "+
						"    F', "+
						"    res', "+
						"    functor_compose(C', Θ, «inverse»), "+
						"    λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y)), "+
						"    Θ.obj(U), "+
						"    γ) = "+
						"«transport class»(«inverse class»(γ))",
					By(
						targetCoverage,
						targetPresheaf,
						inverseTransport,
						transport,
						imageObject,
						member,
						back,
						At(
							transportFirstCechComposition,
							R,
							CPrime,
							JPrime,
							FPrime,
							resPrime,
							C,
							J,
							F,
							res,
							inverse,
							inverseSections,
							CPrime,
							JPrime,
							FPrime,
							resPrime,
							Θ,
							θ,
							UPrime,
							γ)))
				c.Show(
					"the right round trip fixes the class",
					By(
						composite,
						targetCoverage,
						targetPresheaf,
						imageObject,
						rightTrip,
						member,
						roundTrips[3],
						roundTrips[4],
						roundTrips[5],
						transportFirstIdentityOnCarriers.At(R, CPrime, JPrime, FPrime, resPrime, UPrime,
							c.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C', Θ, «inverse»)"),
							c.TermAs[Fun2[A, E, E]]("λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y))"),
							γ)))
			}))
		transportClass := a.TermAs[Fun[Class, ImageClass]]("«transport class»")
		bijective := a.Have(
			"the two transports are inverse bijections of the carriers",
			"injective_on(«first».carrier, «transport class») ∧ "+
				"image(«transport class», «first».carrier) = «image first».carrier",
			By(
				leftInverse,
				rightInverse,
				module_homomorphism.HomIn.Read(forward),
				module_homomorphism.HomIn.Read(backward),
				functions.TwoSidedInverseBijection.At(
					a.TermAs[Set[Class]]("«first».carrier"),
					a.TermAs[Set[ImageClass]]("«image first».carrier"),
					transportClass,
					a.TermAs[Fun[ImageClass, Class]]("«inverse class»"))))
		a.Show(
			"a linear bijection is an isomorphism",
			By(
				forward,
				bijective,
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					a.TermAs[ModuleOps[B, Class]]("«first»"),
					a.TermAs[ModuleOps[B, ImageClass]]("«image first»"),
					transportClass)))
	}),
})}

// transportFirstCechCoefficientNaturality — the transport of first Čech
// classes commutes with the maps of first Čech cohomology that maps of
// coefficients φ and φ' induce, when τ ∘ φ = φ' ∘ θ: on a representative
// the two routes give one cochain.
var transportFirstCechCoefficientNaturality = transportFirstCechCoefficientNaturalityThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechCoefficientNaturality",
	Key:  "prop_b217f4cbf400a83f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀K:(A → module_ops(B, I)). " +
			"∀r:(M → I → I). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀τ:(A → I → Z). " +
			"∀φ:(A → D → I). " +
			"∀φ':(A → E → Z). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"module_site_presheaf(R, C, K, r)",
			"site_transport(R, C, J, K, r, C', J', K', r', Θ, τ)",
			"site_sheaf_map(R, C, F, res, K, r, φ)",
			"site_sheaf_map(R, C', F', res', K', r', φ')",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, φ(W, s)) = φ'(Θ.obj(W), θ(W, s))",
			"U ∈ C.objects",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_transport(R, " +
			"    C, " +
			"    C', " +
			"    J', " +
			"    K', " +
			"    r', " +
			"    Θ, " +
			"    τ, " +
			"    U, " +
			"    site_first_cohomology_map(R, C, J, K, r, U, φ, γ)) = " +
			"site_first_cohomology_map(R, " +
			"    C', " +
			"    J', " +
			"    K', " +
			"    r', " +
			"    Θ.obj(U), " +
			"    φ', " +
			"    site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ))",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), 1), " +
				"        θ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "transported K", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → I). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), 1), " +
				"        τ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        K'(overlap_source(C', u)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		K *Arrow[A, ModuleOps[B, I]],
		r *Arrow2[M, I, I],
		KPrime *Arrow[A, ModuleOps[B, Z]],
		rPrime *Arrow2[M, Z, Z],
		τ *Arrow2[A, I, Z],
		φ *Arrow2[A, D, I],
		φPrime *Arrow2[A, E, Z],
		U *Expr[A],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, presheaf, transport, presheafK, transportK, sourceMap, targetMap, square, object, class Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type KCo = Fun[overlapTuple, I]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(site_isomorphism.IsomorphismOfSitesCategories, sites))
		one := a.Ctx().Nat(1)
		UPrime := a.TermAs[A]("Θ.obj(U)")
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		targetPresheaves := a.Have(
			"F' and K' are presheaves of modules",
			"module_site_presheaf(R, C', F', res') ∧ module_site_presheaf(R, C', K', r')",
			By(
				presheaf,
				transport,
				presheafK,
				transportK,
				site_isomorphism.TransportTargetPresheaf.At(
					R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ),
				site_isomorphism.TransportTargetPresheaf.At(R, C, J, K, r, CPrime, JPrime, KPrime, rPrime, Θ, τ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		S, c, represented := a.Obtain2As[Set[M], Co](
			"γ is the class of a cocycle c on a covering family S",
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). "+
				"    S ∈ J(U) ∧ "+
				"    c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ "+
				"    γ = site_cech_class(R, C, J, F, res, U, S, c)",
			By(class, first_cech.FirstCechRepresented.At(R, C, J, F, res, U, γ)))
		data := a.Conjuncts(
			represented,
			"S covers U",
			"c is a cocycle",
			"γ is the class of c")
		covers := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		family0 := a.Have(
			"S consists of morphisms, and its image covers the image of U",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ image(Θ.map, S) ⊆ C'.morphisms",
			By(data[0], covers.At(S)))
		Q := a.TermAs[chain_complex.ComplexOps[B, Co]]("site_cech_complex(R, C, F, res, S)")
		QK := a.TermAs[chain_complex.ComplexOps[B, KCo]]("site_cech_complex(R, C, K, r, S)")
		image := a.TermAs[KCo]("site_cech_map(C, K, S, φ, c)")
		cycle := a.Have(
			"the image of c under φ is a cocycle on S",
			"site_cech_map(C, K, S, φ, c) ∈ cocycles(site_cech_complex(R, C, K, r, S), 1)",
			By(
				presheaf,
				presheafK,
				sourceMap,
				family0,
				data[1],
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, K, r, S),
				cech_complex.CechCochainMap.At(R, C, F, res, K, r, S, φ),
				cochain_complex.CochainMapCocycles.At(
					R, Q, QK, a.TermAs[Fun2[Nat, Co, KCo]]("λn:num. site_cech_map(C, K, S, φ)"), one)))
		mapped := a.Have(
			"φ carries γ to the class of the image of c",
			"site_first_cohomology_map(R, C, J, K, r, U, φ, γ) = "+
				"site_cech_class(R, C, J, K, r, U, S, site_cech_map(C, K, S, φ, c))",
			data[2].Rw(),
			By(
				coverage,
				presheaf,
				presheafK,
				sourceMap,
				object,
				data[0],
				data[1],
				first_cech.FirstCohomologyMapClass.At(R, C, J, F, res, U, K, r, φ, S, c)))
		transported := a.Conjuncts(
			a.Have(
				"the transport of γ is the class of the transport of c",
				"site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ) = "+
					"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «transported»(S, c)) ∧ "+
					"«transported»(S, c) ∈ cocycles(site_cech_complex(R, C', F', res', image(Θ.map, S)), 1)",
				data[2].Rw(),
				By(
					coverage,
					presheaf,
					transport,
					object,
					data[0],
					data[1],
					transportClassValue.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, U, S, c))),
			"the transport of γ is the class of the transport of c",
			"the transport of c is a cocycle")
		left := a.Have(
			"the transport of the image of γ is the class of the transport of the image of c",
			"site_first_cohomology_transport(R, "+
				"    C, "+
				"    C', "+
				"    J', "+
				"    K', "+
				"    r', "+
				"    Θ, "+
				"    τ, "+
				"    U, "+
				"    site_first_cohomology_map(R, C, J, K, r, U, φ, γ)) = "+
				"site_cech_class(R, "+
				"    C', "+
				"    J', "+
				"    K', "+
				"    r', "+
				"    Θ.obj(U), "+
				"    image(Θ.map, S), "+
				"    «transported K»(S, site_cech_map(C, K, S, φ, c)))",
			mapped.Rw(),
			By(
				coverage,
				presheafK,
				transportK,
				object,
				data[0],
				cycle,
				transportClassValue.At(R, C, J, K, r, CPrime, JPrime, KPrime, rPrime, Θ, τ, U, S, image)))
		right := a.Have(
			"φ' carries the transport of γ to the class of the image of the transport of c",
			"site_first_cohomology_map(R, "+
				"    C', "+
				"    J', "+
				"    K', "+
				"    r', "+
				"    Θ.obj(U), "+
				"    φ', "+
				"    site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ)) = "+
				"site_cech_class(R, "+
				"    C', "+
				"    J', "+
				"    K', "+
				"    r', "+
				"    Θ.obj(U), "+
				"    image(Θ.map, S), "+
				"    site_cech_map(C', K', image(Θ.map, S), φ', «transported»(S, c)))",
			transported[0].Rw(),
			By(
				targetCoverage,
				targetPresheaves,
				targetMap,
				imageObject,
				family0,
				transported[1],
				first_cech.FirstCohomologyMapClass.At(
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					UPrime,
					KPrime,
					rPrime,
					φPrime,
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					a.TermAs[Fun[overlapTuple, E]]("«transported»(S, c)"))))
		cochains := a.Have(
			"both routes carry c to one cochain",
			"«transported K»(S, site_cech_map(C, K, S, φ, c)) = "+
				"site_cech_map(C', K', image(Θ.map, S), φ', «transported»(S, c))",
			By(
				transport,
				family0,
				targetMap,
				square,
				data[1],
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				At(
					transportCoefficientCochain,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					K,
					KPrime,
					rPrime,
					τ,
					φ,
					φPrime,
					S,
					one,
					c)))
		a.Show(
			"so both routes carry γ to one class",
			By(left, right, cochains))
	}),
})}

// transportFirstCechConnecting — the transport of first Čech classes
// commutes with the connecting maps of two short exact sequences that the
// transports carry to one another: a cocycle with a connecting lift
// transports to a cocycle whose transported lift is a connecting lift of
// the transported section.
var transportFirstCechConnecting = transportFirstCechConnectingThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechConnecting",
	Key:  "prop_7a20a8142930c014",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀K:(A → module_ops(B, I)). " +
			"∀r:(M → I → I). " +
			"∀L:(A → module_ops(B, N)). " +
			"∀v:(M → N → N). " +
			"∀i:(A → D → I). " +
			"∀p:(A → I → N). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀L':(A → module_ops(B, G)). " +
			"∀v':(M → G → G). " +
			"∀i':(A → E → Z). " +
			"∀p':(A → Z → G). " +
			"∀τ:(A → I → Z). " +
			"∀κ:(A → N → G). " +
			"∀U:A. " +
			"∀x:N.",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F, res, K, r, L, v, i, p)",
			"site_short_exact(R, C', J', F', res', K', r', L', v', i', p')",
			"«site transport»",
			"site_transport(R, C, J, K, r, C', J', K', r', Θ, τ)",
			"site_transport(R, C, J, L, v, C', J', L', v', Θ, κ)",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, i(W, s)) = i'(Θ.obj(W), θ(W, s))",
			"∀W:A. ∀s:I. W ∈ C.objects ∧ s ∈ K(W).carrier ⇒ κ(W, p(W, s)) = p'(Θ.obj(W), τ(W, s))",
			"U ∈ C.objects",
			"x ∈ L(U).carrier",
		},
		Conclusion: "site_first_cohomology_transport(R, " +
			"    C, " +
			"    C', " +
			"    J', " +
			"    F', " +
			"    res', " +
			"    Θ, " +
			"    θ, " +
			"    U, " +
			"    site_connecting_map(R, C, J, F, res, K, r, L, v, i, p, U, x)) = " +
			"site_connecting_map(R, C', J', F', res', K', r', L', v', i', p', Θ.obj(U), κ(U, x))",
		Abbrev: Abbrev{
			{Name: "middle", Text: "λY:set(M). site_cech_complex(R, C, K, r, Y)"},
			{Name: "image middle", Text: "λY:set(M). site_cech_complex(R, C', K', r', image(Θ.map, Y))"},
			{Name: "preimage", Text: "λY:set(M). λk:num. " +
				"    inverse_on(overlap_tuples(C, Y, k), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), k), " +
				"        θ(overlap_source(C, «preimage»(Y, k, u)), β(«preimage»(Y, k, u))), " +
				"        F'(overlap_source(C', u)).zero)"},
			{Name: "transported K", Text: "λY:set(M). " +
				"λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → I). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), k), " +
				"        τ(overlap_source(C, «preimage»(Y, k, u)), β(«preimage»(Y, k, u))), " +
				"        K'(overlap_source(C', u)).zero)"},
			{Name: "transported L", Text: "λY:set(M). " +
				"λk:num. " +
				"λβ:(prod(num, num → prod(M, M)) → N). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C', image(Θ.map, Y), k), " +
				"        κ(overlap_source(C, «preimage»(Y, k, u)), β(«preimage»(Y, k, u))), " +
				"        L'(overlap_source(C', u)).zero)"},
			{Name: "lift", Text: "λY:set(M). " +
				"λc:(prod(num, num → prod(M, M)) → D). " +
				"∃b:(prod(num, num → prod(M, M)) → I). " +
				"    b ∈ «middle»(Y).terms(0) ∧ " +
				"    site_cech_map(C, L, Y, p, b) = site_cech_augmentation(C, L, v, Y, x) ∧ " +
				"    site_cech_map(C, K, Y, i, c) = «middle»(Y).d(0, b)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		K *Arrow[A, ModuleOps[B, I]],
		r *Arrow2[M, I, I],
		L *Arrow[A, ModuleOps[B, N]],
		v *Arrow2[M, N, N],
		i *Arrow2[A, D, I],
		p *Arrow2[A, I, N],
		KPrime *Arrow[A, ModuleOps[B, Z]],
		rPrime *Arrow2[M, Z, Z],
		LPrime *Arrow[A, ModuleOps[B, G]],
		vPrime *Arrow2[M, G, G],
		iPrime *Arrow2[A, E, Z],
		pPrime *Arrow2[A, Z, G],
		τ *Arrow2[A, I, Z],
		κ *Arrow2[A, N, G],
		U *Expr[A],
		x *Expr[N],
		coverage, sourceExact, targetExact, transport, transportK, transportL, inclusion, projection, object, section Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Mid = Fun[overlapTuple, I]
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			Read(site_isomorphism.IsomorphismOfSitesCategories, sites))
		zero, one := a.Ctx().Nat(0), a.Ctx().Nat(1)
		UPrime := a.TermAs[A]("Θ.obj(U)")
		targetCoverage := a.Have(
			"J' is a coverage",
			"coverage(C', J')",
			By(coverage, sites, site_isomorphism.IsomorphismOfSitesCoverage.At(C, J, CPrime, JPrime, Θ)))
		imageObject := a.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(object, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		imageSection := a.Have(
			"κ carries x to a section of L' over the image of U",
			"κ(U, x) ∈ L'(Θ.obj(U)).carrier",
			By(
				object,
				section,
				Read(site_isomorphism.SiteTransportSections, transportL).At(U),
				module_homomorphism.ModuleIsomorphismDef,
				module_homomorphism.HomIn))
		source := a.Conjuncts(
			a.Unfolded(sourceExact, site.SiteShortExactDef),
			"F is a sheaf",
			"K is a sheaf",
			"L is a sheaf",
			"i is a map of presheaves",
			"p is a map of presheaves",
			"over each object i is one-to-one with image the kernel of p",
			"p is onto locally")
		target := a.Conjuncts(
			a.Unfolded(targetExact, site.SiteShortExactDef),
			"F' is a sheaf",
			"K' is a sheaf",
			"L' is a sheaf",
			"i' is a map of presheaves",
			"p' is a map of presheaves",
			"over each object i' is one-to-one with image the kernel of p'",
			"p' is onto locally")
		presheaves := a.Have(
			"F, K and L are presheaves of modules",
			"module_site_presheaf(R, C, F, res) ∧ "+
				"module_site_presheaf(R, C, K, r) ∧ "+
				"module_site_presheaf(R, C, L, v)",
			By(
				a.Unfolded(source[0], site.ModuleSiteSheafDef),
				a.Unfolded(source[1], site.ModuleSiteSheafDef),
				a.Unfolded(source[2], site.ModuleSiteSheafDef)))
		S, c, witness := a.Obtain2As[Set[M], Co](
			"x has a connecting witness: a cocycle c on a covering family S with a lift",
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). "+
				"    S ∈ J(U) ∧ c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ «lift»(S, c)",
			By(
				coverage,
				sourceExact,
				object,
				section,
				first_cech_sequence.CechConnectingWitnessExists.At(R, C, J, F, res, K, r, L, v, i, p, U, x)))
		w := a.Conjuncts(
			witness,
			"S covers U",
			"c is a cocycle",
			"c has a lift")
		beta, lifted := a.UnpackAs[Mid](w[2], "b")
		m := a.Conjuncts(
			lifted,
			"b is a 0-cochain of K",
			"p carries b to the augmentation of x",
			"i carries c to the differential of b")
		SPrime := a.TermAs[Set[M]]("image(Θ.map, S)")
		cPrime := a.TermAs[Fun[overlapTuple, E]]("«transported»(S, 1, c)")
		betaPrime := a.TermAs[Fun[overlapTuple, Z]]("«transported K»(S, 0, b)")
		value := a.Have(
			"the connecting class of x is the class of c",
			"site_connecting_map(R, C, J, F, res, K, r, L, v, i, p, U, x) = "+
				"site_cech_class(R, C, J, F, res, U, S, c)",
			By(
				coverage,
				sourceExact,
				object,
				section,
				witness,
				first_cech_sequence.CechConnectingWitnessValue.At(R, C, J, F, res, K, r, L, v, i, p, U, x, S, c)))
		classValue := a.Have(
			"its transport is the class of the transport of c",
			"site_first_cohomology_transport(R, "+
				"    C, "+
				"    C', "+
				"    J', "+
				"    F', "+
				"    res', "+
				"    Θ, "+
				"    θ, "+
				"    U, "+
				"    site_connecting_map(R, C, J, F, res, K, r, L, v, i, p, U, x)) = "+
				"site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), «transported»(S, 1, c)) ∧ "+
				"image(Θ.map, S) ∈ J'(Θ.obj(U)) ∧ "+
				"«transported»(S, 1, c) ∈ cocycles(site_cech_complex(R, C', F', res', image(Θ.map, S)), 1)",
			value.Rw(),
			By(
				coverage,
				presheaves,
				transport,
				object,
				w[0],
				w[1],
				transportClassValue.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ, U, S, c)))
		covers := a.Conjuncts(
			GroupPremises(
				coverage,
				sites,
				object,
				site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, CPrime, JPrime, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		family0 := a.Have(
			"S and its image consist of morphisms",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ⊆ C'.morphisms",
			By(w[0], covers.At(S)))
		terms := a.Have(
			"c and b are cochains",
			"c ∈ site_cech_terms(C, F, res, S, 1) ∧ b ∈ site_cech_terms(C, K, r, S, 0)",
			By(
				w[1],
				a.Simplified(m[0], Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c)))
		liftPrime := a.Have(
			"the transport of b is a 0-cochain of K'",
			"«transported K»(S, 0, b) ∈ «image middle»(S).terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(
				transportK,
				family0,
				terms,
				At(
					cechTransportCochainTerms,
					R,
					C,
					J,
					K,
					r,
					CPrime,
					JPrime,
					KPrime,
					rPrime,
					Θ,
					τ,
					S,
					zero,
					beta)))
		projected := a.Have(
			"p' carries the transport of b to the transport of the image of b",
			"site_cech_map(C', L', image(Θ.map, S), p', «transported K»(S, 0, b)) = "+
				"«transported L»(S, 0, site_cech_map(C, L, S, p, b))",
			By(
				transportK,
				family0,
				target[4],
				projection,
				terms,
				At(
					transportCoefficientCochain,
					R,
					C,
					J,
					K,
					r,
					CPrime,
					JPrime,
					KPrime,
					rPrime,
					Θ,
					τ,
					L,
					LPrime,
					vPrime,
					κ,
					p,
					pPrime,
					S,
					zero,
					beta)))
		quotient := a.Have(
			"so it carries it to the augmentation of κ(U, x)",
			"site_cech_map(C', L', image(Θ.map, S), p', «transported K»(S, 0, b)) = "+
				"site_cech_augmentation(C', L', v', image(Θ.map, S), κ(U, x))",
			By(
				projected,
				m[1],
				coverage,
				presheaves,
				transportL,
				object,
				w[0],
				section,
				At(
					transportCechAugmentation, R, C, J, L, v, CPrime, JPrime, LPrime, vPrime, Θ, κ, U, S, x)))
		included := a.Have(
			"i' carries the transport of c to the transport of the image of c",
			"site_cech_map(C', K', image(Θ.map, S), i', «transported»(S, 1, c)) = "+
				"«transported K»(S, 1, site_cech_map(C, K, S, i, c))",
			By(
				transport,
				family0,
				target[3],
				inclusion,
				terms,
				At(
					transportCoefficientCochain,
					R,
					C,
					J,
					F,
					res,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					Θ,
					θ,
					K,
					KPrime,
					rPrime,
					τ,
					i,
					iPrime,
					S,
					one,
					c)))
		cochainMap := a.Have(
			"the transport of cochains of K is a cochain map",
			"cochain_map(R, «middle»(S), «image middle»(S), «transported K»(S))",
			By(
				presheaves,
				transportK,
				family0,
				cechTransportCochainMap.At(R, C, J, K, r, CPrime, JPrime, KPrime, rPrime, Θ, τ, S)))
		differential := a.Have(
			"i' carries the transport of c to the differential of the transport of b",
			"site_cech_map(C', K', image(Θ.map, S), i', «transported»(S, 1, c)) = "+
				"«image middle»(S).d(0, «transported K»(S, 0, b))",
			By(
				included,
				m[0],
				m[2],
				a.Have(
					"one is the successor of zero",
					"0 + 1 = 1",
					ByArith()),
				cochain_complex.CochainMapSquare.Read(cochainMap).AsFact().At(zero, beta)))
		imageLift := a.Have(
			"the transport of b lifts the transport of c over κ(U, x)",
			"∃e:(prod(num, num → prod(M, M)) → Z). "+
				"    e ∈ «image middle»(S).terms(0) ∧ "+
				"    site_cech_map(C', L', image(Θ.map, S), p', e) = "+
				"    site_cech_augmentation(C', L', v', image(Θ.map, S), κ(U, x)) ∧ "+
				"    site_cech_map(C', K', image(Θ.map, S), i', «transported»(S, 1, c)) = "+
				"    «image middle»(S).d(0, e)",
			Derive(func(d *Argument) {
				d.Take(betaPrime)
				d.Show(
					"the transported lift",
					By(liftPrime, quotient, differential))
			}))
		a.Show(
			"the transport of c with the transport of b is a connecting witness of κ(U, x)",
			By(
				targetCoverage,
				targetExact,
				imageObject,
				imageSection,
				classValue,
				imageLift,
				At(
					first_cech_sequence.CechConnectingWitnessValue,
					R,
					CPrime,
					JPrime,
					FPrime,
					resPrime,
					KPrime,
					rPrime,
					LPrime,
					vPrime,
					iPrime,
					pPrime,
					UPrime,
					a.TermAs[G]("κ(U, x)"),
					SPrime,
					cPrime)))
	}),
})}

// transportAutomorphismRefinement — for an endofunctor Θ of a site with a
// natural transformation η from the identity that is the identity at U,
// Θ fixes U and the image of a covering family S of U is refined by S:
// a member f of S factors as Θ.map(f) after η at its source.
var transportAutomorphismRefinement = transportAutomorphismRefinementThm{family.Add(registry.ProofEntry{
	Name: "transportAutomorphismRefinement",
	Key:  "prop_8162c2a2aa10c19a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀U:A. " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀η:(A → M). " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"natural_transformation(C, C, identity_functor(C), Θ, η)",
			"η(U) = C.identity(U)",
		},
		Conclusion: "Θ.obj(U) = U ∧ site_refinement(C, image(Θ.map, S), S, «fixing refinement»)",
		Abbrev: Abbrev{
			{Name: "fixing refinement", Text: "λf:M. (Θ.map(f), η(C.source(f)))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		U *Expr[A],
		Θ *Expr[FunctorOps[A, M, A, M]],
		η *Arrow[A, M],
		S *Expr[Set[M]],
		coverage, object, covers, natural, base Fact,
	) {
		siteCategory := a.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		identities := a.Conjuncts(
			category.IdentityFunctorApply.At(C),
			"the identity functor on objects",
			"the identity functor on morphisms")
		components := category.NaturalComponent.Read(natural).AsFact()
		squares := category.NaturalSquare.Read(natural).AsFact()
		functor := category.NaturalTargetFunctor.Read(natural)
		push := a.TermAs[Fun[M, M]]("Θ.map")
		fixed := a.Have(
			"Θ fixes U, the target of η(U)",
			"Θ.obj(U) = U",
			By(
				Normalized,
				object,
				base,
				components.At(U),
				identities[0].At(U),
				category.IdentityMorphism.Read(siteCategory).AsFact().At(U)))
		factors := a.Have(
			"each member of S factors through its image along η at its source",
			Statement{
				Binders: "∀g:M.",
				Hypotheses: []string{
					"g ∈ S",
				},
				Conclusion: "fst(«fixing refinement»(g)) ∈ image(Θ.map, S) ∧ " +
					"snd(«fixing refinement»(g)) ∈ C.morphisms ∧ " +
					"C.source(snd(«fixing refinement»(g))) = C.source(g) ∧ " +
					"C.target(snd(«fixing refinement»(g))) = C.source(fst(«fixing refinement»(g))) ∧ " +
					"C.compose(fst(«fixing refinement»(g)), snd(«fixing refinement»(g))) = g",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[M]("g")
				member := c.Assume()
				V := c.TermAs[A]("C.source(g)")
				arrow := c.Have(
					"g is a morphism into U",
					"g ∈ C.morphisms ∧ C.target(g) = U",
					By(coverage, object, covers, member, site.CoverageArrows.At(C, J, U, S, g)))
				source := c.Have(
					"the source of g is an object",
					"C.source(g) ∈ C.objects",
					By(arrow, category.MorphismEnds.Read(siteCategory).AsFact().At(g)))
				composite := c.Have(
					"Θ.map(g) after η at the source of g is g",
					"C.compose(Θ.map(g), η(C.source(g))) = g",
					By(
						arrow,
						base,
						squares.At(g),
						identities[1].At(g),
						category.LeftUnit.Read(siteCategory).AsFact().At(g)))
				c.Show(
					"read the factors",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(
						member,
						source,
						components.At(V),
						identities[0].At(V),
						composite,
						arrow,
						set_image.FunInImage.At(push, S, g),
						category.FunctorMapEnds.Read(functor).AsFact().At(g)))
			}))
		a.Show(
			"S refines its image",
			By(
				fixed,
				factors,
				At(
					site.SiteRefinementDef,
					C,
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					S,
					a.TermAs[Fun[M, Prod[M, M]]]("«fixing refinement»"))))
	}),
})}

// transportAutomorphismRefinedTuple — refining a tuple through the image
// of each member and η at its source is pulling the image of the tuple
// back along η at its object, when the squares of η commute.
var transportAutomorphismRefinedTuple = transportAutomorphismRefinedTupleThm{family.Add(registry.ProofEntry{
	Name: "transportAutomorphismRefinedTuple",
	Key:  "prop_179ea90e8f86e7e",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀η:(A → M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"t ∈ overlap_tuples(C, S, n)",
			"∀f:M. f ∈ C.morphisms ⇒ C.compose(Θ.map(f), η(C.source(f))) = C.compose(η(C.target(f)), f)",
		},
		Conclusion: "overlap_refine(C, «fixing refinement», t) = " +
			"overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t)))",
		Abbrev: Abbrev{
			{Name: "fixing refinement", Text: "λf:M. (Θ.map(f), η(C.source(f)))"},
		},
	}, func(
		a *Argument,
		C *Expr[CategoryOps[A, M]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		η *Arrow[A, M],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		tuple, squares Fact,
	) {
		type Entries = Fun[Nat, Prod[M, M]]
		data := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"t has degree n",
			"its entries up to n",
			"its padding")
		fst := pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		snd := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Entries]())
		refined := a.TermAs[overlapTuple]("overlap_refine(C, «fixing refinement», t)")
		pulled := a.TermAs[overlapTuple]("overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t)))")
		degree := a.Have(
			"both keep the degree of t",
			"fst(overlap_refine(C, «fixing refinement», t)) = "+
				"fst(overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t))))",
			Simp(
				Fwd(cech_refinement.OverlapRefineDef),
				Fwd(cech_complex.OverlapPullDef),
				Fwd(cech_complex.OverlapImageDef),
				Fwd(fst)),
			Basic())
		entries := a.Have(
			"they have the same entries",
			"snd(overlap_refine(C, «fixing refinement», t)) = "+
				"snd(overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t))))",
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j ≤ fst(t)"))
				c.When(
					"up to the degree the square of η at the leg",
					func(d *Argument, active Fact) {
						within := d.Have(
							"j is at most n",
							"j ≤ n",
							ByArith(active, data[0]))
						leg := d.TermAs[M]("snd(snd(t, j))")
						shape := d.Have(
							"the leg runs from the object of t to the source of the member",
							"snd(snd(t, j)) ∈ C.morphisms ∧ "+
								"C.source(snd(snd(t, j))) = overlap_source(C, t) ∧ "+
								"C.target(snd(snd(t, j))) = C.source(fst(snd(t, j)))",
							Simp(Fwd(cech_complex.OverlapSourceDef)),
							By(within, data[1].At(j)))
						d.Show(
							"read both entries",
							Simp(
								Fwd(cech_refinement.OverlapRefineDef),
								Fwd(cech_complex.OverlapPullDef),
								Fwd(cech_complex.OverlapImageDef),
								Fwd(fst),
								Fwd(snd),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd)),
							By(Normalized, active, shape, squares.At(leg)))
					})
				c.Otherwise(
					"past the degree both are junk",
					func(d *Argument, off Fact) {
						d.Show(
							"the padding",
							Simp(
								Fwd(cech_refinement.OverlapRefineDef),
								Fwd(cech_complex.OverlapPullDef),
								Fwd(cech_complex.OverlapImageDef),
								Fwd(fst),
								Fwd(snd)),
							By(off))
					})
			}))
		a.Show(
			"a tuple is its degree and its entries",
			By(degree, entries, pairs.PairEta.At(refined), pairs.PairEta.At(pulled)))
	}),
})}

// transportAutomorphismPulledCochain — for an automorphism Θ, ψ of a site
// with a presheaf and a natural transformation η from the identity, the
// identity at U, along which restriction undoes ψ, refining the
// transported cochain of c through Θ.map and η gives c back.
var transportAutomorphismPulledCochain = transportAutomorphismPulledCochainThm{family.Add(registry.ProofEntry{
	Name: "transportAutomorphismPulledCochain",
	Key:  "prop_f39c643f01f4eba2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀ψ:(A → D → D). " +
			"∀η:(A → M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀c:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"site_transport(R, C, J, F, res, C, J, F, res, Θ, ψ)",
			"natural_transformation(C, C, identity_functor(C), Θ, η)",
			"∀V:A. ∀x:D. V ∈ C.objects ∧ x ∈ F(V).carrier ⇒ res(η(V), ψ(V, x)) = x",
			"η(U) = C.identity(U)",
			"c ∈ site_cech_terms(C, F, res, S, n)",
		},
		Conclusion: "site_cech_refinement(C, F, S, «fixing refinement», «transported») = c",
		Abbrev: Abbrev{
			{Name: "fixing refinement", Text: "λf:M. (Θ.map(f), η(C.source(f)))"},
			{Name: "preimage", Text: "inverse_on(overlap_tuples(C, S, n), overlap_image(Θ))"},
			{Name: "transported", Text: "λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C, image(Θ.map, S), n), " +
				"        ψ(overlap_source(C, «preimage»(u)), c(«preimage»(u))), " +
				"        F(overlap_source(C, u)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		Θ *Expr[FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		S *Expr[Set[M]],
		n *Expr[Nat],
		c *Arrow[overlapTuple, D],
		coverage, object, covers, transport, natural, undone, base, cochain Fact,
	) {
		sites := Read(site_isomorphism.SiteTransportSites, transport)
		iso := Read(site_isomorphism.IsomorphismOfSitesCategories, sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		category0 := a.Have(
			"C is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		identities := a.Conjuncts(
			category.IdentityFunctorApply.At(C),
			"the identity functor on objects",
			"the identity functor on morphisms")
		components := category.NaturalComponent.Read(natural).AsFact()
		ends := a.Have(
			"η at an object W runs from W to Θ.obj(W)",
			"∀V:A. V ∈ C.objects ⇒ η(V) ∈ C.morphisms ∧ C.source(η(V)) = V ∧ C.target(η(V)) = Θ.obj(V)",
			Derive(func(b *Argument) {
				V := b.FixAs[A]("V")
				b.Show(
					"the component at V",
					By(Normalized, b.Assume(), components.At(V), identities[0].At(V)))
			}))
		squares := a.Have(
			"the squares of η commute",
			"∀f:M. f ∈ C.morphisms ⇒ C.compose(Θ.map(f), η(C.source(f))) = C.compose(η(C.target(f)), f)",
			Derive(func(b *Argument) {
				f := b.FixAs[M]("f")
				b.Show(
					"the square at f",
					By(b.Assume(), category.NaturalSquare.Read(natural).AsFact().At(f), identities[1].At(f)))
			}))
		images := a.Conjuncts(
			GroupPremises(
				coverage, sites, object, site_isomorphism.IsomorphismOfSitesCoverImages.At(C, J, C, J, Θ, U)),
			"the image of a covering family of U covers the image of U",
			"a covering family of the image of U is the image of one of U")[0]
		family0 := a.Have(
			"S and its image consist of morphisms",
			"S ⊆ C.morphisms ∧ image(Θ.map, S) ⊆ C.morphisms",
			By(covers, images.At(S)))
		imageS := a.TermAs[Set[M]]("image(Θ.map, S)")
		ρ := a.TermAs[Fun[M, Prod[M, M]]]("«fixing refinement»")
		transported := a.TermAs[Fun[overlapTuple, D]]("«transported»")
		refinement := a.Have(
			"S refines its image through Θ.map and η",
			"site_refinement(C, image(Θ.map, S), S, «fixing refinement»)",
			By(coverage, object, covers, natural, base, transportAutomorphismRefinement.At(C, J, U, Θ, η, S)))
		terms := a.Have(
			"the transported cochain is a cochain of the image of S",
			"«transported» ∈ site_cech_terms(C, F, res, image(Θ.map, S), n)",
			By(
				transport,
				family0,
				cochain,
				cechTransportCochainTerms.At(R, C, J, F, res, C, J, F, res, Θ, ψ, S, n, c)))
		laws := a.Conjuncts(
			a.Simplified(cochain, Fwd(cech_complex.InSiteCechTerms)),
			"c takes sections",
			"c is zero off the tuples",
			"c commutes with pulling back")
		sections, zeroOff := laws[0], laws[1]
		values := a.Conjuncts(
			GroupPremises(iso, family0, cechTransportCochainValues.At(C, C, F, Θ, ψ, S, n, c)),
			"at the image of a tuple of S",
			"off the image of S")[0]
		a.Do(Funext())
		t := a.FixAs[overlapTuple]("t")
		read := cech_refinement.CechRefinementAtDegree.At(C, F, res, imageS, S, ρ, n, transported, t)
		a.Cases(a.Term("t ∈ overlap_tuples(C, S, n)"))
		a.When(
			"at a tuple of S the refinement pulls the transport back along η at its object",
			func(b *Argument, tuple Fact) {
				W := b.TermAs[A]("overlap_source(C, t)")
				objectW := b.Have(
					"the object of t is an object",
					"overlap_source(C, t) ∈ C.objects",
					By(category0, tuple, cech_complex.OverlapSourceObject.At(C, S, n, t)))
				imageTuple := b.Have(
					"the image of t is a tuple of the image of S over the image of its object",
					"overlap_image(Θ, t) ∈ overlap_tuples(C, image(Θ.map, S), n) ∧ "+
						"overlap_source(C, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
					By(family0, functor, tuple, cech_complex.FunctorOverlapTuples.At(C, C, Θ, S, n, t)))
				pulled := b.Have(
					"refining t is pulling its image back along η at its object",
					"overlap_refine(C, «fixing refinement», t) = "+
						"overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t)))",
					By(tuple, squares, transportAutomorphismRefinedTuple.At(C, Θ, η, S, n, t)))
				restricted := b.Have(
					"the transported cochain restricts along η at the object of t",
					"«transported»(overlap_pull(C, overlap_image(Θ, t), η(overlap_source(C, t)))) = "+
						"res(η(overlap_source(C, t)), «transported»(overlap_image(Θ, t)))",
					By(
						imageTuple,
						objectW,
						ends.At(W),
						terms,
						cech_complex.InSiteCechTerms.At(C, F, res, imageS, n, transported)))
				degree := b.Have(
					"t has degree n",
					"fst(t) = n",
					By(tuple, cech_complex.InOverlapTuples.At(C, S, n, t)))
				refined := b.Have(
					"refining the transported cochain reads it at the refined tuple",
					"site_cech_refinement(C, F, S, «fixing refinement», «transported», t) = "+
						"«transported»(overlap_refine(C, «fixing refinement», t))",
					Simp(Fwd(cech_refinement.SiteCechRefinementDef), Fwd(degree)),
					CondRewrite(),
					By(tuple))
				b.Show(
					"restriction along η undoes ψ",
					By(
						tuple,
						refined,
						pulled,
						restricted,
						objectW,
						values.At(t),
						sections.At(t),
						undone.At(W, c.Apply(t))))
			})
		a.Otherwise(
			"off the tuples of S both are zero",
			func(b *Argument, off Fact) {
				b.Show(
					"the padding",
					By(category0, family0, refinement, terms, off, read, zeroOff.At(t)))
			})
	}),
})}

// transportFirstCechAutomorphism — an automorphism Θ, ψ of a site with a
// presheaf, with a natural transformation η from the identity that is the
// identity at U and along which restriction undoes ψ, fixes every first
// Čech class of U: the class of the transport of c on the image of S is
// the class of its refinement to S, which is c.
var transportFirstCechAutomorphism = transportFirstCechAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "transportFirstCechAutomorphism",
	Key:  "prop_e2b0fffe6eb64bd8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀ψ:(A → D → D). " +
			"∀η:(A → M). " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"site_transport(R, C, J, F, res, C, J, F, res, Θ, ψ)",
			"natural_transformation(C, C, identity_functor(C), Θ, η)",
			"∀V:A. ∀x:D. V ∈ C.objects ∧ x ∈ F(V).carrier ⇒ res(η(V), ψ(V, x)) = x",
			"η(U) = C.identity(U)",
			"γ ∈ site_first_cohomology(R, C, J, F, res, U).carrier",
		},
		Conclusion: "site_first_cohomology_transport(R, C, C, J, F, res, Θ, ψ, U, γ) = γ",
		Abbrev: Abbrev{
			{Name: "fixing refinement", Text: "λf:M. (Θ.map(f), η(C.source(f)))"},
			{Name: "preimage", Text: "λY:set(M). inverse_on(overlap_tuples(C, Y, 1), overlap_image(Θ))"},
			{Name: "transported", Text: "λY:set(M). " +
				"λβ:(prod(num, num → prod(M, M)) → D). " +
				"λu:prod(num, num → prod(M, M)). " +
				"    COND(u ∈ overlap_tuples(C, image(Θ.map, Y), 1), " +
				"        ψ(overlap_source(C, «preimage»(Y, u)), β(«preimage»(Y, u))), " +
				"        F(overlap_source(C, u)).zero)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		Θ *Expr[FunctorOps[A, M, A, M]],
		ψ *Arrow2[A, D, D],
		η *Arrow[A, M],
		γ *Expr[Set[Prod[Set[M], Fun[overlapTuple, D]]]],
		coverage, presheaf, object, transport, natural, undone, base, class Fact,
	) {
		S, c, represented := a.Obtain2As[Set[M], Fun[overlapTuple, D]](
			"γ is the class of a cocycle c on a covering family S",
			"∃S:set(M). ∃c:(prod(num, num → prod(M, M)) → D). "+
				"    S ∈ J(U) ∧ "+
				"    c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ "+
				"    γ = site_cech_class(R, C, J, F, res, U, S, c)",
			By(class, first_cech.FirstCechRepresented.At(R, C, J, F, res, U, γ)))
		w := a.Conjuncts(
			represented,
			"S covers U",
			"c is a cocycle",
			"γ is the class of c")
		one := a.Ctx().Nat(1)
		refinement := a.Have(
			"Θ fixes U, and S refines its image through Θ.map and η",
			"Θ.obj(U) = U ∧ site_refinement(C, image(Θ.map, S), S, «fixing refinement»)",
			By(coverage, object, w[0], natural, base, transportAutomorphismRefinement.At(C, J, U, Θ, η, S)))
		image := a.Have(
			"the transport of γ is the class of the transport of "+
				"c, a cocycle on the image of S, a covering family of U",
			"site_first_cohomology_transport(R, C, C, J, F, res, Θ, ψ, U, γ) = "+
				"site_cech_class(R, C, J, F, res, U, image(Θ.map, S), «transported»(S, c)) ∧ "+
				"image(Θ.map, S) ∈ J(U) ∧ "+
				"«transported»(S, c) ∈ cocycles(site_cech_complex(R, C, F, res, image(Θ.map, S)), 1)",
			w[2].Rw(),
			By(
				coverage,
				presheaf,
				transport,
				object,
				w[0],
				w[1],
				refinement,
				transportClassValue.At(R, C, J, F, res, C, J, F, res, Θ, ψ, U, S, c)))
		refined := a.Have(
			"refining the transport of c to S gives c",
			"site_cech_refinement(C, F, S, «fixing refinement», «transported»(S, c)) = c",
			By(
				coverage,
				object,
				w[0],
				transport,
				natural,
				undone,
				base,
				w[1],
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				transportAutomorphismPulledCochain.At(R, C, J, F, res, U, Θ, ψ, η, S, one, c)))
		a.Show(
			"the class of the transport of c is the class of its refinement, the class of c",
			By(
				coverage,
				presheaf,
				object,
				w[0],
				w[2],
				refinement,
				image,
				refined,
				first_cech.FirstCechClassRefine.At(R, C, J, F, res, U,
					a.TermAs[Set[M]]("image(Θ.map, S)"),
					S,
					a.TermAs[Fun[M, Prod[M, M]]]("«fixing refinement»"),
					a.TermAs[Fun[overlapTuple, D]]("«transported»(S, c)"))))
	}),
})}

// CechTransport — a transport of a presheaf of modules along an
// isomorphism of sites induces an isomorphism of first Čech cohomology,
// compatible with composing transports, with the maps that maps of
// presheaves induce and with connecting maps; and an automorphism with a
// natural transformation from the identity that is the identity at U and
// along which restriction undoes ψ induces the identity.
var CechTransport = cechTransportThm{family.Add(registry.ProofEntry{
	Name: "CechTransport",
	Key:  "prop_db46549b90ad600",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"«site transport»",
			"U ∈ C.objects",
		},
		Conclusion: "module_isomorphism(R, " +
			"    «first», " +
			"    site_first_cohomology(R, C', J', F', res', Θ.obj(U)), " +
			"    «transport») ∧ " +
			"(∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H). " +
			"    site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ') ⇒ " +
			"    (∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"        γ ∈ «first».carrier ⇒ " +
			"        site_first_cohomology_transport(R, " +
			"            C, " +
			"            C'', " +
			"            J'', " +
			"            F'', " +
			"            res'', " +
			"            functor_compose(C, Θ', Θ), " +
			"            λW:A. λs:D. θ'(Θ.obj(W), θ(W, s)), " +
			"            U, " +
			"            γ) = " +
			"        site_first_cohomology_transport(R, " +
			"            C', " +
			"            C'', " +
			"            J'', " +
			"            F'', " +
			"            res'', " +
			"            Θ', " +
			"            θ', " +
			"            Θ.obj(U), " +
			"            «transport»(γ)))) ∧ " +
			"(∀K:(A → module_ops(B, I)). " +
			"∀r:(M → I → I). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀τ:(A → I → Z). " +
			"∀φ:(A → D → I). " +
			"∀φ':(A → E → Z). " +
			"    module_site_presheaf(R, C, K, r) ∧ " +
			"    site_transport(R, C, J, K, r, C', J', K', r', Θ, τ) ∧ " +
			"    site_sheaf_map(R, C, F, res, K, r, φ) ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, φ(W, s)) = φ'(Θ.obj(W), θ(W, s))) ⇒ " +
			"    (∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"        γ ∈ «first».carrier ⇒ " +
			"        site_first_cohomology_transport(R, " +
			"            C, " +
			"            C', " +
			"            J', " +
			"            K', " +
			"            r', " +
			"            Θ, " +
			"            τ, " +
			"            U, " +
			"            site_first_cohomology_map(R, C, J, K, r, U, φ, γ)) = " +
			"        site_first_cohomology_map(R, C', J', K', r', Θ.obj(U), φ', «transport»(γ)))) ∧ " +
			"(∀K:(A → module_ops(B, I)). " +
			"∀r:(M → I → I). " +
			"∀L:(A → module_ops(B, N)). " +
			"∀v:(M → N → N). " +
			"∀i:(A → D → I). " +
			"∀p:(A → I → N). " +
			"∀K':(A → module_ops(B, Z)). " +
			"∀r':(M → Z → Z). " +
			"∀L':(A → module_ops(B, G)). " +
			"∀v':(M → G → G). " +
			"∀i':(A → E → Z). " +
			"∀p':(A → Z → G). " +
			"∀τ:(A → I → Z). " +
			"∀κ:(A → N → G). " +
			"    site_short_exact(R, C, J, F, res, K, r, L, v, i, p) ∧ " +
			"    site_transport(R, C, J, K, r, C', J', K', r', Θ, τ) ∧ " +
			"    site_transport(R, C, J, L, v, C', J', L', v', Θ, κ) ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ τ(W, i(W, s)) = i'(Θ.obj(W), θ(W, s))) ∧ " +
			"    (∀W:A. ∀s:I. W ∈ C.objects ∧ s ∈ K(W).carrier ⇒ κ(W, p(W, s)) = p'(Θ.obj(W), τ(W, s))) ⇒ " +
			"    (∀x:N. " +
			"        x ∈ L(U).carrier ⇒ " +
			"        «transport»(site_connecting_map(R, C, J, F, res, K, r, L, v, i, p, U, x)) = " +
			"        site_connecting_map(R, C', J', F', res', K', r', L', v', i', p', Θ.obj(U), κ(U, x)))) ∧ " +
			"(∀Ψ:functor_ops(A, M, A, M). ∀ψ:(A → D → D). ∀η:(A → M). " +
			"    site_transport(R, C, J, F, res, C, J, F, res, Ψ, ψ) ∧ " +
			"    natural_transformation(C, C, identity_functor(C), Ψ, η) ∧ " +
			"    (∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ res(η(W), ψ(W, s)) = s) ∧ " +
			"    η(U) = C.identity(U) ⇒ " +
			"    (∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"        γ ∈ «first».carrier ⇒ " +
			"        site_first_cohomology_transport(R, C, C, J, F, res, Ψ, ψ, U, γ) = γ))",
		Abbrev: Abbrev{
			{Name: "transport", Text: "site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		CPrime *Expr[CategoryOps[A, M]],
		JPrime *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		U *Expr[A],
		coverage, presheaf, transport, object Fact,
	) {
		b.Show(
			"the class map has the stated properties",
			SplitConjAll(
				Case(
					"it is an isomorphism of modules",
					By(
						coverage,
						presheaf,
						transport,
						object,
						At(
							transportFirstCechIsomorphism,
							R,
							C,
							J,
							F,
							res,
							CPrime,
							JPrime,
							FPrime,
							resPrime,
							Θ,
							θ,
							U))),
				Case(
					"it is compatible with composing transports",
					Derive(func(c *Argument) {
						C2 := c.FixAs[CategoryOps[A, M]]("C''")
						J2 := c.FixAs[Fun2[A, Set[M], Bool]]("J''")
						F2 := c.FixAs[Fun[A, ModuleOps[B, H]]]("F''")
						res2 := c.FixAs[Fun2[M, H, H]]("res''")
						Theta2 := c.FixAs[FunctorOps[A, M, A, M]]("Θ'")
						theta2 := c.FixAs[Fun2[A, E, H]]("θ'")
						second := c.Assume()
						γ := c.FixAs[Set[Prod[Set[M], Fun[overlapTuple, D]]]]("γ")
						c.Show(
							"on a class the composite transport is the second after the first",
							By(
								coverage,
								presheaf,
								transport,
								second,
								object,
								c.Assume(),
								At(
									transportFirstCechComposition,
									R,
									C,
									J,
									F,
									res,
									CPrime,
									JPrime,
									FPrime,
									resPrime,
									Θ,
									θ,
									C2,
									J2,
									F2,
									res2,
									Theta2,
									theta2,
									U,
									γ)))
					})),
				Case(
					"it commutes with the maps that maps of presheaves induce",
					Derive(func(c *Argument) {
						K := c.FixAs[Fun[A, ModuleOps[B, I]]]("K")
						r := c.FixAs[Fun2[M, I, I]]("r")
						KPrime := c.FixAs[Fun[A, ModuleOps[B, Z]]]("K'")
						rPrime := c.FixAs[Fun2[M, Z, Z]]("r'")
						τ := c.FixAs[Fun2[A, I, Z]]("τ")
						φ := c.FixAs[Fun2[A, D, I]]("φ")
						phiPrime := c.FixAs[Fun2[A, E, Z]]("φ'")
						data := c.Conjuncts(
							c.Assume(),
							"K is a presheaf of modules",
							"τ transports K",
							"φ is a map of presheaves",
							"the square of τ, φ, φ' and θ")
						γ := c.FixAs[Set[Prod[Set[M], Fun[overlapTuple, D]]]]("γ")
						targetMap := c.Have(
							"φ' is a map of presheaves",
							"site_sheaf_map(R, C', F', res', K', r', φ')",
							By(
								presheaf,
								transport,
								data[1],
								data[2],
								data[3],
								At(
									site_isomorphism.TransportSheafMap,
									R,
									C,
									J,
									F,
									res,
									CPrime,
									JPrime,
									FPrime,
									resPrime,
									Θ,
									θ,
									K,
									r,
									KPrime,
									rPrime,
									τ,
									φ,
									phiPrime)))
						c.Show(
							"on a class the two routes agree",
							By(
								coverage,
								presheaf,
								transport,
								object,
								data[0],
								data[1],
								data[2],
								data[3],
								targetMap,
								c.Assume(),
								At(
									transportFirstCechCoefficientNaturality,
									R,
									C,
									J,
									F,
									res,
									CPrime,
									JPrime,
									FPrime,
									resPrime,
									Θ,
									θ,
									K,
									r,
									KPrime,
									rPrime,
									τ,
									φ,
									phiPrime,
									U,
									γ)))
					})),
				Case(
					"it commutes with the connecting maps",
					Derive(func(c *Argument) {
						K := c.FixAs[Fun[A, ModuleOps[B, I]]]("K")
						r := c.FixAs[Fun2[M, I, I]]("r")
						L := c.FixAs[Fun[A, ModuleOps[B, N]]]("L")
						v := c.FixAs[Fun2[M, N, N]]("v")
						i := c.FixAs[Fun2[A, D, I]]("i")
						p := c.FixAs[Fun2[A, I, N]]("p")
						KPrime := c.FixAs[Fun[A, ModuleOps[B, Z]]]("K'")
						rPrime := c.FixAs[Fun2[M, Z, Z]]("r'")
						LPrime := c.FixAs[Fun[A, ModuleOps[B, G]]]("L'")
						vPrime := c.FixAs[Fun2[M, G, G]]("v'")
						iPrime := c.FixAs[Fun2[A, E, Z]]("i'")
						pPrime := c.FixAs[Fun2[A, Z, G]]("p'")
						τ := c.FixAs[Fun2[A, I, Z]]("τ")
						κ := c.FixAs[Fun2[A, N, G]]("κ")
						data := c.Conjuncts(
							c.Assume(),
							"the source sequence is short exact",
							"τ transports K",
							"κ transports L",
							"the square of i",
							"the square of p")
						x := c.FixAs[N]("x")
						targetExact := c.Have(
							"the transported sequence is short exact",
							"site_short_exact(R, C', J', F', res', K', r', L', v', i', p')",
							By(
								coverage,
								data[0],
								transport,
								data[1],
								data[2],
								data[3],
								data[4],
								site_isomorphism.TransportShortExact.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ,
									K, r, L, v, i, p, KPrime, rPrime, LPrime, vPrime, iPrime, pPrime, τ, κ)))
						c.Show(
							"the transport of the connecting class is the connecting class of the transport",
							By(
								coverage,
								data[0],
								targetExact,
								transport,
								data[1],
								data[2],
								data[3],
								data[4],
								object,
								c.Assume(),
								transportFirstCechConnecting.At(R, C, J, F, res, CPrime, JPrime, FPrime, resPrime, Θ, θ,
									K, r, L, v, i, p, KPrime, rPrime, LPrime, vPrime, iPrime, pPrime, τ, κ, U, x)))
					})),
				Case(
					"an automorphism with such a natural transformation fixes every class",
					Derive(func(c *Argument) {
						Ψ := c.FixAs[FunctorOps[A, M, A, M]]("Ψ")
						ψ := c.FixAs[Fun2[A, D, D]]("ψ")
						η := c.FixAs[Fun[A, M]]("η")
						data := c.Conjuncts(
							c.Assume(),
							"Ψ, ψ is an automorphism",
							"η is natural from the identity to Ψ",
							"restriction along η undoes ψ",
							"η is the identity at U")
						γ := c.FixAs[Set[Prod[Set[M], Fun[overlapTuple, D]]]]("γ")
						c.Show(
							"by the automorphism",
							By(
								coverage,
								presheaf,
								object,
								data[0],
								data[1],
								data[2],
								data[3],
								c.Assume(),
								transportFirstCechAutomorphism.At(R, C, J, F, res, U, Ψ, ψ, η, γ)))
					}))))
	}),
	Reading: "The two sites share their types of objects and morphisms, which the automorphisms " +
		"this is used for do. Only the source site and presheaf are asked to be a coverage and a " +
		"presheaf, and in the clauses for maps and connecting maps only the source map and " +
		"sequence: the target's are so by transport (TransportSheafMap, TransportShortExact). In " +
		"the last clause η is a natural transformation from the identity to Ψ that is the identity " +
		"at U and along which restriction undoes ψ; it is not asked to be invertible.",
})}
