// resolution_maps.go — the sheaf route of the de Rham comparison:
// integration and restriction to the smooth simplices are maps of resolutions
// of the locally constant functions, so the sheaf comparisons agree along
// them.

package de_rham_comparison

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/singular_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

type (
	// singularSimplex is a singular simplex: a map of the coordinates of a
	// standard simplex into the space.
	singularSimplex = Fun[Fun[Nat, Real], A]
	// singularCochain is a real cochain on singular simplices.
	singularCochain = Fun[singularSimplex, Real]
	// cochainCosets is an element of a local quotient: in each degree a coset
	// of the locally zero cochains.
	cochainCosets = Fun2[Nat, singularCochain, Bool]
	// openInclusion is a morphism of the open site: the inclusion of one open
	// set in another.
	openInclusion = category.MorphismTriple[Set[A], Bool]
	// manifoldForm is a differential form on the manifold: a Euclidean form in
	// each chart, read at a coordinate point and a tuple of vectors. A de Rham
	// class is a set of them.
	manifoldForm = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
	// singularClass is a continuous singular class: a set of real cochains on
	// the continuous simplices.
	singularClass = Set[singularCochain]
)

// IntegrationResolutionMap — integrating a form on the open submanifold W and
// taking its class modulo the locally zero smooth cochains is a map of
// resolutions of the locally constant real functions, from the de Rham sheaf
// to the smooth local quotient, over the identity of the locally constant
// functions. Integration on each open submanifold is a cochain map, natural
// for the inclusions of open sets because integrating the restriction of a
// form restricts its integral, and a function form integrates to its smooth
// vertex class.
var IntegrationResolutionMap = integrationResolutionMapThm{family.Add(registry.ProofEntry{
	Name: "IntegrationResolutionMap",
	Key:  "prop_7527bd146caba44a",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "site_resolution_map(real_ring, " +
			"    open_site(T), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    de_rham_sheaf⟨n⟩(T, 𝒜), " +
			"    «formRestrict», " +
			"    «functionForm», " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «smoothQuotient», " +
			"    «smoothQuotientRestrict», " +
			"    «smoothVertex», " +
			"    λW:set(A). λs:(A → real). s, " +
			"    «integrate»)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
		manifold Fact,
	) {
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		smoothSet := a.TermAs[simplicial_set.SimplicialOps[singularSimplex]]("smooth_singular_set⟨n⟩(T, 𝒜)")
		topology := a.Have(
			"the open sets of a manifold are a topology",
			"is_topology(T)",
			By(manifold, smooth_manifold.ManifoldDef))

		// The smooth simplices as a simplicial subset of the singular set, and
		// their local quotient.
		smoothSubset := smooth_singular.SmoothSingularSet.At(n, T, 𝒜)
		smooth := a.Conjuncts(
			GroupPremises(
				topology,
				smoothSubset,
				singular_local_cochain.LocalQuotientComplex.At(T, smoothSet)),
			"over an open set the smooth local quotient is a cochain "+
				"complex, and taking smooth classes a cochain map onto it",
			"restricting along an inclusion takes a smooth class to the class of the restriction")

		// Integration.
		integrationMaps := a.Have(
			"over each open set W integration on the open submanifold W, "+
				"and its class modulo the locally zero cochains, are cochain maps",
			Statement{
				Binders:    "∀W:set(A).",
				Hypotheses: []string{"W ∈ T"},
				Conclusion: "cochain_map(real_ring, " +
					"    de_rham_sheaf⟨n⟩(T, 𝒜, W), " +
					"    «smoothCochains»(W), " +
					"    λj:num. " +
					"        de_rham_integration_cochain⟨n⟩(subtopology(T, W), " +
					"            open_submanifold_atlas⟨n⟩(T, 𝒜, W), " +
					"            j)) ∧ " +
					"cochain_map(real_ring, de_rham_sheaf⟨n⟩(T, 𝒜, W), «smoothQuotient»(W), λj:num. «integrate»(j, W))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				open := b.Assume()
				integration := b.Have(
					"integration on the open submanifold W is a cochain "+
						"map into the cochains of the smooth simplices inside W",
					"cochain_map(real_ring, "+
						"    de_rham_sheaf⟨n⟩(T, 𝒜, W), "+
						"    «smoothCochains»(W), "+
						"    λj:num. "+
						"        de_rham_integration_cochain⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W), j))",
					By(
						manifold,
						open,
						de_rham_sheaf.DeRhamSheafDef.At(n, T, 𝒜, W),
						smooth_singular.OpenSubmanifoldIntegrationCochain.At(n, T, 𝒜, W)))
				b.Show(
					"integrating and then taking classes is a composite of cochain maps",
					By(
						integration,
						open,
						smooth[0].At(W),
						cochain_complex.CochainMapCompose.At(
							realRing,
							b.TermAs[chain_complex.ComplexOps[Real, manifoldForm]]("de_rham_sheaf⟨n⟩(T, 𝒜, W)"),
							b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«smoothCochains»(W)"),
							b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«smoothQuotient»(W)"),
							b.TermAs[Fun2[Nat, manifoldForm, singularCochain]](
								"λj:num. de_rham_integration_cochain⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W), j)"),
							b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«smoothClass»(W)"))))
			}))
		integrationNatural := a.Have(
			"integrating the restriction of a form to a smaller open set restricts the class of its integral",
			Statement{
				Binders: "∀j:num. " +
					"∀f:morphism_triple(set(A), bool). " +
					"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{
					"f ∈ open_site(T).morphisms",
					"ω ∈ de_rham_sheaf⟨n⟩(T, 𝒜, f.target).terms(j)",
				},
				Conclusion: "«integrate»(j, f.source, «formRestrict»(j, f, ω)) = " +
					"«smoothQuotientRestrict»(j, f, «integrate»(j, f.target, ω))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[openInclusion]("f")
				ω := b.FixAs[manifoldForm]("ω")
				given := b.Conjuncts(
					b.Assume(),
					"f is an inclusion of open sets",
					"ω is a j-form on the target")
				ends := b.Conjuncts(
					b.Have(
						"both ends of f are open, the source inside the target",
						"f.source ∈ T ∧ f.target ∈ T ∧ f.source ⊆ f.target",
						By(given[0], open_site.OpenSiteParts.At(T))),
					"the source of f is open",
					"the target of f is open",
					"the source lies in the target")
				U := b.TermAs[Set[A]]("f.source")
				V := b.TermAs[Set[A]]("f.target")
				form := b.Have(
					"ω is a j-form on the open submanifold f.target",
					"manifold_form_on⟨n⟩(subtopology(T, f.target), open_submanifold_atlas⟨n⟩(T, 𝒜, f.target), j, ω)",
					By(b.Simplified(given[1], Fwd(de_rham_sheaf.DeRhamSheafDef), Fwd(de_rham.ComplexDef))))
				integration := b.Conjuncts(
					GroupPremises(ends[1], integrationMaps.At(V)),
					"integration on the target is a cochain map",
					"and so is its class")
				integralCochain := b.Have(
					"the integral of ω is a smooth cochain on the target",
					"de_rham_integration_cochain⟨n⟩(subtopology(T, f.target), "+
						"    open_submanifold_atlas⟨n⟩(T, 𝒜, f.target), "+
						"    j, "+
						"    ω) ∈ "+
						"«smoothCochains»(f.target).terms(j)",
					By(given[1], cochain_complex.CochainMapIn.Read(integration[0]).At(j, ω)))
				b.Show(
					"the class of the integral of the restriction is the restriction of the class of the integral",
					CalcEq(
						Leg(
							b.Term(
								"«smoothClass»(f.source, "+
									"    j, "+
									"    singular_cochain_restriction( "+
									"        singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), f.source), "+
									"        j, "+
									"        de_rham_integration_cochain⟨n⟩(subtopology(T, f.target), "+
									"            open_submanifold_atlas⟨n⟩(T, 𝒜, f.target), "+
									"            j, "+
									"            ω)))"),
							"the integral of the restricted form is the restricted integral",
							By(
								manifold,
								ends[0],
								ends[1],
								ends[2],
								form,
								smooth_singular.NestedIntegrationRestriction.At(n, j, T, 𝒜, U, V, ω))),
						FinalLeg(
							"restricting a smooth class along f is the class of the restriction",
							By(given[0], integralCochain, smooth[1]))))
			}))
		a.Show(
			"integration is a map of resolutions from the de Rham sheaf to the smooth "+
				"local quotient, over the identity of the locally constant functions",
			acyclic_resolution.SiteResolutionMapDef.Intro(
				Case(
					"over the identity of the locally constant functions, a map of sheaves",
					By(
						open_site.LocallyConstantRealSheaf.Read(topology),
						site.ModuleSheafPresheaf,
						site.SiteSheafMapIdentity)),
				Case(
					"a cochain map over each open set, natural for the inclusions",
					By(integrationMaps, integrationNatural, site.SheafComplexMapOfCochainMaps)),
				Case(
					"taking the function form of a locally constant function to its vertex class",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						b.FixAs[Fun[A, Real]]("s")
						sectionOverW := b.Assume()
						vertices := b.Have(
							"the smooth 0-simplices of the open submanifold W are those of the manifold inside W",
							"smooth_singular_simplices⟨n⟩(subtopology(T, W), open_submanifold_atlas⟨n⟩(T, 𝒜, W), 0) = "+
								"{σ:(num → real) → A | "+
								"    σ ∈ smooth_singular_simplices⟨n⟩(T, 𝒜, 0) ∧ image(σ, euclidean_simplex(0)) ⊆ W}",
							By(b.Simplified(
								GroupPremises(
									manifold,
									sectionOverW,
									smooth_singular.OpenSubmanifoldSingularSet.At(n, T, 𝒜, W)),
								Fwd(smooth_singular.SingularSetDef),
								Fwd(singular_set.RestrictedSetDef),
								Fwd(simplicial_set.SimplicialOpsData.Inj))))
						b.Show(
							"integrating the function form over a smooth 0-simplex inside W evaluates s at its vertex",
							By(vertices, smooth_singular.FunctionFormIntegral))
					}))))
	}),
	Reading: "This is the map of resolutions ResolutionMapComparison reads, «integrate» over " +
		"φ = λW. λs. s, the identity of «constants». «smoothQuotient», «smoothQuotientRestrict» " +
		"and «smoothVertex» are singular_local_cochain's «localQuotient», «quotientRestrict» and " +
		"«vertexAugmentation» at K = smooth_singular_set⟨n⟩(T, 𝒜). The integral is taken on the " +
		"open submanifold W: a form on W is zero at a chart not inside W, while integration on " +
		"the manifold would choose its target chart among all the compatible charts.",
})}

// SheafIntegrationTriangle — on every open set U of a smooth manifold, b_∞
// takes the integration class of a de Rham class c to α(c), and the
// restriction of a continuous class s to the smooth simplices to β(s); α, β
// and b_∞ are the comparisons of de Rham, continuous singular and smooth
// singular cohomology over U with the sheaf cohomology of the locally constant
// real functions. Integration and restriction to the smooth simplices are maps
// of resolutions over the identity of the locally constant functions, into
// the smooth local quotient (IntegrationResolutionMap,
// LocalQuotientToSubsetResolutionMap), so the comparisons agree along them
// (ResolutionMapComparison); what is left is to read each side's class map as
// the composite the comparison sees.
var SheafIntegrationTriangle = sheafIntegrationTriangleThm{family.Add(registry.ProofEntry{
	Name: "SheafIntegrationTriangle",
	Key:  "prop_b0a10f793210040c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"U ∈ T",
		},
		Conclusion: "(∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    c ∈ «deRham»(U, k).carrier ⇒ «b_∞»(U, k, «I»(U, k, c)) = «α»(U, k, c)) ∧ " +
			"(∀s:set(((num → real) → A) → real). " +
			"    s ∈ «singularCohomology»(U, k).carrier ⇒ «b_∞»(U, k, «r»(U, k, s)) = «β»(U, k, s))",
		Abbrev: Abbrev{
			{Name: "continuousCochains", Text: "λW:set(A). " +
				"    singular_cochain_complex_of(singular_restricted_set(singular_set(T), W))"},
			{Name: "continuousQuotient", Text: "λW:set(A). " +
				"    quotient_complex(«continuousCochains»(W), singular_local_zero(T, singular_set(T), W))"},
			{Name: "continuousClass", Text: "λW:set(A). λm:num. " +
				"    quotient_complex_class(«continuousCochains»(W), " +
				"        singular_local_zero(T, singular_set(T), W), " +
				"        m)"},
			{Name: "continuousQuotientRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
				"    quotient_complex_map(«continuousCochains»(f.source), " +
				"        singular_local_zero(T, singular_set(T), f.source), " +
				"        λm:num. " +
				"            singular_cochain_restriction(singular_restricted_set(singular_set(T), f.source), " +
				"                m), " +
				"        q)"},
			{Name: "continuousVertex", Text: "λW:set(A). λs:(A → real). " +
				"    «continuousClass»(W, " +
				"        0, " +
				"        λσ:((num → real) → A). " +
				"            COND(σ ∈ singular_restricted_set(singular_set(T), W).simplices(0), " +
				"                s(σ(basis_vector(0))), " +
				"                &0))"},
			{Name: "quotientsToSmooth", Text: "λj:num. λW:set(A). " +
				"    quotient_complex_map(«smoothCochains»(W), " +
				"        singular_local_zero(T, smooth_singular_set⟨n⟩(T, 𝒜), W), " +
				"        «cochainsToSmooth»(W), " +
				"        j)"},
			{Name: "smoothQuotientComparison", Text: "sheaf_resolution_comparison(real_ring, " +
				"    open_site(T), " +
				"    ⋃T, " +
				"    open_site_lifts, " +
				"    «push», " +
				"    «constants», " +
				"    «constantRestrict», " +
				"    «smoothQuotient», " +
				"    «smoothQuotientRestrict», " +
				"    «smoothVertex», " +
				"    U, " +
				"    k)"},
			{Name: "continuousQuotientComparison", Text: "sheaf_resolution_comparison(real_ring, " +
				"    open_site(T), " +
				"    ⋃T, " +
				"    open_site_lifts, " +
				"    «push», " +
				"    «constants», " +
				"    «constantRestrict», " +
				"    «continuousQuotient», " +
				"    «continuousQuotientRestrict», " +
				"    «continuousVertex», " +
				"    U, " +
				"    k)"},
			{Name: "deRhamComparison", Text: "sheaf_resolution_comparison(real_ring, " +
				"    open_site(T), " +
				"    ⋃T, " +
				"    open_site_lifts, " +
				"    «push», " +
				"    «constants», " +
				"    «constantRestrict», " +
				"    de_rham_sheaf⟨n⟩(T, 𝒜), " +
				"    «formRestrict», " +
				"    «functionForm», " +
				"    U, " +
				"    k)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
		U *Expr[Set[A]],
		k *Expr[Nat],
		manifold, open Fact,
	) {
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		smoothSet := a.TermAs[simplicial_set.SimplicialOps[singularSimplex]]("smooth_singular_set⟨n⟩(T, 𝒜)")

		// The open site, its points, and the sheaf the resolutions resolve.
		topology := a.Have(
			"the open sets of a manifold are a topology",
			"is_topology(T)",
			By(manifold, smooth_manifold.ManifoldDef))
		object := a.Have(
			"U is an object of the open site",
			"U ∈ open_site(T).objects",
			By(open, open_site.OpenSiteParts.At(T)))
		constantSheaf := a.Have(
			"the open site is a site with enough points, and the "+
				"locally constant functions are a sheaf of modules on it",
			"coverage(open_site(T), open_site_coverage(T)) ∧ "+
				"conservative_points(open_site(T), open_site_coverage(T), ⋃T, open_site_lifts, «push») ∧ "+
				"module_site_sheaf(real_ring, "+
				"    open_site(T), "+
				"    open_site_coverage(T), "+
				"    «constants», "+
				"    «constantRestrict»)",
			By(
				topology,
				open_site.OpenSiteCoverage.At[A, Real](T),
				open_site.OpenSiteConservativePoints.At[A, Real](T),
				open_site.LocallyConstantRealSheaf.Read(topology)))

		// The smooth simplices: a simplicial subset of the singular set, whose
		// local quotients resolve the locally constant functions, and those of
		// the open submanifold U are the manifold's inside U.
		smoothSubset := smooth_singular.SmoothSingularSet.At(n, T, 𝒜)
		smoothResolution := a.Have(
			"the smooth local quotients resolve the locally constant functions",
			"site_resolution(real_ring, "+
				"    open_site(T), "+
				"    open_site_coverage(T), "+
				"    «constants», "+
				"    «constantRestrict», "+
				"    «smoothQuotient», "+
				"    «smoothQuotientRestrict», "+
				"    «smoothVertex»)",
			By(manifold, singular_sheaf.LocalCochainResolution.At(n, T, 𝒜, smoothSet)))
		submanifoldSimplices := a.Have(
			"the smooth simplices of the open submanifold U are those of the manifold inside U",
			"smooth_singular_set⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U)) = "+
				"singular_restricted_set(smooth_singular_set⟨n⟩(T, 𝒜), U)",
			By(manifold, open, smooth_singular.OpenSubmanifoldSingularSet.At(n, T, 𝒜, U)))

		// The points of the open site and the smooth resolution, at which the
		// comparisons are read along both maps.
		points := a.TermAs[Set[A]]("⋃T")
		lifts := a.TermAs[Fun3[A, Set[A], Bool, Bool]]("open_site_lifts⟨A:A⟩")
		push := a.TermAs[Fun3[A, openInclusion, Bool, Bool]]("«push»")
		smoothQuotients := a.TermAs[Fun[Set[A], chain_complex.ComplexOps[Real, cochainCosets]]](
			"«smoothQuotient»")
		smoothQuotientRestrict := a.TermAs[Fun3[Nat, openInclusion, cochainCosets, cochainCosets]](
			"«smoothQuotientRestrict»")
		smoothVertex := a.TermAs[Fun2[Set[A], Fun[A, Real], cochainCosets]]("«smoothVertex»")
		objectU := a.MemberOf[on.Any](U, object)

		a.Show(
			"both sides of the triangle",
			SplitConj(
				Case(
					"b_∞ after the integration class is α",
					Derive(func(b *Argument) {
						c := b.FixAs[Set[manifoldForm]]("c")
						inModule := b.Assume()
						subspace := b.TermAs[Set[Set[A]]]("subtopology(T, U)")
						subatlas := b.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("open_submanifold_atlas⟨n⟩(T, 𝒜, U)")
						sections := b.TermAs[chain_complex.ComplexOps[Real, manifoldForm]]("de_rham_sheaf⟨n⟩(T, 𝒜, U)")
						ofSections := b.Have(
							"c is a class of the sections of the de Rham sheaf "+
								"over U, the de Rham complex of the open submanifold U",
							"c ∈ cohomology(de_rham_sheaf⟨n⟩(T, 𝒜, U), k)",
							By(
								inModule,
								de_rham.CohomologyModuleDef.At(n, subspace, subatlas, k),
								de_rham_sheaf.DeRhamSheafDef.At(n, T, 𝒜, U),
								cochain_complex.CohomologyClassCarrier.At(sections, k)))

						// Taking classes after integrating is the class map of
						// the composite, guarded by the three complexes, the two
						// cochain maps and c's being a class.
						deRham := b.Conjuncts(
							GroupPremises(manifold, de_rham_sheaf.DifferentialFormSheafComplex.At(n, T, 𝒜)),
							"the forms are a sheaf of cochain complexes",
							"over the whole space the de Rham complex")
						smooth := b.Conjuncts(
							GroupPremises(
								topology,
								smoothSubset,
								singular_local_cochain.LocalQuotientComplex.At(T, smoothSet)),
							"over an open set the smooth local quotient is a cochain "+
								"complex, and taking smooth classes a cochain map onto it",
							"restricting along an inclusion takes a smooth class to the class of the restriction")
						smoothComplex := b.Have(
							"inside U the smooth local cochains are a cochain complex",
							"cochain_complex(real_ring, «smoothCochains»(U))",
							By(open, smooth[0].At(U), cochain_complex.CochainSubcomplexDef))
						integral := b.Have(
							"integration on U is a cochain map into the cochains of the smooth simplices inside U",
							"cochain_map(real_ring, "+
								"    de_rham_sheaf⟨n⟩(T, 𝒜, U), "+
								"    «smoothCochains»(U), "+
								"    de_rham_integration_cochain⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U)))",
							By(
								manifold,
								open,
								de_rham_sheaf.DeRhamSheafDef.At(n, T, 𝒜, U),
								smooth_singular.OpenSubmanifoldIntegrationCochain.At(n, T, 𝒜, U)))
						composite := GroupPremises(
							object,
							site.SheafComplexCochainComplex.Read(deRham[0]).AsFact().At(U),
							smoothComplex,
							open,
							smooth[0].At(U),
							integral,
							ofSections,
							cochain_complex.CohomologyMapCompose.At(
								realRing,
								sections,
								b.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«smoothCochains»(U)"),
								b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]]("«smoothQuotient»(U)"),
								b.TermAs[Fun2[Nat, manifoldForm, singularCochain]](
									"de_rham_integration_cochain⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U))"),
								b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«smoothClass»(U)"),
								k,
								c))
						classOfIntegral := b.Have(
							"the class of an integral modulo the locally zero cochains is «integrate» of the form's class",
							"cohomology_map(«smoothQuotient»(U), "+
								"    «smoothClass»(U), "+
								"    k, "+
								"    de_rham_integration_class⟨n⟩(subtopology(T, U), "+
								"        open_submanifold_atlas⟨n⟩(T, 𝒜, U), "+
								"        k, "+
								"        c)) = "+
								"cohomology_map(«smoothQuotient»(U), λj:num. «integrate»(j, U), k, c)",
							By(
								composite,
								smooth_singular.IntegrationClassDef.At(n, subspace, subatlas),
								submanifoldSimplices,
								de_rham_sheaf.DeRhamSheafDef.At(n, T, 𝒜, U)))
						deRhamResolution := b.Have(
							"the forms resolve the locally constant functions",
							"site_resolution(real_ring, "+
								"    open_site(T), "+
								"    open_site_coverage(T), "+
								"    «constants», "+
								"    «constantRestrict», "+
								"    de_rham_sheaf⟨n⟩(T, 𝒜), "+
								"    «formRestrict», "+
								"    «functionForm»)",
							By(manifold, de_rham_sheaf.PoincareSheafResolution.At(n, T, 𝒜)))
						alongIntegration := b.Have(
							"integration being a map of resolutions, the smooth quotient's "+
								"comparison of «integrate» of c is the de Rham sheaf's of c",
							"«smoothQuotientComparison»( "+
								"    cohomology_map(«smoothQuotient»(U), λj:num. «integrate»(j, U), k, c)) = "+
								"«deRhamComparison»(c)",
							By(
								constantSheaf,
								smoothResolution,
								GroupPremises(manifold, IntegrationResolutionMap.At(n, T, 𝒜)),
								ofSections,
								acyclic_resolution.ResolutionMapComparison.Read(deRhamResolution).At(
									points,
									lifts,
									push,
									smoothQuotients,
									smoothQuotientRestrict,
									smoothVertex,
									b.TermAs[Fun3[Nat, Set[A], manifoldForm, cochainCosets]]("«integrate»"),
									objectU,
									k,
									c)))
						b.Show(
							"b_∞ is the comparison of the smooth local quotient "+
								"after taking classes, and α that of the de Rham sheaf",
							Simp(
								Fwd(singular_local_cochain.SingularSheafComparisonDef),
								Fwd(de_rham_sheaf.DeRhamSheafComparisonDef),
								Fwd(functions.ComposeApply)),
							By(alongIntegration, classOfIntegral))
					})),
				Case(
					"b_∞ after restriction to the smooth simplices is β",
					Derive(func(b *Argument) {
						s := b.FixAs[singularClass]("s")
						inModule := b.Assume()
						continuousSet := b.TermAs[simplicial_set.SimplicialOps[singularSimplex]]("singular_set(T)")
						continuousSubset := singular_set.SingularSetSubSimplicial.At(T)
						continuousCochains := b.TermAs[chain_complex.ComplexOps[Real, singularCochain]](
							"«continuousCochains»(U)")
						continuousQuotient := b.TermAs[chain_complex.ComplexOps[Real, cochainCosets]](
							"«continuousQuotient»(U)")
						continuousClass := b.TermAs[Fun2[Nat, singularCochain, cochainCosets]]("«continuousClass»(U)")
						continuous := b.Conjuncts(
							GroupPremises(
								topology,
								continuousSubset,
								singular_local_cochain.LocalQuotientComplex.At(T, continuousSet)),
							"over an open set the continuous local quotient is a cochain "+
								"complex, and taking continuous classes a cochain map onto it",
							"restricting along an inclusion takes a continuous class to the class of the restriction")
						continuousComplex := b.Have(
							"inside U the continuous local cochains are a cochain complex",
							"cochain_complex(real_ring, «continuousCochains»(U))",
							By(open, continuous[0].At(U), cochain_complex.CochainSubcomplexDef))
						toSmoothAtU := b.Conjuncts(
							GroupPremises(
								topology,
								continuousSubset,
								smoothSubset,
								open,
								singular_local_cochain.LocalQuotientToSubset.At(T, continuousSet, smoothSet, U)),
							"inside U restriction to the smooth simplices is a cochain map of the local cochains",
							"and of the local quotients",
							"taking a continuous class to the smooth class of the restriction",
							"and so on cohomology")
						ofCochains := b.Have(
							"s is a class of the continuous cochains inside U",
							"s ∈ cohomology(«continuousCochains»(U), k)",
							By(
								inModule,
								singular_cohomology.SubspaceComplex.At(T, U),
								cochain_complex.CohomologyClassCarrier.At(
									b.TermAs[chain_complex.ComplexOps[Real, singularCochain]](
										"singular_cochain_complex(subtopology(T, U))"),
									k)))
						ofQuotient := b.Have(
							"its class modulo the locally zero cochains is a class of the continuous local quotient",
							"cohomology_map(«continuousQuotient»(U), «continuousClass»(U), k, s) ∈ "+
								"cohomology(«continuousQuotient»(U), k)",
							By(
								continuousComplex,
								open,
								continuous[0].At(U),
								ofCochains,
								cochain_complex.CohomologyMapClass.At(
									realRing, continuousCochains, continuousQuotient, continuousClass, k, s)))
						continuousResolution := b.Have(
							"the continuous local quotients resolve the locally constant functions",
							"site_resolution(real_ring, "+
								"    open_site(T), "+
								"    open_site_coverage(T), "+
								"    «constants», "+
								"    «constantRestrict», "+
								"    «continuousQuotient», "+
								"    «continuousQuotientRestrict», "+
								"    «continuousVertex»)",
							By(manifold, singular_sheaf.LocalCochainResolution.At(n, T, 𝒜, continuousSet)))
						alongRestriction := b.Have(
							"restriction to the smooth simplices being a map of "+
								"resolutions, the two quotients' comparisons agree along it",
							"«smoothQuotientComparison»(cohomology_map(«smoothQuotient»(U), "+
								"        λj:num. «quotientsToSmooth»(j, U), "+
								"        k, "+
								"        cohomology_map(«continuousQuotient»(U), «continuousClass»(U), k, s))) = "+
								"«continuousQuotientComparison»( "+
								"    cohomology_map(«continuousQuotient»(U), «continuousClass»(U), k, s))",
							By(
								constantSheaf,
								smoothResolution,
								GroupPremises(
									topology,
									continuousSubset,
									smoothSubset,
									singular_local_cochain.LocalQuotientToSubsetResolutionMap.At(T, continuousSet, smoothSet)),
								ofQuotient,
								acyclic_resolution.ResolutionMapComparison.Read(continuousResolution).At(
									points,
									lifts,
									push,
									smoothQuotients,
									smoothQuotientRestrict,
									smoothVertex,
									b.TermAs[Fun3[Nat, Set[A], cochainCosets, cochainCosets]]("«quotientsToSmooth»"),
									objectU,
									k,
									b.TermAs[Set[cochainCosets]](
										"cohomology_map(«continuousQuotient»(U), «continuousClass»(U), k, s)"))))
						b.Show(
							"b_∞ and β are the comparisons of the local quotients after taking "+
								"classes, and the restriction is to the smooth simplices inside U",
							Simp(
								Fwd(singular_local_cochain.SingularSheafComparisonDef),
								Fwd(functions.ComposeApply),
								Fwd(singular_cohomology.CohomologyRestrictionDef)),
							By(ofCochains, toSmoothAtU[3].At(k, s), alongRestriction, submanifoldSimplices))
					}))))
	}),
	Reading: "The triangle is stated on the open submanifold U, where a reader looks for it: its " +
		"de Rham cohomology, its smooth singular cohomology, and the continuous singular cohomology " +
		"of the subspace U. Here α is de_rham_sheaf_comparison, and β and b_∞ are " +
		"singular_sheaf_comparison at the continuous and at the smooth simplices, each the comparison " +
		"of a local quotient after taking classes. The smooth singular set of the open submanifold U " +
		"is the set of smooth simplices of the manifold inside U (OpenSubmanifoldSingularSet), and " +
		"singular_cochain_complex(subtopology(T, U)) is the complex of cochains of the continuous " +
		"simplices inside U (SubspaceComplex). U = ∅ gives zero modules throughout.",
})}
