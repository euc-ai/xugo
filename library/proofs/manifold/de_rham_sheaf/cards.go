// cards.go — the Poincaré lemma in a chart, the forms as a sheaf of cochain
// complexes resolving the locally constant real functions with acyclic terms,
// the de Rham theorem in its sheaf form on every open set, and Leray's
// comparison on a de Rham acyclic cover.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPoincareLemma — an open set inside the domain of a compatible chart,
// whose image in that chart is smoothly contractible, has the de Rham
// cohomology of a point: every closed form of positive degree is exact, and
// the closed 0-forms are the constants.
var ChartPoincareLemma = chartPoincareLemmaThm{family.Add(registry.ProofEntry{
	Name: "ChartPoincareLemma",
	Key:  "prop_5ba8442802b420fc",
	Deps: []registry.EntryLike{
		DeRhamSheafDef,
		vec_form.HomotopyOperator,
		vec_form.HomotopyOperatorZeroDegree,
		vec_form.PullbackExteriorDerivative,
		vec_form.PullbackCompose,
		differential_form.FormAtlasExtension,
		differential_form.FunctionForm,
		smooth_manifold.ChartRestrict,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.AtlasSubcover,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀W:set(A).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"compatible_chart⟨n⟩(T, 𝒜, c)",
			"W ∈ T",
			"W ⊆ fst(c)",
			"vec_smoothly_contractible⟨n⟩(image(snd(c), W))",
		},
		Conclusion: "(∀q:num. " +
			"    cocycles(de_rham_sheaf⟨n⟩(T, 𝒜, W), q + 1) = " +
			"    coboundaries(de_rham_sheaf⟨n⟩(T, 𝒜, W), q + 1)) ∧ " +
			"cocycles(de_rham_sheaf⟨n⟩(T, 𝒜, W), 0) = {«functionForm»(W, λx:A. a) | a:real | ⊤}",
	}, "The Poincaré lemma read through one chart. The restricted chart (W, snd(c)) is compatible "+
		"(ChartRestrict, OpenCompatibleChart) and alone covers W, so a form on W is its component there "+
		"and every Euclidean form on O = image(snd(c), W) is the component of one (AtlasSubcover, "+
		"FormAtlasExtension). Pull a closed form of degree q + 1 on O back along the contraction h and "+
		"apply HomotopyOperator: its endpoint pullbacks are the form itself, h at time 1 being the "+
		"identity, and zero, h at time 0 being constant, so the form is d of the homotopy term "+
		"(PullbackExteriorDerivative, PullbackCompose). In degree 0 HomotopyOperatorZeroDegree gives "+
		"f(x) = f(p) for a closed function f, and a constant is a closed 0-form (FunctionForm)."),
	Reading: "The chart is any compatible chart of the manifold, not only a member of 𝒜, and the " +
		"contraction is of W's image in it, defined on an open set around that image times [0, 1]. W = " +
		"∅ is allowed: its forms are all zero, and the set of constants is the zero form alone. A " +
		"nonempty W is path connected along the contraction, which is what makes a closed 0-form " +
		"constant; the constant function λx. a is read only at the points of W. W ∈ T is load-bearing: " +
		"it makes (W, snd(c)) a chart and its image open, so Euclidean forms on the image exist.",
})}

// DifferentialFormSheafComplex — on the site of the open sets of a manifold the
// differential forms under restriction are a sheaf of cochain complexes: over
// each open set a cochain complex, in each degree a sheaf of real modules, the
// exterior derivative a map of sheaves; and over the whole space that complex
// is the manifold's de Rham complex.
var DifferentialFormSheafComplex = differentialFormSheafComplexThm{family.Add(registry.ProofEntry{
	Name: "DifferentialFormSheafComplex",
	Key:  "prop_af44569263f842a",
	Deps: []registry.EntryLike{
		DeRhamSheafDef,
		de_rham.Complex,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.AtlasSubcover,
		smooth_manifold.CompatibleAtlasInvariant,
		differential_form.FormAtlasExtension,
		differential_form.RestrictionCompose,
		differential_form.RestrictionExteriorDerivative,
		open_site.OpenSiteCoverage,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "site_sheaf_complex(real_ring, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    de_rham_sheaf⟨n⟩(T, 𝒜), " +
			"    «formRestrict») ∧ " +
			"de_rham_sheaf⟨n⟩(T, 𝒜, ⋃T) = de_rham_complex⟨n⟩(T, 𝒜)",
	}, "Over an open W the forms are those of the open submanifold (OpenSubmanifold), a cochain "+
		"complex by de_rham.Complex. «formRestrict» keeps the components at the compatible charts with "+
		"domain in the smaller set, which are that submanifold's compatible charts "+
		"(OpenCompatibleChart): identity and composition are RestrictionCompose, linearity is pointwise, "+
		"and RestrictionExteriorDerivative on the larger submanifold makes d commute with it. For the "+
		"sheaf condition, read through OpenSiteCoverage as the topology's, the charts with domain in "+
		"some member of a cover of W are a subatlas of W's (AtlasSubcover), compatible sections agree on "+
		"a chart lying in two members, and FormAtlasExtension extends them uniquely to a form on W: "+
		"locality and gluing at once. Over ⋃T, subtopology(T, ⋃T) = T and the submanifold's atlas has "+
		"𝒜's compatible charts (CompatibleAtlasInvariant), so the two complexes are one record."),
	Reading: "The first clause is site_resolution's first conjunct, at E = de_rham_sheaf⟨n⟩(T, " +
		"𝒜) and r = «formRestrict». All degrees and open sets share one host, a form being a " +
		"function on charts, and the restriction reads only the smaller set f.source. The last " +
		"clause is an equation of complexes, with no transport along the identity.",
})}

// PoincareSheafResolution — the de Rham complexes of the open submanifolds are
// a resolution of the locally constant real functions: the forms of each
// degree are a sheaf with the exterior derivative a map of sheaves, reading a
// locally constant function as a 0-form is an isomorphism of sheaves onto the
// closed 0-forms, and a closed form of positive degree on an open set is exact
// on the members of a cover of it.
var PoincareSheafResolution = poincareSheafResolutionThm{family.Add(registry.ProofEntry{
	Name: "PoincareSheafResolution",
	Key:  "prop_c98b353cb77da39",
	Deps: []registry.EntryLike{
		ChartPoincareLemma,
		DifferentialFormSheafComplex,
		open_site.LocallyConstantSheafDef,
		open_site.OpenSiteCoverageDef,
		differential_form.FunctionForm,
		differential_form.FormZeroDegree,
		differential_form.RestrictionExteriorDerivative,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.ChartOpenImage,
		vec_smooth.SmoothStep,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "site_resolution(real_ring, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    de_rham_sheaf⟨n⟩(T, 𝒜), " +
			"    «formRestrict», " +
			"    «functionForm»)",
	}, "The sheaf of cochain complexes is DifferentialFormSheafComplex's. A locally constant "+
		"function, zero off W, is smooth on the submanifold W with zero derivative, so "+
		"«functionForm» lands in the closed 0-forms (FunctionForm); it is linear and commutes with "+
		"the restrictions, both reading the function at the points of the smaller set. It is "+
		"injective, a chart of W through each point reading the value there, and onto: a closed "+
		"0-form is the function form of a smooth function (FormZeroDegree), constant on a coordinate "+
		"ball about each point by ChartPoincareLemma, so locally constant. In positive degree, cover "+
		"W by coordinate balls, the preimages under compatible charts with domain in W of open balls "+
		"in their images (ChartOpenImage); y ↦ centre + θ(t)(y − centre), θ a smooth step from 0 to "+
		"1 (SmoothStep), contracts each ball inside itself, and the restriction of a closed form to "+
		"a ball is closed (RestrictionExteriorDerivative), hence exact there by ChartPoincareLemma."),
	Reading: "The conclusion is site_resolution at F = «constants», res = «constantRestrict», E " +
		"= de_rham_sheaf⟨n⟩(T, 𝒜), r = «formRestrict» and ε = «functionForm». Over ∅ the isomorphism " +
		"of the augmentation is between zero modules. The local primitive is asked on every member " +
		"of one covering family of W, which the proof takes to be the coordinate balls inside W.",
})}

// DifferentialFormSheafAcyclic — the sheaf of forms of each degree has no
// sheaf cohomology in positive degrees over any open set: a smooth partition of
// unity subordinate to a cover cuts a form into pieces supported in its members.
var DifferentialFormSheafAcyclic = differentialFormSheafAcyclicThm{family.Add(registry.ProofEntry{
	Name: "DifferentialFormSheafAcyclic",
	Key:  "prop_5719f3ff66325e4a",
	Deps: []registry.EntryLike{
		DifferentialFormSheafComplex,
		open_site.FineSheafAcyclic,
		open_site.OpenPartitionOperatorsDef,
		smooth_manifold.LocallyFiniteSmoothPartition,
		smooth_manifold.OpenSubmanifold,
		differential_form.WeightForm,
		differential_form.ExtendZeroForm,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀j:num.",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "sheaf_acyclic(real_ring, " +
			"    open_site(T), " +
			"    ⋃T, " +
			"    open_site_lifts, " +
			"    «push», " +
			"    λW:set(A). complex_module(de_rham_sheaf⟨n⟩(T, 𝒜, W), j), " +
			"    «formRestrict»(j))",
	}, "FineSheafAcyclic, the sheaf being DifferentialFormSheafComplex's. For U ∈ T and a covering "+
		"family S of U, the member-indexed clause of LocallyFiniteSmoothPartition on the open "+
		"submanifold U (OpenSubmanifold), for the sources of S, gives weights φ(V) supported in V, a "+
		"member of S being determined by its source. Let e(f, W) multiply a form over W ∩ f.source by "+
		"φ(f.source) (WeightForm) and extend it by zero to W (ExtendZeroForm: the support of "+
		"φ(f.source) is closed in U, so its trace on W is closed in W). It is linear and natural in W, "+
		"and near each point only the finitely many members whose weights meet a neighbourhood act. "+
		"Where every other operator vanishes so does every other weight, a nonzero form of degree j ≤ n "+
		"existing at each point of a chart and every form above degree n being zero, so the remaining "+
		"weights sum to one and the operators to the identity: these are open_partition_operators."),
	Reading: "Acyclic over every open set and in every degree j, the points of the site " +
		"being the points of the manifold; only the real-linear structure of the forms and their " +
		"restrictions is read, no action of functions. The partition is the member-indexed one, " +
		"which asks nothing of S: the empty family of ∅ and members with empty source are allowed.",
})}

// DeRhamSheafTheorem — the de Rham theorem in its sheaf form: on every open set
// U of a smooth manifold the comparison is an isomorphism from the de Rham
// cohomology of U to the sheaf cohomology over U of the locally constant real
// functions, and it commutes with restriction to an open subset.
var DeRhamSheafTheorem = deRhamSheafTheoremThm{family.Add(registry.ProofEntry{
	Name: "DeRhamSheafTheorem",
	Key:  "prop_9feab0c6d2cd834",
	Deps: []registry.EntryLike{
		DeRhamSheafDef,
		DeRhamSheafComparisonDef,
		de_rham.CohomologyModuleDef,
		DifferentialFormSheafComplex,
		PoincareSheafResolution,
		DifferentialFormSheafAcyclic,
		acyclic_resolution.AcyclicResolutionComparison,
		acyclic_resolution.AcyclicResolutionComparisonNaturality,
		open_site.OpenSiteCoverage,
		open_site.OpenSiteConservativePoints,
		open_site.LocallyConstantSheaf,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"U ∈ T",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    de_rham_cohomology_module⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), k), " +
			"    «sheafCohomology»(U, k), " +
			"    de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k)) ∧ " +
			"(∀V:set(A). ∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    V ∈ T ∧ " +
			"    V ⊆ U ∧ " +
			"    c ∈ " +
			"    de_rham_cohomology_module⟨n⟩(subtopology(T, U), " +
			"        open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"        k).carrier ⇒ " +
			"    de_rham_sheaf_comparison⟨n⟩(T, " +
			"        𝒜, " +
			"        V, " +
			"        k, " +
			"        cohomology_map(de_rham_sheaf⟨n⟩(T, 𝒜, V), " +
			"            λj:num. «formRestrict»(j, mk_morphism(V, U, ⊤)), " +
			"            k, " +
			"            c)) = " +
			"    cohomology_map(«godement»(V), " +
			"        λm:num. " +
			"        λγ:(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real)))). " +
			"        λq:num. " +
			"            godement_restriction(real_ring, " +
			"                open_site(T), " +
			"                ⋃T, " +
			"                open_site_lifts, " +
			"                «push», " +
			"                «constants», " +
			"                «constantRestrict», " +
			"                q, " +
			"                mk_morphism(V, U, ⊤), " +
			"                γ(q)), " +
			"        k, " +
			"        de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k, c)))",
		Abbrev: Abbrev{
			{Name: "godement", Text: "λW:set(A). " +
				"    godement_complex(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        W)"},
		},
	}, "AcyclicResolutionComparison on the open site (OpenSiteCoverage), with the points of "+
		"the manifold (OpenSiteConservativePoints), F = «constants» (LocallyConstantSheaf at the "+
		"real numbers), E = de_rham_sheaf⟨n⟩(T, 𝒜), r = «formRestrict» and ε = «functionForm»: "+
		"its resolution hypothesis is PoincareSheafResolution, its acyclicity over U is "+
		"DifferentialFormSheafAcyclic. The map is de_rham_sheaf_comparison by "+
		"DeRhamSheafComparisonDef, and its source is the de Rham cohomology of the open "+
		"submanifold U by DeRhamSheafDef and de_rham.CohomologyModuleDef. The restriction clause "+
		"is clause (b) of AcyclicResolutionComparisonNaturality at g = mk_morphism(V, U, ⊤)."),
	Reading: "On every open set of every smooth manifold, compact or not, connected or not, the " +
		"de Rham cohomology is the sheaf cohomology of the locally constant real functions, through a " +
		"fixed map. U = ⋃T gives the manifold's own de Rham complex (DifferentialFormSheafComplex); U " +
		"= ∅ gives zero on both sides. The restriction of a class to V restricts its forms, which is " +
		"the pullback along the inclusion of V in U; the Godement side restricts as the sheaf does.",
})}

// DeRhamAcyclicCoverLeray — Leray's theorem on a de Rham acyclic cover: the
// inclusions of its members are a covering family whose overlaps carry no
// sheaf cohomology of the locally constant real functions in positive degrees,
// so Leray's comparison is an isomorphism from its Čech cohomology to the sheaf
// cohomology over the union; and on a nonempty connected finite intersection
// of members the locally constant functions are the constants.
var DeRhamAcyclicCoverLeray = deRhamAcyclicCoverLerayThm{family.Add(registry.ProofEntry{
	Name: "DeRhamAcyclicCoverLeray",
	Key:  "prop_174e3d4ae25ef6ab",
	Deps: []registry.EntryLike{
		DeRhamAcyclicCoverDef,
		DeRhamSheafTheorem,
		sheaf_cech_comparison.LerayAcyclicCover,
		open_site.OpenSiteCoverageDef,
		open_site.OpenOverlapTupleDef,
		open_site.OpenCoverOverlapComponents,
		open_site.OpenSiteConservativePoints,
		open_site.LocallyConstantSheaf,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀𝒮:set(set(A)).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)",
		},
		Conclusion: "«members» ∈ open_site_coverage(T, U) ∧ " +
			"(∀q:num. " +
			"∃N:set(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool)))). " +
			"    overlap_decomposition(open_site(T), «members», q, N) ∧ " +
			"    (∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
			"    ∀m:num. " +
			"        t ∈ N ∧ 0 < m ⇒ " +
			"        cocycles(«godement»(overlap_source(open_site(T), t)), m) = " +
			"        coboundaries(«godement»(overlap_source(open_site(T), t)), m))) ∧ " +
			"(∀p:num. " +
			"    module_isomorphism(real_ring, " +
			"        cohomology_module(site_cech_complex(real_ring, " +
			"                open_site(T), " +
			"                «constants», " +
			"                «constantRestrict», " +
			"                «members»), " +
			"            p), " +
			"        «sheafCohomology»(U, p), " +
			"        leray_comparison(real_ring, " +
			"            open_site(T), " +
			"            ⋃T, " +
			"            open_site_lifts, " +
			"            «push», " +
			"            «constants», " +
			"            «constantRestrict», " +
			"            U, " +
			"            «members», " +
			"            p))) ∧ " +
			"(∀𝒱:set(set(A)). " +
			"    finite(𝒱) ∧ ¬(𝒱 = ∅) ∧ 𝒱 ⊆ 𝒮 ∧ ¬(⋂𝒱 = ∅) ∧ connected_in(T, ⋂𝒱) ⇒ " +
			"    module_isomorphism(real_ring, " +
			"        regular_module(real_ring), " +
			"        «constants»(⋂𝒱), " +
			"        λa:real. λx:A. COND(x ∈ ⋂𝒱, a, regular_module(real_ring).zero)))",
		Abbrev: Abbrev{
			{Name: "members", Text: "{mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒮}"},
			{Name: "godement", Text: "λW:set(A). " +
				"    godement_complex(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        W)"},
		},
	}, "The inclusions of the members cover U, 𝒮 lying in T with union U. Take N the representative "+
		"tuples of OpenCoverOverlapComponents, an overlap decomposition in each degree: the source of "+
		"the representative of f(0), …, f(q) is the intersection of their sources (OpenOverlapTupleDef), "+
		"a finite intersection of members of 𝒮. Over an empty intersection no point of the manifold "+
		"lifts, so its Godement complex is zero, and de_rham.EmptyCohomology is not needed; over a "+
		"nonempty one, an open set, DeRhamSheafTheorem carries its Godement cohomology of «constants» to "+
		"its de Rham cohomology, which de_rham_acyclic_cover kills in positive degrees. "+
		"LerayAcyclicCover then applies on the decomposable coverage and the points of the open site "+
		"(OpenCoverOverlapComponents, OpenSiteConservativePoints) to the sheaf of LocallyConstantSheaf, "+
		"and the last clause is LocallyConstantSheaf over the intersection. The sheaf acyclicity of the "+
		"intersections comes from DeRhamSheafTheorem, never from the Čech comparison this card serves."),
	Reading: "The covering family is the inclusions of the members of 𝒮, one for " +
		"each member. The second clause is LerayAcyclicCover's hypothesis on that " +
		"family, in the form LerayComparisonRefinement reads it; empty intersections " +
		"are among the overlaps and need no hypothesis. U ∈ T is not asked, U being " +
		"⋃𝒮. Connectedness is asked of each intersection the last clause reads: with " +
		"it the Čech complex of the cover is the real cochain complex of its nerve.",
})}
