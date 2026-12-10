// cards.go — the singular_sheaf cards: on a manifold the singular cochains
// modulo the locally zero ones are fine sheaves of complexes, they resolve
// the locally constant real functions, and the resolution's comparison
// makes continuous and smooth singular cohomology of every open set its
// sheaf cohomology, commuting with restriction.

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalCochainQuotientSheaf — on a manifold the singular cochains modulo the
// locally zero ones are a sheaf of cochain complexes on the open sets,
// weighting a cochain by a partition of unity at the first vertex of each
// simplex gives partition operators, and so each degree has no sheaf
// cohomology in positive degrees.
var LocalCochainQuotientSheaf = localCochainQuotientSheafThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainQuotientSheaf",
	Key:  "prop_4df13fc9de7c2d4",
	Deps: []registry.EntryLike{
		singular_local_cochain.LocalQuotientComplex,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.LocallyFiniteSmoothPartition,
		open_site.OpenSiteCoverage,
		open_site.OpenPartitionOperatorsDef,
		open_site.FineSheafAcyclic,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "simplicial_subset(singular_set(T), K)"},
		Conclusion: "site_sheaf_complex(real_ring, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    «localQuotient», " +
			"    «quotientRestrict») ∧ " +
			"(∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). ∀φ:(set(A) → A → real). ∀q:num. " +
			"    U ∈ T ∧ " +
			"    S ∈ open_site_coverage(T, U) ∧ " +
			"    manifold_locally_finite_partition⟨n⟩(subtopology(T, U), " +
			"        open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"        image(λf:morphism_triple(set(A), bool). f.source, S), " +
			"        φ) ⇒ " +
			"    open_partition_operators(real_ring, " +
			"        T, " +
			"        «quotientTerm»(q), " +
			"        «quotientRestrict»(q), " +
			"        U, " +
			"        S, " +
			"        «cutOff»(φ, q))) ∧ " +
			"(∀q:num. " +
			"    sheaf_acyclic(real_ring, " +
			"        open_site(T), " +
			"        ⋃T, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «quotientTerm»(q), " +
			"        «quotientRestrict»(q)))",
		Abbrev: Abbrev{
			{Name: "quotientTerm", Text: "λq:num. λW:set(A). complex_module(«localQuotient»(W), q)"},
			{Name: "cutOff", Text: "λφ:(set(A) → A → real). " +
				"λq:num. " +
				"λf:morphism_triple(set(A), bool). " +
				"λW:set(A). " +
				"    quotient_complex_map(«localCochains»(W), " +
				"        singular_local_zero(T, K, W), " +
				"        λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
				"            COND(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(m), " +
				"                φ(f.source, σ(basis_vector(0))) * c(σ), " +
				"                &0), " +
				"        q)"},
		},
	}, "The quotients are complexes and presheaves of modules with «quotientRestrict», and their "+
		"coboundaries commute with it, by LocalQuotientComplex: the restriction of a class is the class "+
		"of the restriction. Locality: classes agreeing on the members of a covering family differ on "+
		"each member by a cochain zero on the simplices small for a cover of it, and the traces of those "+
		"covers on the members cover U. Gluing: take φ subordinate to the sources on the open "+
		"submanifold U (OpenSubmanifold, the member-indexed conjunct of LocallyFiniteSmoothPartition), "+
		"representatives c_f, and let c take at a simplex the finite sum over f of φ(f.source) at its "+
		"first vertex times c_f, over the f whose source holds the simplex. A point x has a "+
		"neighbourhood meeting finitely many supports, inside the sources whose support holds x, missing "+
		"the other supports, and small for the covers on which those c_f agree; there c is c_g for every "+
		"g whose source holds x. «cutOff»(φ, q) is the same weighting of one class: it keeps locally "+
		"zero cochains locally zero (a cover of the part in f.source with the complement of the support "+
		"of φ(f.source)), commutes with restriction, vanishes near x for the members whose support "+
		"misses a neighbourhood of x, and its cut-off restrictions sum to the class, the weights summing "+
		"to one at every first vertex; an operator that vanishes over W makes its weight vanish at every "+
		"vertex of K in W ∩ f.source, read on the constant simplices. FineSheafAcyclic, with a partition "+
		"for every covering family, ∅ included, makes each degree acyclic."),
	Reading: "K is any simplicial subset of the singular set with its faces and degeneracies; the " +
		"chapter reads it at the continuous and at the smooth singular simplices. The weights are read " +
		"at the first vertex of a simplex, so a cut-off cochain is again a function of the simplex " +
		"alone and nothing is subdivided. The partition is one of the open submanifold U indexed by " +
		"the sources of S, its supports closed in U, not necessarily in the manifold. The first clause " +
		"is site_resolution's first conjunct at E = «localQuotient» and r = «quotientRestrict»; the " +
		"last gives the acyclicity AcyclicResolutionComparison asks, at every open set.",
})}

// LocalCochainResolution — on a manifold, for the continuous and for the
// smooth singular simplices, the local quotients are a resolution of the
// locally constant real functions: a sheaf of cochain complexes, the vertex
// augmentation identifying the locally constant functions with the
// 0-cocycles, and a cocycle of positive degree a coboundary on the members of
// an open cover.
var LocalCochainResolution = localCochainResolutionThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainResolution",
	Key:  "prop_b22460d8da5728cd",
	Deps: []registry.EntryLike{
		LocalCochainQuotientSheaf,
		singular_set.SingularSetSubSimplicial,
		smooth_singular.SmoothSingularSet,
		singular_local_cochain.LocallyZeroSubcomplex,
		singular_local_cochain.LocalCochainPresheaf,
		singular_local_cochain.CochainsToLocalQuotient,
		open_site.LocallyConstantSheafDef,
		open_site.LocallyConstantSheaf,
		singular_set.SingularVertex,
		singular_set.SubspaceSingularSet,
		singular_cohomology.SmallCochainsQuasiIsomorphism,
		smooth_singular.OpenSubmanifoldSingularSet,
		smooth_singular.SmoothSmallCochainsQuasiIsomorphism,
		cochain_complex.FirstCodegeneracyAcyclic,
		smooth_manifold.CompatibleChartDiffeomorphism,
		smooth_manifold.ConvexOpenContraction,
		smooth_singular.HomotopyInvariance,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"K = singular_set(T) ∨ K = smooth_singular_set⟨n⟩(T, 𝒜)",
		},
		Conclusion: "site_resolution(real_ring, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    «constants», " +
			"    «constantRestrict», " +
			"    «localQuotient», " +
			"    «quotientRestrict», " +
			"    «vertexAugmentation»)",
	}, "The sheaf of cochain complexes is LocalCochainQuotientSheaf's, its hypotheses on K "+
		"being SingularSetSubSimplicial or SmoothSingularSet. The augmentation: a locally constant "+
		"s gives the 0-cochain of its values at the vertices, whose coboundary vanishes on the "+
		"1-simplices inside an open set where s is constant (LocallyConstantSheafDef), so its class "+
		"is a cocycle, and restricting s restricts the cochain. In degree 0 only 0 is locally zero, "+
		"every 0-simplex being small, so a 0-cocycle of the quotient is the class of one cochain c "+
		"whose coboundary vanishes on the 1-simplices small for a cover; the straight segments of a "+
		"coordinate ball inside a member, continuous and smooth alike, make c constant on the ball, "+
		"so c is the vertex cochain of a locally constant function (SingularVertex), and the "+
		"constant 0-simplex at each point makes the map injective. Local exactness: restrict γ to "+
		"the coordinate balls B ⊆ W with convex chart image; by CochainsToLocalQuotient on B, its "+
		"hypothesis from singular_cohomology.SmallCochainsQuasiIsomorphism through "+
		"SubspaceSingularSet or from smooth_singular.SmoothSmallCochainsQuasiIsomorphism through "+
		"OpenSubmanifoldSingularSet, it is enough that the cochains of K inside B have no "+
		"cohomology in degree j + 1. For continuous simplices the cone from the centre, taken in "+
		"the chart, is an extra codegeneracy (FirstCodegeneracyAcyclic). The cone is not smooth at "+
		"its vertex, so for smooth simplices CompatibleChartDiffeomorphism carries "+
		"ConvexOpenContraction into B, and HomotopyInvariance replaces the identity by a constant "+
		"map, whose pullback reads the one constant simplex of each degree, where the alternating "+
		"sum of the faces makes every cocycle of positive degree a coboundary."),
	Reading: "The conclusion is site_resolution at F = «constants», res = «constantRestrict», " +
		"E = «localQuotient», r = «quotientRestrict» and ε = «vertexAugmentation». The " +
		"augmentation is exactness in degree 0, the vertex augmentation being onto the 0-cocycles " +
		"because every point of a manifold has a neighbourhood joined to it by segments; over ∅ " +
		"both sides are zero. The cover in the local exactness may depend on the cocycle.",
})}

// SingularSheafComparison — on a manifold, for the continuous and for the
// smooth singular simplices, the comparison through the local quotient is an
// isomorphism from the singular cohomology of every open set to the sheaf
// cohomology there of the locally constant real functions, commuting with
// restriction to a smaller open set.
var SingularSheafComparison = singularSheafComparisonThm{family.Add(registry.ProofEntry{
	Name: "SingularSheafComparison",
	Key:  "prop_62d0143bdc7f15ff",
	Deps: []registry.EntryLike{
		singular_local_cochain.SingularSheafComparisonDef,
		singular_local_cochain.CochainsToLocalQuotient,
		LocalCochainQuotientSheaf,
		LocalCochainResolution,
		acyclic_resolution.AcyclicResolutionComparison,
		acyclic_resolution.AcyclicResolutionComparisonNaturality,
		open_site.OpenSiteCoverage,
		open_site.OpenSiteConservativePoints,
		open_site.LocallyConstantSheaf,
		cochain_complex.QuotientCochainComplex,
		singular_set.SingularSetSubSimplicial,
		smooth_singular.SmoothSingularSet,
		singular_set.SubspaceSingularSet,
		singular_cohomology.SmallCochainsQuasiIsomorphism,
		smooth_singular.OpenSubmanifoldSingularSet,
		smooth_singular.SmoothSmallCochainsQuasiIsomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀K:simplicial_ops((num → real) → A). " +
			"∀U:set(A). " +
			"∀k:num.",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"K = singular_set(T) ∨ K = smooth_singular_set⟨n⟩(T, 𝒜)",
			"U ∈ T",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«localCochains»(U), k), " +
			"    sheaf_cohomology(real_ring, " +
			"        open_site(T), " +
			"        ⋃T, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «constants», " +
			"        «constantRestrict», " +
			"        U, " +
			"        k), " +
			"    singular_sheaf_comparison(T, K, U, k)) ∧ " +
			"(∀V:set(A). ∀c:set(((num → real) → A) → real). " +
			"    V ∈ T ∧ V ⊆ U ∧ c ∈ cohomology(«localCochains»(U), k) ⇒ " +
			"    singular_sheaf_comparison(T, " +
			"        K, " +
			"        V, " +
			"        k, " +
			"        cohomology_map(«localCochains»(V), " +
			"            λm:num. singular_cochain_restriction(singular_restricted_set(K, V), m), " +
			"            k, " +
			"            c)) = " +
			"    cohomology_map(«godement»(V), " +
			"        «godementRestrict»(V), " +
			"        k, " +
			"        singular_sheaf_comparison(T, K, U, k, c)))",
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
			{Name: "godementRestrict", Text: "λV:set(A). " +
				"λm:num. " +
				"λγ:(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real)))). " +
				"λq:num. " +
				"    godement_restriction(real_ring, " +
				"        open_site(T), " +
				"        ⋃T, " +
				"        open_site_lifts, " +
				"        «push», " +
				"        «constants», " +
				"        «constantRestrict», " +
				"        q, " +
				"        mk_morphism(V, U, ⊤), " +
				"        γ(q))"},
		},
	}, "AcyclicResolutionComparison on the open site of T, for F the locally constant "+
		"functions with «constantRestrict», E the local quotients with «quotientRestrict» and ε "+
		"the vertex augmentation: the coverage and the points are OpenSiteCoverage and "+
		"OpenSiteConservativePoints, F a sheaf by LocallyConstantSheaf at the real numbers, the "+
		"resolution LocalCochainResolution and its acyclicity LocalCochainQuotientSheaf. Both "+
		"instances of K satisfy the hypotheses on K (SingularSetSubSimplicial, "+
		"SmoothSingularSet). So the second factor of singular_sheaf_comparison is an "+
		"isomorphism; the first is one by CochainsToLocalQuotient, its small-simplex hypothesis "+
		"at U being singular_cohomology.SmallCochainsQuasiIsomorphism on subtopology(T, U) "+
		"through SubspaceSingularSet, or smooth_singular.SmoothSmallCochainsQuasiIsomorphism on "+
		"the open submanifold through OpenSubmanifoldSingularSet. The square: restriction "+
		"commutes with taking classes (QuotientCochainComplex), and clause (b) of "+
		"AcyclicResolutionComparisonNaturality at mk_morphism(V, U, ⊤) carries the restriction "+
		"of the quotient's classes to the Godement restriction."),
	Reading: "For K = singular_set(T), SubspaceSingularSet reads «localCochains»(U) as " +
		"singular_cochain_complex(subtopology(T, U)), the continuous singular cochains of " +
		"the subspace, and the map is β; at U = ⋃T it is singular_cochain_complex(T). For K " +
		"= smooth_singular_set⟨n⟩(T, 𝒜), OpenSubmanifoldSingularSet reads it as the cochains " +
		"of smooth_singular_set⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U)), " +
		"whose cohomology is smooth_singular_cohomology_module⟨n⟩ of the open submanifold. " +
		"The square restricts along the inclusion of an open V ⊆ U on both sides.",
})}
