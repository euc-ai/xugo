// cards.go — the singular_local_cochain cards: the cochains of a simplicial
// set of singular simplices over the open sets of a space, a presheaf of
// cochain complexes in which the locally zero cochains form a subcomplex,
// restriction to a simplicial subset as a map of these presheaves, and the
// small-simplex theorem read as the statement that dividing by the locally
// zero cochains costs no cohomology.

package singular_local_cochain

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/registry"
)

// LocallyZeroSubcomplex — over an open set U, the cochains of a simplicial
// set K of singular simplices that vanish on the simplices small for some open
// cover of U are a subcomplex of the cochains of K inside U.
var LocallyZeroSubcomplex = locallyZeroSubcomplexThm{family.Add(registry.ProofEntry{
	Name: "LocallyZeroSubcomplex",
	Key:  "prop_e9ca351b00a425ae",
	Deps: []registry.EntryLike{
		SingularLocalZeroDef,
		cochain_complex.CochainSubcomplexDef,
		singular_cohomology.ComplexOfDef,
		singular_set.RestrictedSetDef,
		singular_set.SmallSetDef,
		singular_cohomology.CochainComplex,
		singular_set.SingularSimplicialSet,
		simplicial_set.SimplicialSubsetDef,
		simplicial_set.SubSimplicialSet,
		euclidean_simplex.CofaceSimplex,
		euclidean_simplex.CodegeneracySimplex,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"U ∈ T",
		},
		Conclusion: "cochain_subcomplex(real_ring, «localCochains»(U), singular_local_zero(T, K, U))",
	}, "K is a simplicial subset of the singular set with its faces and degeneracies "+
		"(SimplicialSubsetDef), so its faces are restrictions of a simplex along the cofaces of the "+
		"standard simplex (CofaceSimplex) and its degeneracies composites with the codegeneracies "+
		"(CodegeneracySimplex): the simplices of K inside U are a simplicial subset again, a simplicial "+
		"set by SubSimplicialSet over SingularSimplicialSet, and singular_cohomology.CochainComplex "+
		"makes their cochains a complex. A cochain vanishing on the simplices small for an open cover 𝒰 "+
		"of U: two such covers have the common refinement of the pairwise intersections, open in a "+
		"topology, which gives sums, so the locally zero cochains are a submodule in each degree; the "+
		"coboundary vanishes on 𝒰-small simplices, their faces being 𝒰-small."),
	Reading: "The hypothesis on K says it is a simplicial subset of the singular set with its " +
		"faces and degeneracies, as singular_set(T) and smooth_singular_set⟨n⟩(T, 𝒜) are; an " +
		"arbitrary simplicial_ops need not carry a simplex inside U to faces inside U. " +
		"is_topology(T) is read where two covers are refined together, so that the locally zero " +
		"cochains are closed under sums, and U ∈ T for their zero: for U ⊄ ⋃T no cover in T reaches " +
		"U, so singular_local_zero is empty. Over ∅ there are no simplices and every cochain is zero.",
})}

// LocalCochainPresheaf — over the open sets of a space, the cochains of a
// simplicial set K of singular simplices form a presheaf of cochain complexes
// under restriction: in each degree a presheaf of modules, and along each
// inclusion of open sets a cochain map, which keeps the locally zero
// cochains.
var LocalCochainPresheaf = localCochainPresheafThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainPresheaf",
	Key:  "prop_6a68b60331e3703f",
	Deps: []registry.EntryLike{
		SingularLocalZeroDef,
		singular_cohomology.ComplexOfDef,
		singular_set.RestrictedSetDef,
		singular_set.SmallSetDef,
		singular_cohomology.RestrictionDef,
		singular_cohomology.CochainComplex,
		singular_set.SingularSimplicialSet,
		simplicial_set.SimplicialSubsetDef,
		simplicial_set.SubSimplicialSet,
		euclidean_simplex.CofaceSimplex,
		open_site.OpenSiteDef,
		preorder_category.PreorderCategory,
	},
	Build: family.Card(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"is_topology(T)", "simplicial_subset(singular_set(T), K)"},
		Conclusion: "(∀m:num. " +
			"    module_site_presheaf(real_ring, " +
			"        open_site(T), " +
			"        λU:set(A). complex_module(«localCochains»(U), m), " +
			"        «restrictCochain»(m))) ∧ " +
			"(∀f:morphism_triple(set(A), bool). " +
			"    f ∈ open_site(T).morphisms ⇒ " +
			"    cochain_map(real_ring, " +
			"        «localCochains»(f.target), " +
			"        «localCochains»(f.source), " +
			"        λm:num. «restrictCochain»(m, f)) ∧ " +
			"    (∀m:num. ∀c:(((num → real) → A) → real). " +
			"        c ∈ singular_local_zero(T, K, f.target, m) ⇒ " +
			"        «restrictCochain»(m, f, c) ∈ singular_local_zero(T, K, f.source, m)))",
	}, "The simplices of K inside an open set are a simplicial subset of K (SimplicialSubsetDef, "+
		"SubSimplicialSet over SingularSimplicialSet), so their cochains are a complex "+
		"(singular_cohomology.CochainComplex). A morphism of the open site is the inclusion of V in "+
		"U (OpenSiteDef, PreorderCategory), and restriction along it is normalize_on to the "+
		"simplices inside V: linear, the identity at V = U and composing, and it commutes with the "+
		"coboundary since a face of a simplex inside V lies inside V (CofaceSimplex). A cochain "+
		"vanishing on the simplices inside U small for an open cover 𝒰 of U restricts to one "+
		"vanishing on the simplices inside V small for the same 𝒰, which covers V."),
	Reading: "Restriction along f reads f's source alone: «restrictCochain»(m, f) " +
		"restricts to the simplices of K inside f.source, forgetting the others. The " +
		"hypothesis on K says it is a simplicial subset of the singular set with its " +
		"faces and degeneracies; an arbitrary simplicial_ops need not carry a simplex " +
		"inside U to faces inside U. The complexes and the restrictions need no topology.",
})}

// LocalCochainsToSubset — for a simplicial subset K' of K, both with the
// faces and degeneracies of the singular set, restricting the cochains of K
// to the simplices of K' is a map of the presheaves of cochain complexes over
// the open sets: over each open set a cochain map keeping the locally zero
// cochains, and commuting with restriction to a smaller open set.
var LocalCochainsToSubset = localCochainsToSubsetThm{family.Add(registry.ProofEntry{
	Name: "LocalCochainsToSubset",
	Key:  "prop_f196888ff9f74e18",
	Deps: []registry.EntryLike{
		SingularLocalZeroDef,
		singular_cohomology.ComplexOfDef,
		singular_set.RestrictedSetDef,
		singular_set.SmallSetDef,
		singular_cohomology.RestrictionDef,
		singular_cohomology.CochainComplex,
		simplicial_set.SimplicialSubsetDef,
		simplicial_set.SubSimplicialSet,
		euclidean_simplex.CofaceSimplex,
		open_site.OpenSiteDef,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀K K':simplicial_ops((num → real) → A).",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"simplicial_subset(K, K')",
		},
		Conclusion: "(∀U:set(A). " +
			"    cochain_map(real_ring, «localCochains»(U), «subCochains»(U), «toSub»(U))) ∧ " +
			"(∀U:set(A). ∀m:num. ∀c:(((num → real) → A) → real). " +
			"    c ∈ singular_local_zero(T, K, U, m) ⇒ " +
			"    «toSub»(U, m, c) ∈ singular_local_zero(T, K', U, m)) ∧ " +
			"(∀f:morphism_triple(set(A), bool). ∀m:num. ∀c:(((num → real) → A) → real). " +
			"    f ∈ open_site(T).morphisms ⇒ " +
			"    «toSub»(f.source, m, «restrictCochain»(m, f, c)) = " +
			"    «toSub»(f.source, m, «toSub»(f.target, m, c)))",
	}, "K' is a simplicial subset of K (SimplicialSubsetDef), so the simplices of K' inside "+
		"U are a simplicial subset of those of K inside U (SubSimplicialSet), and restricting a "+
		"cochain to them is normalize_on: linear, and commuting with the coboundary since a "+
		"face of a simplex of K' inside U is one (CofaceSimplex). A cochain vanishing on the "+
		"simplices of K inside U small for an open cover 𝒰 vanishes on those of K', which are "+
		"among them. Both sides of the square are the normalization to the simplices of K' "+
		"inside f.source, which are simplices of K inside f.source and of K' inside f.target."),
	Reading: "K' is any simplicial subset of K, as the smooth singular simplices of a manifold " +
		"are of its continuous ones. The last clause is the naturality that makes restriction to " +
		"K' a map of the presheaves of LocalCochainPresheaf at K and at K'; it needs no topology.",
})}

// CochainsToLocalQuotient — over an open set on which K has the small-simplex
// theorem for every open cover, taking classes modulo the locally zero
// cochains is an isomorphism in cohomology.
var CochainsToLocalQuotient = cochainsToLocalQuotientThm{family.Add(registry.ProofEntry{
	Name: "CochainsToLocalQuotient",
	Key:  "prop_f8a6ac4d65c38a73",
	Deps: []registry.EntryLike{
		LocallyZeroSubcomplex,
		SingularLocalZeroDef,
		cochain_complex.QuotientCochainComplex,
		singular_set.SmallSetDef,
		singular_cohomology.CohomologyRestrictionDef,
		cohomology_long_exact.CoLongExactMiddle,
		cohomology_long_exact.CoLongExactSub,
		cohomology_long_exact.CohomologyProjectionOnto,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀k:num.",
		Hypotheses: []string{
			"is_topology(T)",
			"simplicial_subset(singular_set(T), K)",
			"U ∈ T",
			"∀𝒰:set(set(A)). ∀j:num. " +
				"    𝒰 ⊆ T ∧ U ⊆ ⋃𝒰 ⇒ " +
				"    module_isomorphism(real_ring, " +
				"        cohomology_module(«localCochains»(U), j), " +
				"        cohomology_module( " +
				"            singular_cochain_complex_of(singular_small_set(singular_restricted_set(K, U), 𝒰)), " +
				"            j), " +
				"        singular_cohomology_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), j))",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(«localCochains»(U), k), " +
			"    cohomology_module(«localQuotient»(U), k), " +
			"    cohomology_map(«localQuotient»(U), «localClass»(U), k))",
	}, "Fix an open cover 𝒰 of U. Restriction to the 𝒰-small simplices is onto in each degree, "+
		"a cochain on them extended by zero; its kernel N_𝒰, the cochains vanishing on 𝒰-small "+
		"simplices, is a subcomplex, and the hypothesis makes the restriction an isomorphism in "+
		"every degree, so the long exact sequence of 0 → N_𝒰 → C → C_𝒰 → 0 (CoLongExactMiddle, "+
		"CoLongExactSub) leaves N_𝒰 without cohomology. A cocycle of degree j + 1 that is locally "+
		"zero lies in N_𝒰 for one 𝒰, so it is the coboundary of a cochain in that same N_𝒰, which "+
		"is locally zero; in degree 0 every simplex is small and the locally zero cochains are 0. "+
		"So the locally zero cochains (LocallyZeroSubcomplex) have no cohomology, and the short "+
		"exact sequence of the classes (QuotientCochainComplex) makes the class map injective "+
		"(CoLongExactMiddle) and onto (CohomologyProjectionOnto) in cohomology."),
	Reading: "The small-simplex theorem is asked at U for every open cover of U, the members " +
		"open in the space and not necessarily inside U, as singular_local_zero reads covers. " +
		"For K = singular_set(T) it is singular_cohomology.SmallCochainsQuasiIsomorphism on " +
		"subtopology(T, U) through SubspaceSingularSet, for K = smooth_singular_set⟨n⟩(T, 𝒜) its " +
		"smooth twin on the open submanifold through OpenSubmanifoldSingularSet, the traces on U " +
		"of the members of 𝒰 having the same small simplices inside U.",
})}
