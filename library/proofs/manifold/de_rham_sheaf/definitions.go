// definitions.go — the de Rham complex of a manifold as a sheaf of complexes
// on the site of its open sets, its comparison with the Godement cohomology
// of the locally constant real functions, and the covers whose finite
// intersections have no de Rham cohomology in positive degrees.

package de_rham_sheaf

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// DeRhamSheafDef — `de_rham_sheaf⟨n⟩(T, 𝒜, U)`: the de Rham complex of the open
// submanifold U.
var DeRhamSheafDef = deRhamSheafDefThm{family.Define(registry.DefEntry{
	Name:  "DeRhamSheafDef",
	Key:   "prop_bea3440ca8da6a5a",
	Const: "de_rham_sheaf",
	Type: "num → " +
		"set(set(A)) → " +
		"set(prod(set(A), A → num → real)) → " +
		"set(A) → " +
		"complex_ops(real, prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Dim: "n",
	Equations: []string{
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A). " +
			"    de_rham_sheaf⟨n⟩(T, 𝒜, U) = " +
			"    de_rham_complex⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U))",
	},
	Reading: "As U varies it is a sheaf of complexes on open_site(T): its forms " +
		"of degree q are a sheaf, restricted along an inclusion by «formRestrict», " +
		"which reads only the smaller set. Every degree and every open set share one " +
		"host, a form being a function on charts. Over the whole space it is the de " +
		"Rham complex of the manifold, the two atlases having the same compatible charts.",
})}

// DeRhamSheafComparisonDef — `de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k)`: the map
// α from the de Rham cohomology of U to the Godement cohomology over U of the
// locally constant real functions.
var DeRhamSheafComparisonDef = deRhamSheafComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "DeRhamSheafComparisonDef",
	Key:   "prop_c34fc35bb098f62b",
	Const: "de_rham_sheaf_comparison",
	Type: "num → " +
		"set(set(A)) → " +
		"set(prod(set(A), A → num → real)) → " +
		"set(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real))))",
	Dim: "n",
	Equations: []string{
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A). ∀k:num. " +
			"    de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k) = " +
			"    sheaf_resolution_comparison(real_ring, " +
			"        open_site(T), " +
			"        ⋃T, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «constants», " +
			"        «constantRestrict», " +
			"        de_rham_sheaf⟨n⟩(T, 𝒜), " +
			"        «formRestrict», " +
			"        «functionForm», " +
			"        U, " +
			"        k)",
	},
	Deps: []registry.EntryLike{DeRhamSheafDef},
	Reading: "The resolution is the de Rham complex, the augmentation reads a locally " +
		"constant function as a closed 0-form, and the site is the open sets with one point " +
		"for each point of the space. The map is fixed by the resolution's tower of " +
		"connecting maps; that it is an isomorphism is the de Rham theorem in its sheaf form.",
})}

// DeRhamAcyclicCoverDef — `de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)`: an open cover
// of U whose nonempty finite intersections have no de Rham cohomology in
// positive degrees.
var DeRhamAcyclicCoverDef = deRhamAcyclicCoverDefThm{family.Define(registry.DefEntry{
	Name:  "DeRhamAcyclicCoverDef",
	Key:   "prop_1be83e9dec1a9a23",
	Const: "de_rham_acyclic_cover",
	Type:  "num → set(set(A)) → set(prod(set(A), A → num → real)) → set(A) → set(set(A)) → bool",
	Dim:   "n",
	Equations: []string{
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A). ∀𝒮:set(set(A)). " +
			"    de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮) ⇔ " +
			"    𝒮 ⊆ T ∧ " +
			"    ⋃𝒮 = U ∧ " +
			"    (∀𝒱:set(set(A)). ∀q:num. " +
			"        finite(𝒱) ∧ ¬(𝒱 = ∅) ∧ 𝒱 ⊆ 𝒮 ∧ ¬(⋂𝒱 = ∅) ⇒ " +
			"        cocycles(de_rham_sheaf⟨n⟩(T, 𝒜, ⋂𝒱), q + 1) = " +
			"        coboundaries(de_rham_sheaf⟨n⟩(T, 𝒜, ⋂𝒱), q + 1))",
	},
	Deps: []registry.EntryLike{DeRhamSheafDef},
	Reading: "A finite set of members stands for every tuple of them, repeated or reordered, the " +
		"intersection being the same. Empty intersections are not asked about: they carry no point, so " +
		"no cohomology. The cover may be infinite; a cover by convex open sets of ℝⁿ is one, as is " +
		"every cover whose nonempty finite intersections are smoothly contractible inside one chart.",
})}
