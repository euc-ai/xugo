// Normalized scalar functions, finite partitions of unity near compact
// subsets, and locally finite partitions of unity indexed by the members of an
// open cover.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/topology/compact"
	_ "github.com/euc-ai/xugo/library/proofs/topology/function_support"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var SmoothFunctionDef = smoothFunctionDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothFunctionDef",
	Key:   "prop_959fb2522c62969b",
	Const: "smooth_manifold_function",
	Type:  "manifold_ops(A) → (A → real) → bool",
	Deps: []registry.EntryLike{
		SmoothManifoldOn,
		CompatibleChartDef,
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
	},
	Reading: "Scalar functions are normalized to zero outside the manifold " +
		"carrier. Smoothness is required only on each open coordinate image, and says " +
		"nothing about smoothness of a coordinate zero extension across its boundary.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀f:(A → real). " +
			"    smooth_manifold_function(M, f) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀x:A. x ∉ ⋃M.topology ⇒ f(x) = &0) ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"        compatible_chart(M, c) ⇒ vec_smooth_on⟨M.dim⟩(«chart image»(c), f ∘ «chart inverse»(c)))",
	},
})}

// SmoothFunctionManifold — a smooth function lives on a smooth manifold.
var SmoothFunctionManifold = smoothFunctionManifoldThm{family.Add(registry.ProofEntry{
	Name: "SmoothFunctionManifold",
	Key:  "prop_988da571f0ef5338",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)"},
		Conclusion: "smooth_manifold_on(M)",
	},
		func(a *Argument, M *Expr[ManifoldOps[A]], f *Arrow[A, Real], smooth Fact) {
			a.Show(
				"a smooth function is on a smooth manifold",
				By(smooth, SmoothFunctionDef.At(M, f)))
		}),
})}

// SmoothFunctionVanishesOff — a smooth function is zero off the carrier.
var SmoothFunctionVanishesOff = smoothFunctionVanishesOffThm{family.Add(registry.ProofEntry{
	Name: "SmoothFunctionVanishesOff",
	Key:  "prop_77087fee74e973a0",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real). ∀x:A.",
		Hypotheses: []string{"smooth_manifold_function(M, f)", "x ∉ ⋃M.topology"},
		Conclusion: "f(x) = &0",
	},
		func(a *Argument, M *Expr[ManifoldOps[A]], f *Arrow[A, Real], x *Expr[A], given Fact) {
			a.Show(
				"a smooth function is normalized to zero off the carrier",
				By(given, SmoothFunctionDef.At(M, f)))
		}),
})}

// SmoothFunctionInCharts — read through a compatible chart, a smooth
// function is smooth on the chart's coordinate image.
var SmoothFunctionInCharts = smoothFunctionInChartsThm{family.Add(registry.ProofEntry{
	Name: "SmoothFunctionInCharts",
	Key:  "prop_e2a77cf1847129f",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)", "compatible_chart(M, c)"},
		Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), f ∘ «chart inverse»(c))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			f *Arrow[A, Real],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			given Fact,
		) {
			a.Show(
				"a smooth function reads smoothly through every compatible chart",
				By(given, SmoothFunctionDef.At(M, f)))
		}),
})}

var PartitionOfUnityDef = partitionOfUnityDefThm{family.Define(registry.DefEntry{
	Name:  "PartitionOfUnityDef",
	Key:   "prop_abaf9c36aafe1fc3",
	Const: "manifold_partition_of_unity",
	Type:  "manifold_ops(A) → set(A) → set(set(A)) → num → (num → A → real) → bool",
	Deps: []registry.EntryLike{
		SmoothManifoldOn,
		SmoothFunctionDef,
		ManifoldOpsData.Fields[1],
	},
	Reading: "Only indices i < N are active. Each active function has compact " +
		"support inside one covering open set. The sum is one on an open neighbourhood of " +
		"K and at most one globally. For K empty, N may be zero and the neighbourhood empty.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀K:set(A). ∀C:set(set(A)). ∀N:num. ∀ψ:(num → A → real). " +
			"    manifold_partition_of_unity(M, K, C, N, ψ) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    compact_in(M.topology, K) ∧ " +
			"    C ⊆ M.topology ∧ " +
			"    K ⊆ ⋃C ∧ " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        smooth_manifold_function(M, ψ(i)) ∧ " +
			"        (∀x:A. &0 ≤ ψ(i, x)) ∧ " +
			"        compact_in(M.topology, function_support(M.topology, &0, ψ(i))) ∧ " +
			"        (∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, ψ(i)) ⊆ U)) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ Σ_{i<N} ψ(i, x) ≤ &1) ∧ " +
			"    (∃V:set(A). V ∈ M.topology ∧ K ⊆ V ∧ (∀x:A. x ∈ V ⇒ Σ_{i<N} ψ(i, x) = &1))",
	},
})}

// LocallyFinitePartitionDef — `manifold_locally_finite_partition(M, C, φ)`:
// smooth nonnegative weights indexed by the members of the open cover C, each
// supported in its member, each point of the manifold having an open
// neighbourhood that only finitely many of the supports meet, and the weights
// summing to one at every point.
var LocallyFinitePartitionDef = locallyFinitePartitionDefThm{family.Define(registry.DefEntry{
	Name:  "LocallyFinitePartitionDef",
	Key:   "prop_2ac6f0acb467a91d",
	Const: "manifold_locally_finite_partition",
	Type:  "manifold_ops(A) → set(set(A)) → (set(A) → A → real) → bool",
	Deps: []registry.EntryLike{
		SmoothManifoldOn,
		SmoothFunctionDef,
		ManifoldOpsData.Fields[1],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀C:set(set(A)). ∀φ:(set(A) → A → real). " +
			"    manifold_locally_finite_partition(M, C, φ) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    C ⊆ M.topology ∧ " +
			"    (∀U:set(A). " +
			"        U ∈ C ⇒ " +
			"        smooth_manifold_function(M, φ(U)) ∧ " +
			"        (∀x:A. &0 ≤ φ(U, x)) ∧ " +
			"        function_support(M.topology, &0, φ(U)) ⊆ U) ∧ " +
			"    (∀x:A. " +
			"        x ∈ ⋃M.topology ⇒ " +
			"        (∃O:set(A). " +
			"            O ∈ M.topology ∧ " +
			"            x ∈ O ∧ " +
			"            finite({U:set(A) | U ∈ C ∧ ¬(function_support(M.topology, &0, φ(U)) ∩ O = ∅)}))) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ Σ_{U∈{U:set(A) | U ∈ C ∧ ¬(φ(U, x) = &0)}} φ(U, x) = &1)",
	},
	Reading: "The supports are closed in the manifold, not asked to be compact; each lies " +
		"in its own member, so the members cover the space, every point lying in the support of " +
		"a weight that is not zero there. Only the members' weights are read. The sum at a " +
		"point is finite by local finiteness. On the empty manifold every family is a partition.",
})}
