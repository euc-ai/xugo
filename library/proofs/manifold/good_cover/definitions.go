// definitions.go — the chord distance of a manifold: the squared Euclidean
// distance between the images of two points under the embedding a countable
// partition of unity subordinate to charts gives, the point nearest a chord,
// the balls of the distance, and the good covers they give.

package good_cover

import (
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/topology/compact"
	_ "github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartPartitionDef — `chart_partition(M, ρ, c)`: smooth weights ρ(k), each
// compactly supported in the domain of the compatible chart c(k), locally
// finitely many, summing to one.
var ChartPartitionDef = chartPartitionDefThm{family.Define(registry.DefEntry{
	Name:  "ChartPartitionDef",
	Key:   "prop_e8052b86a8f2fa3c",
	Const: "chart_partition",
	Type:  "manifold_ops(A) → (num → A → real) → (num → prod(set(A), A → num → real)) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)). " +
			"    chart_partition(M, ρ, c) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀k:num. " +
			"        compatible_chart(M, c(k)) ∧ " +
			"        smooth_manifold_function(M, ρ(k)) ∧ " +
			"        (∀x:A. &0 ≤ ρ(k, x)) ∧ " +
			"        compact_in(M.topology, function_support(M.topology, &0, ρ(k))) ∧ " +
			"        function_support(M.topology, &0, ρ(k)) ⊆ fst(c(k))) ∧ " +
			"    (∀x:A. " +
			"        x ∈ ⋃M.topology ⇒ " +
			"        (∃O:set(A). ∃N:num. " +
			"            O ∈ M.topology ∧ x ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ ρ(k, y) = &0))) ∧ " +
			"    (∀x:A. ∀N:num. x ∈ ⋃M.topology ∧ (∀k:num. N ≤ k ⇒ ρ(k, x) = &0) ⇒ Σ_{k<N} ρ(k, x) = &1)",
	},
	Reading: "Near each point only the first N weights are not zero, so the sum is finite. " +
		"A chart may serve several weights. On the empty manifold the zero weights qualify.",
})}

// ChordDistanceDef — `chord_distance⟨n⟩(ρ, c, p, z)`: the squared distance between
// the images of p and z under x ↦ (ρ(k, x), ρ(k, x) · c(k)(x))_k.
var ChordDistanceDef = chordDistanceDefThm{family.Define(registry.DefEntry{
	Name:  "ChordDistanceDef",
	Key:   "prop_c1915e0fdb9fc69a",
	Const: "chord_distance",
	Type:  "num → (num → A → real) → (num → prod(set(A), A → num → real)) → A → A → real",
	Dim:   "n",
	Equations: []string{
		"∀n:num. ∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)). ∀p z:A. " +
			"    chord_distance⟨n⟩(ρ, c, p, z) = " +
			"    Σ_{k∈{k:num | ¬(ρ(k, p) = &0) ∨ ¬(ρ(k, z) = &0)}} ((ρ(k, p) - ρ(k, z)) * (ρ(k, p) - ρ(k, z)) + Σ_{i<n} (ρ(k, p) * snd(c(k))(p, i) - ρ(k, z) * snd(c(k))(z, i)) * (ρ(k, p) * snd(c(k))(p, i) - ρ(k, z) * snd(c(k))(z, i)))",
	},
	Reading: "The weights that vanish at both points contribute nothing, and under a chart " +
		"partition only finitely many do not, so the sum is finite. A chart's coordinates are " +
		"read only where its weight is not zero, inside its domain. The distance is not squared " +
		"back: it is smooth in charts, which its square root would not be at the diagonal.",
})}

// ChordMinimizerDef — `chord_minimizer(M, ρ, c, p, q, s)`: a point of the
// manifold nearest the point (1 − s)Φ(p) + sΦ(q) of the chord.
var ChordMinimizerDef = chordMinimizerDefThm{family.Define(registry.DefEntry{
	Name:  "ChordMinimizerDef",
	Key:   "prop_8c47b913abb38063",
	Const: "chord_minimizer",
	Type: "manifold_ops(A) → " +
		"(num → A → real) → " +
		"(num → prod(set(A), A → num → real)) → " +
		"A → " +
		"A → " +
		"real → " +
		"A",
	Deps: []registry.EntryLike{ChordDistanceDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p q:A. " +
			"∀s:real. " +
			"    chord_minimizer(M, ρ, c, p, q, s) = " +
			"    εz:A. " +
			"        z ∈ ⋃M.topology ∧ " +
			"        (∀w:A. " +
			"            w ∈ ⋃M.topology ⇒ " +
			"            (&1 - s) * chord_distance⟨M.dim⟩(ρ, c, p, z) + " +
			"            s * chord_distance⟨M.dim⟩(ρ, c, q, z) ≤ " +
			"            (&1 - s) * chord_distance⟨M.dim⟩(ρ, c, p, w) + s * chord_distance⟨M.dim⟩(ρ, c, q, w))",
	},
	Reading: "Completing the square, the weighted sum of the two distances is the " +
		"distance to the point of the chord up to a constant, so a minimizer is a nearest " +
		"point. It is chosen; near the diagonal it is unique and depends smoothly on (p, " +
		"q, s), with endpoints p at s = 0 and q at s = 1. No chart enters its definition.",
})}

// ChordBallDef — `chord_ball(M, ρ, c, x, r)`: the points of the manifold at chord
// distance less than r from x.
var ChordBallDef = chordBallDefThm{family.Define(registry.DefEntry{
	Name:  "ChordBallDef",
	Key:   "prop_b0057b9b4246a4ef",
	Const: "chord_ball",
	Type: "manifold_ops(A) → " +
		"(num → A → real) → " +
		"(num → prod(set(A), A → num → real)) → " +
		"A → " +
		"real → " +
		"set(A)",
	Deps: []registry.EntryLike{ChordDistanceDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x:A. " +
			"∀r:real. " +
			"    chord_ball(M, ρ, c, x, r) = {z:A | z ∈ ⋃M.topology ∧ chord_distance⟨M.dim⟩(ρ, c, x, z) < r}",
	},
	Reading: "The radius bounds the squared distance. Points off the manifold " +
		"are excluded, the distance being read on it alone; a ball of a small " +
		"enough radius lies in one chart and is convex for the chord minimizer.",
})}

// SmoothGoodCoverDef — `smooth_good_cover(M, U, 𝒮)`: open sets with union U
// whose nonempty finite intersections are connected and lie in the domain of one
// compatible chart, their image there smoothly contractible.
var SmoothGoodCoverDef = smoothGoodCoverDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothGoodCoverDef",
	Key:   "prop_c128c497e306eee8",
	Const: "smooth_good_cover",
	Type:  "manifold_ops(A) → set(A) → set(set(A)) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀U:set(A). ∀𝒮:set(set(A)). " +
			"    smooth_good_cover(M, U, 𝒮) ⇔ " +
			"    𝒮 ⊆ M.topology ∧ " +
			"    ⋃𝒮 = U ∧ " +
			"    (∀𝒱:set(set(A)). " +
			"        finite(𝒱) ∧ ¬(𝒱 = ∅) ∧ 𝒱 ⊆ 𝒮 ∧ ¬(⋂𝒱 = ∅) ⇒ " +
			"        connected_in(M.topology, ⋂𝒱) ∧ " +
			"        (∃e:prod(set(A), A → num → real). " +
			"            compatible_chart(M, e) ∧ " +
			"            ⋂𝒱 ⊆ fst(e) ∧ " +
			"            vec_smoothly_contractible⟨M.dim⟩(image(snd(e), ⋂𝒱))))",
	},
	Reading: "The textbook good cover asks each nonempty finite intersection to be " +
		"diffeomorphic to ℝⁿ; this asks only what cohomology reads: connected, and " +
		"smoothly contractible in one chart, so the Poincaré lemma holds there. A finite " +
		"set of members stands for every tuple of them, repeated or reordered. Empty " +
		"intersections and empty members are allowed; the empty family is a good cover of ∅.",
})}
