package finite_polyhedra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteProjection = finiteProjectionThm{family.Add(registry.ProofEntry{
	Name: "FiniteProjection",
	Key:  "prop_dfd43ac57f41426e",
	Reading: "Eliminating coordinates from finite weak affine inequalities " +
		"gives an equivalent projected system with nonnegative row certificates and " +
		"feasible back-substitution. Rational matrices allow rational multipliers.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀m n k:num. ∀A:(num → num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"k ≤ n",
		},
		Conclusion: "∃C:set(num → real). " +
			"    finite(C) ∧ " +
			"    (∀w:(num → real). " +
			"        w ∈ C ⇒ " +
			"        (∀i:num. " +
			"            i < m ⇒ " +
			"            &0 ≤ w(i) ∧ rational(w(i)) ∨ " +
			"            (¬(∀i j:num. i < m ∧ j < n ⇒ rational(A(i, j))) ∧ &0 ≤ w(i))) ∧ " +
			"        (∀j:num. k ≤ j ∧ j < n ⇒ Σ_{i<m} w(i) * A(i, j) = &0)) ∧ " +
			"    (∀x:(num → real). " +
			"        (∀w:(num → real). w ∈ C ⇒ Σ_{i<m} w(i) * (Σ_{j<k} A(i, j) * x(j) - b(i)) ≤ &0) ⇔ " +
			"        ∃y:(num → real). " +
			"            (∀j:num. j < k ⇒ y(j) = x(j)) ∧ (∀i:num. i < m ⇒ Σ_{j<n} A(i, j) * y(j) ≤ b(i)))",
	},
		"G22 · §7 · Pressure/Bose/TapPL. Separate upper bounds, lower bounds and unaffected rows at each "+
			"step. Pair every upper bound with every lower bound. Back-substitute any admissible value on a "+
			"one-sided interval or zero if unconstrained. Track multipliers and represent equalities in both "+
			"directions. Infeasibility yields a nonnegative combination witnessing 0 ≥ 1 after normalization."),
})}

var PolygonPresentation = polygonPresentationThm{family.Add(registry.ProofEntry{
	Name: "PolygonPresentation",
	Key:  "prop_5cf466c63579ade9",
	Reading: "Finite nonempty planar hulls have finite closed half-space descriptions. Every bounded " +
		"nonempty intersection of finitely many closed half-spaces has a finite vertex description.",
	Deps: []registry.EntryLike{
		FiniteProjection,
		convex.Combination,
		convex_topology.NearestPointVariational,
	},
	Build: family.Card(Statement{
		Binders: "∀S T:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"finite(T)",
		},
		Conclusion: "(∃A:set(num → real). finite(A) ∧ plane_hull(S) = plane_cuts(A)) ∧ " +
			"(plane_cuts(T) ≠ ∅ ∧ (∃b:real. ∀x:(num → real). x ∈ plane_cuts(T) ⇒ ‖x‖_2 ≤ b) ⇒ " +
			"    ∃B:set(num → real). " +
			"        finite(B) ∧ " +
			"        B ≠ ∅ ∧ " +
			"        B ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        plane_cuts(T) = plane_hull(B))",
	},
		"G23 · §6 · Read/FiniteRead. Eliminate barycentric coordinates in the forward direction. "+
			"For the converse enumerate feasible intersections of two independent active constraints. "+
			"At smaller rank move both ways in a common null direction until the rank rises. At most "+
			"two steps yield the convex combination, including point and segment cases."),
})}

var PolygonSupport = polygonSupportThm{family.Add(registry.ProofEntry{
	Name: "PolygonSupport",
	Key:  "prop_6fafe05e17ca752c",
	Reading: "For two intersecting convex polygons the infimal convolution of their support " +
		"functions equals the support of their intersection and is bounded by their pointwise minimum.",
	Deps: []registry.EntryLike{
		FiniteProjection,
		PolygonPresentation,
		convex_topology.NearestPointVariational,
	},
	Build: family.Card(Statement{
		Binders: "∀S T:set(num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {δ:num → real | vec⟨2⟩(real_of_num(0), δ)}",
			"finite(T)",
			"T ≠ ∅",
			"T ⊆ {δ:num → real | vec⟨2⟩(real_of_num(0), δ)}",
			"plane_hull(S) ∩ plane_hull(T) ≠ ∅",
			"vec⟨2⟩(real_of_num(0), x)",
		},
		Conclusion: "plane_convolution(plane_support(S), plane_support(T), x) = " +
			"plane_support(plane_hull(S) ∩ plane_hull(T), x) ∧ " +
			"plane_support(plane_hull(S) ∩ plane_hull(T), x) ≤ min(plane_support(S, x), plane_support(T, x))",
	},
		"G10 · §6 · Read/FiniteRead. At a maximizing point of the intersection, split "+
			"the target normal between the two normal cones. Otherwise separate the closed "+
			"finitely generated cone by a nearest point and move in the separating "+
			"direction to increase the objective. Use paired half-spaces for points and "+
			"segments, G23 to change presentations and G22 to prove the required closedness."),
})}
