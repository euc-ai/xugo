package bose_pressure

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

var RadialBound = radialBoundThm{family.Add(registry.ProofEntry{
	Name: "RadialBound",
	Key:  "prop_44525fc5947fa007",
	Reading: "Scaled Bose integrals of nonnegative profiles supported " +
		"on an annulus increase to the radial integral. A unit projection " +
		"has tail mass at most the reciprocal of the positive threshold.",
	Deps: []registry.EntryLike{
		tensor_mean_width.PlaneWidth,
		bose_measure.BoseMeasure,
		polar_coordinates.PlanePolar,
	},
	Build: family.Card(Statement{
		Binders: "∀f:((num → real) → real). ∀s t a:real. ∀u:(num → real).",
		Hypotheses: []string{
			"vec⟨2⟩(real_of_num(0), u)",
			"‖u‖_2 = &1",
			"&0 < a",
			"&0 < s",
			"s ≤ t",
			"continuous_map(euclidean_topology(2), real_topology, f)",
			"∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ⇒ &0 ≤ f(x)",
			"∃r R:real. " +
				"    &0 < r ∧ (∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ∧ (‖x‖_2 ≤ r ∨ R ≤ ‖x‖_2) ⇒ f(x) = &0)",
		},
		Conclusion: "scaled_bose(s, f) ≤ scaled_bose(t, f) ∧ " +
			"scaled_bose(t, f) ≤ radial_cost(f) ∧ " +
			"real_limit_at_pos_infinity(λb:real. scaled_bose(b, f), radial_cost(f)) ∧ " +
			"scaled_bose(t, " +
			"    λx:(num → real). " +
			"        COND(a ≤ dot⟨2⟩(real_add, real_mul, u, x), real_of_num(1), real_of_num(0))) ≤ " +
			"&1 / a",
	},
		"Compute the density in polar coordinates. Compare it monotonically with the radial "+
			"density and integrate along a projection. Distinguish the origin from positive thresholds."),
})}
