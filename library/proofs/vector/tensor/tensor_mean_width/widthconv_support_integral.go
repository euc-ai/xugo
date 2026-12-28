// widthconv_support_integral.go — the support function of a finite set,
// read along the circle of directions, integrates over a turn to twice the
// width of the set.

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneSupportIntegral — the support of a finite nonempty set along the circle of directions has
// an integral over a full turn, and that integral is twice the width of the set: the support is
// continuous along the circle, so it is integrable over [0, 2π], and the width is by definition
// half of its integral there.
var PlaneSupportIntegral = planeSupportIntegralThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportIntegral",
	Key:  "prop_ac8ac213cdf198ac",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "real_has_integral(λθ:real. plane_support(S, polar_direction(θ)), " +
			"    &0, " +
			"    &2 * π, " +
			"    &2 * plane_width(S))",
	}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], finite, inhabited Fact) {
		support := a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(S, polar_direction(θ))")
		turn := a.TermAs[Set[Real]]("⟦&0, &2 * π⟧")
		a.Show(
			"the support is continuous along the circle, so it has its "+
				"integral over a turn, and the width is half that integral",
			ByArith(
				finite,
				inhabited,
				At(PlaneSupportContinuous, S),
				set_order.SubsetUniv.At(turn),
				real_continuous.ContinuousOnSubset.At(support, a.TermAs[Set[Real]]("𝕌"), turn),
				real_integral.ContinuousHasIntegral.At(support, a.TermAs[Real]("&0"), a.TermAs[Real]("&2 * π")),
				real_trigonometry.PiBounds,
				PlaneWidthDef.At(S),
				HalfArcDef.At(a.TermAs[Fun[Fun[Nat, Real], Real]]("plane_support(S)"))))
	}),
})}
