// ray_width_monotone.go — the width of a finite set of the plane does not shrink when points are
// added to it.

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneWidthMonotone — a nonempty part S of a finite set T has width at most that of T: in each
// direction the support of S is at most that of T (PlaneSupportMono); each support integrates over a
// turn to twice its width, and integrating keeps the inequality.
var PlaneWidthMonotone = planeWidthMonotoneThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidthMonotone",
	Key:  "prop_50271349a2c51dc8",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(num → real).",
		Hypotheses: []string{
			"finite(T)",
			"S ⊆ T",
			"S ≠ ∅",
		},
		Conclusion: "plane_width(S) ≤ plane_width(T)",
	}, func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], finiteT, inside, nonempty Fact) {
		finiteS := a.Have(
			"S is finite, lying in T",
			"finite(S)",
			By(finiteT, inside, finite_set.FiniteSubset.At(S, T)))
		occupied := a.Have(
			"T is not empty, holding S",
			"T ≠ ∅",
			BySets(inside, nonempty))
		below := a.Have(
			"direction by direction the support of S is at most that of T",
			"∀θ:real. plane_support(S, polar_direction(θ)) ≤ plane_support(T, polar_direction(θ))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("θ")
				b.Show(
					"the support of a part is at most the whole's",
					By(
						finiteT,
						nonempty,
						inside,
						At(PlaneSupportMono, S, T, b.TermAs[Fun[Nat, Real]]("polar_direction(θ)"))))
			}))
		a.Show(
			"each support integrates over a turn to twice its width, and integrating keeps the inequality",
			ByArith(
				finiteS,
				nonempty,
				finiteT,
				occupied,
				below,
				At(PlaneSupportIntegral, S),
				At(PlaneSupportIntegral, T),
				real_integral.HasIntegralLessEq.At(
					a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(S, polar_direction(θ))"),
					a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(T, polar_direction(θ))"),
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("&2 * π"),
					a.TermAs[Real]("&2 * plane_width(S)"),
					a.TermAs[Real]("&2 * plane_width(T)"))))
	}),
})}
