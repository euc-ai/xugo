// conetap_width_segment_points.go — points on segments between points of a finite set add no width.

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneWidthSegmentPoints — adding to a finite nonempty set S of sites a finite set T of points,
// each on a segment between two points of S, leaves the width unchanged: in every direction the
// projection of a point of T is a mixture of the projections of two points of S, so at most the
// support of S, and the support of S with T is that of S; the width reads the support alone.
var PlaneWidthSegmentPoints = planeWidthSegmentPointsThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidthSegmentPoints",
	Key:  "prop_4df49e6bec4c750e",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"finite(T)",
			"∀v:(num → real). " +
				"    v ∈ T ⇒ " +
				"    ∃u w:(num → real). ∃t:real. " +
				"        u ∈ S ∧ w ∈ S ∧ &0 ≤ t ∧ t ≤ &1 ∧ (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k))",
		},
		Conclusion: "plane_width(S ∪ T) = plane_width(S)",
	}, func(a *Argument, S, T *Expr[Set[Fun[Nat, Real]]], finiteS, nonempty, finiteT, between Fact) {
		union := a.TermAs[Set[Fun[Nat, Real]]]("S ∪ T")
		finiteUnion := a.Have(
			"S with T is finite",
			"finite(S ∪ T)",
			By(finiteS, finiteT, finite_set.FiniteUnion.At(S, T)))
		holds := a.Have(
			"S with T is not empty and holds S",
			"S ∪ T ≠ ∅ ∧ S ⊆ S ∪ T",
			BySets(nonempty))
		supports := a.Have(
			"in every direction S with T has the support of S",
			"∀x:(num → real). plane_support(S ∪ T, x) = plane_support(S, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				below := b.Have(
					"every point of S with T projects below the support of S",
					"∀v:(num → real). v ∈ S ∪ T ⇒ ⟪v, x⟫_2 ≤ plane_support(S, x)",
					Derive(func(c *Argument) {
						v := c.FixAs[Fun[Nat, Real]]("v")
						inUnion := c.Assume()
						c.Cases(c.Term("v ∈ S"))
						c.When(
							"a point of S projects below the support of S",
							func(d *Argument, inS Fact) {
								d.Show(
									"the support bounds the projections of the points of S",
									By(finiteS, inS, finite_polyhedra.PointBelowSupport.At(S, v, x)))
							})
						c.Otherwise(
							"a point of T lies between two points of S",
							func(d *Argument, outside Fact) {
								inT := d.Have(
									"v lies in T",
									"v ∈ T",
									BySets(outside, inUnion))
								u, w, _, segment := d.Unpack3As[Fun[Nat, Real], Fun[Nat, Real], Real](
									GroupPremises(inT, between.At(v)), "u", "w", "t")
								ends := d.Conjuncts(
									segment,
									"the segment starts at a point u of S",
									"it ends at a point w of S",
									"v lies past its start",
									"and before its end",
									"at the share t of the way, coordinate by coordinate")
								d.Show(
									"the projection of v is the mixture of those of u and w, each below the support",
									ByArith(
										finiteS,
										ends[0],
										ends[1],
										ends[2],
										ends[3],
										ends[4].At(d.TermAs[Nat]("0")),
										ends[4].At(d.TermAs[Nat]("1")),
										finite_polyhedra.PointBelowSupport.At(S, u, x),
										finite_polyhedra.PointBelowSupport.At(S, w, x),
										finite_polyhedra.PlaneDotCoordinates.At(v, x),
										finite_polyhedra.PlaneDotCoordinates.At(u, x),
										finite_polyhedra.PlaneDotCoordinates.At(w, x)))
							})
					}))
				b.Show(
					"so the support of S bounds that of S with T, which holds S",
					ByArith(
						finiteUnion,
						nonempty,
						below,
						holds,
						finite_polyhedra.SupportLeastBound.At(union, x, b.TermAs[Real]("plane_support(S, x)")),
						At(PlaneSupportMono, S, union, x)))
			}))
		a.Show(
			"the width reads the support alone",
			By(supports, PlaneWidthDef))
	}),
})}
