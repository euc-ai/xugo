// curve_complement_frontier.go — a Jordan curve is the frontier of each complementary component.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/circle"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveComplementComponentFrontier — an open set of the plane, closed in
// the complement of a Jordan curve, that holds a point and misses a point of
// that complement has the whole curve for its frontier. Being closed off the
// curve, it has its frontier on the curve. A curve point off the frontier
// would leave the frontier a proper closed subset of the curve, so an arc of
// the curve would hold it; the plane less that arc is path connected and
// joins the point of the set to the point outside its closure, so it meets
// the frontier, which lies in the arc.
var CurveComplementComponentFrontier = curveComplementComponentFrontierThm{family.Add(registry.ProofEntry{
	Name: "CurveComplementComponentFrontier",
	Key:  "prop_de13c8c921cac13c",
	Build: family.Theorem(Statement{
		Binders: "∀c u:set(num → real). ∀x y:(num → real).",
		Hypotheses: []string{
			"c ⊆ «plane»",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
			"u ∈ euclidean_topology(2)",
			"closed_in(subtopology(euclidean_topology(2), «plane» ∖ c), u)",
			"x ∈ u",
			"y ∈ «plane» ∖ (c ∪ u)",
		},
		Conclusion: "frontier(euclidean_topology(2), u) = c",
	},
		func(a *Argument, c, u *Expr[Set[Fun[Nat, Real]]], x, y *Arrow[Nat, Real], h Fact) {
			parts := a.Conjuncts(
				h,
				"the curve lies in the plane",
				"and is a Jordan curve",
				"u is open",
				"and closed off the curve",
				"x lies in u",
				"and y off the curve and off u")
			curveInPlane, jordan, open, closedOffCurve, xInU, yOff :=
				parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
			euclidean := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
			carrier := a.Have(
				"the points of the Euclidean plane are the 2-vectors",
				"⋃euclidean_topology(2) = «plane»",
				By(euclidean_topology.EuclideanSpace))
			frontierInCurve := a.Have(
				"u, open and closed in the plane less the curve, has its frontier on the curve",
				"frontier(euclidean_topology(2), u) ⊆ c",
				By(open, closedOffCurve, carrier, topological_space.FrontierSubsetRemoved.At(euclidean, u, c)))
			uOffCurve := a.Have(
				"u, closed in the plane less the curve, lies there",
				"u ⊆ «plane» ∖ c",
				BySets(
					a.Unfolded(closedOffCurve, topological_space.ClosedInDef),
					topological_space.SubtopologySpace.At(euclidean, a.TermAs[Set[Fun[Nat, Real]]]("«plane» ∖ c"))))
			yOutsideClosure := a.Have(
				"y, off the curve and off u, is off the closure of u: the rest of the closure is frontier",
				"y ∈ ⋃euclidean_topology(2) ∖ closure(euclidean_topology(2), u)",
				BySets(yOff, topological_space.FrontierOfOpen.At(euclidean, u), open, frontierInCurve, carrier))
			topology := a.Have(
				"the Euclidean plane is a topological space",
				"is_topology(euclidean_topology(2))",
				By(euclidean_topology.EuclideanTopology))
			uInSpace := a.Have(
				"u, an open set, lies in the space of the plane",
				"u ⊆ ⋃euclidean_topology(2)",
				BySets(open))
			frontierClosed := a.Have(
				"the frontier is closed in the plane",
				"closed_in(euclidean_topology(2), frontier(euclidean_topology(2), u))",
				By(topology, uInSpace, topological_space.FrontierClosed.At(euclidean, u)))
			frontierTrace := a.Have(
				"the frontier, lying on the curve, is its own trace there",
				"frontier(euclidean_topology(2), u) = frontier(euclidean_topology(2), u) ∩ c",
				BySets(frontierInCurve))
			frontierClosedInCurve := a.Have(
				"so the frontier is closed in the curve",
				"closed_in(subtopology(euclidean_topology(2), c), frontier(euclidean_topology(2), u))",
				By(frontierClosed, frontierTrace, topological_space.ClosedInSubtopology))
			onFrontier := a.Have(
				"every point of the curve lies on the frontier",
				"∀z:(num → real). z ∈ c ⇒ z ∈ frontier(euclidean_topology(2), u)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("z")
					zInCurve := b.Assume()
					zOffFrontier := b.SupposeNot()
					proper := b.Have(
						"z leaves the frontier a proper subset of the curve",
						"frontier(euclidean_topology(2), u) ≠ c",
						BySets(zInCurve, zOffFrontier))
					_, arc := b.ObtainAs[Set[Fun[Nat, Real]]](
						"a proper closed subset of a Jordan curve lies in an arc of it",
						"∃j:set(num → real). "+
							"    frontier(euclidean_topology(2), u) ⊆ j ∧ "+
							"    j ⊆ c ∧ "+
							"    homeomorphic(«I», subtopology(euclidean_topology(2), j))",
						By(proper, frontierClosedInCurve, curveInPlane, jordan, circle.CurveProperClosedSubsetArc))
					arcParts := b.Conjuncts(
						arc,
						"the arc holds the frontier",
						"and lies on the curve",
						"and is an arc")
					frontierInArc, arcInCurve, isArc := arcParts[0], arcParts[1], arcParts[2]
					complement := b.TermAs[Set[Fun[Nat, Real]]]("«plane» ∖ j")
					arcInPlane := b.Have(
						"the arc lies in the plane",
						"j ⊆ «plane»",
						BySets(arcInCurve, curveInPlane))
					pathConnected := b.Have(
						"the plane less the arc is path connected",
						"path_connected_in(euclidean_topology(2), «plane» ∖ j)",
						By(arcInPlane, isArc, ArcComplementPathConnected))
					xOffArc := b.Have(
						"x, in u and so off the curve, is off the arc",
						"x ∈ «plane» ∖ j",
						BySets(xInU, uOffCurve, arcInCurve))
					yOffArc := b.Have(
						"y, off the curve, is off the arc",
						"y ∈ «plane» ∖ j",
						BySets(yOff, arcInCurve))
					crosses := b.Have(
						"the plane less the arc, joining x in u to y off its closure, meets the frontier",
						"(«plane» ∖ j) ∩ frontier(euclidean_topology(2), u) ≠ ∅",
						By(
							topology,
							open,
							pathConnected,
							path_connected.PathConnectedConnected,
							xOffArc,
							xInU,
							yOffArc,
							yOutsideClosure,
							connected.ConnectedCrossesFrontier.At(euclidean, u, complement, x, y)))
					b.Show(
						"while the frontier lies in the arc",
						BySets(crosses, frontierInArc))
				}))
			a.Show(
				"the frontier lies on the curve and holds every point of it",
				BySets(frontierInCurve, onFrontier))
		}),
})}
