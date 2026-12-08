// homeomorphic_regions.go — transferring a complement partition and its frontiers under a homeomorphism.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/registry"
)

// HomeomorphismTransfersRegions — when a homeomorphism f of ℝⁿ splits the
// complement of the image of c into two disjoint open path-connected
// regions, each with that image as its frontier and one inside a compact
// set, the complement of c splits the same way, the bounded region among
// them. The inverse of f on ℝⁿ is a homeomorphism: continuous, open, and a
// bijection of ℝⁿ that takes the image of c back to c. So it carries the
// complement of the image of c onto the complement of c, the two regions to
// two disjoint open nonempty path-connected ones, each frontier to the
// frontier of the region it pulls back, and the compact container to a
// compact, hence bounded, set.
var HomeomorphismTransfersRegions = homeomorphismTransfersRegionsThm{family.Add(registry.ProofEntry{
	Name: "HomeomorphismTransfersRegions",
	Key:  "prop_b2093b2a16646119",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f:((num → real) → num → real). ∀c u v k:set(num → real).",
		Hypotheses: []string{
			"c ⊆ «W»",
			"homeomorphic_map(euclidean_topology(n), euclidean_topology(n), f)",
			"u ∈ euclidean_topology(n)",
			"v ∈ euclidean_topology(n)",
			"u ≠ ∅",
			"v ≠ ∅",
			"u ∩ v = ∅",
			"u ∪ v = «W» ∖ image(f, c)",
			"path_connected_in(euclidean_topology(n), u)",
			"path_connected_in(euclidean_topology(n), v)",
			"u ⊆ k",
			"compact_in(euclidean_topology(n), k)",
			"frontier(euclidean_topology(n), u) = image(f, c)",
			"frontier(euclidean_topology(n), v) = image(f, c)",
		},
		Conclusion: "∃p q:set(num → real). " +
			"    p ∈ euclidean_topology(n) ∧ " +
			"    q ∈ euclidean_topology(n) ∧ " +
			"    p ≠ ∅ ∧ " +
			"    q ≠ ∅ ∧ " +
			"    p ∩ q = ∅ ∧ " +
			"    p ∪ q = «W» ∖ c ∧ " +
			"    path_connected_in(euclidean_topology(n), p) ∧ " +
			"    path_connected_in(euclidean_topology(n), q) ∧ " +
			"    (∃r:real. ∀x:(num → real). x ∈ p ⇒ ‖x‖_n ≤ r) ∧ " +
			"    frontier(euclidean_topology(n), p) = c ∧ " +
			"    frontier(euclidean_topology(n), q) = c",
		Abbrev: Abbrev{
			{Name: "W", Text: "⋃euclidean_topology(n)"},
			{Name: "G", Text: "inverse_on(«W», f)"},
			{Name: "U", Text: "image(«G», u)"},
			{Name: "V", Text: "image(«G», v)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		f *Expr[Fun[Fun[Nat, Real], Fun[Nat, Real]]],
		c, u, v, k *Expr[Set[Fun[Nat, Real]]],
		within Fact,
		homeomorphism Fact,
		openU Fact,
		openV Fact,
		nonemptyU Fact,
		nonemptyV Fact,
		disjoint Fact,
		cover Fact,
		pathsU Fact,
		pathsV Fact,
		contained Fact,
		compactK Fact,
		frontierU Fact,
		frontierV Fact,
	) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		carrier := a.TermAs[Set[point]]("«W»")
		g := a.TermAs[Fun[point, point]]("«G»")
		laws := a.Conjuncts(
			continuous.HomeomorphismInverse.Read(homeomorphism),
			"the inverse on ℝⁿ is a homeomorphism",
			"which undoes f on ℝⁿ",
			"and f undoes it")
		inverse, undoesF := laws[0], laws[1]
		bijection := a.Conjuncts(
			a.Have(
				"the inverse is continuous and open, and a bijection of ℝⁿ",
				"continuous_map(euclidean_topology(n), euclidean_topology(n), «G») ∧ "+
					"open_map(euclidean_topology(n), euclidean_topology(n), «G») ∧ "+
					"image(«G», «W») = «W» ∧ "+
					"injective_on(«W», «G»)",
				By(inverse, continuous.HomeomorphismIffOpenBijection.At(space, space, g))),
			"the inverse is continuous",
			"and open",
			"it carries ℝⁿ onto itself",
			"one to one")
		gContinuous, gOpen, onto, injective := bijection[0], bijection[1], bijection[2], bijection[3]
		p, q := a.TermAs[Set[point]]("«U»"), a.TermAs[Set[point]]("«V»")
		a.Take(p)
		a.Take(q)
		inside := a.Have(
			"the two open regions lie in ℝⁿ",
			"u ⊆ «W» ∧ v ⊆ «W»",
			BySets(openU, openV))
		imageOfCInside := a.Have(
			"so does the image of c, f mapping ℝⁿ into itself",
			"image(f, c) ⊆ «W»",
			BySets(within, continuous.MapsInto.Read(continuous.HomeomorphismContinuous.Read(homeomorphism))))
		recovered := a.Have(
			"the inverse takes the image of c back to c",
			"image(«G», image(f, c)) = c",
			By(set_image.ImageLeftInverse.At(f, g, carrier, c), undoesF, within))
		union := a.Have(
			"the union of the pulled-back regions is the inverse's "+
				"image of ℝⁿ less the image of c, which is ℝⁿ less c",
			"«U» ∪ «V» = «W» ∖ c",
			By(
				cover,
				set_image.ImageUnion.At(g, u, v),
				set_image.ImageDiffInjOn.At(g, carrier, a.TermAs[Set[point]]("image(f, c)"), carrier),
				injective,
				set_order.SubsetRefl.At(carrier),
				imageOfCInside,
				onto,
				recovered))
		separated := a.Have(
			"the inverse, one to one on ℝⁿ, keeps the two regions apart",
			"«U» ∩ «V» = ∅",
			By(
				disjoint,
				set_image.ImageInterInjOn.At(g, u, v, carrier),
				injective,
				inside,
				set_image.ImageEqEmpty.At(g, a.TermAs[Set[point]]("u ∩ v"))))
		frontiers := a.Have(
			"the inverse carries the two frontiers, each the image "+
				"of c, to the frontiers of the pulled-back regions",
			"frontier(euclidean_topology(n), «U») = c ∧ frontier(euclidean_topology(n), «V») = c",
			By(
				frontierU,
				frontierV,
				continuous.HomeomorphismImageFrontier.Read(inverse).At(u),
				continuous.HomeomorphismImageFrontier.Read(inverse).At(v),
				EuclideanTopology.At(n),
				inside,
				recovered))
		r, containerBound := a.ObtainAs[Real](
			"the inverse image of the compact container is compact, so it has a norm bound",
			"∃r:real. ∀x:(num → real). x ∈ image(«G», k) ⇒ ‖x‖_n ≤ r",
			By(
				compactK,
				continuous.ImageCompact.Read(gContinuous).At(k),
				CompactIffClosedBounded.At(n, a.TermAs[Set[point]]("image(«G», k)"))))
		opens := a.Have(
			"the inverse is open, and the image of either nonempty region is nonempty",
			"«U» ∈ euclidean_topology(n) ∧ «V» ∈ euclidean_topology(n) ∧ «U» ≠ ∅ ∧ «V» ≠ ∅",
			By(
				openU,
				openV,
				gOpen,
				continuous.OpenMap.At(space, space, g),
				nonemptyU,
				nonemptyV,
				set_image.ImageEqEmpty.At(g, u),
				set_image.ImageEqEmpty.At(g, v)))
		paths := a.Have(
			"the continuous inverse carries both path-connected regions to path-connected regions",
			"path_connected_in(euclidean_topology(n), «U») ∧ path_connected_in(euclidean_topology(n), «V»)",
			By(
				pathsU,
				pathsV,
				path_connected.ImagePathConnected.Read(gContinuous).At(u),
				path_connected.ImagePathConnected.Read(gContinuous).At(v)))
		bounded := a.Have(
			"the first region inherits its container's norm bound",
			"∃r:real. ∀x:(num → real). x ∈ «U» ⇒ ‖x‖_n ≤ r",
			Derive(func(b *Argument) {
				b.Take(r)
				b.Show(
					"taking images preserves the inclusion in the container",
					BySets(containerBound, contained, set_image.ImageSubset.At(g, u, k)))
			}))
		a.Show(
			"the two pulled-back regions have all the required properties",
			By(opens, separated, union, paths, bounded, frontiers))
	}),
})}
