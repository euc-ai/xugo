// jordan_curve.go — the Jordan curve theorem: orient, find the barrier, partition, carry back.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/circle"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalizeCurveArcs — a homeomorphism f of the plane puts a farthest pair a, e
// of a Jordan curve at the vertical sides x = l and x = r of a rectangle
// [l, r] × [b, t], at one height h strictly between b and t, the rest of the
// image strictly between those heights and off the vertical sides, and the
// image splits at a and e into two arcs A and B. The curve is compact and
// holds two points (circle.CurveCompactTwoPoints), which orients it
// (euclidean_topology.CompactPlaneRectangleOrientation); f carries the curve
// onto a curve, which circle.CurveTwoArcs splits at the two contacts.
var NormalizeCurveArcs = normalizeCurveArcsThm{family.Add(registry.ProofEntry{
	Name: "NormalizeCurveArcs",
	Key:  "prop_57e0a32095f7627f",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(num → real).",
		Hypotheses: []string{
			"c ⊆ vec_plane",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
		},
		Conclusion: "∃f:((num → real) → num → real). ∃l r b t:real. " +
			"    homeomorphic_map(euclidean_topology(2), euclidean_topology(2), f) ∧ " +
			"    homeomorphic(euclidean_sphere_topology(1), " +
			"        subtopology(euclidean_topology(2), image(f, c))) ∧ " +
			"    image(f, c) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
			"    l < r ∧ " +
			"    (∃h:real. ∃a e:(num → real). ∃A B:set(num → real). " +
			"        b < h ∧ " +
			"        h < t ∧ " +
			"        (∀x:(num → real). " +
			"            x ∈ image(f, c) ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)) ∧ " +
			"        a ∈ image(f, c) ∧ " +
			"        e ∈ image(f, c) ∧ " +
			"        a(0) = l ∧ " +
			"        e(0) = r ∧ " +
			"        a(1) = h ∧ " +
			"        e(1) = h ∧ " +
			"        A ∪ B = image(f, c) ∧ " +
			"        A ∩ B = {a, e} ∧ " +
			"        homeomorphic(«I», subtopology(euclidean_topology(2), A)) ∧ " +
			"        homeomorphic(«I», subtopology(euclidean_topology(2), B)) ∧ " +
			"        path_connected_in(euclidean_topology(2), A ∖ {a, e}) ∧ " +
			"        path_connected_in(euclidean_topology(2), B ∖ {a, e}))",
	},
		func(arg *Argument, c *Expr[Set[Fun[Nat, Real]]], inPlane, jordan Fact) {
			type point = Fun[Nat, Real]
			curve := arg.Conjuncts(
				GroupPremises(inPlane, jordan, circle.CurveCompactTwoPoints.At(c)),
				"the curve is compact",
				"it holds two distinct points")
			f, a, e, l, r, oriented := arg.Unpack5As[Fun2[point, Nat, Real], point, point, Real, Real](
				GroupPremises(curve[0], curve[1], euclidean_topology.CompactPlaneRectangleOrientation.At(c)),
				"f", "a", "e", "l", "r")
			contacts := arg.Conjuncts(
				oriented,
				"f is a homeomorphism of the plane",
				"a lies on the image",
				"e lies on the image",
				"a lies on the left side x = l",
				"e lies on the right side x = r",
				"the left side lies left of the right one",
				"the image lies between the vertical sides and meets them at a and e alone",
				"a and e lie at one height, strictly between two heights that bound the image")
			homeomorphism, across := contacts[0], contacts[6]
			h, b, t, level := arg.Unpack3As[Real, Real, Real](contacts[7], "h", "b", "t")
			heights := arg.Conjuncts(
				level,
				"a lies at height h",
				"e lies at height h",
				"h lies above b",
				"h lies below t",
				"the image lies strictly between the heights b and t")
			between := heights[4]
			image := arg.TermAs[Set[point]]("image(f, c)")
			restricted := arg.Have(
				"f restricts to a homeomorphism of the curve onto its image",
				"homeomorphic(subtopology(euclidean_topology(2), c), "+
					"    subtopology(euclidean_topology(2), image(f, c)))",
				Simp(Fwd(continuous.HomeomorphicDef)),
				Witness(f),
				By(inPlane, EuclideanPlanePoints, continuous.HomeomorphismSubtopologies.Read(homeomorphism).At(c)))
			jordanImage := arg.Have(
				"so the image is a Jordan curve",
				"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), image(f, c)))",
				By(jordan, restricted, continuous.HomeomorphicTrans))
			imageInPlane := arg.Have(
				"f maps the plane into itself, so the image lies in the plane",
				"image(f, c) ⊆ vec_plane",
				BySets(
					inPlane,
					continuous.MapsInto.Read(continuous.HomeomorphismContinuous.Read(homeomorphism)),
					EuclideanPlanePoints))
			inBox := arg.Have(
				"the image lies in the rectangle [l, r] × [b, t]",
				"image(f, c) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(d *Argument) {
					x := d.FixAs[point]("x")
					onImage := d.Assume()
					inPlane := d.Have(
						"x lies in the plane",
						"x ∈ vec_plane",
						BySets(onImage, imageInPlane))
					d.Show(
						"and its coordinates lie in ⟦l, r⟧ and ⟦b, t⟧",
						ByArith(across.At(x), between.At(x), inPlane, onImage))
				}))
			sides := arg.Have(
				"the image meets the vertical sides at height h only",
				"∀x:(num → real). x ∈ image(f, c) ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
				Derive(func(d *Argument) {
					x := d.FixAs[point]("x")
					onImage := d.Assume()
					d.Show(
						"a point of the image on a vertical side is a or e",
						By(Normalized, across.At(x), between.At(x), onImage, heights[0], heights[1]))
				}))
			apart := arg.Have(
				"a and e differ, their first coordinates l and r differing",
				"a ≠ e",
				Derive(func(d *Argument) {
					same := d.SupposeNot()
					firsts := d.Have(
						"equal points have equal first coordinates",
						"a(0) = e(0)",
						By(Normalized, same))
					d.Show(
						"against l < r",
						ByArith(firsts, contacts[3], contacts[4], contacts[5]))
				}))
			A, B, arcs := arg.Unpack2As[Set[point], Set[point]](
				GroupPremises(
					imageInPlane,
					jordanImage,
					contacts[1],
					contacts[2],
					apart,
					circle.CurveTwoArcs.At(image, a, e)))
			split := arg.Have(
				"the height h, the contacts a and e and the arcs of circle.CurveTwoArcs",
				"∃h:real. ∃a e:(num → real). ∃A B:set(num → real). "+
					"    b < h ∧ "+
					"    h < t ∧ "+
					"    (∀x:(num → real). "+
					"        x ∈ image(f, c) ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)) ∧ "+
					"    a ∈ image(f, c) ∧ "+
					"    e ∈ image(f, c) ∧ "+
					"    a(0) = l ∧ "+
					"    e(0) = r ∧ "+
					"    a(1) = h ∧ "+
					"    e(1) = h ∧ "+
					"    A ∪ B = image(f, c) ∧ "+
					"    A ∩ B = {a, e} ∧ "+
					"    homeomorphic(«I», subtopology(euclidean_topology(2), A)) ∧ "+
					"    homeomorphic(«I», subtopology(euclidean_topology(2), B)) ∧ "+
					"    path_connected_in(euclidean_topology(2), A ∖ {a, e}) ∧ "+
					"    path_connected_in(euclidean_topology(2), B ∖ {a, e})",
				Witness(h),
				Witness(a),
				Witness(e),
				Witness(A),
				Witness(B),
				By(
					heights[2],
					heights[3],
					sides,
					contacts[1],
					contacts[2],
					contacts[3],
					contacts[4],
					heights[0],
					heights[1],
					arcs))
			arg.Take(f)
			arg.Take(l)
			arg.Take(r)
			arg.Take(b)
			arg.Take(t)
			arg.Show(
				"f and the rectangle [l, r] × [b, t], with the contacts and the arcs",
				By(homeomorphism, jordanImage, inBox, contacts[5], split))
		}),
})}

// JordanComplementPartition — a closed path-connected barrier P joining the
// horizontal sides of a rectangle, within a Jordan curve C and the path
// components U of z and V of w of its complement, where U lies in the rectangle
// and V holds its exterior, leaves no third component: a third one would lie
// inside the rectangle and, the curve being the frontier of every component,
// have the side contacts a and e in its closure, so the barrier would have to
// meet it (ClosedBarrierMeetsRegion). Both components then have the curve for
// their frontier (CurveComplementComponentFrontier).
var JordanComplementPartition = jordanComplementPartitionThm{family.Add(registry.ProofEntry{
	Name: "JordanComplementPartition",
	Key:  "prop_bf8f9ae7214909d2",
	Build: family.Theorem(Statement{
		Binders: "∀l r b t:real. ∀C:set(num → real). ∀a e z w n s:(num → real). ∀P:set(num → real).",
		Hypotheses: []string{
			"C ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), C))",
			"a ∈ C",
			"e ∈ C",
			"a(0) = l",
			"e(0) = r",
			"z ∈ «D»",
			"w ∈ vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"«U» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ⊆ «V»",
			"closed_in(euclidean_topology(2), P)",
			"path_connected_in(euclidean_topology(2), P)",
			"P ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"P ⊆ C ∪ «U» ∪ «V»",
			"a ∉ P",
			"e ∉ P",
			"n ∈ P",
			"s ∈ P",
			"n(1) = t",
			"s(1) = b",
		},
		Conclusion: "«U» ∈ euclidean_topology(2) ∧ " +
			"«V» ∈ euclidean_topology(2) ∧ " +
			"«U» ≠ ∅ ∧ " +
			"«V» ≠ ∅ ∧ " +
			"«U» ∩ «V» = ∅ ∧ " +
			"«U» ∪ «V» = «D» ∧ " +
			"path_connected_in(euclidean_topology(2), «U») ∧ " +
			"path_connected_in(euclidean_topology(2), «V») ∧ " +
			"frontier(euclidean_topology(2), «U») = C ∧ " +
			"frontier(euclidean_topology(2), «V») = C",
		Abbrev: Abbrev{
			{Name: "D", Text: "vec_plane ∖ C"},
			{Name: "S", Text: "subtopology(euclidean_topology(2), «D»)"},
			{Name: "component", Text: "λq:(num → real). path_component(«S», q)"},
			{Name: "U", Text: "«component»(z)"},
			{Name: "V", Text: "«component»(w)"},
		},
	},
		func(
			arg *Argument,
			l, r, b, t *Expr[Real],
			C *Expr[Set[Fun[Nat, Real]]],
			a, e, z, w, n, s *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Real]]],
			h Fact,
		) {
			type point = Fun[Nat, Real]
			premises := arg.Conjuncts(
				h,
				"the curve lies in the rectangle",
				"it is a Jordan curve",
				"a lies on it",
				"e lies on it",
				"a lies on the left side",
				"e lies on the right side",
				"z lies off the curve",
				"w lies outside the rectangle",
				"the component U of z lies in the rectangle",
				"the component V of w holds the exterior of the rectangle",
				"P is closed",
				"P is path connected",
				"P lies in the rectangle",
				"P lies on the curve, in U or in V",
				"a is off P",
				"e is off P",
				"n lies on P",
				"s lies on P",
				"n lies on the top side",
				"s lies on the bottom side")
			two := arg.TermAs[Nat]("2")
			plane := arg.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			D := arg.TermAs[Set[point]]("«D»")
			subspace := arg.TermAs[Set[Set[point]]]("«S»")
			curveInPlane := arg.Have(
				"the curve lies in the plane",
				"C ⊆ vec_plane",
				BySets(premises[0]))
			curveClosed := arg.Have(
				"the curve, compact, is closed",
				"closed_in(euclidean_topology(2), C)",
				By(
					curveInPlane,
					premises[1],
					circle.CurveCompactTwoPoints.At(C),
					euclidean_topology.CompactIffClosedBounded.At(two, C)))
			complementOpen := arg.Have(
				"so the plane less the curve is open",
				"«D» ∈ euclidean_topology(2)",
				By(curveClosed, topological_space.ClosedInDef.At(plane, C), EuclideanPlanePoints))
			wOffCurve := arg.Have(
				"w, outside the rectangle, is off the curve",
				"w ∈ «D»",
				BySets(premises[0], premises[7]))
			inner := arg.Conjuncts(
				GroupPremises(
					complementOpen, premises[6], At(euclidean_topology.OpenSubspacePathComponent, two, D, z)),
				"U is open",
				"U is closed in the complement",
				"U is path connected",
				"U lies off the curve",
				"z lies in U")
			outer := arg.Conjuncts(
				GroupPremises(
					complementOpen, wOffCurve, At(euclidean_topology.OpenSubspacePathComponent, two, D, w)),
				"V is open",
				"V is closed in the complement",
				"V is path connected",
				"V lies off the curve",
				"w lies in V")
			wOutsideU := arg.Have(
				"w, outside the rectangle, is outside U",
				"w ∉ «U»",
				BySets(premises[7], premises[8]))
			disjoint := arg.Have(
				"U and V are distinct path components, so disjoint",
				"«U» ∩ «V» = ∅",
				By(outer[4], wOutsideU, path_connected.PathComponentDisjoint.At(subspace, z, w)))
			wOutside := arg.Have(
				"w lies off the curve and outside U",
				"w ∈ vec_plane ∖ (C ∪ «U»)",
				BySets(wOffCurve, wOutsideU))
			zOutside := arg.Have(
				"z lies off the curve and outside V",
				"z ∈ vec_plane ∖ (C ∪ «V»)",
				BySets(premises[6], inner[4], disjoint))
			innerFrontier := arg.Have(
				"U has the whole curve for its frontier",
				"frontier(euclidean_topology(2), «U») = C",
				By(
					curveInPlane,
					premises[1],
					inner[0],
					inner[1],
					inner[4],
					wOutside,
					CurveComplementComponentFrontier))
			outerFrontier := arg.Have(
				"V has the whole curve for its frontier",
				"frontier(euclidean_topology(2), «V») = C",
				By(
					curveInPlane,
					premises[1],
					outer[0],
					outer[1],
					outer[4],
					zOutside,
					CurveComplementComponentFrontier))
			noThirdComponent := arg.Have(
				"a third complementary component cannot exist",
				"∀x:(num → real). x ∈ «D» ∧ x ∉ «U» ∧ x ∉ «V» ⇒ ⊥",
				Derive(func(c *Argument) {
					x := c.FixAs[point]("x")
					omitted := c.Conjuncts(
						c.Assume(),
						"x lies off the curve",
						"x is outside U",
						"x is outside V")
					third := c.Conjuncts(
						GroupPremises(
							complementOpen, omitted[0], At(euclidean_topology.OpenSubspacePathComponent, two, D, x)),
						"the component of x is open",
						"it is closed in the complement",
						"it is path connected",
						"it lies off the curve",
						"x lies in it")
					missesU := c.Have(
						"the component of x is not U, so it is disjoint from U",
						"«component»(x) ∩ «U» = ∅",
						By(omitted[1], third[4], path_connected.PathComponentDisjoint.At(subspace, x, z)))
					missesV := c.Have(
						"nor V, so it is disjoint from V",
						"«component»(x) ∩ «V» = ∅",
						By(omitted[2], third[4], path_connected.PathComponentDisjoint.At(subspace, x, w)))
					inRectangle := c.Have(
						"missing V, which holds the exterior, it lies in the rectangle",
						"«component»(x) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(d *Argument) {
							y := d.FixAs[point]("y")
							inComponent := d.Assume()
							inPlane := d.Have(
								"a point y of the component lies in the plane",
								"y ∈ vec_plane",
								BySets(third[3], inComponent))
							outsideV := d.Have(
								"and outside V",
								"y ∉ «V»",
								BySets(missesV, inComponent))
							d.Show(
								"so y is not in the exterior, which V holds",
								By(
									premises[9],
									inPlane,
									outsideV,
									set_basic.SubsetDef.At(
										d.TermAs[Set[point]]("vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧)"),
										d.TermAs[Set[point]]("«V»")),
									set_basic.InDiff.At(
										d.TermAs[Set[point]]("vec_plane"),
										d.TermAs[Set[point]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧)"),
										y)))
						}))
					zOutside := c.Have(
						"z lies off the curve and outside the component of x",
						"z ∈ vec_plane ∖ (C ∪ «component»(x))",
						BySets(premises[6], inner[4], missesU))
					frontier := c.Have(
						"the component of x has the whole curve for its frontier",
						"frontier(euclidean_topology(2), «component»(x)) = C",
						By(
							curveInPlane,
							premises[1],
							third[0],
							third[1],
							third[4],
							zOutside,
							CurveComplementComponentFrontier))
					component := c.TermAs[Set[point]]("«component»(x)")
					contacts := c.Have(
						"so the side contacts lie in its closure, the "+
							"frontier of an open set being its closure less itself",
						"a ∈ closure(euclidean_topology(2), «component»(x)) ∧ "+
							"e ∈ closure(euclidean_topology(2), «component»(x))",
						BySets(
							premises[2],
							premises[3],
							frontier,
							third[0],
							topological_space.FrontierOfOpen.At(plane, component)))
					inBox := c.Have(
						"the side contacts lie in the rectangle",
						"a ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ e ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(premises[0], premises[2], premises[3]))
					joins := c.Have(
						"the barrier joins the horizontal sides",
						"∃p q:(num → real). p ∈ P ∧ q ∈ P ∧ p(1) = b ∧ q(1) = t",
						By(premises[17], premises[16], premises[19], premises[18]))
					meets := c.Have(
						"the barrier, missing a and e, meets the component",
						"«component»(x) ∩ P ≠ ∅",
						By(
							inRectangle,
							premises[12],
							premises[10],
							third[2],
							premises[11],
							contacts,
							inBox,
							premises[14],
							premises[15],
							premises[4],
							premises[5],
							joins,
							ClosedBarrierMeetsRegion))
					c.Show(
						"yet the barrier lies on the curve, in U or in V, all of which the component misses",
						BySets(meets, missesU, missesV, third[3], premises[13]))
				}))
			nonempty := arg.Have(
				"U and V hold z and w",
				"«U» ≠ ∅ ∧ «V» ≠ ∅",
				BySets(inner[4], outer[4]))
			cover := arg.Have(
				"U and V exhaust the complement",
				"«U» ∪ «V» = «D»",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(d *Argument) {
					d.FixAs[point]("y")
					d.Show(
						"a point lies in U or in V exactly when it lies in the complement, no third component existing",
						By(noThirdComponent, inner[3], outer[3], set_basic.InUnion, set_basic.SubsetDef))
				}))
			arg.Show(
				"U and V, nonempty, disjoint and covering the complement, with the curve as frontier",
				By(inner[0], outer[0], nonempty, disjoint, cover, inner[2], outer[2], innerFrontier, outerFrontier))
		}),
})}

// JordanCurve — the Jordan curve theorem: the complement of a simple closed
// curve in the plane is the union of two disjoint nonempty open
// path-connected sets, one of them bounded, each having the curve for its
// frontier. A homeomorphism of the plane orients the curve in a rectangle and
// splits its image into two arcs (NormalizeCurveArcs); the arcs trap one
// component of the complement of the image in the rectangle and carry a
// barrier across it (OrientedCurveBarrier); the barrier leaves no third
// component (JordanComplementPartition); and the homeomorphism carries the two
// components back (euclidean_topology.HomeomorphismTransfersRegions).
var JordanCurve = jordanCurveThm{family.Add(registry.ProofEntry{
	Name: "JordanCurve",
	Key:  "prop_d45445a97377099e",
	Reading: "c ⊆ ℝ² makes the subspace's points c; the homeomorphism with S¹ is " +
		"load-bearing. u is the inner region, which meets the boundedness clause; u " +
		"and v being open, each frontier is its closure less itself, which is c.",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(num → real).",
		Hypotheses: []string{
			"c ⊆ vec_plane",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
		},
		Conclusion: "∃u v:set(num → real). " +
			"    u ∈ euclidean_topology(2) ∧ " +
			"    v ∈ euclidean_topology(2) ∧ " +
			"    u ≠ ∅ ∧ " +
			"    v ≠ ∅ ∧ " +
			"    u ∩ v = ∅ ∧ " +
			"    u ∪ v = vec_plane ∖ c ∧ " +
			"    path_connected_in(euclidean_topology(2), u) ∧ " +
			"    path_connected_in(euclidean_topology(2), v) ∧ " +
			"    (∃r:real. ∀x:(num → real). x ∈ u ⇒ ‖x‖_2 ≤ r) ∧ " +
			"    frontier(euclidean_topology(2), u) = c ∧ " +
			"    frontier(euclidean_topology(2), v) = c",
	},
		func(arg *Argument, c *Expr[Set[Fun[Nat, Real]]], inPlane, jordan Fact) {
			type point = Fun[Nat, Real]
			two := arg.TermAs[Nat]("2")
			// Orient: a homeomorphism f of the plane puts a farthest pair a, e of the
			// curve on the vertical sides of a rectangle and splits the image into
			// two arcs there.
			f, l, r, b, t, oriented := arg.Unpack5As[Fun2[point, Nat, Real], Real, Real, Real, Real](
				GroupPremises(inPlane, jordan, NormalizeCurveArcs.At(c)), "f", "l", "r", "b", "t")
			normal := arg.Conjuncts(
				oriented,
				"f is a homeomorphism of the plane",
				"the image of the curve under f is a Jordan curve",
				"the image lies in the rectangle [l, r] × [b, t]",
				"l lies left of r",
				"the image meets the vertical sides at a and e, at "+
					"height h, and splits there into the arcs A and B")
			h, a, e, A, B, split := arg.Unpack5As[Real, point, point, Set[point], Set[point]](
				normal[4], "h", "a", "e", "A", "B")
			arcs := arg.Conjuncts(
				split,
				"h lies above b",
				"h lies below t",
				"the image meets the vertical sides at height h only",
				"a lies on the image",
				"e lies on the image",
				"a lies on the left side",
				"e lies on the right side",
				"a lies at height h",
				"e lies at height h",
				"A and B make up the image",
				"and meet at a and e alone",
				"A is an arc",
				"B is an arc",
				"A less its ends is path connected",
				"B less its ends is path connected")
			C := arg.TermAs[Set[point]]("image(f, c)")
			// The barrier: a path component U of the plane less the image is trapped
			// in the rectangle, another, V, holds its exterior, and a closed
			// path-connected P joins the horizontal sides within the image, U and V.
			z, w, n, s, P, crossing := arg.Unpack5As[point, point, point, point, Set[point]](
				GroupPremises(
					normal[3],
					normal[2],
					arcs[0],
					arcs[1],
					arcs[2],
					arcs[5],
					arcs[6],
					arcs[7],
					arcs[8],
					arcs[9],
					arcs[10],
					arcs[11],
					arcs[12],
					arcs[13],
					arcs[14],
					OrientedCurveBarrier.At(l, r, b, t, h, C, A, B, a, e)),
				"z", "w", "n", "s", "P")
			barrier := arg.Conjuncts(
				crossing,
				"z lies off the image",
				"w lies outside the rectangle",
				"the component U of z lies in the rectangle",
				"the component V of w holds the exterior of the rectangle",
				"P is closed",
				"P is path connected",
				"P lies in the rectangle",
				"P lies on the image, in U or in V",
				"a is off P",
				"e is off P",
				"n lies on P",
				"s lies on P",
				"n lies on the top side",
				"s lies on the bottom side")
			// The partition: U and V are the whole complement of the image, each with
			// the image for its frontier.
			partition := arg.Conjuncts(
				GroupPremises(
					normal[2],
					normal[1],
					arcs[3],
					arcs[4],
					arcs[5],
					arcs[6],
					barrier[0],
					barrier[1],
					barrier[2],
					barrier[3],
					barrier[4],
					barrier[5],
					barrier[6],
					barrier[7],
					barrier[8],
					barrier[9],
					barrier[10],
					barrier[11],
					barrier[12],
					barrier[13],
					JordanComplementPartition.At(l, r, b, t, C, a, e, z, w, n, s, P)),
				"U is open",
				"V is open",
				"U is nonempty",
				"V is nonempty",
				"U and V are disjoint",
				"U and V make up the plane less the image",
				"U is path connected",
				"V is path connected",
				"U has the image for its frontier",
				"V has the image for its frontier")
			// Transfer back: f carries U and V back to two regions of the plane less
			// the curve, the one in the compact rectangle bounded.
			U := arg.TermAs[Set[point]](
				"path_component(subtopology(euclidean_topology(2), vec_plane ∖ image(f, c)), z)")
			V := arg.TermAs[Set[point]](
				"path_component(subtopology(euclidean_topology(2), vec_plane ∖ image(f, c)), w)")
			box := arg.TermAs[Set[point]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧)")
			// euclidean_topology.HomeomorphismTransfersRegions names the plane by
			// the points of its topology.
			points := EuclideanPlanePoints
			curveInSpace := arg.Have(
				"the curve lies in the space of the plane",
				"c ⊆ ⋃euclidean_topology(2)",
				By(inPlane, points))
			coverInSpace := arg.Have(
				"U and V make up the space of the plane less the image",
				"path_component(subtopology(euclidean_topology(2), vec_plane ∖ image(f, c)), z) ∪ "+
					"path_component(subtopology(euclidean_topology(2), vec_plane ∖ image(f, c)), w) = "+
					"⋃euclidean_topology(2) ∖ image(f, c)",
				By(partition[5], points))
			arg.Show(
				"f carries U and V back to two regions of the plane "+
					"less the curve, the one in the rectangle bounded",
				Simp(Rev(EuclideanPlanePoints)),
				By(
					curveInSpace,
					normal[0],
					partition[0],
					partition[1],
					partition[2],
					partition[3],
					partition[4],
					coverInSpace,
					partition[6],
					partition[7],
					barrier[2],
					RectangleCompact.At(l, r, b, t),
					partition[8],
					partition[9],
					euclidean_topology.HomeomorphismTransfersRegions.At(two, f, c, U, V, box)))
		}),
})}
