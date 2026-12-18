// plane_curves.go — a plane curve homeomorphic to the circle is compact and splits into two arcs.

package circle

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/standard_quotient_spaces"
	"github.com/euc-ai/xugo/library/registry"
)

// parametrizedCurve is a plane curve c read through a homeomorphism f of the
// circle onto it.
type parametrizedCurve struct {
	f                                         *Expr[Fun2[Fun[Nat, Real], Nat, Real]]
	homeomorphism, onto, injective, intoPlane Fact
}

// parametrizeCurve takes a homeomorphism f of the circle onto the subspace on
// c, a set of the plane: f maps the circle onto c, one-to-one, and is
// continuous from the circle into the plane.
func parametrizeCurve(
	a *Argument,
	c *Expr[Set[Fun[Nat, Real]]],
	plane, curve Fact,
) parametrizedCurve {
	f, homeomorphism := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Real]](
		"take a homeomorphism f of the circle onto the subspace on c",
		"∃f:((num → real) → num → real). "+
			"    homeomorphic_map(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c), f)",
		By(curve, continuous.HomeomorphicDef))
	planeSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
	circleSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_sphere_topology(1)")
	curveSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(2), c)")
	curvePoints := a.Have(
		"the points of the subspace on c are those of c, a set of the plane",
		"⋃subtopology(euclidean_topology(2), c) = c",
		By(
			Normalized,
			plane,
			euclidean.VecPlaneDef,
			euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("2")),
			topological_space.SubtopologySpaceOfSubset.At(planeSpace, c)))
	bijection := a.Conjuncts(
		a.Have(
			"f is a bijection of the points of the circle onto those of c, as a homeomorphism is",
			"image(f, euclidean_sphere(1)) = c ∧ injective_on(euclidean_sphere(1), f)",
			By(
				homeomorphism,
				curvePoints,
				euclidean_topology.SphereSpace.At(a.TermAs[Nat]("1")),
				continuous.HomeomorphismIffOpenBijection.At(circleSpace, curveSpace, f))),
		"f maps the circle onto c",
		"one-to-one")
	intoPlane := a.Have(
		"f is continuous from the circle into the plane, being so into the subspace on c",
		"continuous_map(euclidean_sphere_topology(1), euclidean_topology(2), f)",
		By(
			continuous.HomeomorphismContinuous.Read(homeomorphism),
			continuous.IntoSubtopology.At(circleSpace, planeSpace, f, c)))
	return parametrizedCurve{f, homeomorphism, bijection[0], bijection[1], intoPlane}
}

// CurveCompactTwoPoints — a plane curve homeomorphic to the circle is compact
// and holds two distinct points: it is the image of the compact circle under
// a continuous map, one-to-one on the circle, which keeps the points «circle»(0)
// and «circle»(1/2) of the circle apart.
var CurveCompactTwoPoints = curveCompactTwoPointsThm{family.Add(registry.ProofEntry{
	Name: "CurveCompactTwoPoints",
	Key:  "prop_249bfc4e72c03062",
	Build: family.Theorem(Statement{
		Binders: "∀c:set(num → real).",
		Hypotheses: []string{
			"c ⊆ vec_plane",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
		},
		Conclusion: "compact_in(euclidean_topology(2), c) ∧ (∃a e:(num → real). a ∈ c ∧ e ∈ c ∧ a ≠ e)",
	},
		func(a *Argument, c *Expr[Set[Fun[Nat, Real]]], plane, curve Fact) {
			curveMap := parametrizeCurve(a, c, plane, curve)
			circle := a.TermAs[Set[Fun[Nat, Real]]]("euclidean_sphere(1)")
			one := a.TermAs[Nat]("1")
			circleCompact := a.Have(
				"the circle is compact in ℝ¹⁺¹, the plane its topology is cut from, so in its own topology",
				"compact_in(euclidean_sphere_topology(1), euclidean_sphere(1))",
				By(
					euclidean_topology.EuclideanSphereTopologyDef.At(one),
					euclidean_topology.SphereCompact.At(one),
					compact.CompactInOwnSubtopology.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(1 + 1)"), circle)))
			zero := a.TermAs[Real]("&0")
			half := a.TermAs[Real]("&1 / &2")
			east := a.TermAs[Fun[Nat, Real]]("«circle»(&0)")
			west := a.TermAs[Fun[Nat, Real]]("«circle»(&1 / &2)")
			apart := a.Have(
				"«circle»(0) and «circle»(1/2) are distinct, 0 − 1/2 being no integer",
				"«circle»(&0) ≠ «circle»(&1 / &2)",
				ByArith(
					standard_quotient_spaces.CircleMapFibres.At(zero, half),
					real_int.IntegerAbsLessOne.At(a.TermAs[Real]("&0 - &1 / &2"))))
			separates := a.Unfolded(curveMap.injective, functions.InjectiveOnDef)
			a.Show(
				"c is compact, and holds two distinct points",
				SplitConj(
					Case(
						"c is the image of the compact circle under the continuous f",
						By(
							Normalized,
							curveMap.onto,
							circleCompact,
							continuous.ImageCompact.Read(curveMap.intoPlane).At(circle))),
					Case(
						"f carries «circle»(0) and «circle»(1/2) into c, "+
							"and keeps them apart, being one-to-one on the circle",
						Witness(a.TermAs[Fun[Nat, Real]]("f(«circle»(&0))")),
						Witness(a.TermAs[Fun[Nat, Real]]("f(«circle»(&1 / &2))")),
						By(
							apart,
							curveMap.onto,
							separates.At(east, west),
							standard_quotient_spaces.CircleMapOnCircle.At(zero),
							standard_quotient_spaces.CircleMapOnCircle.At(half),
							set_image.FunInImage.At(curveMap.f, circle, east),
							set_image.FunInImage.At(curveMap.f, circle, west)))))
		}),
})}

// CurveTwoArcs — two distinct points a and b split a plane curve
// homeomorphic to the circle into two arcs meeting at a and b, each
// path-connected with a and b removed: the circle splits so at the points
// the homeomorphism carries to a and b (standard_quotient_spaces.CircleTwoArcs),
// and the homeomorphism carries its two arcs onto arcs of the curve.
var CurveTwoArcs = curveTwoArcsThm{family.Add(registry.ProofEntry{
	Name: "CurveTwoArcs",
	Key:  "prop_14dd48584c2734fe",
	Build: family.Sections(Statement{
		Binders: "∀c:set(num → real). ∀a b:(num → real).",
		Hypotheses: []string{
			"c ⊆ vec_plane",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
			"a ∈ c",
			"b ∈ c",
			"a ≠ b",
		},
		Conclusion: "∃j k:set(num → real). " +
			"    j ∪ k = c ∧ " +
			"    j ∩ k = {a, b} ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), j)) ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), k)) ∧ " +
			"    path_connected_in(euclidean_topology(2), j ∖ {a, b}) ∧ " +
			"    path_connected_in(euclidean_topology(2), k ∖ {a, b})",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// An arc j of the circle and a part t of it: the homeomorphism f of the
			// circle onto c carries j to an arc of c, and j ∖ t, path-connected, to
			// image(f, j) ∖ image(f, t), f being one-to-one on the circle.
			transportArc := ctx.Lemma(Statement{
				Binders: "∀c j t:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"homeomorphic_map(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c), f)",
					"image(f, euclidean_sphere(1)) = c",
					"injective_on(euclidean_sphere(1), f)",
					"continuous_map(euclidean_sphere_topology(1), euclidean_topology(2), f)",
					"j ⊆ euclidean_sphere(1)",
					"t ⊆ euclidean_sphere(1)",
					"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), j))",
					"path_connected_in(euclidean_topology(2), j ∖ t)",
				},
				Conclusion: "homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), " +
					"    subtopology(euclidean_topology(2), image(f, j))) ∧ " +
					"path_connected_in(euclidean_topology(2), image(f, j) ∖ image(f, t))",
			},
				func(
					a *Argument,
					c, j, t *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					homeomorphism, onto, injective, intoPlane, jOnCircle, tOnCircle, arc, openArc Fact,
				) {
					planeSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
					circle := a.TermAs[Set[Fun[Nat, Real]]]("euclidean_sphere(1)")
					circleSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_sphere_topology(1)")
					curveSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(2), c)")
					unit := a.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦&0, &1⟧)")
					arcSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(2), j)")
					imageSpace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(2), image(f, j))")
					arcLessT := a.TermAs[Set[Fun[Nat, Real]]]("j ∖ t")
					planeCircle := a.Have(
						"the circle is the subspace of the plane on the unit circle",
						"euclidean_sphere_topology(1) = subtopology(euclidean_topology(2), euclidean_sphere(1))",
						By(euclidean_topology.EuclideanSphereTopologyDef.At(a.TermAs[Nat]("1"))))
					restricted := a.Have(
						"f restricts to a homeomorphism of the subspace on j onto that on its image",
						"homeomorphic_map(subtopology(euclidean_sphere_topology(1), j), "+
							"    subtopology(subtopology(euclidean_topology(2), c), image(f, j)), "+
							"    f)",
						By(
							homeomorphism,
							jOnCircle,
							euclidean_topology.SphereSpace.At(a.TermAs[Nat]("1")),
							continuous.HomeomorphismSubtopologies.At(circleSpace, curveSpace, f, j)))
					traces := a.Have(
						"j lies on the circle, and its image in c",
						"euclidean_sphere(1) ∩ j = j ∧ c ∩ image(f, j) = image(f, j)",
						BySets(onto, jOnCircle))
					inPlane := a.Have(
						"read in the plane, f is a homeomorphism of the subspace on j onto the one on its image",
						"homeomorphic_map(subtopology(euclidean_topology(2), j), "+
							"    subtopology(euclidean_topology(2), image(f, j)), "+
							"    f)",
						By(
							restricted,
							planeCircle,
							traces,
							topological_space.SubtopologySubtopology.At(planeSpace, circle, j),
							topological_space.SubtopologySubtopology.At(
								planeSpace, c, a.TermAs[Set[Fun[Nat, Real]]]("image(f, j)"))))
					openArcOnCircle := a.Have(
						"j ∖ t, path-connected in the plane and lying on the circle, is path-connected in the circle",
						"path_connected_in(euclidean_sphere_topology(1), j ∖ t)",
						By(
							planeCircle,
							openArc,
							jOnCircle,
							set_order.SubsetDiff.At(j, t),
							set_order.SubsetTrans.At(arcLessT, j, circle),
							path_connected.PathConnectedInSubtopology.At(planeSpace, circle, arcLessT)))
					a.Show(
						"so the image of j is an arc, and the image of j ∖ t, f being one-to-one, is path-connected",
						SplitConj(
							Case(
								"the image of j is homeomorphic to j, so to the unit interval",
								By(
									arc,
									inPlane,
									continuous.HomeomorphicDef.At(arcSpace, imageSpace),
									continuous.HomeomorphicTrans.At(unit, arcSpace, imageSpace))),
							Case(
								"f, continuous, carries the path-connected j ∖ t onto "+
									"image(f, j) ∖ image(f, t), being one-to-one on the circle",
								By(
									Normalized,
									openArcOnCircle,
									injective,
									jOnCircle,
									tOnCircle,
									path_connected.ImagePathConnected.Read(intoPlane).At(arcLessT),
									set_image.ImageDiffInjOn.At(f, j, t, circle)))))
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					c *Expr[Set[Fun[Nat, Real]]],
					a, b *Arrow[Nat, Real],
					plane, curve, aOnCurve, bOnCurve, distinct Fact,
				) {
					curveMap := parametrizeCurve(arg, c, plane, curve)
					p, pFacts := arg.ObtainAs[Fun[Nat, Real]](
						"take a point p of the circle that f carries to a",
						"∃p:(num → real). p ∈ euclidean_sphere(1) ∧ f(p) = a",
						BySets(curveMap.onto, aOnCurve))
					q, qFacts := arg.ObtainAs[Fun[Nat, Real]](
						"and a point q of the circle that f carries to b",
						"∃q:(num → real). q ∈ euclidean_sphere(1) ∧ f(q) = b",
						BySets(curveMap.onto, bOnCurve))
					pParts := arg.Conjuncts(
						pFacts,
						"p lies on the circle",
						"f(p) = a")
					qParts := arg.Conjuncts(
						qFacts,
						"q lies on the circle",
						"f(q) = b")
					apart := arg.Have(
						"p and q are distinct, as a and b are",
						"p ≠ q",
						By(distinct, pParts[1], qParts[1]))
					j, k, arcs := arg.Unpack2As[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]](
						GroupPremises(pParts[0], qParts[0], apart, standard_quotient_spaces.CircleTwoArcs.At(p, q)),
						"j",
						"k")
					split := arg.Conjuncts(
						arcs,
						"j and k make up the circle",
						"and meet at p and q",
						"j is an arc",
						"k is an arc",
						"j without p and q is path-connected",
						"k without p and q is path-connected")
					onCircle := arg.Have(
						"j and k lie on the circle",
						"j ⊆ euclidean_sphere(1) ∧ k ⊆ euclidean_sphere(1)",
						BySets(split[0]))
					ends := arg.Have(
						"so do p and q, where they meet",
						"{p, q} ⊆ euclidean_sphere(1)",
						BySets(split[1], onCircle))
					endImages := arg.Have(
						"f carries p and q to a and b",
						"image(f, {p, q}) = {a, b}",
						Simp(Fwd(set_image.ImageClauses)),
						By(Normalized, pParts[1], qParts[1]))
					circle := arg.TermAs[Set[Fun[Nat, Real]]]("euclidean_sphere(1)")
					pq := arg.TermAs[Set[Fun[Nat, Real]]]("{p, q}")
					onCurve := arg.Have(
						"the images of j and k make up c",
						"image(f, j) ∪ image(f, k) = c",
						By(Normalized, split[0], curveMap.onto, set_image.ImageUnion.At(curveMap.f, j, k)))
					meet := arg.Have(
						"and meet at a and b, f being one-to-one on the circle",
						"image(f, j) ∩ image(f, k) = {a, b}",
						By(
							Normalized,
							split[1],
							endImages,
							onCircle,
							curveMap.injective,
							set_image.ImageInterInjOn.At(curveMap.f, j, k, circle)))
					arcJ := arg.Have(
						"f carries j to an arc of c, path-connected without a and b",
						"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), "+
							"    subtopology(euclidean_topology(2), image(f, j))) ∧ "+
							"path_connected_in(euclidean_topology(2), image(f, j) ∖ image(f, {p, q}))",
						By(
							curveMap.homeomorphism,
							curveMap.onto,
							curveMap.injective,
							curveMap.intoPlane,
							onCircle,
							ends,
							split[2],
							split[4],
							At(transportArc, c, j, pq, curveMap.f)))
					arcK := arg.Have(
						"and k to another",
						"homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), "+
							"    subtopology(euclidean_topology(2), image(f, k))) ∧ "+
							"path_connected_in(euclidean_topology(2), image(f, k) ∖ image(f, {p, q}))",
						By(
							curveMap.homeomorphism,
							curveMap.onto,
							curveMap.injective,
							curveMap.intoPlane,
							onCircle,
							ends,
							split[3],
							split[5],
							At(transportArc, c, k, pq, curveMap.f)))
					arg.Show(
						"so the images of j and k split c at a and b into two arcs",
						Witness(arg.TermAs[Set[Fun[Nat, Real]]]("image(f, j)")),
						Witness(arg.TermAs[Set[Fun[Nat, Real]]]("image(f, k)")),
						By(endImages, onCurve, meet, arcJ, arcK))
				})
		}),
})}

// CurveProperClosedSubsetArc — a proper closed subset s of a plane curve c
// homeomorphic to the circle lies in a closed arc of c. Carry s back to the
// circle by a homeomorphism f of the circle onto c: its preimage D is closed
// in the circle, and it is not the whole circle, f(D) being s, so D lies in an
// arc k of the circle (standard_quotient_spaces.CircleProperClosedSubsetArc). Then s lies in f(k), f(k)
// lies on c, and f restricted to k is a homeomorphism of k onto f(k), so f(k)
// is homeomorphic to the unit interval as k is.
var CurveProperClosedSubsetArc = curveProperClosedSubsetArcThm{family.Add(registry.ProofEntry{
	Name: "CurveProperClosedSubsetArc",
	Key:  "prop_93c0acab218f16bf",
	Build: family.Theorem(Statement{
		Binders: "∀c s:set(num → real).",
		Hypotheses: []string{
			"c ⊆ vec_plane",
			"homeomorphic(euclidean_sphere_topology(1), subtopology(euclidean_topology(2), c))",
			"closed_in(subtopology(euclidean_topology(2), c), s)",
			"s ≠ c",
		},
		Conclusion: "∃j:set(num → real). " +
			"    s ⊆ j ∧ " +
			"    j ⊆ c ∧ " +
			"    homeomorphic(subtopology(real_topology, ⟦&0, &1⟧), subtopology(euclidean_topology(2), j))",
	}, func(a *Argument, c, s *Expr[Set[Fun[Nat, Real]]], inPlane, homeomorphic, closed, proper Fact) {
		type point = Fun[Nat, Real]
		plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
		curve := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(2), c)")
		circleSpace := a.TermAs[Set[Set[point]]]("euclidean_sphere_topology(1)")
		sphere := a.TermAs[Set[point]]("euclidean_sphere(1)")
		circlePoints := euclidean_topology.SphereSpace.At(a.TermAs[Nat]("1"))
		curvePoints := a.Have(
			"the points of c as a subspace of the plane are c, c lying in the plane",
			"⋃subtopology(euclidean_topology(2), c) = c",
			By(
				Normalized,
				inPlane,
				euclidean.VecPlaneDef,
				euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("2")),
				topological_space.SubtopologySpaceOfSubset.At(plane, c)))
		f, homeomorphism := a.UnpackAs[Fun[point, point]](
			a.Unfolded(homeomorphic, continuous.HomeomorphicDef), "f")
		onto := a.Have(
			"f carries the circle onto c",
			"image(f, euclidean_sphere(1)) = c",
			By(
				homeomorphism,
				curvePoints,
				circlePoints,
				continuous.HomeomorphismIffOpenBijection.At(circleSpace, curve, f)))
		onCurve := a.Have(
			"s lies on c, being closed in it",
			"s ⊆ c",
			By(closed, curvePoints, topological_space.ClosedInDef.At(curve, s)))
		D, DDef := a.LetAs[Set[point]]("D", "preimage_on(euclidean_sphere(1), f, s)")
		pulledClosed := a.Have(
			"D, the preimage of s under the continuous f, is closed in the circle",
			"closed_in(euclidean_sphere_topology(1), D)",
			By(
				DDef,
				closed,
				circlePoints,
				continuous.HomeomorphismContinuous.Read(homeomorphism),
				continuous.ClosedPreimage.At(circleSpace, curve, f)))
		pushed := a.Have(
			"f carries D onto s, s lying on c",
			"image(f, D) = s",
			BySets(DDef, onto, onCurve))
		pulledProper := a.Have(
			"D is not the whole circle, as s is not the whole curve",
			"D ≠ euclidean_sphere(1)",
			By(Normalized, pushed, onto, proper))
		k, arc := a.UnpackAs[Set[point]](
			GroupPremises(
				pulledClosed, pulledProper, standard_quotient_spaces.CircleProperClosedSubsetArc.At(D)),
			"k")
		parts := a.Conjuncts(
			arc,
			"D lies in k",
			"k lies on the circle",
			"k is homeomorphic to ⟦0, 1⟧")
		covers := a.Have(
			"s lies in f(k)",
			"s ⊆ image(f, k)",
			By(Normalized, pushed, parts[0], set_image.ImageSubset.At(f, D, k)))
		inCurve := a.Have(
			"f(k) lies on c",
			"image(f, k) ⊆ c",
			By(Normalized, onto, parts[1], set_image.ImageSubset.At(f, k, sphere)))
		circleSpaceDef := a.Have(
			"the circle as a space is the plane's subspace on the unit circle",
			"euclidean_sphere_topology(1) = subtopology(euclidean_topology(2), euclidean_sphere(1))",
			By(euclidean_topology.EuclideanSphereTopologyDef.At(a.TermAs[Nat]("1"))))
		meets := a.Have(
			"k lies on the circle and f(k) on c",
			"euclidean_sphere(1) ∩ k = k ∧ c ∩ image(f, k) = image(f, k)",
			BySets(parts[1], inCurve))
		arcSpace := a.Have(
			"so k as a subspace of the circle is k as a subspace of the plane",
			"subtopology(euclidean_sphere_topology(1), k) = subtopology(euclidean_topology(2), k)",
			By(circleSpaceDef, meets, topological_space.SubtopologySubtopology.At(plane, sphere, k)))
		imageSpace := a.Have(
			"and f(k) as a subspace of c is f(k) as a subspace of the plane",
			"subtopology(subtopology(euclidean_topology(2), c), image(f, k)) = "+
				"subtopology(euclidean_topology(2), image(f, k))",
			By(
				meets,
				topological_space.SubtopologySubtopology.At(plane, c, a.TermAs[Set[point]]("image(f, k)"))))
		restricted := a.Have(
			"so f restricted to k is a homeomorphism of k onto f(k)",
			"homeomorphic(subtopology(euclidean_topology(2), k), "+
				"    subtopology(euclidean_topology(2), image(f, k)))",
			Simp(Fwd(continuous.HomeomorphicDef)),
			Witness(f),
			By(
				arcSpace,
				imageSpace,
				circlePoints,
				parts[1],
				continuous.HomeomorphismSubtopologies.Read(homeomorphism).At(k)))
		a.Take(a.TermAs[Set[point]]("image(f, k)"))
		a.Show(
			"so s lies in the arc f(k) of c, homeomorphic to ⟦0, 1⟧ through k",
			By(
				covers,
				inCurve,
				parts[2],
				restricted,
				continuous.HomeomorphicTrans.At(
					a.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦&0, &1⟧)"),
					a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(2), k)"),
					a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(2), image(f, k))"))))
	}),
})}
