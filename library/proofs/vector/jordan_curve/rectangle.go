// rectangle.go — the closed rectangle: closed, compact, with a path-connected exterior.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// EuclideanPlanePoints — the points of the Euclidean topology on ℝ² are the
// plane: the points of ℝⁿ are the n-vectors (euclidean_topology.EuclideanSpace),
// read at n = 2.
var EuclideanPlanePoints = euclideanPlanePointsThm{family.Add(registry.ProofEntry{
	Name: "EuclideanPlanePoints",
	Key:  "prop_bc655acf5f01648e",
	Build: family.Theorem("⋃euclidean_topology(2) = vec_plane", func(a *Argument) {
		a.Show(
			"the points of ℝ² are the 2-vectors",
			Simp(Fwd(euclidean.VecPlaneDef)),
			By(euclidean_topology.EuclideanSpace))
	}),
})}

// RectangleExteriorPathConnected — the exterior of a closed rectangle in
// the plane is path connected.
var RectangleExteriorPathConnected = rectangleExteriorPathConnectedThm{family.Add(registry.ProofEntry{
	Name: "RectangleExteriorPathConnected",
	Key:  "prop_7034f3da0939fc27",
	Build: family.Sections(Statement{
		Binders:    "∀l r b t:real.",
		Conclusion: "path_connected_in(euclidean_topology(2), vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧))",
		Abbrev: Abbrev{
			{Name: "halfplane", Text: "{x:(num → real) | vec⟨2⟩(x) ∧ c * x(i) < d}"},
			{Name: "rleft", Text: "{x:(num → real) | vec⟨2⟩(x) ∧ &1 * x(0) < l}"},
			{Name: "rright", Text: "{x:(num → real) | vec⟨2⟩(x) ∧ -&1 * x(0) < -r}"},
			{Name: "rbelow", Text: "{x:(num → real) | vec⟨2⟩(x) ∧ &1 * x(1) < b}"},
			{Name: "rabove", Text: "{x:(num → real) | vec⟨2⟩(x) ∧ -&1 * x(1) < -t}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			planeCoordinates := ctx.Lemma("∀a b:real. "+
				"    vec⟨2⟩(λi:num. «xy»(a, b, i)) ∧ "+
				"    (λi:num. «xy»(a, b, i))(0) = a ∧ "+
				"    (λi:num. «xy»(a, b, i))(1) = b",
				func(arg *Argument, a, b *Expr[Real]) {
					arg.Do(
						SplitConjAll(
							Case(
								"The sequence vanishes beyond the second coordinate",
								Simp(Fwd(vec_space.VecDef)),
								Derive(func(e *Argument) {
									e.Fix("i")
									tail := e.Assume()
									iNotZero := e.Have(
										"The tail index differs from zero",
										"i ≠ 0",
										ByArith(tail),
									)
									iNotOne := e.Have(
										"The tail index differs from one",
										"i ≠ 1",
										ByArith(tail),
									)
									e.Show(
										"The coordinate is zero",
										By(iNotZero, iNotOne),
									)
								}),
							),
							Case(
								"Read the first coordinate",
								TrivialNormalized(),
							),
							Case(
								"Read the second coordinate",
								TrivialSimplify(),
								Derive(func(e *Argument) {
									distinct := e.Have(
										"The indices zero and one are distinct",
										"1 ≠ 0",
										ByArith(),
									)
									e.Show(
										"The second coordinate is the second entry",
										By(distinct),
									)
								}),
							),
						),
					)
				})
			strictInterpolation := ctx.Lemma(Statement{
				Binders: "∀a b c d t:real.",
				Hypotheses: []string{
					"&0 ≤ t",
					"t ≤ &1",
					"c * a < d",
					"c * b < d",
				},
				Conclusion: "c * (a + t * (b - a)) < d",
			},
				func(arg *Argument, a, b, c, d, t *Expr[Real], tNonneg, tAtMostOne, aBelow, bBelow Fact) {
					notZero := arg.Unless(
						arg.TermAs[Bool]("t = &0"),
						"The parameter is zero",
						Given(func(z *Argument, zero Fact) {
							z.Show(
								"At zero the interpolated coordinate is the first endpoint's",
								ByArith(zero, aBelow),
							)
						}))
					notOne := arg.Unless(
						arg.TermAs[Bool]("t = &1"),
						"The parameter is one",
						Given(func(o *Argument, one Fact) {
							o.Show(
								"At one the interpolated coordinate is the second endpoint's",
								ByArith(one, bBelow),
							)
						}))
					tPositive := arg.Have(
						"The second weight is positive",
						"&0 < t",
						ByArith(tNonneg, notZero),
					)
					complementPositive := arg.Have(
						"The first weight is positive",
						"&0 < &1 - t",
						ByArith(tAtMostOne, notOne),
					)
					aSlack := arg.Have(
						"The first endpoint has positive slack",
						"&0 < d - c * a",
						ByArith(aBelow),
					)
					bSlack := arg.Have(
						"The second endpoint has positive slack",
						"&0 < d - c * b",
						ByArith(bBelow),
					)
					weightedBSlack := arg.Have(
						"The weighted second slack is positive",
						"&0 < t * (d - c * b)",
						By(tPositive, bSlack, real_order_ring.MulPos),
					)
					weightedASlack := arg.Have(
						"The weighted first slack is positive",
						"&0 < (&1 - t) * (d - c * a)",
						By(complementPositive, aSlack, real_order_ring.MulPos),
					)
					arg.Show(
						"Strictly between zero and one the interpolated coordinate has positive slack",
						ByArith(weightedBSlack, weightedASlack),
					)
				})
			halfPlaneConnected := ctx.Lemma("∀i:num. ∀c d:real. "+
				"    path_connected_in(euclidean_topology(2), «halfplane»)",
				func(a *Argument, i *Expr[Nat], c, d *Expr[Real]) {
					halfplaneInPlane := a.Have(
						"The half-plane is part of the plane",
						"«halfplane» ⊆ ⋃euclidean_topology(2)",
						BySets(euclidean_topology.EuclideanSpace),
					)
					joinable := a.Have(
						"Any two points can be joined by a path in the half-plane",
						Statement{
							Binders: "∀x y:(num → real).",
							Hypotheses: []string{
								"x ∈ «halfplane»",
								"y ∈ «halfplane»",
							},
							Conclusion: "∃p:(real → num → real). " +
								"    path_in(euclidean_topology(2), p) ∧ image(p, ⟦&0, &1⟧) ⊆ «halfplane» ∧ p(&0) = x ∧ p(&1) = y",
						},
						Derive(func(e *Argument) {
							x := e.FixAs[Fun[Nat, Real]]("x")
							y := e.FixAs[Fun[Nat, Real]]("y")
							endpoints := e.Conjuncts(
								e.Assume(),
								"x lies in the half-plane",
								"y lies in the half-plane")
							xPlane := e.Have(
								"The first endpoint is a plane vector",
								"vec⟨2⟩(x)",
								By(endpoints[0]),
							)
							xInequality := e.Have(
								"The first endpoint satisfies the half-plane inequality",
								"c * x(i) < d",
								By(endpoints[0]),
							)
							yPlane := e.Have(
								"The second endpoint is a plane vector",
								"vec⟨2⟩(y)",
								By(endpoints[1]),
							)
							yInequality := e.Have(
								"The second endpoint satisfies the half-plane inequality",
								"c * y(i) < d",
								By(endpoints[1]),
							)
							segmentPath := e.Have(
								"The straight segment is a path with the given endpoints",
								"path_in(euclidean_topology(2), λq:real. x + q • (y - x)) ∧ "+
									"x + &0 • (y - x) = x ∧ "+
									"x + &1 • (y - x) = y",
								By(xPlane, yPlane, At(euclidean_topology.SegmentPath, e.TermAs[Nat]("2"), x, y)),
							)
							segmentInHalfplane := e.Have(
								"The segment stays in the half-plane at every parameter",
								"∀q:real. q ∈ ⟦&0, &1⟧ ⇒ x + q • (y - x) ∈ «halfplane»",
								Derive(func(f *Argument) {
									q := f.FixAs[Real]("q")
									inUnit := f.Assume()
									displacementPlane := f.Have(
										"The displacement is a plane vector",
										"vec⟨2⟩(y - x)",
										By(xPlane, yPlane, vec_space.VecSub, real_ring.CommRing),
									)
									scaledPlane := f.Have(
										"The scaled displacement is a plane vector",
										"vec⟨2⟩(q • (y - x))",
										By(displacementPlane, vec_space.VecSmul, real_ring.CommRing),
									)
									pointPlane := f.Have(
										"The segment value is a plane vector",
										"vec⟨2⟩(x + q • (y - x))",
										By(xPlane, scaledPlane, vec_space.VecAdd, real_ring.CommRing),
									)
									coordinate := f.Have(
										"Read the chosen coordinate of the segment",
										"(x + q • (y - x))(i) = x(i) + q * (y(i) - x(i))",
										Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
										Refl(),
									)
									qBounds := f.Have(
										"Read the parameter bounds",
										"&0 ≤ q ∧ q ≤ &1",
										By(inUnit),
									)
									pointInequality := f.Have(
										"The segment value satisfies the half-plane inequality",
										"c * (x(i) + q * (y(i) - x(i))) < d",
										By(
											qBounds,
											xInequality,
											yInequality,
											At(strictInterpolation, f.TermAs[Real]("x(i)"), f.TermAs[Real]("y(i)"), c, d, q)),
									)
									f.Show(
										"The segment value belongs to the half-plane",
										By(coordinate, pointInequality, pointPlane),
									)
								}),
							)
							imageInHalfplane := e.Have(
								"The segment image stays in the half-plane",
								"image(λq:real. x + q • (y - x), ⟦&0, &1⟧) ⊆ «halfplane»",
								By(
									segmentInHalfplane,
									At(
										set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, Real]]()),
										e.TermAs[Fun2[Real, Nat, Real]]("λq:real. x + q • (y - x)"),
										e.TermAs[Set[Real]]("⟦&0, &1⟧"),
										e.TermAs[Set[Fun[Nat, Real]]]("«halfplane»"))),
							)
							e.Show(
								"Take the straight segment as the joining path",
								Witness(e.TermAs[Fun2[Real, Nat, Real]]("λq:real. x + q • (y - x)")),
								By(segmentPath, imageInHalfplane),
							)
						}),
					)
					a.Show(
						"The half-plane is path connected",
						By(
							halfplaneInPlane,
							joinable,
							At(
								path_connected.PathConnectedInDef.Inst[Fun[Nat, Real]](),
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								a.TermAs[Set[Fun[Nat, Real]]]("«halfplane»"))),
					)
				})
			return ctx.Theorem(headline,
				func(a *Argument, l, r, b, t *Expr[Real]) {
					leftConnected := a.Have(
						"The left half-plane is path connected",
						"path_connected_in(euclidean_topology(2), «rleft»)",
						By(At(halfPlaneConnected, a.TermAs[Nat]("0"), a.TermAs[Real]("&1"), l)),
					)
					rightConnected := a.Have(
						"The right half-plane is path connected",
						"path_connected_in(euclidean_topology(2), «rright»)",
						By(At(halfPlaneConnected, a.TermAs[Nat]("0"), a.TermAs[Real]("-&1"), a.TermAs[Real]("-r"))),
					)
					belowConnected := a.Have(
						"The lower half-plane is path connected",
						"path_connected_in(euclidean_topology(2), «rbelow»)",
						By(At(halfPlaneConnected, a.TermAs[Nat]("1"), a.TermAs[Real]("&1"), b)),
					)
					aboveConnected := a.Have(
						"The upper half-plane is path connected",
						"path_connected_in(euclidean_topology(2), «rabove»)",
						By(At(halfPlaneConnected, a.TermAs[Nat]("1"), a.TermAs[Real]("-&1"), a.TermAs[Real]("-t"))),
					)
					leftMeetsBelow := a.Have(
						"The left and lower half-planes meet",
						"«rleft» ∩ «rbelow» ≠ ∅",
						Derive(func(e *Argument) {
							point := e.Let("p", e.TermAs[Fun[Nat, Real]]("«xy»(l - &1, b - &1)"))
							coordinates := e.Have(
								"Coordinates of a lower-left point",
								"vec⟨2⟩(p) ∧ p(0) = l - &1 ∧ p(1) = b - &1",
								By(point, At(planeCoordinates, e.TermAs[Real]("l - &1"), e.TermAs[Real]("b - &1"))),
							)
							pLeft := e.Have(
								"The point lies to the left",
								"p ∈ «rleft»",
								ByArith(coordinates),
							)
							pBelow := e.Have(
								"The point lies below",
								"p ∈ «rbelow»",
								ByArith(coordinates),
							)
							e.Show(
								"The lower-left point belongs to both half-planes",
								BySets(pLeft, pBelow),
							)
						}),
					)
					rightMeetsAbove := a.Have(
						"The right and upper half-planes meet",
						"«rright» ∩ «rabove» ≠ ∅",
						Derive(func(e *Argument) {
							point := e.Let("p", e.TermAs[Fun[Nat, Real]]("«xy»(r + &1, t + &1)"))
							coordinates := e.Have(
								"Coordinates of an upper-right point",
								"vec⟨2⟩(p) ∧ p(0) = r + &1 ∧ p(1) = t + &1",
								By(point, At(planeCoordinates, e.TermAs[Real]("r + &1"), e.TermAs[Real]("t + &1"))),
							)
							pRight := e.Have(
								"The point lies to the right",
								"p ∈ «rright»",
								ByArith(coordinates),
							)
							pAbove := e.Have(
								"The point lies above",
								"p ∈ «rabove»",
								ByArith(coordinates),
							)
							e.Show(
								"The upper-right point belongs to both half-planes",
								BySets(pRight, pAbove),
							)
						}),
					)
					unionsMeet := a.Have(
						"The two unions meet",
						"(«rleft» ∪ «rbelow») ∩ («rright» ∪ «rabove») ≠ ∅",
						Derive(func(e *Argument) {
							point := e.Let("p", e.TermAs[Fun[Nat, Real]]("«xy»(l - &1, t + &1)"))
							coordinates := e.Have(
								"Coordinates of an upper-left point",
								"vec⟨2⟩(p) ∧ p(0) = l - &1 ∧ p(1) = t + &1",
								By(point, At(planeCoordinates, e.TermAs[Real]("l - &1"), e.TermAs[Real]("t + &1"))),
							)
							pLeft := e.Have(
								"The point lies to the left",
								"p ∈ «rleft»",
								ByArith(coordinates),
							)
							pAbove := e.Have(
								"The point lies above",
								"p ∈ «rabove»",
								ByArith(coordinates),
							)
							e.Show(
								"The upper-left point belongs to both unions",
								BySets(pLeft, pAbove),
							)
						}),
					)
					lowerLeftConnected := a.Have(
						"Join the left and lower half-planes",
						"path_connected_in(euclidean_topology(2), «rleft» ∪ «rbelow»)",
						By(leftConnected, belowConnected, leftMeetsBelow, path_connected.PathConnectedUnion),
					)
					upperRightConnected := a.Have(
						"Join the right and upper half-planes",
						"path_connected_in(euclidean_topology(2), «rright» ∪ «rabove»)",
						By(rightConnected, aboveConnected, rightMeetsAbove, path_connected.PathConnectedUnion),
					)
					unionConnected := a.Have(
						"Join all four half-planes",
						"path_connected_in(euclidean_topology(2), «rleft» ∪ «rbelow» ∪ («rright» ∪ «rabove»))",
						By(lowerLeftConnected, upperRightConnected, unionsMeet, path_connected.PathConnectedUnion),
					)
					exteriorAsUnion := a.Have(
						"The four half-planes make up the exterior",
						"vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧) = «rleft» ∪ «rbelow» ∪ («rright» ∪ «rabove»)",
						Simp(Fwd(set_basic.Extension)),
						Derive(func(e *Argument) {
							e.Fix("x")
							leftFails := e.Have(
								"Failure of the left bound",
								"&1 * x(0) < l ⇔ ¬(l ≤ x(0))",
								ByArith(),
							)
							belowFails := e.Have(
								"Failure of the lower bound",
								"&1 * x(1) < b ⇔ ¬(b ≤ x(1))",
								ByArith(),
							)
							rightFails := e.Have(
								"Failure of the right bound",
								"-&1 * x(0) < -r ⇔ ¬(x(0) ≤ r)",
								ByArith(),
							)
							aboveFails := e.Have(
								"Failure of the upper bound",
								"-&1 * x(1) < -t ⇔ ¬(x(1) ≤ t)",
								ByArith(),
							)
							e.Show(
								"An exterior point fails at least one bound",
								Simp(Fwd(set_basic.InUnion.Inst[Fun[Nat, Real]]()), Fwd(set_basic.InDiff)),
								By(rightFails, aboveFails, leftFails, belowFails),
							)
						}),
					)
					a.Show(
						"The rectangle exterior is path connected",
						By(exteriorAsUnion, unionConnected),
					)
				})
		}),
})}

// CoordBoxOpenClosed — a box «coordBox»(s, t) of two open sets of the line is
// open in the plane, and one of two closed sets is closed: it is the
// intersection of the preimages of s and t under the two coordinate maps, which
// are continuous.
var CoordBoxOpenClosed = coordBoxOpenClosedThm{family.Add(registry.ProofEntry{
	Name: "CoordBoxOpenClosed",
	Key:  "prop_a0cea86d71126f67",
	Build: family.Theorem("∀s t:set(real). "+
		"    (s ∈ real_topology ∧ t ∈ real_topology ⇒ «coordBox»(s, t) ∈ euclidean_topology(2)) ∧ "+
		"    (closed_in(real_topology, s) ∧ closed_in(real_topology, t) ⇒ "+
		"        closed_in(euclidean_topology(2), «coordBox»(s, t)))",
		func(a *Argument, s, t *Expr[Set[Real]]) {
			isTopology := a.Have(
				"The Euclidean plane is a topological space",
				"is_topology(euclidean_topology(2))",
				By(euclidean_topology.EuclideanTopology),
			)
			firstContinuous := a.Have(
				"The first coordinate is continuous",
				"continuous_map(euclidean_topology(2), real_topology, λx:(num → real). x(0))",
				By(At(euclidean_topology.CoordinateContinuous, a.TermAs[Nat]("2"), a.TermAs[Nat]("0"))),
			)
			firstPreimage := a.Have(
				"The preimage of s under the first coordinate",
				"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s) = "+
					"{x:num → real | vec⟨2⟩(x) ∧ x(0) ∈ s}",
				BySets(EuclideanPlanePoints),
			)
			secondContinuous := a.Have(
				"The second coordinate is continuous",
				"continuous_map(euclidean_topology(2), real_topology, λx:(num → real). x(1))",
				By(At(euclidean_topology.CoordinateContinuous, a.TermAs[Nat]("2"), a.TermAs[Nat]("1"))),
			)
			secondPreimage := a.Have(
				"The preimage of t under the second coordinate",
				"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t) = "+
					"{x:num → real | vec⟨2⟩(x) ∧ x(1) ∈ t}",
				BySets(EuclideanPlanePoints),
			)
			boxAsPreimages := a.Have(
				"The box is the intersection of the two preimages",
				"«coordBox»(s, t) = "+
					"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s) ∩ "+
					"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t)",
				BySets(firstPreimage, secondPreimage),
			)
			boxOpen := a.Have(
				"Preimages of open sets are open, and so is their intersection",
				"s ∈ real_topology ∧ t ∈ real_topology ⇒ «coordBox»(s, t) ∈ euclidean_topology(2)",
				Derive(func(f *Argument) {
					openSides := f.Conjuncts(
						f.Assume(),
						"s is open",
						"t is open")
					firstOpen := f.Have(
						"The first preimage is open",
						"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s) ∈ euclidean_topology(2)",
						By(
							firstContinuous,
							openSides[0],
							At(
								continuous.PreimageOpen.Inst(TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()),
								f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								f.TermAs[Set[Set[Real]]]("real_topology"),
								f.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(0)"),
								s)),
					)
					secondOpen := f.Have(
						"The second preimage is open",
						"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t) ∈ euclidean_topology(2)",
						By(
							secondContinuous,
							openSides[1],
							At(
								continuous.PreimageOpen.Inst(TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()),
								f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								f.TermAs[Set[Set[Real]]]("real_topology"),
								f.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(1)"),
								t)),
					)
					bothOpen := f.Have(
						"Their intersection is open",
						"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s) ∩ "+
							"preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t) ∈ "+
							"euclidean_topology(2)",
						By(isTopology, firstOpen, secondOpen, topological_space.InterOpen),
					)
					f.Show(
						"So the box is open",
						By(bothOpen, boxAsPreimages),
					)
				}),
			)
			boxClosed := a.Have(
				"Preimages of closed sets are closed, and so is their intersection",
				Statement{
					Hypotheses: []string{
						"closed_in(real_topology, s)",
						"closed_in(real_topology, t)",
					},
					Conclusion: "closed_in(euclidean_topology(2), «coordBox»(s, t))",
				},
				Derive(func(f *Argument) {
					closedSides := f.Conjuncts(
						f.Assume(),
						"s is closed",
						"t is closed")
					firstClosed := f.Have(
						"The first preimage is closed",
						"closed_in(euclidean_topology(2), preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s))",
						By(
							firstContinuous,
							closedSides[0],
							At(
								continuous.ClosedPreimage.Inst(TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()),
								f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								f.TermAs[Set[Set[Real]]]("real_topology"),
								f.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(0)"))),
					)
					secondClosed := f.Have(
						"The second preimage is closed",
						"closed_in(euclidean_topology(2), preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t))",
						By(
							secondContinuous,
							closedSides[1],
							At(
								continuous.ClosedPreimage.Inst(TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[Real]()),
								f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								f.TermAs[Set[Set[Real]]]("real_topology"),
								f.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(1)"))),
					)
					bothClosed := f.Have(
						"Their intersection is closed",
						"closed_in(euclidean_topology(2), "+
							"    preimage_on(⋃euclidean_topology(2), λx:(num → real). x(0), s) ∩ "+
							"    preimage_on(⋃euclidean_topology(2), λx:(num → real). x(1), t))",
						By(isTopology, firstClosed, secondClosed, topological_space.InterClosed),
					)
					f.Show(
						"So the box is closed",
						By(bothClosed, boxAsPreimages),
					)
				}),
			)
			a.Show(
				"A box of open sets is open, and one of closed sets closed",
				By(boxOpen, boxClosed),
			)
		}),
})}

// RectangleCompact — a closed rectangle of the plane is compact: it is closed,
// a box of two closed intervals, and lies in a compact square
// (euclidean_topology.BoxCompact).
var RectangleCompact = rectangleCompactThm{family.Add(registry.ProofEntry{
	Name: "RectangleCompact",
	Key:  "prop_87d6be5744ed4e88",
	Build: family.Theorem("∀l r b t:real. "+
		"    compact_in(euclidean_topology(2), «coordBox»(⟦l, r⟧, ⟦b, t⟧))",
		func(a *Argument, l, r, b, t *Expr[Real]) {
			closed := a.Have(
				"the rectangle, a box of two closed intervals, is closed",
				"closed_in(euclidean_topology(2), «coordBox»(⟦l, r⟧, ⟦b, t⟧))",
				BySets(
					real_topology.ClosedIntervalClosed.At(l, r),
					real_topology.ClosedIntervalClosed.At(b, t),
					CoordBoxOpenClosed.At(a.TermAs[Set[Real]]("⟦l, r⟧"), a.TermAs[Set[Real]]("⟦b, t⟧"))))
			boxCompact := a.Have(
				"The square of side ⟦min(l, b), max(r, t)⟧ is compact",
				"compact_in(euclidean_topology(2), "+
					"    {x:num → real | vec⟨2⟩(x) ∧ (∀i:num. i < 2 ⇒ min(l, b) ≤ x(i) ∧ x(i) ≤ max(r, t))})",
				By(At(
					euclidean_topology.BoxCompact,
					a.TermAs[Nat]("2"),
					a.TermAs[Real]("min(l, b)"),
					a.TermAs[Real]("max(r, t)"))),
			)
			rectInBoxPointwise := a.Have(
				"Every point of the rectangle lies in that square",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"x ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					},
					Conclusion: "x ∈ " +
						"{x:num → real | vec⟨2⟩(x) ∧ (∀i:num. i < 2 ⇒ min(l, b) ≤ x(i) ∧ x(i) ≤ max(r, t))}",
				},
				Derive(func(f *Argument) {
					f.Fix("x")
					inRect := f.Assume()
					plane := f.Have(
						"x is a plane point",
						"vec⟨2⟩(x)",
						By(inRect),
					)
					first := f.Have(
						"its first coordinate lies in the square",
						"min(l, b) ≤ x(0) ∧ x(0) ≤ max(r, t)",
						ByArith(inRect),
					)
					second := f.Have(
						"its second coordinate lies in the square",
						"min(l, b) ≤ x(1) ∧ x(1) ≤ max(r, t)",
						ByArith(inRect),
					)
					coordinates := f.Have(
						"so do both coordinates of the plane",
						"∀i:num. i < 2 ⇒ min(l, b) ≤ x(i) ∧ x(i) ≤ max(r, t)",
						Derive(func(o *Argument) {
							o.Fix("i")
							below := o.Assume()
							index := o.Have(
								"A coordinate of the plane is the first or the second",
								"i = 0 ∨ i = 1",
								ByArith(below),
							)
							o.Show(
								"and either lies in the square",
								By(Normalized, index, first, second),
							)
						}),
					)
					f.Show(
						"so x lies in the square",
						By(plane, coordinates),
					)
				}),
			)
			rectInBox := a.Have(
				"The rectangle lies in the square",
				"«coordBox»(⟦l, r⟧, ⟦b, t⟧) ⊆ "+
					"{x:num → real | vec⟨2⟩(x) ∧ (∀i:num. i < 2 ⇒ min(l, b) ≤ x(i) ∧ x(i) ≤ max(r, t))}",
				BySets(rectInBoxPointwise),
			)
			a.Show(
				"so, closed, it is compact",
				By(closed, boxCompact, rectInBox, compact.ClosedSubsetCompact))
		}),
})}
