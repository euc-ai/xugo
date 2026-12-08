// fixed_point.go — Brouwer's theorem on a nonempty compact convex set of
// ℝⁿ, carried to the unit cube by the nearest-point projection and affine
// coordinates, and on the closed unit ball as its corollary.

package convex_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactConvexFixedPoint — Brouwer's theorem for a nonempty compact convex
// set k of ℝⁿ. The set lies in a box ⟦−R, R⟧ⁿ, and the nearest point retracts
// ℝⁿ onto it; rescaling the box onto the unit cube maps k into the cube, and
// rescaling back and retracting maps the cube onto k, undoing the first map on
// k. So the cube's fixed point property, Brouwer's theorem for the cube, passes
// to k.
var CompactConvexFixedPoint = compactConvexFixedPointThm{family.Add(registry.ProofEntry{
	Name: "CompactConvexFixedPoint",
	Key:  "prop_573808c02b9f7e25",
	Reading: "Each hypothesis is load-bearing: the empty space lacks " +
		"the property, a rotation of the circle (not convex) has no fixed " +
		"point, and neither has a translation of ℝⁿ (not compact) for n ≥ 1.",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀k:set(num → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), k)",
			"convex(k)",
			"k ≠ ∅",
		},
		Conclusion: "fixed_point_property(«K»)",
		Abbrev: Abbrev{
			{Name: "K", Text: "subtopology(euclidean_topology(n), k)"},
			{Name: "Q", Text: "subtopology(euclidean_topology(n), unit_cube(n))"},
			{Name: "toCube", Text: "λx:(num → real). λi:num. COND(i < n, (x(i) + R) / (&2 * R), &0)"},
			{Name: "fromCube", Text: "λy:(num → real). λi:num. COND(i < n, &2 * R * y(i) - R, &0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]

			// rescaling — for d > 0, the map x ↦ (x + c)/d of the first n
			// coordinates, zero past them, and its inverse y ↦ d·y − c are
			// continuous maps of ℝⁿ: each coordinate below n is built from a
			// coordinate of ℝⁿ and constants.
			rescaling := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀c d:real.",
				Hypotheses: []string{
					"&0 < d",
				},
				Conclusion: "continuous_map(euclidean_topology(n), " +
					"    euclidean_topology(n), " +
					"    λx:(num → real). λi:num. COND(i < n, (x(i) + c) / d, &0)) ∧ " +
					"continuous_map(euclidean_topology(n), " +
					"    euclidean_topology(n), " +
					"    λy:(num → real). λi:num. COND(i < n, d * y(i) - c, &0))",
			},
				func(a *Argument, n *Expr[Nat], c, d *Expr[Real], positive Fact) {
					space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
					topology := euclidean_topology.EuclideanTopology.At(n)
					a.Do(SplitConj(
						Case(
							"x ↦ (x + c)/d is continuous, coordinate by coordinate",
							Derive(func(b *Argument) {
								coordinates := b.Have(
									"each coordinate (x(i) + c)/d is a coordinate of ℝⁿ plus a constant, over the positive constant d",
									"∀i:num. continuous_map(euclidean_topology(n), real_topology, λx:(num → real). (x(i) + c) / d)",
									Derive(func(e *Argument) {
										i := e.FixAs[Nat]("i")
										e.Show(
											"x(i) + c is continuous, and so is its quotient by the positive constant d",
											By(
												positive,
												topology,
												euclidean_topology.CoordinateContinuous.At(n, i),
												real_valued.ContinuousRealConstant.At(space, c),
												real_valued.ContinuousRealConstant.At(space, d),
												real_valued.ContinuousRealAdd.At(
													space,
													e.TermAs[Fun[point, Real]]("λx:(num → real). x(i)"),
													e.TermAs[Fun[point, Real]]("λx:(num → real). c")),
												real_valued.ContinuousRealDiv.At(
													space,
													e.TermAs[Fun[point, Real]]("λx:(num → real). x(i) + c"),
													e.TermAs[Fun[point, Real]]("λx:(num → real). d"))))
									}))
								padded := b.Have(
									"its coordinates past n are zero",
									"∀x:(num → real). vec⟨n⟩(λi:num. COND(i < n, (x(i) + c) / d, &0))",
									Unfold(vec_space.VecDef),
									ByArith())
								b.Show(
									"an n-vector valued map with continuous coordinates is continuous into ℝⁿ",
									By(
										padded,
										coordinates,
										topology,
										euclidean_topology.ContinuousIffCoordinates.At(
											n,
											space,
											b.TermAs[Fun2[point, Nat, Real]](
												"λx:(num → real). λi:num. COND(i < n, (x(i) + c) / d, &0)"))))
							})),
						Case(
							"y ↦ d·y − c is continuous, coordinate by coordinate",
							Derive(func(b *Argument) {
								coordinates := b.Have(
									"each coordinate d·y(i) − c is a constant times a coordinate of ℝⁿ, less a constant",
									"∀i:num. continuous_map(euclidean_topology(n), real_topology, λy:(num → real). d * y(i) - c)",
									Derive(func(e *Argument) {
										i := e.FixAs[Nat]("i")
										e.Show(
											"d·y(i) is continuous, and so is its difference with the constant c",
											By(
												topology,
												euclidean_topology.CoordinateContinuous.At(n, i),
												real_valued.ContinuousRealConstant.At(space, d),
												real_valued.ContinuousRealConstant.At(space, c),
												real_valued.ContinuousRealMul.At(
													space,
													e.TermAs[Fun[point, Real]]("λy:(num → real). d"),
													e.TermAs[Fun[point, Real]]("λy:(num → real). y(i)")),
												real_valued.ContinuousRealSub.At(
													space,
													e.TermAs[Fun[point, Real]]("λy:(num → real). d * y(i)"),
													e.TermAs[Fun[point, Real]]("λy:(num → real). c"))))
									}))
								padded := b.Have(
									"its coordinates past n are zero",
									"∀y:(num → real). vec⟨n⟩(λi:num. COND(i < n, d * y(i) - c, &0))",
									Unfold(vec_space.VecDef),
									ByArith())
								b.Show(
									"an n-vector valued map with continuous coordinates is continuous into ℝⁿ",
									By(
										padded,
										coordinates,
										topology,
										euclidean_topology.ContinuousIffCoordinates.At(
											n,
											space,
											b.TermAs[Fun2[point, Nat, Real]](
												"λy:(num → real). λi:num. COND(i < n, d * y(i) - c, &0)"))))
							}))))
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				n *Expr[Nat],
				k *Expr[Set[point]],
				compact, convexK, nonempty Fact,
			) {
				space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
				cube := a.TermAs[Set[point]]("unit_cube(n)")
				kSpace := a.TermAs[Set[Set[point]]]("«K»")
				cubeSpace := a.TermAs[Set[Set[point]]]("«Q»")

				closedBounded := euclidean_topology.CompactIffClosedBounded.At(n, k)
				closed := a.Have(
					"k is closed",
					"closed_in(euclidean_topology(n), k)",
					By(compact, closedBounded))
				_, normBound := a.ObtainAs[Real](
					"and bounded in norm",
					"∃B:real. ∀x:(num → real). x ∈ k ⇒ ‖x‖_n ≤ B",
					By(compact, closedBounded))
				R, radius := a.LetAs[Real]("R", "&1 + |B|")
				positive := a.Have(
					"the radius R = 1 + |B| is positive",
					"&0 < R",
					ByArith(radius))
				box := a.Have(
					"k lies in the box ⟦−R, R⟧ⁿ, a coordinate being at most the norm",
					"∀x:(num → real). x ∈ k ⇒ ∀i:num. i < n ⇒ |x(i)| ≤ R",
					Derive(func(b *Argument) {
						x := b.VecFixAs[Real, DimN]("x")
						xIn := b.Assume()
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"a coordinate of x is at most its norm, which is at most B",
							ByArith(radius, xIn, below, normBound.At(x), euclidean.ComponentLeNorm.At(i, x)))
					}))

				retract := a.Have(
					"the nearest point retracts ℝⁿ onto the closed convex set k",
					"retract_of(euclidean_topology(n), k)",
					By(closed, convexK, nonempty, ClosedConvexRetract.At(n, k)))
				retraction := a.Conjuncts(
					a.Unfolded(retract, continuous.RetractOfDef),
					"k lies in ℝⁿ",
					"and a continuous map of ℝⁿ into the subspace on k fixes each point of k")
				inSpace := retraction[0]
				_, nearest := a.UnpackAs[Fun[point, point]](retraction[1], "P")
				properties := a.Conjuncts(
					nearest,
					"P is continuous from ℝⁿ into the subspace on k",
					"P fixes each point of k")
				kPoints := a.Have(
					"the points of the subspace on k are those of k",
					"⋃«K» = k",
					BySets(inSpace, topological_space.SubtopologySpace.At(space, k)))

				cubeFixed := a.Have(
					"the cube has the fixed point property, by Brouwer's theorem for the cube",
					"fixed_point_property(«Q»)",
					Unfold(continuous.FixedPointPropertyDef),
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[point, point]]("f")
						selfMap := b.Assume()
						cubeInSpace := b.Have(
							"the cube lies in ℝⁿ",
							"unit_cube(n) ⊆ ⋃euclidean_topology(n)",
							BySets(euclidean_topology.UnitCubeDef.At(n), euclidean_topology.EuclideanSpace.At(n)))
						cubePoints := b.Have(
							"so the points of the subspace on the cube are those of the cube",
							"⋃«Q» = unit_cube(n)",
							BySets(cubeInSpace, topological_space.SubtopologySpace.At(space, cube)))
						b.Show(
							"f is a continuous map of the cube into ℝⁿ with values in the cube, so it fixes a point",
							By(
								cubePoints,
								selfMap,
								continuous.IntoSubtopology.At(cubeSpace, space, f, cube),
								euclidean_topology.BrouwerCube.At(n, f)))
					}))

				rescale := a.Conjuncts(
					a.Have(
						"rescaling ⟦−R, R⟧ⁿ onto the cube, x ↦ (x + R)/2R, and back, y ↦ 2R·y − R, are continuous",
						"continuous_map(euclidean_topology(n), euclidean_topology(n), «toCube») ∧ "+
							"continuous_map(euclidean_topology(n), euclidean_topology(n), «fromCube»)",
						ByArith(positive, At(rescaling, n, R, a.TermAs[Real]("&2 * R")))),
					"x ↦ (x + R)/2R is continuous",
					"y ↦ 2R·y − R is continuous")
				intoCube := a.Have(
					"the rescaling carries k into the cube",
					"∀x:(num → real). x ∈ k ⇒ «toCube»(x) ∈ unit_cube(n)",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						xIn := b.Assume()
						vector := b.Have(
							"«toCube»(x) is an n-vector, its coordinates past n being zero",
							"vec⟨n⟩(«toCube»(x))",
							Unfold(vec_space.VecDef),
							ByArith())
						bounds := b.Have(
							"its coordinates below n lie in [0, 1], those of x lying in [−R, R]",
							"∀i:num. i < n ⇒ &0 ≤ «toCube»(x, i) ∧ «toCube»(x, i) ≤ &1",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								below := c.Assume()
								c.Show(
									"−R ≤ x(i) ≤ R puts (x(i) + R)/2R between 0 and 1",
									ByArith(below, positive, xIn, box.At(x, i)))
							}))
						b.Show(
							"so «toCube»(x) is a point of the cube",
							BySets(vector, bounds, euclidean_topology.UnitCubeDef.At(n)))
					}))

				toCube := a.TermAs[Fun[point, point]]("«toCube»")
				rescaled := a.Have(
					"the rescaling is a continuous map of the subspace on k into the subspace on the cube",
					"continuous_map(«K», «Q», «toCube»)",
					By(
						intoCube,
						kPoints,
						continuous.FromSubtopology.Read(rescale[0]).At(k),
						continuous.IntoSubtopology.At(kSpace, space, toCube, cube)))
				retracted := a.Have(
					"rescaling back and retracting is a continuous map "+
						"of the subspace on the cube into the subspace on k",
					"continuous_map(«Q», «K», P ∘ «fromCube»)",
					By(rescale[1], properties[0], continuous.FromSubtopology, continuous.Compose))

				returns := a.Have(
					"returning through the cube fixes each point of k",
					"∀y:(num → real). y ∈ ⋃«K» ⇒ (P ∘ «fromCube»)(«toCube»(y)) = y",
					Derive(func(b *Argument) {
						y := b.FixAs[point]("y")
						yIn := b.Assume()
						inK := b.Have(
							"y is a point of k",
							"y ∈ k",
							BySets(kPoints, yIn))
						zeros := b.Unfolded(
							b.Have(
								"so an n-vector",
								"vec⟨n⟩(y)",
								BySets(inK, inSpace, euclidean_topology.EuclideanSpace.At(n))),
							vec_space.VecDef)
						undone := b.Have(
							"rescaling back undoes the rescaling",
							"«fromCube»(«toCube»(y)) = y",
							Funext(),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Cases(c.TermAs[Bool]("i < n"))
								c.When(
									"below n the two rescalings cancel",
									func(d *Argument, below Fact) {
										d.Show(
											"2R·(y(i) + R)/2R − R is y(i), as R is positive",
											ByArith(below, positive))
									})
								c.Otherwise(
									"from n on, both coordinates are zero",
									func(d *Argument, past Fact) {
										d.Show(
											"y(i) is zero, y being an n-vector",
											ByArith(past, zeros.At(i)))
									})
							}))
						b.Show(
							"and P fixes y, a point of k",
							By(inK, undone, properties[1].At(y), functions.ComposeApply))
					}))

				a.Show(
					"k receives the cube's fixed point property through the two maps",
					By(cubeFixed, rescaled, retracted, returns, continuous.RetractionFixedPoint))
			})
		}),
})}

// BallFixedPoint — Brouwer's theorem on the closed unit ball, as the
// corollary of CompactConvexFixedPoint: the ball is compact, convex and holds
// the zero vector.
var BallFixedPoint = ballFixedPointThm{family.Add(registry.ProofEntry{
	Name:    "BallFixedPoint",
	Key:     "prop_a940b61ff499b8c4",
	Reading: "Unconditional: the ball holds the zero vector at every n, and at n = 0 it is {0}.",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "fixed_point_property(subtopology(euclidean_topology(n), euclidean_ball(n)))",
	}, func(a *Argument, n *Expr[Nat]) {
		zero := a.Have(
			"the zero vector lies in the ball",
			"vec_zero ∈ euclidean_ball(n)",
			Unfold(euclidean_topology.EuclideanBallDef),
			ByArith(vec_space.VecZero.At(a.TermAs[Real]("&0"), n), euclidean.NormVecZero.At(n)))
		nonempty := a.Have(
			"so the ball is nonempty",
			"euclidean_ball(n) ≠ ∅",
			BySets(zero))
		a.Show(
			"the ball is compact and convex, so Brouwer's theorem for compact convex sets applies",
			By(
				euclidean_topology.BallCompact.At(n),
				BallConvex.At(n),
				nonempty,
				CompactConvexFixedPoint.At(n, a.TermAs[Set[Fun[Nat, Real]]]("euclidean_ball(n)"))))
	}),
})}
