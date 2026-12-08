// crossings.go — paths and path-connected sets that cross a rectangle meet.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// RectangleCrossing — a path from the left side of a rectangle to its right
// side that stays in the rectangle's horizontal strip meets a path from its
// bottom side to its top side that stays in its vertical strip. Brouwer's
// theorem fixes a pair of times under the map that adds the coordinate
// discrepancies and clips back to the unit square. At a fixed time the
// paths' end values and their strips force each discrepancy to vanish.
var RectangleCrossing = rectangleCrossingThm{family.Add(registry.ProofEntry{
	Name: "RectangleCrossing",
	Key:  "prop_bc3657c883802d87",
	Reading: "Neither path need stay in the rectangle: f is held only to the horizontal strip b ≤ " +
		"y ≤ t and g only to the vertical strip l ≤ x ≤ r. If l > r or b > t, that strip is empty and " +
		"the statement is vacuous; a degenerate rectangle, l = r or b = t, is allowed. The equality " +
		"f(σ) = g(τ) is an equality of whole sequences, with zeros beyond the first two coordinates.",
	Build: family.Sections(Statement{
		Binders: "∀l r b t:real. ∀f g:(real → num → real).",
		Hypotheses: []string{
			"path_in(euclidean_topology(2), f)",
			"path_in(euclidean_topology(2), g)",
			"∀σ:real. &0 ≤ σ ∧ σ ≤ &1 ⇒ b ≤ f(σ)(1) ∧ f(σ)(1) ≤ t",
			"∀τ:real. &0 ≤ τ ∧ τ ≤ &1 ⇒ l ≤ g(τ)(0) ∧ g(τ)(0) ≤ r",
			"f(&0)(0) = l",
			"f(&1)(0) = r",
			"g(&0)(1) = b",
			"g(&1)(1) = t",
		},
		Conclusion: "∃σ τ:real. &0 ≤ σ ∧ σ ≤ &1 ∧ &0 ≤ τ ∧ τ ≤ &1 ∧ f(σ) = g(τ)",
		Abbrev: Abbrev{
			{Name: "clip", Text: "λz:real. max(&0, min(&1, z))"},
			{Name: "Q", Text: "subtopology(euclidean_topology(2), unit_cube(2))"},
			{Name: "dx", Text: "λp:(num → real). p(0) + g(p(1))(0) - f(p(0))(0)"},
			{Name: "dy", Text: "λp:(num → real). p(1) + f(p(0))(1) - g(p(1))(1)"},
			{Name: "push", Text: "λp:(num → real). «xy»(«clip»(«dx»(p)), «clip»(«dy»(p)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		zeroShift := ctx.Lemma(Statement{
			Binders: "∀u d:real.",
			Hypotheses: []string{
				"«clip»(u + d) = u",
				"u = &0 ⇒ &0 ≤ d",
				"u = &1 ⇒ d ≤ &0",
			},
			Conclusion: "d = &0",
		}, func(a *Argument, u, d *Expr[Real], fixed, atZero, atOne Fact) {
			zero, one, shifted := a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), a.TermAs[Real]("u + d")
			values := a.Have(
				"inside the interval clipping does nothing, and outside it clips to the nearer endpoint",
				"(&0 ≤ u + d ∧ u + d ≤ &1 ⇒ u + d = u) ∧ (u + d ≤ &0 ⇒ u = &0) ∧ (&1 ≤ u + d ⇒ u = &1)",
				ByArith(
					fixed,
					real_sup_inf.ClampRange.At(zero, one, shifted),
					real_sup_inf.ClampEnds.At(zero, one, shifted)))
			a.Show(
				"a shift into the interval cannot be hidden by clipping",
				ByArith(values, atZero, atOne))
		})
		squareCoordinate := ctx.Lemma(Statement{
			Binders:    "∀p:(num → real). ∀i:num.",
			Hypotheses: []string{"p ∈ unit_cube(2)", "i < 2"},
			Conclusion: "p(i) ∈ ⟦&0, &1⟧",
		}, func(a *Argument, p *Expr[point], i *Expr[Nat], inSquare, active Fact) {
			a.Show(
				"the unit square bounds each of its two coordinates",
				BySets(inSquare, active, At(euclidean_topology.UnitCubeDef, a.TermAs[Nat]("2"))))
		})
		pathCoordinate := ctx.Lemma(Statement{
			Binders:    "∀f:(real → num → real). ∀i j:num.",
			Hypotheses: []string{"path_in(euclidean_topology(2), f)", "i < 2"},
			Conclusion: "continuous_map(«Q», real_topology, λp:(num → real). f(p(i))(j))",
		}, func(a *Argument, f *Expr[Fun[Real, point]], i, j *Expr[Nat], path, active Fact) {
			two := a.TermAs[Nat]("2")
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			square := a.TermAs[Set[Set[point]]]("«Q»")
			cube := a.TermAs[Set[point]]("unit_cube(2)")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			unit := a.TermAs[Set[Set[Real]]]("«I»")
			project := a.TermAs[Fun[point, Real]]("λp:(num → real). p(i)")
			coordinate := a.TermAs[Fun[point, Real]]("λp:(num → real). p(j)")
			values := a.Have(
				"a coordinate of any point of the square is in the unit interval",
				"∀p:(num → real). p ∈ ⋃«Q» ⇒ p(i) ∈ ⟦&0, &1⟧",
				Derive(func(b *Argument) {
					p := b.FixAs[point]("p")
					inSpace := b.Assume()
					inSquare := b.Have(
						"the subspace carrier lies in the square",
						"p ∈ unit_cube(2)",
						BySets(inSpace, topological_space.SubtopologySpace.At(plane, cube)))
					b.Show(
						"use the bound on its coordinate",
						By(inSquare, active, At(squareCoordinate, p, i)))
				}))
			parameter := a.Have(
				"the coordinate projection is continuous into the unit interval",
				"continuous_map(«Q», «I», λp:(num → real). p(i))",
				By(
					values,
					euclidean_topology.CoordinateContinuous.At(two, i),
					continuous.FromSubtopology.At(plane, line, project, cube),
					continuous.IntoSubtopology.At(square, line, project, a.TermAs[Set[Real]]("⟦&0, &1⟧"))))
			along := a.Have(
				"the coordinate function after the path is continuous on the interval",
				"continuous_map(«I», real_topology, λt:real. f(t)(j))",
				By(
					path,
					path_connected.PathInDef.At(plane, f),
					euclidean_topology.CoordinateContinuous.At(two, j),
					continuous.Compose.At(unit, plane, f, line, coordinate),
					At(functions.ComposeApply, coordinate, f)))
			coordinateAlong := a.TermAs[Fun[Real, Real]]("λt:real. f(t)(j)")
			a.Show(
				"compose the path coordinate with the time coordinate of the square",
				By(
					parameter,
					along,
					continuous.Compose.At(square, unit, project, line, coordinateAlong),
					At(functions.ComposeApply, coordinateAlong, project)))
		})
		pairInSquare := ctx.Lemma(Statement{
			Binders:    "∀x y:real.",
			Hypotheses: []string{"&0 ≤ x", "x ≤ &1", "&0 ≤ y", "y ≤ &1"},
			Conclusion: "«xy»(x, y) ∈ unit_cube(2)",
		}, func(a *Argument, x, y *Expr[Real], xAbove, xBelow, yAbove, yBelow Fact) {
			vector := a.Have(
				"the pair is padded by zeros from coordinate two onward",
				"vec⟨2⟩(«xy»(x, y))",
				Unfold(vec_space.VecDef),
				Derive(func(b *Argument) {
					b.Fix("i")
					tail := b.Assume()
					b.Show(
						"neither coordinate of the pair occurs in the tail",
						ByArith(tail))
				}))
			bounds := a.Have(
				"both active coordinates are in the interval",
				"∀i:num. i < 2 ⇒ &0 ≤ «xy»(x, y, i) ∧ «xy»(x, y, i) ≤ &1",
				Derive(func(b *Argument) {
					b.Fix("i")
					active := b.Assume()
					b.Show(
						"the two coordinates are x and y",
						ByArith(active, xAbove, xBelow, yAbove, yBelow))
				}))
			a.Show(
				"these are the defining conditions of the square",
				BySets(vector, bounds, At(euclidean_topology.UnitCubeDef, a.TermAs[Nat]("2"))))
		})
		pairContinuous := ctx.Lemma(Statement{
			Binders: "∀h k:((num → real) → real).",
			Hypotheses: []string{
				"continuous_map(«Q», real_topology, h)",
				"continuous_map(«Q», real_topology, k)",
				"∀p:(num → real). p ∈ unit_cube(2) ⇒ «xy»(h(p), k(p)) ∈ unit_cube(2)",
			},
			Conclusion: "continuous_map(«Q», euclidean_topology(2), λp:(num → real). «xy»(h(p), k(p)))",
		}, func(a *Argument, h, k *Expr[Fun[point, Real]], hContinuous, kContinuous, preserves Fact) {
			two := a.TermAs[Nat]("2")
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			square := a.TermAs[Set[Set[point]]]("«Q»")
			cube := a.TermAs[Set[point]]("unit_cube(2)")
			values := a.Have(
				"the map takes values in the plane because it preserves the square",
				"∀p:(num → real). p ∈ ⋃«Q» ⇒ vec⟨2⟩(«xy»(h(p), k(p)))",
				BySets(
					preserves,
					topological_space.SubtopologySpace.At(plane, cube),
					At(euclidean_topology.UnitCubeDef, two)))
			coordinates := a.Have(
				"both coordinate functions of the map are continuous",
				"∀i:num. i < 2 ⇒ continuous_map(«Q», real_topology, λp:(num → real). «xy»(h(p), k(p), i))",
				Derive(func(b *Argument) {
					b.Fix("i")
					active := b.Assume()
					firstOrSecond := b.Have(
						"the coordinate is the first or the second",
						"i = 0 ∨ i = 1",
						ByArith(active))
					b.Do(firstOrSecond.SplitDisj(
						LeftHolds(
							"the first coordinate is h",
							Given(func(c *Argument, first Fact) {
								c.Show(
									"h is continuous",
									By(first, hContinuous))
							})),
						RightHolds(
							"the second coordinate is k",
							Given(func(c *Argument, second Fact) {
								c.Show(
									"k is continuous",
									ByArith(second, kContinuous))
							})),
					))
				}))
			a.Show(
				"continuity of the two coordinates gives continuity into ℝ²",
				By(
					values,
					coordinates,
					euclidean_topology.EuclideanTopology.At(two),
					topological_space.SubtopologyTopology.At(plane, cube),
					euclidean_topology.ContinuousIffCoordinates.At(
						two, square, a.TermAs[Fun2[point, Nat, Real]]("λp:(num → real). «xy»(h(p), k(p))"))))
		})
		clipAfter := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀f:(A → real).",
			Hypotheses: []string{"continuous_map(T, real_topology, f)"},
			Conclusion: "continuous_map(T, real_topology, λx:A. «clip»(f(x)))",
		}, func(a *Argument, T *Expr[Set[Set[A]]], f *Expr[Fun[A, Real]], continuity Fact) {
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			clip := a.TermAs[Fun[Real, Real]]("«clip»")
			a.Show(
				"composition with the clamp preserves continuity",
				By(
					continuity,
					real_continuous.ClampContinuous.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1")),
					continuous.Compose.At(T, line, f, line, clip),
					At(functions.ComposeApply, clip, f)))
		})
		fixedTimes := ctx.Lemma(Statement{
			Binders:    "∀f g:(real → num → real).",
			Hypotheses: []string{"path_in(euclidean_topology(2), f)", "path_in(euclidean_topology(2), g)"},
			Conclusion: "∃p:(num → real). p ∈ unit_cube(2) ∧ «push»(p) = p",
		}, func(a *Argument, f, g *Expr[Fun[Real, point]], fPath, gPath Fact) {
			zero, one, two := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("2")
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			square := a.TermAs[Set[Set[point]]]("«Q»")
			cube := a.TermAs[Set[point]]("unit_cube(2)")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			zeroR, oneR := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			topology := a.Have(
				"the square has its Euclidean subspace topology",
				"is_topology(«Q»)",
				By(
					euclidean_topology.EuclideanTopology.At(two),
					topological_space.SubtopologyTopology.At(plane, cube)))
			preserves := a.Have(
				"the two clipped coordinates keep the map inside the square",
				"∀p:(num → real). p ∈ unit_cube(2) ⇒ «push»(p) ∈ unit_cube(2)",
				Derive(func(b *Argument) {
					b.Fix("p")
					b.Assume()
					b.Show(
						"the clamp bounds both output coordinates",
						ByArith(
							real_sup_inf.ClampRange.At(zeroR, oneR, b.TermAs[Real]("«dx»(p)")),
							real_sup_inf.ClampRange.At(zeroR, oneR, b.TermAs[Real]("«dy»(p)")),
							At(pairInSquare, b.TermAs[Real]("«clip»(«dx»(p))"), b.TermAs[Real]("«clip»(«dy»(p))"))))
				}))
			xShift := a.Have(
				"the first coordinate shifted by the horizontal discrepancy is continuous",
				"continuous_map(«Q», real_topology, «dx»)",
				ByArith(
					topology,
					fPath,
					gPath,
					At(pathCoordinate, f, zero, zero),
					At(pathCoordinate, g, one, zero),
					euclidean_topology.CoordinateContinuous.At(two, zero),
					continuous.FromSubtopology.At(
						plane, line, a.TermAs[Fun[point, Real]]("λp:(num → real). p(0)"), cube),
					real_valued.ContinuousRealAdd.At(square, a.TermAs[Fun[point, Real]]("λp:(num → real). p(0)"),
						a.TermAs[Fun[point, Real]]("λp:(num → real). g(p(1))(0)")),
					real_valued.ContinuousRealSub.At(
						square,
						a.TermAs[Fun[point, Real]]("λp:(num → real). p(0) + g(p(1))(0)"),
						a.TermAs[Fun[point, Real]]("λp:(num → real). f(p(0))(0)"))))
			yShift := a.Have(
				"the second coordinate shifted by the vertical discrepancy is continuous",
				"continuous_map(«Q», real_topology, «dy»)",
				ByArith(
					topology,
					fPath,
					gPath,
					At(pathCoordinate, f, zero, one),
					At(pathCoordinate, g, one, one),
					euclidean_topology.CoordinateContinuous.At(two, one),
					continuous.FromSubtopology.At(
						plane, line, a.TermAs[Fun[point, Real]]("λp:(num → real). p(1)"), cube),
					real_valued.ContinuousRealAdd.At(square, a.TermAs[Fun[point, Real]]("λp:(num → real). p(1)"),
						a.TermAs[Fun[point, Real]]("λp:(num → real). f(p(0))(1)")),
					real_valued.ContinuousRealSub.At(
						square,
						a.TermAs[Fun[point, Real]]("λp:(num → real). p(1) + f(p(0))(1)"),
						a.TermAs[Fun[point, Real]]("λp:(num → real). g(p(1))(1)"))))
			mapContinuous := a.Have(
				"clipping the two shifted coordinates gives a continuous map into the plane",
				"continuous_map(«Q», euclidean_topology(2), «push»)",
				By(
					xShift,
					yShift,
					preserves,
					At(clipAfter, square, a.TermAs[Fun[point, Real]]("«dx»")),
					At(clipAfter, square, a.TermAs[Fun[point, Real]]("«dy»")),
					At(pairContinuous, a.TermAs[Fun[point, Real]]("λp:(num → real). «clip»(«dx»(p))"),
						a.TermAs[Fun[point, Real]]("λp:(num → real). «clip»(«dy»(p))"))))
			a.Show(
				"Brouwer fixes a pair of times under this map",
				By(
					preserves,
					mapContinuous,
					euclidean_topology.BrouwerCube.At(two, a.TermAs[Fun2[point, Nat, Real]]("«push»"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			l, r, b, t *Expr[Real],
			f, g *Expr[Fun[Real, point]],
			fPath, gPath, fInStrip, gInStrip, fStartsLeft, fEndsRight, gStartsBottom, gEndsTop Fact,
		) {
			zero, one, two := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("2")
			zeroR, oneR := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			unit := a.TermAs[Set[Set[Real]]]("«I»")
			p, fixed := a.ObtainAs[point](
				"choose the fixed pair of times",
				"∃p:(num → real). p ∈ unit_cube(2) ∧ «push»(p) = p",
				By(fPath, gPath, At(fixedTimes, f, g)))
			σ, τ := a.TermAs[Real]("p(0)"), a.TermAs[Real]("p(1)")
			bounds := a.Have(
				"the two times lie in the unit interval",
				"&0 ≤ p(0) ∧ p(0) ≤ &1 ∧ &0 ≤ p(1) ∧ p(1) ≤ &1",
				ByArith(
					fixed,
					At(squareCoordinate, p, zero),
					At(squareCoordinate, p, one),
					real_topology.ClosedIntervalMembership.At(σ, zeroR, oneR),
					real_topology.ClosedIntervalMembership.At(τ, zeroR, oneR)))
			pointwise := a.Have(
				"the fixed point equation holds coordinate by coordinate",
				"∀i:num. «push»(p, i) = p(i)",
				By(fixed))
			clipped := a.Have(
				"the clipped shifts return the two times",
				"«clip»(«dx»(p)) = p(0) ∧ «clip»(«dy»(p)) = p(1)",
				ByArith(pointwise.At(zero), pointwise.At(one)))
			xSigns := a.Have(
				"at the left and right edges the horizontal shift points into the time interval",
				"(p(0) = &0 ⇒ &0 ≤ g(p(1))(0) - f(p(0))(0)) ∧ (p(0) = &1 ⇒ g(p(1))(0) - f(p(0))(0) ≤ &0)",
				ByArith(bounds, gInStrip.At(τ), fStartsLeft, fEndsRight))
			ySigns := a.Have(
				"at the bottom and top edges the vertical shift points into the time interval",
				"(p(1) = &0 ⇒ &0 ≤ f(p(0))(1) - g(p(1))(1)) ∧ (p(1) = &1 ⇒ f(p(0))(1) - g(p(1))(1) ≤ &0)",
				ByArith(bounds, fInStrip.At(σ), gStartsBottom, gEndsTop))
			coordinates := a.Have(
				"the two shifts vanish, so the paths agree in both coordinates",
				"f(p(0))(0) = g(p(1))(0) ∧ f(p(0))(1) = g(p(1))(1)",
				ByArith(
					clipped,
					xSigns,
					ySigns,
					At(zeroShift, σ, a.TermAs[Real]("g(p(1))(0) - f(p(0))(0)")),
					At(zeroShift, τ, a.TermAs[Real]("f(p(0))(1) - g(p(1))(1)"))))
			points := a.Have(
				"each path takes its value at the fixed time in the plane",
				"f(p(0)) ∈ ⋃euclidean_topology(2) ∧ g(p(1)) ∈ ⋃euclidean_topology(2)",
				By(
					bounds,
					fPath,
					gPath,
					path_connected.UnitIntervalPoints.At(σ),
					path_connected.UnitIntervalPoints.At(τ),
					path_connected.PathInDef.At(plane, f),
					path_connected.PathInDef.At(plane, g),
					continuous.ContinuousMap.At(unit, plane, f),
					continuous.ContinuousMap.At(unit, plane, g)))
			vectors := a.Have(
				"the values of the paths are two-dimensional vectors",
				"vec⟨2⟩(f(p(0))) ∧ vec⟨2⟩(g(p(1)))",
				BySets(points, euclidean_topology.EuclideanSpace.At(two)))
			meeting := a.Have(
				"the values at the fixed times are equal",
				"f(p(0)) = g(p(1))",
				Funext(),
				Derive(func(k *Argument) {
					k.Fix("i")
					k.Cases(k.Term("2 ≤ i"))
					k.When(
						"both vectors have zero in a tail coordinate",
						func(c *Argument, tail Fact) {
							c.Show(
								"the padded entries coincide",
								By(
									tail,
									vectors,
									At(vec_space.VecDef, zeroR, two, c.TermAs[point]("f(p(0))")),
									At(vec_space.VecDef, zeroR, two, c.TermAs[point]("g(p(1))"))))
						})
					k.Otherwise(
						"the coordinate is one of the two active coordinates",
						func(c *Argument, active Fact) {
							which := c.Have(
								"the index is zero or one",
								"i = 0 ∨ i = 1",
								ByArith(active))
							c.Show(
								"both active coordinates agree",
								By(Normalized, which, coordinates))
						})
				}))
			a.Take(σ)
			a.Take(τ)
			a.Show(
				"the fixed times witness the meeting of the paths",
				By(bounds, meeting))
		})
	}),
})}

// PathConnectedRectangleCrossing — a path-connected set in the horizontal
// strip of a rectangle that meets its left and right sides intersects a
// path-connected set in its vertical strip that meets its bottom and top
// sides. Paths through the two sets between those side points meet by
// RectangleCrossing.
var PathConnectedRectangleCrossing = pathConnectedRectangleCrossingThm{family.Add(registry.ProofEntry{
	Name: "PathConnectedRectangleCrossing",
	Key:  "prop_1cf8513eb935c359",
	Build: family.Theorem(Statement{
		Binders: "∀l r b t:real. ∀h v:set(num → real). ∀hl hr vb vt:(num → real).",
		Hypotheses: []string{
			"h ⊆ «horizontal strip»",
			"v ⊆ «vertical strip»",
			"path_connected_in(euclidean_topology(2), h)",
			"path_connected_in(euclidean_topology(2), v)",
			"hl ∈ h",
			"hr ∈ h",
			"vb ∈ v",
			"vt ∈ v",
			"hl(0) = l",
			"hr(0) = r",
			"vb(1) = b",
			"vt(1) = t",
		},
		Conclusion: "h ∩ v ≠ ∅",
		Abbrev: Abbrev{
			{Name: "horizontal strip", Text: "{z:(num → real) | b ≤ z(1) ∧ z(1) ≤ t}"},
			{Name: "vertical strip", Text: "{z:(num → real) | l ≤ z(0) ∧ z(0) ≤ r}"},
		},
	},
		func(
			a *Argument,
			l, r, b, t *Expr[Real],
			h, v *Expr[Set[Fun[Nat, Real]]],
			hl, hr, vb, vt *Arrow[Nat, Real],
			h2 Fact,
		) {
			sides := a.Conjuncts(
				h2,
				"h ⊆ «horizontal strip»",
				"v ⊆ «vertical strip»",
				"path_connected_in(euclidean_topology(2), h)",
				"path_connected_in(euclidean_topology(2), v)",
				"hl ∈ h",
				"hr ∈ h",
				"vb ∈ v",
				"vt ∈ v",
				"hl(0) = l",
				"hr(0) = r",
				"vb(1) = b",
				"vt(1) = t")
			leftToRight, horizontal := a.ObtainAs[Fun[Real, Fun[Nat, Real]]](
				"Take a path from left to right",
				"∃p:(real → num → real). "+
					"    path_in(euclidean_topology(2), p) ∧ image(p, ⟦&0, &1⟧) ⊆ h ∧ p(&0) = hl ∧ p(&1) = hr",
				By(
					sides[2],
					sides[4],
					sides[5],
					At(
						path_connected.PathConnectedInDef.Inst[Fun[Nat, Real]](),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
						h)),
			)
			bottomToTop, vertical := a.ObtainAs[Fun[Real, Fun[Nat, Real]]](
				"Take a path from bottom to top",
				"∃p:(real → num → real). "+
					"    path_in(euclidean_topology(2), p) ∧ image(p, ⟦&0, &1⟧) ⊆ v ∧ p(&0) = vb ∧ p(&1) = vt",
				By(
					sides[3],
					sides[6],
					sides[7],
					At(
						path_connected.PathConnectedInDef.Inst[Fun[Nat, Real]](),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
						v)),
			)
			horizontalPath := a.Conjuncts(
				horizontal,
				"path_in(euclidean_topology(2), p₀)",
				"image(p₀, ⟦&0, &1⟧) ⊆ h",
				"p₀(&0) = hl",
				"p₀(&1) = hr")
			verticalPath := a.Conjuncts(
				vertical,
				"path_in(euclidean_topology(2), p₁)",
				"image(p₁, ⟦&0, &1⟧) ⊆ v",
				"p₁(&0) = vb",
				"p₁(&1) = vt")
			horizontalInStrip := a.Have(
				"The left-to-right path stays in the horizontal strip",
				"image(p₀, ⟦&0, &1⟧) ⊆ «horizontal strip»",
				BySets(horizontalPath[1], sides[0]),
			)
			horizontalBounds := a.Have(
				"The left-to-right path stays between the bottom and the top",
				"∀q:real. &0 ≤ q ∧ q ≤ &1 ⇒ b ≤ p₀(q, 1) ∧ p₀(q, 1) ≤ t",
				Derive(func(c *Argument) {
					c.Fix("q")
					time := c.Assume()
					inInterval := c.Have(
						"The parameter lies in the unit interval",
						"q ∈ ⟦&0, &1⟧",
						By(time),
					)
					onPath := c.Have(
						"The value belongs to the left-to-right path",
						"p₀(q) ∈ image(p₀, ⟦&0, &1⟧)",
						By(inInterval, set_basic.InImage),
					)
					inStrip := c.Have(
						"The value lies in the horizontal strip",
						"p₀(q) ∈ «horizontal strip»",
						BySets(onPath, horizontalInStrip),
					)
					c.Show(
						"Read the vertical bounds at this point",
						By(inStrip),
					)
				}),
			)
			verticalInStrip := a.Have(
				"The bottom-to-top path stays in the vertical strip",
				"image(p₁, ⟦&0, &1⟧) ⊆ «vertical strip»",
				BySets(verticalPath[1], sides[1]),
			)
			verticalBounds := a.Have(
				"The bottom-to-top path stays between the left and the right",
				"∀q:real. &0 ≤ q ∧ q ≤ &1 ⇒ l ≤ p₁(q, 0) ∧ p₁(q, 0) ≤ r",
				Derive(func(c *Argument) {
					c.Fix("q")
					time := c.Assume()
					inInterval := c.Have(
						"The parameter lies in the unit interval",
						"q ∈ ⟦&0, &1⟧",
						By(time),
					)
					onPath := c.Have(
						"The value belongs to the bottom-to-top path",
						"p₁(q) ∈ image(p₁, ⟦&0, &1⟧)",
						By(inInterval, set_basic.InImage),
					)
					inStrip := c.Have(
						"The value lies in the vertical strip",
						"p₁(q) ∈ «vertical strip»",
						BySets(onPath, verticalInStrip),
					)
					c.Show(
						"Read the horizontal bounds at this point",
						By(inStrip),
					)
				}),
			)
			startsLeft := a.Have(
				"The horizontal path starts on the left",
				"p₀(&0, 0) = l",
				By(Normalized, horizontalPath[2], sides[8]),
			)
			endsRight := a.Have(
				"The horizontal path ends on the right",
				"p₀(&1, 0) = r",
				By(Normalized, horizontalPath[3], sides[9]),
			)
			startsBelow := a.Have(
				"The vertical path starts at the bottom",
				"p₁(&0, 1) = b",
				By(Normalized, verticalPath[2], sides[10]),
			)
			endsAbove := a.Have(
				"The vertical path ends at the top",
				"p₁(&1, 1) = t",
				By(Normalized, verticalPath[3], sides[11]),
			)
			_, _, crossing := a.Obtain2(
				"The two paths meet inside the rectangle",
				"∃s t:real. &0 ≤ s ∧ s ≤ &1 ∧ &0 ≤ t ∧ t ≤ &1 ∧ p₀(s) = p₁(t)",
				By(
					horizontalBounds,
					verticalBounds,
					startsLeft,
					endsRight,
					startsBelow,
					endsAbove,
					horizontalPath[0],
					verticalPath[0],
					RectangleCrossing.At(l, r, b, t, leftToRight, bottomToTop)),
			)
			crossingParameters := a.Conjuncts(
				crossing,
				"&0 ≤ s₀",
				"s₀ ≤ &1",
				"&0 ≤ t₁",
				"t₁ ≤ &1",
				"p₀(s₀) = p₁(t₁)")
			horizontalTime := a.Have(
				"The horizontal parameter belongs to the unit interval",
				"s₀ ∈ ⟦&0, &1⟧",
				By(crossingParameters[0], crossingParameters[1]),
			)
			onHorizontalPath := a.Have(
				"The point belongs to the first path",
				"p₀(s₀) ∈ image(p₀, ⟦&0, &1⟧)",
				By(horizontalTime, set_basic.InImage),
			)
			inHorizontalSet := a.Have(
				"The point belongs to the horizontal set",
				"p₀(s₀) ∈ h",
				BySets(onHorizontalPath, horizontalPath[1]),
			)
			verticalTime := a.Have(
				"The vertical parameter belongs to the unit interval",
				"t₁ ∈ ⟦&0, &1⟧",
				By(crossingParameters[2], crossingParameters[3]),
			)
			onVerticalPath := a.Have(
				"The point belongs to the second path",
				"p₁(t₁) ∈ image(p₁, ⟦&0, &1⟧)",
				By(verticalTime, set_basic.InImage),
			)
			inVerticalSet := a.Have(
				"The point belongs to the vertical set",
				"p₁(t₁) ∈ v",
				BySets(onVerticalPath, verticalPath[1]),
			)
			a.Show(
				"The crossing point belongs to both sets",
				BySets(inHorizontalSet, inVerticalSet, crossingParameters[4]),
			)
		}),
})}

// ClosedBarrierMeetsRegion — a path-connected region within a rectangle
// whose closure meets both vertical sides must meet a closed path-connected
// set joining the horizontal sides, provided the side contacts avoid that set.
// Each contact has a ball missing the closed set, and a short segment in that
// ball attaches the contact to the region, so the crossing lies on the path
// within the region.
var ClosedBarrierMeetsRegion = closedBarrierMeetsRegionThm{family.Add(registry.ProofEntry{
	Name: "ClosedBarrierMeetsRegion",
	Key:  "prop_1861398d82115aaf",
	Build: family.Sections(Statement{
		Binders: "∀l r b t:real. ∀w p:set(num → real). ∀a e:(num → real).",
		Hypotheses: []string{
			"w ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"p ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"closed_in(euclidean_topology(2), p)",
			"path_connected_in(euclidean_topology(2), w)",
			"path_connected_in(euclidean_topology(2), p)",
			"a ∈ closure(euclidean_topology(2), w)",
			"e ∈ closure(euclidean_topology(2), w)",
			"a ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"e ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"a ∉ p",
			"e ∉ p",
			"a(0) = l",
			"e(0) = r",
			"∃x y:(num → real). x ∈ p ∧ y ∈ p ∧ x(1) = b ∧ y(1) = t",
		},
		Conclusion: "w ∩ p ≠ ∅",
		Abbrev: Abbrev{
			{Name: "segment", Text: "λa:(num → real). λx:(num → real). λs:real. a + s • (x - a)"},
			{Name: "around", Text: "λc:(num → real). λρ:real. " +
				"    {z:(num → real) | vec⟨2⟩(z) ∧ dist⟨2⟩(c, z) < ρ}"},
			{Name: "nearby", Text: "λc:(num → real). λρ:real. " +
				"    {z:(num → real) | z ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ ‖z - c‖_2 < ρ}"},
			{Name: "join", Text: "λf:(real → num → real). λg:(real → num → real). λs:real. " +
				"    COND(s ≤ &1 / &2, f(&2 * s), g(&2 * s - &1))"},
			{Name: "enlarged region", Text: "w ∪ («coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p)"},
			{Name: "prefix", Text: "«join»(f, h)"},
			{Name: "horizontal", Text: "«join»(«prefix», k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		type path = Fun[Real, point]
		interpolate := ctx.Lemma(Statement{
			Binders:    "∀m n a x s:real.",
			Hypotheses: []string{"m ≤ a", "a ≤ n", "m ≤ x", "x ≤ n", "&0 ≤ s", "s ≤ &1"},
			Conclusion: "m ≤ a + s * (x - a) ∧ a + s * (x - a) ≤ n",
		}, func(
			arg *Argument,
			m, n, a, x, s *Expr[Real],
			aAbove, aBelow, xAbove, xBelow, sAbove, sBelow Fact,
		) {
			arg.Show(
				"the convex combination lies between the common bounds",
				ByArith(aAbove, aBelow, xAbove, xBelow, sAbove, sBelow))
		})
		nearbySegment := ctx.Lemma(Statement{
			Binders: "∀l r b t:real. ∀c a x:(num → real). ∀ρ:real.",
			Hypotheses: []string{
				"a ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				"x ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				"‖a - c‖_2 < ρ",
				"‖x - c‖_2 < ρ",
			},
			Conclusion: "path_in(euclidean_topology(2), «segment»(a, x)) ∧ " +
				"image(«segment»(a, x), ⟦&0, &1⟧) ⊆ «nearby»(c, ρ) ∧ " +
				"«segment»(a, x, &0) = a ∧ " +
				"«segment»(a, x, &1) = x",
		}, func(
			arg *Argument,
			l, r, b, t *Expr[Real],
			c, a, x *Expr[point],
			ρ *Expr[Real],
			aIn, xIn, aNear, xNear Fact,
		) {
			two := arg.TermAs[Nat]("2")
			zero, one := arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")
			bounds := arg.Have(
				"both endpoints are vectors within the coordinate bounds",
				"vec⟨2⟩(a) ∧ "+
					"l ≤ a(0) ∧ "+
					"a(0) ≤ r ∧ "+
					"b ≤ a(1) ∧ "+
					"a(1) ≤ t ∧ "+
					"vec⟨2⟩(x) ∧ "+
					"l ≤ x(0) ∧ "+
					"x(0) ≤ r ∧ "+
					"b ≤ x(1) ∧ "+
					"x(1) ≤ t",
				BySets(aIn, xIn))
			inside := arg.Have(
				"every point of the segment is in the rectangle and within the given radius",
				Statement{
					Binders:    "∀s:real.",
					Hypotheses: []string{"s ∈ ⟦&0, &1⟧"},
					Conclusion: "«segment»(a, x, s) ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ ‖«segment»(a, x, s) - c‖_2 < ρ",
				},
				Derive(func(k *Argument) {
					s := k.FixAs[Real]("s")
					inInterval := k.Assume()
					time := k.Have(
						"the interpolation weight lies between zero and one",
						"&0 ≤ s ∧ s ≤ &1",
						By(inInterval, real_topology.ClosedIntervalMembership.At(s, zero, one)))
					vector := k.Have(
						"the difference, its scalar multiple, and the sum are vectors",
						"vec⟨2⟩(«segment»(a, x, s))",
						By(
							bounds,
							At(vec_space.VecSub.Read(real_ring.CommRing), two, x, a),
							At(vec_space.VecSmul.Read(real_ring.CommRing), two, s, k.TermAs[point]("x - a")),
							At(vec_space.VecAdd.Read(real_ring.CommRing), two, a, k.TermAs[point]("s • (x - a)"))))
					coordinates := k.Have(
						"both active coordinates are interpolations within their respective bounds",
						"l ≤ «segment»(a, x, s, 0) ∧ "+
							"«segment»(a, x, s, 0) ≤ r ∧ "+
							"b ≤ «segment»(a, x, s, 1) ∧ "+
							"«segment»(a, x, s, 1) ≤ t",
						Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
						By(
							bounds,
							time,
							At(interpolate, l, r, k.TermAs[Real]("a(0)"), k.TermAs[Real]("x(0)"), s),
							At(interpolate, b, t, k.TermAs[Real]("a(1)"), k.TermAs[Real]("x(1)"), s)))
					norm := k.Have(
						"the norm bound holds along the segment",
						"‖«segment»(a, x, s) - c‖_2 < ρ",
						By(time, aNear, xNear, At(euclidean.SegmentInBall, two, c, a, x, ρ, s)))
					k.Show(
						"the point lies in the rectangle and the ball",
						BySets(vector, coordinates, norm))
				}))
			rangeBound := arg.Have(
				"the path image stays in the part of the rectangle within the radius",
				"image(«segment»(a, x), ⟦&0, &1⟧) ⊆ «nearby»(c, ρ)",
				BySets(inside))
			arg.Show(
				"the straight path has the stated endpoints and image bound",
				By(bounds, rangeBound, At(euclidean_topology.SegmentPath, two, a, x)))
		})
		attach := ctx.Lemma(Statement{
			Binders: "∀l r b t:real. ∀w p:set(num → real). ∀a:(num → real).",
			Hypotheses: []string{
				"w ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				"closed_in(euclidean_topology(2), p)",
				"a ∈ closure(euclidean_topology(2), w)",
				"a ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				"a ∉ p",
			},
			Conclusion: "∃x:(num → real). ∃f g:(real → num → real). " +
				"    x ∈ w ∧ " +
				"    path_in(euclidean_topology(2), f) ∧ " +
				"    path_in(euclidean_topology(2), g) ∧ " +
				"    image(f, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ " +
				"    image(g, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ " +
				"    f(&0) = a ∧ " +
				"    f(&1) = x ∧ " +
				"    g(&0) = x ∧ " +
				"    g(&1) = a",
		}, func(
			arg *Argument,
			l, r, b, t *Expr[Real],
			w, p *Expr[Set[point]],
			a *Expr[point],
			regionInside, closedP, contact, aInside, aOutside Fact,
		) {
			plane := arg.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			two := arg.TermAs[Nat]("2")
			topology := euclidean_topology.EuclideanTopology.At(two)
			vector := arg.Have(
				"the contact point is a vector of the plane",
				"vec⟨2⟩(a) ∧ a ∈ ⋃euclidean_topology(2)",
				BySets(aInside, euclidean_topology.EuclideanSpace.At(two)))
			u, complement := arg.LetAs[Set[point]]("u", "⋃euclidean_topology(2) ∖ p")
			open := arg.Have(
				"the complement of the closed barrier is open",
				"u ∈ euclidean_topology(2)",
				By(Normalized, complement, closedP, topological_space.ClosedInDef))
			separated := arg.Have(
				"the complement contains the contact point and misses the barrier",
				"a ∈ u ∧ u ∩ p = ∅",
				BySets(complement, vector, aOutside))
			ρ, radius := arg.ObtainAs[Real](
				"take a positive radius of a ball within that neighbourhood",
				"∃ρ:real. &0 < ρ ∧ (∀z:(num → real). vec⟨2⟩(z) ∧ dist⟨2⟩(a, z) < ρ ⇒ z ∈ u)",
				By(open, separated, euclidean_topology.OpenIff.At(two, u)))
			ballOpen := arg.Have(
				"the ball is open",
				"«around»(a, ρ) ∈ euclidean_topology(2)",
				By(vector, At(euclidean_topology.BallOpen, two, a, ρ)))
			zeroDistance := arg.Have(
				"the centre has distance zero from itself",
				"dist⟨2⟩(a, a) = &0",
				By(vector, At(euclidean.DistEqZero, two, a, a)))
			centre := arg.Have(
				"the positive-radius ball contains its centre",
				"a ∈ «around»(a, ρ)",
				BySets(vector, radius, zeroDistance))
			carrier := arg.Have(
				"the region lies in the carrier of the plane",
				"w ⊆ ⋃euclidean_topology(2)",
				BySets(regionInside, euclidean_topology.EuclideanSpace.At(two)))
			meets := arg.Have(
				"the open ball around the closure point meets the region",
				"«around»(a, ρ) ∩ w ≠ ∅",
				By(
					topology,
					carrier,
					contact,
					ballOpen,
					centre,
					topological_space.ClosurePointwise.At(plane, w, a)))
			x, member := arg.ObtainAs[point](
				"choose a point of the region in the ball",
				"∃x:(num → real). x ∈ w ∧ x ∈ «around»(a, ρ)",
				BySets(meets))
			closePoint := arg.Have(
				"the chosen point is a vector within the rectangle and the radius",
				"x ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ vec⟨2⟩(x) ∧ dist⟨2⟩(a, x) < ρ",
				BySets(member, regionInside))
			norms := arg.Have(
				"the two endpoints lie within the radius in the norm spelling",
				"‖a - a‖_2 < ρ ∧ ‖x - a‖_2 < ρ",
				By(
					zeroDistance,
					radius,
					closePoint,
					At(euclidean.VecDistDef, two, a, a),
					At(euclidean.VecDistDef, two, x, a),
					At(euclidean.DistSym, two, a, x)))
			inNeighbourhood := arg.Have(
				"every point of the nearby part of the rectangle lies in the disjoint neighbourhood",
				"∀z:(num → real). z ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ ‖z - a‖_2 < ρ ⇒ z ∈ u",
				Derive(func(k *Argument) {
					z := k.FixAs[point]("z")
					near := k.Assume()
					k.Show(
						"the distance bound puts the vector in the ball",
						BySets(near, radius, At(euclidean.VecDistDef, two, z, a), At(euclidean.DistSym, two, a, z)))
				}))
			avoids := arg.Have(
				"the nearby part of the rectangle avoids the closed barrier",
				"«nearby»(a, ρ) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p",
				BySets(inNeighbourhood, separated))
			arg.Take(x)
			arg.Take(arg.TermAs[path]("«segment»(a, x)"))
			arg.Take(arg.TermAs[path]("«segment»(x, a)"))
			nearby := arg.TermAs[Set[point]]("«nearby»(a, ρ)")
			avoiding := arg.TermAs[Set[point]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p")
			arg.Show(
				"the straight segments in either direction stay within the rectangle and avoid the barrier",
				By(
					aInside,
					member,
					closePoint,
					norms,
					avoids,
					At(nearbySegment, l, r, b, t, a, a, x, ρ),
					At(nearbySegment, l, r, b, t, a, x, a, ρ),
					set_order.SubsetTrans.At(
						arg.TermAs[Set[point]]("image(«segment»(a, x), ⟦&0, &1⟧)"), nearby, avoiding),
					set_order.SubsetTrans.At(
						arg.TermAs[Set[point]]("image(«segment»(x, a), ⟦&0, &1⟧)"), nearby, avoiding)))
		})
		joinWithin := ctx.Lemma(Statement{
			Binders: "∀s:set(num → real). ∀f g:(real → num → real).",
			Hypotheses: []string{
				"path_in(euclidean_topology(2), f)", "path_in(euclidean_topology(2), g)",
				"image(f, ⟦&0, &1⟧) ⊆ s", "image(g, ⟦&0, &1⟧) ⊆ s", "f(&1) = g(&0)",
			},
			Conclusion: "path_in(euclidean_topology(2), «join»(f, g)) ∧ " +
				"image(«join»(f, g), ⟦&0, &1⟧) ⊆ s ∧ " +
				"«join»(f, g, &0) = f(&0) ∧ " +
				"«join»(f, g, &1) = g(&1)",
		}, func(
			arg *Argument,
			s *Expr[Set[point]],
			f, g *Expr[path],
			first, second, firstInside, secondInside, joins Fact,
		) {
			plane := arg.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			joined := arg.TermAs[path]("«join»(f, g)")
			firstImage := arg.TermAs[Set[point]]("image(f, ⟦&0, &1⟧)")
			secondImage := arg.TermAs[Set[point]]("image(g, ⟦&0, &1⟧)")
			inside := arg.Have(
				"the joined path stays in the union of the two images",
				"image(«join»(f, g), ⟦&0, &1⟧) ⊆ s",
				By(
					firstInside,
					secondInside,
					path_connected.PathJoinImage.At(f, g),
					set_order.UnionSubset.At(firstImage, secondImage, s),
					set_order.SubsetTrans.At(arg.TermAs[Set[point]]("image(«join»(f, g), ⟦&0, &1⟧)"),
						arg.TermAs[Set[point]]("image(f, ⟦&0, &1⟧) ∪ image(g, ⟦&0, &1⟧)"), s)))
			arg.Show(
				"joining at the common endpoint gives a path with the two outer endpoints",
				By(
					first,
					second,
					joins,
					inside,
					path_connected.PathJoin.At(plane, f, g),
					path_connected.PathJoinEnds.At(f, g, joined)))
		})
		coordinates := ctx.Lemma(Statement{
			Binders:    "∀l r b t:real. ∀f:(real → num → real).",
			Hypotheses: []string{"image(f, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)"},
			Conclusion: "∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ l ≤ f(s)(0) ∧ f(s)(0) ≤ r ∧ b ≤ f(s)(1) ∧ f(s)(1) ≤ t",
		}, func(arg *Argument, l, r, b, t *Expr[Real], f *Expr[path], imageInside Fact) {
			arg.Fix("s")
			inInterval := arg.Assume()
			arg.Show(
				"a path value at a time in the unit interval lies within the coordinate bounds",
				BySets(imageInside, inInterval))
		})
		return ctx.Theorem(headline, func(arg *Argument, l, r, b, t *Expr[Real], w, p *Expr[Set[point]], a, e *Expr[point],
			regionInside, barrierInside, closedP, regionPaths, barrierPaths, leftClosure, rightClosure,
			leftInside, rightInside, leftOutside, rightOutside, leftSide, rightSide, verticalEnds Fact) {
			plane := arg.TermAs[Set[Set[point]]]("euclidean_topology(2)")
			zero, one := arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")
			enlarged := arg.TermAs[Set[point]]("«enlarged region»")
			avoiding := arg.TermAs[Set[point]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p")
			rectangle := arg.TermAs[Set[point]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧)")
			_, f, _, left := arg.Obtain3As[point, path, path](
				"attach the left contact to a point x of the region",
				"∃x:(num → real). ∃f g:(real → num → real). "+
					"    x ∈ w ∧ "+
					"    path_in(euclidean_topology(2), f) ∧ "+
					"    path_in(euclidean_topology(2), g) ∧ "+
					"    image(f, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ "+
					"    image(g, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ "+
					"    f(&0) = a ∧ "+
					"    f(&1) = x ∧ "+
					"    g(&0) = x ∧ "+
					"    g(&1) = a",
				By(regionInside, closedP, leftClosure, leftInside, leftOutside, At(attach, l, r, b, t, w, p, a)))
			_, _, k, right := arg.Obtain3As[point, path, path](
				"attach a point y of the region to the right contact",
				"∃y:(num → real). ∃j k:(real → num → real). "+
					"    y ∈ w ∧ "+
					"    path_in(euclidean_topology(2), j) ∧ "+
					"    path_in(euclidean_topology(2), k) ∧ "+
					"    image(j, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ "+
					"    image(k, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p ∧ "+
					"    j(&0) = e ∧ "+
					"    j(&1) = y ∧ "+
					"    k(&0) = y ∧ "+
					"    k(&1) = e",
				By(regionInside, closedP, rightClosure, rightInside, rightOutside, At(attach, l, r, b, t, w, p, e)))
			h, middle := arg.ObtainAs[path](
				"join x to y by a path entirely within the region",
				"∃h:(real → num → real). "+
					"    path_in(euclidean_topology(2), h) ∧ image(h, ⟦&0, &1⟧) ⊆ w ∧ h(&0) = x ∧ h(&1) = y",
				By(left, right, regionPaths, path_connected.PathConnectedInDef.At(plane, w)))
			pieces := arg.Have(
				"the region and the part of the rectangle outside the barrier lie in the enlarged region",
				"w ⊆ «enlarged region» ∧ («coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ p) ⊆ «enlarged region»",
				BySets())
			ranges := arg.Have(
				"all three path pieces stay in the enlarged region",
				"image(f, ⟦&0, &1⟧) ⊆ «enlarged region» ∧ "+
					"image(h, ⟦&0, &1⟧) ⊆ «enlarged region» ∧ "+
					"image(k, ⟦&0, &1⟧) ⊆ «enlarged region»",
				By(
					left,
					right,
					middle,
					pieces,
					set_order.SubsetTrans.At(arg.TermAs[Set[point]]("image(f, ⟦&0, &1⟧)"), avoiding, enlarged),
					set_order.SubsetTrans.At(arg.TermAs[Set[point]]("image(h, ⟦&0, &1⟧)"), w, enlarged),
					set_order.SubsetTrans.At(arg.TermAs[Set[point]]("image(k, ⟦&0, &1⟧)"), avoiding, enlarged)))
			leftLink := arg.Have(
				"the first two path pieces meet at x",
				"f(&1) = h(&0)",
				By(left, middle))
			prefix := arg.TermAs[path]("«prefix»")
			firstTwo := arg.Have(
				"join the first two pieces to get a path from a to y",
				"path_in(euclidean_topology(2), «prefix») ∧ "+
					"image(«prefix», ⟦&0, &1⟧) ⊆ «enlarged region» ∧ "+
					"«join»(f, h, &0) = a ∧ "+
					"«join»(f, h, &1) = y",
				By(ranges, left, middle, leftLink, At(joinWithin, enlarged, f, h)))
			rightLink := arg.Have(
				"the last path starts where the first two pieces end",
				"«join»(f, h, &1) = k(&0)",
				By(firstTwo, right))
			horizontal := arg.TermAs[path]("«horizontal»")
			horizontalFacts := arg.Have(
				"the entire horizontal path goes from a to e within the enlarged region",
				"path_in(euclidean_topology(2), «horizontal») ∧ "+
					"image(«horizontal», ⟦&0, &1⟧) ⊆ «enlarged region» ∧ "+
					"«join»(«prefix», k, &0) = a ∧ "+
					"«join»(«prefix», k, &1) = e",
				By(ranges, firstTwo, right, rightLink, At(joinWithin, enlarged, prefix, k)))
			_, _, ends := arg.Unpack2As[point, point](verticalEnds, "bottom", "top")
			v, verticalFacts := arg.ObtainAs[path](
				"join the two horizontal-side contacts by a path in the barrier",
				"∃v:(real → num → real). "+
					"    path_in(euclidean_topology(2), v) ∧ image(v, ⟦&0, &1⟧) ⊆ p ∧ v(&0) = bottom ∧ v(&1) = top",
				By(barrierPaths, ends, path_connected.PathConnectedInDef.At(plane, p)))
			enlargedInside := arg.Have(
				"the enlarged region stays inside the rectangle",
				"«enlarged region» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				BySets(regionInside))
			pathRanges := arg.Have(
				"both crossing paths stay in the rectangle",
				"image(«horizontal», ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ "+
					"image(v, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				By(
					enlargedInside,
					barrierInside,
					horizontalFacts,
					verticalFacts,
					set_order.SubsetTrans.At(
						arg.TermAs[Set[point]]("image(«horizontal», ⟦&0, &1⟧)"), enlarged, rectangle),
					set_order.SubsetTrans.At(arg.TermAs[Set[point]]("image(v, ⟦&0, &1⟧)"), p, rectangle)))
			sides := arg.Have(
				"the paths start and end on their respective opposing sides",
				"«join»(«prefix», k, &0, 0) = l ∧ «join»(«prefix», k, &1, 0) = r ∧ v(&0)(1) = b ∧ v(&1)(1) = t",
				By(leftSide, rightSide, ends, horizontalFacts, verticalFacts))
			box := arg.Have(
				"the horizontal path stays between bottom and top, the vertical one between left and right",
				"(∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ b ≤ «join»(«prefix», k, s, 1) ∧ «join»(«prefix», k, s, 1) ≤ t) ∧ "+
					"(∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ l ≤ v(s)(0) ∧ v(s)(0) ≤ r)",
				By(pathRanges, At(coordinates, l, r, b, t, horizontal), At(coordinates, l, r, b, t, v)))
			α, β, meeting := arg.Obtain2As[Real, Real](
				"the horizontal and vertical paths meet at two times in the interval",
				"∃α β:real. &0 ≤ α ∧ α ≤ &1 ∧ &0 ≤ β ∧ β ≤ &1 ∧ «join»(«prefix», k, α) = v(β)",
				By(horizontalFacts, verticalFacts, sides, box, RectangleCrossing.At(l, r, b, t, horizontal, v)))
			images := arg.Have(
				"at those times the meeting point belongs to both path images",
				"«join»(«prefix», k, α) ∈ image(«horizontal», ⟦&0, &1⟧) ∧ v(β) ∈ image(v, ⟦&0, &1⟧)",
				SplitConj(
					Case(
						"use the time on the horizontal path",
						Simp(Fwd(set_basic.InImage)),
						Derive(func(z *Argument) {
							z.Take(α)
							z.Show(
								"the time lies in the interval",
								By(meeting, real_topology.ClosedIntervalMembership.At(α, zero, one)))
						})),
					Case(
						"use the time on the vertical path",
						Simp(Fwd(set_basic.InImage)),
						Derive(func(z *Argument) {
							z.Take(β)
							z.Show(
								"the time lies in the interval",
								By(meeting, real_topology.ClosedIntervalMembership.At(β, zero, one)))
						})),
				))
			locations := arg.Have(
				"the meeting point is in the enlarged region and the barrier",
				"«join»(«prefix», k, α) ∈ «enlarged region» ∧ v(β) ∈ p",
				By(
					images,
					horizontalFacts,
					verticalFacts,
					set_basic.SubsetDef.At(arg.TermAs[Set[point]]("image(«horizontal», ⟦&0, &1⟧)"), enlarged),
					set_basic.SubsetDef.At(arg.TermAs[Set[point]]("image(v, ⟦&0, &1⟧)"), p)))
			hit := arg.Have(
				"the shared point lies in the region since the attached pieces avoid the barrier",
				"«join»(«prefix», k, α) ∈ w ∩ p",
				BySets(locations, meeting))
			arg.Show(
				"the shared point witnesses the required intersection",
				By(hit, set_basic.MemberNotEmpty.At(arg.TermAs[Set[point]]("w ∩ p"))))
		})
	}),
})}
