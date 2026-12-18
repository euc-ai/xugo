// arc_complement.go — the plane less an arc is path connected, by Brouwer's theorem.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ArcComplementPathConnected — the complement of an arc in the plane is
// path-connected. The arc is a retract by Tietze extension. A component
// trapped in a square would give a plane map fixing the exterior but
// omitting a point, against Brouwer's theorem. Thus every component
// meets the path-connected exterior of a square enclosing the arc.
var ArcComplementPathConnected = arcComplementPathConnectedThm{family.Add(registry.ProofEntry{
	Name: "ArcComplementPathConnected",
	Key:  "prop_e8dd8509095a608a",
	Reading: "The homeomorphism with ⟦0, 1⟧ is load-bearing: a circle " +
		"separates the plane (JordanCurve). s ⊆ ℝ² makes the subspace's points s.",
	Build: family.Sections(Statement{
		Binders: "∀s:set(num → real).",
		Hypotheses: []string{
			"s ⊆ vec_plane",
			"homeomorphic(«I», subtopology(euclidean_topology(2), s))",
		},
		Conclusion: "path_connected_in(euclidean_topology(2), vec_plane ∖ s)",
		Abbrev: Abbrev{
			{Name: "clip", Text: "λt:real. max(&0, min(&1, t))"},
			{Name: "arcComplement", Text: "⋃euclidean_topology(2) ∖ s"},
			{Name: "component", Text: "λx:(num → real). " +
				"    path_component(subtopology(euclidean_topology(2), «arcComplement»), x)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			// Brouwer's theorem in the form the argument reads it: a continuous
			// map of the plane that fixes every point on or beyond the boundary of
			// the square of radius R hits every point strictly inside it. Carried
			// to the unit square, the map's discrepancy from z becomes a push whose
			// fixed point the map sends to z.
			hitsInterior := ctx.Lemma(Statement{
				Binders: "∀R:real. ∀z:(num → real). ∀q:((num → real) → num → real).",
				Hypotheses: []string{
					"&0 < R",
					"vec⟨2⟩(z)",
					"∀i:num. i < 2 ⇒ -R < z(i) ∧ z(i) < R",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), q)",
					"∀u:(num → real). vec⟨2⟩(u) ∧ (∃i:num. i < 2 ∧ (u(i) ≤ -R ∨ R ≤ u(i))) ⇒ q(u) = u",
				},
				Conclusion: "∃u:(num → real). vec⟨2⟩(u) ∧ q(u) = z",
				Abbrev: Abbrev{
					{Name: "centered", Text: "λp:(num → real). λi:num. COND(i < 2, &2 * R * p(i) - R, &0)"},
					{Name: "offset", Text: "λp:(num → real). λi:num. p(i) + (z(i) - q(«centered»(p))(i)) / (&2 * R)"},
					{Name: "push", Text: "λp:(num → real). λi:num. COND(i < 2, «clip»(«offset»(p)(i)), &0)"},
				},
			}, func(
				a *Argument,
				R *Expr[Real],
				z *Arrow[Nat, Real],
				q *Arrow2[point, Nat, Real],
				positive, zVector, zInside, qContinuous, qFixes Fact,
			) {
				two := a.TermAs[Nat]("2")
				zeroR, oneR := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
				plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				line := a.TermAs[Set[Set[Real]]]("real_topology")
				cube := a.TermAs[Set[point]]("unit_cube(2)")
				centered := a.TermAs[Fun2[point, Nat, Real]]("«centered»")
				push := a.TermAs[Fun2[point, Nat, Real]]("«push»")
				scale := a.TermAs[Real]("&2 * R")
				topology := a.Have(
					"the plane is a topological space",
					"is_topology(euclidean_topology(2))",
					By(euclidean_topology.EuclideanTopology))
				scalePositive := a.Have(
					"the scale 2R is positive",
					"&0 < &2 * R",
					ByArith(positive))
				centeredPadded := a.Have(
					"the centering vanishes from coordinate two on",
					"∀p:(num → real). vec⟨2⟩(«centered»(p))",
					Unfold(vec_space.VecDef),
					Derive(func(b *Argument) {
						b.Fix("p")
						b.Fix("i")
						tail := b.Assume()
						b.Show(
							"beyond the two active coordinates the centering is zero",
							ByArith(tail))
					}))
				pushPadded := a.Have(
					"push likewise vanishes from coordinate two on",
					"∀p:(num → real). vec⟨2⟩(«push»(p))",
					Unfold(vec_space.VecDef),
					Derive(func(b *Argument) {
						b.Fix("p")
						b.Fix("i")
						tail := b.Assume()
						b.Show(
							"beyond the two active coordinates push is zero",
							ByArith(tail))
					}))
				inSquare := a.Have(
					"push clamps the two active coordinates to the unit interval, so it maps into the unit square",
					"∀p:(num → real). «push»(p) ∈ unit_cube(2)",
					Derive(func(b *Argument) {
						p := b.FixAs[point]("p")
						clamped := b.Have(
							"each active coordinate of push lies in the unit interval",
							"∀i:num. i < 2 ⇒ &0 ≤ «push»(p, i) ∧ «push»(p, i) ≤ &1",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								active := c.Assume()
								c.Show(
									"the clamp lies between its bounds",
									ByArith(active, real_sup_inf.ClampRange.At(zeroR, oneR, c.TermAs[Real]("«offset»(p, i)"))))
							}))
						b.Show(
							"these are the conditions of the unit square",
							BySets(pushPadded.At(p), clamped, euclidean_topology.UnitCubeDef.At(two)))
					}))
				centeredContinuous := a.Have(
					"the centering p ↦ 2R·p − R is continuous, coordinate by coordinate",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), «centered»)",
					Derive(func(b *Argument) {
						affine := b.Have(
							"each active coordinate 2R·p(i) − R is continuous in p",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < 2"},
								Conclusion: "continuous_map(euclidean_topology(2), " +
									"    real_topology, " +
									"    λp:(num → real). «centered»(p, i))",
							},
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								active := c.Assume()
								scaled := c.Have(
									"2R·p(i) is a constant times a coordinate",
									"continuous_map(euclidean_topology(2), real_topology, λp:(num → real). &2 * R * p(i))",
									By(
										topology,
										real_valued.ContinuousRealConstant.At(plane, scale),
										euclidean_topology.CoordinateContinuous.At(two, i),
										real_valued.ContinuousRealMul.At(
											plane,
											c.TermAs[Fun[point, Real]]("λp:(num → real). &2 * R"),
											c.TermAs[Fun[point, Real]]("λp:(num → real). p(i)"))))
								c.Show(
									"less the constant R it stays continuous",
									By(
										active,
										topology,
										scaled,
										real_valued.ContinuousRealConstant.At(plane, R),
										real_valued.ContinuousRealSub.At(
											plane,
											c.TermAs[Fun[point, Real]]("λp:(num → real). &2 * R * p(i)"),
											c.TermAs[Fun[point, Real]]("λp:(num → real). R"))))
							}))
						b.Show(
							"a map into the plane with continuous coordinates is continuous",
							By(
								centeredPadded,
								affine,
								topology,
								euclidean_topology.ContinuousIffCoordinates.At(two, plane, centered)))
					}))
				followed := a.Have(
					"q after the centering is continuous",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), λp:(num → real). q(«centered»(p)))",
					By(
						qContinuous,
						centeredContinuous,
						continuous.Compose.At(plane, plane, centered, plane, q),
						functions.ComposeApply.At(q, centered)))
				pushContinuous := a.Have(
					"push is continuous, coordinate by coordinate",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), «push»)",
					Derive(func(b *Argument) {
						coordinates := b.Have(
							"each active coordinate of push is continuous",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < 2"},
								Conclusion: "continuous_map(euclidean_topology(2), real_topology, λp:(num → real). «push»(p, i))",
							},
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								active := c.Assume()
								observed := c.Have(
									"the i-th coordinate of q after the centering is continuous",
									"continuous_map(euclidean_topology(2), real_topology, λp:(num → real). q(«centered»(p), i))",
									By(
										followed,
										active,
										topology,
										euclidean_topology.ContinuousIffCoordinates.At(
											two, plane, c.TermAs[Fun2[point, Nat, Real]]("λp:(num → real). q(«centered»(p))"))))
								correction := c.Have(
									"so is the correction (z(i) − q(«centered»(p), i))/(2R), the scale being positive",
									"continuous_map(euclidean_topology(2), "+
										"    real_topology, "+
										"    λp:(num → real). (z(i) - q(«centered»(p), i)) / (&2 * R))",
									By(
										topology,
										observed,
										scalePositive,
										real_valued.ContinuousRealConstant.At(plane, c.TermAs[Real]("z(i)")),
										real_valued.ContinuousRealConstant.At(plane, scale),
										real_valued.ContinuousRealSub.At(
											plane,
											c.TermAs[Fun[point, Real]]("λp:(num → real). z(i)"),
											c.TermAs[Fun[point, Real]]("λp:(num → real). q(«centered»(p), i)")),
										real_valued.ContinuousRealDiv.At(
											plane,
											c.TermAs[Fun[point, Real]]("λp:(num → real). z(i) - q(«centered»(p), i)"),
											c.TermAs[Fun[point, Real]]("λp:(num → real). &2 * R"))))
								offset := c.Have(
									"and so is the offset p(i) plus the correction",
									"continuous_map(euclidean_topology(2), real_topology, λp:(num → real). «offset»(p, i))",
									By(
										topology,
										euclidean_topology.CoordinateContinuous.At(two, i),
										correction,
										real_valued.ContinuousRealAdd.At(
											plane,
											c.TermAs[Fun[point, Real]]("λp:(num → real). p(i)"),
											c.TermAs[Fun[point, Real]]("λp:(num → real). (z(i) - q(«centered»(p), i)) / (&2 * R)"))))
								offsetMap := c.TermAs[Fun[point, Real]]("λp:(num → real). «offset»(p, i)")
								clip := c.TermAs[Fun[Real, Real]]("«clip»")
								c.Show(
									"clamping the offset gives the active coordinate of push",
									By(
										active,
										offset,
										real_continuous.ClampContinuous.At(zeroR, oneR),
										continuous.Compose.At(plane, line, offsetMap, line, clip),
										functions.ComposeApply.At(clip, offsetMap)))
							}))
						b.Show(
							"a map into the plane with continuous coordinates is continuous",
							By(
								pushPadded,
								coordinates,
								topology,
								euclidean_topology.ContinuousIffCoordinates.At(two, plane, push)))
					}))
				p, fixed := a.ObtainAs[point](
					"Brouwer's theorem gives a point p of the unit square that push fixes",
					"∃p:(num → real). p ∈ unit_cube(2) ∧ «push»(p) = p",
					By(
						inSquare,
						continuous.FromSubtopology.Read(pushContinuous).At(cube),
						euclidean_topology.BrouwerCube.At(two, push)))
				fixedParts := a.Conjuncts(
					fixed,
					"p lies in the unit square",
					"and push fixes it")
				pInSquare, pFixed := fixedParts[0], fixedParts[1]
				u := a.TermAs[point]("«centered»(p)")
				uInPlane := a.Have(
					"padded by zeros, «centered»(p) is a point of the plane",
					"«centered»(p) ∈ ⋃euclidean_topology(2)",
					BySets(centeredPadded.At(p), euclidean_topology.EuclideanSpace.At(two)))
				imageVector := a.Have(
					"and so is its image under q",
					"vec⟨2⟩(q(«centered»(p)))",
					BySets(
						uInPlane,
						euclidean_topology.EuclideanSpace.At(two),
						continuous.MapsInto.Read(qContinuous).At(u)))
				agree := a.Have(
					"comparing coordinates, q sends «centered»(p) to z",
					"q(«centered»(p)) = z",
					Funext(),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Cases(b.Term("i < 2"))
						b.When(
							"at an active coordinate, push fixing p leaves no correction",
							func(c *Argument, active Fact) {
								offset := c.TermAs[Real]("«offset»(p, i)")
								fixedCoordinate := c.Have(
									"push fixes p, so p(i) is the clamped offset",
									"p(i) = «clip»(«offset»(p, i))",
									By(active, pFixed))
								bounds := c.Have(
									"p lies in the unit square, so p(i) lies in the unit interval",
									"&0 ≤ p(i) ∧ p(i) ≤ &1",
									BySets(pInSquare, active, euclidean_topology.UnitCubeDef.At(two)))
								cleared := c.Have(
									"clear the scale from the offset",
									"«offset»(p, i) * (&2 * R) = p(i) * (&2 * R) + z(i) - q(«centered»(p), i)",
									ByArith(
										scalePositive,
										real_order_field.EqDivMulLeft.At(
											c.TermAs[Real]("(z(i) - q(«centered»(p), i)) / (&2 * R)"),
											c.TermAs[Real]("z(i) - q(«centered»(p), i)"),
											scale)))
								inside := c.Have(
									"p(i) is no endpoint of the unit interval",
									"&0 < p(i) ∧ p(i) < &1",
									Derive(func(d *Argument) {
										endpoint := d.Assuming(
											d.Term("p(i) = &0 ∨ p(i) = &1"),
											"a point of the unit interval that is no endpoint lies inside it",
											Given(func(e *Argument, notEndpoint Fact) {
												e.Show(
													"the bounds are then strict",
													ByArith(notEndpoint, bounds))
											}))
										onBoundary := d.Have(
											"at an endpoint, «centered»(p) lies on the boundary of the square of radius R",
											"∃j:num. j < 2 ∧ («centered»(p, j) ≤ -R ∨ R ≤ «centered»(p, j))",
											Derive(func(e *Argument) {
												e.Take(i)
												e.Show(
													"the centering sends 0 and 1 to −R and R",
													ByArith(active, endpoint))
											}))
										fixedThere := d.Have(
											"so q fixes «centered»(p)",
											"q(«centered»(p), i) = «centered»(p, i)",
											By(onBoundary, centeredPadded.At(p), qFixes.At(u)))
										target := d.TermAs[Real]("z(i) + R")
										offsetValue := d.Have(
											"and the offset is z(i) carried from (−R, R) to the unit interval",
											"«offset»(p, i) = (z(i) + R) / (&2 * R)",
											ByArith(
												scalePositive,
												active,
												fixedThere,
												cleared,
												real_order_field.EqDivMulLeft.At(offset, target, scale)))
										offsetInside := d.Have(
											"which lies strictly inside the unit interval, as z(i) lies strictly inside (−R, R)",
											"&0 < «offset»(p, i) ∧ «offset»(p, i) < &1",
											ByArith(
												scalePositive,
												active,
												zInside.At(i),
												offsetValue,
												real_order_field.DivPos.At(target, scale),
												real_order_field.LessThanDivMulRight.At(target, oneR, scale)))
										d.Show(
											"so the clamp leaves the offset alone, and p(i) is the offset",
											ByArith(fixedCoordinate, offsetInside, real_sup_inf.ClampRange.At(zeroR, oneR, offset)))
									}))
								unclamped := c.Have(
									"inside the unit interval the clamp leaves the offset unchanged",
									"«clip»(«offset»(p, i)) = «offset»(p, i)",
									ByArith(
										fixedCoordinate,
										inside,
										real_sup_inf.ClampRange.At(zeroR, oneR, offset),
										real_sup_inf.ClampEnds.At(zeroR, oneR, offset)))
								correctionZero := c.Have(
									"so the correction vanishes",
									"(z(i) - q(«centered»(p), i)) / (&2 * R) = &0",
									ByArith(fixedCoordinate, unclamped))
								c.Show(
									"and q(«centered»(p)) agrees with z at i",
									ByArith(
										scalePositive,
										correctionZero,
										real_order_field.EqDivMulLeft.At(
											zeroR, c.TermAs[Real]("z(i) - q(«centered»(p), i)"), scale)))
							})
						b.Otherwise(
							"beyond the two active coordinates both vectors of the plane are zero",
							func(c *Argument, tail Fact) {
								c.Show(
									"both vanish there",
									ByArith(
										tail,
										zVector,
										imageVector,
										At(vec_space.VecDef, zeroR, two, c.TermAs[point]("q(«centered»(p))")),
										At(vec_space.VecDef, zeroR, two, z)))
							})
					}))
				a.Take(u)
				a.Show(
					"«centered»(p) is a vector of the plane that q sends to z",
					By(centeredPadded.At(p), agree))
			})
			// A component of the complement of a retract cannot be trapped inside
			// a square: pasting the retraction on the component to the identity
			// off it gives a continuous map of the plane that fixes everything
			// outside the square and omits the component's points, which the
			// lemma above forbids.
			trapped := ctx.Lemma(Statement{
				Binders: "∀s U:set(num → real). ∀z:(num → real). ∀r:((num → real) → num → real). ∀R:real.",
				Hypotheses: []string{
					"U ∈ euclidean_topology(2)",
					"z ∈ U",
					"U ∩ s = ∅",
					"closure(euclidean_topology(2), U) ∖ U ⊆ s",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), r)",
					"∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ r(x) ∈ s",
					"∀x:(num → real). x ∈ s ⇒ r(x) = x",
					"&0 < R",
					"∀x:(num → real). x ∈ U ⇒ ∀i:num. i < 2 ⇒ -R < x(i) ∧ x(i) < R",
				},
				Conclusion: "⊥",
				Abbrev: Abbrev{
					{Name: "pasted", Text: "λx:(num → real). COND(x ∈ U, r(x), x)"},
				},
			}, func(
				a *Argument,
				s, U *Expr[Set[point]],
				z *Arrow[Nat, Real],
				r *Arrow2[point, Nat, Real],
				R *Expr[Real],
				open, zInU, disjoint, frontierInArc, rContinuous, rIntoArc, rFixesArc, positive, inside Fact,
			) {
				two := a.TermAs[Nat]("2")
				plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				hull := a.TermAs[Set[point]]("closure(euclidean_topology(2), U)")
				outside := a.TermAs[Set[point]]("⋃euclidean_topology(2) ∖ U")
				pasted := a.TermAs[Fun2[point, Nat, Real]]("«pasted»")
				topology := a.Have(
					"the plane is a topological space",
					"is_topology(euclidean_topology(2))",
					By(euclidean_topology.EuclideanTopology))
				uInPlane := a.Have(
					"U, an open set, lies in the plane",
					"U ⊆ ⋃euclidean_topology(2)",
					BySets(open))
				onHull := a.Have(
					"on the closure of U the pasted map agrees with r, so it is continuous there",
					"continuous_map(subtopology(euclidean_topology(2), closure(euclidean_topology(2), U)), "+
						"    euclidean_topology(2), "+
						"    «pasted»)",
					Derive(func(b *Argument) {
						restricted := b.Have(
							"r is continuous on the closure",
							"continuous_map(subtopology(euclidean_topology(2), closure(euclidean_topology(2), U)), "+
								"    euclidean_topology(2), "+
								"    r)",
							By(continuous.FromSubtopology.Read(rContinuous).At(hull)))
						agree := b.Have(
							"r and the pasted map agree on the closure",
							Statement{
								Binders:    "∀x:(num → real).",
								Hypotheses: []string{"x ∈ ⋃subtopology(euclidean_topology(2), closure(euclidean_topology(2), U))"},
								Conclusion: "r(x) = «pasted»(x)",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[point]("x")
								inHull := c.Assume()
								c.Cases(c.Term("x ∈ U"))
								c.When(
									"inside U the pasted map is r",
									func(d *Argument, inU Fact) {
										d.Show(
											"the paste takes its first branch",
											By(inU))
									})
								c.Otherwise(
									"off U the point lies on the frontier of U, so in the arc, which r fixes",
									func(d *Argument, offU Fact) {
										inArc := d.Have(
											"x lies in the closure of U and off U, so in the arc",
											"x ∈ s",
											BySets(inHull, offU, frontierInArc, topological_space.SubtopologySpace.At(plane, hull)))
										d.Show(
											"r fixes x, as the paste does",
											By(Normalized, offU, inArc, rFixesArc.At(x)))
									})
							}))
						b.Show(
							"a map agreeing with a continuous one is continuous",
							By(agree, continuous.Eq.Read(restricted).At(pasted)))
					}))
				offU := a.Have(
					"off U the pasted map is the identity, so it is continuous there",
					"continuous_map(subtopology(euclidean_topology(2), ⋃euclidean_topology(2) ∖ U), "+
						"    euclidean_topology(2), "+
						"    «pasted»)",
					Derive(func(b *Argument) {
						identity := b.Have(
							"the identity is continuous off U",
							"continuous_map(subtopology(euclidean_topology(2), ⋃euclidean_topology(2) ∖ U), "+
								"    euclidean_topology(2), "+
								"    identity_map)",
							By(
								continuous.Identity.At(plane),
								continuous.FromSubtopology.At(plane, plane, b.TermAs[Fun[point, point]]("identity_map"), outside)))
						agree := b.Have(
							"and agrees with the pasted map there",
							Statement{
								Binders:    "∀x:(num → real).",
								Hypotheses: []string{"x ∈ ⋃subtopology(euclidean_topology(2), ⋃euclidean_topology(2) ∖ U)"},
								Conclusion: "identity_map(x) = «pasted»(x)",
							},
							Derive(func(c *Argument) {
								c.FixAs[point]("x")
								inOutside := c.Assume()
								xOffU := c.Have(
									"x lies off U",
									"x ∉ U",
									BySets(inOutside, topological_space.SubtopologySpace.At(plane, outside)))
								c.Show(
									"the paste takes its second branch",
									By(xOffU, functions.IdentityApply))
							}))
						b.Show(
							"a map agreeing with a continuous one is continuous",
							By(agree, continuous.Eq.Read(identity).At(pasted)))
					}))
				cover := a.Have(
					"the closure of U and the complement of U cover the plane",
					"⋃euclidean_topology(2) ⊆ closure(euclidean_topology(2), U) ∪ (⋃euclidean_topology(2) ∖ U)",
					BySets(topological_space.SubsetClosure.At(plane, U)))
				pastedContinuous := a.Have(
					"the two pieces are closed, so the pasted map is continuous on the plane",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), «pasted»)",
					By(
						topology,
						uInPlane,
						topological_space.ClosureClosed.At(plane, U),
						open,
						topological_space.OpenClosedComplement.At(plane, U),
						cover,
						onHull,
						offU,
						continuous.ClosedPasting.At(plane, plane, hull, outside, pasted)))
				zVector := a.Have(
					"z is a vector of the plane",
					"vec⟨2⟩(z)",
					BySets(uInPlane, zInU, euclidean_topology.EuclideanSpace.At(two)))
				fixesOutside := a.Have(
					"the pasted map fixes every point on or beyond the "+
						"boundary of the square, such a point lying off U",
					"∀u:(num → real). vec⟨2⟩(u) ∧ (∃i:num. i < 2 ∧ (u(i) ≤ -R ∨ R ≤ u(i))) ⇒ «pasted»(u) = u",
					Derive(func(b *Argument) {
						u := b.FixAs[point]("u")
						beyond := b.Assume()
						beyondParts := b.Conjuncts(
							beyond,
							"u is a vector of the plane",
							"with a coordinate on or beyond ±R")
						i, reaches := b.UnpackAs[Nat](beyondParts[1], "i")
						uOffU := b.Have(
							"so u lies off U",
							"u ∉ U",
							Derive(func(c *Argument) {
								uInU := c.SupposeNot()
								c.Show(
									"U lies strictly inside the square",
									ByArith(uInU, reaches, inside.At(u, i)))
							}))
						b.Show(
							"off U the pasted map is the identity",
							By(uOffU))
					}))
				omits := a.Have(
					"the pasted map omits z: on U its values lie in the "+
						"arc, which misses z, and off U it is the identity",
					"∀x:(num → real). «pasted»(x) ≠ z",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"on U the value r(x) lies in the arc",
							func(c *Argument, xInU Fact) {
								xInPlane := c.Have(
									"x is a point of the plane",
									"x ∈ ⋃euclidean_topology(2)",
									BySets(xInU, uInPlane))
								zOffArc := c.Have(
									"z, a point of U, is off the arc",
									"z ∉ s",
									BySets(zInU, disjoint))
								c.Show(
									"so the value is not z",
									By(Normalized, xInU, xInPlane, rIntoArc.At(x), zOffArc))
							})
						b.Otherwise(
							"off U the value is x, which is not z, a point of U",
							func(c *Argument, xOffU Fact) {
								c.Show(
									"the paste takes its second branch",
									By(Normalized, zInU, xOffU))
							})
					}))
				x, hits := a.ObtainAs[point](
					"yet the pasted map hits z, a point strictly inside the square",
					"∃x:(num → real). vec⟨2⟩(x) ∧ «pasted»(x) = z",
					By(
						positive,
						zVector,
						zInU,
						inside.At(z),
						pastedContinuous,
						fixesOutside,
						At(hitsInterior, R, z, pasted)))
				a.Show(
					"which it does not",
					By(hits, omits.At(x)))
			})
			// The complement of a closed retract of the plane lying in a square
			// is path connected: each of its path components meets the exterior
			// of the square, else it would be trapped, and the exterior, path
			// connected and off the arc, lies in one component.
			complementConnected := ctx.Lemma(Statement{
				Binders: "∀s:set(num → real). ∀r:((num → real) → num → real). ∀R:real.",
				Hypotheses: []string{
					"closed_in(euclidean_topology(2), s)",
					"&0 < R",
					"s ⊆ «square»",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), r)",
					"∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ r(x) ∈ s",
					"∀x:(num → real). x ∈ s ⇒ r(x) = x",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), «arcComplement»)",
				Abbrev: Abbrev{
					{Name: "square", Text: "{w:(num → real) | -R ≤ w(0) ∧ w(0) ≤ R ∧ -R ≤ w(1) ∧ w(1) ≤ R}"},
					{Name: "exterior", Text: "⋃euclidean_topology(2) ∖ «square»"},
				},
			}, func(
				a *Argument,
				s *Expr[Set[point]],
				r *Arrow2[point, Nat, Real],
				R *Expr[Real],
				closed, positive, enclosed, rContinuous, rIntoArc, rFixesArc Fact,
			) {
				two := a.TermAs[Nat]("2")
				plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				complement := a.TermAs[Set[point]]("«arcComplement»")
				exterior := a.TermAs[Set[point]]("«exterior»")
				subspace := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(2), «arcComplement»)")
				minusR := a.TermAs[Real]("-R")
				complementOpen := a.Have(
					"the complement of the closed arc is open",
					"«arcComplement» ∈ euclidean_topology(2)",
					By(closed, topological_space.ClosedInDef.At(plane, s)))
				complementPoints := a.Have(
					"the complement subspace has exactly the points of the complement",
					"⋃subtopology(euclidean_topology(2), «arcComplement») = «arcComplement»",
					By(topological_space.SubtopologySpaceOfSubset.At(plane, complement), set_order.SubsetDiff))
				exteriorInComplement := a.Have(
					"the square holds the arc, so its exterior lies in the complement",
					"«exterior» ⊆ «arcComplement»",
					BySets(enclosed))
				exteriorAsCut := a.Have(
					"the exterior of the square is the plane less the closed square",
					"«exterior» = vec_plane ∖ «coordBox»(⟦-R, R⟧, ⟦-R, R⟧)",
					Simp(Fwd(euclidean_topology.EuclideanSpace), Fwd(euclidean.VecPlaneDef)),
					BySets())
				exteriorPathConnected := a.Have(
					"so it is path connected in the plane",
					"path_connected_in(euclidean_topology(2), «exterior»)",
					By(exteriorAsCut, RectangleExteriorPathConnected.At(minusR, R, minusR, R)))
				exteriorPaths := a.Have(
					"and so in the complement, which holds it",
					"path_connected_in(subtopology(euclidean_topology(2), «arcComplement»), «exterior»)",
					By(
						exteriorInComplement,
						exteriorPathConnected,
						path_connected.PathConnectedInSubtopology.At(plane, complement, exterior)))
				meetsExterior := a.Have(
					"the path component of each point of the complement meets the exterior of the square",
					"∀z:(num → real). z ∈ «arcComplement» ⇒ ∃w:(num → real). w ∈ «exterior» ∧ w ∈ «component»(z)",
					Derive(func(b *Argument) {
						z := b.FixAs[point]("z")
						zIn := b.Assume()
						parts := b.Conjuncts(
							GroupPremises(
								complementOpen,
								zIn,
								euclidean_topology.OpenSubspacePathComponent.At(two, complement, z)),
							"the component is open in the plane",
							"closed in the complement",
							"path connected",
							"inside the complement",
							"and holds z")
						open, closedIn, inComplement, zInComponent := parts[0], parts[1], parts[3], parts[4]
						component, _ := b.LetAs[Set[point]]("C", "«component»(z)")
						frontierInArc := b.Have(
							"open and closed in the complement, the component has its frontier in the arc",
							"closure(euclidean_topology(2), C) ∖ C ⊆ s",
							By(
								open,
								closedIn,
								topological_space.FrontierSubsetRemoved.At(plane, component, s),
								topological_space.FrontierOfOpen.At(plane, component)))
						disjoint := b.Have(
							"the component misses the arc",
							"C ∩ s = ∅",
							BySets(inComplement))
						misses := b.SupposeNot()
						inside := b.Have(
							"missing the exterior, C lies in the square, strictly inside the square of radius R + 1",
							"∀x:(num → real). x ∈ C ⇒ ∀i:num. i < 2 ⇒ -(R + &1) < x(i) ∧ x(i) < R + &1",
							Derive(func(c *Argument) {
								c.FixAs[point]("x")
								xIn := c.Assume()
								inSquare := c.Have(
									"x lies in the square",
									"x ∈ «square»",
									BySets(xIn, misses, inComplement))
								c.FixAs[Nat]("i")
								active := c.Assume()
								c.Cases(c.Term("i = 0"))
								c.When(
									"the first coordinate is within R",
									func(d *Argument, first Fact) {
										d.Show(
											"and so strictly within R + 1",
											ByArith(first, inSquare))
									})
								c.Otherwise(
									"the other active coordinate is the second",
									func(d *Argument, notFirst Fact) {
										second := d.Have(
											"the index is one",
											"i = 1",
											ByArith(notFirst, active))
										d.Show(
											"the second coordinate is within R, so strictly within R + 1",
											ByArith(second, inSquare))
									})
							}))
						larger := b.Have(
							"the larger radius is positive",
							"&0 < R + &1",
							ByArith(positive))
						b.Show(
							"a component trapped in a square is impossible",
							By(
								open,
								zInComponent,
								disjoint,
								frontierInArc,
								rContinuous,
								rIntoArc,
								rFixesArc,
								larger,
								inside,
								At(trapped, s, component, z, r, b.TermAs[Real]("R + &1"))))
					}))
				exteriorInside := a.Have(
					"so each such component contains the exterior, which is path connected in the complement",
					"∀z:(num → real). z ∈ «arcComplement» ⇒ «exterior» ⊆ «component»(z)",
					Derive(func(b *Argument) {
						z := b.FixAs[point]("z")
						zIn := b.Assume()
						w, meets := b.UnpackAs[point](GroupPremises(zIn, meetsExterior.At(z)), "w")
						meetParts := b.Conjuncts(
							meets,
							"w lies in the exterior",
							"and in the component of z")
						b.Show(
							"the exterior lies in the component of w, which is that of z",
							By(
								exteriorPaths,
								meetParts[0],
								meetParts[1],
								path_connected.PathComponentMaximal.At(subspace, exterior, w),
								path_connected.PathComponentEq.At(subspace, z, w)))
					}))
				oneComponent := a.Have(
					"each point of the complement has the whole complement for its path component",
					"∀x:(num → real). x ∈ «arcComplement» ⇒ «component»(x) = «arcComplement»",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						xIn := b.Assume()
						covers := b.Have(
							"every point y of the complement lies in the component of x",
							"«arcComplement» ⊆ «component»(x)",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(c *Argument) {
								y := c.FixAs[point]("y")
								yIn := c.Assume()
								w, meets := c.UnpackAs[point](GroupPremises(yIn, meetsExterior.At(y)), "w")
								meetParts := c.Conjuncts(
									meets,
									"w lies in the exterior",
									"and in the component of y")
								wInX := c.Have(
									"w lies in the component of x, which holds the exterior",
									"w ∈ «component»(x)",
									BySets(meetParts[0], xIn, exteriorInside.At(x)))
								c.Show(
									"the components of w, x and y coincide, and y lies in its own",
									By(
										yIn,
										complementPoints,
										wInX,
										meetParts[1],
										path_connected.PathComponentEq.At(subspace, x, w),
										path_connected.PathComponentEq.At(subspace, y, w),
										path_connected.PathComponentSelfIff.At(subspace, y)))
							}))
						b.Show(
							"the component lies in the complement, so the two are equal",
							By(
								covers,
								complementPoints,
								path_connected.PathComponentSubsetSpace.At(subspace, x),
								set_order.SubsetAntisym))
					}))
				a.Show(
					"a space with a single path component is path connected",
					By(
						oneComponent,
						complementPoints,
						path_connected.PathConnectedIffOneComponent.At(subspace),
						path_connected.PathConnectedInSubtopology.At(plane, complement, complement),
						set_order.SubsetRefl.At(complement)))
			})
			return ctx.Theorem(headline, func(a *Argument, s *Expr[Set[point]], inPlane, arc Fact) {
				two := a.TermAs[Nat]("2")
				zeroR, oneR := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
				plane := a.TermAs[Set[Set[point]]]("euclidean_topology(2)")
				line := a.TermAs[Set[Set[Real]]]("real_topology")
				unit := a.TermAs[Set[Set[Real]]]("«I»")
				interval := a.TermAs[Set[Real]]("⟦&0, &1⟧")
				arcSpace := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(2), s)")
				arcPoints := a.Have(
					"the arc subspace has exactly the points of the arc",
					"⋃subtopology(euclidean_topology(2), s) = s",
					By(
						Normalized,
						inPlane,
						EuclideanPlanePoints,
						topological_space.SubtopologySpaceOfSubset.At(plane, s)))
				intervalPoints := a.Have(
					"the interval subspace has exactly the points of the interval",
					"⋃«I» = ⟦&0, &1⟧",
					By(
						topological_space.SubtopologySpaceOfSubset.At(line, interval),
						real_topology.RealSpace,
						set_order.SubsetUniv))
				intervalCompact := a.Have(
					"the unit interval is compact in itself",
					"compact_in(«I», ⋃«I»)",
					Simp(Fwd(intervalPoints)),
					By(
						real_topology.ClosedIntervalCompact.At(zeroR, oneR),
						compact.CompactInOwnSubtopology.At(line, interval)))
				arcCompactInItself := a.Have(
					"so is the arc, homeomorphic to it",
					"compact_in(subtopology(euclidean_topology(2), s), ⋃subtopology(euclidean_topology(2), s))",
					By(arc, intervalCompact, continuous.HomeomorphicCompact.At(unit, arcSpace)))
				compactArc := a.Have(
					"so the arc is compact in the plane",
					"compact_in(euclidean_topology(2), s)",
					By(
						Normalized,
						arcCompactInItself,
						arcPoints,
						set_order.SubsetRefl.At(s),
						compact.CompactInSubtopology.At(plane, s, s)))
				closedBounded := a.Have(
					"a compact set of the plane is closed and bounded",
					"closed_in(euclidean_topology(2), s) ∧ (∃B:real. ∀x:(num → real). x ∈ s ⇒ ‖x‖_2 ≤ B)",
					By(compactArc, euclidean_topology.CompactIffClosedBounded.At(two, s)))
				closedParts := a.Conjuncts(
					closedBounded,
					"the arc is closed",
					"and bounded")
				closed := closedParts[0]
				bound, normBound := a.UnpackAs[Real](closedParts[1], "B")
				h, parametrization := a.ObtainAs[Fun[Real, point]](
					"parametrize the arc by the unit interval",
					"∃h:(real → num → real). homeomorphic_map(«I», subtopology(euclidean_topology(2), s), h)",
					By(arc, continuous.HomeomorphicDef.At(unit, arcSpace)))
				k, inverse := a.ObtainAs[Fun[point, Real]](
					"and invert the parametrization continuously",
					"∃k:((num → real) → real). "+
						"    continuous_map(subtopology(euclidean_topology(2), s), «I», k) ∧ "+
						"    (∀t:real. t ∈ ⋃«I» ⇒ k(h(t)) = t) ∧ "+
						"    (∀x:(num → real). x ∈ ⋃subtopology(euclidean_topology(2), s) ⇒ h(k(x)) = x)",
					By(continuous.HomeomorphismInverseMaps.Read(parametrization)))
				inverseParts := a.Conjuncts(
					inverse,
					"k is continuous into the interval",
					"k undoes h",
					"and h undoes k")
				normal := a.Have(
					"the plane, a metric space, is normal",
					"normal_space(euclidean_topology(2))",
					Simp(Fwd(euclidean_topology.EuclideanTopologyDef)),
					By(euclidean.EuclideanMetric.At(two), real_valued.MetricNormal))
				kIntoLine := a.Have(
					"k is continuous into the line",
					"continuous_map(subtopology(euclidean_topology(2), s), real_topology, k)",
					By(inverseParts[0], continuous.IntoSubtopology.At(arcSpace, line, k, interval)))
				kBounds := a.Have(
					"k takes the arc into the unit interval",
					"∀x:(num → real). x ∈ s ⇒ &0 ≤ k(x) ∧ k(x) ≤ &1",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						inArc := b.Assume()
						b.Show(
							"k maps the arc subspace into the interval subspace",
							By(
								inArc,
								arcPoints,
								continuous.MapsInto.Read(inverseParts[0]).At(x),
								path_connected.UnitIntervalPoints.At(b.TermAs[Real]("k(x)"))))
					}))
				e, extension := a.ObtainAs[Fun[point, Real]](
					"Tietze extends k to the plane within the same bounds",
					"∃e:((num → real) → real). "+
						"    continuous_map(euclidean_topology(2), real_topology, e) ∧ "+
						"    (∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ &0 ≤ e(x) ∧ e(x) ≤ &1) ∧ "+
						"    (∀x:(num → real). x ∈ s ⇒ e(x) = k(x))",
					By(
						euclidean_topology.EuclideanTopology.At(two),
						normal,
						closed,
						kIntoLine,
						kBounds,
						real_valued.Tietze.At(plane, s, k, zeroR, oneR)))
				extensionParts := a.Conjuncts(
					extension,
					"e is continuous",
					"with values in the unit interval",
					"and extends k")
				eIntoInterval := a.Have(
					"e is continuous into the unit interval",
					"continuous_map(euclidean_topology(2), «I», e)",
					By(extensionParts[0], extensionParts[1], continuous.IntoSubtopology.At(plane, line, e, interval)))
				retraction := a.TermAs[Fun[point, point]]("h ∘ e")
				intoArc := a.Have(
					"h ∘ e, continuous into the arc subspace, is a continuous map of the plane into the arc",
					"continuous_map(euclidean_topology(2), euclidean_topology(2), h ∘ e) ∧ "+
						"(∀x:(num → real). x ∈ ⋃euclidean_topology(2) ⇒ (h ∘ e)(x) ∈ s)",
					By(
						continuous.HomeomorphismContinuous.Read(parametrization),
						continuous.Compose.Read(eIntoInterval).At(arcSpace, h),
						continuous.IntoSubtopology.At(plane, plane, retraction, s)))
				intoArcParts := a.Conjuncts(
					intoArc,
					"h ∘ e is continuous",
					"with values in the arc")
				fixesArc := a.Have(
					"h ∘ e fixes the arc, where e agrees with k and h undoes k",
					"∀x:(num → real). x ∈ s ⇒ (h ∘ e)(x) = x",
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						inArc := b.Assume()
						b.Show(
							"on the arc e agrees with k, and h undoes k",
							Simp(Fwd(functions.ComposeApply)),
							By(Normalized, inArc, arcPoints, inverseParts[2].At(x), extensionParts[2].At(x)))
					}))
				radius, radiusDef := a.LetAs[Real]("R", "&1 + |B|")
				positive := a.Have(
					"the enclosing square has positive radius",
					"&0 < R",
					ByArith(radiusDef, real_sgn_abs.AbsNonneg.At(bound)))
				enclosed := a.Have(
					"the arc lies in the square of radius R",
					"s ⊆ {w:(num → real) | -R ≤ w(0) ∧ w(0) ≤ R ∧ -R ≤ w(1) ∧ w(1) ≤ R}",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						x := b.FixAs[point]("x")
						inArc := b.Assume()
						vector := b.VecAt[Real](two, "x")
						bounds := b.Have(
							"both coordinates of an arc point are within the chosen bounds",
							"-R ≤ x(0) ∧ x(0) ≤ R ∧ -R ≤ x(1) ∧ x(1) ≤ R",
							ByArith(
								inArc,
								normBound.At(x),
								radiusDef,
								real_sgn_abs.AbsDominates.At(bound),
								euclidean.ComponentLeNorm.At(b.TermAs[Nat]("0"), vector),
								euclidean.ComponentLeNorm.At(b.TermAs[Nat]("1"), vector),
								real_sgn_abs.AbsBounds.At(b.TermAs[Real]("x(0)"), radius),
								real_sgn_abs.AbsBounds.At(b.TermAs[Real]("x(1)"), radius)))
						b.Show(
							"the coordinate bounds place the point in the square",
							BySets(bounds))
					}))
				a.Show(
					"the complement of a closed retract lying in a square is path connected",
					Simp(Rev(EuclideanPlanePoints)),
					By(
						closed,
						positive,
						enclosed,
						intoArcParts[0],
						intoArcParts[1],
						fixesArc,
						At(complementConnected, s, retraction, radius)))
			})
		}),
})}
