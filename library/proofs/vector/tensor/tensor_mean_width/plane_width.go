// plane_width.go — the width of a finite set of the plane read off a cyclic normal fan: twice the
// width, the integral of the support over a turn, is the sum of the edge lengths of the fan
// (PlaneWidth); the width of two points is their distance (PlanePairWidth); and the width of a
// finite set with one more point is convex in the point (WidthConvexPoint).

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneWidth — integrating the planar support around a full turn gives the cyclic perimeter.
var PlaneWidth = planeWidthThm{family.Add(registry.ProofEntry{
	Name:    "PlaneWidth",
	Key:     "prop_e36522b27e31957d",
	Reading: "For a cyclic normal fan, twice the planar width equals the sum of the fan edge lengths.",
	Build: family.Sections(Statement{
		Binders: "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"polygon_fan(S, n, a, v)",
		},
		Conclusion: "&2 * plane_width(S) = Σ_{i<n} dist⟨2⟩(v(i), v(i + 1))",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "λu:(num → real). λt:real. u(0) * sin(t) - u(1) * cos(t)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			polarProjection := ctx.Lemma(
				"∀u:(num → real). ∀t:real. ⟪u, polar_direction(t)⟫_2 = «projection»(u, t)",
				func(a *Argument, u *Arrow[Nat, Real], t *Expr[Real]) {
					a.Show(
						"read the two coordinates of the polar direction",
						Simp(Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(polar_coordinates.PolarDirectionDef)),
						Basic(),
						Simp(Fwd(nat_arith.OneNotZero)),
						Basic())
				})
			polarPeriod := ctx.Lemma(
				"∀t:real. polar_direction(t + &2 * π) = polar_direction(t)",
				func(a *Argument, t *Expr[Real]) {
					a.Show(
						"both polar coordinates repeat after one turn",
						Simp(
							Fwd(polar_coordinates.PolarDirectionDef),
							Fwd(real_trigonometry.SinPeriodic),
							Fwd(real_trigonometry.CosPeriodic)),
						Basic())
				})
			arcPrimitive := ctx.Lemma(Statement{
				Binders:    "∀x y l r:real.",
				Hypotheses: []string{"l ≤ r"},
				Conclusion: "real_has_integral(λt:real. x * cos(t) + y * sin(t), " +
					"    l, " +
					"    r, " +
					"    (x * sin(r) - y * cos(r)) - (x * sin(l) - y * cos(l)))",
			}, func(a *Argument, x, y, l, r *Expr[Real], ordered Fact) {
				interval := a.TermAs[Set[Real]]("⟦l, r⟧")
				sine := a.TermAs[Fun[Real, Real]]("real_sin")
				cosine := a.TermAs[Fun[Real, Real]]("real_cos")
				negativeSine := a.TermAs[Fun[Real, Real]]("λt:real. -sin(t)")
				sineRise := a.TermAs[Real]("sin(r) - sin(l)")
				cosineRise := a.TermAs[Real]("cos(r) - cos(l)")
				sineContinuous := At(real_trigonometry.SinContinuousOn, interval)
				cosineContinuous := At(real_trigonometry.CosContinuousOn, interval)
				areaCosine := a.Have(
					"the sine is a primitive of the cosine",
					"real_has_integral(cos, l, r, sin(r) - sin(l))",
					By(
						ordered,
						At(real_integral.NewtonLeibnizContinuous, sine, cosine, l, r),
						cosineContinuous,
						sineContinuous,
						real_trigonometry.SinDerivative))
				negativeContinuous := a.Have(
					"the negative sine is continuous on the arc",
					"real_continuous_on(⟦l, r⟧, λt:real. -sin(t))",
					By(At(real_continuous.ContinuousOnNeg, sine, interval), sineContinuous))
				areaNegativeSine := a.Have(
					"the cosine is a primitive of the negative sine",
					"real_has_integral(λt:real. -sin(t), l, r, cos(r) - cos(l))",
					By(
						ordered,
						negativeContinuous,
						At(real_integral.NewtonLeibnizContinuous, cosine, negativeSine, l, r),
						cosineContinuous,
						real_trigonometry.CosDerivative))
				scaledCosine := a.Have(
					"scale the cosine integral by the first coordinate",
					"real_has_integral(λt:real. x * cos(t), l, r, x * (sin(r) - sin(l)))",
					By(areaCosine, At(real_integral.HasIntegralScale, cosine, l, r, sineRise, x)))
				scaledSine := a.Have(
					"scale the negative sine integral by the second coordinate",
					"real_has_integral(λt:real. y * -sin(t), l, r, y * (cos(r) - cos(l)))",
					By(areaNegativeSine, At(real_integral.HasIntegralScale, negativeSine, l, r, cosineRise, y)))
				difference := a.Have(
					"the projection integrates the difference of the two scaled terms",
					"real_has_integral(λt:real. x * cos(t) - y * -sin(t), "+
						"    l, "+
						"    r, "+
						"    x * (sin(r) - sin(l)) - y * (cos(r) - cos(l)))",
					By(
						scaledCosine,
						scaledSine,
						At(real_integral.HasIntegralSub,
							a.TermAs[Fun[Real, Real]]("λt:real. x * cos(t)"),
							a.TermAs[Fun[Real, Real]]("λt:real. y * -sin(t)"), l, r,
							a.TermAs[Real]("x * (sin(r) - sin(l))"),
							a.TermAs[Real]("y * (cos(r) - cos(l))"))))
				endpointChange := a.Have(
					"group the primitive values by their endpoints",
					"x * (sin(r) - sin(l)) - y * (cos(r) - cos(l)) = "+
						"(x * sin(r) - y * cos(r)) - (x * sin(l) - y * cos(l))",
					ByArith())
				projectionIntegral := a.Simplified(
					difference,
					Fwd(real_ring.MulRightNeg),
					Fwd(real_ring.SubRightNeg))
				a.Show(
					"read the primitive difference as the projection integral",
					By(endpointChange, projectionIntegral))
			})
			joinedArcs := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀a p e:(num → real). ∀n:num.",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ a(i) ≤ a(i + 1) ∧ real_has_integral(f, a(i), a(i + 1), e(i) + p(i + 1) - p(i))",
				},
				Conclusion: "real_has_integral(f, a(0), a(n), Σ_{i<n} e(i) + p(n) - p(0))",
			}, func(arg *Argument, f *Arrow[Real, Real], a, p, e *Arrow[Nat, Real], n *Expr[Nat]) {
				arg.Induct(n)
				arg.Base(
					"the empty run integrates over a single point",
					func(b *Argument) {
						b.Assume()
						point := b.TermAs[Real]("a(0)")
						value := b.TermAs[Real]("f(a(0))")
						constant := b.TermAs[Fun[Real, Real]]("λx:real. f(a(0))")
						constantArea := b.TermAs[Real]("f(a(0)) * (a(0) - a(0))")
						agrees := b.Have(
							"on a singleton the function agrees with its value there",
							"∀x:real. a(0) ≤ x ∧ x ≤ a(0) ⇒ f(a(0)) = f(x)",
							Derive(func(c *Argument) {
								c.FixAs[Real]("x")
								bounds := c.Assume()
								same := c.Have(
									"a point between identical bounds is that endpoint",
									"x = a(0)",
									ByArith(bounds))
								c.Show(
									"evaluate the function at the endpoint",
									By(Normalized, same))
							}))
						area := b.Have(
							"the constant integrates to its value times the zero length",
							"real_has_integral(λx:real. f(a(0)), a(0), a(0), f(a(0)) * (a(0) - a(0)))",
							ByArith(At(real_integral.HasIntegralConst, point, point, value)))
						emptySum := b.Have(
							"both the empty edge sum and the endpoint correction vanish",
							"Σ_{i<0} e(i) + p(0) - p(0) = f(a(0)) * (a(0) - a(0))",
							ByArith(At(real_sum.BelowClauses, e)))
						b.Show(
							"use the constant integral on the singleton",
							By(
								agrees,
								emptySum,
								area,
								At(real_integral.HasIntegralCongruence, constant, f, point, point, constantArea)))
					})
				arg.Step(
					"adjoin the final arc and cancel the common endpoint correction",
					func(b *Argument, induction Fact) {
						arcs := b.Assume()
						prefix := b.Have(
							"the earlier arcs are among the arcs of the extended partition",
							"∀i:num. i < n ⇒ a(i) ≤ a(i + 1) ∧ real_has_integral(f, a(i), a(i + 1), e(i) + p(i + 1) - p(i))",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								before := c.Assume()
								c.Show(
									"read the arc hypothesis at the earlier index",
									ByArith(arcs.At(i), before))
							}))
						prefixArea := b.Have(
							"the induction hypothesis integrates the preceding arcs",
							"real_has_integral(f, a(0), a(n), Σ_{i<n} e(i) + p(n) - p(0))",
							By(prefix, induction))
						lastArc := b.Have(
							"the last arc supplies its endpoint order and integral",
							"a(n) ≤ a(n + 1) ∧ real_has_integral(f, a(n), a(n + 1), e(n) + p(n + 1) - p(n))",
							ByArith(arcs.At(n)))
						sum := b.Have(
							"the extended edge sum adds the final edge",
							"Σ_{i<suc(n)} e(i) = Σ_{i<n} e(i) + e(n)",
							By(At(real_sum.BelowClauses, e)))
						endpoint := b.Have(
							"the correction at the common endpoint cancels in the sum",
							"Σ_{i<suc(n)} e(i) + p(suc(n)) - p(0) = (Σ_{i<n} e(i) + p(n) - p(0)) + (e(n) + p(n + 1) - p(n))",
							ByArith(sum, At(nat_arith.Add1, n)))
						firstKnot := b.TermAs[Real]("a(0)")
						commonKnot := b.TermAs[Real]("a(n)")
						lastKnot := b.TermAs[Real]("a(n + 1)")
						prefixValue := b.TermAs[Real]("Σ_{i<n} e(i) + p(n) - p(0)")
						lastValue := b.TermAs[Real]("e(n) + p(n + 1) - p(n)")
						ordered := b.Have(
							"the preceding run has ordered endpoints",
							"a(0) ≤ a(n)",
							By(prefixArea, At(real_integral.HasIntegralOrdered, f, firstKnot, commonKnot, prefixValue)))
						b.Show(
							"join the two integrals at their common knot",
							By(
								lastArc,
								prefixArea,
								endpoint,
								ordered,
								At(real_integral.HasIntegralSplit, f, firstKnot, commonKnot, lastKnot, prefixValue, lastValue),
								At(nat_arith.Add1, n)))
					})
			})
			integralOfArcs := ctx.Lemma(Statement{
				Binders: "∀f:(real → real). ∀a p e:(num → real). ∀n:num.",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ a(i) ≤ a(i + 1) ∧ real_has_integral(f, a(i), a(i + 1), e(i) + p(i + 1) - p(i))",
				},
				Conclusion: "real_integral(f, a(0), a(n)) = Σ_{i<n} e(i) + p(n) - p(0)",
			}, func(arg *Argument, f *Arrow[Real, Real], a, p, e *Arrow[Nat, Real], n *Expr[Nat], arcs Fact) {
				area := arg.Have(
					"join all the consecutive arcs",
					"real_has_integral(f, a(0), a(n), Σ_{i<n} e(i) + p(n) - p(0))",
					By(arcs, At(joinedArcs, f, a, p, e, n)))
				arg.Show(
					"the joined integral is the edge sum plus its endpoint correction",
					By(
						area,
						At(real_integral.HasIntegralValue, f, arg.TermAs[Real]("a(0)"),
							arg.TermAs[Real]("a(n)"), arg.TermAs[Real]("Σ_{i<n} e(i) + p(n) - p(0)"))))
			})

			forwardTangent := ctx.Lemma(Statement{
				Binders: "∀x y b r:real.",
				Hypotheses: []string{
					"b < r",
					"x * cos(b) + y * sin(b) = &0",
					"∀t:real. b ≤ t ∧ t ≤ r ⇒ &0 ≤ x * cos(t) + y * sin(t)",
				},
				Conclusion: "&0 ≤ y * cos(b) - x * sin(b)",
			}, func(a *Argument, x, y, b, r *Expr[Real], arc Fact) {
				data := a.Conjuncts(
					arc,
					"the outgoing arc has positive length",
					"the edge has zero projection on the boundary normal",
					"the outgoing vertex dominates along its arc")
				h, increment := a.LetAs[Real]("h", "min(r - b, π / &2)")
				positiveBounds := a.Have(
					"both limits on the rotation are positive",
					"&0 < r - b ∧ &0 < π / &2",
					ByArith(data[0], real_trigonometry.PiBounds))
				positiveStep := a.Have(
					"the angular step is positive",
					"&0 < h",
					By(
						Normalized,
						increment,
						positiveBounds,
						At(
							real_sup_inf.LessThanMin, a.TermAs[Real]("r - b"), a.TermAs[Real]("π / &2"), a.TermAs[Real]("&0"))))
				inArc := a.Have(
					"the rotated direction remains in the arc and the rotation is less than π",
					"b ≤ b + h ∧ b + h ≤ r ∧ h < π",
					ByArith(
						increment,
						positiveStep,
						real_trigonometry.PiBounds,
						At(real_sup_inf.MinLowerBound, a.TermAs[Real]("r - b"), a.TermAs[Real]("π / &2"))))
				positiveSine := a.Have(
					"the sine of the rotation is strictly positive",
					"&0 < sin(h)",
					By(positiveStep, inArc, At(real_trigonometry.SinPositivePi, h)))
				outgoing := a.Have(
					"the edge has nonnegative projection at the rotated direction",
					"&0 ≤ x * cos(b + h) + y * sin(b + h)",
					By(data[2].At(a.TermAs[Real]("b + h")), inArc))
				rotated := a.Have(
					"resolving the rotated direction in the normal and tangent frame",
					"x * cos(b + h) + y * sin(b + h) = "+
						"(x * cos(b) + y * sin(b)) * cos(h) + (y * cos(b) - x * sin(b)) * sin(h)",
					Simp(Fwd(real_trigonometry.SinAdd), Fwd(real_trigonometry.CosAdd)),
					ByArith())
				tangent := a.Have(
					"the normal component vanishes, leaving the tangent term",
					"x * cos(b + h) + y * sin(b + h) = (y * cos(b) - x * sin(b)) * sin(h)",
					ByArith(data[1], rotated))
				a.Show(
					"cancel the positive sine to get the sign of the tangent projection",
					ByArith(tangent, outgoing, positiveSine))
			})
			tangentLength := ctx.Lemma(Statement{
				Binders: "∀u w:(num → real). ∀b:real.",
				Hypotheses: []string{
					"(w(0) - u(0)) * cos(b) + (w(1) - u(1)) * sin(b) = &0",
					"&0 ≤ (w(1) - u(1)) * cos(b) - (w(0) - u(0)) * sin(b)",
				},
				Conclusion: "dist⟨2⟩(u, w) = (w(1) - u(1)) * cos(b) - (w(0) - u(0)) * sin(b)",
			}, func(a *Argument, u, w *Arrow[Nat, Real], b *Expr[Real], _ Fact) {
				_, xDef := a.LetAs[Real]("x", "w(0) - u(0)")
				_, yDef := a.LetAs[Real]("y", "w(1) - u(1)")
				frame := a.Hyp("x * cos(b) + y * sin(b) = &0 ∧ &0 ≤ y * cos(b) - x * sin(b)")
				reversedSquare := a.Have(
					"either orientation of the edge gives the same squared length",
					"x * x + y * y = (u(0) - w(0)) * (u(0) - w(0)) + (u(1) - w(1)) * (u(1) - w(1))",
					ByArith(xDef, yDef))
				norm := a.Have(
					"the plane distance is the square root of the squared coordinate length",
					"dist⟨2⟩(u, w) = real_sqrt(x * x + y * y)",
					Simp(
						Fwd(euclidean.VecDistDef),
						Fwd(euclidean.VecNormDef),
						Fwd(finite_polyhedra.PlaneDotCoordinates),
						Fwd(vec_space.VecSubDef),
						Rev(xDef),
						Rev(yDef)),
					By(reversedSquare))
				frameSquares := a.Have(
					"expanding the two projection squares cancels the mixed terms",
					"(x * cos(b) + y * sin(b)) ^ 2 + (y * cos(b) - x * sin(b)) ^ 2 = "+
						"(x * x + y * y) * (sin(b) ^ 2 + cos(b) ^ 2)",
					ByArith())
				pythagoras := a.Have(
					"the squared length is the sum of the squared normal and tangent projections",
					"(x * cos(b) + y * sin(b)) ^ 2 + (y * cos(b) - x * sin(b)) ^ 2 = x * x + y * y",
					ByArith(frameSquares, At(real_trigonometry.SinSquareAddCosSquare, b)))
				square := a.Have(
					"the vanishing normal component leaves precisely the tangent square",
					"x * x + y * y = (y * cos(b) - x * sin(b)) ^ 2",
					ByArith(pythagoras, frame))
				a.Show(
					"the tangent component is the nonnegative square root",
					By(
						square,
						norm,
						frame,
						xDef,
						yDef,
						At(
							real_sqrt.SqrtUnique, a.TermAs[Real]("x * x + y * y"), a.TermAs[Real]("y * cos(b) - x * sin(b)"))))
			})
			seamLength := ctx.Lemma(Statement{
				Binders: "∀S:set(num → real). ∀u w:(num → real). ∀b r:real.",
				Hypotheses: []string{
					"finite(S)", "S ≠ ∅", "u ∈ S", "b < r", "«projection»(u, b) = «projection»(w, b)",
					"∀t:real. b ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(w, t)",
				},
				Conclusion: "dist⟨2⟩(u, w) = «primitive»(u, b) - «primitive»(w, b)",
			}, func(
				a *Argument,
				S *Expr[Set[Fun[Nat, Real]]],
				u, w *Arrow[Nat, Real],
				b, r *Expr[Real],
				seam Fact,
			) {
				data := a.Conjuncts(
					seam,
					"the vertex set is finite",
					"the vertex set is inhabited",
					"the incoming vertex belongs to the set",
					"the outgoing arc has positive length",
					"both vertices support the boundary direction",
					"the outgoing vertex supports each direction in its arc")
				finiteVertices, inhabited, incomingVertex := data[0], data[1], data[2]
				positiveArc, commonSupport, outgoingSupport := data[3], data[4], data[5]
				x, xDef := a.LetAs[Real]("x", "w(0) - u(0)")
				y, yDef := a.LetAs[Real]("y", "w(1) - u(1)")
				perpendicular := a.Have(
					"the equal support values make the edge perpendicular to the boundary normal",
					"x * cos(b) + y * sin(b) = &0",
					ByArith(xDef, yDef, commonSupport))
				edgeProjection := a.Have(
					"the difference of vertex projections is nonnegative along the outgoing arc",
					"∀t:real. b ≤ t ∧ t ≤ r ⇒ &0 ≤ x * cos(t) + y * sin(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						within := c.Assume()
						c.Show(
							"the outgoing vertex realizes support, which bounds the incoming projection",
							ByArith(
								finiteVertices,
								inhabited,
								incomingVertex,
								outgoingSupport.At(t),
								within,
								xDef,
								yDef,
								finite_polyhedra.PointBelowSupport.At(S, u, c.TermAs[Fun[Nat, Real]]("polar_direction(t)")),
								At(polarProjection, u, t)))
					}))
				forward := a.Have(
					"the edge points along the nonnegative tangent",
					"&0 ≤ y * cos(b) - x * sin(b)",
					By(edgeProjection, perpendicular, positiveArc, At(forwardTangent, x, y, b, r)))
				a.Show(
					"the tangent length is the drop between the two local primitive values at the seam",
					ByArith(xDef, yDef, perpendicular, forward, At(tangentLength, u, w, b)))
			})

			translatePeriod := ctx.Lemma(Statement{
				Binders:    "∀f:(real → real). ∀a b T:real.",
				Hypotheses: []string{"a ≤ b", "real_continuous_on(𝕌, f)", "∀t:real. f(t + T) = f(t)"},
				Conclusion: "real_integral(f, a + T, b + T) = real_integral(f, a, b)",
			}, func(arg *Argument, f *Arrow[Real, Real], a, b, T *Expr[Real], assumptions Fact) {
				data := arg.Conjuncts(
					assumptions,
					"the interval endpoints are ordered",
					"the integrand is continuous on the real line",
					"the integrand is periodic")
				shift := arg.TermAs[Fun[Real, Real]]("λz:real. z + T")
				unit := arg.TermAs[Fun[Real, Real]]("λz:real. &1")
				interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
				target := arg.TermAs[Set[Real]]("⟦a + T - &1, b + T + &1⟧")
				line := arg.TermAs[Set[Real]]("𝕌")
				shiftInside := arg.Have(
					"the shift has derivative one and maps into the larger interval",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"a ≤ t", "t ≤ b"},
						Conclusion: "real_derivative_at(λz:real. z + T, t, &1) ∧ a + T - &1 < t + T ∧ t + T < b + T + &1",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						within := c.Assume()
						slope := c.Have(
							"the derivative adds the slopes of the identity and constant functions",
							"real_derivative_at(λz:real. z + T, t, &1 + &0)",
							By(
								At(real_derivative.DerivativeAdd,
									c.TermAs[Fun[Real, Real]]("λz:real. z"), c.TermAs[Fun[Real, Real]]("λz:real. T"),
									t, c.TermAs[Real]("&1"), c.TermAs[Real]("&0")),
								At(real_derivative.DerivativeId, t),
								At(real_derivative.DerivativeConst, T, t)))
						c.Show(
							"the derivative is one and the two strict bounds have a margin of one",
							ByArith(slope, within))
					}))
				continuous := arg.Have(
					"restrict continuity to the larger interval containing the shifted arc",
					"real_continuous_on(⟦a + T - &1, b + T + &1⟧, f)",
					By(
						data[1],
						At(real_continuous.ContinuousOnSubset, f, line, target),
						At(set_order.SubsetUniv, target)))
				substitution := arg.Have(
					"change variables by the translation",
					"real_integral(λt:real. f(t + T) * &1, a, b) = real_integral(f, a + T, b + T)",
					By(
						data[0],
						shiftInside,
						continuous,
						At(real_integral.IntegralSubstitution, f, shift, unit, a, b,
							arg.TermAs[Real]("a + T - &1"), arg.TermAs[Real]("b + T + &1")),
						At(real_continuous.ContinuousOnConst, arg.TermAs[Real]("&1"), interval)))
				periodicIntegral := arg.Simplified(substitution, Fwd(data[2]), Fwd(real_ring.MulRightId))
				arg.Show(
					"periodicity restores the original integrand",
					By(periodicIntegral))
			})
			addOriented := ctx.Lemma(Statement{
				Binders:    "∀f:(real → real). ∀a b c:real.",
				Hypotheses: []string{"real_continuous_on(𝕌, f)"},
				Conclusion: "real_integral(f, a, b) + real_integral(f, b, c) = real_integral(f, a, c)",
			}, func(arg *Argument, f *Arrow[Real, Real], a, b, c *Expr[Real], continuous Fact) {
				interval := arg.TermAs[Set[Real]]("⟦min(a, min(b, c)), max(a, max(b, c))⟧")
				bounds := arg.Have(
					"the interval from the smallest to largest point contains all three",
					"min(a, min(b, c)) ≤ a ∧ "+
						"a ≤ max(a, max(b, c)) ∧ "+
						"min(a, min(b, c)) ≤ b ∧ "+
						"b ≤ max(a, max(b, c)) ∧ "+
						"min(a, min(b, c)) ≤ c ∧ "+
						"c ≤ max(a, max(b, c))",
					ByArith())
				continuousInterval := arg.Have(
					"the integrand is continuous on the containing interval",
					"real_continuous_on(⟦min(a, min(b, c)), max(a, max(b, c))⟧, f)",
					By(
						continuous,
						At(real_continuous.ContinuousOnSubset, f, arg.TermAs[Set[Real]]("𝕌"), interval),
						At(set_order.SubsetUniv, interval)))
				arg.Show(
					"the oriented integral adds through the middle point",
					By(
						bounds,
						continuousInterval,
						At(real_integral.IntegralAdditive, f,
							arg.TermAs[Real]("min(a, min(b, c))"), arg.TermAs[Real]("max(a, max(b, c))"), a, b, c)))
			})
			wholePeriod := ctx.Lemma(Statement{
				Binders:    "∀f:(real → real). ∀b T:real.",
				Hypotheses: []string{"real_continuous_on(𝕌, f)", "∀t:real. f(t + T) = f(t)"},
				Conclusion: "real_integral(f, b, b + T) = real_integral(f, &0, T)",
			}, func(a *Argument, f *Arrow[Real, Real], b, T *Expr[Real], assumptions Fact) {
				data := a.Conjuncts(
					assumptions,
					"the periodic integrand is continuous",
					"the integrand repeats after the shift")
				origin := a.TermAs[Real]("&0")
				end := a.TermAs[Real]("b + T")
				a.Cases(a.TermAs[Bool]("&0 ≤ b"))
				a.When(
					"starting after zero, compare the two integrals by canceling the translated prefix",
					func(c *Argument, nonnegative Fact) {
						prefix := c.Have(
							"the prefix from zero to b repeats one period later",
							"real_integral(f, &0 + T, b + T) = real_integral(f, &0, b)",
							By(nonnegative, data[0], data[1], At(translatePeriod, f, origin, b, T)))
						c.Show(
							"subtract equal prefixes from the two cuts of the same integral",
							ByArith(prefix, data[0], At(addOriented, f, origin, b, end), At(addOriented, f, origin, T, end)))
					})
				a.Otherwise(
					"starting before zero, compare the two integrals by canceling the translated suffix",
					func(c *Argument, negative Fact) {
						before := c.Have(
							"the starting point precedes zero",
							"b ≤ &0",
							ByArith(negative))
						suffix := c.Have(
							"the suffix from b to zero repeats one period later",
							"real_integral(f, b + T, &0 + T) = real_integral(f, b, &0)",
							By(before, data[0], data[1], At(translatePeriod, f, b, origin, T)))
						c.Show(
							"subtract equal suffixes from the two cuts of the same integral",
							ByArith(suffix, data[0], At(addOriented, f, b, origin, T), At(addOriented, f, b, end, T)))
					})
			})
			fanCoordinates := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real).",
				Hypotheses: []string{"polygon_fan(S, n, a, v)"},
				Conclusion: "0 < n ∧ " +
					"a(n) = a(0) + &2 * π ∧ " +
					"v(n) = v(0) ∧ " +
					"(∀i:num. " +
					"    i < n ⇒ " +
					"    v(i) ∈ S ∧ " +
					"    a(i) < a(i + 1) ∧ " +
					"    (∀t:real. a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ «angularSupport»(S, t) = «projection»(v(i), t)))",
			}, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], n *Expr[Nat], a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real], fan Fact) {
				pieces := arg.Unfolded(fan, PolygonFanDef)
				coordinates := arg.Simplified(pieces, Fwd(polarProjection))
				arg.Show(
					"read every supporting dot product as a coordinate projection",
					By(coordinates))
			})
			outgoingArc := ctx.Lemma(Statement{
				Binders:    "∀S:set(num → real). ∀n:num. ∀a:(num → real). ∀v:(num → num → real). ∀i:num.",
				Hypotheses: []string{"polygon_fan(S, n, a, v)", "i < n"},
				Conclusion: "∃r:real. " +
					"    a(i + 1) < r ∧ " +
					"    (∀t:real. a(i + 1) ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t))",
			}, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], n *Expr[Nat], a *Arrow[Nat, Real],
				v *Arrow2[Nat, Nat, Real], i *Expr[Nat], given Fact) {
				fan := arg.Have(
					"the fan gives ordered arcs with periodic endpoints and specified support",
					"0 < n ∧ "+
						"a(n) = a(0) + &2 * π ∧ "+
						"v(n) = v(0) ∧ "+
						"(∀j:num. "+
						"    j < n ⇒ "+
						"    v(j) ∈ S ∧ "+
						"    a(j) < a(j + 1) ∧ "+
						"    (∀t:real. a(j) ≤ t ∧ t ≤ a(j + 1) ⇒ «angularSupport»(S, t) = «projection»(v(j), t)))",
					By(given, At(fanCoordinates, S, n, a, v)))
				data := arg.Conjuncts(
					fan,
					"there is a first arc",
					"the fan spans one revolution",
					"the last vertex is the first vertex",
					"each arc uses its designated supporting vertex")
				arg.Cases(arg.TermAs[Bool]("i + 1 < n"))
				arg.When(
					"at an interior seam take the next listed arc",
					func(b *Argument, interior Fact) {
						b.Take(b.TermAs[Real]("a((i + 1) + 1)"))
						b.Show(
							"the next listed vertex supports its complete arc",
							By(data[3].At(b.TermAs[Nat]("i + 1")), interior))
					})
				arg.Otherwise(
					"at the closing seam take the first arc shifted by one revolution",
					func(b *Argument, last Fact) {
						end := b.Have(
							"the next index is the closing index",
							"i + 1 = n",
							ByArith(last, given))
						b.Take(b.TermAs[Real]("a(1) + &2 * π"))
						b.Do(SplitConj(
							Case(
								"the translated first arc still has positive length",
								ByArith(data[3].At(b.TermAs[Nat]("0")), data[0], end, data[1])),
							Case(
								"shifting each direction back to the first arc preserves support and projection",
								Derive(func(c *Argument) {
									c.FixAs[Real]("t")
									within := c.Assume()
									shifted := c.TermAs[Real]("t - &2 * π")
									shiftedInside := c.Have(
										"subtracting a period lands in the first arc",
										"a(0) ≤ t - &2 * π ∧ t - &2 * π ≤ a(1)",
										ByArith(end, data[1], within))
									first := c.Have(
										"the first vertex supports every angle in the first arc",
										"∀q:real. a(0) ≤ q ∧ q ≤ a(1) ⇒ «angularSupport»(S, q) = «projection»(v(0), q)",
										By(data[3].At(c.TermAs[Nat]("0")), data[0]))
									shiftedSupport := c.Have(
										"read the support at the shifted angle from the first arc",
										"«angularSupport»(S, t - &2 * π) = «projection»(v(0), t - &2 * π)",
										By(first.At(shifted), shiftedInside))
									shift := c.Have(
										"adding the period recovers the original angle",
										"(t - &2 * π) + &2 * π = t",
										ByArith())
									direction := c.Have(
										"the direction is unchanged by the shift",
										"polar_direction(t) = polar_direction(t - &2 * π)",
										By(shift, At(polarPeriod, shifted)))
									coordinates := c.Have(
										"both trigonometric coordinates are unchanged by the shift",
										"cos(t) = cos(t - &2 * π) ∧ sin(t) = sin(t - &2 * π)",
										By(shift, At(real_trigonometry.CosPeriodic, shifted), At(real_trigonometry.SinPeriodic, shifted)))
									c.Show(
										"restore the original angle and read the closing vertex as the first",
										By(Normalized, data[2], end, direction, shiftedSupport, coordinates))
								}))))
					})
			})
			return ctx.Theorem(headline, func(arg *Argument, S *Expr[Set[Fun[Nat, Real]]], n *Expr[Nat],
				a *Arrow[Nat, Real], v *Arrow2[Nat, Nat, Real], given Fact) {
				data := arg.Conjuncts(
					given,
					"the vertex set is finite",
					"the vertex set is inhabited",
					"the angle and vertex lists form a polygon fan")
				fan := arg.Have(
					"read the geometry of the fan in coordinates",
					"0 < n ∧ "+
						"a(n) = a(0) + &2 * π ∧ "+
						"v(n) = v(0) ∧ "+
						"(∀j:num. "+
						"    j < n ⇒ "+
						"    v(j) ∈ S ∧ "+
						"    a(j) < a(j + 1) ∧ "+
						"    (∀t:real. a(j) ≤ t ∧ t ≤ a(j + 1) ⇒ «angularSupport»(S, t) = «projection»(v(j), t)))",
					By(data[2], At(fanCoordinates, S, n, a, v)))
				fanData := arg.Conjuncts(
					fan,
					"the fan contains at least one arc",
					"the angles span one revolution",
					"the polygon returns to the first vertex",
					"each arc has its own supporting vertex")
				angularSupport := arg.TermAs[Fun[Real, Real]]("λt:real. «angularSupport»(S, t)")
				primitives := arg.TermAs[Fun[Nat, Real]]("λi:num. «primitive»(v(i), a(i))")
				edges := arg.TermAs[Fun[Nat, Real]]("λi:num. dist⟨2⟩(v(i), v(i + 1))")
				arcs := arg.Have(
					"each arc contributes its next edge plus a correction from the primitive values",
					Statement{
						Binders: "∀i:num.", Hypotheses: []string{"i < n"},
						Conclusion: "a(i) ≤ a(i + 1) ∧ " +
							"real_has_integral(λt:real. «angularSupport»(S, t), " +
							"    a(i), " +
							"    a(i + 1), " +
							"    dist⟨2⟩(v(i), v(i + 1)) + «primitive»(v(i + 1), a(i + 1)) - «primitive»(v(i), a(i)))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						index := b.Assume()
						arc := b.Have(
							"the fan describes the support throughout the current arc",
							"v(i) ∈ S ∧ "+
								"a(i) < a(i + 1) ∧ "+
								"(∀t:real. a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ «angularSupport»(S, t) = «projection»(v(i), t))",
							By(fanData[3].At(i), index))
						arcData := b.Conjuncts(
							arc,
							"the current vertex is in the set",
							"the current arc is ordered",
							"the current vertex projects to the support throughout its arc")
						r, outgoing := b.ObtainAs[Real](
							"take the outgoing arc with its supporting vertex",
							"∃r:real. "+
								"    a(i + 1) < r ∧ "+
								"    (∀t:real. a(i + 1) ≤ t ∧ t ≤ r ⇒ «angularSupport»(S, t) = «projection»(v(i + 1), t))",
							By(index, data[2], At(outgoingArc, S, n, a, v, i)))
						outgoingData := b.Conjuncts(
							outgoing,
							"the outgoing arc has positive length",
							"the outgoing vertex realizes the support there")
						left := b.TermAs[Real]("a(i)")
						right := b.TermAs[Real]("a(i + 1)")
						u := b.TermAs[Fun[Nat, Real]]("v(i)")
						w := b.TermAs[Fun[Nat, Real]]("v(i + 1)")
						ordered := b.Have(
							"the endpoints of the current arc are ordered",
							"a(i) ≤ a(i + 1)",
							ByArith(arcData[1]))
						tie := b.Have(
							"both projections equal the support at the common endpoint",
							"«projection»(v(i), a(i + 1)) = «projection»(v(i + 1), a(i + 1))",
							By(
								arcData[2].At(right),
								outgoingData[1].At(right),
								ordered,
								outgoingData[0],
								real_order_ring.LessEqRefl,
								real_order_ring.LessEqOfLessThan))
						edge := b.Have(
							"at the seam the primitive drop equals the distance between vertices",
							"dist⟨2⟩(v(i), v(i + 1)) = «primitive»(v(i), a(i + 1)) - «primitive»(v(i + 1), a(i + 1))",
							By(
								data[0],
								data[1],
								arcData[0],
								outgoingData[0],
								tie,
								outgoingData[1],
								At(seamLength, S, u, w, right, r)))
						area := b.Have(
							"integrate the current vertex projection using its primitive",
							"real_has_integral(λt:real. «projection»(v(i), t), "+
								"    a(i), "+
								"    a(i + 1), "+
								"    «primitive»(v(i), a(i + 1)) - «primitive»(v(i), a(i)))",
							By(ordered, At(arcPrimitive, b.TermAs[Real]("v(i, 0)"), b.TermAs[Real]("v(i, 1)"), left, right)))
						agrees := b.Have(
							"the projection and support agree on the closed arc",
							"∀t:real. a(i) ≤ t ∧ t ≤ a(i + 1) ⇒ «projection»(v(i), t) = «angularSupport»(S, t)",
							By(arcData[2]))
						correction := b.Have(
							"extract the edge length and leave consecutive endpoint terms",
							"«primitive»(v(i), a(i + 1)) - «primitive»(v(i), a(i)) = "+
								"dist⟨2⟩(v(i), v(i + 1)) + «primitive»(v(i + 1), a(i + 1)) - «primitive»(v(i), a(i))",
							ByArith(edge))
						b.Show(
							"transfer the projection integral to the support",
							By(
								agrees,
								correction,
								ordered,
								area,
								At(real_integral.HasIntegralCongruence, b.TermAs[Fun[Real, Real]]("λt:real. «projection»(v(i), t)"),
									angularSupport, left, right,
									b.TermAs[Real]("«primitive»(v(i), a(i + 1)) - «primitive»(v(i), a(i))"))))
					}))
				integral := arg.Have(
					"summing over the fan telescopes to the edge sum and two endpoint terms",
					"real_integral(λt:real. «angularSupport»(S, t), a(0), a(n)) = "+
						"Σ_{i<n} dist⟨2⟩(v(i), v(i + 1)) + «primitive»(v(n), a(n)) - «primitive»(v(0), a(0))",
					By(arcs, At(integralOfArcs, angularSupport, a, primitives, edges, n)))
				cancel := arg.Have(
					"the same vertex after one full turn has the same primitive value",
					"«primitive»(v(n), a(n)) = «primitive»(v(0), a(0))",
					Simp(
						Fwd(fanData[1]),
						Fwd(fanData[2]),
						Fwd(real_trigonometry.CosPeriodic),
						Fwd(real_trigonometry.SinPeriodic)),
					Basic())
				periodic := arg.Have(
					"the angular support repeats after a full turn",
					"∀t:real. «angularSupport»(S, t + &2 * π) = «angularSupport»(S, t)",
					Derive(func(b *Argument) {
						t := b.FixAs[Real]("t")
						b.Show(
							"read support at the same direction",
							By(At(polarPeriod, t)))
					}))
				continuous := arg.Have(
					"a finite nonempty vertex set gives a continuous angular support",
					"real_continuous_on(𝕌, λt:real. «angularSupport»(S, t))",
					By(data[0], data[1], PlaneSupportContinuous.At(S)))
				fullTurn := arg.Have(
					"a full turn integrates to the same value from the standard starting angle",
					"real_integral(λt:real. «angularSupport»(S, t), a(0), a(n)) = "+
						"real_integral(λt:real. «angularSupport»(S, t), &0, &2 * π)",
					By(
						fanData[1],
						continuous,
						periodic,
						At(wholePeriod, angularSupport, arg.TermAs[Real]("a(0)"), arg.TermAs[Real]("&2 * π"))))
				arg.Show(
					"twice the half-arc width is the sum of the polygon edge lengths",
					Simp(Fwd(PlaneWidthDef), Fwd(HalfArcDef)),
					ByArith(integral, cancel, fullTurn))
			})

		}),
})}

// PlanePairWidth — the mean width of two points is their distance: with b − a = r·(cos θ, sin θ),
// r ≥ 0, the half-turn of directions centred on θ sees b at least as far out as a, since b
// exceeds a there by r·cos(t − θ) ≥ 0, and the opposite half-turn sees a; so the two half-turns
// are a fan of the pair with vertices b and a, whose perimeter, twice the width, runs from b to
// a and back.
var PlanePairWidth = planePairWidthThm{family.Add(registry.ProofEntry{
	Name: "PlanePairWidth",
	Key:  "prop_f1322395a35dee7e",
	Build: family.Theorem("∀a b:(num → real). plane_width({a, b}) = dist⟨2⟩(a, b)",
		func(arg *Argument, a, b *Arrow[Nat, Real]) {
			_, θ, polar := arg.Obtain2As[Real, Real](
				"the difference b − a has a length r and a direction θ",
				"∃r θ:real. &0 ≤ r ∧ b(0) - a(0) = r * cos(θ) ∧ b(1) - a(1) = r * sin(θ)",
				Derive(func(c *Argument) {
					c.Cases(c.TermAs[Bool]("b(0) - a(0) ≠ &0 ∨ b(1) - a(1) ≠ &0"))
					c.When(
						"a nonzero difference has polar coordinates",
						func(d *Argument, nonzero Fact) {
							ρ, t, coordinates := d.Obtain2As[Real, Real](
								"a positive radius and an angle",
								"∃r t:real. &0 < r ∧ &0 ≤ t ∧ t < &2 * π ∧ b(0) - a(0) = r * cos(t) ∧ b(1) - a(1) = r * sin(t)",
								By(
									nonzero,
									At(
										real_trigonometry.PlanePolarCoordinates,
										d.TermAs[Real]("b(0) - a(0)"),
										d.TermAs[Real]("b(1) - a(1)"))))
							d.Take(ρ)
							d.Take(t)
							d.Show(
								"the radius is positive",
								ByArith(coordinates))
						})
					c.Otherwise(
						"a zero difference has length zero in any direction",
						func(d *Argument, zero Fact) {
							d.Take(d.TermAs[Real]("&0"))
							d.Take(d.TermAs[Real]("&0"))
							d.Show(
								"both coordinates vanish",
								ByArith(zero))
						})
				}))
			length := arg.Conjuncts(
				polar,
				"the length is not negative",
				"the first coordinate of b − a",
				"the second coordinate of b − a")[0]
			difference := arg.Have(
				"in the direction t, b exceeds a by r·cos(t − θ)",
				"∀t:real. ⟪b, polar_direction(t)⟫_2 - ⟪a, polar_direction(t)⟫_2 = r * cos(t - θ)",
				Derive(func(c *Argument) {
					t := c.FixAs[Real]("t")
					direction := c.TermAs[Fun[Nat, Real]]("polar_direction(t)")
					c.Show(
						"expand the dot products and the cosine of the difference",
						ByArith(
							polar,
							At(finite_polyhedra.PlaneDotCoordinates, b, direction),
							At(finite_polyhedra.PlaneDotCoordinates, a, direction),
							polar_coordinates.PolarDirectionDef,
							At(real_trigonometry.CosSub, t, θ)))
				}))
			support := arg.Have(
				"the support of the pair in a direction is the larger of the two values",
				"∀u:(num → real). plane_support({a, b}, u) = max(⟪a, u⟫_2, ⟪b, u⟫_2)",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("u")
					values := c.Have(
						"the pair takes the two values",
						"{⟪w, u⟫_2:real | w:num → real | w ∈ {a, b}} = {⟪a, u⟫_2, ⟪b, u⟫_2}",
						BySets())
					c.Show(
						"and the supremum of two values is the larger",
						Simp(Fwd(finite_polyhedra.PlaneSupportDef)),
						values.Rw(),
						Cite(real_sup_inf.SupPairIsMax))
				}))
			fan := arg.Have(
				"the half-turn centred on θ, where b supports, and the "+
					"opposite half-turn, where a supports, are a fan of the pair",
				"polygon_fan({a, b}, 2, λi:num. θ - π / &2 + &i * π, λi:num. COND(i = 1, a, b))",
				Unfold(PolygonFanDef),
				SplitConjAll(
					Case(
						"there are two arcs",
						ByArith()),
					Case(
						"the last angle closes the turn",
						ByArith()),
					Case(
						"the last vertex is the first",
						ByArith()),
					Case(
						"on each arc its vertex is a point of the pair attaining the support",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							c.Cases(c.TermAs[Bool]("i = 0"))
							c.When(
								"on the first half-turn cos(t − θ) ≥ 0, so b supports",
								func(d *Argument, first Fact) {
									d.Show(
										"the arc from θ − π/2 to θ + π/2",
										Simp(Fwd(first)),
										SplitConjAll(
											Case(
												"b is a point of the pair",
												BySets()),
											Case(
												"the arc has positive length",
												ByArith(real_trigonometry.PiBounds)),
											Case(
												"at each of its directions b is at least as far out as a",
												Derive(func(e *Argument) {
													t := e.FixAs[Real]("t")
													within := e.Assume()
													e.Show(
														"r and cos(t − θ) are not negative",
														ByArith(
															At(support, e.TermAs[Fun[Nat, Real]]("polar_direction(t)")),
															At(difference, t),
															length,
															within,
															At(real_trigonometry.CosNonnegHalfPi, e.TermAs[Real]("t - θ"))))
												}))))
								})
							c.Otherwise(
								"on the second half-turn cos(t − θ) ≤ 0, so a supports",
								func(d *Argument, notFirst Fact) {
									second := d.Have(
										"it is the second arc",
										"i = 1",
										ByArith(notFirst, below))
									d.Show(
										"the arc from θ + π/2 to θ + 3π/2",
										Simp(Fwd(second)),
										SplitConjAll(
											Case(
												"a is a point of the pair",
												BySets()),
											Case(
												"the arc has positive length",
												ByArith(real_trigonometry.PiBounds)),
											Case(
												"at each of its directions a is at least as far out as b",
												Derive(func(e *Argument) {
													t := e.FixAs[Real]("t")
													within := e.Assume()
													turned := e.TermAs[Real]("t - θ - π")
													e.Show(
														"cos(t − θ) is minus the cosine of t − θ − π, which is not negative",
														ByArith(
															At(support, e.TermAs[Fun[Nat, Real]]("polar_direction(t)")),
															At(difference, t),
															length,
															within,
															At(real_trigonometry.CosNonnegHalfPi, turned),
															At(real_trigonometry.CosAddPi, turned)))
												}))))
								})
						}))))
			pair := arg.Have(
				"the pair is finite and not empty",
				"finite({a, b}) ∧ {a, b} ≠ ∅",
				SplitConj(
					Case(
						"two points are finitely many",
						By(
							At(finite_set.FiniteInsert.Inst[Fun[Nat, Real]](), a, arg.TermAs[Set[Fun[Nat, Real]]]("{b}")),
							At(finite_set.FiniteSing.Inst[Fun[Nat, Real]](), b))),
					Case(
						"and a is one of them",
						By(At(
							set_algebra.InsertNotEmpty.Inst[Fun[Nat, Real]](), arg.TermAs[Set[Fun[Nat, Real]]]("{b}"), a)))))
			perimeter := arg.Have(
				"twice the width is the perimeter of the fan",
				"&2 * plane_width({a, b}) = Σ_{i<2} dist⟨2⟩(COND(i = 1, a, b), COND(i + 1 = 1, a, b))",
				By(
					pair,
					fan,
					At(
						PlaneWidth,
						arg.TermAs[Set[Fun[Nat, Real]]]("{a, b}"),
						arg.TermAs[Nat]("2"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. θ - π / &2 + &i * π"),
						arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. COND(i = 1, a, b)"))))
			arg.Show(
				"which runs from b to a and back",
				ByArith(
					perimeter,
					At(
						real_sum.BelowClauses,
						arg.TermAs[Fun[Nat, Real]]("λi:num. dist⟨2⟩(COND(i = 1, a, b), COND(i + 1 = 1, a, b))")),
					At(euclidean.DistSym, arg.TermAs[Nat]("2"), a, b)))
		}),
})}

// WidthConvexPoint — the width of a finite set with one more point is convex in the point: in
// each direction every point of Z lies below the supports of Z with x and of Z with y, so below
// their mixture, and the projection of the mixed point is the mixture of the projections of x and
// y, so the support of Z with the mixed point is at most the mixture of the two supports; each
// support integrates over a turn to twice its width, and integrating keeps the inequality.
var WidthConvexPoint = widthConvexPointThm{family.Add(registry.ProofEntry{
	Name: "WidthConvexPoint",
	Key:  "prop_9384540fe3178100",
	Reading: "The width of a finite set Z with one more point is convex in the point: at (1 - t)x " +
		"+ ty it is at most (1 - t) times the width of Z with x plus t times the width of Z with y.",
	Build: family.Sections(Statement{
		Binders: "∀Z:set(num → real). ∀x y:(num → real). ∀t:real.",
		Hypotheses: []string{
			"finite(Z)",
			"&0 ≤ t",
			"t ≤ &1",
		},
		Conclusion: "plane_width(Z ∪ {«mixedPoint»}) ≤ " +
			"(&1 - t) * plane_width(Z ∪ {x}) + t * plane_width(Z ∪ {y})",
		Abbrev: Abbrev{
			// The point (1 - t)x + ty.
			{Name: "mixedPoint", Text: "λk:num. (&1 - t) * x(k) + t * y(k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		supportConvex := ctx.Lemma(Statement{
			Binders: "∀Z:set(num → real). ∀x y:(num → real). ∀t:real. ∀u:(num → real).",
			Hypotheses: []string{
				"finite(Z)",
				"&0 ≤ t",
				"t ≤ &1",
			},
			Conclusion: "plane_support(Z ∪ {«mixedPoint»}, u) ≤ «mixedSupport»",
			Abbrev: Abbrev{
				// The supports of Z with x and of Z with y in the direction u, mixed at the weight t.
				{Name: "mixedSupport", Text: "(&1 - t) * plane_support(Z ∪ {x}, u) + " +
					"t * plane_support(Z ∪ {y}, u)"},
			},
		}, func(
			a *Argument,
			Z *Expr[Set[Fun[Nat, Real]]],
			x, y *Arrow[Nat, Real],
			t *Expr[Real],
			u *Arrow[Nat, Real],
			finite, lower, upper Fact,
		) {
			withX := a.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {x}")
			withY := a.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {y}")
			pointX := a.TermAs[Set[Fun[Nat, Real]]]("{x}")
			pointY := a.TermAs[Set[Fun[Nat, Real]]]("{y}")
			mixed := a.TermAs[Fun[Nat, Real]]("«mixedPoint»")
			withMixed := a.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {«mixedPoint»}")
			finiteWith := a.Have(
				"Z with x and Z with y are finite",
				"finite(Z ∪ {x}) ∧ finite(Z ∪ {y})",
				By(
					finite,
					finite_set.FiniteUnion.At(Z, pointX),
					finite_set.FiniteUnion.At(Z, pointY),
					finite_set.FiniteSing.At(x),
					finite_set.FiniteSing.At(y)))
			oldBelow := a.Have(
				"a point of Z lies below the support of Z with x and of Z with y, so below their mixture",
				"∀v:(num → real). v ∈ Z ⇒ ⟪v, u⟫_2 ≤ «mixedSupport»",
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					inZ := b.Assume()
					b.Show(
						"v lies in Z with x and in Z with y, below both supports, and t lies in [0, 1]",
						ByArith(
							inZ,
							finiteWith,
							lower,
							upper,
							set_basic.InUnion.At(Z, pointX, v),
							set_basic.InUnion.At(Z, pointY, v),
							finite_polyhedra.PointBelowSupport.At(withX, v, u),
							finite_polyhedra.PointBelowSupport.At(withY, v, u)))
				}))
			mixedBelow := a.Have(
				"the projection of the mixed point is the mixture of "+
					"the projections of x and y, each below its support",
				"⟪«mixedPoint», u⟫_2 ≤ «mixedSupport»",
				ByArith(
					finiteWith,
					lower,
					upper,
					set_basic.InUnion.At(Z, pointX, x),
					set_basic.InUnion.At(Z, pointY, y),
					set_basic.InSing.At(x, x),
					set_basic.InSing.At(y, y),
					finite_polyhedra.PointBelowSupport.At(withX, x, u),
					finite_polyhedra.PointBelowSupport.At(withY, y, u),
					finite_polyhedra.PlaneDotCoordinates.At(mixed, u),
					finite_polyhedra.PlaneDotCoordinates.At(x, u),
					finite_polyhedra.PlaneDotCoordinates.At(y, u)))
			unionBelow := a.Have(
				"so every point of Z with the mixed point lies below the mixture",
				"∀v:(num → real). v ∈ Z ∪ {«mixedPoint»} ⇒ ⟪v, u⟫_2 ≤ «mixedSupport»",
				BySets(oldBelow, mixedBelow))
			nonempty := a.Have(
				"the mixed point lies in Z with it, which is therefore not empty",
				"Z ∪ {«mixedPoint»} ≠ ∅",
				By(
					set_basic.MemberNotEmpty.At(withMixed),
					set_basic.InUnion.At(Z, a.TermAs[Set[Fun[Nat, Real]]]("{«mixedPoint»}"), mixed),
					set_basic.InSing.At(mixed, mixed)))
			a.Show(
				"so the mixture bounds the support of Z with the mixed point",
				By(
					nonempty,
					unionBelow,
					finite_polyhedra.SupportLeastBound.At(withMixed, u, a.TermAs[Real]("«mixedSupport»"))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			Z *Expr[Set[Fun[Nat, Real]]],
			x, y *Arrow[Nat, Real],
			t *Expr[Real],
			finite, lower, upper Fact,
		) {
			zero := a.TermAs[Real]("&0")
			turn := a.TermAs[Real]("&2 * π")
			supportX := a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(Z ∪ {x}, polar_direction(θ))")
			supportY := a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(Z ∪ {y}, polar_direction(θ))")
			withPoint := a.Have(
				"Z with any one point more is finite and nonempty, so "+
					"its support integrates over a turn to twice its width",
				"∀p:(num → real). "+
					"    real_has_integral(λθ:real. plane_support(Z ∪ {p}, polar_direction(θ)), "+
					"        &0, "+
					"        &2 * π, "+
					"        &2 * plane_width(Z ∪ {p}))",
				Derive(func(b *Argument) {
					p := b.FixAs[Fun[Nat, Real]]("p")
					point := b.TermAs[Set[Fun[Nat, Real]]]("{p}")
					with := b.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {p}")
					b.Show(
						"Z with p is finite and holds p",
						By(
							finite,
							At(PlaneSupportIntegral, with),
							finite_set.FiniteUnion.At(Z, point),
							finite_set.FiniteSing.At(p),
							set_basic.MemberNotEmpty.At(with),
							set_basic.InUnion.At(Z, point, p),
							set_basic.InSing.At(p, p)))
				}))
			mixtureIntegral := a.Have(
				"the mixture of the supports of Z with x and of Z "+
					"with y integrates to the mixture of twice their widths",
				"real_has_integral(λθ:real. "+
					"        (&1 - t) * plane_support(Z ∪ {x}, polar_direction(θ)) + "+
					"        t * plane_support(Z ∪ {y}, polar_direction(θ)), "+
					"    &0, "+
					"    &2 * π, "+
					"    (&1 - t) * (&2 * plane_width(Z ∪ {x})) + t * (&2 * plane_width(Z ∪ {y})))",
				By(
					withPoint.At(x),
					withPoint.At(y),
					real_integral.HasIntegralScale.At(
						supportX, zero, turn, a.TermAs[Real]("&2 * plane_width(Z ∪ {x})"), a.TermAs[Real]("&1 - t")),
					real_integral.HasIntegralScale.At(
						supportY, zero, turn, a.TermAs[Real]("&2 * plane_width(Z ∪ {y})"), t),
					real_integral.HasIntegralAdd.At(
						a.TermAs[Fun[Real, Real]]("λθ:real. (&1 - t) * plane_support(Z ∪ {x}, polar_direction(θ))"),
						a.TermAs[Fun[Real, Real]]("λθ:real. t * plane_support(Z ∪ {y}, polar_direction(θ))"),
						zero,
						turn,
						a.TermAs[Real]("(&1 - t) * (&2 * plane_width(Z ∪ {x}))"),
						a.TermAs[Real]("t * (&2 * plane_width(Z ∪ {y}))"))))
			a.Show(
				"direction by direction the support with the mixed point lies below the "+
					"mixture, so its integral over a turn lies below the mixture of theirs",
				ByArith(
					withPoint.At(a.TermAs[Fun[Nat, Real]]("«mixedPoint»")),
					finite,
					lower,
					upper,
					mixtureIntegral,
					At(supportConvex, Z, x, y, t),
					real_integral.HasIntegralLessEq.At(
						a.TermAs[Fun[Real, Real]]("λθ:real. plane_support(Z ∪ {«mixedPoint»}, polar_direction(θ))"),
						a.TermAs[Fun[Real, Real]](
							"λθ:real. "+
								"    (&1 - t) * plane_support(Z ∪ {x}, polar_direction(θ)) + "+
								"    t * plane_support(Z ∪ {y}, polar_direction(θ))"),
						zero,
						turn,
						a.TermAs[Real]("&2 * plane_width(Z ∪ {«mixedPoint»})"),
						a.TermAs[Real]("(&1 - t) * (&2 * plane_width(Z ∪ {x})) + t * (&2 * plane_width(Z ∪ {y}))"))))
		})
	}),
})}
