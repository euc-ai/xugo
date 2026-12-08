package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/closed_divisor"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/divisor_lattice_correspondence"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricDedekindCharts — the geometric curve lies over its line, and its
// charts meet the conditions closed_divisor asks: a nonzero ideal of a chart
// is invertible (GeometricPointsRegular); a maximal ideal of a chart is not
// zero, the coordinate being transcendental (smooth_curve.ChartMaximalNonzero),
// and is the component of a closed point (smooth_curve.CurveMaximalClosedPoint);
// and a closed point
// on both charts, rational over the algebraically closed constants, is cut
// from the ideal either component generates on the overlap
// (biaffine_rational_point.RationalPointOverlap).
var GeometricDedekindCharts = geometricDedekindChartsThm{family.Add(registry.ProofEntry{
	Name: "GeometricDedekindCharts",
	Key:  "prop_432ba86176cb43af",
	Build: family.Sections(Statement{
		Binders:    "∀X:geometric_curve_on(A).",
		Conclusion: "«overLine» ∧ «dedekindCharts»(«geometricChart0», «geometricChart1»)",
		Abbrev: Abbrev{
			{Name: "overLine", Text: "curve_over_line(«geometricFunctionField», " +
				"    algebraic_elements(X.ambient, X.constants), " +
				"    X.coordinate, " +
				"    «geometricChart0», " +
				"    «geometricChart1», " +
				"    «geometricOverlap»)"},
			{Name: "dedekindCharts", Text: "λB₀:set(A). λB₁:set(A). " +
				"    (∀N:set(A). " +
				"        ring_ideal(restrict_ring(«geometricRing», B₀), N) ∧ N ≠ {X.ambient.zero} ⇒ " +
				"        invertible_fractional(«geometricRing», B₀, N)) ∧ " +
				"    (∀N:set(A). " +
				"        ring_ideal(restrict_ring(«geometricRing», B₁), N) ∧ N ≠ {X.ambient.zero} ⇒ " +
				"        invertible_fractional(«geometricRing», B₁, N)) ∧ " +
				"    (∀p:set(A). " +
				"        maximal_ideal(restrict_ring(«geometricRing», B₀), p) ⇒ " +
				"        p ≠ {X.ambient.zero} ∧ " +
				"        (∃x:prod(set(A), set(A)). " +
				"            curve_closed_point(«geometricRing», B₀, B₁, «geometricOverlap», x) ∧ fst(x) = p)) ∧ " +
				"    (∀p:set(A). " +
				"        maximal_ideal(restrict_ring(«geometricRing», B₁), p) ⇒ " +
				"        p ≠ {X.ambient.zero} ∧ " +
				"        (∃x:prod(set(A), set(A)). " +
				"            curve_closed_point(«geometricRing», B₀, B₁, «geometricOverlap», x) ∧ snd(x) = p)) ∧ " +
				"    (∀x:prod(set(A), set(A)). " +
				"        curve_closed_point(«geometricRing», B₀, B₁, «geometricOverlap», x) ∧ " +
				"        fst(x) ≠ B₀ ∧ " +
				"        snd(x) ≠ B₁ ⇒ " +
				"        fst(x) = B₀ ∩ ideal_span(restrict_ring(«geometricRing», «geometricOverlap»), snd(x)) ∧ " +
				"        snd(x) = B₁ ∩ ideal_span(restrict_ring(«geometricRing», «geometricOverlap»), fst(x)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type pt = Prod[Set[A], Set[A]]
			maximalComponent := ctx.Lemma(Statement{
				Binders: "∀L:field_on(A). ∀k B₀ B₁ U:set(A). ∀s:A. ∀m:set(A).",
				Hypotheses: []string{
					"curve_over_line(L, k, s, B₀, B₁, U)",
					"maximal_ideal(restrict_ring(field_ring(L), B₀), m)",
				},
				Conclusion: "m ≠ {L.zero} ∧ " +
					"(∃P:prod(set(A), set(A)). curve_closed_point(field_ring(L), B₀, B₁, U, P) ∧ fst(P) = m)",
			}, func(
				a *Argument,
				L field.FieldFact[on.L],
				k, B0, B1, U *Expr[Set[A]],
				s *Expr[A],
				line Fact,
				m *Expr[Set[A]],
				maximal Fact,
			) {
				a.Show(
					"the zero ideal of a chart is not maximal, and a nonzero maximal ideal has its closed point",
					By(
						line,
						maximal,
						smooth_curve.ChartMaximalNonzero.Read(L).At(k, B0, B1, U, s, m),
						smooth_curve.CurveMaximalClosedPoint.Read(L).At(k, B0, B1, U, s, m)))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				x Fact,
			) {
				curveX := smooth_curve.ReadGeometricCurve(a, x)
				M, t := curveX.Ambient, curveX.Coordinate
				data := readGeometricCurve(a, x)
				F, ringG := data.field, data.ring
				kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
				ring := a.TermAs[RingOps[A]]("«geometricRing»")
				overlap := a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)")
				points := data.regularPoints(a)
				invertible0, invertible1, closedRegular := points.invertible0, points.invertible1, points.regular
				line := data.line
				swappedLine := a.Have(
					"read from its other chart it lies over the line of the inverse of t",
					"curve_over_line(«geometricFunctionField», "+
						"    algebraic_elements(X.ambient, X.constants), "+
						"    X.ambient.inv(X.coordinate), "+
						"    «geometricChart1», "+
						"    «geometricChart0», "+
						"    «geometricOverlap»)",
					By(line, data.operations, algebraic_curve.CurveSwap.Read(F).At(kG, S0, S1, U, t)))
				maximal0 := a.Simplified(
					GroupPremises(line, Read(maximalComponent, F).At(kG, S0, S1, U, t)),
					data.inGeometricRing...)
				maximal1 := a.Have(
					"a maximal ideal of chart one is nonzero, the second component of a closed point",
					Statement{
						Binders:    "∀m:set(A).",
						Hypotheses: []string{"maximal_ideal(restrict_ring(«geometricRing», «geometricChart1»), m)"},
						Conclusion: "m ≠ {X.ambient.zero} ∧ " +
							"(∃P:prod(set(A), set(A)). «geometricClosedPoint»(P) ∧ snd(P) = m)",
					},
					Derive(func(b *Argument) {
						m := b.FixAs[Set[A]]("m")
						maximal := b.Assume()
						read := b.Have(
							"read from chart one, m is nonzero and the first component of a closed point",
							"m ≠ {X.ambient.zero} ∧ "+
								"(∃Q:prod(set(A), set(A)). "+
								"    curve_closed_point(«geometricRing», "+
								"        «geometricChart1», "+
								"        «geometricChart0», "+
								"        «geometricOverlap», "+
								"        Q) ∧ "+
								"    fst(Q) = m)",
							By(
								swappedLine,
								maximal,
								b.Simplified(
									GroupPremises(
										swappedLine,
										Read(maximalComponent, F).At(kG, S1, S0, U, b.TermAs[A]("X.ambient.inv(X.coordinate)"), m)),
									data.inGeometricRing...)))
						parts := b.Conjuncts(
							read,
							"m is not the zero ideal",
							"and it is the first component of a closed point")
						nonzero := parts[0]
						Q, swappedPoint := b.UnpackAs[pt](parts[1], "Q")
						_, point := b.ObtainAs[pt](
							"so m is the second component of a closed point, Q with its components exchanged",
							"∃P:prod(set(A), set(A)). «geometricClosedPoint»(P) ∧ snd(P) = m",
							Derive(func(c *Argument) {
								c.Take(c.TermAs[pt]("(snd(Q), fst(Q))"))
								c.Show(
									"exchanging the components of a point exchanges its charts",
									By(swappedPoint, smooth_curve.ClosedPointSwap.At(ring, S1, S0, U, Q), pairs.Fst, pairs.Snd))
							}),
							Named("P"))
						b.Show(
							"m is nonzero and has its closed point",
							By(nonzero, point))
					}))
				datum := a.Have(
					"the charts and the overlap are a biaffine datum holding the algebraic constants",
					"biaffine(restrict_ring(«geometricRing», «geometricOverlap»), "+
						"    «geometricChart0», "+
						"    «geometricChart1», "+
						"    X.coordinate, "+
						"    X.ambient.inv(X.coordinate)) ∧ "+
						"ring_subfield(restrict_ring(«geometricRing», «geometricOverlap»), "+
						"    X.ambient.inv, "+
						"    algebraic_elements(X.ambient, X.constants)) ∧ "+
						"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart0» ∧ "+
						"algebraic_elements(X.ambient, X.constants) ⊆ «geometricChart1»",
					BySets(
						M,
						line,
						F,
						ringG,
						algebraic_curve.CurveOverItsLine.Read(F).At(kG, S0, S1, U, t),
						field.SubfieldRingSubfield.Read(F).At(kG, U)))
				contraction := a.Have(
					"a closed point on both charts is cut from the ideal either component generates",
					Statement{
						Binders: "∀P:prod(set(A), set(A)).",
						Hypotheses: []string{
							"«geometricClosedPoint»(P)",
							"fst(P) ≠ «geometricChart0»",
							"snd(P) ≠ «geometricChart1»",
						},
						Conclusion: "fst(P) = " +
							"«geometricChart0» ∩ ideal_span(restrict_ring(«geometricRing», «geometricOverlap»), snd(P)) ∧ " +
							"snd(P) = " +
							"«geometricChart1» ∩ ideal_span(restrict_ring(«geometricRing», «geometricOverlap»), fst(P))",
					},
					Derive(func(b *Argument) {
						P := b.FixAs[Prod[Set[A], Set[A]]]("P")
						point := b.Assume()
						rational := b.Have(
							"a closed point is regular, a rational point of the datum",
							"biaffine_rational_point(restrict_ring(«geometricRing», «geometricOverlap»), "+
								"    algebraic_elements(X.ambient, X.constants), "+
								"    «geometricChart0», "+
								"    «geometricChart1», "+
								"    P)",
							By(
								point,
								closedRegular.At(P),
								lattice_pair_twist.BiaffineRegularPointDef.At(ring, kG, S0, S1, U, P)))
						b.Show(
							"each component is cut from the ideal the first generates, which the second generates too",
							By(
								point,
								rational,
								datum,
								biaffine_rational_point.RationalPointOverlap.At(
									overlap,
									S0,
									S1,
									t,
									b.TermAs[A]("X.ambient.inv(X.coordinate)"),
									kG,
									b.TermAs[Fun[A, A]]("X.ambient.inv"),
									P),
								biaffine_rational_point.BiaffineRationalPointDef.At(overlap, kG, S0, S1, P)))
					}))
				a.Show(
					"the curve over its line, with these conditions on its charts",
					By(line, invertible0, invertible1, maximal0, maximal1, contraction))
			})
		}),
})}

// GeometricDivisorClasses — on the geometric curve every invertible pair is
// the pair of exactly one divisor, the divisor of a nonzero function has the
// pair of the multiples of its inverse, and the degree of invertible pairs
// takes every integer value. The charts are Dedekind (GeometricDedekindCharts),
// so an invertible pair is the pair of exactly one closed divisor and the
// closed principal divisor of f has the pair of the multiples of f⁻¹
// (divisor_lattice_correspondence.InvertiblePairHasDivisor,
// ClosedPrincipalDivisorPair); the closed points being the regular points, the
// closed divisors are the divisors of the curve and the orders of f at the
// closed points its principal divisor. A closed point Q has degree −1 and Q⁻¹
// degree 1 (curve_degree.RegularPointDegree), so their powers realize every
// degree (curve_degree.PairPowerDegree).
var GeometricDivisorClasses = geometricDivisorClassesThm{family.Add(registry.ProofEntry{
	Name: "GeometricDivisorClasses",
	Key:  "prop_320f0cce0f573aaf",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "(∀N:prod(set(A), set(A)). " +
			"    «geometricInvertible»(N) ⇒ " +
			"    (∃!D:(prod(set(A), set(A)) → int). " +
			"        «geometricDivisor»(D) ∧ «geometricDivisorPair»(D) = N)) ∧ " +
			"(∀f:A. " +
			"    f ∈ «geometricField» ∧ f ≠ X.ambient.zero ⇒ " +
			"    «geometricDivisor»(«principalDivisor»(f)) ∧ " +
			"    «geometricDivisorPair»(«principalDivisor»(f)) = " +
			"    lattice_pair_scale(X.ambient.mul, X.ambient.inv(f), «geometricStructurePair»)) ∧ " +
			"(∀d:int. ∃N:prod(set(A), set(A)). «geometricInvertible»(N) ∧ «geometricDegree»(N) = d)",
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			data := readGeometricCurve(a, x)
			F := data.field
			kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
			ring := a.TermAs[RingOps[A]]("«geometricRing»")
			dedekind := GroupPremises(GeometricDedekindCharts.Read(x))
			points := data.regularPoints(a)
			closedRegular, infinitelyMany := points.regular, points.infinite
			divisors := closedDivisorsRegular(a, data, closedRegular)
			unique := a.Have(
				"each invertible pair is the pair of exactly one divisor",
				Statement{
					Binders:    "∀N:prod(set(A), set(A)).",
					Hypotheses: []string{"«geometricInvertible»(N)"},
					Conclusion: "∃!D:(prod(set(A), set(A)) → int). " +
						"    «geometricDivisor»(D) ∧ «geometricDivisorPair»(D) = N",
				},
				Derive(func(b *Argument) {
					N := b.FixAs[Prod[Set[A], Set[A]]]("N")
					invertible := b.Assume()
					closedOnes := b.Have(
						"an invertible pair of a curve with Dedekind charts is the pair of exactly one closed divisor",
						"∃!D:(prod(set(A), set(A)) → int). "+
							"    closed_divisor(«geometricRing», "+
							"        «geometricChart0», "+
							"        «geometricChart1», "+
							"        «geometricOverlap», "+
							"        D) ∧ "+
							"    closed_divisor_pair(«geometricRing», "+
							"        «geometricChart0», "+
							"        «geometricChart1», "+
							"        «geometricOverlap», "+
							"        D) = "+
							"    N",
						By(
							invertible,
							dedekind,
							b.Simplified(
								divisor_lattice_correspondence.InvertiblePairHasDivisor.Read(F).At(kG, S0, S1, U, t, N),
								data.inGeometricRing...)))
					b.Show(
						"the closed divisors are the divisors of the geometric curve, with the same pairs",
						By(closedOnes, divisors, closed_divisor.ClosedDivisorPairDef))
				}))
			principal := a.Have(
				"the orders of a nonzero function at the closed points are its principal divisor",
				Statement{
					Binders:    "∀f:A.",
					Hypotheses: []string{"f ∈ «geometricField» ∧ f ≠ X.ambient.zero"},
					Conclusion: "«geometricDivisor»(«principalDivisor»(f)) ∧ " +
						"«geometricDivisorPair»(«principalDivisor»(f)) = " +
						"lattice_pair_scale(X.ambient.mul, X.ambient.inv(f), «geometricStructurePair»)",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[A]("f")
					nonzero := b.Assume()
					pair := b.Have(
						"the closed principal divisor of f is a closed divisor, whose pair is the multiples of f⁻¹",
						"closed_divisor(«geometricRing», "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    «geometricOverlap», "+
							"    closed_principal_divisor(«geometricRing», "+
							"        «geometricChart0», "+
							"        «geometricChart1», "+
							"        «geometricOverlap», "+
							"        f)) ∧ "+
							"closed_divisor_pair(«geometricRing», "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    «geometricOverlap», "+
							"    closed_principal_divisor(«geometricRing», "+
							"        «geometricChart0», "+
							"        «geometricChart1», "+
							"        «geometricOverlap», "+
							"        f)) = "+
							"lattice_pair_scale(X.ambient.mul, X.ambient.inv(f), «geometricStructurePair»)",
						By(
							nonzero,
							dedekind,
							b.Simplified(
								divisor_lattice_correspondence.ClosedPrincipalDivisorPair.Read(F).AsFact().At(
									kG, S0, S1, U, t, f),
								data.inGeometricRing...)))
					orders := b.Have(
						"its coefficients are the orders of f at the closed points, and zero off them",
						"closed_principal_divisor(«geometricRing», "+
							"    «geometricChart0», "+
							"    «geometricChart1», "+
							"    «geometricOverlap», "+
							"    f) = "+
							"«principalDivisor»(f)",
						Funext(),
						Derive(func(c *Argument) {
							P := c.FixAs[Prod[Set[A], Set[A]]]("P")
							c.Cases(c.TermAs[Bool]("«geometricClosedPoint»(P)"))
							c.When(
								"at a closed point the coefficient is the order of f",
								func(d *Argument, point Fact) {
									d.Show(
										"the principal divisor reads the order at a closed point",
										By(
											point,
											nonzero,
											dedekind,
											d.Simplified(
												divisor_lattice_correspondence.ClosedPrincipalDivisorOrder.Read(F).AsFact().At(
													kG, S0, S1, U, t, f, P),
												data.inGeometricRing...)))
								})
							c.Otherwise(
								"off the closed points a closed divisor vanishes",
								func(d *Argument, off Fact) {
									d.Show(
										"its support lies in the closed points",
										By(
											off,
											pair,
											closed_divisor.ClosedDivisorDef.At(
												ring,
												S0,
												S1,
												U,
												d.TermAs[Fun[Prod[Set[A], Set[A]], Int]](
													"closed_principal_divisor(«geometricRing», "+
														"    «geometricChart0», "+
														"    «geometricChart1», "+
														"    «geometricOverlap», "+
														"    f)"))))
								})
						}))
					b.Show(
						"the principal divisor is that closed divisor",
						By(pair, orders, divisors, closed_divisor.ClosedDivisorPairDef))
				}))
			nonempty := a.Have(
				"the geometric closed points form a nonempty set",
				"{P:prod(set(A), set(A)) | «geometricClosedPoint»(P)} ≠ ∅",
				By(infinitelyMany, finite_set.FiniteRules))
			Q, point := a.ObtainAs[Prod[Set[A], Set[A]]](
				"choose a geometric closed point",
				"∃Q:prod(set(A), set(A)). «geometricClosedPoint»(Q)",
				BySets(nonempty),
				Named("Q"))
			inverse := a.TermAs[Prod[Set[A], Set[A]]](
				"lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q)")
			pointDegrees := a.Have(
				"the regular point Q has degree −1, its inverse degree 1, both invertible",
				"«geometricInvertible»(Q) ∧ "+
					"«geometricInvertible»( "+
					"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q)) ∧ "+
					"«geometricDegree»(Q) = -&1 ∧ "+
					"«geometricDegree»( "+
					"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q)) = "+
					"&1",
				By(
					point,
					closedRegular.At(Q),
					data.line,
					data.ring,
					curve_degree.RegularPointDegree.Read(F).At(kG, S0, S1, U, t, Q)))
			degrees := a.Have(
				"every integer is the degree of an invertible pair: a power of Q or of Q⁻¹",
				"∀d:int. ∃N:prod(set(A), set(A)). «geometricInvertible»(N) ∧ «geometricDegree»(N) = d",
				Derive(func(b *Argument) {
					b.FixAs[Int]("d")
					b.Cases(b.TermAs[Bool]("&0 ≤ d"))
					b.When(
						"a degree d ≥ 0 is that of the d-th power of Q⁻¹",
						func(c *Argument, nonnegative Fact) {
							n := c.TermAs[Nat]("num_of_int(d)")
							c.Take(c.TermAs[Prod[Set[A], Set[A]]](
								"monoid_pow(«geometricPairProduct», " +
									"    «geometricStructurePair», " +
									"    lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q), " +
									"    num_of_int(d))"))
							power := c.Have(
								"the power of Q⁻¹ is invertible, of num_of_int(d) times its degree",
								"«geometricInvertible»(monoid_pow(«geometricPairProduct», "+
									"        «geometricStructurePair», "+
									"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q), "+
									"        num_of_int(d))) ∧ "+
									"«geometricDegree»(monoid_pow(«geometricPairProduct», "+
									"        «geometricStructurePair», "+
									"        lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q), "+
									"        num_of_int(d))) = "+
									"int_of_num(num_of_int(d)) * "+
									"«geometricDegree»(lattice_pair_inverse(«geometricRing», «geometricChart0», «geometricChart1», Q))",
								By(
									pointDegrees,
									data.line,
									data.ring,
									curve_degree.PairPowerDegree.Read(F).At(kG, S0, S1, U, t, inverse, n)))
							c.Show(
								"its degree is d times 1",
								ByArith(nonnegative, pointDegrees, power, int_embed.NumOfIntSection.At(c.TermAs[Int]("d"))))
						})
					b.Otherwise(
						"a degree d < 0 is that of the (−d)-th power of Q",
						func(c *Argument, negative Fact) {
							n := c.TermAs[Nat]("num_of_int(-d)")
							c.Take(c.TermAs[Prod[Set[A], Set[A]]](
								"monoid_pow(«geometricPairProduct», «geometricStructurePair», Q, num_of_int(-d))"))
							power := c.Have(
								"the power of Q is invertible, of num_of_int(−d) times its degree",
								"«geometricInvertible»( "+
									"    monoid_pow(«geometricPairProduct», «geometricStructurePair», Q, num_of_int(-d))) ∧ "+
									"«geometricDegree»( "+
									"    monoid_pow(«geometricPairProduct», «geometricStructurePair», Q, num_of_int(-d))) = "+
									"int_of_num(num_of_int(-d)) * «geometricDegree»(Q)",
								By(
									pointDegrees,
									data.line,
									data.ring,
									curve_degree.PairPowerDegree.Read(F).At(kG, S0, S1, U, t, Q, n)))
							c.Show(
								"its degree is −d times −1",
								ByArith(negative, pointDegrees, power, int_embed.NumOfIntSection.At(c.TermAs[Int]("-d"))))
						})
				}))
			a.Show(
				"the divisor of each invertible pair, the principal divisors and the degrees",
				By(unique, principal, degrees))
		}),
	Reading: "The pair of a divisor D is the pair of the functions with poles bounded " +
		"by D, so the divisor of f goes to the multiples of the inverse of f, not of f.",
})}

// closedDivisorsRegular reads the divisors of the geometric curve: a divisor
// supported on the closed points is one supported on the regular points, the
// closed points being the regular points (regular, GeometricPointsRegular).
func closedDivisorsRegular(a *Argument, data geometricCurve, regular Fact) Fact {
	kG, S0, S1, U := data.constants, data.chart0, data.chart1, data.overlap
	ring := a.TermAs[RingOps[A]]("«geometricRing»")
	return a.Have(
		"a divisor on the closed points is a divisor on the regular points",
		"∀D:(prod(set(A), set(A)) → int). "+
			"    closed_divisor(«geometricRing», "+
			"        «geometricChart0», "+
			"        «geometricChart1», "+
			"        «geometricOverlap», "+
			"        D) ⇔ "+
			"    «geometricDivisor»(D)",
		Derive(func(b *Argument) {
			D := b.FixAs[Fun[Prod[Set[A], Set[A]], Int]]("D")
			b.Show(
				"the closed points are the regular points",
				By(
					regular,
					closed_divisor.ClosedDivisorDef.At(ring, S0, S1, U, D),
					curve_degree.CurveDivisorDef.At(ring, kG, S0, S1, U, D)))
		}))
}
