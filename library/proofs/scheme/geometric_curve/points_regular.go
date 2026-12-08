package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricPointsRegular — nonzero chart ideals are invertible, the closed
// points are exactly the regular rational points, and there are infinitely many.
// A nonzero ideal of a geometric chart is generated at some finite level, where
// the curve is smooth and the ideal invertible (smooth_curve.ChartIdealInvertible),
// and it extends to the geometric chart; the inverse coordinate exchanges the
// two charts (smooth_curve.SmoothCurveSwap). A maximal chart ideal is nonzero of
// finite colength (algebraic_curve.NonzeroIdealFiniteColength), so its residue
// field is the algebraically closed field of constants
// (residue_points.ClosedConstantsResidues) and the ideal is rational; with its
// invertibility this makes the closed points the regular ones. Over each of the
// infinitely many closed constants (finite_field.ClosedFieldInfinite) lies a
// closed point (algebraic_curve.ChartMaximalFibres,
// smooth_curve.CurveMaximalClosedPoint).
var GeometricPointsRegular = geometricPointsRegularThm{family.Add(registry.ProofEntry{
	Name: "GeometricPointsRegular", Key: "prop_c1767f503e1146ab",
	Reading: "Over an algebraically closed constant field every closed point has degree one, so " +
		"curve_closed_point, which does not read the constants, and biaffine_regular_point, which " +
		"does, name the same points; curve_divisor and closed_divisor then name the same divisors.",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "(∀H:set(A). " +
			"    ring_ideal(restrict_ring(«geometricRing», «geometricChart0»), H) ∧ H ≠ {X.ambient.zero} ⇒ " +
			"    invertible_fractional(«geometricRing», «geometricChart0», H)) ∧ " +
			"(∀H:set(A). " +
			"    ring_ideal(restrict_ring(«geometricRing», «geometricChart1»), H) ∧ H ≠ {X.ambient.zero} ⇒ " +
			"    invertible_fractional(«geometricRing», «geometricChart1», H)) ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    «geometricClosedPoint»(P) ⇔ " +
			"    biaffine_regular_point(«geometricRing», " +
			"        algebraic_elements(X.ambient, X.constants), " +
			"        «geometricChart0», " +
			"        «geometricChart1», " +
			"        «geometricOverlap», " +
			"        P)) ∧ " +
			"¬finite({P:prod(set(A), set(A)) | «geometricClosedPoint»(P)})",
		Abbrev: Abbrev{
			{Name: "curveP", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),X.coordinate,«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
			{Name: "inverseCurveP", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),«geometricFunctionField».inv(X.coordinate),«geometricChart1»,«geometricChart0»,«geometricOverlap»)"},
			{Name: "overlapP", Text: "restrict_ring(field_ring(«geometricFunctionField»),«geometricOverlap»)"},
			{Name: "chartP0", Text: "restrict_ring(field_ring(«geometricFunctionField»),«geometricChart0»)"},
			{Name: "chartP1", Text: "restrict_ring(field_ring(«geometricFunctionField»),«geometricChart1»)"},
			{Name: "chartG0", Text: "restrict_ring(«geometricRing»,«geometricChart0»)"},
			{Name: "chartG1", Text: "restrict_ring(«geometricRing»,«geometricChart1»)"},
			{Name: "pointsP", Text: "{P:prod(set(A),set(A)) | «geometricClosedPoint»(P)}"},
			{Name: "fibreP", Text: "λc:A. λP:prod(set(A),set(A)). " +
				"    maximal_ideal(«chartG0»,fst(P)) ∧ X.coordinate - c ∈ fst(P)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		geometry := geometricPointFieldData(ctx)
		descent := chartIdealThroughFiniteLevel(ctx, extendGeneratedChartIdeal(ctx))
		firstChart := geometricFirstChartInvertible(ctx, descent)
		maximalCriterion := maximalChartIdealCriterion(
			ctx, geometry, firstChart, maximalChartIdealRational(ctx))
		regular := regularPointCriterion(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M, t := curveX.Ambient, curveX.Coordinate
			given := GroupPremises(curveX.Closed, curveX.Subfield, curveX.Smooth)
			F := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
			U, V, W :=
				a.TermAs[Set[A]]("«geometricChart0»"),
				a.TermAs[Set[A]]("«geometricChart1»"),
				a.TermAs[Set[A]]("«geometricOverlap»")
			constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient,X.constants)")
			data := a.Have(
				"the two chart presentations have an infinite algebraically closed constant field",
				"field_on(«geometricFunctionField») ∧ "+
					"«curveP» ∧ "+
					"«inverseCurveP» ∧ "+
					"algebraically_closed_field(«closedConstantField») ∧ "+
					"field_ring(«geometricFunctionField»)=«geometricRing» ∧ "+
					"¬finite(algebraic_elements(X.ambient,X.constants))",
				By(M, given, Read(geometry, x)))
			first := a.Have(
				"descent makes every nonzero ideal of the first chart invertible",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"ring_ideal(«chartG0»,H)", "H≠{X.ambient.zero}"},
					Conclusion: "invertible_fractional(«geometricRing»,«geometricChart0»,H)",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					ideal := b.Assume()
					b.Show(
						"extend the ideal from a smooth finite level",
						By(M, given, ideal, At(Read(firstChart, x), H)))
				}))
			swapped := Read(smooth_curve.GeometricCurveSwap, x)
			second := a.Have(
				"the same descent works on the inverse chart",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"ring_ideal(«chartG1»,H)", "H≠{X.ambient.zero}"},
					Conclusion: "invertible_fractional(«geometricRing»,«geometricChart1»,H)",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					ideal := b.Assume()
					b.Show(
						"apply the first-chart result to the inverse coordinate",
						By(M, given, ideal, At(Read(firstChart, swapped), H)))
				}))
			criteria0 := a.Have(
				"maximal ideals on the first chart are rational and invertible",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"maximal_ideal(«chartP0»,H)"},
					Conclusion: "rational_ideal( " +
						"    «overlapP»,algebraic_elements(X.ambient,X.constants),«geometricChart0»,H) ∧ " +
						"invertible_fractional(field_ring(«geometricFunctionField»),«geometricChart0»,H)",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					maximal := b.Assume()
					b.Show(
						"read the criterion on the first chart",
						By(M, given, maximal, At(Read(maximalCriterion, x), H)))
				}))
			criteria1 := a.Have(
				"maximal ideals on the second chart are rational and invertible",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"maximal_ideal(«chartP1»,H)"},
					Conclusion: "rational_ideal( " +
						"    «overlapP»,algebraic_elements(X.ambient,X.constants),«geometricChart1»,H) ∧ " +
						"invertible_fractional(field_ring(«geometricFunctionField»),«geometricChart1»,H)",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Set[A]]("H")
					maximal := b.Assume()
					b.Show(
						"read the criterion with the charts exchanged",
						By(M, given, maximal, At(Read(maximalCriterion, swapped), H)))
				}))
			criterion := a.Have(
				"closed points and regular rational points coincide",
				"∀P:prod(set(A), set(A)). "+
					"    «geometricClosedPoint»(P) ⇔ "+
					"    biaffine_regular_point(«geometricRing», "+
					"        algebraic_elements(X.ambient,X.constants), "+
					"        «geometricChart0», "+
					"        «geometricChart1», "+
					"        «geometricOverlap», "+
					"        P)",
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					equivalent := b.Have(
						"apply the closed-point criterion in the function field",
						"curve_closed_point( "+
							"    field_ring(«geometricFunctionField»),«geometricChart0»,«geometricChart1»,«geometricOverlap»,P) ⇔ "+
							"biaffine_regular_point( "+
							"    field_ring(«geometricFunctionField»),algebraic_elements(X.ambient,X.constants),«geometricChart0»,«geometricChart1»,«geometricOverlap»,P)",
						By(data, criteria0, criteria1, At(regular, F, constants, U, V, W, t, P)))
					b.Show(
						"the geometric ring carries the same chart operations",
						By(equivalent, data))
				}))
			fibres := a.Have(
				"each constant has a maximal chart ideal above it, and that ideal determines the constant",
				"(∀c:A. "+
					"    c∈algebraic_elements(X.ambient,X.constants) ⇒ "+
					"    ∃H:set(A). maximal_ideal(«chartG0»,H) ∧ X.coordinate - c ∈ H) ∧ "+
					"(∀H:set(A). ∀c d:A. "+
					"    maximal_ideal(«chartG0»,H) ∧ "+
					"    c∈algebraic_elements(X.ambient,X.constants) ∧ "+
					"    d∈algebraic_elements(X.ambient,X.constants) ∧ "+
					"    X.coordinate - c ∈ H ∧ "+
					"    X.coordinate - d ∈ H ⇒ "+
					"    c=d)",
				By(Normalized, data, At(algebraic_curve.ChartMaximalFibres, F, constants, U, V, W, t)))
			lift := a.Have(
				"every maximal ideal of the first chart occurs on a closed point",
				Statement{
					Binders:    "∀H:set(A).",
					Hypotheses: []string{"maximal_ideal(«chartG0»,H)"},
					Conclusion: "∃P:prod(set(A),set(A)). «geometricClosedPoint»(P) ∧ fst(P)=H",
				},
				By(data, At(smooth_curve.CurveMaximalClosedPoint, F, constants, U, V, W, t)))
			above := a.Have(
				"each constant has a closed point above it",
				Statement{
					Binders: "∀c:A.",
					Hypotheses: []string{
						"c ∈ algebraic_elements(X.ambient, X.constants)",
					},
					Conclusion: "∃P:prod(set(A), set(A)). P ∈ «pointsP» ∧ «fibreP»(c, P)",
				},
				Derive(func(b *Argument) {
					b.FixAs[A]("c")
					in := b.Assume()
					_, over := b.ObtainAs[Set[A]](
						"choose a maximal ideal containing t minus the constant",
						"∃H:set(A). maximal_ideal(«chartG0»,H) ∧ X.coordinate - c ∈ H",
						By(in, fibres))
					P, pt := b.ObtainAs[Prod[Set[A], Set[A]]](
						"extend it to a closed point",
						"∃P:prod(set(A),set(A)). «geometricClosedPoint»(P) ∧ fst(P)=H",
						By(over, lift))
					b.Take(P)
					b.Show(
						"its first chart component places it above the given constant",
						BySets(over, pt))
				}))
			unique := a.Have(
				"a closed point belongs to at most one such fibre",
				Statement{
					Binders: "∀P:prod(set(A),set(A)). ∀c d:A.",
					Hypotheses: []string{
						"P∈«pointsP»",
						"c∈algebraic_elements(X.ambient,X.constants)",
						"d∈algebraic_elements(X.ambient,X.constants)",
						"«fibreP»(c,P)",
						"«fibreP»(d,P)",
					},
					Conclusion: "c=d",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Set[A], Set[A]]]("P")
					b.FixAs[A]("c")
					b.FixAs[A]("d")
					both := b.Assume()
					b.Show(
						"its first ideal determines the constant",
						By(fibres, both))
				}))
			points := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«pointsP»")
			infinite := a.Have(
				"the closed points are infinite",
				"¬finite(«pointsP»)",
				By(
					above,
					unique,
					data,
					finite_set.InfiniteDef.At(constants),
					finite_set.InfiniteDef.At(points),
					finite_set.InfiniteDisjointFibres.At(
						constants, points, a.TermAs[Fun2[A, Prod[Set[A], Set[A]], Bool]]("«fibreP»"))))
			a.Show(
				"the two charts and their closed points have the asserted properties",
				By(first, second, criterion, infinite))
		})
	}),
})}

// A maximal ideal of the first geometric chart is rational over the closed
// constants, read through the overlap, and invertible: it is nonzero, so its
// residue field is finite-dimensional over the algebraically closed constants
// and is the constant field, and a nonzero chart ideal extends from a smooth
// finite level. Read with the charts exchanged it speaks of the second chart.
func maximalChartIdealCriterion(
	ctx *Script,
	geometry, firstChart, rational *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀H:set(A).",
		Hypotheses: []string{
			"maximal_ideal(«geomChart»,H)",
		},
		Conclusion: "rational_ideal( " +
			"    «geomOverlap»,algebraic_elements(X.ambient,X.constants),«geometricChart0»,H) ∧ " +
			"invertible_fractional(field_ring(«geometricFunctionField»),«geometricChart0»,H)",
		Abbrev: Abbrev{
			{Name: "geomOverlap", Text: "restrict_ring( " +
				"    field_ring(«geometricFunctionField»),«geometricOverlap»)"},
			{Name: "geomChart", Text: "restrict_ring(field_ring(«geometricFunctionField»),«geometricChart0»)"},
			{Name: "geomCurve", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),X.coordinate,«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
		H *Expr[Set[A]],
		maximal Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		closed, sub, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		F := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(«geometricFunctionField»)")
		O := a.TermAs[module_record.RingOps[A]]("«geomOverlap»")
		U, V, W :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		constants := a.TermAs[Set[A]]("algebraic_elements(X.ambient,X.constants)")
		data := a.Have(
			"the geometric function field carries the curve over its algebraically closed constants",
			"field_on(«geometricFunctionField») ∧ "+
				"«geomCurve» ∧ "+
				"algebraically_closed_field(«closedConstantField») ∧ "+
				"field_ring(«geometricFunctionField»)=«geometricRing»",
			By(M, closed, sub, smooth, Read(geometry, x)))
		residue := a.Have(
			"the residue field consists of constants",
			"rational_ideal( "+
				"    field_ring(«geometricFunctionField»),algebraic_elements(X.ambient,X.constants),«geometricChart0»,H)",
			By(data, maximal, At(rational, F, constants, U, V, W, t, H)))
		restrictions := a.Have(
			"restriction through the overlap gives the same chart ring",
			"restrict_ring(«geomOverlap»,«geometricChart0»)=«geomChart»",
			By(module_record.RestrictRingTwice.At(R, W, U)))
		relative := a.Have(
			"the overlap reads the same residue condition",
			"rational_ideal(«geomOverlap»,algebraic_elements(X.ambient,X.constants),«geometricChart0»,H)",
			By(
				restrictions,
				residue,
				quotient_ring.RationalIdealDef.At(R, constants, U, H),
				quotient_ring.RationalIdealDef.At(O, constants, U, H)))
		ideal := a.Have(
			"the maximal chart ideal is nonzero",
			"ring_ideal(«geomChart»,H) ∧ H≠{«geometricFunctionField».zero}",
			By(
				data,
				maximal,
				ring_ideal.MaximalIdealIdeal.At(a.TermAs[module_record.RingOps[A]]("«geomChart»"), H),
				At(smooth_curve.ChartMaximalNonzero, F, constants, U, V, W, t, H)))
		geometric := a.Have(
			"this is a nonzero ideal in the geometric presentation",
			"ring_ideal(restrict_ring(«geometricRing»,«geometricChart0»),H) ∧ H≠{X.ambient.zero}",
			By(ideal, data))
		invertible := a.Have(
			"a nonzero chart ideal is invertible",
			"invertible_fractional(«geometricRing»,«geometricChart0»,H)",
			By(M, closed, sub, smooth, geometric, At(Read(firstChart, x), H)))
		a.Show(
			"the two presentations agree",
			By(relative, invertible, data))
	})
}
