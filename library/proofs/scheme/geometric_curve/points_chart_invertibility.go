package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
)

// Every finite set of generators belongs to a single constant extension.
// Its chart is smooth there, and extending its invertible ideal yields the
// original ideal on the geometric chart.
func geometricFirstChartInvertible(ctx *Script, descent *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀H:set(A).",
		Hypotheses: []string{
			"ring_ideal(restrict_ring(«geometricRing»,«geometricChart0»),H)",
			"H≠{X.ambient.zero}",
		},
		Conclusion: "invertible_fractional(«geometricRing»,«geometricChart0»,H)",
		Abbrev: Abbrev{
			{Name: "chartOps", Text: "restrict_ring(field_ring(«geometricFunctionField»),«geometricChart0»)"},
			{Name: "vectors", Text: "restrict_module( " +
				"    regular_module(field_ring(«geometricFunctionField»)),«geometricChart0»)"},
			{Name: "levelF", Text: "λr:num. restrict_field(X.ambient,«levelField»(r))"},
			{Name: "sourceOps", Text: "λr:num. " +
				"    restrict_ring(field_ring(«geometricFunctionField»),«levelChart0»(r))"},
			{Name: "sourceFieldOps", Text: "λr:num. " +
				"    field_ring(restrict_field(«geometricFunctionField»,«levelField»(r)))"},
			{Name: "geomCurve", Text: "curve_over_line( " +
				"    «geometricFunctionField»,algebraic_elements(X.ambient,X.constants),X.coordinate,«geometricChart0»,«geometricChart1»,«geometricOverlap»)"},
		},
	}, func(
		a *Argument,
		x Fact,
		H *Expr[Set[A]],
		idealH Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		given := GroupPremises(curveX.Subfield, curveX.Smooth, idealH)
		fieldM := a.TermAs[FieldOps[A]]("X.ambient")
		ring := a.TermAs[module_record.RingOps[A]]("field_ring(X.ambient)")
		E := a.TermAs[Set[A]]("«geometricField»")
		F := a.TermAs[FieldOps[A]]("«geometricFunctionField»")
		kbar := a.TermAs[Set[A]]("algebraic_elements(X.ambient,X.constants)")
		U, V, W :=
			a.TermAs[Set[A]]("«geometricChart0»"),
			a.TermAs[Set[A]]("«geometricChart1»"),
			a.TermAs[Set[A]]("«geometricOverlap»")
		curve := a.Have(
			"the geometric function field is a field with the geometric "+
				"ring, over which the geometric charts are a curve over the line",
			"subfield(X.ambient,«geometricField») ∧ "+
				"field_on(«geometricFunctionField») ∧ "+
				"field_ring(«geometricFunctionField»)=«geometricRing» ∧ "+
				"«geomCurve»",
			By(
				given,
				GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				field.RestrictFieldRing.At(fieldM, E)))
		constants := a.Have(
			"the geometric function field contains the algebraic constants",
			"field_on(«geometricFunctionField») ∧ "+
				"subfield(«geometricFunctionField»,algebraic_elements(X.ambient,X.constants))",
			By(curve, algebraic_curve.CurveOverLineDef.At(F, kbar, t, U, V, W)))
		bounds := a.Have(
			"the first chart is between the constants and the function field",
			"subring(field_ring(X.ambient),«geometricChart0») ∧ "+
				"«geometricChart0»⊆«geometricField» ∧ "+
				"algebraic_elements(X.ambient,X.constants)⊆«geometricChart0»",
			By(curve, algebraic_curve.CurveOverLineFirstChart.Read(M).At(E, kbar, U, V, W, t)))
		chart := a.Have(
			"the first chart is a subring of the geometric function field",
			"subring(field_ring(«geometricFunctionField»),«geometricChart0»)",
			By(bounds, curve, comm_ring.SubringRestrict.At(ring, U, E)))
		smooth := a.Have(
			"each finite extension gives a smooth curve",
			"∀r:num. 0 < r ⇒ subfield(X.ambient, «levelField»(r)) ∧ «levelCurve»(r)",
			By(given, curve_constant_extension.ConstantExtensionCurve.Read(x)))
		directed := a.Have(
			"the charts grow along divisibility and exhaust the geometric chart",
			"«geometricField»=⋃{«levelField»(r):set(A) | r:num | 0<r} ∧ "+
				"«geometricChart0»=⋃{«levelChart0»(r):set(A) | r:num | 0<r} ∧ "+
				"(∀r s:num. 0<r ∧ 0<s ∧ r∣s ⇒ «levelChart0»(r)⊆«levelChart0»(s))",
			By(given, GeometricCurveFiniteLevel.Read(x)))
		colength := a.Have(
			"every nonzero ideal of the geometric chart has finite colength",
			Statement{
				Binders:    "∀J:set(A).",
				Hypotheses: []string{"ring_ideal(«chartOps»,J)", "J≠{«geometricFunctionField».zero}"},
				Conclusion: "finite_dimensional( " +
					"    restrict_ring(field_ring(«geometricFunctionField»),algebraic_elements(X.ambient,X.constants)),quotient_module( " +
					"        «vectors»,J))",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[A]]("J")
				ideal := b.Assume()
				b.Show(
					"apply finite colength to the geometric curve",
					By(curve, constants, ideal, algebraic_curve.NonzeroIdealFiniteColength.At(F, kbar, U, V, W, t, J)))
			}))
		levelCharts := a.TermAs[Fun2[Nat, A, Bool]]("«levelChart0»")
		captureGenerators := a.Have(
			"finitely many generators belong to a common level",
			"∀G:set(A). finite(G) ∧ G ⊆ «geometricChart0» ⇒ ∃r:num. 0 < r ∧ G ⊆ «levelChart0»(r)",
			Derive(func(b *Argument) {
				G := b.FixAs[Set[A]]("G")
				inside := b.Assume()
				union := b.Have(
					"the generators lie in the union of the charts",
					"G⊆⋃{«levelChart0»(r):set(A) | r:num | 0<r}",
					By(inside, directed))
				b.Show(
					"one member of the directed union contains them",
					By(inside, union, directed, nat_divides.DivisibilityUnionFiniteSubset.At(levelCharts, G)))
			}))
		levelIdeals := a.Have(
			"nonzero ideals are invertible at their own level",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"0<r"},
				Conclusion: "subfield(«geometricFunctionField»,«levelField»(r)) ∧ " +
					"subring(field_ring(«geometricFunctionField»),«levelChart0»(r)) ∧ " +
					"«levelChart0»(r)⊆«levelField»(r) ∧ " +
					"«levelChart0»(r)⊆«geometricChart0» ∧ " +
					"(∀J:set(A). " +
					"    ring_ideal(«sourceOps»(r),J) ∧ J≠{«geometricFunctionField».zero} ⇒ " +
					"    invertible_fractional(«sourceFieldOps»(r),«levelChart0»(r),J))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				positive := b.Assume()
				e := b.TermAs[Set[A]]("«levelField»(r)")
				f := b.TermAs[FieldOps[A]]("«levelF»(r)")
				c := b.TermAs[Set[A]]("«levelConstants»(r)")
				u, v, w :=
					b.TermAs[Set[A]]("«levelChart0»(r)"),
					b.TermAs[Set[A]]("«levelChart1»(r)"),
					b.TermAs[Set[A]]("«levelOverlap»(r)")
				level := b.Have(
					"the chosen level is smooth",
					"subfield(X.ambient,«levelField»(r)) ∧ «levelCurve»(r)",
					By(smooth, positive))
				inside := b.Have(
					"the field and chart lie in their unions",
					"«levelField»(r)⊆«geometricField» ∧ «levelChart0»(r)⊆«geometricChart0»",
					BySets(directed, positive))
				subfields := b.Have(
					"the level field is a subfield of the geometric field",
					"subfield(«geometricFunctionField»,«levelField»(r)) ∧ field_on(«levelF»(r))",
					By(level, inside, field.SubfieldRestrict.At(fieldM, E, e), field.SubfieldFieldOn.Read(M).At(e)))
				levelCurve := b.Have(
					"the smooth level is a curve over the line",
					"curve_over_line( "+
						"    «levelF»(r),«levelConstants»(r),X.coordinate,«levelChart0»(r),«levelChart1»(r),«levelOverlap»( "+
						"        r))",
					By(level, subfields, smooth_curve.SmoothFiniteFieldCurveDef.At(f, c, u, v, w, t)))
				bounded := b.Have(
					"the level chart is a subring inside its level field",
					"subring(field_ring(X.ambient),«levelChart0»(r)) ∧ «levelChart0»(r)⊆«levelField»(r)",
					By(level, levelCurve, algebraic_curve.CurveOverLineFirstChart.Read(M).At(e, c, u, v, w, t)))
				geometric := b.Have(
					"the level chart lies in the geometric field",
					"«levelChart0»(r)⊆«geometricField»",
					BySets(inside, bounded))
				subring := b.Have(
					"the level chart is a subring there",
					"subring(field_ring(«geometricFunctionField»),«levelChart0»(r))",
					By(geometric, bounded, curve, comm_ring.SubringRestrict.At(ring, u, E)))
				same := b.Have(
					"computing the chart rings through either ambient field gives the same operations",
					"«sourceFieldOps»(r)=field_ring(«levelF»(r)) ∧ "+
						"«sourceOps»(r)=restrict_ring(field_ring(«levelF»(r)),«levelChart0»(r))",
					Simp(Fwd(field.RestrictFieldRing)),
					Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldRingDef)),
					SplitConj(Case(
						"the level fields agree",
						Refl()), Case(
						"the chart rings agree",
						Refl())))
				local := b.Have(
					"smoothness makes every nonzero ideal invertible",
					Statement{
						Binders:    "∀J:set(A).",
						Hypotheses: []string{"ring_ideal(«sourceOps»(r),J)", "J≠{«geometricFunctionField».zero}"},
						Conclusion: "invertible_fractional(«sourceFieldOps»(r),«levelChart0»(r),J)",
					},
					Derive(func(d *Argument) {
						J := d.FixAs[Set[A]]("J")
						ideal := d.Assume()
						d.Show(
							"use the smooth chart at the chosen level",
							By(subfields, level, ideal, same, smooth_curve.ChartIdealInvertible.At(f, c, u, v, w, t, J)))
					}))
				b.Show(
					"the field, chart and ideal satisfy the level hypotheses",
					By(subfields, subring, bounded, inside, local))
			}))
		ideal := a.Have(
			"the given ideal is nonzero in the geometric chart ring",
			"ring_ideal(«chartOps»,H) ∧ H≠{«geometricFunctionField».zero}",
			By(given, curve))
		invertible := a.Have(
			"the generated ideal extends from a finite level",
			"invertible_fractional(field_ring(«geometricFunctionField»),«geometricChart0»,H)",
			By(
				captureGenerators,
				colength,
				levelIdeals,
				chart,
				constants,
				bounds,
				ideal,
				At(
					descent,
					F,
					kbar,
					U,
					H,
					a.TermAs[Fun2[Nat, A, Bool]]("«levelField»"),
					levelCharts)))
		a.Show(
			"the ideal is invertible on the geometric chart",
			By(invertible, curve))
	})
}
