// base_change.go — counting after a constant extension. The curve over the
// field l with q^r elements counts at degree m what the curve counts at degree
// r·m, both counting in the field with q^(r·m) elements; the statement of base
// change gathers that count with the extended smooth curve, its genus and the
// cohomology of its invertible pairs (scheme/curve_constant_extension), the
// count by closed points, and their splitting.

package curve_point_count

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_splitting"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtensionCountBaseChange — the count of a curve over the field l with q^r
// elements at degree m is its count over k at degree r·m. Both count in the
// field T with q^(r·m) elements, and each chart over l has as many points as
// its chart over k (constant_splitting.ConstantChartPointCount).
var ExtensionCountBaseChange = extensionCountBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "ExtensionCountBaseChange",
	Key:  "prop_49b4cc1d2f3c5252",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "λC:set(A). restrict_ring(field_ring(X.ambient), C)"},
			{Name: "constants", Text: "finite_constants(field_ring(X.ambient), card(X.constants), r)"},
			{Name: "target", Text: "finite_constants(field_ring(X.ambient), card(X.constants), r * m)"},
			{Name: "chart", Text: "λC:set(A). constant_chart(field_ring(X.ambient), «constants», C)"},
			{Name: "above", Text: "λC:set(A). " +
				"    algebra_points(«scalars»(«chart»(C)), «scalars»(«target»), «constants», λx:A. x)"},
			{Name: "below", Text: "λC:set(A). " +
				"    algebra_points(«scalars»(C), «scalars»(«target»), X.constants, λx:A. x)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀r m:num.",
		Hypotheses: []string{
			"0 < r",
			"0 < m",
		},
		Conclusion: "curve_extension_count(field_ring(X.ambient), " +
			"    «constants», " +
			"    «chart»(X.chart0), " +
			"    «chart»(X.chart1), " +
			"    «chart»(X.overlap), " +
			"    m) = " +
			"curve_extension_count(field_ring(X.ambient), X.constants, X.chart0, X.chart1, X.overlap, r * m)",
	},
		func(
			a *Argument,
			x Fact,
			r, m *Expr[Nat],
			rPositive, mPositive Fact,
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
			closed, subfieldK := curveX.Closed, curveX.Subfield
			curve := curveX.Smooth
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			fieldM := a.TermAs[FieldOps[A]]("X.ambient")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
			constants := a.TermAs[Set[A]]("«constants»")
			target := a.TermAs[Set[A]]("«target»")
			q := a.TermAs[Nat]("card(X.constants)")
			degree := a.TermAs[Nat]("r * m")
			regular := a.Conjuncts(
				GroupPremises(
					subfieldK, curve, curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t)),
				"K is regular over k",
				"k lies in K",
				"t lies in K")[0]
			finiteK := a.Simplified(smooth_curve.SmoothCurveFiniteConstants.Read(curve).AsFact())
			constantData := a.Conjuncts(
				a.Have(
					"k is a subfield, and l is a subfield holding it, finite over it",
					"subfield(X.ambient, X.constants) ∧ "+
						"subfield(X.ambient, «constants») ∧ "+
						"X.constants ⊆ «constants» ∧ "+
						"finite_extension(X.ambient, X.constants, «constants»)",
					By(
						M,
						closed,
						regular,
						finiteK,
						rPositive,
						constant_galois.ConstantCompositeData.At(fieldM, K, k, r))),
				"k is a subfield",
				"l is a subfield",
				"l holds k",
				"l is finite over k")
			kSubfield, lSubfield, kInL, finiteExtension :=
				constantData[0], constantData[1], constantData[2], constantData[3]
			nonzero := a.Conjuncts(
				a.Have(
					"the degrees are not zero",
					"0 < r * m ∧ m ≠ 0 ∧ r * m ≠ 0",
					ByArith(rPositive, mPositive, nat_arith.MulEqZero.At(r, m))),
				"r·m is positive",
				"m is not zero",
				"r·m is not zero")
			targetData := a.Conjuncts(
				GroupPremises(
					closed,
					constantData[0],
					finiteK,
					nonzero[0],
					finite_field.FiniteConstantsSubfield.Read(M).At(k, degree)),
				"T is a subfield",
				"k lies in T",
				"T has q^(r·m) elements")
			TSubfield := targetData[0]
			sizeOfL := a.Have(
				"l has q^r elements",
				"card(«constants») = card(X.constants) ^ r",
				By(
					M,
					closed,
					kSubfield,
					finiteK,
					rPositive,
					finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
					cardinality.HasSizeDef.At(constants, a.TermAs[Nat]("card(X.constants) ^ r"))))
			finiteT := a.Have(
				"T is finite",
				"finite(«target»)",
				By(targetData[2], cardinality.HasSizeDef.At(target, a.TermAs[Nat]("card(X.constants) ^ (r * m)"))))
			sameField := a.Have(
				"degree m over l is degree r·m over k",
				"finite_constants(field_ring(X.ambient), card(«constants»), m) = «target»",
				sizeOfL.Rw(),
				Simp(Fwd(finite_field.FiniteConstantsDef), Rev(nat_arith.PowPow)),
				Basic())
			lInT := a.Have(
				"T holds l, as r divides r·m",
				"«constants» ⊆ «target»",
				By(
					finite_field.FiniteConstantsMono.Read(field.RingOn.Read(M)).At(q, r, degree),
					nat_divides.DividesOwnMultiple.At(r, m)))
			finitePoints := a.Conjuncts(
				a.Have(
					"the charts and the overlap have finitely many points in T",
					"finite(«below»(X.chart0)) ∧ finite(«below»(X.chart1)) ∧ finite(«below»(X.overlap))",
					By(M, subfieldK, smooth, finiteT, CurvePointSetsFinite.At(fieldM, K, k, A0, A1, A01, t, target))),
				"the first chart has finitely many points in T",
				"so has the second",
				"so has the overlap")
			charts := a.Conjuncts(
				GroupPremises(
					subfieldK, smooth, algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)),
				"the first chart is a subring",
				"so is the second",
				"so is the overlap",
				"k lies in the first chart",
				"and in the second",
				"and in the overlap",
				"the first chart lies in K",
				"so does the second",
				"so does the overlap",
				"t lies in the first chart")
			zero := a.Conjuncts(
				GroupPremises(
					regular,
					lSubfield,
					kInL,
					finiteExtension,
					charts[0],
					charts[3],
					charts[6],
					TSubfield,
					lInT,
					finitePoints[0],
					constant_splitting.ConstantChartPointCount.Read(M).At(K, k, constants, A0, target)),
				"the first chart over l has finitely many points",
				"as many as the first chart")[1]
			one := a.Conjuncts(
				GroupPremises(
					regular,
					lSubfield,
					kInL,
					finiteExtension,
					charts[1],
					charts[4],
					charts[7],
					TSubfield,
					lInT,
					finitePoints[1],
					constant_splitting.ConstantChartPointCount.Read(M).At(K, k, constants, A1, target)),
				"so has the second chart over l",
				"as many as the second chart")[1]
			overlap := a.Conjuncts(
				GroupPremises(
					regular,
					lSubfield,
					kInL,
					finiteExtension,
					charts[2],
					charts[5],
					charts[8],
					TSubfield,
					lInT,
					finitePoints[2],
					constant_splitting.ConstantChartPointCount.Read(M).At(K, k, constants, A01, target)),
				"and the overlap over l",
				"as many as the overlap")[1]
			left := a.Have(
				"over l at degree m the count is taken in T",
				"curve_extension_count(field_ring(X.ambient), "+
					"    «constants», "+
					"    «chart»(X.chart0), "+
					"    «chart»(X.chart1), "+
					"    «chart»(X.overlap), "+
					"    m) = "+
					"curve_rational_point_count(field_ring(X.ambient), "+
					"    «constants», "+
					"    «target», "+
					"    «chart»(X.chart0), "+
					"    «chart»(X.chart1), "+
					"    «chart»(X.overlap))",
				By(
					nonzero[1],
					sameField,
					CurveExtensionCountDef.At(
						fieldRing,
						constants,
						a.TermAs[Set[A]]("«chart»(X.chart0)"),
						a.TermAs[Set[A]]("«chart»(X.chart1)"),
						a.TermAs[Set[A]]("«chart»(X.overlap)"),
						m)))
			right := a.Have(
				"over k at degree r·m it is taken in T",
				"curve_extension_count(field_ring(X.ambient), "+
					"    X.constants, "+
					"    X.chart0, "+
					"    X.chart1, "+
					"    X.overlap, "+
					"    r * m) = "+
					"curve_rational_point_count(field_ring(X.ambient), "+
					"    X.constants, "+
					"    «target», "+
					"    X.chart0, "+
					"    X.chart1, "+
					"    X.overlap)",
				By(nonzero[2], CurveExtensionCountDef.At(fieldRing, k, A0, A1, A01, degree)))
			a.Show(
				"the three counts agree",
				left.Rw(),
				right.Rw(),
				Unfold(CurveRationalPointCountDef),
				By(zero, one, overlap))
		}),
})}

// SmoothCurveConstantBaseChange — extending the constants to the field with
// q^r elements. The extended charts are a smooth curve of the same genus; a
// closed point of degree d splits into gcd(d, r) points of degree
// d / gcd(d, r); the point count over the field with q^m elements is the sum
// of the degrees dividing m, and the extended curve counts at m what the
// curve counts at r·m; and an invertible pair keeps the dimensions of H⁰ and
// H¹. Each clause is a member of its own.
var SmoothCurveConstantBaseChange = smoothCurveConstantBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveConstantBaseChange",
	Key:  "prop_7fc887c3a15e6850",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(X.ambient), card(X.constants), r)"},
			{Name: "composite", Text: "constant_composite(X.ambient, X.functions, «constants»)"},
			{Name: "extended", Text: "restrict_ring(field_ring(X.ambient), «composite»)"},
			{Name: "extendedVectors", Text: "restrict_module(regular_module(field_ring(X.ambient)), " +
				"    «composite»)"},
			{Name: "chart₀", Text: "constant_chart(field_ring(X.ambient), «constants», X.chart0)"},
			{Name: "chart₁", Text: "constant_chart(field_ring(X.ambient), «constants», X.chart1)"},
			{Name: "chart₀₁", Text: "constant_chart(field_ring(X.ambient), «constants», X.overlap)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀r m:num.",
		Hypotheses: []string{
			"0 < r",
			"0 < m",
		},
		Conclusion: "smooth_finite_curve(restrict_field(X.ambient, «composite»), " +
			"    «constants», " +
			"    X.coordinate, " +
			"    «chart₀», " +
			"    «chart₁», " +
			"    «chart₀₁») ∧ " +
			"curve_genus(«extended», «constants», «chart₀», «chart₁», «chart₀₁») = " +
			"curve_genus(«ambientRing», X.constants, X.chart0, X.chart1, X.overlap) ∧ " +
			"(∀P:prod(set(A), set(A)). " +
			"    curve_closed_point(«ambientRing», X.chart0, X.chart1, X.overlap, P) ⇒ " +
			"    card({Q:prod(set(A), set(A)) | " +
			"            curve_closed_point(«extended», «chart₀», «chart₁», «chart₀₁», Q) ∧ " +
			"            (X.chart0 ∩ fst(Q), X.chart1 ∩ snd(Q)) = P}) = " +
			"    nat_gcd(curve_closed_degree(«ambientRing», X.constants, X.chart0, X.chart1, P), r) ∧ " +
			"    (∀Q:prod(set(A), set(A)). " +
			"        curve_closed_point(«extended», «chart₀», «chart₁», «chart₀₁», Q) ∧ " +
			"        (X.chart0 ∩ fst(Q), X.chart1 ∩ snd(Q)) = P ⇒ " +
			"        curve_closed_degree(«extended», «constants», «chart₀», «chart₁», Q) * " +
			"        nat_gcd(curve_closed_degree(«ambientRing», X.constants, X.chart0, X.chart1, P), r) = " +
			"        curve_closed_degree(«ambientRing», X.constants, X.chart0, X.chart1, P))) ∧ " +
			"curve_extension_count(field_ring(X.ambient), X.constants, X.chart0, X.chart1, X.overlap, m) = " +
			"nat_sum({P:prod(set(A), set(A)) | " +
			"        curve_closed_point(«ambientRing», X.chart0, X.chart1, X.overlap, P) ∧ " +
			"        curve_closed_degree(«ambientRing», X.constants, X.chart0, X.chart1, P) ∣ m}, " +
			"    curve_closed_degree(«ambientRing», X.constants, X.chart0, X.chart1)) ∧ " +
			"curve_extension_count(field_ring(X.ambient), «constants», «chart₀», «chart₁», «chart₀₁», m) = " +
			"curve_extension_count(field_ring(X.ambient), " +
			"    X.constants, " +
			"    X.chart0, " +
			"    X.chart1, " +
			"    X.overlap, " +
			"    r * m) ∧ " +
			"(∀C:prod(set(A), set(A)). " +
			"    invertible_lattice_pair(«ambientRing», X.chart0, X.chart1, X.overlap, C) ⇒ " +
			"    module_dim(restrict_ring(field_ring(X.ambient), «constants»), " +
			"        lattice_pair_h0(«extendedVectors», " +
			"            (constant_chart(field_ring(X.ambient), «constants», fst(C)), " +
			"                constant_chart(field_ring(X.ambient), «constants», snd(C))))) = " +
			"    module_dim(restrict_ring(field_ring(X.ambient), X.constants), " +
			"        lattice_pair_h0(restrict_module(regular_module(field_ring(X.ambient)), X.functions), " +
			"            C)) ∧ " +
			"    lattice_pair_h1_dim(restrict_ring(field_ring(X.ambient), «chart₀₁»), " +
			"        «constants», " +
			"        «extendedVectors», " +
			"        (constant_chart(field_ring(X.ambient), «constants», fst(C)), " +
			"            constant_chart(field_ring(X.ambient), «constants», snd(C)))) = " +
			"    lattice_pair_h1_dim(restrict_ring(field_ring(X.ambient), X.overlap), " +
			"        X.constants, " +
			"        restrict_module(regular_module(field_ring(X.ambient)), X.functions), " +
			"        C))",
	},
		func(
			a *Argument,
			x Fact,
			r, m *Expr[Nat],
			positiveR, positiveM Fact,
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
			closed, inField := curveX.Closed, curveX.Subfield
			curve := curveX.Smooth
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			constants := a.TermAs[Set[A]]("«constants»")
			data := a.Have(
				"K is regular over k in M, and the constants of degree r are "+
					"a subfield of M of finite degree over k, so algebraic over k",
				"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
					"subfield(X.ambient, «constants») ∧ "+
					"X.constants ⊆ «constants» ∧ "+
					"«constants» ⊆ algebraic_elements(X.ambient, X.constants)",
				By(
					closed,
					inField,
					curve,
					positiveR,
					smooth,
					curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
					constant_galois.ConstantCompositeData.Read(M).At(K, k, r),
					algebraic_element.FiniteExtensionAlgebraicElements.Read(M).At(k, constants)))
			a.Show(
				"the clauses are the members",
				By(
					closed,
					inField,
					curve,
					positiveR,
					positiveM,
					smooth,
					data,
					curve_constant_extension.SmoothCurveConstantExtension.Read(x).At(r),
					curve_constant_extension.ConstantChartGenus.Read(M).At(K, k, constants, A0, A1, A01, t),
					At(Read(ClosedPointSplitting, x), r),
					ExtensionCountClosedPoints.Read(x).At(m),
					ExtensionCountBaseChange.Read(x).At(r, m),
					At(
						Read(curve_constant_extension.ConstantChartLatticeDimensions, M), K, k, constants, A0, A1, A01, t)))
		}),
})}
