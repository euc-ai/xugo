// smooth.go — a smooth curve stays smooth when its constants are extended to
// the field l with q^r elements. The chart of A₀ over l is finite over k[t];
// an element of the composite integral over it has, in a k-basis of l, its
// coordinates integral over A₀ by the trace, so in A₀, and the chart is
// integrally closed in K(l). With the charts over l a curve over the line, the
// datum is a smooth curve over l.

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartOverLine — the chart of A₀ over l is finite over k[t]: A₀ is
// free of finite rank over k[t], and its chart is generated over A₀ by a
// k-basis E of l.
var ConstantChartOverLine = constantChartOverLineThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOverLine",
	Key:  "prop_5d83cd1587ae03a4",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l E A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"subfield(M, K)",
			"«ambientCurve»",
			"subfield(M, l)",
			"k ⊆ l",
			"finite(E)",
			"module_basis(«scalars»(k), «vectors»(l), E)",
		},
		Conclusion: "subring(field_ring(M), «polynomials») ∧ " +
			"subring(field_ring(M), «chart»(A₀)) ∧ " +
			"«polynomials» ⊆ «chart»(A₀) ∧ " +
			"l ⊆ «chart»(A₀) ∧ " +
			"module_finitely_generated(«scalars»(«polynomials»), «vectors»(«chart»(A₀)))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, E, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			inField, curve, lSubfield, kInL, finiteE, basis Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			chart := a.TermAs[Set[A]]("«chart»(A₀)")
			polynomials := a.TermAs[Set[A]]("«polynomials»")
			regularData := a.Conjuncts(
				GroupPremises(M, inField, curve, SmoothCurveRegular.At(m, K, k, A0, A1, A01, t)),
				"K is regular over k",
				"k lies in K",
				"t lies in K")
			regular := regularData[0]
			line := a.Conjuncts(
				GroupPremises(
					M,
					inField,
					a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef),
					algebraic_curve.CurveOverLineFirstChart.At(m, K, k, A0, A1, A01, t)),
				"the chart is a subring",
				"the overlap is a subring",
				"the chart lies in K",
				"the overlap lies in K",
				"k lies in the chart",
				"the chart lies in the overlap",
				"t lies in the chart",
				"a power of t carries the overlap into the chart",
				"k[t] is a subring",
				"k[t] lies in the chart",
				"the chart is free of finite rank over k[t]",
				"K is the field of fractions of the chart")
			subA0, A0InK, kInA0, subPolynomials, polynomialsInA0, freeA0 :=
				line[0], line[2], line[4], line[8], line[9], line[10]
			kSubfield := a.Have(
				"k is a subfield",
				"subfield(M, k)",
				By(regular, function_field.RegularFunctionFieldDef.At(m, k, K)))
			basisDegree := a.Conjuncts(
				GroupPremises(
					M, kSubfield, lSubfield, kInL, finiteE, basis, field_extension.BasisDegree.At(m, k, l, E)),
				"l is finite over k",
				"of degree the size of E")
			ringData := a.Conjuncts(
				GroupPremises(
					regularData[0],
					line[0],
					M,
					lSubfield,
					kInL,
					line[2],
					line[4],
					basisDegree[0],
					constant_field_extension.ConstantChartRing.At(m, K, k, l, A0)),
				"the chart of A₀ is a subring",
				"it holds l",
				"it holds A₀",
				"the charts of ideals are ideals")
			subChart, lInChart, A0InChart := ringData[0], ringData[1], ringData[2]
			finiteChart := a.Have(
				"the chart is finite over A₀",
				"module_finitely_generated(«scalars»(A₀), «vectors»(«chart»(A₀)))",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					finiteE,
					basis,
					subA0,
					A0InK,
					kInA0,
					constant_field_extension.ConstantChartFinite.At(m, K, k, l, E, A0)))
			overA0 := a.Have(
				"the chart is a submodule over A₀",
				"submodule(«scalars»(A₀), regular_module(field_ring(M)), «chart»(A₀))",
				By(M, subChart, A0InChart, fractional_ideal.SubringSubmodule.At(m, A0, chart)))
			polynomialScalars := a.TermAs[RingOps[A]]("«scalars»(«polynomials»)")
			vectorsA0 := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(A₀)")
			finiteOverPolynomials := a.Have(
				"so the chart is finite over k[t]",
				"module_finitely_generated(«scalars»(«polynomials»), «vectors»(«chart»(A₀)))",
				By(
					M,
					polynomialsInA0,
					subPolynomials,
					subA0,
					overA0,
					freeA0,
					principal_ideal_domain.FiniteBasisFinitelyGenerated.At(polynomialScalars, vectorsA0),
					finiteChart,
					principal_ideal_domain.FiniteModuleTower.At(m, polynomials, A0, chart)))
			polynomialsInChart := a.Have(
				"the chart holds k[t]",
				"«polynomials» ⊆ «chart»(A₀)",
				BySets(polynomialsInA0, A0InChart))
			a.Show(
				"k[t] and the chart, finite over it",
				By(subPolynomials, subChart, polynomialsInChart, lInChart, finiteOverPolynomials))
		}),
})}

// ConstantChartIntegrallyClosed — a constant extension keeps a chart normal. An
// element x of the composite integral over the chart of A₀ is integral over
// k[t], the chart being finite over k[t]. So is d(e) * x for d the dual family
// of a k-basis E of l, and so is the sum of its conjugates, which is the
// coordinate of x at e. That coordinate lies in K, integral over A₀, so it lies
// in A₀; and an element of the composite with its coordinates in A₀ lies in the
// chart of A₀.
var ConstantChartIntegrallyClosed = constantChartIntegrallyClosedThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartIntegrallyClosed",
	Key:  "prop_334561f69dddcdaf",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// A chart as a ring and as a module under the operations of M, and the polynomials in t.
			{Name: "ring", Text: "λS:set(A). restrict_ring(field_ring(X.ambient), S)"},
			{Name: "module", Text: "λS:set(A). restrict_module(regular_module(field_ring(X.ambient)), S)"},
			{Name: "linePolynomials", Text: "polynomial_image(field_ring(X.ambient), " +
				"    X.constants, " +
				"    X.coordinate)"},
			{Name: "group", Text: "field_automorphisms(X.ambient, X.functions, «composite»)"},
			{Name: "trace", Text: "λb:A. " +
				"    module_sum(X.ambient.add, X.ambient.zero, «group», λg:permutation(A). permutation_map(g, b))"},
			{Name: "coordinate", Text: "λx:A. λe:A. " +
				"    module_basis_coordinates(«ring»(X.functions), «module»(«composite»), E, x, e)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "integrally_closed_in(«ring»(«constantsChart»(X.chart0)), «composite»)",
	},
		func(
			a *Argument,
			curveFact Fact,
			r *Expr[Nat],
			positive Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, curveFact)
			M, K, k, A0, A1, A01, t :=
				curveX.Ambient,
				curveX.Functions,
				curveX.Constants,
				curveX.Chart0,
				curveX.Chart1,
				curveX.Overlap,
				curveX.Coordinate
			closed, inField := curveX.Closed, curveX.Subfield
			ambient := a.Simplified(M.AsFact())
			curve := curveX.Smooth
			smooth := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
			m := a.TermAs[FieldOps[A]]("X.ambient")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
			l := a.TermAs[Set[A]]("«constants»")
			composite := a.TermAs[Set[A]]("«composite»")
			chart := a.TermAs[Set[A]]("«constantsChart»(X.chart0)")
			polynomials := a.TermAs[Set[A]]("«linePolynomials»")
			kScalars := a.TermAs[RingOps[A]]("«ring»(X.constants)")
			lVectors := a.TermAs[module_record.ModuleOps[A, A]]("«module»(«constants»)")
			regular := a.Conjuncts(
				GroupPremises(ambient, inField, curve, SmoothCurveRegular.At(m, K, k, A0, A1, A01, t)),
				"K is regular over k",
				"k lies in K",
				"t lies in K")[0]
			finiteK := a.Simplified(smooth_curve.SmoothCurveFiniteConstants.Read(curve).AsFact())
			line := a.Conjuncts(
				a.Have(
					"read in M, the chart is a subring lying in K and holding k and k[t]",
					"subring(field_ring(X.ambient), X.chart0) ∧ "+
						"X.chart0 ⊆ X.functions ∧ "+
						"X.constants ⊆ X.chart0 ∧ "+
						"«linePolynomials» ⊆ X.chart0",
					By(M, inField, smooth, algebraic_curve.CurveOverLineFirstChart.At(m, K, k, A0, A1, A01, t))),
				"the chart is a subring",
				"it lies in K",
				"it holds k",
				"it holds k[t]")
			subA0, A0InK, kInA0, polynomialsInA0 := line[0], line[1], line[2], line[3]
			data := a.Conjuncts(
				a.Have(
					"the field of constants sits over k, inside the composite",
					"subfield(X.ambient, X.constants) ∧ "+
						"subfield(X.ambient, «constants») ∧ "+
						"X.constants ⊆ «constants» ∧ "+
						"finite_extension(X.ambient, X.constants, «constants») ∧ "+
						"subfield(X.ambient, «composite») ∧ "+
						"X.functions ⊆ «composite» ∧ "+
						"«constants» ⊆ «composite»",
					By(M, closed, regular, finiteK, positive, constant_galois.ConstantCompositeData.At(m, K, k, r))),
				"k is a subfield",
				"l is a subfield",
				"l holds k",
				"l is finite over k",
				"the composite is a subfield",
				"it holds K",
				"it holds l")
			lSubfield, kInL, finiteExtension := data[1], data[2], data[3]
			compositeSubfield, KInC, lInComposite := data[4], data[5], data[6]
			E, basisData := a.ObtainAs[Set[A]](
				"take a finite k-basis of l",
				"∃E:set(A). finite(E) ∧ module_basis(«ring»(X.constants), «module»(«constants»), E)",
				By(
					finiteExtension,
					field_extension.FiniteExtensionDef.At(m, k, l),
					module_dimension.FiniteDimensionalDef.At(kScalars, lVectors)))
			basisParts := a.Conjuncts(
				basisData,
				"E is finite",
				"E is a k-basis of l")
			finiteE, basis := basisParts[0], basisParts[1]
			over := a.Conjuncts(
				GroupPremises(
					ambient,
					inField,
					curve,
					data[1],
					data[2],
					basisParts[0],
					basisParts[1],
					ConstantChartOverLine.At(m, K, k, l, E, A0, A1, A01, t)),
				"k[t] is a subring",
				"the chart of A₀ is a subring",
				"it holds k[t]",
				"it holds l",
				"it is finite over k[t]")
			subPolynomials, subChart := over[0], over[1]
			polynomialsInChart, lInChart, finiteOverPolynomials := over[2], over[3], over[4]
			polynomialsInK := a.Have(
				"K holds k[t]",
				"«linePolynomials» ⊆ X.functions",
				BySets(polynomialsInA0, A0InK))
			_, dual := a.UnpackAs[Fun[A, A]](
				GroupPremises(
					ambient,
					closed,
					regular,
					finiteK,
					positive,
					basisParts[0],
					basisParts[1],
					constant_galois.ConstantTraceDual.At(m, K, k, E, r)),
				"d")
			dualParts := a.Conjuncts(
				dual,
				"d lands in l",
				"d reads the coordinates")
			form := a.Conjuncts(
				GroupPremises(
					ambient, closed, regular, finiteK, positive, constant_galois.ConstantTraceForm.At(m, K, k, r)),
				"the group is finite",
				"the composite is Galois over K",
				"the sum of the conjugates is K-linear",
				"and a k-linear form on l")
			linear := form[2]
			normal := a.Have(
				"A₀ is normal in K, read under M's operations",
				"integrally_closed_in(«ring»(X.chart0), X.functions)",
				By(
					Normalized,
					smooth_curve.SmoothCurveChartZeroNormal.Read(curve),
					field.RestrictFieldRecords.At(m, K, A0)))
			a.Do(Simp(Fwd(integral_element.IntegrallyClosedDef)))
			x := a.FixAs[A]("x")
			members := a.Conjuncts(
				a.Assume(),
				"x lies in the composite",
				"x is integral over the chart")
			xIn, integralChart := members[0], members[1]
			xInField := a.Have(
				"x lies in M",
				"x ∈ X.ambient.carrier",
				BySets(xIn, compositeSubfield, field.SubfieldSubset.At(m, composite)))
			integralLine := a.Have(
				"x is integral over k[t]",
				"integral_over(«ring»(«linePolynomials»), x)",
				By(
					M,
					subPolynomials,
					subChart,
					polynomialsInChart,
					finiteOverPolynomials,
					xInField,
					integralChart,
					principal_ideal_domain.IntegralTowerOverPrincipal.At(m, polynomials, chart, x)))
			inA0 := a.Have(
				"each coordinate of x lies in A₀",
				"∀e:A. e ∈ E ⇒ «coordinate»(x, e) ∈ X.chart0",
				Derive(func(b *Argument) {
					e := b.FixAs[A]("e")
					inE := b.Assume()
					de := b.TermAs[A]("d(e)")
					product := b.TermAs[A]("d(e) * x")
					value := b.TermAs[A]("«trace»(d(e) * x)")
					points := b.Have(
						"d(e) lies in the chart, in the composite and in M",
						"d(e) ∈ «constantsChart»(X.chart0) ∧ d(e) ∈ «composite» ∧ d(e) ∈ X.ambient.carrier",
						BySets(inE, dualParts[0].At(e), lInChart, lInComposite, lSubfield, field.SubfieldSubset.At(m, l)))
					integralPoint := b.Have(
						"d(e) is integral over k[t], the chart being finite",
						"integral_over(«ring»(«linePolynomials»), d(e))",
						By(
							M,
							subPolynomials,
							subChart,
							polynomialsInChart,
							finiteOverPolynomials,
							points,
							principal_ideal_domain.FiniteSubringIntegral.At(m, polynomials, chart, de)))
					integralProduct := b.Have(
						"so is d(e) * x",
						"integral_over(«ring»(«linePolynomials»), d(e) * x)",
						By(
							M,
							subPolynomials,
							points,
							xInField,
							integralPoint,
							integralLine,
							integral_element.IntegralAddNegMul.At(m, polynomials, de, x)))
					productIn := b.Have(
						"d(e) * x lies in the composite",
						"d(e) * x ∈ «composite»",
						By(points, xIn, compositeSubfield, field.SubfieldMul.At(m, composite, de, x)))
					integralValue := b.Have(
						"so does the sum of the conjugates of d(e) * x",
						"integral_over(«ring»(«linePolynomials»), «trace»(d(e) * x))",
						By(
							M,
							inField,
							compositeSubfield,
							KInC,
							form[0],
							subPolynomials,
							polynomialsInK,
							productIn,
							integralProduct,
							field_automorphism.GaloisTraceIntegral.At(m, K, composite, polynomials, product)))
					inFunctionField := b.Have(
						"the coordinate lies in K",
						"«trace»(d(e) * x) ∈ X.functions",
						By(productIn, module_homomorphism.HomIn.Read(linear)))
					overA0 := b.Have(
						"it is integral over A₀",
						"integral_over(«ring»(X.chart0), «trace»(d(e) * x))",
						By(
							polynomialsInA0,
							integralValue,
							integral_element.IntegralOverMono.At(fieldRing, polynomials, A0, value)))
					b.Show(
						"A₀ is normal in K",
						By(
							inE,
							xIn,
							dualParts[1].At(e, x),
							inFunctionField,
							overA0,
							normal,
							integral_element.IntegrallyClosedDef.At(a.TermAs[RingOps[A]]("«ring»(X.chart0)"), K)))
				}))
			subspace := a.Have(
				"A₀ is a k-subspace of K",
				"submodule(«ring»(X.constants), «module»(X.functions), X.chart0)",
				By(M, subA0, kInA0, A0InK, constant_field_extension.ConstantRingSubspace.At(m, K, k, A0)))
			a.Show(
				"an element of the composite with coordinates in A₀ lies in the chart of A₀",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					finiteE,
					basis,
					xIn,
					inA0,
					subspace,
					constant_field_extension.ConstantChartCoordinates.At(m, K, k, l, E, A0, x)))
		}),
})}

// SmoothCurveConstantExtension — extending the constants of a smooth curve to
// the field with q^r elements gives a smooth curve over that field: the charts
// over l are a curve over the line, l is finite, and the charts stay
// integrally closed in the composite, the second through the swap.
var SmoothCurveConstantExtension = smoothCurveConstantExtensionThm{family.Add(registry.ProofEntry{
	Name: "SmoothCurveConstantExtension",
	Key:  "prop_710106cd73452e84",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// A chart as a ring and as a module under the operations of M, and the polynomials in t.
			{Name: "ring", Text: "λS:set(A). restrict_ring(field_ring(X.ambient), S)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "smooth_finite_curve(restrict_field(X.ambient, «composite»), " +
			"    «constants», " +
			"    X.coordinate, " +
			"    «constantsChart»(X.chart0), " +
			"    «constantsChart»(X.chart1), " +
			"    «constantsChart»(X.overlap))",
	},
		func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
			positive Fact,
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
			ops := a.TermAs[FieldOps[A]]("X.ambient")
			constants := a.TermAs[Set[A]]("«constants»")
			composite := a.TermAs[Set[A]]("«composite»")
			chart0, chart1 :=
				a.TermAs[Set[A]]("«constantsChart»(X.chart0)"), a.TermAs[Set[A]]("«constantsChart»(X.chart1)")
			regular := a.Have(
				"the function field is regular over k in M",
				"regular_function_field(X.ambient, X.constants, X.functions)",
				By(inField, curve, SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t)))
			data := a.Have(
				"l is a finite subfield of M holding k, of finite degree "+
					"and so algebraic over k, and the composite is a subfield",
				"subfield(X.ambient, «constants») ∧ "+
					"X.constants ⊆ «constants» ∧ "+
					"finite(«constants») ∧ "+
					"«constants» ⊆ algebraic_elements(X.ambient, X.constants) ∧ "+
					"subfield(X.ambient, «composite»)",
				By(
					closed,
					regular,
					smooth_curve.SmoothCurveFiniteConstants.Read(curve),
					positive,
					constant_galois.ConstantCompositeData.Read(M).At(K, k, r),
					algebraic_element.FiniteExtensionAlgebraicElements.Read(M).At(k, constants)))
			finiteL := a.Have(
				"so l is finite",
				"finite(«constants»)",
				By(data))
			over := a.Have(
				"the charts over l are a curve over the line",
				"curve_over_line(restrict_field(X.ambient, «composite»), "+
					"    «constants», "+
					"    X.coordinate, "+
					"    «constantsChart»(X.chart0), "+
					"    «constantsChart»(X.chart1), "+
					"    «constantsChart»(X.overlap))",
				By(regular, smooth, data, ConstantChartCurve.Read(M).At(K, k, constants, A0, A1, A01, t)))
			closed0 := a.Have(
				"the first chart over l is integrally closed in the composite",
				"integrally_closed_in(«ring»(«constantsChart»(X.chart0)), «composite»)",
				By(closed, inField, curve, positive, ConstantChartIntegrallyClosed.Read(x).At(r)))
			closed1 := a.Have(
				"so is the second, reading the curve from its other chart",
				"integrally_closed_in(«ring»(«constantsChart»(X.chart1)), «composite»)",
				By(
					closed,
					inField,
					curve,
					positive,
					CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					ConstantChartIntegrallyClosed.Read(Read(smooth_curve.GeometricCurveSwap, x)).At(r)))
			a.Show(
				"the clauses of a smooth curve stand at the extended datum",
				Unfold(smooth_curve.SmoothFiniteFieldCurveDef),
				By(
					over,
					finiteL,
					closed0,
					closed1,
					field.RestrictFieldRecords.At(ops, composite, chart0),
					field.RestrictFieldRecords.At(ops, composite, chart1)))
		}),
})}

// GeometricCurveConstantExtension — extending the constants of a geometric
// curve to the field with q^r elements gives a geometric curve in the same
// ambient field: the composite is a subfield (constant_galois.ConstantCompositeData)
// and the extended charts are a smooth curve (SmoothCurveConstantExtension).
var GeometricCurveConstantExtension = geometricCurveConstantExtensionThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveConstantExtension",
	Key:  "prop_5617f9a02254b3a5",
	Build: family.Theorem(Statement{
		Binders:    "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{"0 < r"},
		Conclusion: "geometric_curve_on(mk_curve(X.ambient, " +
			"        «composite», " +
			"        «constants», " +
			"        «constantsChart»(X.chart0), " +
			"        «constantsChart»(X.chart1), " +
			"        «constantsChart»(X.overlap), " +
			"        X.coordinate))",
	}, func(a *Argument, x Fact, r *Expr[Nat], positive Fact) {
		c := smooth_curve.ReadGeometricCurve(a, x)
		regular := a.Have(
			"the function field is regular over k in M",
			"regular_function_field(X.ambient, X.constants, X.functions)",
			By(
				c.Subfield,
				c.Smooth,
				SmoothCurveRegular.Read(c.Ambient).At(
					c.Functions, c.Constants, c.Chart0, c.Chart1, c.Overlap, c.Coordinate)))
		composite := a.Have(
			"the composite with the constants of q^r elements is a subfield",
			"subfield(X.ambient, «composite»)",
			By(
				c.Closed,
				regular,
				smooth_curve.SmoothCurveFiniteConstants.Read(c.Smooth),
				positive,
				constant_galois.ConstantCompositeData.Read(c.Ambient).At(c.Functions, c.Constants, r)))
		a.Show(
			"so the extended record is a geometric curve",
			Simp(Fwd(smooth_curve.GeometricCurveOn), smooth_curve.CurveModelData.Parts),
			By(c.Ambient, c.Closed, composite, SmoothCurveConstantExtension.Read(x).At(r), positive))
	}),
})}

// ConstantExtensionCurve — over the constants with q^r elements the charts of a
// smooth curve are again a smooth curve. Its function field is the composite of K
// with those constants, a subfield of M, and they have q^r elements, the charts
// being the constant extensions of the charts of the curve.
var ConstantExtensionCurve = constantExtensionCurveThm{family.Add(registry.ProofEntry{
	Name: "ConstantExtensionCurve",
	Key:  "prop_d5374ca253cc1bb8",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀r:num.",
		Hypotheses: []string{
			"0 < r",
		},
		Conclusion: "subfield(X.ambient, «composite») ∧ " +
			"smooth_finite_curve(restrict_field(X.ambient, «composite»), " +
			"    «constants», " +
			"    X.coordinate, " +
			"    «constantsChart»(X.chart0), " +
			"    «constantsChart»(X.chart1), " +
			"    «constantsChart»(X.overlap)) ∧ " +
			"card(«constants») = card(X.constants) ^ r",
	}, func(
		a *Argument,
		x Fact,
		r *Expr[Nat],
		positive Fact,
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
		algebraicallyClosed, inField := curveX.Closed, curveX.Subfield
		curve := curveX.Smooth
		unfolded := a.Unfolded(curve, smooth_curve.SmoothFiniteFieldCurveDef)
		a.Show(
			"the composite, the curve in it, and the size of its constants",
			SplitConjAll(
				Case(
					"K is regular over k, so its composite with the constants is a subfield of M",
					By(
						algebraicallyClosed,
						inField,
						curve,
						positive,
						unfolded,
						SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
						constant_galois.ConstantCompositeData.Read(M).At(K, k, r))),
				Case(
					"the extended charts are a smooth curve in the composite",
					By(algebraicallyClosed, inField, curve, positive, SmoothCurveConstantExtension.Read(x).At(r))),
				Case(
					"the finite constants of degree r over k have q^r elements",
					By(
						algebraicallyClosed,
						inField,
						curve,
						positive,
						unfolded,
						CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
						finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
						cardinality.HasSizeDef))))
	}),
})}
