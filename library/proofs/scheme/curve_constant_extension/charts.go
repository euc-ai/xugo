// charts.go — the charts of a curve over the line spanned over an algebraic
// extension l of its constants, its function field regular over k. The chart
// of A₀ over l is a subring holding l, t and l[t], free of finite rank over
// l[t], with the chart of the overlap its chart with t inverted; read a second
// time through the swap, the charts over l form a curve over the line over l in
// the composite K(l), with coordinate t.

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartLine — the first chart of a curve over the line, its function
// field regular over k, stays finite and free over the line after an algebraic
// extension l of the constants: the charts of A₀ and of the overlap spanned
// over l are subrings, the first holding l, t and l[t], the second the first
// with t inverted, and the first is free of finite rank over l[t]. Read in M,
// A₀ is a subring lying in K, holding k[t] and free over it
// (algebraic_curve.CurveOverLineFirstChart); l[t] is the chart of k[t], so it
// lies in the chart of A₀, and a basis of A₀ over k[t] stays a basis of its
// chart over the chart of k[t] (constant_field_extension.ConstantChartBasis).
var ConstantChartLine = constantChartLineThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartLine",
	Key:  "prop_8f9f7edaddc7e6d3",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "over", Text: "λX:set(A). polynomial_image(field_ring(M), X, t)"},
		},
		Binders: "∀M:field_on(A). ∀K k l A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"«ambientCurveOverLine»",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
		},
		Conclusion: "subring(field_ring(M), «chart»(A₀)) ∧ " +
			"subring(field_ring(M), «chart»(A₀₁)) ∧ " +
			"l ⊆ «chart»(A₀) ∧ " +
			"t ∈ «chart»(A₀) ∧ " +
			"«chart»(A₀) ⊆ «chart»(A₀₁) ∧ " +
			"«over»(l) ⊆ «chart»(A₀) ∧ " +
			"«chart»(A₀₁) = ring_away(«scalars»(«chart»(A₀₁)), «chart»(A₀), t) ∧ " +
			"(∃B:set(A). finite(B) ∧ module_basis(«scalars»(«over»(l)), «vectors»(«chart»(A₀)), B))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			regular, curve, lSubfield, kInL, algebraic Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			polynomials := a.TermAs[Set[A]]("«over»(k)")
			chart0, chart01 := a.TermAs[Set[A]]("«chart»(A₀)"), a.TermAs[Set[A]]("«chart»(A₀₁)")
			fields := a.Conjuncts(
				a.Have(
					"k and K are subfields of M",
					"subfield(M, k) ∧ subfield(M, K)",
					By(a.Unfolded(regular, function_field.RegularFunctionFieldDef))),
				"k is a subfield of M",
				"so is K")
			kSubfield, inField := fields[0], fields[1]
			chart := a.Conjuncts(
				GroupPremises(
					inField, curve, algebraic_curve.CurveOverLineFirstChart.Read(M).At(K, k, A0, A1, A01, t)),
				"A₀ is a subring of M",
				"so is the overlap",
				"A₀ lies in K",
				"so does the overlap",
				"A₀ holds k",
				"the overlap holds A₀",
				"A₀ holds t",
				"a power of t carries each member of the overlap into A₀",
				"k[t] is a subring of M",
				"A₀ holds k[t]",
				"A₀ is free of finite rank over k[t]",
				"K is the field of fractions of A₀")
			subring0, subring01, A0InK, A01InK := chart[0], chart[1], chart[2], chart[3]
			A0InA01, tInA0, clears, polynomialRing, polynomialsInA0, freeChart :=
				chart[5], chart[6], chart[7], chart[8], chart[9], chart[10]
			inM := a.Have(
				"so the chart and the overlap lie in M",
				"A₀ ⊆ M.carrier ∧ A₀₁ ⊆ M.carrier",
				BySets(A0InK, A01InK, inField, field.SubfieldSubset.At(ops, K)))
			tInField := a.MemberOf[on.M](t, a.Have(
				"t lies in M",
				"t ∈ M.carrier",
				BySets(tInA0, inM)))
			kInPolynomials := a.Have(
				"k[t] holds k",
				"k ⊆ «over»(k)",
				By(kSubfield, algebraic_element.PolynomialImageRing.Read(M).At(k, tInField)))
			polynomialsInK := a.Have(
				"k[t] lies in K, as A₀ does",
				"«over»(k) ⊆ K",
				BySets(polynomialsInA0, A0InK))
			ring0 := a.Conjuncts(
				GroupPremises(M, subring0, lSubfield, constant_field_extension.ConstantChartSubring.At(ops, l, A0)),
				"the chart of A₀ is a subring",
				"it holds l",
				"it holds A₀")
			ring01 := a.Conjuncts(
				GroupPremises(
					M, subring01, lSubfield, constant_field_extension.ConstantChartSubring.At(ops, l, A01)),
				"the chart of the overlap is a subring",
				"it holds l",
				"it holds the overlap")
			chartSubmodules := a.Have(
				"both charts are submodules over l",
				"submodule(«scalars»(l), regular_module(field_ring(M)), «chart»(A₀)) ∧ "+
					"submodule(«scalars»(l), regular_module(field_ring(M)), «chart»(A₀₁))",
				By(
					M,
					lSubfield,
					inM,
					constant_field_extension.ConstantChartSubmodule.At(ops, l, A0),
					constant_field_extension.ConstantChartSubmodule.At(ops, l, A01)))
			A0InChart01 := a.Have(
				"the chart of the overlap holds A₀",
				"A₀ ⊆ «chart»(A₀₁)",
				BySets(A0InA01, ring01[2]))
			chart0InChart01 := a.Have(
				"so it holds the chart of A₀",
				"«chart»(A₀) ⊆ «chart»(A₀₁)",
				By(
					chartSubmodules,
					A0InChart01,
					constant_field_extension.ConstantChartLeast.At(fieldRing, l, A0, chart01)))
			polynomialsInChart := a.Have(
				"the chart of A₀ holds k[t]",
				"«over»(k) ⊆ «chart»(A₀)",
				BySets(polynomialsInA0, ring0[2]))
			ringk := a.Have(
				"the constants form a subring",
				"subring(field_ring(M),k)",
				By(kSubfield, field_extension.SubfieldScalars.Read(M).At(k)))
			scalarChart := a.Have(
				"the span of k over l is l",
				"«chart»(k) = l",
				By(M, kSubfield, lSubfield, kInL, At(constant_field_extension.ConstantChartOfConstants, ops, k, l)))
			same := a.Have(
				"adjoining the parameter commutes with extending the constants",
				"«over»(l) = «chart»(«over»(k))",
				By(
					M,
					lSubfield,
					ringk,
					tInField,
					scalarChart,
					constant_field_extension.ConstantChartPolynomialImage.At(ops, l, k, t)))
			overLInChart := a.Have(
				"so the chart of A₀ holds l[t]",
				"«over»(l) ⊆ «chart»(A₀)",
				same.Rw(),
				By(
					chartSubmodules,
					polynomialsInChart,
					constant_field_extension.ConstantChartLeast.At(fieldRing, l, polynomials, chart0)))
			tInChart := a.Have(
				"it holds t",
				"t ∈ «chart»(A₀)",
				BySets(tInA0, ring0[2]))
			away := a.Have(
				"the chart of the overlap is the chart of A₀ with t inverted",
				"«chart»(A₀₁) = ring_away(«scalars»(«chart»(A₀₁)), «chart»(A₀), t)",
				By(
					M,
					ring0[0],
					ring0[1],
					ring0[2],
					tInChart,
					inM,
					clears,
					constant_field_extension.ConstantChartAway.At(ops, l, A0, A01, t)))
			B, basisData := a.UnpackAs[Set[A]](freeChart, "B")
			basisParts := a.Conjuncts(
				basisData,
				"B is finite",
				"B is a basis of A₀ over k[t]")
			moduleOverPolynomials := a.Have(
				"A₀ is a submodule over k[t]",
				"submodule(«scalars»(«over»(k)), regular_module(field_ring(M)), A₀)",
				By(M, subring0, polynomialsInA0, fractional_ideal.SubringSubmodule.At(ops, polynomials, A0)))
			lifted := a.Have(
				"so B is a basis of the chart of A₀ over the chart of k[t]",
				"module_basis(«scalars»(«chart»(«over»(k))), «vectors»(«chart»(A₀)), B)",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					algebraic,
					polynomialRing,
					polynomialsInK,
					kInPolynomials,
					moduleOverPolynomials,
					A0InK,
					basisParts[1],
					constant_field_extension.ConstantChartBasis.At(ops, K, k, l, polynomials, A0, B)))
			free := a.Have(
				"and over l[t], which is that chart",
				"∃B:set(A). finite(B) ∧ module_basis(«scalars»(«over»(l)), «vectors»(«chart»(A₀)), B)",
				same.Rw(),
				Witness(B),
				By(basisParts[0], lifted))
			a.Show(
				"the clauses of the chart",
				By(ring0[0], ring01[0], ring0[1], tInChart, chart0InChart01, overLInChart, away, free))
		}),
})}

// ConstantChartCurve — the charts of a curve over the line, its function field
// regular over k, spanned over an algebraic extension l of the constants form a
// curve over the line over l, in the composite K(l), with coordinate t. Each
// chart's clauses are ConstantChartLine, read a second time through the swap;
// t stays transcendental over l, which is algebraic over k; the charts meet in
// the chart of A₀ ∩ A₁ = k, which is l; and the fractions of A₀ fill K, so
// those of its chart fill the composite.
var ConstantChartCurve = constantChartCurveThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartCurve",
	Key:  "prop_44412609809fb318",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"«ambientCurveOverLine»",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
		},
		Conclusion: "curve_over_line(restrict_field(M, constant_composite(M, K, l)), " +
			"    l, " +
			"    t, " +
			"    «chart»(A₀), " +
			"    «chart»(A₁), " +
			"    «chart»(A₀₁))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			regular, curve, lSubfield, kInL, algebraic Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			ringM := field.RingOn.Read(M)
			inverse := a.TermAs[A]("M.inv(t)")
			composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
			chart0, chart1 := a.TermAs[Set[A]]("«chart»(A₀)"), a.TermAs[Set[A]]("«chart»(A₁)")
			chart01 := a.TermAs[Set[A]]("«chart»(A₀₁)")
			overlapRing := a.TermAs[RingOps[A]]("«scalars»(«chart»(A₀₁))")
			fields := a.Conjuncts(
				a.Have(
					"k and K are subfields of M",
					"subfield(M, k) ∧ subfield(M, K)",
					By(a.Unfolded(regular, function_field.RegularFunctionFieldDef))),
				"k is a subfield of M",
				"so is K")
			kSubfield, inField := fields[0], fields[1]
			functionField := a.Have(
				"K is a field under M's operations",
				"field_on(restrict_field(M, K))",
				By(inField, field.SubfieldFieldOn.Read(M).At(K)))
			first := a.Simplified(GroupPremises(
				M,
				regular,
				curve,
				lSubfield,
				kInL,
				algebraic,
				ConstantChartLine.At(ops, K, k, l, A0, A1, A01, t)))
			otherChart := a.Have(
				"read from its other chart, the curve is a curve in the inverse of t",
				"curve_over_line(restrict_field(M, K), k, M.inv(t), A₁, A₀, A₀₁)",
				By(curve, algebraic_curve.CurveSwap.Read(functionField).At(k, A0, A1, A01, t)))
			second := a.Simplified(GroupPremises(
				M,
				regular,
				lSubfield,
				kInL,
				algebraic,
				otherChart,
				ConstantChartLine.At(ops, K, k, l, A1, A0, A01, inverse)))
			charts := a.Conjuncts(
				GroupPremises(
					inField, curve, algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)),
				"A₀ is a subring of M",
				"so is A₁",
				"so is the overlap",
				"k lies in A₀",
				"and in A₁",
				"and in the overlap",
				"A₀ lies in K",
				"so does A₁",
				"so does the overlap",
				"t lies in A₀")
			tInK := a.Have(
				"t lies in K, as A₀ does",
				"t ∈ K",
				BySets(charts[9], charts[6]))
			clauses := a.Conjuncts(
				a.Have(
					"the curve's meet, transcendence and fractions",
					"A₀ ∩ A₁ = k ∧ "+
						"¬algebraic_over(restrict_field(M, K), k, t) ∧ "+
						"fraction_field_carrier(field_ring(restrict_field(M, K)), A₀)",
					By(a.Unfolded(curve, algebraic_curve.CurveOverLineDef))),
				"the charts meet in k",
				"t is transcendental over k",
				"K is the fraction field of A₀")
			subspaces := a.Have(
				"the charts and the overlap are k-subspaces of K",
				"submodule(«scalars»(k), «vectors»(K), A₀) ∧ "+
					"submodule(«scalars»(k), «vectors»(K), A₁) ∧ "+
					"submodule(«scalars»(k), «vectors»(K), A₀₁)",
				By(
					GroupPremises(
						charts[0],
						charts[3],
						charts[6],
						constant_field_extension.ConstantRingSubspace.Read(M).At(K, k, A0)),
					GroupPremises(
						charts[1],
						charts[4],
						charts[7],
						constant_field_extension.ConstantRingSubspace.Read(M).At(K, k, A1)),
					GroupPremises(
						charts[2],
						charts[5],
						charts[8],
						constant_field_extension.ConstantRingSubspace.Read(M).At(K, k, A01))))
			compositeFractions := a.Have(
				"so the fractions of its chart fill the composite",
				"fraction_field_carrier(field_ring(restrict_field(M, constant_composite(M, K, l))), «chart»(A₀))",
				By(
					M,
					inField,
					lSubfield,
					charts[0],
					clauses[2],
					field.RestrictFieldRing.At(ops, K),
					field.RestrictFieldRing.At(ops, composite),
					At(constant_field_extension.ConstantChartFractions, ops, K, l, A0)))

			meetCharts := a.Have(
				"the charts meet in the chart of A₀ ∩ A₁",
				"«chart»(A₀ ∩ A₁) = «chart»(A₀) ∩ «chart»(A₁)",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					algebraic,
					subspaces,
					constant_field_extension.ConstantChartMeet.At(ops, K, k, l, A0, A1)))
			chartsMeet := a.Have(
				"the charts meet in l",
				"«chart»(A₀) ∩ «chart»(A₁) = l",
				meetCharts.RwRev(),
				clauses[0].Rw(),
				By(M, kSubfield, lSubfield, kInL, At(constant_field_extension.ConstantChartOfConstants, ops, k, l)))
			compositeData := a.Conjuncts(
				GroupPremises(M, inField, lSubfield, constant_composite.ConstantCompositeSubfield.At(ops, K, l)),
				"the composite is a subfield",
				"it holds K",
				"it holds l")
			lInComposite := a.Have(
				"l is a subfield of the composite",
				"subfield(restrict_field(M, constant_composite(M, K, l)), l)",
				By(lSubfield, compositeData[2], field.SubfieldRestrict.At(ops, composite, l)))
			tInComposite := a.Have(
				"t lies in the composite, as K does",
				"t ∈ constant_composite(M, K, l)",
				BySets(tInK, compositeData[1]))
			tInField := a.MemberOf[on.M](t, a.Have(
				"so t lies in M",
				"t ∈ M.carrier",
				BySets(tInK, inField, field.SubfieldSubset.At(ops, K))))
			overlapInComposite := a.Have(
				"the chart of the overlap lies in the composite",
				"«chart»(A₀₁) ⊆ constant_composite(M, K, l)",
				By(
					M,
					compositeData[0],
					compositeData[2],
					field_extension.SubfieldScalars.Read(M).At(composite),
					fractional_ideal.SubringSubmodule.At(ops, l, composite),
					a.Have(
						"the overlap lies in the composite",
						"A₀₁ ⊆ constant_composite(M,K,l)",
						BySets(charts[8], compositeData[1])),
					constant_field_extension.ConstantChartLeast.At(fieldRing, l, A01, composite)))
			readK := a.Conjuncts(
				algebraic_element.RestrictFieldReadings.At(ops, K, k, t),
				"k[t] is read in M",
				"and so is algebraicity over k")
			transcendentalOverK := a.Have(
				"t is transcendental over k in M",
				"¬algebraic_over(M, k, t)",
				By(clauses[1], readK[1]))
			overK := a.Have(
				"the constants are algebraic over k",
				"∀y:A. y ∈ l ⇒ algebraic_over(M,k,y)",
				BySets(algebraic, algebraic_element.AlgebraicElementsDef.At(ops, k)))
			transcendental := a.Have(
				"transcendence persists over algebraic constants",
				"¬algebraic_over(M,l,t)",
				By(
					M,
					kSubfield,
					lSubfield,
					field.SubfieldSubset.At(ops, l),
					overK,
					tInField,
					transcendentalOverK,
					algebraic_element.AlgebraicOverTrans.At(ops, k, l, t)))
			nonzero := a.Conjuncts(
				GroupPremises(
					kSubfield, transcendentalOverK, algebraic_element.TranscendentalInverse.Read(M).At(k, tInField)),
				"t is not zero",
				"inv(t) lies in M",
				"inv(t) is transcendental over k")[0]
			overlapIsRing := a.Have(
				"the chart of the overlap is a ring under M's operations",
				"comm_ring_on(«scalars»(«chart»(A₀₁)))",
				By(first, comm_ring.SubringRingOn.Read(ringM).At(chart01)))
			subring0 := a.Have(
				"the first chart is a subring of it",
				"subring(«scalars»(«chart»(A₀₁)), «chart»(A₀))",
				By(
					first,
					comm_ring.SubringRingOn.Read(ringM).At(chart0),
					comm_ring.SubringRingOn.Read(overlapIsRing).At(chart0),
					module_record.RestrictRingTwice.At(fieldRing, chart01, chart0)))
			subring1 := a.Have(
				"and so is the second",
				"subring(«scalars»(«chart»(A₀₁)), «chart»(A₁))",
				By(
					second,
					comm_ring.SubringRingOn.Read(ringM).At(chart1),
					comm_ring.SubringRingOn.Read(overlapIsRing).At(chart1),
					module_record.RestrictRingTwice.At(fieldRing, chart01, chart1)))
			biaffine := a.Have(
				"the charts and the overlap are a biaffine datum",
				"biaffine(«scalars»(«chart»(A₀₁)), «chart»(A₀), «chart»(A₁), t, M.inv(t))",
				By(
					overlapIsRing,
					subring0,
					subring1,
					first,
					second,
					nonzero,
					field.MulRightInverseOn.Read(M).At(tInField),
					lattice_pair.BiaffineDef.At(overlapRing, chart0, chart1, t, inverse),
					module_record.RestrictRingDef.At(fieldRing, chart01)))
			a.Show(
				"read at the composite, whose operations are M's, each clause of the datum is one of these",
				Simp(
					Fwd(algebraic_curve.CurveOverLineDef),
					Fwd(field.RestrictFieldRecords),
					Fwd(algebraic_element.RestrictFieldReadings)),
				By(
					lInComposite,
					tInComposite,
					transcendental,
					overlapInComposite,
					biaffine,
					first,
					second,
					chartsMeet,
					compositeFractions))
		}),
})}
