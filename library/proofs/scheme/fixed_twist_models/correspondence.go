package fixed_twist_models

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_splitting"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/algebra_points"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/galois_good_open"
	"github.com/euc-ai/xugo/library/proofs/scheme/plane_model"
	"github.com/euc-ai/xugo/library/proofs/scheme/twisted_count"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// _fixedTwistChart is FixedTwistChartData read apart, one fact per clause.
type _fixedTwistChart struct {
	subfieldK, finiteK, regular, regularTwist, subfieldConstants, kInConstants, finiteConstants,
	subfieldComposite, LInComposite, constantsInComposite,
	constantsClosed, ringC, CInL, kInC, ringAway, awayInTwist, kInAway, charts, positiveOrder Fact
}

// readFixedTwistChart reads FixedTwistChartData apart at the twist s of the
// models.
func readFixedTwistChart(
	a *Argument,
	models Fact,
	s *Expr[Permutation[A]],
	closed, inGroup Fact,
) _fixedTwistChart {
	clauses := a.Conjuncts(
		GroupPremises(closed, inGroup, At(Read(FixedTwistChartData, models), s)),
		"k is a subfield",
		"k is finite",
		"L is regular over k",
		"the twist field is regular over k",
		"the constants l are a subfield",
		"they hold k",
		"they are of finite degree over k",
		"the composite L·l is a subfield",
		"it holds L",
		"it holds l",
		"the q-th power keeps l",
		"C is a subring",
		"C lies in L",
		"C holds k",
		"the chart with a(t) inverted is a subring",
		"it lies in the twist field",
		"it holds k",
		"the two rings have one chart over l",
		"the order of s is positive")
	return _fixedTwistChart{
		clauses[0],
		clauses[1],
		clauses[2],
		clauses[3],
		clauses[4],
		clauses[5],
		clauses[6],
		clauses[7],
		clauses[8],
		clauses[9],
		clauses[10],
		clauses[11],
		clauses[12],
		clauses[13],
		clauses[14],
		clauses[15],
		clauses[16],
		clauses[17],
		clauses[18],
	}
}

// _fixedTwistModels is fixed_twist_models read apart, one fact per clause.
type _fixedTwistModels struct {
	good, twists Fact
}

// readFixedTwistModels reads fixed_twist_models apart through its axioms: the
// good open the models live over, and the model of each twist field.
func readFixedTwistModels(models Fact) _fixedTwistModels {
	return _fixedTwistModels{
		FixedTwistModelsGoodOpen.Read(models).AsFact(),
		FixedTwistModelsAt.Read(models).AsFact(),
	}
}

// FixedTwistChartData — where the rings of one twist of fixed models sit. L and
// the twist field are regular over k
// (constant_twist.CyclicConstantTwistDescent); the order e of s is positive, so
// l, the field of q^e constants, is a subfield of finite degree over k, kept by
// the q-th power and lying with L in their composite; C is a subring of L
// holding k; the affine chart of the model is a subring of the twist field
// holding k and a(t), so inverting a(t) in it gives a subring D of the twist
// field holding k (ring_away.RingAwayInSubfield); and the model's own
// clause says D and C have one chart over l.
var FixedTwistChartData = fixedTwistChartDataThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistChartData",
	Key:  "prop_a7b53f7f24ef8f54",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ field_automorphisms(U.ambient, «base», U.functions)",
		},
		Conclusion: "subfield(U.ambient, U.constants) ∧ " +
			"finite(U.constants) ∧ " +
			"regular_function_field(U.ambient, U.constants, U.functions) ∧ " +
			"regular_function_field(U.ambient, U.constants, «field») ∧ " +
			"subfield(U.ambient, «constants») ∧ " +
			"U.constants ⊆ «constants» ∧ " +
			"finite_extension(U.ambient, U.constants, «constants») ∧ " +
			"subfield(U.ambient, «composite») ∧ " +
			"U.functions ⊆ «composite» ∧ " +
			"«constants» ⊆ «composite» ∧ " +
			"(∀c:A. " +
			"    c ∈ «constants» ⇒ " +
			"    monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants)) ∈ «constants») ∧ " +
			"subring(field_ring(U.ambient), U.chart) ∧ " +
			"U.chart ⊆ U.functions ∧ " +
			"U.constants ⊆ U.chart ∧ " +
			"subring(field_ring(U.ambient), «away») ∧ " +
			"«away» ⊆ «field» ∧ " +
			"U.constants ⊆ «away» ∧ " +
			"constant_chart(field_ring(U.ambient), «constants», «away») = " +
			"constant_chart(field_ring(U.ambient), «constants», U.chart) ∧ " +
			"0 < permutation_order(s)",
		Abbrev: Abbrev{
			{Name: "base", Text: "field_adjoin(U.ambient, U.constants, {U.parameter})"},
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "composite", Text: "constant_composite(U.ambient, U.functions, «constants»)"},
			{Name: "field", Text: "constant_twist_field(U.ambient, U.constants, U.functions, s)"},
			{Name: "affine", Text: "plane_chart_zero(restrict_ring(field_ring(U.ambient), «field»), " +
				"    U.constants, " +
				"    U.parameter, " +
				"    T.generator(s))"},
			{Name: "secondChart", Text: "plane_chart_one(restrict_field(U.ambient, «field»), " +
				"    U.constants, " +
				"    U.parameter, " +
				"    T.generator(s), " +
				"    T.weight(s))"},
			{Name: "overlap", Text: "ring_away(restrict_ring(field_ring(U.ambient), «field»), " +
				"    «affine», " +
				"    U.parameter)"},
			{Name: "polynomialsInTwist", Text: "polynomial_image( " +
				"    field_ring(restrict_field(U.ambient, «field»)), U.constants, U.parameter)"},
			{Name: "away", Text: "ring_away(field_ring(U.ambient), " +
				"    «affine», " +
				"    polynomial_eval(U.denominator, U.parameter))"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		closed, inGroup Fact,
	) {
		opened := readFixedTwistModels(models)
		good, twists := opened.good, opened.twists
		U := galois_good_open.ReadGoodOpen(arg, good)
		M, k, L, t := U.Ambient, U.Constants, U.Functions, U.Parameter
		fieldM := arg.TermAs[FieldOps[A]]("U.ambient")
		R := arg.TermAs[module_record.RingOps[A]]("field_ring(U.ambient)")
		twist := arg.TermAs[Set[A]]("«field»")
		affine := arg.TermAs[Set[A]]("«affine»")
		secondChart := arg.TermAs[Set[A]]("«secondChart»")
		overlap := arg.TermAs[Set[A]]("«overlap»")
		onTwist := arg.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(U.ambient), «field»)")
		value := arg.TermAs[A]("polynomial_eval(U.denominator, U.parameter)")
		base := arg.TermAs[Set[A]]("«base»")
		order := arg.TermAs[Nat]("permutation_order(s)")
		regular, finiteK :=
			galois_good_open.GoodOpenRegular.Read(good), galois_good_open.GoodOpenConstantsFinite.Read(good)
		regularTwist := arg.Have(
			"the twist field is regular over k by descent",
			"regular_function_field(U.ambient, U.constants, «field»)",
			By(
				closed,
				regular,
				finiteK,
				galois_good_open.GoodOpenParameterIn.Read(good),
				galois_good_open.GoodOpenParameterTranscendental.Read(good),
				galois_good_open.GoodOpenGalois.Read(good),
				inGroup,
				constant_twist.CyclicConstantTwistDescent.Read(M).At(k, L, t, s)))
		subfieldTwist := arg.Have(
			"so it is a subfield",
			"subfield(U.ambient, «field»)",
			By(regularTwist, function_field.RegularFunctionFieldDef.At(fieldM, k, twist)))
		twistField := arg.Have(
			"a field under the operations of M",
			"field_on(restrict_field(U.ambient, «field»))",
			By(subfieldTwist, field.SubfieldFieldOn.Read(M).At(twist)))
		modelData := arg.Conjuncts(
			GroupPremises(inGroup, twists.At(s)),
			"the twist field has its integral plane model",
			"C and D have one chart over l")
		curve := arg.Have(
			"the model's two charts make a curve over the line",
			"curve_over_line(restrict_field(U.ambient, «field»), "+
				"    U.constants, "+
				"    U.parameter, "+
				"    «affine», "+
				"    «secondChart», "+
				"    «overlap»)",
			By(subfieldTwist, modelData[0], Read(plane_model.PlaneEquationBiaffineCurve, modelData[0])))
		affineData := arg.Conjuncts(
			arg.Have(
				"so the affine chart is a subring of the twist field holding k[t], which holds k",
				"subring(field_ring(restrict_field(U.ambient, «field»)), «affine») ∧ "+
					"U.constants ⊆ «polynomialsInTwist» ∧ "+
					"«polynomialsInTwist» ⊆ «affine»",
				By(
					curve,
					algebraic_curve.CurveOverItsLine.Read(twistField).At(k, affine, secondChart, overlap, t))),
			"the affine chart is a subring of the twist field",
			"k lies in k[t]",
			"k[t] lies in the affine chart")
		subringInTwist, kInPolynomials, polynomialsInAffine := affineData[0], affineData[1], affineData[2]
		subringInRestriction := arg.Have(
			"read inside the ring on the twist field",
			"subring(restrict_ring(field_ring(U.ambient), «field»), «affine»)",
			By(subringInTwist, field.RestrictFieldRing.At(fieldM, twist)))
		affineInTwist := arg.Have(
			"the affine chart lies in the twist field",
			"«affine» ⊆ «field»",
			By(comm_ring.SubringSubset.Read(subringInRestriction)))
		affineInCarrier := arg.Have(
			"and in M",
			"«affine» ⊆ U.ambient.carrier",
			BySets(affineInTwist, subfieldTwist, field.SubfieldSubset.At(fieldM, twist)))
		subringAffine := arg.Have(
			"so the affine chart is a subring of M",
			"subring(field_ring(U.ambient), «affine»)",
			By(
				affineInCarrier,
				subringInRestriction,
				comm_ring.SubringDef.At(R, affine),
				comm_ring.SubringDef.At(onTwist, affine)))
		inPolynomials := arg.Have(
			"a(t) is the value of a polynomial over k",
			"polynomial_eval(U.denominator, U.parameter) ∈ "+
				"polynomial_image(field_ring(U.ambient), U.constants, U.parameter)",
			BySets(
				galois_good_open.GoodOpenDenominatorOver.Read(good),
				algebraic_element.PolynomialImageDef.At(R, k, t)))
		valueInAffine := arg.Have(
			"so it lies in the affine chart",
			"polynomial_eval(U.denominator, U.parameter) ∈ «affine»",
			BySets(
				inPolynomials,
				polynomialsInAffine,
				algebraic_element.PolynomialsOverRestriction.At(fieldM, twist, k, t)))
		away := arg.Conjuncts(
			arg.Have(
				"inverting a(t) in the affine chart gives a subring D of the twist field holding it",
				"subring(field_ring(U.ambient), «away») ∧ «affine» ⊆ «away» ∧ «away» ⊆ «field»",
				By(
					subringAffine,
					subfieldTwist,
					affineInTwist,
					valueInAffine,
					galois_good_open.GoodOpenDenominatorValueNonzero.Read(good),
					ring_away.RingAwayInSubfield.Read(M).At(affine, twist, value))),
			"D is a subring",
			"it holds the affine chart",
			"it lies in the twist field")
		kInAway := arg.Have(
			"it holds k",
			"U.constants ⊆ «away»",
			BySets(kInPolynomials, polynomialsInAffine, away[1]))
		positive := arg.Have(
			"the order of s is positive",
			"0 < permutation_order(s)",
			By(
				galois_good_open.GoodOpenRationalSubfield.Read(good),
				galois_good_open.GoodOpenFieldSubfield.Read(good),
				galois_good_open.GoodOpenRationalInField.Read(good),
				galois_good_open.GoodOpenFiniteExtension.Read(good),
				inGroup,
				field_automorphism.AutomorphismOrderFacts.Read(M).At(base, L, s)))
		constants := arg.Conjuncts(
			arg.Have(
				"l is a subfield of finite degree over k, which it holds, and sits with L inside their composite",
				"subfield(U.ambient, «constants») ∧ "+
					"U.constants ⊆ «constants» ∧ "+
					"finite_extension(U.ambient, U.constants, «constants») ∧ "+
					"subfield(U.ambient, «composite») ∧ "+
					"U.functions ⊆ «composite» ∧ "+
					"«constants» ⊆ «composite»",
				By(
					M,
					closed,
					regular,
					finiteK,
					positive,
					constant_galois.ConstantCompositeData.Read(M).At(L, k, order))),
			"l is a subfield",
			"l holds k",
			"l is of finite degree over k",
			"the composite is a subfield",
			"it holds L",
			"it holds l")
		ringOnConstants := arg.Have(
			"l is a ring under the operations of M",
			"comm_ring_on(restrict_ring(field_ring(U.ambient), «constants»))",
			By(constants[0], field.SubfieldCommRing.Read(M).At(arg.TermAs[Set[A]]("«constants»"))))
		closedUnderPower := arg.Have(
			"so it holds the powers of its members",
			Statement{
				Binders: "∀c:A.",
				Hypotheses: []string{
					"c ∈ «constants»",
				},
				Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants)) ∈ «constants»",
			},
			By(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringOnConstants))))
		arg.Show(
			"these are the clauses",
			By(
				galois_good_open.GoodOpenConstantsSubfield.Read(good),
				finiteK,
				regular,
				regularTwist,
				constants[0],
				constants[1],
				constants[2],
				constants[3],
				constants[4],
				constants[5],
				closedUnderPower,
				galois_good_open.GoodOpenChartSubring.Read(good),
				galois_good_open.GoodOpenChartInField.Read(good),
				galois_good_open.GoodOpenConstantsInChart.Read(good),
				away[0],
				away[2],
				kInAway,
				modelData[1],
				positive))
	}),
})}

// FixedTwistActsOnChart — the twist φ is a ring endomorphism of the common chart
// B of C and D over l, and it is the q-th power on l, s on C, which s keeps, and
// the identity on D, inside the twist field. As an automorphism of the composite
// L·l it is a ring map on B, which lies in the composite; and where φ sends B
// into B is a subring of B holding l and C, so it is all of B
// (constant_splitting.ConstantChartGenerated).
var FixedTwistActsOnChart = fixedTwistActsOnChartThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistActsOnChart",
	Key:  "prop_aeacfbaffaef392e",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ field_automorphisms(U.ambient, «base», U.functions)",
		},
		Conclusion: "ring_homomorphism(«onChart», «onChart», permutation_map(«twist»)) ∧ " +
			"(∀c:A. " +
			"    c ∈ «constants» ⇒ " +
			"    permutation_map(«twist», c) = " +
			"    monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants))) ∧ " +
			"(∀x:A. " +
			"    x ∈ U.chart ⇒ " +
			"    permutation_map(«twist», x) = permutation_map(s, x) ∧ permutation_map(s, x) ∈ U.chart) ∧ " +
			"(∀y:A. y ∈ «away» ⇒ permutation_map(«twist», y) = y)",
		Abbrev: Abbrev{
			{Name: "base", Text: "field_adjoin(U.ambient, U.constants, {U.parameter})"},
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "composite", Text: "constant_composite(U.ambient, U.functions, «constants»)"},
			{Name: "onComposite", Text: "restrict_ring(field_ring(U.ambient), «composite»)"},
			{Name: "twist", Text: "constant_twist_automorphism(U.ambient, U.constants, U.functions, s)"},
			{Name: "away", Text: "ring_away(field_ring(U.ambient), " +
				"    plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
				"            constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
				"        U.constants, " +
				"        U.parameter, " +
				"        T.generator(s)), " +
				"    polynomial_eval(U.denominator, U.parameter))"},
			{Name: "chart", Text: "constant_chart(field_ring(U.ambient), «constants», U.chart)"},
			{Name: "onChart", Text: "restrict_ring(field_ring(U.ambient), «chart»)"},
			{Name: "keptByTwist", Text: "preimage_on(«chart», permutation_map(«twist»), «chart»)"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		closed, inGroup Fact,
	) {
		good := readFixedTwistModels(models).good
		U := galois_good_open.ReadGoodOpen(arg, good)
		M, k, L, t, C := U.Ambient, U.Constants, U.Functions, U.Parameter, U.Chart
		fieldM := arg.TermAs[FieldOps[A]]("U.ambient")
		R := arg.TermAs[module_record.RingOps[A]]("field_ring(U.ambient)")
		base := arg.TermAs[Set[A]]("«base»")
		constants := arg.TermAs[Set[A]]("«constants»")
		composite := arg.TermAs[Set[A]]("«composite»")
		onComposite := arg.TermAs[module_record.RingOps[A]]("«onComposite»")
		chart := arg.TermAs[Set[A]]("«chart»")
		onChart := arg.TermAs[module_record.RingOps[A]]("«onChart»")
		twist := arg.TermAs[Permutation[A]]("«twist»")
		twistMap := arg.TermAs[Fun[A, A]]("permutation_map(«twist»)")
		data := readFixedTwistChart(arg, models, s, closed, inGroup)
		acts := arg.Conjuncts(
			GroupPremises(
				closed,
				data.regular,
				data.finiteK,
				galois_good_open.GoodOpenParameterIn.Read(good),
				galois_good_open.GoodOpenParameterTranscendental.Read(good),
				galois_good_open.GoodOpenGalois.Read(good),
				inGroup,
				constant_twist.ConstantTwistActs.Read(M).At(k, L, t, s)),
			"the Frobenius lift is an automorphism over L",
			"it is the q-th power on l",
			"the lift of s is an automorphism over l",
			"it is s on L",
			"the twist is an automorphism of the composite over k(t)",
			"it is s on L",
			"it is the q-th power on l",
			"it fixes the twist field")
		automorphism, onL, onConstants, onTwistField := acts[4], acts[5], acts[6], acts[7]
		image := arg.Have(
			"s carries C onto itself",
			"image(permutation_map(s), U.chart) = U.chart",
			By(inGroup, galois_good_open.GoodOpenAutomorphismsKeepChart.Read(good).At(s)))
		keeps := arg.Have(
			"so s keeps C",
			"∀x:A. x ∈ U.chart ⇒ permutation_map(s, x) ∈ U.chart",
			BySets(image))
		ringMap := arg.Have(
			"the twist is a ring map on the composite",
			"ring_homomorphism(«onComposite», «onComposite», permutation_map(«twist»))",
			By(
				M,
				data.subfieldComposite,
				automorphism,
				field.RestrictFieldRing.At(fieldM, composite),
				field_automorphism.AutomorphismRingHomomorphism.Read(M).At(base, composite, twist)))
		intoM := arg.Have(
			"with values in M",
			"ring_homomorphism(«onComposite», field_ring(U.ambient), permutation_map(«twist»))",
			By(
				ringMap,
				data.subfieldComposite,
				field.RingOn.Read(M),
				field.SubfieldSubset.At(fieldM, composite),
				ring_homomorphism.RingHomExtendTarget.At(onComposite, R, twistMap, composite)))
		chartData := arg.Conjuncts(
			arg.Have(
				"the chart is a subring holding l and C",
				"subring(field_ring(U.ambient), «chart») ∧ «constants» ⊆ «chart» ∧ U.chart ⊆ «chart»",
				By(
					data.regular,
					data.subfieldConstants,
					data.kInConstants,
					data.finiteConstants,
					data.ringC,
					data.CInL,
					data.kInC,
					constant_field_extension.ConstantChartRing.Read(M).At(L, k, constants, C))),
			"the chart is a subring of M",
			"it holds l",
			"it holds C")
		subringChart, constantsInChart, CInChart := chartData[0], chartData[1], chartData[2]
		overConstants := arg.Have(
			"the composite is a submodule over l",
			"submodule(restrict_ring(field_ring(U.ambient), «constants»), "+
				"    regular_module(field_ring(U.ambient)), "+
				"    «composite»)",
			By(
				data.subfieldComposite,
				field.SubfieldSubring.Read(M),
				data.constantsInComposite,
				fractional_ideal.SubringSubmodule.Read(M).At(constants, composite)))
		CInComposite := arg.Have(
			"holding C, which lies in L",
			"U.chart ⊆ «composite»",
			BySets(data.CInL, data.LInComposite))
		chartInComposite := arg.Have(
			"so it holds the chart",
			"«chart» ⊆ «composite»",
			By(
				overConstants,
				CInComposite,
				constant_field_extension.ConstantChartLeast.At(R, constants, C, composite)))
		subringInComposite := arg.Have(
			"which is a subring of the composite",
			"subring(«onComposite», «chart»)",
			By(
				subringChart,
				chartInComposite,
				comm_ring.SubringDef.At(onComposite, chart),
				comm_ring.SubringDef.At(R, chart)))
		onChartMap := arg.Have(
			"so the twist is a ring map on the chart",
			"ring_homomorphism(«onChart», field_ring(U.ambient), permutation_map(«twist»))",
			By(
				intoM,
				subringInComposite,
				module_record.RestrictRingTwice.At(R, composite, chart),
				ring_homomorphism.RingHomRestrictSource.At(onComposite, R, twistMap, chart)))
		preimage := arg.Have(
			"the part of the chart it keeps is a subring",
			"subring(«onChart», «keptByTwist»)",
			By(
				onChartMap,
				subringChart,
				ring_homomorphism.RingMapPreimageSubring.At(onChart, R, twistMap, chart)))
		holdsConstants := arg.Have(
			"which holds l, the q-th power keeping l",
			"«constants» ⊆ «keptByTwist»",
			BySets(constantsInChart, onConstants, data.constantsClosed))
		holdsC := arg.Have(
			"and C, where the twist is s",
			"U.chart ⊆ «keptByTwist»",
			BySets(CInChart, data.CInL, onL, keeps))
		cover := arg.Have(
			"so it is the whole chart",
			"«chart» ⊆ «keptByTwist»",
			By(
				data.regular,
				data.subfieldConstants,
				data.kInConstants,
				data.finiteConstants,
				data.ringC,
				data.CInL,
				data.kInC,
				preimage,
				holdsConstants,
				holdsC,
				constant_splitting.ConstantChartGenerated.Read(M).At(
					L, k, constants, C, arg.TermAs[Set[A]]("«keptByTwist»"))))
		into := arg.Have(
			"the twist keeps the chart",
			"∀y:A. y ∈ «chart» ⇒ permutation_map(«twist», y) ∈ «chart»",
			BySets(cover))
		endomorphism := arg.Have(
			"so it is a ring endomorphism of the chart",
			"ring_homomorphism(«onChart», «onChart», permutation_map(«twist»))",
			By(
				onChartMap,
				subringChart,
				into,
				ring_homomorphism.RingHomCorestrict.At(onChart, R, twistMap, chart)))
		onC := arg.Have(
			"on C the twist is s, which keeps C",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ U.chart",
				},
				Conclusion: "permutation_map(«twist», x) = permutation_map(s, x) ∧ permutation_map(s, x) ∈ U.chart",
			},
			BySets(data.CInL, onL, keeps))
		onAway := arg.Have(
			"and the chart with a(t) inverted lies in the twist field, which it fixes",
			"∀y:A. y ∈ «away» ⇒ permutation_map(«twist», y) = y",
			BySets(data.awayInTwist, onTwistField))
		arg.Show(
			"these are the four clauses",
			By(endomorphism, onConstants, onC, onAway))
	}),
})}

// TwistEquationSpreads — let B be the common chart over l, and S a ring between
// k and a function field with the same chart. For a point ψ of B, the equation
// ψ(y)^Q = ψ(φ y), Q = |k|^m, spreads from S to B: y ↦ ψ(y)^Q and y ↦ ψ(φ y)
// are ring maps on B (twisted_count.PointFrobenius, FixedTwistActsOnChart),
// they agree on S by assumption and on l, where e ∣ m - 1 makes the Q-th power
// the q-th power (finite_field.FiniteConstantsShiftedPower), so they agree on B
// (constant_splitting.ConstantChartMapsAgree).
var TwistEquationSpreads = twistEquationSpreadsThm{family.Add(registry.ProofEntry{
	Name: "TwistEquationSpreads",
	Key:  "prop_9f5d6813802cafa4",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A). ∀m:num. ∀K S:set(A). ∀ψ:(A → A). ∀y:A.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
			"0 < m",
			"permutation_order(s) ∣ m - 1",
			"regular_function_field(U.ambient, U.constants, K)",
			"subring(field_ring(U.ambient), S)",
			"S ⊆ K",
			"U.constants ⊆ S",
			"«chartOfS» = «chart»",
			"ψ ∈ «points»",
			"∀x:A. x ∈ S ⇒ «power»(x) = ψ(permutation_map(«twist», x))",
			"y ∈ «chart»",
		},
		Conclusion: "«power»(y) = ψ(permutation_map(«twist», y))",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "twist", Text: "constant_twist_automorphism(U.ambient, U.constants, U.functions, s)"},
			{Name: "chart", Text: "constant_chart(field_ring(U.ambient), «constants», U.chart)"},
			{Name: "chartOfS", Text: "constant_chart(field_ring(U.ambient), «constants», S)"},
			{Name: "onChart", Text: "restrict_ring(field_ring(U.ambient), «chart»)"},
			{Name: "onChartOfS", Text: "restrict_ring(field_ring(U.ambient), «chartOfS»)"},
			{Name: "points", Text: "algebra_points(«onChart», field_ring(U.ambient), «constants», λx:A. x)"},
			{Name: "power", Text: "λv:A. " +
				"    monoid_pow(U.ambient.mul, U.ambient.one, ψ(v), card(U.constants) ^ m)"},
			{Name: "twisted", Text: "λv:A. ψ(permutation_map(«twist», v))"},
			{Name: "whole", Text: "restrict_ring(field_ring(U.ambient), U.ambient.carrier)"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		m *Expr[Nat],
		K, S *Expr[Set[A]],
		ψ *Arrow[A, A],
		y *Expr[A],
		closed, inGroup, positive, divides, regularK, subringS, SInK, kInS, charts, point, onS, yIn Fact,
	) {
		U := galois_good_open.ReadGoodOpen(arg, readFixedTwistModels(models).good)
		M, k := U.Ambient, U.Constants
		R := arg.TermAs[module_record.RingOps[A]]("field_ring(U.ambient)")
		constants := arg.TermAs[Set[A]]("«constants»")
		onChart := arg.TermAs[module_record.RingOps[A]]("«onChart»")
		carrier := arg.TermAs[Set[A]]("U.ambient.carrier")
		identity := arg.TermAs[Fun[A, A]]("λx:A. x")
		twistMap := arg.TermAs[Fun[A, A]]("permutation_map(«twist»)")
		power := arg.TermAs[Fun[A, A]]("«power»")
		twisted := arg.TermAs[Fun[A, A]]("«twisted»")
		size := arg.TermAs[Nat]("card(U.constants)")
		order := arg.TermAs[Nat]("permutation_order(s)")
		data := readFixedTwistChart(arg, models, s, closed, inGroup)
		acts := arg.Conjuncts(
			GroupPremises(closed, inGroup, At(Read(FixedTwistActsOnChart, models), s)),
			"the twist is a ring endomorphism of the chart",
			"it is the q-th power on l",
			"it is s on C",
			"it fixes the chart with a(t) inverted")
		pointData := arg.Conjuncts(
			arg.Have(
				"ψ is a ring map fixing l and vanishing off the chart",
				"ring_homomorphism(«onChart», field_ring(U.ambient), ψ) ∧ "+
					"(∀x:A. x ∈ «constants» ⇒ ψ(x) = x) ∧ "+
					"(∀x:A. x ∉ «chart» ⇒ ψ(x) = U.ambient.zero)",
				By(point, algebra_points.AlgebraPointsMember.At(onChart, R, constants, identity, ψ))),
			"ψ is a ring map",
			"it fixes l",
			"it vanishes off the chart")
		hom, fixes, off := pointData[0], pointData[1], pointData[2]
		twistedMap := arg.Have(
			"y ↦ ψ(φ y) is a ring map on the chart",
			"ring_homomorphism(«onChart», field_ring(U.ambient), «twisted»)",
			By(acts[0], hom, ring_homomorphism.RingHomCompose.At(onChart, onChart, R, twistMap, ψ)))
		fixesK := arg.Have(
			"ψ fixes k, which lies in l",
			"∀x:A. x ∈ U.constants ⇒ ψ(x) = x",
			BySets(data.kInConstants, fixes))
		whole := arg.Have(
			"M is M restricted to its own carrier",
			"«whole» = field_ring(U.ambient)",
			By(module_record.RestrictRingCarrier.At(R)))
		overM := arg.Have(
			"so ψ is a point over k in M",
			"ψ ∈ algebra_points(«onChart», field_ring(U.ambient), U.constants, λx:A. x)",
			By(hom, fixesK, off, algebra_points.AlgebraPointsMember.At(onChart, R, k, identity, ψ)))
		overK := arg.Have(
			"read in that ring",
			"ψ ∈ algebra_points(«onChart», «whole», U.constants, λx:A. x)",
			By(whole, overM))
		carrierInside := arg.Have(
			"the values are taken in M itself, a set inside M",
			"U.ambient.carrier ⊆ U.ambient.carrier",
			BySets())
		powerPoint := arg.Have(
			"so is its Q-th power",
			"«power» ∈ algebra_points(«onChart», «whole», U.constants, λx:A. x)",
			By(
				closed,
				data.subfieldK,
				data.finiteK,
				positive,
				carrierInside,
				overK,
				twisted_count.PointFrobenius.Read(M).At(k, carrier, m, onChart, ψ)))
		powerMap := arg.Have(
			"y ↦ ψ(y)^Q is a ring map on the chart",
			"ring_homomorphism(«onChart», field_ring(U.ambient), «power»)",
			By(whole, powerPoint, algebra_points.AlgebraPointsMember.At(onChart, R, k, identity, power)))
		agreeOnConstants := arg.Have(
			"the two maps agree on l",
			"∀c:A. c ∈ «constants» ⇒ «power»(c) = ψ(permutation_map(«twist», c))",
			Derive(func(d *Argument) {
				c := d.FixAs[A]("c")
				in := d.Assume()
				qth := d.TermAs[A]("monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants))")
				shifted := d.Have(
					"on l the Q-th power is the q-th power",
					"monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants) ^ m) = "+
						"monoid_pow(U.ambient.mul, U.ambient.one, c, card(U.constants))",
					By(
						field.RingOn.Read(M),
						positive,
						divides,
						in,
						finite_field.FiniteConstantsShiftedPower.At(R, size, order, m, c)))
				d.Show(
					"ψ fixes c, and it fixes c^q, which is φ c and lies in l",
					By(shifted, in, fixes.At(c), acts[1].At(c), data.constantsClosed.At(c), fixes.At(qth)))
			}))
		powerOnS := arg.Have(
			"read on the chart of S, y ↦ ψ(y)^Q is a ring map",
			"ring_homomorphism(«onChartOfS», field_ring(U.ambient), «power»)",
			By(charts, powerMap))
		twistedOnS := arg.Have(
			"and so is y ↦ ψ(φ y)",
			"ring_homomorphism(«onChartOfS», field_ring(U.ambient), «twisted»)",
			By(charts, twistedMap))
		yInS := arg.Have(
			"and y lies in it",
			"y ∈ «chartOfS»",
			By(charts, yIn))
		arg.Show(
			"the two maps agree on the chart",
			By(
				regularK,
				data.subfieldConstants,
				data.kInConstants,
				data.finiteConstants,
				subringS,
				SInK,
				kInS,
				powerOnS,
				twistedOnS,
				agreeOnConstants,
				onS,
				yInS,
				constant_splitting.ConstantChartMapsAgree.Read(M).At(K, k, constants, S, R, power, twisted, y)))
	}),
})}

// FixedTwistPointsOfAway — restriction to D is a bijection of W, the points ψ of
// the common chart B with ψ(y)^Q = ψ(φ y), onto the points of D with values in
// F_Q. It is a bijection of all the points of B onto the points of D in M
// (constant_splitting.ConstantPointsInField), and φ fixes D, so on D the equation says
// that ψ takes its values in F_Q; it spreads from D to B (TwistEquationSpreads).
var FixedTwistPointsOfAway = fixedTwistPointsOfAwayThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistPointsOfAway",
	Key:  "prop_5850bcf49416f493",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A). ∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
			"0 < m",
			"permutation_order(s) ∣ m - 1",
		},
		Conclusion: "injective_on(«fixed», «restriction») ∧ " +
			"image(«restriction», «fixed») = «rationalPoints»",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "twist", Text: "constant_twist_automorphism(U.ambient, U.constants, U.functions, s)"},
			{Name: "field", Text: "constant_twist_field(U.ambient, U.constants, U.functions, s)"},
			{Name: "away", Text: "ring_away(field_ring(U.ambient), " +
				"    plane_chart_zero(restrict_ring(field_ring(U.ambient), «field»), " +
				"        U.constants, " +
				"        U.parameter, " +
				"        T.generator(s)), " +
				"    polynomial_eval(U.denominator, U.parameter))"},
			{Name: "chart", Text: "constant_chart(field_ring(U.ambient), «constants», U.chart)"},
			{Name: "onChart", Text: "restrict_ring(field_ring(U.ambient), «chart»)"},
			{Name: "points", Text: "algebra_points(«onChart», field_ring(U.ambient), «constants», λx:A. x)"},
			{Name: "fixed", Text: "{ψ:A → A | " +
				"    ψ ∈ «points» ∧ " +
				"    (∀y:A. " +
				"        y ∈ «chart» ⇒ " +
				"        monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
				"        ψ(permutation_map(«twist», y)))}"},
			{Name: "restriction", Text: "λψ:A → A. λx:A. COND(x ∈ «away», ψ(x), U.ambient.zero)"},
			{Name: "onAway", Text: "restrict_ring(field_ring(U.ambient), «away»)"},
			{Name: "rational", Text: "finite_constants(field_ring(U.ambient), card(U.constants), m)"},
			{Name: "pointsInM", Text: "algebra_points(«onAway», field_ring(U.ambient), U.constants, λx:A. x)"},
			{Name: "rationalPoints", Text: "algebra_points(«onAway», " +
				"    restrict_ring(field_ring(U.ambient), «rational»), " +
				"    U.constants, " +
				"    λx:A. x)"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		m *Expr[Nat],
		closed, inGroup, positive, divides Fact,
	) {
		U := galois_good_open.ReadGoodOpen(arg, readFixedTwistModels(models).good)
		M, k := U.Ambient, U.Constants
		R := arg.TermAs[module_record.RingOps[A]]("field_ring(U.ambient)")
		twistField := arg.TermAs[Set[A]]("«field»")
		constants := arg.TermAs[Set[A]]("«constants»")
		away := arg.TermAs[Set[A]]("«away»")
		onChart := arg.TermAs[module_record.RingOps[A]]("«onChart»")
		onAway := arg.TermAs[module_record.RingOps[A]]("«onAway»")
		rational := arg.TermAs[Set[A]]("«rational»")
		points := arg.TermAs[Set[Fun[A, A]]]("«points»")
		fixed := arg.TermAs[Set[Fun[A, A]]]("«fixed»")
		pointsInM := arg.TermAs[Set[Fun[A, A]]]("«pointsInM»")
		rationalPoints := arg.TermAs[Set[Fun[A, A]]]("«rationalPoints»")
		restriction := arg.TermAs[Fun[Fun[A, A], Fun[A, A]]]("«restriction»")
		identity := arg.TermAs[Fun[A, A]]("λx:A. x")
		size := arg.TermAs[Nat]("card(U.constants)")
		data := readFixedTwistChart(arg, models, s, closed, inGroup)
		acts := arg.Conjuncts(
			GroupPremises(closed, inGroup, At(Read(FixedTwistActsOnChart, models), s)),
			"the twist is a ring endomorphism of the chart",
			"it is the q-th power on l",
			"it is s on C",
			"it fixes D")
		subfieldRational := arg.Have(
			"F_Q is a subfield of M",
			"subfield(U.ambient, «rational»)",
			By(
				closed,
				data.subfieldK,
				data.finiteK,
				positive,
				finite_field.FiniteConstantsSubfield.Read(M).At(k, m)))
		subringRational := arg.Have(
			"so a subring",
			"subring(field_ring(U.ambient), «rational»)",
			By(subfieldRational, field.SubfieldSubring.Read(M)))
		awayIsChart := arg.Have(
			"D lies in the chart of D",
			"«away» ⊆ constant_chart(field_ring(U.ambient), «constants», «away»)",
			By(
				data.regularTwist,
				data.subfieldConstants,
				data.kInConstants,
				data.finiteConstants,
				data.ringAway,
				data.awayInTwist,
				data.kInAway,
				constant_field_extension.ConstantChartRing.Read(M).At(twistField, k, constants, away)))
		awayInChart := arg.Have(
			"which is the common chart",
			"«away» ⊆ «chart»",
			By(data.charts, awayIsChart))
		bijection := arg.Conjuncts(
			arg.Have(
				"restriction is a bijection of the points of that chart onto the points of D in M",
				"injective_on(«points», «restriction») ∧ image(«restriction», «points») = «pointsInM»",
				By(
					M,
					data.charts,
					data.regularTwist,
					data.subfieldConstants,
					data.kInConstants,
					data.finiteConstants,
					data.ringAway,
					data.kInAway,
					data.awayInTwist,
					constant_splitting.ConstantPointsInField.Read(M).At(twistField, k, constants, away))),
			"restriction is one-to-one on the points",
			"their restrictions are the points of D in M")
		retarget := arg.Have(
			"a point of D in F_Q is a point of D in M with values in F_Q",
			"∀e:(A → A). e ∈ «rationalPoints» ⇔ e ∈ «pointsInM» ∧ (∀x:A. x ∈ «away» ⇒ e(x) ∈ «rational»)",
			arg.ForEach(func(e *Expr[Fun[A, A]]) Action {
				return By(
					subringRational,
					field.RingOn.Read(M),
					algebra_points.AlgebraPointsInSubring.At(R, onAway, k, identity, e, rational))
			}))
		fixedInPoints := arg.Have(
			"W lies among the points of the chart",
			"«fixed» ⊆ «points»",
			BySets())
		rationalInM := arg.Have(
			"and the points in F_Q among those in M",
			"«rationalPoints» ⊆ «pointsInM»",
			BySets(retarget))
		inside := arg.Have(
			"the restrictions lie among the points of D in M",
			"image(«restriction», «points») ⊆ «pointsInM»",
			BySets(bijection[1]))
		restrictions := arg.Have(
			"each of them",
			"∀ψ:(A → A). ψ ∈ «points» ⇒ «restriction»(ψ) ∈ «pointsInM»",
			By(inside, set_image.ImageSubsetIff.At(restriction, points, pointsInM)))
		matches := arg.Have(
			"a point lies in W exactly as its restriction has values in F_Q",
			"∀ψ:(A → A). ψ ∈ «points» ⇒ (ψ ∈ «fixed» ⇔ «restriction»(ψ) ∈ «rationalPoints»)",
			Derive(func(d *Argument) {
				ψ := d.FixAs[Fun[A, A]]("ψ")
				point := d.Assume()
				restricted := d.TermAs[Fun[A, A]]("«restriction»(ψ)")
				hom := d.Have(
					"ψ is a ring map on the chart",
					"ring_homomorphism(«onChart», field_ring(U.ambient), ψ)",
					By(point, algebra_points.AlgebraPointsMember.At(onChart, R, constants, identity, ψ)))
				below := d.Have(
					"its restriction is a point of D in M",
					"«restriction»(ψ) ∈ «pointsInM»",
					By(point, restrictions.At(ψ)))
				onValues := d.Have(
					"on D the equation says ψ has values in F_Q, as φ fixes D",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ «away»"},
						Conclusion: "ψ(x) ∈ «rational» ⇔ " +
							"monoid_pow(U.ambient.mul, U.ambient.one, ψ(x), card(U.constants) ^ m) = " +
							"ψ(permutation_map(«twist», x))",
					},
					Derive(func(e *Argument) {
						x := e.FixAs[A]("x")
						inAway := e.Assume()
						inChart := e.Have(
							"x lies in the chart",
							"x ∈ «chart»",
							BySets(inAway, awayInChart))
						value := e.Have(
							"so ψ(x) lies in M",
							"ψ(x) ∈ U.ambient.carrier",
							By(inChart, ring_homomorphism.MapIn.Read(hom)))
						e.Show(
							"F_Q is the points of M the Q-th power fixes, and φ x = x",
							BySets(value, acts[3].At(x), inAway, finite_field.FiniteConstantsDef.At(R, size, m)))
					}))
				d.Iff()
				d.Forward(
					"a point of W has values in F_Q on D",
					func(e *Argument, inFixed Fact) {
						equation := e.Have(
							"ψ satisfies the equation on the chart",
							Statement{
								Binders: "∀y:A.",
								Hypotheses: []string{
									"y ∈ «chart»",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», y))",
							},
							BySets(inFixed))
						values := e.Have(
							"so its restriction has values in F_Q",
							"∀x:A. x ∈ «away» ⇒ «restriction»(ψ, x) ∈ «rational»",
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inAway := f.Assume()
								inChart := f.Have(
									"x lies in the chart",
									"x ∈ «chart»",
									BySets(inAway, awayInChart))
								f.Show(
									"the equation at x",
									By(inAway, onValues.At(x), equation.At(x), inChart))
							}))
						e.Show(
							"so it is a point of D in F_Q",
							By(below, values, retarget.At(restricted)))
					})
				d.Backward(
					"a point with values in F_Q on D satisfies the equation on the chart",
					func(e *Argument, inRational Fact) {
						values := e.Have(
							"its restriction has values in F_Q",
							"∀x:A. x ∈ «away» ⇒ «restriction»(ψ, x) ∈ «rational»",
							By(inRational, retarget.At(restricted)))
						onA := e.Have(
							"so the equation holds on D",
							Statement{
								Binders: "∀x:A.",
								Hypotheses: []string{
									"x ∈ «away»",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(x), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», x))",
							},
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inAway := f.Assume()
								f.Show(
									"the value at x lies in F_Q",
									By(inAway, onValues.At(x), values.At(x)))
							}))
						everywhere := e.Have(
							"and spreads to the chart",
							Statement{
								Binders: "∀y:A.",
								Hypotheses: []string{
									"y ∈ «chart»",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», y))",
							},
							Derive(func(f *Argument) {
								y := f.FixAs[A]("y")
								inChart := f.Assume()
								f.Show(
									"by TwistEquationSpreads at D",
									By(
										closed,
										inGroup,
										positive,
										divides,
										data.regularTwist,
										data.ringAway,
										data.awayInTwist,
										data.kInAway,
										data.charts,
										point,
										onA,
										inChart,
										At(Read(TwistEquationSpreads, models), s, m, twistField, away, ψ, y)))
							}))
						e.Show(
							"which puts ψ in W",
							BySets(point, everywhere))
					})
			}))
		arg.Show(
			"so restriction is a bijection of W onto the points in F_Q",
			By(
				bijection[0],
				bijection[1],
				fixedInPoints,
				rationalInM,
				matches,
				set_image.BijectionRestricts.At(restriction, points, fixed, pointsInM, rationalPoints)))
	}),
})}

// FixedTwistPointsOfGoodOpen — restriction to C is a bijection of W onto the
// twisted evaluations of C. It is a bijection of all the points of B onto the
// points of C in M (constant_splitting.ConstantPointsInField), φ is s on C, so the
// equation of W on C is the twist equation, and it spreads from C to B
// (TwistEquationSpreads). A point of W takes D into F_Q, as φ fixes D, so it takes
// B, the chart of D, into the algebraic closure of k, which holds F_Q and l
// (constant_splitting.ConstantPointValues): its restriction is a geometric point of C.
var FixedTwistPointsOfGoodOpen = fixedTwistPointsOfGoodOpenThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistPointsOfGoodOpen",
	Key:  "prop_1674ace89c624c04",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A). ∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
			"0 < m",
			"permutation_order(s) ∣ m - 1",
		},
		Conclusion: "injective_on(«fixed», «restriction») ∧ image(«restriction», «fixed») = «twisted»",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "twist", Text: "constant_twist_automorphism(U.ambient, U.constants, U.functions, s)"},
			{Name: "field", Text: "constant_twist_field(U.ambient, U.constants, U.functions, s)"},
			{Name: "away", Text: "ring_away(field_ring(U.ambient), " +
				"    plane_chart_zero(restrict_ring(field_ring(U.ambient), «field»), " +
				"        U.constants, " +
				"        U.parameter, " +
				"        T.generator(s)), " +
				"    polynomial_eval(U.denominator, U.parameter))"},
			{Name: "chart", Text: "constant_chart(field_ring(U.ambient), «constants», U.chart)"},
			{Name: "chartOfAway", Text: "constant_chart(field_ring(U.ambient), «constants», «away»)"},
			{Name: "onChart", Text: "restrict_ring(field_ring(U.ambient), «chart»)"},
			{Name: "points", Text: "algebra_points(«onChart», field_ring(U.ambient), «constants», λx:A. x)"},
			{Name: "pointsOfAway", Text: "algebra_points( " +
				"    restrict_ring(field_ring(U.ambient), «chartOfAway»), " +
				"    field_ring(U.ambient), " +
				"    «constants», " +
				"    λx:A. x)"},
			{Name: "fixed", Text: "{ψ:A → A | " +
				"    ψ ∈ «points» ∧ " +
				"    (∀y:A. " +
				"        y ∈ «chart» ⇒ " +
				"        monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
				"        ψ(permutation_map(«twist», y)))}"},
			{Name: "restriction", Text: "λψ:A → A. λx:A. COND(x ∈ U.chart, ψ(x), U.ambient.zero)"},
			{Name: "onC", Text: "restrict_ring(field_ring(U.ambient), U.chart)"},
			{Name: "rational", Text: "finite_constants(field_ring(U.ambient), card(U.constants), m)"},
			{Name: "pointsInM", Text: "algebra_points(«onC», field_ring(U.ambient), U.constants, λx:A. x)"},
			{Name: "twisted", Text: "twisted_evaluations(U.ambient, " +
				"    U.constants, " +
				"    U.chart, " +
				"    card(U.constants) ^ m, " +
				"    s)"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		m *Expr[Nat],
		closed, inGroup, positive, divides Fact,
	) {
		U := galois_good_open.ReadGoodOpen(arg, readFixedTwistModels(models).good)
		M, k, L, C := U.Ambient, U.Constants, U.Functions, U.Chart
		fieldM := arg.TermAs[FieldOps[A]]("U.ambient")
		R := arg.TermAs[module_record.RingOps[A]]("field_ring(U.ambient)")
		twistField := arg.TermAs[Set[A]]("«field»")
		constants := arg.TermAs[Set[A]]("«constants»")
		away := arg.TermAs[Set[A]]("«away»")
		chartOfAway := arg.TermAs[Set[A]]("«chartOfAway»")
		closure := arg.TermAs[Set[A]]("algebraic_elements(U.ambient, U.constants)")
		order := arg.TermAs[Nat]("permutation_order(s)")
		onChart := arg.TermAs[module_record.RingOps[A]]("«onChart»")
		onC := arg.TermAs[module_record.RingOps[A]]("«onC»")
		points := arg.TermAs[Set[Fun[A, A]]]("«points»")
		fixed := arg.TermAs[Set[Fun[A, A]]]("«fixed»")
		pointsInM := arg.TermAs[Set[Fun[A, A]]]("«pointsInM»")
		twisted := arg.TermAs[Set[Fun[A, A]]]("«twisted»")
		restriction := arg.TermAs[Fun[Fun[A, A], Fun[A, A]]]("«restriction»")
		identity := arg.TermAs[Fun[A, A]]("λx:A. x")
		size := arg.TermAs[Nat]("card(U.constants)")
		data := readFixedTwistChart(arg, models, s, closed, inGroup)
		acts := arg.Conjuncts(
			GroupPremises(closed, inGroup, At(Read(FixedTwistActsOnChart, models), s)),
			"the twist is a ring endomorphism of the chart",
			"it is the q-th power on l",
			"it is s on C",
			"it fixes D")
		closureField := arg.Conjuncts(
			GroupPremises(data.subfieldK, algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)),
			"the algebraic points form a subfield",
			"they hold k")
		rationalInClosure := arg.Have(
			"they hold F_Q",
			"«rational» ⊆ algebraic_elements(U.ambient, U.constants)",
			By(data.subfieldK, data.finiteK, positive, finite_field.FiniteConstantsInClosure.Read(M).At(k, m)))
		constantsInClosure := arg.Have(
			"and l",
			"«constants» ⊆ algebraic_elements(U.ambient, U.constants)",
			By(
				data.subfieldK,
				data.finiteK,
				data.positiveOrder,
				finite_field.FiniteConstantsInClosure.Read(M).At(k, order)))
		subringClosure := arg.Have(
			"so they form a subring",
			"subring(field_ring(U.ambient), algebraic_elements(U.ambient, U.constants))",
			By(closureField[0], field.SubfieldSubring.Read(M)))
		CInChart := arg.Have(
			"C lies in the chart",
			"U.chart ⊆ «chart»",
			By(
				data.regular,
				data.subfieldConstants,
				data.kInConstants,
				data.finiteConstants,
				data.ringC,
				data.CInL,
				data.kInC,
				constant_field_extension.ConstantChartRing.Read(M).At(L, k, constants, C)))
		awayInChart := arg.Have(
			"and so does D",
			"«away» ⊆ «chart»",
			By(
				data.charts,
				data.regularTwist,
				data.subfieldConstants,
				data.kInConstants,
				data.finiteConstants,
				data.ringAway,
				data.awayInTwist,
				data.kInAway,
				constant_field_extension.ConstantChartRing.Read(M).At(twistField, k, constants, away)))
		bijection := arg.Conjuncts(
			arg.Have(
				"restriction is a bijection of the points of the chart onto the points of C in M",
				"injective_on(«points», «restriction») ∧ image(«restriction», «points») = «pointsInM»",
				By(
					M,
					data.regular,
					data.subfieldConstants,
					data.kInConstants,
					data.finiteConstants,
					data.ringC,
					data.kInC,
					data.CInL,
					constant_splitting.ConstantPointsInField.Read(M).At(L, k, constants, C))),
			"restriction is one-to-one on the points",
			"their restrictions are the points of C in M")
		inside := arg.Have(
			"the restrictions lie among the points of C in M",
			"image(«restriction», «points») ⊆ «pointsInM»",
			BySets(bijection[1]))
		restrictions := arg.Have(
			"each of them",
			"∀ψ:(A → A). ψ ∈ «points» ⇒ «restriction»(ψ) ∈ «pointsInM»",
			By(inside, set_image.ImageSubsetIff.At(restriction, points, pointsInM)))
		evaluations := arg.Have(
			"a geometric point of C is a point of C in M with values in the closure",
			"∀e:(A → A). "+
				"    e ∈ geometric_evaluation_points(U.ambient, U.constants, U.chart) ⇔ "+
				"    e ∈ «pointsInM» ∧ (∀x:A. x ∈ U.chart ⇒ e(x) ∈ algebraic_elements(U.ambient, U.constants))",
			arg.ForEach(func(e *Expr[Fun[A, A]]) Action {
				return By(
					subringClosure,
					field.RingOn.Read(M),
					galois_good_open.GeometricEvaluationPointsDef.At(fieldM, k, C),
					algebra_points.AlgebraPointsInSubring.At(R, onC, k, identity, e, closure))
			}))
		twistedMember := arg.Have(
			"a twisted evaluation is a geometric point of C whose "+
				"Q-th powers on C are its values at the images under s",
			"∀e:(A → A). "+
				"    e ∈ «twisted» ⇔ "+
				"    e ∈ geometric_evaluation_points(U.ambient, U.constants, U.chart) ∧ "+
				"    (∀x:A. "+
				"        x ∈ U.chart ⇒ "+
				"        monoid_pow(U.ambient.mul, U.ambient.one, e(x), card(U.constants) ^ m) = "+
				"        e(permutation_map(s, x)))",
			BySets(
				twisted_count.TwistedEvaluationsDef.At(fieldM, k, C, arg.TermAs[Nat]("card(U.constants) ^ m"), s)))
		fixedInPoints := arg.Have(
			"W lies among the points of the chart",
			"«fixed» ⊆ «points»",
			BySets())
		twistedInM := arg.Have(
			"and the twisted evaluations among the points of C in M",
			"«twisted» ⊆ «pointsInM»",
			BySets(evaluations, twistedMember))
		matches := arg.Have(
			"a point lies in W exactly as its restriction is a twisted evaluation",
			"∀ψ:(A → A). ψ ∈ «points» ⇒ (ψ ∈ «fixed» ⇔ «restriction»(ψ) ∈ «twisted»)",
			Derive(func(d *Argument) {
				ψ := d.FixAs[Fun[A, A]]("ψ")
				point := d.Assume()
				restricted := d.TermAs[Fun[A, A]]("«restriction»(ψ)")
				hom := d.Have(
					"ψ is a ring map on the chart",
					"ring_homomorphism(«onChart», field_ring(U.ambient), ψ)",
					By(point, algebra_points.AlgebraPointsMember.At(onChart, R, constants, identity, ψ)))
				below := d.Have(
					"its restriction is a point of C in M",
					"«restriction»(ψ) ∈ «pointsInM»",
					By(point, restrictions.At(ψ)))
				onValues := d.Have(
					"on C the restriction is ψ, s keeps C, and φ is s there",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ U.chart"},
						Conclusion: "«restriction»(ψ, x) = ψ(x) ∧ " +
							"«restriction»(ψ, permutation_map(s, x)) = ψ(permutation_map(«twist», x))",
					},
					Derive(func(e *Argument) {
						x := e.FixAs[A]("x")
						inC := e.Assume()
						e.Show(
							"both restrictions take their first branch",
							By(inC, acts[2].At(x)))
					}))
				d.Iff()
				d.Forward(
					"a point of W restricts to a twisted evaluation",
					func(e *Argument, inFixed Fact) {
						equation := e.Have(
							"ψ satisfies the equation on the chart",
							Statement{
								Binders: "∀y:A.",
								Hypotheses: []string{
									"y ∈ «chart»",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», y))",
							},
							BySets(inFixed))
						intoClosure := e.Have(
							"ψ takes D into the closure: φ fixes D, so ψ takes it into F_Q",
							"∀x:A. x ∈ «away» ⇒ ψ(x) ∈ algebraic_elements(U.ambient, U.constants)",
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inAway := f.Assume()
								inChart := f.Have(
									"x lies in the chart",
									"x ∈ «chart»",
									BySets(inAway, awayInChart))
								value := f.Have(
									"so ψ(x) lies in M",
									"ψ(x) ∈ U.ambient.carrier",
									By(inChart, ring_homomorphism.MapIn.Read(hom)))
								inRational := f.Have(
									"and the Q-th power fixes it",
									"ψ(x) ∈ «rational»",
									BySets(
										value,
										inAway,
										inChart,
										equation.At(x),
										acts[3].At(x),
										finite_field.FiniteConstantsDef.At(R, size, m)))
								f.Show(
									"F_Q lies in the closure",
									BySets(inRational, rationalInClosure))
							}))
						onAway := e.Have(
							"that is, its image",
							"image(ψ, «away») ⊆ algebraic_elements(U.ambient, U.constants)",
							By(intoClosure, set_image.ImageSubsetIff.At(ψ, away, closure)))
						pointOfAway := e.Have(
							"ψ is a point of the chart of D",
							"ψ ∈ «pointsOfAway»",
							By(data.charts, point))
						onChartOfAway := e.Have(
							"so it takes that chart into the closure",
							"image(ψ, «chartOfAway») ⊆ algebraic_elements(U.ambient, U.constants)",
							By(
								data.regularTwist,
								data.subfieldConstants,
								data.kInConstants,
								data.finiteConstants,
								data.ringAway,
								data.kInAway,
								data.awayInTwist,
								closureField[0],
								constantsInClosure,
								pointOfAway,
								onAway,
								constant_splitting.ConstantPointValues.Read(M).At(twistField, k, constants, away, closure, ψ)))
						valuesOnChart := e.Have(
							"which is to say, point by point",
							"∀y:A. y ∈ «chartOfAway» ⇒ ψ(y) ∈ algebraic_elements(U.ambient, U.constants)",
							By(onChartOfAway, set_image.ImageSubsetIff.At(ψ, chartOfAway, closure)))
						values := e.Have(
							"so the restriction of ψ has values in the closure",
							"∀x:A. x ∈ U.chart ⇒ «restriction»(ψ, x) ∈ algebraic_elements(U.ambient, U.constants)",
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inC := f.Assume()
								inChart := f.Have(
									"x lies in the chart of D, the common chart",
									"x ∈ «chartOfAway»",
									BySets(inC, CInChart, data.charts))
								f.Show(
									"on C the restriction is ψ",
									By(inC, inChart, valuesOnChart.At(x)))
							}))
						onCEquation := e.Have(
							"and satisfies the twist equation",
							Statement{
								Binders:    "∀x:A.",
								Hypotheses: []string{"x ∈ U.chart"},
								Conclusion: "monoid_pow(U.ambient.mul, " +
									"    U.ambient.one, " +
									"    «restriction»(ψ, x), " +
									"    card(U.constants) ^ m) = " +
									"«restriction»(ψ, permutation_map(s, x))",
							},
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inC := f.Assume()
								inChart := f.Have(
									"x lies in the chart",
									"x ∈ «chart»",
									BySets(inC, CInChart))
								f.Show(
									"the equation at x",
									By(inC, inChart, onValues.At(x), equation.At(x)))
							}))
						e.Show(
							"so it is a twisted evaluation",
							BySets(below, values, onCEquation, evaluations.At(restricted), twistedMember.At(restricted)))
					})
				d.Backward(
					"a point restricting to a twisted evaluation satisfies the equation on the chart",
					func(e *Argument, inTwisted Fact) {
						twistEquation := e.Have(
							"its restriction satisfies the twist equation",
							Statement{
								Binders: "∀x:A.",
								Hypotheses: []string{
									"x ∈ U.chart",
								},
								Conclusion: "monoid_pow(U.ambient.mul, " +
									"    U.ambient.one, " +
									"    «restriction»(ψ, x), " +
									"    card(U.constants) ^ m) = " +
									"«restriction»(ψ, permutation_map(s, x))",
							},
							BySets(inTwisted, twistedMember.At(restricted)))
						onCEquation := e.Have(
							"so the equation holds on C",
							Statement{
								Binders: "∀x:A.",
								Hypotheses: []string{
									"x ∈ U.chart",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(x), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», x))",
							},
							Derive(func(f *Argument) {
								x := f.FixAs[A]("x")
								inC := f.Assume()
								f.Show(
									"the twist equation at x",
									By(inC, onValues.At(x), twistEquation.At(x)))
							}))
						everywhere := e.Have(
							"and spreads to the chart",
							Statement{
								Binders: "∀y:A.",
								Hypotheses: []string{
									"y ∈ «chart»",
								},
								Conclusion: "monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
									"ψ(permutation_map(«twist», y))",
							},
							Derive(func(f *Argument) {
								y := f.FixAs[A]("y")
								inChart := f.Assume()
								f.Show(
									"by TwistEquationSpreads at C",
									By(
										closed,
										inGroup,
										positive,
										divides,
										data.regular,
										data.ringC,
										data.CInL,
										data.kInC,
										point,
										onCEquation,
										inChart,
										At(Read(TwistEquationSpreads, models), s, m, L, C, ψ, y)))
							}))
						e.Show(
							"which puts ψ in W",
							BySets(point, everywhere))
					})
			}))
		arg.Show(
			"so restriction is a bijection of W onto the twisted evaluations",
			By(
				bijection[0],
				bijection[1],
				fixedInPoints,
				twistedInM,
				matches,
				set_image.BijectionRestricts.At(restriction, points, fixed, pointsInM, twisted)))
	}),
})}

// FixedTwistPointCorrespondence — the points of D, the affine chart of the twist
// field with a(t) inverted, in the field of Q = |k|^m elements are as many as the
// twisted evaluations of C at Q, when the order of s divides m - 1. Both are in
// bijection with W, the points ψ of the common chart of D and C over l with
// ψ(y)^Q = ψ(φ y): restriction to D and restriction to C are the two bijections
// (FixedTwistPointsOfAway, FixedTwistPointsOfGoodOpen), and the twisted
// evaluations are finitely many (twisted_count.TwistedEvaluationsFinite), so W is finite.
var FixedTwistPointCorrespondence = fixedTwistPointCorrespondenceThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistPointCorrespondence",
	Key:  "prop_6d916c6f730a6280",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A). ∀m:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
			"0 < m",
			"permutation_order(s) ∣ m - 1",
		},
		Conclusion: "card(algebra_points(restrict_ring(field_ring(U.ambient), " +
			"            ring_away(field_ring(U.ambient), " +
			"                plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
			"                        constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
			"                    U.constants, " +
			"                    U.parameter, " +
			"                    T.generator(s)), " +
			"                polynomial_eval(U.denominator, U.parameter))), " +
			"        restrict_ring(field_ring(U.ambient), " +
			"            finite_constants(field_ring(U.ambient), card(U.constants), m)), " +
			"        U.constants, " +
			"        λx:A. x)) = " +
			"twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s)",
		Abbrev: Abbrev{
			{Name: "constants", Text: "finite_constants(field_ring(U.ambient), " +
				"    card(U.constants), " +
				"    permutation_order(s))"},
			{Name: "twist", Text: "constant_twist_automorphism(U.ambient, U.constants, U.functions, s)"},
			{Name: "away", Text: "ring_away(field_ring(U.ambient), " +
				"    plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
				"            constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
				"        U.constants, " +
				"        U.parameter, " +
				"        T.generator(s)), " +
				"    polynomial_eval(U.denominator, U.parameter))"},
			{Name: "chart", Text: "constant_chart(field_ring(U.ambient), «constants», U.chart)"},
			{Name: "points", Text: "algebra_points(restrict_ring(field_ring(U.ambient), «chart»), " +
				"    field_ring(U.ambient), " +
				"    «constants», " +
				"    λx:A. x)"},
			{Name: "fixed", Text: "{ψ:A → A | " +
				"    ψ ∈ «points» ∧ " +
				"    (∀y:A. " +
				"        y ∈ «chart» ⇒ " +
				"        monoid_pow(U.ambient.mul, U.ambient.one, ψ(y), card(U.constants) ^ m) = " +
				"        ψ(permutation_map(«twist», y)))}"},
			{Name: "restrictionToAway", Text: "λψ:A → A. λx:A. COND(x ∈ «away», ψ(x), U.ambient.zero)"},
			{Name: "restrictionToC", Text: "λψ:A → A. λx:A. COND(x ∈ U.chart, ψ(x), U.ambient.zero)"},
			{Name: "rationalPoints", Text: "algebra_points(restrict_ring(field_ring(U.ambient), «away»), " +
				"    restrict_ring(field_ring(U.ambient), " +
				"        finite_constants(field_ring(U.ambient), card(U.constants), m)), " +
				"    U.constants, " +
				"    λx:A. x)"},
			{Name: "twisted", Text: "twisted_evaluations(U.ambient, " +
				"    U.constants, " +
				"    U.chart, " +
				"    card(U.constants) ^ m, " +
				"    s)"},
		},
	}, func(
		arg *Argument,
		models Fact,
		s *Expr[Permutation[A]],
		m *Expr[Nat],
		closed, inGroup, positive, divides Fact,
	) {
		good := readFixedTwistModels(models).good
		U := galois_good_open.ReadGoodOpen(arg, good)
		k, C := U.Constants, U.Chart
		fieldM := arg.TermAs[FieldOps[A]]("U.ambient")
		fixed := arg.TermAs[Set[Fun[A, A]]]("«fixed»")
		toAway := arg.TermAs[Fun[Fun[A, A], Fun[A, A]]]("«restrictionToAway»")
		toC := arg.TermAs[Fun[Fun[A, A], Fun[A, A]]]("«restrictionToC»")
		power := arg.TermAs[Nat]("card(U.constants) ^ m")
		ofAway := arg.Conjuncts(
			GroupPremises(
				closed,
				inGroup,
				positive,
				divides,
				At(Read(FixedTwistPointsOfAway, models), s, m)),
			"restriction to D is one-to-one on W",
			"it carries W onto the points of D in F_Q")
		ofC := arg.Conjuncts(
			GroupPremises(
				closed,
				inGroup,
				positive,
				divides,
				At(Read(FixedTwistPointsOfGoodOpen, models), s, m)),
			"restriction to C is one-to-one on W",
			"it carries W onto the twisted evaluations")
		finiteTwisted := arg.Have(
			"the twisted evaluations are finitely many",
			"finite(«twisted»)",
			By(closed, positive, inGroup, At(Read(twisted_count.TwistedEvaluationsFinite, good), m, s)))
		finiteFixed := arg.Have(
			"so W is finite, restriction to C being one-to-one on it",
			"finite(«fixed»)",
			By(ofC[0], ofC[1], finiteTwisted, finite_set.FiniteImageInjEq.At(toC, fixed)))
		countAway := arg.Have(
			"W has as many members as the points of D in F_Q",
			"card(«rationalPoints») = card(«fixed»)",
			By(ofAway[0], ofAway[1], finiteFixed, cardinality.CardImageInj.At(toAway, fixed)))
		countC := arg.Have(
			"and as the twisted evaluations",
			"card(«twisted») = card(«fixed»)",
			By(ofC[0], ofC[1], finiteFixed, cardinality.CardImageInj.At(toC, fixed)))
		arg.Show(
			"so the two counts agree",
			By(countAway, countC, twisted_count.TwistedEvaluationCountDef.At(fieldM, k, C, power, s)))
	}),
})}
