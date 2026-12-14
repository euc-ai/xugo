package fixed_twist_models

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/algebra_point_bounds"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/constant_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_point_count"
	"github.com/euc-ai/xugo/library/proofs/scheme/galois_good_open"
	"github.com/euc-ai/xugo/library/proofs/scheme/plane_model"
	"github.com/euc-ai/xugo/library/proofs/scheme/rational_point_bound"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// FixedTwistModelUpperBound — one twist of fixed models obeys the square-field
// bound: for s in the group there are constants B and Q₀ such that, for m > 0
// with the order e(s) of s dividing m - 1, |k|^m = r² and Q₀ ≤ |k|^m, the
// twisted count of the chart C at |k|^m is at most |k|^m + B·r. The model of
// the twist field gives B and Q₀
// (rational_point_bound.IntegralPlaneModelSquareFieldUpperBound), and l, the
// field of |k|^m elements, is one of the fields that bound speaks of. The
// twisted count is the number of points in l of the chart with a(t) inverted
// (FixedTwistPointCorrespondence), and inverting the unit a(t) adds no points
// to the chart, which has finitely many
// (algebra_point_bounds.AlgebraPointsAwayCardLe).
var FixedTwistModelUpperBound = fixedTwistModelUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistModelUpperBound",
	Key:  "prop_433972d8fcded5d8",
	Build: family.Theorem(Statement{
		Binders: "∀T:fixed_twist_models(A). ∀s:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
		},
		Conclusion: "∃B Q₀:num. ∀m r:num. " +
			"    0 < m ∧ " +
			"    permutation_order(s) ∣ m - 1 ∧ " +
			"    card(U.constants) ^ m = r * r ∧ " +
			"    Q₀ ≤ card(U.constants) ^ m ⇒ " +
			"    twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s) ≤ " +
			"    card(U.constants) ^ m + B * r",
		Abbrev: Abbrev{
			{Name: "chart", Text: "plane_chart_zero(restrict_ring(field_ring(U.ambient), " +
				"        constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
				"    U.constants, " +
				"    U.parameter, " +
				"    T.generator(s))"},
			{Name: "overlap", Text: "ring_away(restrict_ring(field_ring(U.ambient), " +
				"        constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
				"    «chart», " +
				"    U.parameter)"},
			{Name: "secondChart", Text: "plane_chart_one( " +
				"    restrict_field(U.ambient, constant_twist_field(U.ambient, U.constants, U.functions, s)), " +
				"    U.constants, " +
				"    U.parameter, " +
				"    T.generator(s), " +
				"    T.weight(s))"},
			{Name: "polynomialsInTwist", Text: "polynomial_image(field_ring(restrict_field(U.ambient, " +
				"            constant_twist_field(U.ambient, U.constants, U.functions, s))), " +
				"    U.constants, " +
				"    U.parameter)"},
			{Name: "points", Text: "λX:set(A). λl:set(A). " +
				"    algebra_points(restrict_ring(field_ring(U.ambient), X), " +
				"        restrict_ring(field_ring(U.ambient), l), " +
				"        U.constants, " +
				"        λx:A. x)"},
		},
	},
		func(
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
			twist := arg.TermAs[Set[A]]("constant_twist_field(U.ambient, U.constants, U.functions, s)")
			chart := arg.TermAs[Set[A]]("«chart»")
			secondChart := arg.TermAs[Set[A]]("«secondChart»")
			overlap := arg.TermAs[Set[A]]("«overlap»")
			value := arg.TermAs[A]("polynomial_eval(U.denominator, U.parameter)")
			finiteK := galois_good_open.GoodOpenConstantsFinite.Read(good)
			subfieldTwist := arg.Have(
				"the twist field is a subfield, a regular function field over k by descent",
				"subfield(U.ambient, constant_twist_field(U.ambient, U.constants, U.functions, s))",
				By(
					M,
					closed,
					galois_good_open.GoodOpenRegular.Read(good),
					finiteK,
					galois_good_open.GoodOpenParameterIn.Read(good),
					galois_good_open.GoodOpenParameterTranscendental.Read(good),
					galois_good_open.GoodOpenGalois.Read(good),
					inGroup,
					constant_twist.CyclicConstantTwistDescent.Read(M).At(k, L, t, s),
					function_field.RegularFunctionFieldDef.At(fieldM, k, twist)))
			twistField := arg.Have(
				"so it is a field under the operations of M",
				"field_on(restrict_field(U.ambient, constant_twist_field(U.ambient, U.constants, U.functions, s)))",
				By(subfieldTwist, field.SubfieldFieldOn.Read(M).At(twist)))
			model := arg.Conjuncts(
				GroupPremises(inGroup, twists.At(s)),
				"the twist field has its integral plane model",
				"its chart agrees with C over the constants of degree e(s)")[0]
			curve := arg.Have(
				"the model's two charts make a curve over the line",
				"curve_over_line( "+
					"    restrict_field(U.ambient, constant_twist_field(U.ambient, U.constants, U.functions, s)), "+
					"    U.constants, "+
					"    U.parameter, "+
					"    «chart», "+
					"    «secondChart», "+
					"    «overlap»)",
				By(Read(plane_model.PlaneEquationBiaffineCurve, model)))
			chartData := arg.Conjuncts(
				arg.Have(
					"so the chart is a subring of the twist field holding k[t], which holds k",
					"subring(field_ring(restrict_field(U.ambient, "+
						"            constant_twist_field(U.ambient, U.constants, U.functions, s))), "+
						"    «chart») ∧ "+
						"U.constants ⊆ «polynomialsInTwist» ∧ "+
						"«polynomialsInTwist» ⊆ «chart»",
					By(curve, algebraic_curve.CurveOverItsLine.Read(twistField).At(k, chart, secondChart, overlap, t))),
				"the chart is a subring of the twist field",
				"k lies in k[t]",
				"k[t] lies in the chart")
			subringInTwist, kInPolynomials, polynomialsInChart := chartData[0], chartData[1], chartData[2]
			subringInRestriction := arg.Have(
				"read inside the ring on the twist field",
				"subring(restrict_ring(field_ring(U.ambient), "+
					"        constant_twist_field(U.ambient, U.constants, U.functions, s)), "+
					"    «chart»)",
				By(subringInTwist, field.RestrictFieldRing.At(fieldM, twist)))
			chartInCarrier := arg.Have(
				"the chart lies in M",
				"«chart» ⊆ U.ambient.carrier",
				BySets(
					comm_ring.SubringSubset.Read(subringInRestriction),
					subfieldTwist,
					field.SubfieldSubset.At(fieldM, twist)))
			subringChart := arg.Have(
				"so the chart is a subring of M",
				"subring(field_ring(U.ambient), «chart»)",
				By(
					subringInRestriction,
					subfieldTwist,
					field.SubfieldSubset.At(fieldM, twist),
					comm_ring.SubringOfRestrict.At(R, twist, chart)))
			kInChart := arg.Have(
				"k lies in the chart",
				"U.constants ⊆ «chart»",
				BySets(kInPolynomials, polynomialsInChart))
			inPolynomials := arg.Have(
				"a(t) is the value of a polynomial over k",
				"polynomial_eval(U.denominator, U.parameter) ∈ "+
					"polynomial_image(field_ring(U.ambient), U.constants, U.parameter)",
				BySets(
					galois_good_open.GoodOpenDenominatorOver.Read(good),
					algebraic_element.PolynomialImageDef.At(R, k, t)))
			valueInChart := arg.Have(
				"so it lies in the chart",
				"polynomial_eval(U.denominator, U.parameter) ∈ «chart»",
				BySets(
					inPolynomials,
					polynomialsInChart,
					algebraic_element.PolynomialsOverRestriction.At(fieldM, twist, k, t)))
			valueInCarrier := arg.Have(
				"and in M",
				"polynomial_eval(U.denominator, U.parameter) ∈ U.ambient.carrier",
				BySets(valueInChart, chartInCarrier))
			valueMember := arg.MemberOf[on.M](value, valueInCarrier)
			inverse := field.InvIn.Read(M).At(valueMember)
			B, Q0, planeBound := arg.Unpack2As[Nat, Nat](
				Read(rational_point_bound.IntegralPlaneModelSquareFieldUpperBound, model),
				"B",
				"Q₀")
			arg.Take(B)
			arg.Take(Q0)
			m := arg.FixAs[Nat]("m")
			r := arg.FixAs[Nat]("r")
			assumed := arg.Conjuncts(
				arg.Assume(),
				"m is positive",
				"e(s) divides m - 1",
				"|k|^m is the square of r",
				"|k|^m is at least Q₀")
			positive, divides, square, atLeastQ0 := assumed[0], assumed[1], assumed[2], assumed[3]
			l := arg.TermAs[Set[A]]("finite_constants(field_ring(U.ambient), card(U.constants), m)")
			constants := arg.Conjuncts(
				arg.Have(
					"l, the field of |k|^m elements of M, is a finite subfield holding k",
					"subfield(U.ambient, finite_constants(field_ring(U.ambient), card(U.constants), m)) ∧ "+
						"U.constants ⊆ finite_constants(field_ring(U.ambient), card(U.constants), m) ∧ "+
						"finite(finite_constants(field_ring(U.ambient), card(U.constants), m)) ∧ "+
						"card(finite_constants(field_ring(U.ambient), card(U.constants), m)) = card(U.constants) ^ m",
					By(
						closed,
						galois_good_open.GoodOpenConstantsSubfield.Read(good),
						finiteK,
						positive,
						finite_field.FiniteConstantsSubfield.Read(M).At(k, m),
						cardinality.HasSizeDef)),
				"l is a subfield",
				"l holds k",
				"l is finite",
				"l has |k|^m elements")
			subfieldConstants, kInConstants, finiteConstants, sizeConstants :=
				constants[0], constants[1], constants[2], constants[3]
			planePoints := arg.Have(
				"the chart has at most |k|^m + B·r points in l",
				"card(«points»(«chart», finite_constants(field_ring(U.ambient), card(U.constants), m))) ≤ "+
					"card(U.constants) ^ m + B * r",
				By(
					subfieldConstants,
					finiteConstants,
					kInConstants,
					sizeConstants,
					square,
					atLeastQ0,
					planeBound.At(l, r)))
			finitePoints := arg.Have(
				"which are finitely many",
				"finite(«points»(«chart», finite_constants(field_ring(U.ambient), card(U.constants), m)))",
				By(
					subfieldTwist,
					curve,
					finiteConstants,
					curve_point_count.CurvePointSetsFinite.Read(M).At(twist, k, chart, secondChart, overlap, t, l)))
			fewer := arg.Have(
				"inverting the unit a(t) adds no point",
				"card(«points»( "+
					"        ring_away(field_ring(U.ambient), «chart», polynomial_eval(U.denominator, U.parameter)), "+
					"        finite_constants(field_ring(U.ambient), card(U.constants), m))) ≤ "+
					"card(«points»(«chart», finite_constants(field_ring(U.ambient), card(U.constants), m)))",
				By(
					field.RingOn.Read(M),
					subringChart,
					kInChart,
					valueInChart,
					inverse,
					galois_good_open.GoodOpenDenominatorValueNonzero.Read(good),
					field.MulRightInverseOn.Read(M).At(valueMember),
					finitePoints,
					algebra_point_bounds.AlgebraPointsAwayCardLe.At(
						R,
						arg.TermAs[module_record.RingOps[A]](
							"restrict_ring(field_ring(U.ambient), "+
								"    finite_constants(field_ring(U.ambient), card(U.constants), m))"),
						chart,
						k,
						arg.TermAs[Fun[A, A]]("λx:A. x"),
						value,
						inverse)))
			counted := arg.Have(
				"and the chart with a(t) inverted counts the twisted evaluations in l",
				"card(«points»( "+
					"        ring_away(field_ring(U.ambient), «chart», polynomial_eval(U.denominator, U.parameter)), "+
					"        finite_constants(field_ring(U.ambient), card(U.constants), m))) = "+
					"twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s)",
				By(closed, inGroup, positive, divides, At(Read(FixedTwistPointCorrespondence, models), s, m)))
			arg.Show(
				"so the twisted count obeys the bound of the chart",
				ByArith(fewer, planePoints, counted))
		}),
})}

// FixedTwistedUpperBound — for a good open over a field of r² elements, and m
// with |G| dividing m - 1, the twisted count of the chart at |k|^m is at most
// |k|^m + B r^m once m passes a threshold m₀. Refining the open
// (TwistModelsRefineGoodOpen) yields models of all the twist fields and costs
// at most |G| deg c twisted points. Each twist has constants of its own
// (FixedTwistModelUpperBound); they are chosen along the finite group, and the
// sums of the chosen constants bound them all. e(s) divides |G|, so divides
// m - 1, and |k|^m = (r^m)²; the threshold falls below m, which is below |k|^m
// (nat_order.LessThanPowSelf). The refinement's cost is absorbed by r^m ≥ 1.
var FixedTwistedUpperBound = fixedTwistedUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "FixedTwistedUpperBound",
	Key:  "prop_e6f518283cb5883f",
	Reading: "B and m₀ are chosen before s and m, so one bound serves every automorphism of the " +
		"group at every admissible m. The count is that of the given chart C, not of a refinement of it.",
	Build: family.Theorem(Statement{
		Binders: "∀U:galois_good_open(A). ∀r:num.",
		Hypotheses: []string{
			"algebraically_closed_field(U.ambient)",
			"card(U.constants) = r * r",
		},
		Conclusion: "∃B m₀:num. ∀s:permutation(A). ∀m:num. " +
			"    s ∈ " +
			"    field_automorphisms(U.ambient, " +
			"        field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"        U.functions) ∧ " +
			"    0 < m ∧ " +
			"    m₀ ≤ m ∧ " +
			"    card(field_automorphisms(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions)) ∣ " +
			"    m - 1 ⇒ " +
			"    twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s) ≤ " +
			"    card(U.constants) ^ m + B * r ^ m",
		Abbrev: Abbrev{
			{Name: "group", Text: "field_automorphisms(U.ambient, " +
				"    field_adjoin(U.ambient, U.constants, {U.parameter}), " +
				"    U.functions)"},
			{Name: "refined", Text: "λc:(num → A). " +
				"    ring_away(field_ring(U.ambient), U.chart, polynomial_eval(c, U.parameter))"},
			{Name: "cost", Text: "λc:(num → A). " +
				"    card(field_automorphisms(U.ambient, " +
				"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
				"            U.functions)) * " +
				"    polynomial_degree(c)"},
			{Name: "bounded", Text: "λc:(num → A). λs:permutation(A). λB:num. λQ₀:num. ∀m ρ:num. " +
				"    0 < m ∧ " +
				"    permutation_order(s) ∣ m - 1 ∧ " +
				"    card(U.constants) ^ m = ρ * ρ ∧ " +
				"    Q₀ ≤ card(U.constants) ^ m ⇒ " +
				"    twisted_evaluation_count(U.ambient, U.constants, «refined»(c), card(U.constants) ^ m, s) ≤ " +
				"    card(U.constants) ^ m + B * ρ"},
		},
	},
		func(
			arg *Argument,
			good Fact,
			r *Expr[Nat],
			closed, square Fact,
		) {
			U := galois_good_open.ReadGoodOpen(arg, good)
			M, k, L := U.Ambient, U.Constants, U.Functions
			group := arg.TermAs[Set[Permutation[A]]]("«group»")
			adjoined := arg.TermAs[Set[A]]("field_adjoin(U.ambient, U.constants, {U.parameter})")
			card := arg.TermAs[Nat]("card(U.constants)")
			order := arg.TermAs[Nat]("card(«group»)")
			finiteGroup := galois_good_open.GoodOpenGroupFinite.Read(good)
			atLeastTwo := arg.Have(
				"k is a finite subfield, so it has at least two elements",
				"2 ≤ card(U.constants)",
				By(
					galois_good_open.GoodOpenConstantsSubfield.Read(good),
					galois_good_open.GoodOpenConstantsFinite.Read(good),
					finite_field.FiniteSubfieldPrimePower.Read(M).At(k)))
			rootNonzero := arg.Have(
				"r is not zero",
				"r ≠ 0",
				ByArith(atLeastTwo, square, nat_arith.MulEqZero.At(r, r)))
			_, refinement := arg.ObtainAs[Fun[Nat, A]](
				"refining the open by a polynomial c gives models of "+
					"the twist fields, at a cost of |G| deg c twisted points",
				"∃c:(num → A). "+
					"    (∃T:twist_maps(A). "+
					"        fixed_twist_models(mk_good_chart(U.ambient, "+
					"                U.constants, "+
					"                U.functions, "+
					"                U.parameter, "+
					"                «refined»(c), "+
					"                polynomial_mul(U.denominator, c)), "+
					"            T)) ∧ "+
					"    (∀s:permutation(A). ∀m:num. "+
					"        s ∈ «group» ∧ 0 < m ⇒ "+
					"        twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s) ≤ "+
					"        twisted_evaluation_count(U.ambient, "+
					"            U.constants, "+
					"            «refined»(c), "+
					"            card(U.constants) ^ m, "+
					"            s) + "+
					"        «cost»(c))",
				By(closed, Read(TwistModelsRefineGoodOpen, good)))
			refined := arg.Conjuncts(
				refinement,
				"the refined open carries models of the twist fields",
				"and loses at most |G| deg c twisted points")
			_, models := arg.UnpackAs[TwistMaps[A]](refined[0], "T")
			comparison := refined[1]
			perTwist := arg.Have(
				"each twist has constants of its own",
				"∀s:permutation(A). s ∈ «group» ⇒ ∃B Q₀:num. «bounded»(c, s, B, Q₀)",
				Derive(func(d *Argument) {
					s := d.FixAs[Permutation[A]]("s")
					inGroup := d.Assume()
					d.Show(
						"the bound at one twist of the refined models",
						By(closed, inGroup, At(Read(FixedTwistModelUpperBound, models), s)))
				}))
			B, Q0, chosen := arg.Obtain2As[Fun[Permutation[A], Nat], Fun[Permutation[A], Nat]](
				"choose the constants along the group",
				"∃B Q₀:(permutation(A) → num). ∀s:permutation(A). s ∈ «group» ⇒ «bounded»(c, s, B(s), Q₀(s))",
				By(perTwist))
			total := arg.TermAs[Nat]("nat_sum(«group», B)")
			cost := arg.TermAs[Nat]("«cost»(c)")
			arg.Take(arg.TermAs[Nat]("nat_sum(«group», B) + «cost»(c)"))
			arg.Take(arg.TermAs[Nat]("nat_sum(«group», Q₀)"))
			s := arg.FixAs[Permutation[A]]("s")
			m := arg.FixAs[Nat]("m")
			assumed := arg.Conjuncts(
				arg.Assume(),
				"s lies in the group",
				"m is positive",
				"m is past the threshold",
				"|G| divides m - 1")
			inGroup, positive, past, divides := assumed[0], assumed[1], assumed[2], assumed[3]
			power := arg.TermAs[Nat]("r ^ m")
			orderDivides := arg.Have(
				"e(s) divides |G|, so it divides m - 1",
				"permutation_order(s) ∣ m - 1",
				By(
					galois_good_open.GoodOpenRationalSubfield.Read(good),
					galois_good_open.GoodOpenFieldSubfield.Read(good),
					galois_good_open.GoodOpenRationalInField.Read(good),
					galois_good_open.GoodOpenFiniteExtension.Read(good),
					inGroup,
					divides,
					field_automorphism.AutomorphismOrderFacts.Read(M).At(adjoined, L, s),
					nat_divides.DividesTrans.At(
						arg.TermAs[Nat]("permutation_order(s)"), order, arg.TermAs[Nat]("m - 1"))))
			powerSquare := arg.Have(
				"|k|^m is the square of r^m",
				"card(U.constants) ^ m = r ^ m * r ^ m",
				By(Normalized, square, nat_arith.MulPowDistrib.At(r, r, m)))
			threshold := arg.Have(
				"its constant Q₀(s) is below the sum of them, below m, below |k|^m",
				"Q₀(s) ≤ card(U.constants) ^ m",
				ByArith(
					past,
					finiteGroup,
					inGroup,
					atLeastTwo,
					nat_sum.TermLeSum.At(Q0, group, s),
					nat_order.LessThanPowSelf.At(card, m)))
			summand := arg.Have(
				"and B(s) is below the sum of the B",
				"B(s) ≤ nat_sum(«group», B)",
				By(finiteGroup, inGroup, nat_sum.TermLeSum.At(B, group, s)))
			twistBound := arg.Have(
				"so the refined chart obeys the bound of s at r^m",
				"twisted_evaluation_count(U.ambient, U.constants, «refined»(c), card(U.constants) ^ m, s) ≤ "+
					"card(U.constants) ^ m + B(s) * r ^ m",
				By(chosen.At(s, m, power), inGroup, positive, orderDivides, powerSquare, threshold))
			comparing := arg.Have(
				"and the chart loses at most the cost of the refinement",
				"twisted_evaluation_count(U.ambient, U.constants, U.chart, card(U.constants) ^ m, s) ≤ "+
					"twisted_evaluation_count(U.ambient, U.constants, «refined»(c), card(U.constants) ^ m, s) + "+
					"«cost»(c)",
				By(comparison.At(s, m), inGroup, positive))
			powerPositive := arg.Have(
				"r^m is positive",
				"0 < r ^ m",
				By(rootNonzero, nat_order.PowPositive.At(r, m)))
			arg.Show(
				"so the sum of the chosen B, with the cost of the "+
					"refinement absorbed by r^m ≥ 1, bounds every twist",
				ByArith(
					comparing,
					twistBound,
					summand,
					powerPositive,
					nat_order.LessEqMulRightCancel.At(arg.TermAs[Nat]("B(s)"), total, power),
					nat_order.LessEqMulNonzero.At(cost, power)))
		}),
})}
