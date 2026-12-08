// pic_zero.go — Pic⁰ under extension of the constants: for a curve over the
// line whose function field is regular over its constants k, and l algebraic
// over k, extending classes is an injective homomorphism from Pic⁰ of the curve
// into Pic⁰ of the curve over K(l).

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type pairClass = Set[latticePair]

// PicZeroConstantExtension — extending the constants along l algebraic over the
// constants k of a regular function field is an injective homomorphism from Pic⁰
// of the curve to Pic⁰ of the curve over K(l). The class of a pair of degree
// zero goes to the class of its extension, of degree zero
// (PairConstantExtension), and the class of a product to the product of the
// classes (PairConstantExtensionMul). A class sent to the unit is the class of a
// pair whose extension has a nonzero section (TrivialClassIffSection); the
// section lies in the chart of the meet of the two chart modules
// (ConstantChartMeet), so that meet is not zero (ConstantChartOfZero), and the
// class was the unit already.
var PicZeroConstantExtension = picZeroConstantExtensionThm{family.Add(registry.ProofEntry{
	Name: "PicZeroConstantExtension",
	Key:  "prop_8447d378a3d40cb3",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l A₀ A₁ A₀₁:set(A). ∀t:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"«ambientCurveOverLine»",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
		},
		Conclusion: "group_homomorphism(«ambientPicZero», «extendedPicZero», «extendedClass») ∧ " +
			"injective_on(«ambientPicZero».carrier, «extendedClass»)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		regular, curve, subL, kInL, algebraic Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		ambientRing := a.TermAs[RingOps[A]]("«ambientRing»")
		extendedRing := a.TermAs[RingOps[A]]("«extendedRing»")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		fieldK := a.TermAs[FieldOps[A]]("restrict_field(M, K)")
		fieldH := a.TermAs[FieldOps[A]]("restrict_field(M, constant_composite(M, K, l))")
		chart0, chart1, chart01 :=
			a.TermAs[Set[A]]("«chart»(A₀)"), a.TermAs[Set[A]]("«chart»(A₁)"), a.TermAs[Set[A]]("«chart»(A₀₁)")
		picZero := a.TermAs[group.GroupOps[pairClass]]("«ambientPicZero»")
		extendedPicZero := a.TermAs[group.GroupOps[pairClass]]("«extendedPicZero»")
		extend := a.TermAs[Fun[pairClass, pairClass]]("«extendedClass»")
		subK := a.Have(
			"K and k are subfields of M",
			"subfield(M, K) ∧ subfield(M, k)",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		charts := a.Have(
			"the charts are subrings of K holding k",
			"subring(field_ring(M), A₀) ∧ subring(field_ring(M), A₁) ∧ A₀ ⊆ K ∧ A₁ ⊆ K ∧ k ⊆ A₀ ∧ k ⊆ A₁",
			By(subK, curve, algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
		curves := a.Have(
			"K and K(l) are fields under the operations of M, their rings "+
				"and zeros those of M, and the curve over K(l) lies over the line",
			"field_on(restrict_field(M, K)) ∧ "+
				"field_ring(restrict_field(M, K)) = «ambientRing» ∧ "+
				"restrict_field(M, K).zero = M.zero ∧ "+
				"field_on(restrict_field(M, constant_composite(M, K, l))) ∧ "+
				"field_ring(restrict_field(M, constant_composite(M, K, l))) = «extendedRing» ∧ "+
				"restrict_field(M, constant_composite(M, K, l)).zero = M.zero ∧ "+
				"curve_over_line(restrict_field(M, constant_composite(M, K, l)), "+
				"    l, "+
				"    t, "+
				"    «chart»(A₀), "+
				"    «chart»(A₁), "+
				"    «chart»(A₀₁))",
			By(
				subK,
				subL,
				regular,
				curve,
				kInL,
				algebraic,
				field.SubfieldFieldOn.Read(M).At(K),
				field.RestrictFieldRing.At(ops, K),
				field.RestrictFieldDef.At(ops, K),
				constant_composite.ConstantCompositeSubfield.Read(M).At(K, l),
				field.SubfieldFieldOn.Read(M).At(composite),
				field.RestrictFieldRing.At(ops, composite),
				field.RestrictFieldDef.At(ops, composite),
				field.FieldZeroDef,
				ConstantChartCurve.Read(M).At(K, k, l, A0, A1, A01, t)))
		biaffine := a.Have(
			"both curves are biaffine over their overlaps",
			"A₀₁ ⊆ restrict_field(M, K).carrier ∧ "+
				"biaffine(restrict_ring(field_ring(restrict_field(M, K)), A₀₁), "+
				"    A₀, "+
				"    A₁, "+
				"    t, "+
				"    restrict_field(M, K).inv(t)) ∧ "+
				"«chart»(A₀₁) ⊆ restrict_field(M, constant_composite(M, K, l)).carrier ∧ "+
				"biaffine( "+
				"    restrict_ring(field_ring(restrict_field(M, constant_composite(M, K, l))), «chart»(A₀₁)), "+
				"    «chart»(A₀), "+
				"    «chart»(A₁), "+
				"    t, "+
				"    restrict_field(M, constant_composite(M, K, l)).inv(t))",
			By(
				curves,
				curve,
				algebraic_curve.CurveLatticeData.At(fieldK, k, A0, A1, A01, t),
				algebraic_curve.CurveLatticeData.At(fieldH, l, chart0, chart1, chart01, t)))
		groups := a.Conjuncts(
			a.Have(
				"both Pic⁰ are groups, of the classes of degree zero, with "+
					"the structure classes for units and the product of classes",
				"group_on(«ambientPicZero») ∧ "+
					"group_on(«extendedPicZero») ∧ "+
					"«ambientPicZero».carrier = curve_pic_zero(«ambientRing», k, A₀, A₁, A₀₁) ∧ "+
					"«extendedPicZero».carrier = "+
					"curve_pic_zero(«extendedRing», l, «chart»(A₀), «chart»(A₁), «chart»(A₀₁)) ∧ "+
					"«ambientPicZero».one = curve_pair_class(«ambientRing», (A₀, A₁)) ∧ "+
					"«extendedPicZero».one = curve_pair_class(«extendedRing», («chart»(A₀), «chart»(A₁))) ∧ "+
					"«ambientPicZero».mul = curve_class_mul(«ambientRing», A₀, A₁) ∧ "+
					"«extendedPicZero».mul = curve_class_mul(«extendedRing», «chart»(A₀), «chart»(A₁))",
				By(
					curves,
					curve,
					curve_degree.PicZeroGroupOn.At(fieldK, k, A0, A1, A01, t),
					curve_degree.PicZeroGroupOn.At(fieldH, l, chart0, chart1, chart01, t),
					curve_degree.CurvePicZeroGroupDef.At(ambientRing, k, A0, A1, A01),
					curve_degree.CurvePicZeroGroupDef.At(extendedRing, l, chart0, chart1, chart01),
					group.GroupOneDef,
					group.GroupCarrierDef,
					group.GroupMulDef)),
			"Pic⁰ over K is a group",
			"so is Pic⁰ over K(l)",
			"the first is the set of classes of degree zero over K",
			"the second those over K(l)",
			"the unit of the first is the class of the structure pair",
			"the unit of the second the class of the extended structure pair",
			"the first multiplies classes",
			"and so does the second")
		extensions := a.Have(
			"the extension of an invertible pair is invertible, of the "+
				"same degree, and the extension of its class is its class",
			Statement{
				Binders:    "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«ambientInvertible»(P)"},
				Conclusion: "«extendedInvertible»(«extendedPair»(P)) ∧ " +
					"«extendedDegree»(«extendedPair»(P)) = curve_degree(«ambientRing», k, A₀, A₁, A₀₁, P) ∧ " +
					"«extendedClass»(curve_pair_class(«ambientRing», P)) = " +
					"curve_pair_class(«extendedRing», «extendedPair»(P))",
			},
			By(
				regular,
				curve,
				subL,
				kInL,
				algebraic,
				PairConstantExtension.Read(M).AsFact().At(K, k, l, A0, A1, A01, t)))
		representatives := a.Have(
			"a class of degree zero is the class of an invertible pair of degree zero",
			Statement{
				Binders:    "∀X:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «ambientPicZero».carrier"},
				Conclusion: "∃P:prod(set(A), set(A)). " +
					"    «ambientInvertible»(P) ∧ " +
					"    curve_degree(«ambientRing», k, A₀, A₁, A₀₁, P) = &0 ∧ " +
					"    X = curve_pair_class(«ambientRing», P)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[pairClass]("X")
				member := b.Assume()
				b.Show(
					"Pic⁰ over K is the set of those classes",
					By(member, groups[2], curves, curve, curve_degree.InPicZero.At(fieldK, k, A0, A1, A01, t, X)))
			}))
		maps := a.Have(
			"the extension of a class of degree zero is a class of degree zero",
			Statement{
				Binders:    "∀X:set(prod(set(A), set(A))).",
				Hypotheses: []string{"X ∈ «ambientPicZero».carrier"},
				Conclusion: "«extendedClass»(X) ∈ «extendedPicZero».carrier",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[pairClass]("X")
				member := b.Assume()
				P, representative := b.UnpackAs[latticePair](GroupPremises(member, representatives.At(X)), "P")
				b.Show(
					"it is the class of the extension of P, an invertible pair of degree zero over K(l)",
					By(
						groups[3],
						curves,
						representative,
						extensions.At(P),
						curve_degree.InPicZero.At(
							fieldH, l, chart0, chart1, chart01, t, b.TermAs[pairClass]("«extendedClass»(X)"))))
			}))
		products := a.Have(
			"the extension carries products of classes of degree zero to products",
			Statement{
				Binders: "∀X Y:set(prod(set(A), set(A))).",
				Hypotheses: []string{
					"X ∈ «ambientPicZero».carrier",
					"Y ∈ «ambientPicZero».carrier",
				},
				Conclusion: "«extendedClass»(«ambientPicZero».mul(X, Y)) = " +
					"«extendedPicZero».mul(«extendedClass»(X), «extendedClass»(Y))",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[pairClass]("X")
				Y := b.FixAs[pairClass]("Y")
				members := b.Conjuncts(
					b.Assume(),
					"X is a class of degree zero",
					"and so is Y")
				P, ofX := b.UnpackAs[latticePair](GroupPremises(members[0], representatives.At(X)), "P")
				Q, ofY := b.UnpackAs[latticePair](GroupPremises(members[1], representatives.At(Y)), "Q")
				extendedP := b.TermAs[latticePair]("«extendedPair»(P)")
				extendedQ := b.TermAs[latticePair]("«extendedPair»(Q)")
				product := b.TermAs[latticePair]("lattice_pair_mul(«ambientRing», A₀, A₁, P, Q)")
				extendedPQ := b.Have(
					"P and Q extend to invertible pairs, whose classes are the extensions of X and Y",
					"«extendedInvertible»(«extendedPair»(P)) ∧ "+
						"«extendedClass»(X) = curve_pair_class(«extendedRing», «extendedPair»(P)) ∧ "+
						"«extendedInvertible»(«extendedPair»(Q)) ∧ "+
						"«extendedClass»(Y) = curve_pair_class(«extendedRing», «extendedPair»(Q))",
					By(ofX, ofY, extensions.At(P), extensions.At(Q)))
				invertibleProduct := b.Have(
					"the product of P and Q is invertible",
					"«ambientInvertible»(lattice_pair_mul(«ambientRing», A₀, A₁, P, Q))",
					By(
						curves,
						biaffine,
						ofX,
						ofY,
						invertible_lattice_pair.InvertibleLatticeProduct.At(fieldK, A0, A1, A01, t, P, Q)))
				invertibleK := b.Have(
					"P and Q are invertible pairs of the function field K",
					"invertible_lattice_pair(field_ring(restrict_field(M, K)), A₀, A₁, A₀₁, P) ∧ "+
						"invertible_lattice_pair(field_ring(restrict_field(M, K)), A₀, A₁, A₀₁, Q)",
					By(Normalized, curves, ofX, ofY))
				productK := b.Simplified(
					GroupPremises(
						curves, biaffine, invertibleK, curve_degree.PairClassMul.At(fieldK, A0, A1, A01, t, P, Q)),
					Rev(field.RestrictFieldRing))
				invertibleH := b.Have(
					"their extensions are invertible pairs of the function field K(l)",
					"invertible_lattice_pair(field_ring(restrict_field(M, constant_composite(M, K, l))), "+
						"    «chart»(A₀), "+
						"    «chart»(A₁), "+
						"    «chart»(A₀₁), "+
						"    «extendedPair»(P)) ∧ "+
						"invertible_lattice_pair(field_ring(restrict_field(M, constant_composite(M, K, l))), "+
						"    «chart»(A₀), "+
						"    «chart»(A₁), "+
						"    «chart»(A₀₁), "+
						"    «extendedPair»(Q))",
					By(Normalized, curves, extendedPQ))
				productH := b.Simplified(
					GroupPremises(
						curves,
						biaffine,
						invertibleH,
						curve_degree.PairClassMul.At(fieldH, chart0, chart1, chart01, t, extendedP, extendedQ)),
					Rev(field.RestrictFieldRing))
				classes := b.Have(
					"the product of X and Y is the class of the product of P and Q",
					"«ambientPicZero».mul(X, Y) = "+
						"curve_pair_class(«ambientRing», lattice_pair_mul(«ambientRing», A₀, A₁, P, Q))",
					CalcEq(
						Leg(
							b.TermAs[pairClass]("curve_class_mul(«ambientRing», A₀, A₁, X, Y)"),
							"Pic⁰ over K multiplies classes",
							By(groups[6])),
						Leg(
							b.TermAs[pairClass](
								"curve_class_mul(«ambientRing», "+
									"    A₀, "+
									"    A₁, "+
									"    curve_pair_class(«ambientRing», P), "+
									"    curve_pair_class(«ambientRing», Q))"),
							"X and Y are the classes of P and Q",
							By(Normalized, ofX, ofY)),
						FinalLeg(
							"the product of the classes of two invertible pairs is the class of their product",
							By(productK))))
				extendedClasses := b.Have(
					"the product of the extensions of X and Y is the class of the product of the extensions of P and Q",
					"«extendedPicZero».mul(«extendedClass»(X), «extendedClass»(Y)) = "+
						"curve_pair_class(«extendedRing», "+
						"    lattice_pair_mul(«extendedRing», "+
						"        «chart»(A₀), "+
						"        «chart»(A₁), "+
						"        «extendedPair»(P), "+
						"        «extendedPair»(Q)))",
					CalcEq(
						Leg(
							b.TermAs[pairClass](
								"curve_class_mul(«extendedRing», "+
									"    «chart»(A₀), "+
									"    «chart»(A₁), "+
									"    «extendedClass»(X), "+
									"    «extendedClass»(Y))"),
							"Pic⁰ over K(l) multiplies classes",
							By(groups[7])),
						Leg(
							b.TermAs[pairClass](
								"curve_class_mul(«extendedRing», "+
									"    «chart»(A₀), "+
									"    «chart»(A₁), "+
									"    curve_pair_class(«extendedRing», «extendedPair»(P)), "+
									"    curve_pair_class(«extendedRing», «extendedPair»(Q)))"),
							"the extensions of X and Y are the classes of the extensions of P and Q",
							By(extendedPQ)),
						FinalLeg(
							"the product of the classes of two invertible pairs is the class of their product",
							By(productH))))
				b.Show(
					"compute the product on representatives",
					CalcEq(
						Leg(
							b.TermAs[pairClass](
								"«extendedClass»(curve_pair_class(«ambientRing», lattice_pair_mul(«ambientRing», A₀, A₁, P, Q)))"),
							"the product of X and Y is the class of the product of P and Q",
							By(classes)),
						Leg(
							b.TermAs[pairClass](
								"curve_pair_class(«extendedRing», «extendedPair»(lattice_pair_mul(«ambientRing», A₀, A₁, P, Q)))"),
							"whose extension is the class of the extension of the product",
							By(invertibleProduct, extensions.At(product))),
						Leg(
							b.TermAs[pairClass](
								"curve_pair_class(«extendedRing», "+
									"    lattice_pair_mul(«extendedRing», "+
									"        «chart»(A₀), "+
									"        «chart»(A₁), "+
									"        «extendedPair»(P), "+
									"        «extendedPair»(Q)))"),
							"the extension of the product is the product of the extensions",
							By(
								subK,
								subL,
								charts,
								ofX,
								ofY,
								invertible_lattice_pair.InvertibleLatticePairDef.At(ambientRing, A0, A1, A01, P),
								invertible_lattice_pair.InvertibleLatticePairDef.At(ambientRing, A0, A1, A01, Q),
								PairConstantExtensionMul.Read(M).At(K, l, A0, A1, P, Q))),
						FinalLeg(
							"which is the product of the extensions of X and Y",
							By(extendedClasses))))
			}))
		homomorphism := a.Have(
			"so extending classes is a homomorphism of the two Pic⁰",
			"group_homomorphism(«ambientPicZero», «extendedPicZero», «extendedClass»)",
			By(
				groups[0],
				groups[1],
				maps,
				products,
				group_homomorphism.GroupHomomorphism.At(picZero, extendedPicZero, extend)))
		descend := a.Have(
			"a nonzero section of the extension of an invertible pair descends to the pair",
			Statement{
				Binders: "∀P:prod(set(A), set(A)).",
				Hypotheses: []string{
					"«ambientInvertible»(P)",
					"∃x:A. x ∈ fst(«extendedPair»(P)) ∩ snd(«extendedPair»(P)) ∧ x ≠ M.zero",
				},
				Conclusion: "∃x:A. x ∈ fst(P) ∩ snd(P) ∧ x ≠ M.zero",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[latticePair]("P")
				given := b.Conjuncts(
					b.Assume(),
					"P is invertible",
					"its extension has a nonzero section")
				first, second := b.TermAs[Set[A]]("fst(P)"), b.TermAs[Set[A]]("snd(P)")
				chartFirst, chartSecond := b.TermAs[Set[A]]("«chart»(fst(P))"), b.TermAs[Set[A]]("«chart»(snd(P))")
				ideals := b.Conjuncts(
					b.Unfolded(given[0], invertible_lattice_pair.InvertibleLatticePairDef),
					"fst(P) is an invertible ideal of A₀",
					"snd(P) is an invertible ideal of A₁",
					"P is a lattice pair")
				subspaces := b.Have(
					"the chart modules of P are subspaces of K over k",
					"submodule(«scalars»(k), «vectors»(K), fst(P)) ∧ submodule(«scalars»(k), «vectors»(K), snd(P))",
					By(
						charts,
						ideals[0],
						ideals[1],
						fractional_ideal.InvertibleFractionalDef.At(ambientRing, A0, first),
						fractional_ideal.InvertibleFractionalDef.At(ambientRing, A1, second),
						submodule.SubmoduleRestrictScalars.At(
							b.TermAs[RingOps[A]]("restrict_ring(«ambientRing», A₀)"),
							b.TermAs[module_record.ModuleOps[A, A]]("regular_module(«ambientRing»)"),
							first,
							b.TermAs[RingOps[A]]("«scalars»(k)")),
						submodule.SubmoduleRestrictScalars.At(
							b.TermAs[RingOps[A]]("restrict_ring(«ambientRing», A₁)"),
							b.TermAs[module_record.ModuleOps[A, A]]("regular_module(«ambientRing»)"),
							second,
							b.TermAs[RingOps[A]]("«scalars»(k)")),
						module_record.RestrictRingTwice,
						module_record.RegularModuleRestrict.At(ring, K)))
				meet := b.Have(
					"the sections of the extension are the chart of the meet of the chart modules",
					"fst(«extendedPair»(P)) ∩ snd(«extendedPair»(P)) = «chart»(fst(P) ∩ snd(P))",
					By(
						regular,
						subL,
						kInL,
						algebraic,
						subspaces,
						LatticePairConstantExtensionDef.At(ring, l, P),
						pairs.Fst.At(chartFirst, chartSecond),
						pairs.Snd.At(chartFirst, chartSecond),
						constant_field_extension.ConstantChartMeet.Read(M).At(K, k, l, first, second)))
				none := b.SupposeNot()
				zero := b.Have(
					"otherwise the meet of the chart modules of P is zero",
					"fst(P) ∩ snd(P) ⊆ {M.zero}",
					BySets(none))
				b.Show(
					"and so is its chart, against the nonzero section of the extension",
					BySets(
						given[1],
						meet,
						zero,
						subL,
						constant_field_extension.ConstantChartOfZero.Read(M).At(l, b.TermAs[Set[A]]("fst(P) ∩ snd(P)"))))
			}))
		trivial := a.Have(
			"a class of degree zero whose extension is the unit is the unit",
			Statement{
				Binders: "∀X:set(prod(set(A), set(A))).",
				Hypotheses: []string{
					"X ∈ «ambientPicZero».carrier",
					"«extendedClass»(X) = «extendedPicZero».one",
				},
				Conclusion: "X = «ambientPicZero».one",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[pairClass]("X")
				given := b.Conjuncts(
					b.Assume(),
					"X is a class of degree zero",
					"whose extension is the unit")
				P, ofX := b.UnpackAs[latticePair](GroupPremises(given[0], representatives.At(X)), "P")
				extendedP := b.TermAs[latticePair]("«extendedPair»(P)")
				extended := b.Have(
					"the extension of P is an invertible pair of degree zero with the class of the structure pair",
					"«extendedInvertible»(«extendedPair»(P)) ∧ "+
						"«extendedDegree»(«extendedPair»(P)) = &0 ∧ "+
						"curve_pair_class(«extendedRing», «extendedPair»(P)) = "+
						"curve_pair_class(«extendedRing», («chart»(A₀), «chart»(A₁)))",
					By(ofX, given[1], groups[5], extensions.At(P)))
				upstairs := b.Have(
					"so the extension of P has a nonzero section",
					"∃x:A. x ∈ fst(«extendedPair»(P)) ∩ snd(«extendedPair»(P)) ∧ x ≠ M.zero",
					By(
						curves,
						extended,
						curve_degree.TrivialClassIffSection.At(fieldH, l, chart0, chart1, chart01, t, extendedP)))
				b.Show(
					"which descends to P, a pair of degree zero, whose class is therefore the unit",
					By(
						curves,
						curve,
						groups[4],
						ofX,
						upstairs,
						descend.At(P),
						curve_degree.TrivialClassIffSection.At(fieldK, k, A0, A1, A01, t, P)))
			}))
		unit := a.Have(
			"the unit of Pic⁰ over K is a class of degree zero, and extends to the unit",
			"«ambientPicZero».one ∈ «ambientPicZero».carrier ∧ "+
				"«extendedClass»(«ambientPicZero».one) = «extendedPicZero».one",
			By(
				groups[0],
				homomorphism,
				group.OneIn.At(picZero),
				group_homomorphism.MapOne.At(picZero, extendedPicZero, extend)))
		kernel := a.Have(
			"the kernel of extending classes is the unit alone",
			"group_kernel(«extendedPicZero».one, «ambientPicZero».carrier, «extendedClass») = "+
				"{«ambientPicZero».one}",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.Extension)))
				X := b.FixAs[pairClass]("X")
				b.Show(
					"a class lies in the kernel exactly when it is a class of degree zero extending to the unit",
					By(
						unit,
						trivial.At(X),
						group_homomorphism.InKernel.At(
							b.TermAs[pairClass]("«extendedPicZero».one"),
							b.TermAs[Set[pairClass]]("«ambientPicZero».carrier"),
							extend,
							X),
						set_basic.InSing.At(X, b.TermAs[pairClass]("«ambientPicZero».one"))))
			}))
		a.Show(
			"a homomorphism with trivial kernel is injective",
			By(
				homomorphism,
				kernel,
				group_homomorphism.KernelTrivialIffInjective.At(picZero, extendedPicZero, extend)))
	}),
})}
