// closed_span_descent.go — what the closed spans of subsets of K decide about
// the subsets: two spans over a chart whose closed spans agree are equal, an
// ideal whose closed span has an inverse spanned from K is invertible, and two
// invertible ideals whose closed spans are the components of an invertible
// pair of the geometric curve form an invertible pair.

package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedSpanReflects — two spans over a subring S between k and K of subsets of
// K whose closed spans span the same module over the closed span of S are
// equal: each span over S is a k-subspace of K, the trace on K of its closed
// span (GeometricChartContract), which is the span of the closed span of its
// generators over that of S.
var ClosedSpanReflects = closedSpanReflectsThm{family.Add(registry.ProofEntry{
	Name: "ClosedSpanReflects",
	Key:  "prop_a52aaa8832369d8d",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// The span of a set over the closed constants of k.
			{Name: "span", Text: "λY:set(A). constant_chart(field_ring(M), algebraic_elements(M, k), Y)"},
		},
		Binders: "∀M:field_on(A). ∀K k S E J:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"S ⊆ K",
			"E ⊆ K",
			"J ⊆ K",
			"constant_chart(field_ring(M), «span»(S), «span»(E)) = " +
				"constant_chart(field_ring(M), «span»(S), «span»(J))",
		},
		Conclusion: "constant_chart(field_ring(M), S, E) = constant_chart(field_ring(M), S, J)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, S, E, J *Expr[Set[A]],
		closed, regular, finiteK, ringS, kInS, sInK, eInK, jInK, extended Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		fields := a.Have(
			"the function field and the closed constants are subfields of M",
			"subfield(M, K) ∧ subfield(M, algebraic_elements(M, k)) ∧ K ⊆ M.carrier",
			By(
				regular,
				function_field.RegularFunctionFieldDef.At(ops, k, K),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
				field.SubfieldSubset.At(ops, K)))
		chartRing := a.Have(
			"the closed span of S is a subring holding the closed constants",
			"subring(field_ring(M), «span»(S)) ∧ algebraic_elements(M, k) ⊆ «span»(S)",
			By(fields, ringS, constant_field_extension.ConstantChartSubring.Read(M).At(closure, S)))
		traces := a.Have(
			"the span over S of a subset X of K is the trace on K of its "+
				"closed span, the span of the closed span of X over that of S",
			Statement{
				Binders:    "∀X:set(A).",
				Hypotheses: []string{"X ⊆ K"},
				Conclusion: "«span»(constant_chart(field_ring(M), S, X)) = " +
					"constant_chart(field_ring(M), «span»(S), «span»(X)) ∧ " +
					"«span»(constant_chart(field_ring(M), S, X)) ∩ K = constant_chart(field_ring(M), S, X)",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[Set[A]]("X")
				xInK := b.Assume()
				span := b.TermAs[Set[A]]("constant_chart(field_ring(M), S, X)")
				extends := b.Have(
					"the closed span of the span over S is the span over the closed span of S",
					"«span»(constant_chart(field_ring(M), S, X)) = constant_chart(field_ring(M), «span»(S), «span»(X))",
					By(
						fields,
						chartRing,
						ringS,
						xInK,
						set_order.SubsetTrans.At(X, K, b.TermAs[Set[A]]("M.carrier")),
						constant_field_extension.ConstantChartOfSubringSpan.Read(M).At(closure, S, X),
						constant_field_extension.ConstantChartOfChart.Read(M).At(
							closure, b.TermAs[Set[A]]("«span»(S)"), X)))
				b.Show(
					"a k-subspace of K is the trace on K of its closed span",
					By(
						closed,
						regular,
						finiteK,
						fields,
						ringS,
						kInS,
						sInK,
						xInK,
						extends,
						constant_field_extension.ConstantSpanSubspace.Read(M).At(K, k, S, X),
						GeometricChartContract.Read(M).At(K, k, span)))
			}))
		a.Show(
			"equal closed spans have equal traces",
			By(extended, eInK, jInK, traces.At(E), traces.At(J)))
	}),
})}

// InvertibleDescends — an S-submodule U of K, for a subring S between k and K,
// is invertible over S in K once the product of its closed span with that of
// another S-submodule V of K is the closed span of S. The closed span of U·V is
// the product of the closed spans (constant_field_extension.ConstantChartFractionalMul),
// so U·V and S, both k-subspaces of K, have the same closed span, and each is
// the trace on K of its closed span (GeometricChartContract): U·V = S.
var InvertibleDescends = invertibleDescendsThm{family.Add(registry.ProofEntry{
	Name: "InvertibleDescends",
	Key:  "prop_1dbfbaee51d61957",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// The span of a set over the closed constants of k.
			{Name: "span", Text: "λY:set(A). constant_chart(field_ring(M), algebraic_elements(M, k), Y)"},
		},
		Binders: "∀M:field_on(A). ∀K k S U V:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"S ⊆ K",
			"U ⊆ K",
			"V ⊆ K",
			"submodule(restrict_ring(field_ring(M), S), regular_module(field_ring(M)), U)",
			"submodule(restrict_ring(field_ring(M), S), regular_module(field_ring(M)), V)",
			"fractional_mul(field_ring(M), «span»(S), «span»(U), «span»(V)) = «span»(S)",
		},
		Conclusion: "invertible_fractional(restrict_ring(field_ring(M), K), S, U)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, S, U, V *Expr[Set[A]],
		closed, regular, finiteK, ringS, kInS, sInK, uInK, vInK, moduleU, moduleV, extended Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		products := a.TermAs[Set[A]]("{m * n | m:A, n:A | m ∈ U ∧ n ∈ V}")
		product := a.TermAs[Set[A]]("fractional_mul(field_ring(M), S, U, V)")
		fields := a.Have(
			"K, k and the closed constants are subfields of M",
			"subfield(M, K) ∧ subfield(M, k) ∧ subfield(M, algebraic_elements(M, k))",
			By(
				regular,
				function_field.RegularFunctionFieldDef.At(ops, k, K),
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		productsInK := a.Have(
			"the products of members of U and V lie in K",
			"{m * n | m:A, n:A | m ∈ U ∧ n ∈ V} ⊆ K",
			BySets(uInK, vInK, fields, At(field.SubfieldMul, ops, K)))
		spaces := a.Have(
			"U·V and S are k-subspaces of K",
			"submodule(restrict_ring(field_ring(M), k), "+
				"    restrict_module(regular_module(field_ring(M)), K), "+
				"    fractional_mul(field_ring(M), S, U, V)) ∧ "+
				"submodule(restrict_ring(field_ring(M), k), restrict_module(regular_module(field_ring(M)), K), S)",
			By(
				fields,
				ringS,
				kInS,
				sInK,
				productsInK,
				fractional_ideal.FractionalMulDef.At(ring, S, U, V),
				constant_field_extension.ConstantChartDef.At(ring, S, products),
				constant_field_extension.ConstantSpanSubspace.Read(M).At(K, k, S, products),
				fractional_ideal.SubringSubmodule.At(ops, k, S),
				submodule.SubmoduleRestrict.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), k)"),
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))"),
					K,
					S)))
		contracted := a.Have(
			"each is the trace on K of its closed span",
			"«span»(fractional_mul(field_ring(M), S, U, V)) ∩ K = fractional_mul(field_ring(M), S, U, V) ∧ "+
				"«span»(S) ∩ K = S",
			By(
				closed,
				regular,
				finiteK,
				spaces,
				GeometricChartContract.Read(M).At(K, k, product),
				GeometricChartContract.Read(M).At(K, k, S)))
		unit := a.Have(
			"the closed span of U·V is the product of the closed spans, the closed span of S; so U·V = S",
			"fractional_mul(field_ring(M), S, U, V) = S",
			By(
				fields,
				ringS,
				moduleU,
				moduleV,
				extended,
				contracted,
				constant_field_extension.ConstantChartFractionalMul.Read(M).At(closure, S, U, V)))
		inK := a.Have(
			"read in K, S is a subring and U, V are S-modules whose product is U·V",
			"field_on(restrict_field(M, K)) ∧ "+
				"restrict_ring(field_ring(M), K) = field_ring(restrict_field(M, K)) ∧ "+
				"subring(field_ring(restrict_field(M, K)), S) ∧ "+
				"submodule(restrict_ring(field_ring(restrict_field(M, K)), S), "+
				"    regular_module(field_ring(restrict_field(M, K))), "+
				"    U) ∧ "+
				"submodule(restrict_ring(field_ring(restrict_field(M, K)), S), "+
				"    regular_module(field_ring(restrict_field(M, K))), "+
				"    V) ∧ "+
				"fractional_mul(field_ring(restrict_field(M, K)), S, U, V) = "+
				"fractional_mul(field_ring(M), S, U, V)",
			By(
				Normalized,
				fields,
				ringS,
				sInK,
				uInK,
				vInK,
				moduleU,
				moduleV,
				field.SubfieldFieldOn.Read(M).At(K),
				field.RestrictFieldRing.At(ops, K),
				field.RestrictFieldRecords.At(ops, K, S),
				module_record.RegularModuleRestrict.At(ring, K),
				comm_ring.SubringRestrict.At(ring, S, K),
				submodule.SubmoduleRestrict.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), S)"),
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))"),
					K,
					U),
				submodule.SubmoduleRestrict.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), S)"),
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))"),
					K,
					V),
				fractional_ideal.FractionalMulSubfield.Read(M).At(K, S, U, V)))
		a.Show(
			"a fractional ideal with a product S is invertible",
			By(
				inK,
				unit,
				fractional_ideal.FractionalInverseUnique.At(
					a.TermAs[FieldOps[A]]("restrict_field(M, K)"), S, U, V)))
	}),
})}

// DescendedPairInvertible — two invertible ideals P and Q of the charts of the
// curve whose closed spans are the components of an invertible pair N of the
// geometric curve form an invertible pair of the curve: the components of N span
// one module over the geometric overlap, so the closed spans of P and Q do over
// the closed span of the overlap, and so P and Q do over the overlap
// (ClosedSpanReflects).
var DescendedPairInvertible = descendedPairInvertibleThm{family.Add(registry.ProofEntry{
	Name: "DescendedPairInvertible",
	Key:  "prop_2b02415357a21b1",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀N:prod(set(A), set(A)). ∀P Q:set(A).",
		Hypotheses: []string{
			"«geometricInvertible»(N)",
			"«closedSpan»(P) = fst(N)",
			"«closedSpan»(Q) = snd(N)",
			"invertible_fractional(restrict_ring(field_ring(X.ambient), X.functions), X.chart0, P)",
			"invertible_fractional(restrict_ring(field_ring(X.ambient), X.functions), X.chart1, Q)",
			"P ⊆ X.functions",
			"Q ⊆ X.functions",
		},
		Conclusion: "invertible_lattice_pair(restrict_ring(field_ring(X.ambient), X.functions), " +
			"    X.chart0, " +
			"    X.chart1, " +
			"    X.overlap, " +
			"    (P, Q))",
	}, func(
		a *Argument,
		x Fact,
		N *Expr[Prod[Set[A], Set[A]]],
		P, Q *Expr[Set[A]],
		invertible, extendsP, extendsQ, invertibleP, invertibleQ, pInK, qInK Fact,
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
		closed, fieldK, smooth := curveX.Closed, curveX.Subfield, curveX.Smooth
		ops := a.TermAs[FieldOps[A]]("X.ambient")
		ring := a.TermAs[RingOps[A]]("field_ring(X.ambient)")
		baseRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(X.ambient), X.functions)")
		geometricRing := a.TermAs[RingOps[A]]("«geometricRing»")
		geometricField, geometricOverlap :=
			a.TermAs[Set[A]]("«geometricField»"), a.TermAs[Set[A]]("«geometricOverlap»")
		curve := a.Have(
			"K is regular over its finite constants, a field under the "+
				"operations of M, and its charts are subrings of K holding k",
			"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
				"finite(X.constants) ∧ "+
				"field_on(restrict_field(X.ambient, X.functions)) ∧ "+
				"subring(field_ring(X.ambient), X.overlap) ∧ "+
				"X.constants ⊆ X.overlap ∧ "+
				"X.overlap ⊆ X.functions",
			By(
				fieldK,
				smooth,
				field.SubfieldFieldOn.Read(M).At(K),
				curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
				curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
				algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
		geometricGluing := a.Have(
			"the two components of N span the same module over the geometric overlap",
			"constant_chart(field_ring(X.ambient), «geometricOverlap», fst(N)) = "+
				"constant_chart(field_ring(X.ambient), «geometricOverlap», snd(N))",
			By(
				fieldK,
				smooth,
				GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				field.RestrictFieldRing.At(ops, geometricField),
				algebraic_curve.CurveOverLineChartsInField.Read(M).At(
					geometricField,
					a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)"),
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					geometricOverlap,
					t),
				invertible,
				invertible_lattice_pair.InvertibleLatticePairDef.At(
					geometricRing,
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					geometricOverlap,
					N),
				lattice_pair.LatticePairDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)"),
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«geometricRing»)"),
					N),
				invertible_lattice_pair.InvertibleChartsInField.At(
					a.TermAs[FieldOps[A]]("«geometricFunctionField»"),
					a.TermAs[Set[A]]("«geometricChart0»"),
					a.TermAs[Set[A]]("«geometricChart1»"),
					geometricOverlap,
					N),
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(
					geometricField, geometricOverlap, a.TermAs[Set[A]]("fst(N)")),
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(
					geometricField, geometricOverlap, a.TermAs[Set[A]]("snd(N)")),
				constant_field_extension.ConstantChartDef.At(ring, geometricOverlap, a.TermAs[Set[A]]("fst(N)")),
				constant_field_extension.ConstantChartDef.At(ring, geometricOverlap, a.TermAs[Set[A]]("snd(N)"))))
		spans := a.Have(
			"so P and Q span the same module over the overlap",
			"constant_chart(field_ring(X.ambient), X.overlap, P) = "+
				"constant_chart(field_ring(X.ambient), X.overlap, Q)",
			By(
				closed,
				curve,
				pInK,
				qInK,
				extendsP,
				extendsQ,
				geometricGluing,
				M,
				ClosedSpanReflects.Read(M).At(K, k, A01, P, Q)))
		modules := a.Have(
			"the overlap acts on K, and P, Q are modules over the two charts",
			"module_on(restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap), "+
				"    regular_module(restrict_ring(field_ring(X.ambient), X.functions))) ∧ "+
				"submodule(restrict_ring( "+
				"        restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap), X.chart0), "+
				"    regular_module(restrict_ring(field_ring(X.ambient), X.functions)), "+
				"    P) ∧ "+
				"submodule(restrict_ring( "+
				"        restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap), X.chart1), "+
				"    regular_module(restrict_ring(field_ring(X.ambient), X.functions)), "+
				"    Q)",
			By(
				curve,
				invertibleP,
				invertibleQ,
				field.RestrictFieldRing.At(ops, K),
				comm_ring.SubringRestrict.At(ring, A01, K),
				fractional_ideal.FieldModuleOn.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), A01),
				fractional_ideal.InvertibleFractionalDef.At(baseRing, A0, P),
				fractional_ideal.InvertibleFractionalDef.At(baseRing, A1, Q),
				module_record.RestrictRingTwice.At(baseRing, A01, A0),
				module_record.RestrictRingTwice.At(baseRing, A01, A1)))
		gluing := a.Have(
			"so they span the same module over the overlap inside K",
			"module_span(restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap), "+
				"    regular_module(restrict_ring(field_ring(X.ambient), X.functions)), "+
				"    P) = "+
				"module_span(restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap), "+
				"    regular_module(restrict_ring(field_ring(X.ambient), X.functions)), "+
				"    Q)",
			By(
				spans,
				curve,
				pInK,
				qInK,
				fieldK,
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(K, A01, P),
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(K, A01, Q),
				constant_field_extension.ConstantChartDef.At(ring, A01, P),
				constant_field_extension.ConstantChartDef.At(ring, A01, Q)))
		a.Show(
			"two invertible ideals of the charts agreeing on the overlap form an invertible pair",
			By(
				invertibleP,
				invertibleQ,
				modules,
				gluing,
				pairs.Fst.At(P, Q),
				pairs.Snd.At(P, Q),
				invertible_lattice_pair.InvertibleLatticePairDef.At(
					baseRing, A0, A1, A01, a.TermAs[Prod[Set[A], Set[A]]]("(P, Q)")),
				lattice_pair.LatticePairDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(restrict_ring(field_ring(X.ambient), X.functions), X.overlap)"),
					A0,
					A1,
					a.TermAs[module_record.ModuleOps[A, A]](
						"regular_module(restrict_ring(field_ring(X.ambient), X.functions))"),
					a.TermAs[Prod[Set[A], Set[A]]]("(P, Q)"))))
	}),
})}
