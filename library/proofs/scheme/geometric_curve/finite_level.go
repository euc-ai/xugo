// The geometric curve as the union of its finite levels: a span over the
// closed constants is the union of the spans over the levels, a subspace of the
// function field is the trace of its extension, and an invertible pair of the
// geometric curve is the extension of an invertible pair of one level, of the
// same degree.

package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/invertible_fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GeometricChartFiniteLevel — the span over the closed constants is the union
// of the spans over the positive finite levels. A vector of the span needs
// finitely many closed constants, and finitely many of them lie at one level.
var GeometricChartFiniteLevel = geometricChartFiniteLevelThm{family.Add(registry.ProofEntry{
	Name: "GeometricChartFiniteLevel",
	Key:  "prop_31fee6d0df04c83f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// The constants of the level r.
			{Name: "constantsAt", Text: "λr:num. finite_constants(field_ring(M), card(k), r)"},
		},
		Binders: "∀M:field_on(A). ∀k S:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, k)",
			"finite(k)",
			"S ⊆ M.carrier",
		},
		Conclusion: "constant_chart(field_ring(M), algebraic_elements(M, k), S) = " +
			"⋃{constant_chart(field_ring(M), «constantsAt»(r), S) | r:num | 0 < r}",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, S *Expr[Set[A]],
		closed, subK, finiteK, inside Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		closedConstants := a.Have(
			"the closed constants are a subfield",
			"subfield(M, algebraic_elements(M, k))",
			By(subK, algebraic_element.AlgebraicElementsSubfield.Read(M).At(k)))
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[A]("x")
		a.Iff()
		a.Forward(
			"the finitely many scalars a geometric vector needs lie at one positive level",
			func(b *Argument, geometric Fact) {
				D, scalars := b.ObtainAs[Set[A]](
					"a vector of the span needs finitely many of its scalars",
					"∃D:set(A). "+
						"    finite(D) ∧ "+
						"    D ⊆ algebraic_elements(M, k) ∧ "+
						"    (∀R:ring_ops(A). "+
						"        module_on(R, regular_module(field_ring(M))) ∧ D ⊆ R.carrier ⇒ "+
						"        x ∈ module_span(R, regular_module(field_ring(M)), S))",
					By(
						geometric,
						inside,
						closedConstants,
						field_extension.SubfieldScalars.Read(M).At(closure),
						constant_field_extension.ConstantChartDef.At(ring, closure, S),
						linear_independence.SpanFiniteScalars.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(M), algebraic_elements(M, k))"),
							b.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))"),
							S,
							x)))
				r, level := b.ObtainAs[Nat](
					"finitely many closed constants lie at one positive level",
					"∃r:num. 0 < r ∧ D ⊆ «constantsAt»(r)",
					By(subK, finiteK, scalars, finite_field.FiniteAlgebraicSetAtLevel.Read(M).At(k, D)))
				levelConstants := b.TermAs[Set[A]]("«constantsAt»(r)")
				atLevel := b.Have(
					"the vector lies in the span over the constants of that level",
					"x ∈ constant_chart(field_ring(M), «constantsAt»(r), S)",
					By(
						closed,
						subK,
						finiteK,
						scalars,
						level,
						finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
						field_extension.SubfieldScalars.Read(M).At(levelConstants),
						constant_field_extension.ConstantChartDef.At(ring, levelConstants, S)))
				b.Show(
					"the level containing the vector is one of the positive levels",
					BySets(level, atLevel))
			})
		a.Backward(
			"the scalars at every positive level are algebraic over k",
			func(b *Argument, inUnion Fact) {
				r, member := b.ObtainAs[Nat](
					"choose a positive level whose chart contains the vector",
					"∃r:num. 0 < r ∧ x ∈ constant_chart(field_ring(M), «constantsAt»(r), S)",
					BySets(inUnion))
				included := b.Have(
					"enlarging the scalars puts the chart of that level inside the geometric chart",
					"constant_chart(field_ring(M), «constantsAt»(r), S) ⊆ "+
						"constant_chart(field_ring(M), algebraic_elements(M, k), S)",
					By(
						subK,
						finiteK,
						member,
						finite_field.FiniteConstantsInClosure.Read(M).At(k, r),
						constant_field_extension.ConstantChartScalarMono.At(
							ring, b.TermAs[Set[A]]("«constantsAt»(r)"), closure, S)))
				b.Show(
					"the geometric chart therefore contains the vector",
					BySets(member, included))
			})
	}),
})}

// GeometricChartContract — after extension to the closed constants, a linear
// subspace meets the original function field in itself. Each vector of the
// extended chart already belongs to a finite level, where contraction holds.
var GeometricChartContract = geometricChartContractThm{family.Add(registry.ProofEntry{
	Name: "GeometricChartContract", Key: "prop_b83fcb12f1e27a83",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			// The constants of the level r.
			{Name: "constantsAt", Text: "λr:num. finite_constants(field_ring(M), card(k), r)"},
		},
		Binders: "∀M:field_on(A). ∀K k S:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, K)",
			"finite(k)",
			"submodule(restrict_ring(field_ring(M), k), restrict_module(regular_module(field_ring(M)), K), S)",
		},
		Conclusion: "constant_chart(field_ring(M), algebraic_elements(M, k), S) ∩ K = S",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, S *Expr[Set[A]],
		closed, regular, finiteK, space Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		fields := a.Have(
			"S lies in the function field and k is a subfield of M",
			"subfield(M, k) ∧ S ⊆ K ∧ K ⊆ M.carrier",
			By(
				regular,
				space,
				function_field.RegularFunctionFieldDef.At(ops, k, K),
				submodule.SubmoduleSubset.Read(space),
				field.SubfieldSubset.At(ops, K)))
		levels := a.Have(
			"the extended subspace is the union of its finite charts",
			"constant_chart(field_ring(M), algebraic_elements(M, k), S) = "+
				"⋃{constant_chart(field_ring(M), «constantsAt»(r), S) | r:num | 0 < r}",
			By(
				closed,
				finiteK,
				fields,
				set_order.SubsetTrans.At(S, K, a.TermAs[Set[A]]("M.carrier")),
				GeometricChartFiniteLevel.Read(M).At(k, S)))
		contracted := a.Have(
			"each positive finite chart meets K in S",
			"∀r:num. 0 < r ⇒ constant_chart(field_ring(M), «constantsAt»(r), S) ∩ K = S",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				b.Show(
					"contract along the finite extension of constants",
					By(
						closed,
						regular,
						finiteK,
						space,
						positive,
						constant_galois.ConstantCompositeData.Read(M).At(K, k, r),
						constant_field_extension.ConstantChartContract.Read(M).At(
							K, k, b.TermAs[Set[A]]("«constantsAt»(r)"), S)))
			}))
		onePositive := a.Have(
			"level one occurs",
			"0 < 1",
			ByArith())
		a.Show(
			"intersect the nonempty union with K",
			BySets(contracted, levels, onePositive))
	}),
})}

// GeometricCurveFiniteLevel — the geometric function field and its three
// charts are the unions of those of the positive levels, increasing along
// divisibility, and every invertible pair of the geometric curve extends an
// invertible pair of one level, of the same degree. A level holding finitely
// many generators of the two lattices is a smooth curve, so its charts are
// Dedekind and the spans of the generators over them are invertible; the two
// spans agree on the overlap because their extensions to the closed constants
// do, and extending the constants keeps the degree.
var GeometricCurveFiniteLevel = geometricCurveFiniteLevelThm{family.Add(registry.ProofEntry{
	Name: "GeometricCurveFiniteLevel",
	Key:  "prop_8e3e50f85648368c",
	Reading: "The level 0 is left out: its constants would be the whole of M. " +
		"The unions are directed along divisibility, not along the order of the " +
		"levels. The extension of a pair of a level is always an invertible pair of " +
		"the geometric curve (PicZeroExtensionInjective); here the converse is stated.",
	Build: family.Sections(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "«geometricField» = ⋃{«levelField»(r) | r:num | 0 < r} ∧ " +
			"«geometricChart0» = ⋃{«levelChart0»(r) | r:num | 0 < r} ∧ " +
			"«geometricChart1» = ⋃{«levelChart1»(r) | r:num | 0 < r} ∧ " +
			"«geometricOverlap» = ⋃{«levelOverlap»(r) | r:num | 0 < r} ∧ " +
			"(∀r s:num. " +
			"    0 < r ∧ 0 < s ∧ r ∣ s ⇒ " +
			"    «levelField»(r) ⊆ «levelField»(s) ∧ " +
			"    «levelChart0»(r) ⊆ «levelChart0»(s) ∧ " +
			"    «levelChart1»(r) ⊆ «levelChart1»(s) ∧ " +
			"    «levelOverlap»(r) ⊆ «levelOverlap»(s)) ∧ " +
			"(∀N:prod(set(A), set(A)). " +
			"    «geometricInvertible»(N) ⇒ " +
			"    (∃r:num. ∃P:prod(set(A), set(A)). " +
			"        0 < r ∧ " +
			"        «levelInvertible»(r, P) ∧ " +
			"        N = «toGeometricPair»(P) ∧ " +
			"        «geometricDegree»(N) = «levelDegree»(r, P)))",
	}, func(ctx *Script, headline string) *GoalStackNode {

		// A finite set E of the level field spanning an invertible ideal I of
		// the first geometric chart spans an invertible ideal of the first
		// chart of the level, whose extension is I.
		descendComponent := ctx.Lemma(Statement{
			Binders: "∀X:geometric_curve_on(A). ∀r:num. ∀I E P:set(A).",
			Hypotheses: []string{
				"0 < r",
				"invertible_fractional(«geometricRing», «geometricChart0», I)",
				"finite(E)",
				"E ⊆ «levelField»(r)",
				"module_span(restrict_ring(«geometricRing», «geometricChart0»), " +
					"    regular_module(«geometricRing»), " +
					"    E) = " +
					"I",
				"P = constant_chart(field_ring(X.ambient), «levelChart0»(r), E)",
			},
			Conclusion: "«closedSpan»(P) = I ∧ " +
				"invertible_fractional(«levelRing»(r), «levelChart0»(r), P) ∧ " +
				"P ⊆ «levelField»(r)",
		}, func(
			a *Argument,
			x Fact,
			r *Expr[Nat],
			I, E, P *Expr[Set[A]],
			positive, invertible, finiteE, eInLevel, spans, pDef Fact,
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
			closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			geometricField, geometricChart0 :=
				a.TermAs[Set[A]]("«geometricField»"), a.TermAs[Set[A]]("«geometricChart0»")
			levelField := a.TermAs[Set[A]]("«levelField»(r)")
			levelChart0 := a.TermAs[Set[A]]("«levelChart0»(r)")
			geometric := a.Have(
				"the geometric field is a field under the operations "+
					"of M, its ring the restriction of the ring of M",
				"subfield(X.ambient, «geometricField») ∧ "+
					"field_on(«geometricFunctionField») ∧ "+
					"field_ring(«geometricFunctionField») = «geometricRing»",
				By(
					fieldK,
					smooth,
					GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
					field.RestrictFieldRing.At(ops, geometricField)))
			levelData := a.Have(
				"the level is a smooth curve inside the geometric field",
				"subfield(X.ambient, «levelField»(r)) ∧ "+
					"field_on(restrict_field(X.ambient, «levelField»(r))) ∧ "+
					"field_ring(restrict_field(X.ambient, «levelField»(r))) = «levelRing»(r) ∧ "+
					"«levelField»(r) ⊆ «geometricField» ∧ "+
					"«levelCurve»(r)",
				By(closed, fieldK, smooth, positive, FiniteLevelCurve.Read(x).At(r)))
			original := a.Have(
				"the constants of X form a finite field, its first chart a subring of its function field",
				"subfield(X.ambient, X.constants) ∧ "+
					"finite(X.constants) ∧ "+
					"subring(field_ring(X.ambient), X.chart0) ∧ "+
					"X.chart0 ⊆ X.functions",
				By(
					fieldK,
					smooth,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					smooth_curve.SmoothFiniteFieldCurveDef.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
					algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
			chart := a.Have(
				"the first chart of the level spans the first geometric chart",
				"subring(field_ring(X.ambient), «levelChart0»(r)) ∧ "+
					"«levelChart0»(r) ⊆ «levelField»(r) ∧ "+
					"subring(field_ring(X.ambient), «geometricChart0») ∧ "+
					"«geometricChart0» ⊆ «geometricField» ∧ "+
					"«closedSpan»(«levelChart0»(r)) = «geometricChart0»",
				By(closed, fieldK, smooth, positive, original, FiniteLevelCurve.Read(x).At(r)))
			inside := a.Have(
				"the generators lie in the geometric field and in M",
				"E ⊆ «geometricField» ∧ E ⊆ X.ambient.carrier",
				BySets(eInLevel, levelData, field.SubfieldSubset.At(ops, levelField)))
			geometricSpan := a.Have(
				"I is the span of E over the first geometric chart, read in M",
				"I = constant_chart(field_ring(X.ambient), «geometricChart0», E)",
				By(
					Normalized,
					geometric,
					chart,
					inside,
					spans,
					constant_field_extension.ConstantSpanInSubfield.Read(M).At(geometricField, geometricChart0, E),
					constant_field_extension.ConstantChartDef.At(ring, geometricChart0, E)))
			extends := a.Have(
				"spanning P over the closed constants gives I",
				"«closedSpan»(P) = I",
				By(
					pDef,
					original,
					chart,
					inside,
					geometricSpan,
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					constant_field_extension.ConstantChartOfSubringSpan.Read(M).At(closure, levelChart0, E)))
			nonzero := a.Have(
				"P is not zero, since its extension I is invertible",
				"P ≠ {X.ambient.zero}",
				By(
					geometric,
					chart,
					invertible,
					extends,
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					original,
					comm_ring.SubringRestrict.At(ring, geometricChart0, geometricField),
					fractional_ideal.InvertibleFractionalNonzero.At(
						a.TermAs[FieldOps[A]]("«geometricFunctionField»"), geometricChart0, I),
					constant_field_extension.ConstantChartOfZero.Read(M).At(closure, P),
					set_order.SubsetRefl.At(a.TermAs[Set[A]]("{X.ambient.zero}"))))
			levelSpan := a.Have(
				"P is the span of E over the first chart in the level field",
				"P = constant_chart(field_ring(restrict_field(X.ambient, «levelField»(r))), «levelChart0»(r), E)",
				By(
					pDef,
					levelData,
					chart,
					eInLevel,
					constant_field_extension.ConstantSpanInSubfield.Read(M).At(levelField, levelChart0, E),
					constant_field_extension.ConstantChartDef.At(ring, levelChart0, E),
					constant_field_extension.ConstantChartDef.At(
						a.TermAs[RingOps[A]]("field_ring(restrict_field(X.ambient, «levelField»(r)))"), levelChart0, E)))
			invertibleP := a.Have(
				"a nonzero span of finitely many functions over a chart of a smooth curve is invertible",
				"invertible_fractional(«levelRing»(r), «levelChart0»(r), P)",
				By(
					levelData,
					finiteE,
					eInLevel,
					levelSpan,
					nonzero,
					smooth_curve.SmoothChartSpanInvertible.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, «levelField»(r))"),
						a.TermAs[Set[A]]("«levelConstants»(r)"),
						levelChart0,
						a.TermAs[Set[A]]("«levelChart1»(r)"),
						a.TermAs[Set[A]]("«levelOverlap»(r)"),
						t,
						E,
						P)))
			a.Show(
				"P lies in the level field, as a span of a subset of it over a chart inside it",
				By(
					extends,
					invertibleP,
					pDef,
					levelData,
					chart,
					eInLevel,
					constant_field_extension.ConstantSpanSubspace.Read(M).At(levelField, levelChart0, levelChart0, E),
					set_order.SubsetRefl.At(levelChart0)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			x Fact,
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
			closure := a.TermAs[Set[A]]("algebraic_elements(X.ambient, X.constants)")
			original := a.Have(
				"the constants of X form a finite subfield of its function field, "+
					"over which that field is regular, and its charts are subrings of it",
				"subfield(X.ambient, X.constants) ∧ "+
					"finite(X.constants) ∧ "+
					"regular_function_field(X.ambient, X.constants, X.functions) ∧ "+
					"X.constants ⊆ X.functions ∧ "+
					"subring(field_ring(X.ambient), X.chart0) ∧ "+
					"subring(field_ring(X.ambient), X.chart1) ∧ "+
					"subring(field_ring(X.ambient), X.overlap) ∧ "+
					"X.chart0 ⊆ X.functions ∧ "+
					"X.chart1 ⊆ X.functions ∧ "+
					"X.overlap ⊆ X.functions",
				By(
					fieldK,
					smooth,
					curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
					smooth_curve.SmoothFiniteFieldCurveDef.At(
						a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t),
					curve_constant_extension.SmoothCurveRegular.Read(M).At(K, k, A0, A1, A01, t),
					algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
			inField := a.Have(
				"K and the three charts lie in M",
				"X.functions ⊆ X.ambient.carrier ∧ "+
					"X.chart0 ⊆ X.ambient.carrier ∧ "+
					"X.chart1 ⊆ X.ambient.carrier ∧ "+
					"X.overlap ⊆ X.ambient.carrier",
				BySets(fieldK, original, field.SubfieldSubset.At(ops, K)))
			chartUnions := a.Have(
				"each geometric chart is the union of the charts of the levels",
				"«geometricChart0» = ⋃{«levelChart0»(r) | r:num | 0 < r} ∧ "+
					"«geometricChart1» = ⋃{«levelChart1»(r) | r:num | 0 < r} ∧ "+
					"«geometricOverlap» = ⋃{«levelOverlap»(r) | r:num | 0 < r}",
				By(
					closed,
					original,
					inField,
					GeometricChartFiniteLevel.Read(M).At(k, A0),
					GeometricChartFiniteLevel.Read(M).At(k, A1),
					GeometricChartFiniteLevel.Read(M).At(k, A01)))
			levelsIncrease := a.Have(
				"the level fields and charts increase along divisibility",
				Statement{
					Binders:    "∀r s:num.",
					Hypotheses: []string{"0 < r", "0 < s", "r ∣ s"},
					Conclusion: "«levelField»(r) ⊆ «levelField»(s) ∧ " +
						"«levelChart0»(r) ⊆ «levelChart0»(s) ∧ " +
						"«levelChart1»(r) ⊆ «levelChart1»(s) ∧ " +
						"«levelOverlap»(r) ⊆ «levelOverlap»(s)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					s := b.FixAs[Nat]("s")
					divides := b.Assume()
					constantsR, constantsS :=
						b.TermAs[Set[A]]("«levelConstants»(r)"), b.TermAs[Set[A]]("«levelConstants»(s)")
					constantsIncrease := b.Have(
						"the constants of the levels are nested",
						"«levelConstants»(r) ⊆ «levelConstants»(s)",
						By(
							divides,
							finite_field.FiniteConstantsMono.Read(field.RingOn.Read(M)).At(
								b.TermAs[Nat]("card(X.constants)"), r, s)))
					b.Show(
						"take composites and spans over the nested constants",
						By(
							constantsIncrease,
							constant_composite.ConstantCompositeMono.At(ops, K, constantsR, constantsS),
							constant_field_extension.ConstantChartScalarMono.At(ring, constantsR, constantsS, A0),
							constant_field_extension.ConstantChartScalarMono.At(ring, constantsR, constantsS, A1),
							constant_field_extension.ConstantChartScalarMono.At(ring, constantsR, constantsS, A01)))
				}))
			closedOverK := a.Have(
				"a constant algebraic over k is algebraic over K",
				"algebraic_elements(X.ambient, X.constants) ⊆ algebraic_elements(X.ambient, X.functions)",
				BySets(
					original,
					algebraic_element.AlgebraicElementsDef.At(ops, k),
					algebraic_element.AlgebraicElementsDef.At(ops, K),
					algebraic_element.AlgebraicOverMono.Read(M)))
			levelCharts := a.Have(
				"each level field is the span of K over the constants of the level",
				Statement{
					Binders: "∀r:num.",
					Hypotheses: []string{
						"0 < r",
					},
					Conclusion: "«levelField»(r) = " +
						"constant_chart(field_ring(X.ambient), «levelConstants»(r), X.functions)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					positive := b.Assume()
					levelConstants := b.TermAs[Set[A]]("«levelConstants»(r)")
					b.Show(
						"the constants of the level are algebraic over k, hence over K",
						By(
							closed,
							fieldK,
							original,
							positive,
							closedOverK,
							finite_field.FiniteConstantsSubfield.Read(M).At(k, r),
							finite_field.FiniteConstantsInClosure.Read(M).At(k, r),
							set_order.SubsetTrans.At(
								levelConstants, closure, b.TermAs[Set[A]]("algebraic_elements(X.ambient, X.functions)")),
							constant_field_extension.ConstantCompositeEqChart.Read(M).At(K, levelConstants)))
				}))
			geometricChart := a.Have(
				"the geometric field is the span of K over the closed constants",
				"«geometricField» = "+
					"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, X.constants), X.functions)",
				By(
					fieldK,
					original,
					closedOverK,
					algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
					constant_field_extension.ConstantCompositeEqChart.Read(M).At(K, closure)))
			fieldUnion := a.Have(
				"so the geometric field is the union of the level fields",
				"«geometricField» = ⋃{«levelField»(r) | r:num | 0 < r}",
				BySets(
					closed,
					original,
					inField,
					geometricChart,
					levelCharts,
					GeometricChartFiniteLevel.Read(M).At(k, K)))
			pairDescent := a.Have(
				"an invertible pair of the geometric curve descends with its degree to a level",
				Statement{
					Binders:    "∀N:prod(set(A), set(A)).",
					Hypotheses: []string{"«geometricInvertible»(N)"},
					Conclusion: "∃r:num. ∃P:prod(set(A), set(A)). " +
						"    0 < r ∧ " +
						"    «levelInvertible»(r, P) ∧ " +
						"    N = «toGeometricPair»(P) ∧ " +
						"    «geometricDegree»(N) = «levelDegree»(r, P)",
				},
				Derive(func(b *Argument) {
					N := b.FixAs[Prod[Set[A], Set[A]]]("N")
					invertible := b.Assume()
					geometricChart0, geometricChart1, geometricOverlap :=
						b.TermAs[Set[A]]("«geometricChart0»"),
						b.TermAs[Set[A]]("«geometricChart1»"),
						b.TermAs[Set[A]]("«geometricOverlap»")
					data := readGeometricCurve(b, x)
					fieldG, ringG, overlapIn, biaffine := data.field, data.ring, data.overlapInField, data.biaffine
					components := b.Have(
						"the components of N are invertible ideals of the two geometric charts, inside the geometric field",
						"invertible_fractional(«geometricRing», «geometricChart0», fst(N)) ∧ "+
							"invertible_fractional(«geometricRing», «geometricChart1», snd(N)) ∧ "+
							"fst(N) ⊆ «geometricField» ∧ "+
							"snd(N) ⊆ «geometricField» ∧ "+
							"subring(«geometricRing», «geometricChart0») ∧ "+
							"subring(«geometricRing», «geometricChart1»)",
						By(
							ringG,
							overlapIn,
							biaffine,
							invertible,
							invertible_lattice_pair.InvertibleLatticePairDef.At(
								b.TermAs[RingOps[A]]("«geometricRing»"), geometricChart0, geometricChart1, geometricOverlap, N),
							invertible_lattice_pair.InvertibleChartsInField.Read(fieldG).At(
								geometricChart0, geometricChart1, geometricOverlap, N),
							invertible_lattice_pair.ChartRingsInField.Read(fieldG).At(
								geometricChart0, geometricChart1, geometricOverlap, t)))
					E, generateE := b.ObtainAs[Set[A]](
						"finitely many functions generate the first component",
						"∃E:set(A). "+
							"    finite(E) ∧ "+
							"    E ⊆ fst(N) ∧ "+
							"    module_span(restrict_ring(«geometricRing», «geometricChart0»), "+
							"        regular_module(«geometricRing»), "+
							"        E) = "+
							"    fst(N)",
						By(
							ringG,
							components,
							invertible_fractional_ideal.InvertibleGenerated.Read(fieldG).At(
								geometricChart0, b.TermAs[Set[A]]("fst(N)"))))
					J, generateJ := b.ObtainAs[Set[A]](
						"finitely many functions generate the second component",
						"∃J:set(A). "+
							"    finite(J) ∧ "+
							"    J ⊆ snd(N) ∧ "+
							"    module_span(restrict_ring(«geometricRing», «geometricChart1»), "+
							"        regular_module(«geometricRing»), "+
							"        J) = "+
							"    snd(N)",
						By(
							ringG,
							components,
							invertible_fractional_ideal.InvertibleGenerated.Read(fieldG).At(
								geometricChart1, b.TermAs[Set[A]]("snd(N)"))))
					generators := b.Have(
						"the two generating sets together are a finite subset of the geometric field",
						"finite(E ∪ J) ∧ E ∪ J ⊆ «geometricField»",
						BySets(generateE, generateJ, components, finite_set.FiniteUnion.At(E, J)))
					r, atLevel := b.ObtainAs[Nat](
						"one positive level holds both generating sets",
						"∃r:num. 0 < r ∧ E ∪ J ⊆ «levelField»(r)",
						By(
							generators,
							fieldUnion,
							levelsIncrease,
							nat_divides.DivisibilityUnionFiniteSubset.At(
								b.TermAs[Fun2[Nat, A, Bool]]("«levelField»"), b.TermAs[Set[A]]("E ∪ J"))))
					inLevel := b.Have(
						"each generating set lies in the level field",
						"E ⊆ «levelField»(r) ∧ J ⊆ «levelField»(r)",
						BySets(atLevel))
					P, pDef := b.LetAs[Set[A]]("P", "constant_chart(field_ring(X.ambient), «levelChart0»(r), E)")
					Q, qDef := b.LetAs[Set[A]]("Q", "constant_chart(field_ring(X.ambient), «levelChart1»(r), J)")
					descendsP := b.Have(
						"P descends the first component",
						"«closedSpan»(P) = fst(N) ∧ "+
							"invertible_fractional(«levelRing»(r), «levelChart0»(r), P) ∧ "+
							"P ⊆ «levelField»(r)",
						By(
							M,
							closed,
							fieldK,
							smooth,
							atLevel,
							components,
							generateE,
							inLevel,
							pDef,
							At(Read(descendComponent, x), r, b.TermAs[Set[A]]("fst(N)"), E, P)))
					descendsQ := b.Have(
						"Q descends the second component, read through the interchange of the charts",
						"«closedSpan»(Q) = snd(N) ∧ "+
							"invertible_fractional(«levelRing»(r), «levelChart1»(r), Q) ∧ "+
							"Q ⊆ «levelField»(r)",
						By(
							M,
							closed,
							fieldK,
							smooth,
							curve_constant_extension.CurveChartsInField.Read(M).At(K, k, A0, A1, A01, t),
							atLevel,
							components,
							generateJ,
							inLevel,
							qDef,
							At(
								Read(descendComponent, Read(smooth_curve.GeometricCurveSwap, x)),
								r,
								b.TermAs[Set[A]]("snd(N)"),
								J,
								Q)))
					levelGeometric := b.Have(
						"the level is a smooth curve whose closed constants, "+
							"geometric field and closed charts are those of X",
						"subfield(X.ambient, «levelField»(r)) ∧ "+
							"«levelCurve»(r) ∧ "+
							"algebraic_elements(X.ambient, «levelConstants»(r)) = "+
							"algebraic_elements(X.ambient, X.constants) ∧ "+
							"constant_composite(X.ambient, «levelField»(r), algebraic_elements(X.ambient, X.constants)) = "+
							"«geometricField» ∧ "+
							"«closedSpan»(«levelChart0»(r)) = «geometricChart0» ∧ "+
							"«closedSpan»(«levelChart1»(r)) = «geometricChart1» ∧ "+
							"«closedSpan»(«levelOverlap»(r)) = «geometricOverlap»",
						By(closed, fieldK, smooth, atLevel, original, FiniteLevelCurve.Read(x).At(r)))
					readAtLevel := b.Have(
						"read with the closed constants of the level, N is an invertible pair "+
							"of its geometric curve, its components the closed spans of P and Q",
						"invertible_lattice_pair(restrict_ring(field_ring(X.ambient), "+
							"        constant_composite(X.ambient, "+
							"            «levelField»(r), "+
							"            algebraic_elements(X.ambient, «levelConstants»(r)))), "+
							"    constant_chart(field_ring(X.ambient), "+
							"        algebraic_elements(X.ambient, «levelConstants»(r)), "+
							"        «levelChart0»(r)), "+
							"    constant_chart(field_ring(X.ambient), "+
							"        algebraic_elements(X.ambient, «levelConstants»(r)), "+
							"        «levelChart1»(r)), "+
							"    constant_chart(field_ring(X.ambient), "+
							"        algebraic_elements(X.ambient, «levelConstants»(r)), "+
							"        «levelOverlap»(r)), "+
							"    N) ∧ "+
							"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, «levelConstants»(r)), P) = "+
							"fst(N) ∧ "+
							"constant_chart(field_ring(X.ambient), algebraic_elements(X.ambient, «levelConstants»(r)), Q) = "+
							"snd(N)",
						By(invertible, descendsP, descendsQ, levelGeometric))
					descended := b.Have(
						"P and Q form an invertible pair of the level",
						"«levelInvertible»(r, (P, Q))",
						By(
							M,
							closed,
							levelGeometric,
							readAtLevel,
							descendsP,
							descendsQ,
							DescendedPairInvertible.Read(levelCurve(b, x, atLevel)).At(N, P, Q)))
					extension := b.Have(
						"its extension is N",
						"N = «toGeometricPair»((P, Q))",
						By(
							descendsP,
							descendsQ,
							curve_constant_extension.LatticePairConstantExtensionDef.At(
								ring, closure, b.TermAs[Prod[Set[A], Set[A]]]("(P, Q)")),
							pairs.PairEta.At(N),
							pairs.Fst.At(P, Q),
							pairs.Snd.At(P, Q)))
					degree := b.Have(
						"extending the constants of the level keeps the degree",
						"«geometricDegree»(N) = «levelDegree»(r, (P, Q))",
						By(
							M,
							closed,
							fieldK,
							smooth,
							atLevel,
							FiniteLevelCurve.Read(x).At(r),
							original,
							descended,
							extension,
							algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
							set_order.SubsetRefl.At(closure),
							curve_constant_extension.LatticePairConstantExtensionDef.At(
								ring, closure, b.TermAs[Prod[Set[A], Set[A]]]("(P, Q)")),
							curve_constant_extension.ConstantChartDegree.Read(M).At(
								b.TermAs[Set[A]]("«levelField»(r)"),
								b.TermAs[Set[A]]("«levelConstants»(r)"),
								closure,
								b.TermAs[Set[A]]("«levelChart0»(r)"),
								b.TermAs[Set[A]]("«levelChart1»(r)"),
								b.TermAs[Set[A]]("«levelOverlap»(r)"),
								t,
								b.TermAs[Prod[Set[A], Set[A]]]("(P, Q)"))))
					b.Take(r)
					b.Take(b.TermAs[Prod[Set[A], Set[A]]]("(P, Q)"))
					b.Show(
						"the level r and the pair (P, Q) witness the descent",
						By(atLevel, descended, extension, degree))
				}))
			a.Show(
				"the field and chart unions, their growth, and the descent of invertible pairs",
				By(fieldUnion, chartUnions, levelsIncrease, pairDescent))
		})
	})})}
