// pair_extension.go — the pairs of a curve under extension of the constants
// along l: each chart module of a pair is replaced by its span over l. The
// extension commutes with scaling and with the product of pairs, takes an
// invertible pair to an invertible pair and the class of a pair to the class of
// its extension; for a regular function field and l algebraic over its
// constants it keeps the degree.

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

type latticePair = Prod[Set[A], Set[A]]

// PairConstantExtensionScale — extending the constants commutes with scaling
// a pair: the chart of a scaled chart module is the scaled chart
// (ConstantChartScale).
var PairConstantExtensionScale = pairConstantExtensionScaleThm{family.Add(registry.ProofEntry{
	Name: "PairConstantExtensionScale",
	Key:  "prop_c9e57b7e15ca652f",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l:set(A). ∀X:prod(set(A), set(A)). ∀a:A.",
		Hypotheses: []string{
			"subfield(M, l)",
			"a ∈ M.carrier",
			"fst(X) ⊆ M.carrier",
			"snd(X) ⊆ M.carrier",
		},
		Conclusion: "«extendedPair»(lattice_pair_scale(a, X)) = lattice_pair_scale(a, «extendedPair»(X))",
	}, func(
		arg *Argument,
		M field.FieldFact[on.M],
		l *Expr[Set[A]],
		X *Expr[latticePair],
		a *Expr[A],
		lSubfield, aIn, fstIn, sndIn Fact,
	) {
		am := arg.MemberOf[on.M](a, aIn)
		arg.Show(
			"the chart of each scaled chart module is the scaled chart",
			Simp(
				Fwd(LatticePairConstantExtensionDef),
				Fwd(invertible_lattice_pair.LatticePairScaleDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd)),
			By(
				lSubfield,
				fstIn,
				sndIn,
				constant_field_extension.ConstantChartScale.Read(M).At(l, arg.TermAs[Set[A]]("fst(X)"), am),
				constant_field_extension.ConstantChartScale.Read(M).At(l, arg.TermAs[Set[A]]("snd(X)"), am)))
	}),
})}

// CurveClassConstantExtensionOfClass — on the class of a pair X of the curve
// over K, the extension of classes is the class of the extension of X over a
// field H holding K: a member of the class of X is a nonzero multiple a · X with
// a in K, its extension is a times the extension of X (PairConstantExtensionScale),
// and a lies in H, so the two extensions have one class.
var CurveClassConstantExtensionOfClass = curveClassConstantExtensionOfClassThm{family.Add(registry.ProofEntry{
	Name: "CurveClassConstantExtensionOfClass",
	Key:  "prop_e59c71766868fb5",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K H l A₀ A₁ A₀₁:set(A). ∀t:A. ∀X:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, H)",
			"subfield(M, l)",
			"K ⊆ H",
			"fst(X) ⊆ K",
			"snd(X) ⊆ K",
			"A₀₁ ⊆ H",
			"biaffine(restrict_ring(«scalars»(H), A₀₁), A₀, A₁, t, M.inv(t))",
			"invertible_lattice_pair(«scalars»(H), A₀, A₁, A₀₁, «extendedPair»(X))",
		},
		Conclusion: "curve_class_constant_extension(field_ring(M), " +
			"    H, " +
			"    l, " +
			"    curve_pair_class(«ambientRing», X)) = " +
			"curve_pair_class(«scalars»(H), «extendedPair»(X))",
	}, func(
		arg *Argument,
		M field.FieldFact[on.M],
		K, H, l, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		X *Expr[latticePair],
		subK, subH, subL, kInH, fstIn, sndIn, overlapIn, biaffine, invertible Fact,
	) {
		ops := arg.TermAs[FieldOps[A]]("M")
		ring := arg.TermAs[RingOps[A]]("field_ring(M)")
		fieldK := arg.TermAs[FieldOps[A]]("restrict_field(M, K)")
		fieldH := arg.TermAs[FieldOps[A]]("restrict_field(M, H)")
		extended := arg.TermAs[latticePair]("«extendedPair»(X)")
		fields := arg.Have(
			"K and H are fields under the operations of M, inside it",
			"field_on(restrict_field(M, K)) ∧ field_on(restrict_field(M, H)) ∧ K ⊆ M.carrier ∧ H ⊆ M.carrier",
			By(subK, subH, field.SubfieldFieldOn.Read(M).At(K), field.SubfieldFieldOn.Read(M).At(H)))
		operations := arg.Have(
			"their rings are the restrictions of the ring of M, with its zero, one, product and inverse",
			"field_ring(restrict_field(M, K)) = «ambientRing» ∧ "+
				"field_ring(restrict_field(M, H)) = «scalars»(H) ∧ "+
				"«ambientRing».carrier = K ∧ "+
				"«ambientRing».zero = M.zero ∧ "+
				"«ambientRing».mul = M.mul ∧ "+
				"«scalars»(H).carrier = H ∧ "+
				"«scalars»(H).zero = M.zero ∧ "+
				"«scalars»(H).mul = M.mul ∧ "+
				"restrict_field(M, K).one = M.one ∧ "+
				"restrict_field(M, K).zero = M.zero ∧ "+
				"restrict_field(M, K).carrier = K ∧ "+
				"restrict_field(M, H).carrier = H ∧ "+
				"restrict_field(M, H).zero = M.zero ∧ "+
				"restrict_field(M, H).inv = M.inv",
			By(
				field.RestrictFieldRing.At(ops, K),
				field.RestrictFieldRing.At(ops, H),
				field.RestrictFieldDef.At(ops, K),
				field.RestrictFieldDef.At(ops, H),
				module_record.RestrictRingDef.At(ring, K),
				module_record.RestrictRingDef.At(ring, H),
				field.FieldRingDef.At(ops),
				field.FieldMulDef,
				field.FieldZeroDef,
				field.FieldOneDef,
				field.FieldInvDef,
				field.FieldCarrierDef,
				module_record.RingMulDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef))
		own := arg.Have(
			"X lies in its own class, as 1 · X",
			"X ∈ curve_pair_class(«ambientRing», X)",
			By(
				fields,
				operations,
				fstIn,
				sndIn,
				field.OneNotZeroOn.At(fieldK),
				field.SubfieldOne.At(ops, K),
				subK,
				invertible_lattice_pair.ScaleOne.At(fieldK, X),
				curve_degree.InPairClass.At(arg.TermAs[RingOps[A]]("«ambientRing»"), X, X)))
		scaled := arg.Have(
			"scaling by a function of K commutes with the extension",
			"∀a:A. a ∈ K ⇒ «extendedPair»(lattice_pair_scale(a, X)) = lattice_pair_scale(a, «extendedPair»(X))",
			Derive(func(b *Argument) {
				a := b.FixAs[A]("a")
				aInK := b.Assume()
				inField := b.Have(
					"a and the chart modules of X lie in M",
					"a ∈ M.carrier ∧ fst(X) ⊆ M.carrier ∧ snd(X) ⊆ M.carrier",
					BySets(aInK, fstIn, sndIn, fields))
				b.Show(
					"the chart of a scaled chart module is the scaled chart",
					By(M, subL, inField, PairConstantExtensionScale.At(ops, l, X, a)))
			}))
		chartsInH := arg.Have(
			"the chart modules of the extension of X lie in H",
			"fst(«extendedPair»(X)) ⊆ H ∧ snd(«extendedPair»(X)) ⊆ H",
			By(
				fields,
				operations,
				invertible,
				invertible_lattice_pair.InvertibleChartsInField.At(fieldH, A0, A1, A01, extended)))
		same := arg.Have(
			"the extension of each member of the class of X has the class of the extension of X",
			Statement{
				Binders:    "∀N:prod(set(A), set(A)).",
				Hypotheses: []string{"N ∈ curve_pair_class(«ambientRing», X)"},
				Conclusion: "curve_pair_class(«scalars»(H), «extendedPair»(N)) = " +
					"curve_pair_class(«scalars»(H), «extendedPair»(X))",
			},
			Derive(func(b *Argument) {
				N := b.FixAs[latticePair]("N")
				member := b.Assume()
				a, multiple := b.ObtainAs[A](
					"N is a nonzero multiple of X by a function of K",
					"∃a:A. a ∈ K ∧ a ≠ M.zero ∧ N = lattice_pair_scale(a, X)",
					By(member, operations, curve_degree.InPairClass.At(b.TermAs[RingOps[A]]("«ambientRing»"), X, N)))
				inH := b.Have(
					"a is a nonzero function of H",
					"a ∈ H ∧ a ≠ M.zero",
					BySets(kInH, multiple))
				extendedN := b.Have(
					"so the extension of N is a times the extension of X",
					"«extendedPair»(N) = lattice_pair_scale(a, «extendedPair»(X))",
					By(multiple, scaled.At(a)))
				invertibleN := b.Have(
					"a nonzero multiple of an invertible pair is invertible",
					"invertible_lattice_pair(«scalars»(H), A₀, A₁, A₀₁, «extendedPair»(N))",
					By(
						fields,
						operations,
						overlapIn,
						biaffine,
						invertible,
						chartsInH,
						inH,
						extendedN,
						invertible_lattice_pair.InvertibleLatticeScale.At(fieldH, A0, A1, A01, t, a, extended)))
				b.Show(
					"pairs related by a nonzero multiple have one class",
					By(
						fields,
						operations,
						overlapIn,
						biaffine,
						invertible,
						invertibleN,
						inH,
						extendedN,
						curve_degree.PairClassEqIff.At(
							fieldH, A0, A1, A01, t, extended, b.TermAs[latticePair]("«extendedPair»(N)"))))
			}))
		multiples := arg.Have(
			"over H, a multiple of a pair is a member of its class",
			"∀U V:prod(set(A), set(A)). "+
				"    curve_pair_multiple(«scalars»(H), U, V) ⇔ V ∈ curve_pair_class(«scalars»(H), U)",
			BySets(curve_degree.CurvePairClassDef, equivalence.EquivalenceClassDef))
		arg.Show(
			"the extension of the class is the union of the "+
				"classes of the extensions of its members, all one class",
			Unfold(CurveClassConstantExtensionDef),
			BySets(own, same, multiples))
	}),
})}

// PairConstantExtensionInvertible — the extension along a field of constants l
// of an invertible pair over subrings of a subfield K is an invertible pair of M
// over the charts of the subrings: each chart module extends to an invertible
// ideal of the extended chart (ConstantChartInvertible), and the two still span
// one module over the chart of the overlap, the chart of a span over A₀₁ being
// the span over the chart of A₀₁.
var PairConstantExtensionInvertible = pairConstantExtensionInvertibleThm{family.Add(registry.ProofEntry{
	Name: "PairConstantExtensionInvertible",
	Key:  "prop_242223c409cf6415",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K l A₀ A₁ A₀₁:set(A). ∀X:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"subring(field_ring(M), A₀)",
			"subring(field_ring(M), A₁)",
			"subring(field_ring(M), A₀₁)",
			"A₀ ⊆ K",
			"A₁ ⊆ K",
			"A₀₁ ⊆ K",
			"«ambientInvertible»(X)",
		},
		Conclusion: "invertible_lattice_pair(field_ring(M), " +
			"    «chart»(A₀), " +
			"    «chart»(A₁), " +
			"    «chart»(A₀₁), " +
			"    «extendedPair»(X))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l, A0, A1, A01 *Expr[Set[A]],
		X *Expr[latticePair],
		subK, subL, ring0, ring1, ring01, in0, in1, in01, invertible Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))")
		first, second := a.TermAs[Set[A]]("fst(X)"), a.TermAs[Set[A]]("snd(X)")
		chart0, chart1, chart01 :=
			a.TermAs[Set[A]]("«chart»(A₀)"), a.TermAs[Set[A]]("«chart»(A₁)"), a.TermAs[Set[A]]("«chart»(A₀₁)")
		chartFirst, chartSecond := a.TermAs[Set[A]]("«chart»(fst(X))"), a.TermAs[Set[A]]("«chart»(snd(X))")
		parts := a.Conjuncts(
			a.Unfolded(invertible, invertible_lattice_pair.InvertibleLatticePairDef),
			"fst(X) is an invertible ideal of A₀ in K",
			"snd(X) is an invertible ideal of A₁ in K",
			"the two span one module over A₀₁ in K")
		fieldK := a.Have(
			"K is a field under the operations of M, its ring the restriction of the ring of M",
			"field_on(restrict_field(M, K)) ∧ field_ring(restrict_field(M, K)) = «ambientRing»",
			By(subK, field.SubfieldFieldOn.Read(M).At(K), field.RestrictFieldRing.At(ops, K)))
		inK := a.Have(
			"the chart modules of X lie in K",
			"fst(X) ⊆ K ∧ snd(X) ⊆ K",
			By(
				fieldK,
				invertible,
				invertible_lattice_pair.InvertibleChartsInField.At(
					a.TermAs[FieldOps[A]]("restrict_field(M, K)"), A0, A1, A01, X)))
		inM := a.Have(
			"and so in M",
			"fst(X) ⊆ M.carrier ∧ snd(X) ⊆ M.carrier",
			BySets(inK, subK, field.SubfieldSubset.At(ops, K)))
		overlap := a.Have(
			"in M, the chart modules of X span one module over A₀₁",
			"constant_chart(field_ring(M), A₀₁, fst(X)) = constant_chart(field_ring(M), A₀₁, snd(X))",
			By(
				parts[2],
				subK,
				ring01,
				in01,
				inK,
				lattice_pair.LatticePairDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(«ambientRing», A₀₁)"),
					A0,
					A1,
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«ambientRing»)"),
					X),
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(K, A01, first),
				constant_field_extension.ConstantSpanInSubfield.Read(M).At(K, A01, second),
				constant_field_extension.ConstantChartDef.At(ring, A01, first),
				constant_field_extension.ConstantChartDef.At(ring, A01, second)))
		overlapRing := a.Have(
			"the chart of A₀₁ is a subring holding l",
			"subring(field_ring(M), «chart»(A₀₁)) ∧ l ⊆ «chart»(A₀₁)",
			By(subL, ring01, constant_field_extension.ConstantChartSubring.Read(M).At(l, A01)))
		glue := a.Have(
			"so the charts of the two chart modules span one module over the chart of A₀₁",
			"constant_chart(field_ring(M), «chart»(A₀₁), «chart»(fst(X))) = "+
				"constant_chart(field_ring(M), «chart»(A₀₁), «chart»(snd(X)))",
			CalcEq(
				Leg(
					a.TermAs[Set[A]]("constant_chart(field_ring(M), «chart»(A₀₁), fst(X))"),
					"over the chart of A₀₁, spanning fst(X) over l first changes nothing",
					By(overlapRing, inM, constant_field_extension.ConstantChartOfChart.Read(M).At(l, chart01, first))),
				Leg(
					a.TermAs[Set[A]]("«chart»(constant_chart(field_ring(M), A₀₁, fst(X)))"),
					"which is the chart of the span of fst(X) over A₀₁",
					By(
						subL,
						ring01,
						inM,
						constant_field_extension.ConstantChartOfSubringSpan.Read(M).At(l, A01, first))),
				Leg(
					a.TermAs[Set[A]]("«chart»(constant_chart(field_ring(M), A₀₁, snd(X)))"),
					"the span of snd(X) over A₀₁ is the same",
					By(Normalized, overlap)),
				Leg(
					a.TermAs[Set[A]]("constant_chart(field_ring(M), «chart»(A₀₁), snd(X))"),
					"whose chart is the span of snd(X) over the chart of A₀₁",
					By(
						subL,
						ring01,
						inM,
						constant_field_extension.ConstantChartOfSubringSpan.Read(M).At(l, A01, second))),
				FinalLeg(
					"spanning snd(X) over l first changes nothing there",
					By(
						overlapRing,
						inM,
						constant_field_extension.ConstantChartOfChart.Read(M).At(l, chart01, second)))))
		idealsInM := a.Have(
			"in M, the chart modules of X are invertible ideals of A₀ and A₁",
			"invertible_fractional(field_ring(M), A₀, fst(X)) ∧ "+
				"invertible_fractional(field_ring(M), A₁, snd(X))",
			By(
				subK,
				ring0,
				ring1,
				in0,
				in1,
				parts[0],
				parts[1],
				fieldK,
				fractional_ideal.InvertibleFieldExtension.Read(M).At(K, A0, first),
				fractional_ideal.InvertibleFieldExtension.Read(M).At(K, A1, second)))
		ideals := a.Have(
			"so their charts are invertible ideals of the charts of A₀ and A₁",
			"invertible_fractional(field_ring(M), «chart»(A₀), «chart»(fst(X))) ∧ "+
				"invertible_fractional(field_ring(M), «chart»(A₁), «chart»(snd(X)))",
			By(
				subL,
				ring0,
				ring1,
				idealsInM,
				constant_field_extension.ConstantChartInvertible.Read(M).At(l, A0, first),
				constant_field_extension.ConstantChartInvertible.Read(M).At(l, A1, second)))
		modules := a.Have(
			"so they are submodules over those charts, and M is a module over the chart of A₀₁",
			"submodule(«scalars»(«chart»(A₀)), regular_module(field_ring(M)), «chart»(fst(X))) ∧ "+
				"submodule(«scalars»(«chart»(A₁)), regular_module(field_ring(M)), «chart»(snd(X))) ∧ "+
				"module_on(«scalars»(«chart»(A₀₁)), regular_module(field_ring(M)))",
			By(
				ideals,
				overlapRing,
				fractional_ideal.InvertibleFractionalDef.At(ring, chart0, chartFirst),
				fractional_ideal.InvertibleFractionalDef.At(ring, chart1, chartSecond),
				fractional_ideal.FieldModuleOn.Read(M).At(chart01)))
		components := a.Have(
			"the chart modules of the extension of X are the charts of those of X",
			"fst(«extendedPair»(X)) = «chart»(fst(X)) ∧ snd(«extendedPair»(X)) = «chart»(snd(X))",
			By(
				LatticePairConstantExtensionDef.At(ring, l, X),
				pairs.Fst.At(chartFirst, chartSecond),
				pairs.Snd.At(chartFirst, chartSecond)))
		a.Show(
			"two invertible ideals of the charts spanning one module "+
				"over the chart of the overlap form an invertible pair",
			By(
				ideals,
				modules,
				glue,
				components,
				invertible_lattice_pair.InvertibleLatticePairDef.At(
					ring, chart0, chart1, chart01, a.TermAs[latticePair]("«extendedPair»(X)")),
				lattice_pair.LatticePairDef.At(
					a.TermAs[RingOps[A]]("«scalars»(«chart»(A₀₁))"),
					chart0,
					chart1,
					ambient,
					a.TermAs[latticePair]("«extendedPair»(X)")),
				constant_field_extension.ConstantChartDef.At(ring, chart01, chartFirst),
				constant_field_extension.ConstantChartDef.At(ring, chart01, chartSecond),
				module_record.RestrictRingTwice))
	}),
})}

// PairConstantExtensionMul — extending the constants along l carries the
// product of two pairs of invertible ideals over K to the product of their
// extensions over K(l). Chart by chart, an invertible ideal over K lies in K,
// the product over K is the product in M (FractionalMulSubfield), its chart
// is the product of the charts (ConstantChartFractionalMul), and that product
// lies in K(l).
var PairConstantExtensionMul = pairConstantExtensionMulThm{family.Add(registry.ProofEntry{
	Name: "PairConstantExtensionMul",
	Key:  "prop_49416818d2ead8ea",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K l A₀ A₁:set(A). ∀X Y:prod(set(A), set(A)).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"subring(field_ring(M), A₀)",
			"subring(field_ring(M), A₁)",
			"A₀ ⊆ K",
			"A₁ ⊆ K",
			"invertible_fractional(«ambientRing», A₀, fst(X))",
			"invertible_fractional(«ambientRing», A₁, snd(X))",
			"invertible_fractional(«ambientRing», A₀, fst(Y))",
			"invertible_fractional(«ambientRing», A₁, snd(Y))",
		},
		Conclusion: "«extendedPair»(lattice_pair_mul(«ambientRing», A₀, A₁, X, Y)) = " +
			"lattice_pair_mul(«extendedRing», «chart»(A₀), «chart»(A₁), «extendedPair»(X), «extendedPair»(Y))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l, A0, A1 *Expr[Set[A]],
		X, Y *Expr[latticePair],
		subK, subL, ring0, ring1, in0, in1, firstX, secondX, firstY, secondY Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		ambientRing := a.TermAs[RingOps[A]]("«ambientRing»")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		fields := a.Have(
			"K and K(l) are fields under the operations of M, their rings the restrictions of the ring of M",
			"field_on(restrict_field(M, K)) ∧ "+
				"field_ring(restrict_field(M, K)) = «ambientRing» ∧ "+
				"subfield(M, constant_composite(M, K, l)) ∧ "+
				"field_ring(restrict_field(M, constant_composite(M, K, l))) = «extendedRing»",
			By(
				subK,
				subL,
				field.SubfieldFieldOn.Read(M).At(K),
				field.RestrictFieldRing.At(ops, K),
				constant_composite.ConstantCompositeSubfield.Read(M).At(K, l),
				field.RestrictFieldRing.At(ops, composite)))
		product := a.Have(
			"the chart of a product of invertible ideals over K is the product over K(l) of the charts",
			Statement{
				Binders: "∀S U V:set(A).",
				Hypotheses: []string{
					"subring(field_ring(M), S)",
					"S ⊆ K",
					"invertible_fractional(«ambientRing», S, U)",
					"invertible_fractional(«ambientRing», S, V)",
				},
				Conclusion: "«chart»(fractional_mul(«ambientRing», S, U, V)) = " +
					"fractional_mul(«extendedRing», «chart»(S), «chart»(U), «chart»(V))",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[A]]("S")
				U := b.FixAs[Set[A]]("U")
				V := b.FixAs[Set[A]]("V")
				ideals := b.Assume()
				chartS, chartU, chartV :=
					b.TermAs[Set[A]]("«chart»(S)"), b.TermAs[Set[A]]("«chart»(U)"), b.TermAs[Set[A]]("«chart»(V)")
				overS := b.TermAs[RingOps[A]]("restrict_ring(«ambientRing», S)")
				regularK := b.TermAs[module_record.ModuleOps[A, A]]("regular_module(«ambientRing»)")
				inK := b.Have(
					"U and V are submodules over S of K, so they lie in K",
					"U ⊆ K ∧ V ⊆ K",
					By(
						ideals,
						fractional_ideal.InvertibleFractionalDef.At(ambientRing, S, U),
						fractional_ideal.InvertibleFractionalDef.At(ambientRing, S, V),
						submodule.SubmoduleSubset.At(overS, regularK, U),
						submodule.SubmoduleSubset.At(overS, regularK, V)))
				inM := b.Have(
					"U and V are invertible ideals of S in M, so submodules over S",
					"submodule(«scalars»(S), regular_module(field_ring(M)), U) ∧ "+
						"submodule(«scalars»(S), regular_module(field_ring(M)), V)",
					By(
						subK,
						ideals,
						fields,
						fractional_ideal.InvertibleFieldExtension.Read(M).At(K, S, U),
						fractional_ideal.InvertibleFieldExtension.Read(M).At(K, S, V),
						fractional_ideal.InvertibleFractionalDef.At(ring, S, U),
						fractional_ideal.InvertibleFractionalDef.At(ring, S, V)))
				charts := b.Have(
					"the chart of S is a subring, and the charts of S, U and V lie in K(l)",
					"subring(field_ring(M), «chart»(S)) ∧ "+
						"«chart»(S) ⊆ constant_composite(M, K, l) ∧ "+
						"«chart»(U) ⊆ constant_composite(M, K, l) ∧ "+
						"«chart»(V) ⊆ constant_composite(M, K, l)",
					By(
						subK,
						subL,
						ideals,
						inK,
						constant_field_extension.ConstantChartSubring.Read(M).At(l, S),
						constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, S),
						constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, U),
						constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, V)))
				b.Show(
					"form the product in M, take its chart, and read the product of the charts in K(l)",
					CalcEq(
						Leg(
							b.TermAs[Set[A]]("«chart»(fractional_mul(field_ring(M), S, U, V))"),
							"the product over K is the product in M",
							By(subK, ideals, inK, fields, fractional_ideal.FractionalMulSubfield.Read(M).At(K, S, U, V))),
						Leg(
							b.TermAs[Set[A]]("fractional_mul(field_ring(M), «chart»(S), «chart»(U), «chart»(V))"),
							"the chart of a product is the product of the charts",
							By(subL, ideals, inM, constant_field_extension.ConstantChartFractionalMul.Read(M).At(l, S, U, V))),
						FinalLeg(
							"which is their product in K(l)",
							By(
								fields,
								charts,
								fractional_ideal.FractionalMulSubfield.Read(M).At(composite, chartS, chartU, chartV)))))
			}))
		a.Show(
			"chart by chart, the product extends to the product of the extensions",
			Simp(
				Fwd(LatticePairConstantExtensionDef),
				Fwd(invertible_lattice_pair.LatticePairMulDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd)),
			By(
				ring0,
				ring1,
				in0,
				in1,
				firstX,
				secondX,
				firstY,
				secondY,
				product.At(A0, a.TermAs[Set[A]]("fst(X)"), a.TermAs[Set[A]]("fst(Y)")),
				product.At(A1, a.TermAs[Set[A]]("snd(X)"), a.TermAs[Set[A]]("snd(Y)"))))
	}),
})}

// PairConstantExtension — for a curve over the line whose function field K is
// regular over its constants k, and l algebraic over k, the extension along l of
// an invertible pair is an invertible pair of the curve over K(l), of the same
// degree, and the extension of its class is the class of the extension. Read in
// the field K(l), PairConstantExtensionInvertible makes the extension invertible
// there; ConstantChartDegree keeps the degree; CurveClassConstantExtensionOfClass
// gives the class.
var PairConstantExtension = pairConstantExtensionThm{family.Add(registry.ProofEntry{
	Name: "PairConstantExtension",
	Key:  "prop_c545172d17ee0722",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l A₀ A₁ A₀₁:set(A). ∀t:A. ∀X:prod(set(A), set(A)).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"«ambientCurveOverLine»",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"«ambientInvertible»(X)",
		},
		Conclusion: "«extendedInvertible»(«extendedPair»(X)) ∧ " +
			"«extendedDegree»(«extendedPair»(X)) = curve_degree(«ambientRing», k, A₀, A₁, A₀₁, X) ∧ " +
			"«extendedClass»(curve_pair_class(«ambientRing», X)) = " +
			"curve_pair_class(«extendedRing», «extendedPair»(X))",
		Abbrev: Abbrev{
			{Name: "compositeRing", Text: "field_ring(restrict_field(M, constant_composite(M, K, l)))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		X *Expr[latticePair],
		regular, curve, subL, kInL, algebraic, invertible Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		fieldK := a.TermAs[FieldOps[A]]("restrict_field(M, K)")
		fieldH := a.TermAs[FieldOps[A]]("restrict_field(M, constant_composite(M, K, l))")
		chart0, chart1, chart01 :=
			a.TermAs[Set[A]]("«chart»(A₀)"), a.TermAs[Set[A]]("«chart»(A₁)"), a.TermAs[Set[A]]("«chart»(A₀₁)")
		first, second := a.TermAs[Set[A]]("fst(X)"), a.TermAs[Set[A]]("snd(X)")
		subK := a.Have(
			"K and k are subfields of M",
			"subfield(M, K) ∧ subfield(M, k)",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		charts := a.Have(
			"the charts are subrings of K",
			"subring(field_ring(M), A₀) ∧ "+
				"subring(field_ring(M), A₁) ∧ "+
				"subring(field_ring(M), A₀₁) ∧ "+
				"A₀ ⊆ K ∧ "+
				"A₁ ⊆ K ∧ "+
				"A₀₁ ⊆ K",
			By(subK, curve, algebraic_curve.CurveOverLineChartsInField.Read(M).At(K, k, A0, A1, A01, t)))
		inK := a.Have(
			"the chart modules of X lie in K",
			"fst(X) ⊆ K ∧ snd(X) ⊆ K",
			By(
				subK,
				invertible,
				field.SubfieldFieldOn.Read(M).At(K),
				field.RestrictFieldRing.At(ops, K),
				invertible_lattice_pair.InvertibleChartsInField.At(fieldK, A0, A1, A01, X)))
		compositeField := a.Have(
			"K(l) is a field under the operations of M, holding K, l and the charts of the charts and of X",
			"subfield(M, constant_composite(M, K, l)) ∧ "+
				"K ⊆ constant_composite(M, K, l) ∧ "+
				"l ⊆ constant_composite(M, K, l) ∧ "+
				"field_on(restrict_field(M, constant_composite(M, K, l))) ∧ "+
				"«compositeRing» = «extendedRing» ∧ "+
				"«chart»(A₀) ⊆ constant_composite(M, K, l) ∧ "+
				"«chart»(A₁) ⊆ constant_composite(M, K, l) ∧ "+
				"«chart»(A₀₁) ⊆ constant_composite(M, K, l) ∧ "+
				"«chart»(fst(X)) ⊆ constant_composite(M, K, l) ∧ "+
				"«chart»(snd(X)) ⊆ constant_composite(M, K, l)",
			By(
				subK,
				subL,
				charts,
				inK,
				constant_composite.ConstantCompositeSubfield.Read(M).At(K, l),
				field.SubfieldFieldOn.Read(M).At(composite),
				field.RestrictFieldRing.At(ops, composite),
				constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, A0),
				constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, A1),
				constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, A01),
				constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, first),
				constant_field_extension.ConstantChartInComposite.Read(M).At(K, l, second)))
		sameCharts := a.Have(
			"over l, the charts in K(l) of subsets of K(l) are their charts in M",
			"∀Z:set(A). Z ⊆ constant_composite(M, K, l) ⇒ constant_chart(«compositeRing», l, Z) = «chart»(Z)",
			Derive(func(b *Argument) {
				Z := b.FixAs[Set[A]]("Z")
				inside := b.Assume()
				b.Show(
					"the spans over l agree in K(l) and in M",
					By(
						compositeField,
						subL,
						inside,
						field.SubfieldSubring.Read(M).At(l),
						constant_field_extension.ConstantSpanInSubfield.Read(M).At(composite, l, Z),
						constant_field_extension.ConstantChartDef.At(
							b.TermAs[RingOps[A]]("«extendedRing»"), l, Z),
						constant_field_extension.ConstantChartDef.At(ring, l, Z)))
			}))
		chartsInComposite := a.Have(
			"the charts and the chart modules of X lie in K(l)",
			"A₀ ⊆ constant_composite(M, K, l) ∧ "+
				"A₁ ⊆ constant_composite(M, K, l) ∧ "+
				"A₀₁ ⊆ constant_composite(M, K, l) ∧ "+
				"fst(X) ⊆ constant_composite(M, K, l) ∧ "+
				"snd(X) ⊆ constant_composite(M, K, l)",
			BySets(charts, inK, compositeField))
		inField := a.Have(
			"in the field K(l), K and l are subfields, the charts subrings, and X an invertible pair over K",
			"subfield(restrict_field(M, constant_composite(M, K, l)), K) ∧ "+
				"subfield(restrict_field(M, constant_composite(M, K, l)), l) ∧ "+
				"subring(«compositeRing», A₀) ∧ "+
				"subring(«compositeRing», A₁) ∧ "+
				"subring(«compositeRing», A₀₁) ∧ "+
				"invertible_lattice_pair(restrict_ring(«compositeRing», K), A₀, A₁, A₀₁, X)",
			By(
				subK,
				subL,
				charts,
				chartsInComposite,
				invertible,
				compositeField,
				field.SubfieldRestrict.At(ops, composite, K),
				field.SubfieldRestrict.At(ops, composite, l),
				comm_ring.SubringRestrict.At(ring, A0, composite),
				comm_ring.SubringRestrict.At(ring, A1, composite),
				comm_ring.SubringRestrict.At(ring, A01, composite),
				module_record.RestrictRingTwice.At(ring, composite, K)))
		inComposite := a.Have(
			"read in the field K(l), the extension of X is invertible",
			"invertible_lattice_pair(«compositeRing», "+
				"    constant_chart(«compositeRing», l, A₀), "+
				"    constant_chart(«compositeRing», l, A₁), "+
				"    constant_chart(«compositeRing», l, A₀₁), "+
				"    lattice_pair_constant_extension(«compositeRing», l, X))",
			By(
				inField,
				compositeField,
				charts,
				PairConstantExtensionInvertible.At(fieldH, K, l, A0, A1, A01, X)))
		extendedInvertible := a.Have(
			"so the extension of X is an invertible pair of the curve over K(l)",
			"«extendedInvertible»(«extendedPair»(X))",
			By(
				inComposite,
				compositeField,
				chartsInComposite,
				sameCharts.At(A0),
				sameCharts.At(A1),
				sameCharts.At(A01),
				sameCharts.At(first),
				sameCharts.At(second),
				LatticePairConstantExtensionDef.At(a.TermAs[RingOps[A]]("«compositeRing»"), l, X),
				LatticePairConstantExtensionDef.At(ring, l, X)))
		degree := a.Have(
			"the extension keeps the degree",
			"«extendedDegree»(«extendedPair»(X)) = curve_degree(«ambientRing», k, A₀, A₁, A₀₁, X)",
			By(
				regular,
				curve,
				subL,
				kInL,
				algebraic,
				invertible,
				LatticePairConstantExtensionDef.At(ring, l, X),
				ConstantChartDegree.Read(M).At(K, k, l, A0, A1, A01, t, X)))
		extendedCurve := a.Have(
			"the curve over K(l) is biaffine over the chart of the overlap",
			"«chart»(A₀₁) ⊆ constant_composite(M, K, l) ∧ "+
				"biaffine(restrict_ring(«extendedRing», «chart»(A₀₁)), «chart»(A₀), «chart»(A₁), t, M.inv(t))",
			By(
				regular,
				curve,
				subL,
				kInL,
				algebraic,
				compositeField,
				ConstantChartCurve.Read(M).At(K, k, l, A0, A1, A01, t),
				algebraic_curve.CurveLatticeData.At(fieldH, l, chart0, chart1, chart01, t),
				field.RestrictFieldDef.At(ops, composite),
				field.FieldInvDef))
		class := a.Have(
			"the extension of the class of X is the class of the extension",
			"«extendedClass»(curve_pair_class(«ambientRing», X)) = "+
				"curve_pair_class(«extendedRing», «extendedPair»(X))",
			By(
				subK,
				subL,
				inK,
				compositeField,
				extendedCurve,
				extendedInvertible,
				CurveClassConstantExtensionOfClass.Read(M).At(K, composite, l, chart0, chart1, chart01, t, X)))
		a.Show(
			"invertibility, degree and class",
			By(extendedInvertible, degree, class))
	}),
})}
