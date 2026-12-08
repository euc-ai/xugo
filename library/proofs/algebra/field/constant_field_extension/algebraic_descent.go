// algebraic_descent.go — charts over an algebraic extension l of the
// constants. An element of a chart over l is a combination with finitely many
// coefficients in l, so finitely many elements of the chart of S over l lie in
// the span of S over every ring of scalars holding one finite set of constants
// (linear_independence.SpanFiniteScalarsJointly), and finitely many constants
// lie in a finite extension of k inside l. A statement about finitely many
// elements of charts thus descends to a finite extension, where the
// coordinates settle it: charts over l commute with intersections, and a set
// independent over a k-subspace S stays independent over the chart of S, so a
// set independent over k stays independent over l. Bases, dimensions and
// quotients follow: a basis of a module over a ring between k and K stays a
// basis of the charts, and charts keep the dimension of a subspace and of a
// quotient.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartMeet — over an algebraic extension l of the constants, charts
// commute with intersections. An element of both charts lies in both charts
// over the finite extension of k that its two sets of coefficients generate
// inside l (linear_independence.SpanFiniteScalars), where the two charts meet
// in the chart of S ∩ T (constantChartMeetFinite), which lies in the chart over
// l; the other inclusion is monotonicity.
var ConstantChartMeet = constantChartMeetThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartMeet",
	Key:  "prop_95afedbd37cb2815",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S T:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"submodule(«scalars»(k), «vectors»(K), T)",
		},
		Conclusion: "«chartOver»(l, S ∩ T) = «chartOver»(l, S) ∩ «chartOver»(l, T)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, S, T *Expr[Set[A]],
		regular, lSubfield, kInL, algebraic, SSubspace, TSubspace Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		amb := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		lring := a.TermAs[RingOps[A]]("«scalars»(l)")
		fields := a.Have(
			"k and K are subfields",
			"subfield(M, k) ∧ subfield(M, K)",
			By(regular, function_field.RegularFunctionFieldDef.At(m, k, K)))
		base := a.Have(
			"K lies in M",
			"K ⊆ M.carrier",
			By(fields, field.SubfieldSubset.At(m, K)))
		relations := a.Have(
			"k is a subfield, and S and T lie in M",
			"subfield(M, k) ∧ S ⊆ M.carrier ∧ T ⊆ M.carrier",
			BySets(
				fields,
				base,
				submodule.SubmoduleSubset.Read(SSubspace),
				submodule.SubmoduleSubset.Read(TSubspace)))
		meet := a.TermAs[Set[A]]("S ∩ T")
		a.Do(Simp(Fwd(set_basic.Extension)))
		v := a.FixAs[A]("v")
		a.Iff()
		a.Forward(
			"a combination of vectors in the intersection belongs to both charts",
			func(b *Argument, member Fact) {
				nested := b.Have(
					"the intersection is contained in both spaces",
					"S ∩ T ⊆ S ∧ S ∩ T ⊆ T",
					BySets())
				inCharts := b.Have(
					"charts respect these two inclusions",
					"«chartOver»(l, S ∩ T) ⊆ «chartOver»(l, S) ∧ «chartOver»(l, S ∩ T) ⊆ «chartOver»(l, T)",
					Simp(Fwd(ConstantChartDef)),
					By(nested, submodule.SpanMono.At(lring, amb, meet, S), submodule.SpanMono.At(lring, amb, meet, T)))
				b.Show(
					"apply the inclusions at v",
					BySets(member, inCharts))
			})
		a.Backward(
			"both expressions for v descend to the same finite extension",
			func(b *Argument, both Fact) {
				inCharts := b.Have(
					"v lies in the chart of S and in the chart of T over l",
					"v ∈ «chartOver»(l, S) ∧ v ∈ «chartOver»(l, T)",
					BySets(both))
				scalarsL := b.Have(
					"the field is a module over l",
					"module_on(«scalars»(l), «ambient»)",
					By(lSubfield, field_extension.SubfieldScalars.Read(M).At(l)))
				D, first := b.ObtainAs[Set[A]](
					"finitely many coefficients D ⊆ l put v in the span of S",
					"∃D:set(A). "+
						"    finite(D) ∧ "+
						"    D ⊆ l ∧ "+
						"    (∀R':ring_ops(A). "+
						"        module_on(R', «ambient») ∧ D ⊆ R'.carrier ⇒ v ∈ module_span(R', «ambient», S))",
					By(
						relations,
						inCharts,
						scalarsL,
						ConstantChartDef.At(ring, l, S),
						linear_independence.SpanFiniteScalars.At(lring, amb, S, v)))
				F, second := b.ObtainAs[Set[A]](
					"and finitely many coefficients F ⊆ l in the span of T",
					"∃F:set(A). "+
						"    finite(F) ∧ "+
						"    F ⊆ l ∧ "+
						"    (∀R':ring_ops(A). "+
						"        module_on(R', «ambient») ∧ F ⊆ R'.carrier ⇒ v ∈ module_span(R', «ambient», T))",
					By(
						relations,
						inCharts,
						scalarsL,
						ConstantChartDef.At(ring, l, T),
						linear_independence.SpanFiniteScalars.At(lring, amb, T, v)))
				union := b.TermAs[Set[A]]("D ∪ F")
				common := b.Have(
					"the combined coefficient set is a finite subset of l",
					"finite(D ∪ F) ∧ D ∪ F ⊆ l",
					BySets(first, second, finite_set.FiniteUnion.At(D, F)))
				E, extension := b.ObtainAs[Set[A]](
					"adjoin the two coefficient sets to k",
					"∃E:set(A). subfield(M, E) ∧ k ⊆ E ∧ E ⊆ l ∧ D ∪ F ⊆ E ∧ finite_extension(M, k, E)",
					By(
						M,
						relations,
						lSubfield,
						kInL,
						algebraic,
						common,
						algebraic_element.FiniteSubextensionOfAlgebraic.At(m, k, l, union)))
				inE := b.Have(
					"over E, a ring of scalars holding both coefficient sets, the two expressions still represent v",
					"v ∈ «chartOver»(E, S) ∧ v ∈ «chartOver»(E, T)",
					BySets(
						extension,
						first,
						second,
						field_extension.SubfieldScalars.Read(M).At(E),
						ConstantChartDef.At(ring, E, S),
						ConstantChartDef.At(ring, E, T)))
				finiteMeet := b.Have(
					"over E, charts commute with intersections",
					"«chartOver»(E, S ∩ T) = «chartOver»(E, S) ∩ «chartOver»(E, T)",
					By(M, regular, extension, SSubspace, TSubspace, constantChartMeetFinite.At(m, K, k, E, S, T)))
				b.Show(
					"the chart of the intersection embeds into its chart over l",
					BySets(inE, finiteMeet, extension, ConstantChartScalarMono.At(ring, E, l, meet)))
			})
	}),
})}

// ConstantChartIndependent — over an algebraic extension l of the constants, a
// subset of K independent over a k-subspace S stays independent over the chart
// of S: the finitely many coefficients of a vanishing relation lie in the chart
// of S over one finite extension of k inside l
// (linear_independence.SpanFiniteScalarsJointly), where the finite case
// applies (constantChartIndependentFinite).
var ConstantChartIndependent = constantChartIndependentThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartIndependent",
	Key:  "prop_7f0b549adb9dde2",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S V:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"V ⊆ K",
			"module_independent(«scalars»(S), «ambient», V)",
		},
		Conclusion: "module_independent(«scalars»(«chartOver»(l, S)), «ambient», V)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, S, V *Expr[Set[A]],
		regular, lSubfield, kInL, algebraic, SSubspace, VInK, independent Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		scalarK := a.TermAs[RingOps[A]]("«scalars»(k)")
		lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		fields := a.Have(
			"k and K are subfields",
			"subfield(M, k) ∧ subfield(M, K)",
			By(regular, function_field.RegularFunctionFieldDef.At(m, k, K)))
		criterion := a.Have(
			"V lies in M, and every finite relation over the chart of S vanishes",
			"V ⊆ M.carrier ∧ "+
				"(∀T:set(A). ∀c:(A → A). "+
				"    finite(T) ∧ "+
				"    T ⊆ V ∧ "+
				"    (∀u:A. u ∈ T ⇒ c(u) ∈ «chartOver»(l, S)) ∧ "+
				"    module_sum(M.add, M.zero, T, λu:A. c(u) * u) = M.zero ⇒ "+
				"    (∀u:A. u ∈ T ⇒ c(u) = M.zero))",
			SplitConj(
				Case(
					"all vectors belong to the ambient field",
					BySets(VInK, fields, field.SubfieldSubset.At(m, K))),
				Case(
					"every finite vanishing relation has zero coefficients",
					Derive(func(b *Argument) {
						T, c := b.FixAs[Set[A]]("T"), b.FixAs[Fun[A, A]]("c")
						rel := b.Assume()
						values := b.TermAs[Set[A]]("image(c, T)")
						coefficients := b.Have(
							"the coefficients form a finite subset of the chart of S",
							"finite(image(c, T)) ∧ image(c, T) ⊆ «chartOver»(l, S)",
							By(
								rel,
								finite_set.FiniteImage.At(c, T),
								set_image.ImageSubsetIff.At(c, T, b.TermAs[Set[A]]("«chartOver»(l, S)"))))
						SInK := b.Have(
							"S lies in K",
							"S ⊆ K",
							By(submodule.SubmoduleSubset.Read(SSubspace)))
						SInField := b.Have(
							"so it belongs to M",
							"S ⊆ M.carrier",
							BySets(SInK, fields, field.SubfieldSubset.At(m, K)))
						D, support := b.ObtainAs[Set[A]](
							"the coefficients lie in the span of S over any ring of scalars holding a finite D ⊆ l",
							"∃D:set(A). "+
								"    finite(D) ∧ "+
								"    D ⊆ l ∧ "+
								"    (∀R':ring_ops(A). "+
								"        module_on(R', «ambient») ∧ D ⊆ R'.carrier ⇒ image(c, T) ⊆ module_span(R', «ambient», S))",
							By(
								M,
								lSubfield,
								SInField,
								coefficients,
								field_extension.SubfieldScalars.Read(M).At(l),
								ConstantChartDef.At(ring, l, S),
								linear_independence.SpanFiniteScalarsJointly.At(lScalars, ambient, S, values)))
						E, extension := b.ObtainAs[Set[A]](
							"D lies in a finite extension E of k inside l",
							"∃E:set(A). subfield(M, E) ∧ k ⊆ E ∧ E ⊆ l ∧ D ⊆ E ∧ finite_extension(M, k, E)",
							By(
								M,
								fields,
								lSubfield,
								kInL,
								algebraic,
								support,
								algebraic_element.FiniteSubextensionOfAlgebraic.At(m, k, l, D)))
						B, basis := b.ObtainAs[Set[A]](
							"take a finite k-basis of E",
							"∃B:set(A). finite(B) ∧ module_basis(«scalars»(k), «vectors»(E), B)",
							By(
								extension,
								field_extension.FiniteExtensionDef.At(m, k, E),
								module_dimension.FiniteDimensionalDef.At(
									scalarK, b.TermAs[module_record.ModuleOps[A, A]]("«vectors»(E)"))))
						overE := b.Have(
							"V stays independent over the chart of S over E",
							"module_independent(«scalars»(«chartOver»(E, S)), «ambient», V)",
							By(
								M,
								regular,
								extension,
								basis,
								SSubspace,
								VInK,
								independent,
								constantChartIndependentFinite.At(m, K, k, E, B, S, V)))
						scalars := b.Have(
							"each coefficient lies in the chart of S over E, a ring of scalars holding D",
							"∀u:A. u ∈ T ⇒ c(u) ∈ «chartOver»(E, S)",
							By(
								extension,
								support,
								field_extension.SubfieldScalars.Read(M).At(E),
								ConstantChartDef.At(ring, E, S),
								set_image.ImageSubsetIff.At(c, T, b.TermAs[Set[A]]("«chartOver»(E, S)"))))
						z := b.FixAs[A]("z")
						member := b.Assume()
						b.Show(
							"so the relation vanishes over the chart of S over E",
							By(
								rel,
								overE,
								scalars,
								member,
								linear_independence.IndependentVanishingCombination.At(
									b.TermAs[RingOps[A]]("«scalars»(«chartOver»(E, S))"), ambient, V, T, c, z)))
					})),
			))
		a.Show(
			"so V is independent over the chart of S over l",
			By(
				criterion,
				linear_independence.ModuleIndependentDef.At(
					a.TermAs[RingOps[A]]("«scalars»(«chartOver»(l, S))"), ambient, V)))
	}),
})}

// ConstantIndependentLifts — a subset of K independent over k stays independent
// over an algebraic extension l of the constants: k is a k-subspace of K whose
// chart is l (ConstantChartOfConstants), so ConstantChartIndependent applies to
// it.
var ConstantIndependentLifts = constantIndependentLiftsThm{family.Add(registry.ProofEntry{
	Name: "ConstantIndependentLifts",
	Key:  "prop_65f719e209efb8a9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"S ⊆ K",
			"module_independent(«scalars»(k), «ambient», S)",
		},
		Conclusion: "module_independent(«scalars»(l), «ambient», S)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, l, S *Expr[Set[A]],
		regular, lSubfield, kInL, algebraic, SInK, independent Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		fields := a.Conjuncts(
			a.Have(
				"k is a subfield inside K",
				"subfield(M, k) ∧ k ⊆ K",
				By(regular, function_field.RegularFunctionFieldDef.At(m, k, K))),
			"k is a subfield",
			"k lies in K")
		kSubfield, kInK := fields[0], fields[1]
		subspace := a.Have(
			"k is a k-subspace of K",
			"submodule(«scalars»(k), «vectors»(K), k)",
			By(
				kSubfield,
				kInK,
				field_extension.SubfieldScalars.Read(M).At(k),
				set_order.SubsetRefl.At(k),
				ConstantRingSubspace.Read(M).At(K, k, k)))
		a.Show(
			"the chart of k is l, and independence over k passes to it",
			By(
				Normalized,
				regular,
				lSubfield,
				kInL,
				algebraic,
				subspace,
				SInK,
				independent,
				kSubfield,
				ConstantChartOfConstants.Read(M).At(k, l),
				ConstantChartIndependent.Read(M).At(K, k, l, k, S)))
	}),
})}

// ConstantChartBasis — over an algebraic extension l of the constants, a basis
// B of a module X over a ring S between k and K stays a basis of the chart of X
// over the chart of S: B spans it (ConstantChartSpan), and B stays independent
// over the chart of S, S being a k-subspace of K (ConstantChartIndependent).
var ConstantChartBasis = constantChartBasisThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartBasis",
	Key:  "prop_3a2d2a5301d6f60c",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S X B:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"k ⊆ S",
			"submodule(«scalars»(S), «ambient», X)",
			"X ⊆ K",
			"module_basis(«scalars»(S), «vectors»(X), B)",
		},
		Conclusion: "module_basis(«scalars»(«chart»(S)), «vectors»(«chart»(X)), B)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S, X, B *Expr[Set[A]],
			regular, lSubfield, kInL, algebraic, subringS, SInK, kInS, XSubmodule, XInK, basis Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			chartS, chartX := a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chart»(X)")
			moduleS := a.Have(
				"the field is a module over S",
				"module_on(«scalars»(S), «ambient»)",
				By(subringS, fractional_ideal.FieldModuleOn.Read(M).At(S)))
			moduleChart := a.Have(
				"and over the chart of S, a subring",
				"module_on(«scalars»(«chart»(S)), «ambient»)",
				By(
					lSubfield,
					subringS,
					ConstantChartSubring.Read(M).At(l, S),
					fractional_ideal.FieldModuleOn.Read(M).At(chartS)))
			overS := a.Conjuncts(
				a.Have(
					"B is independent over S and spans X",
					"module_independent(«scalars»(S), «ambient», B) ∧ «span»(S, B) = X",
					By(XSubmodule, basis, linear_independence.BasisRestrict.Read(moduleS).At(X, B))),
				"B is independent over S",
				"B spans X")
			BInX := a.Have(
				"B lies in X",
				"B ⊆ X",
				By(basis, linear_independence.BasisInCarrier.Read(basis)))
			BInK := a.Have(
				"so it lies in K",
				"B ⊆ K",
				BySets(BInX, XInK))
			subspace := a.Have(
				"S is a k-subspace of K",
				"submodule(«scalars»(k), «vectors»(K), S)",
				By(M, subringS, kInS, SInK, ConstantRingSubspace.At(ops, K, k, S)))
			spanned := a.Conjuncts(
				GroupPremises(
					M, lSubfield, subringS, XSubmodule, BInX, overS[1], ConstantChartSpan.At(ops, l, S, X, B)),
				"the chart of X is a submodule over the chart of S",
				"B spans it")
			independent := a.Have(
				"B stays independent over the chart of S",
				"module_independent(«scalars»(«chart»(S)), «ambient», B)",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					algebraic,
					subspace,
					BInK,
					overS[0],
					ConstantChartIndependent.At(ops, K, k, l, S, B)))
			a.Show(
				"independent and spanning, B is a basis of the chart of X",
				By(
					spanned[0],
					independent,
					spanned[1],
					linear_independence.BasisRestrict.Read(moduleChart).At(chartX, B)))
		}),
})}

// ConstantChartDimension — over an algebraic extension l of the constants, the
// chart of a finite-dimensional k-subspace S is finite-dimensional over l, of
// the same dimension: a k-basis of S stays a basis of the chart of S over the
// chart of k, which is l (ConstantChartBasis), so both dimensions are its size.
var ConstantChartDimension = constantChartDimensionThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartDimension",
	Key:  "prop_56d05bdd74f3e87d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"finite_dimensional(«scalars»(k), restrict_module(«ambient», S))",
		},
		Conclusion: "finite_dimensional(«scalars»(l), restrict_module(«ambient», «chart»(S))) ∧ " +
			"module_dim(«scalars»(l), restrict_module(«ambient», «chart»(S))) = " +
			"module_dim(«scalars»(k), restrict_module(«ambient», S))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S *Expr[Set[A]],
			regular, lSubfield, kInL, algebraic, subspace, finiteDimension Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			inverse := a.TermAs[Fun[A, A]]("M.inv")
			SVectors := a.TermAs[module_record.ModuleOps[A, A]]("restrict_module(«ambient», S)")
			chartVectors := a.TermAs[module_record.ModuleOps[A, A]]("restrict_module(«ambient», «chart»(S))")
			chart := a.TermAs[Set[A]]("«chart»(S)")
			fields := a.Have(
				"k and K are subfields, k inside K",
				"subfield(M, k) ∧ subfield(M, K) ∧ k ⊆ K",
				By(regular, function_field.RegularFunctionFieldDef.At(m, k, K)))
			data := a.Conjuncts(
				fields,
				"k is a subfield",
				"K is a subfield",
				"k lies in K")
			kSubfield, KSubfield, kInK := data[0], data[1], data[2]
			kRing := a.Conjuncts(
				GroupPremises(kSubfield, M, field_extension.SubfieldScalars.At(m, k)),
				"k is a subring",
				"the field is a module over k")
			kSubring, kModule := kRing[0], kRing[1]
			SSubmodule := a.Conjuncts(
				GroupPremises(M, kSubfield, KSubfield, kInK, subspace, ConstantSubspaceSubmodule.At(m, K, k, S)),
				"K is a k-submodule of the field",
				"S is a k-submodule of the field")[1]
			U, basisOfS := a.ObtainAs[Set[A]](
				"take a finite k-basis of S",
				"∃U:set(A). finite(U) ∧ module_basis(«scalars»(k), restrict_module(«ambient», S), U)",
				By(finiteDimension, module_dimension.FiniteDimensionalDef.At(kScalars, SVectors)))
			UParts := a.Conjuncts(
				basisOfS,
				"U is finite",
				"U is a k-basis of S")
			finiteU, UBasis := UParts[0], UParts[1]
			SParts := a.Conjuncts(
				a.Have(
					"S lies in K, so in the field",
					"S ⊆ K ∧ S ⊆ M.carrier",
					BySets(submodule.SubmoduleSubset.Read(subspace), KSubfield, field.SubfieldSubset.At(m, K))),
				"S lies in K",
				"S lies in the field")
			SInK, SInField := SParts[0], SParts[1]
			chartData := a.Conjuncts(
				GroupPremises(M, lSubfield, SInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart is a submodule",
				"the chart holds S")
			lModule, chartSubmodule := chartData[0], chartData[1]
			chartBasis := a.Have(
				"U stays a basis of the chart over the chart of k, which is l",
				"module_basis(«scalars»(l), restrict_module(«ambient», «chart»(S)), U)",
				By(
					regular,
					lSubfield,
					kInL,
					algebraic,
					kSubring,
					kInK,
					SSubmodule,
					SInK,
					UBasis,
					kSubfield,
					set_order.SubsetRefl.At(k),
					ConstantChartOfConstants.Read(M).At(k, l),
					ConstantChartBasis.Read(M).At(K, k, l, k, S, U)))
			lDimension := a.Have(
				"over l the dimension is the size of U",
				"finite_dimensional(«scalars»(l), restrict_module(«ambient», «chart»(S))) ∧ "+
					"module_dim(«scalars»(l), restrict_module(«ambient», «chart»(S))) = card(U)",
				By(
					lModule,
					chartSubmodule,
					lSubfield,
					chartBasis,
					finiteU,
					field.SubfieldRingSubfield.Read(M).At(l, l),
					submodule.SubmoduleModuleOn.At(lScalars, ambient, chart),
					module_dimension.FiniteBasisDim.At(lScalars, chartVectors, inverse, U)))
			kDimension := a.Have(
				"and so it is over k",
				"module_dim(«scalars»(k), restrict_module(«ambient», S)) = card(U)",
				By(
					kModule,
					SSubmodule,
					kSubfield,
					UBasis,
					finiteU,
					field.SubfieldRingSubfield.Read(M).At(k, k),
					submodule.SubmoduleModuleOn.At(kScalars, ambient, S),
					module_dimension.FiniteBasisDim.At(kScalars, SVectors, inverse, U)))
			a.Show(
				"the two dimensions agree",
				By(lDimension, kDimension))
		}),
})}

// ConstantChartQuotient — charts over an algebraic extension l of the constants
// keep the dimension of a quotient. A k-basis of the quotient lifts to a
// complement U of T in S; U stays independent over l; and the chart of S is the
// direct sum of the l-span of U and the chart of T, since charts commute with
// sums and with intersections. The dimension of either quotient is the size of
// U.
var ConstantChartQuotient = constantChartQuotientThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartQuotient",
	Key:  "prop_1690a10c2781a3aa",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "quotient", Text: "quotient_module(restrict_module(«ambient», S), T)"},
			{Name: "chartQuotient", Text: "quotient_module(restrict_module(«ambient», «chart»(S)), " +
				"    «chart»(T))"},
		},
		Binders: "∀M:field_on(A). ∀K k l S T:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"l ⊆ algebraic_elements(M, k)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"submodule(«scalars»(k), «vectors»(K), T)",
			"T ⊆ S",
			"finite_dimensional(«scalars»(k), «quotient»)",
		},
		Conclusion: "finite_dimensional(«scalars»(l), «chartQuotient») ∧ " +
			"module_dim(«scalars»(l), «chartQuotient») = module_dim(«scalars»(k), «quotient»)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S, T *Expr[Set[A]],
			regular, lSubfield, kInL, algebraic, SSubspace, TSubspace, TInS, finiteQuotient Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			inverse := a.TermAs[Fun[A, A]]("M.inv")
			fields := a.Have(
				"k and K are subfields, k inside K",
				"subfield(M, k) ∧ subfield(M, K) ∧ k ⊆ K",
				By(regular, function_field.RegularFunctionFieldDef.At(m, k, K)))
			data := a.Conjuncts(
				fields,
				"k is a subfield",
				"K is a subfield",
				"k lies in K")
			kSubfield, KSubfield, kInK := data[0], data[1], data[2]
			fieldsOverK := a.Have(
				"k and l are fields inside their rings",
				"ring_subfield(«scalars»(k), M.inv, k) ∧ ring_subfield(«scalars»(l), M.inv, l)",
				By(
					kSubfield,
					lSubfield,
					field.SubfieldRingSubfield.Read(M).At(k, k),
					field.SubfieldRingSubfield.Read(M).At(l, l)))
			kModule := a.Conjuncts(
				GroupPremises(kSubfield, M, field_extension.SubfieldScalars.At(m, k)),
				"k is a subring",
				"the field is a module over k")[1]
			SAmbient := a.Conjuncts(
				GroupPremises(M, kSubfield, KSubfield, kInK, SSubspace, ConstantSubspaceSubmodule.At(m, K, k, S)),
				"K is a k-submodule of the field",
				"S is a k-submodule of the field")
			KAmbient, SSubmodule := SAmbient[0], SAmbient[1]
			TSubmodule := a.Have(
				"so is T",
				"submodule(«scalars»(k), «ambient», T)",
				By(KAmbient, TSubspace, submodule.SubmoduleTrans.At(kScalars, ambient, K, T)))
			U, complement := a.ObtainAs[Set[A]](
				"lift a k-basis of the quotient to a complement of T in S",
				"∃U:set(A). "+
					"    finite(U) ∧ "+
					"    U ⊆ S ∧ "+
					"    module_independent(«scalars»(k), «ambient», U) ∧ "+
					"    S ⊆ set_mul(M.add, «span»(k, U), T) ∧ "+
					"    «span»(k, U) ∩ T ⊆ {M.zero} ∧ "+
					"    card(U) = module_dim(«scalars»(k), «quotient»)",
				By(
					kModule,
					fieldsOverK,
					SSubmodule,
					TSubmodule,
					TInS,
					finiteQuotient,
					module_dimension.QuotientComplementLift.At(kScalars, ambient, inverse, S, T)))
			parts := a.Conjuncts(
				complement,
				"U is finite",
				"U lies in S",
				"U is independent over k",
				"S lies in the sum",
				"the sum is direct",
				"the size of U is the dimension")
			finiteU, UInS, independentU, SInSum, directSum, sizeU :=
				parts[0], parts[1], parts[2], parts[3], parts[4], parts[5]
			fieldParts := a.Conjuncts(
				a.Have(
					"U lies in K, and S, T and U lie in the field",
					"U ⊆ K ∧ S ⊆ M.carrier ∧ T ⊆ M.carrier ∧ U ⊆ M.carrier",
					BySets(
						UInS,
						submodule.SubmoduleSubset.Read(SSubspace),
						submodule.SubmoduleSubset.Read(TSubspace),
						KSubfield,
						field.SubfieldSubset.At(m, K))),
				"U lies in K",
				"S lies in the field",
				"T lies in the field",
				"U lies in the field")
			UInK, SInField, TInField, UInField :=
				fieldParts[0], fieldParts[1], fieldParts[2], fieldParts[3]
			lifted := a.Have(
				"U stays independent over l",
				"module_independent(«scalars»(l), «ambient», U)",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					algebraic,
					UInK,
					independentU,
					ConstantIndependentLifts.At(m, K, k, l, U)))
			chartS := a.Conjuncts(
				GroupPremises(M, lSubfield, SInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart of S is a submodule",
				"the chart of S holds S")
			lModule, chartSSubmodule, SInChart := chartS[0], chartS[1], chartS[2]
			chartTSubmodule := a.Have(
				"the chart of T is a submodule",
				"submodule(«scalars»(l), «ambient», «chart»(T))",
				By(M, lSubfield, TInField, ConstantChartSubmodule.At(m, l, T)))
			W := a.TermAs[Set[A]]("«span»(k, U)")
			WData := a.Conjuncts(
				a.Have(
					"the k-span of U is a k-submodule of the field, inside K",
					"submodule(«scalars»(k), «ambient», «span»(k, U)) ∧ «span»(k, U) ⊆ K",
					By(
						kModule,
						UInField,
						UInK,
						KAmbient,
						submodule.SpanSubmodule.At(kScalars, ambient, U),
						submodule.SpanLeast.At(kScalars, ambient, U, K))),
				"it is a submodule",
				"it lies in K")
			WSubmodule, WInK := WData[0], WData[1]
			WSubspace := a.Have(
				"so it is a k-subspace of K",
				"submodule(«scalars»(k), «vectors»(K), «span»(k, U))",
				By(WSubmodule, WInK, submodule.SubmoduleRestrict.At(kScalars, ambient, K, W)))
			chartW := a.Have(
				"its chart is the l-span of U",
				"«chart»(«span»(k, U)) = «span»(l, U)",
				Unfold(ConstantChartDef),
				By(lModule, kInL, UInField, submodule.SpanOfSubringSpan.At(lScalars, ambient, kScalars, U)))
			sumOfCharts := a.Have(
				"charts commute with sums",
				"«chart»(set_mul(M.add, «span»(k, U), T)) = set_mul(M.add, «span»(l, U), «chart»(T))",
				chartW.RwRev(),
				By(kSubfield, lSubfield, WSubmodule, TSubmodule, ConstantChartSum.Read(M).At(k, l, W, T)))
			chartSInSum := a.Have(
				"S lies in the sum over k, so the chart of S lies in the sum over l",
				"«chart»(S) ⊆ set_mul(M.add, «span»(l, U), «chart»(T))",
				sumOfCharts.RwRev(),
				Unfold(ConstantChartDef),
				By(
					SInSum,
					submodule.SpanMono.At(lScalars, ambient, S, a.TermAs[Set[A]]("set_mul(M.add, «span»(k, U), T)"))))
			meet := a.Have(
				"charts commute with intersections",
				"«chart»(«span»(k, U) ∩ T) = «chart»(«span»(k, U)) ∩ «chart»(T)",
				By(
					M,
					regular,
					lSubfield,
					kInL,
					algebraic,
					WSubspace,
					TSubspace,
					ConstantChartMeet.At(m, K, k, l, W, T)))
			zeroMeet := a.Have(
				"the chart of the meet is zero",
				"«chart»(«span»(k, U) ∩ T) ⊆ {M.zero}",
				By(
					lModule,
					directSum,
					submodule.ZeroSubmodule.At(lScalars, ambient),
					ConstantChartLeast.At(
						fieldRing, l, a.TermAs[Set[A]]("«span»(k, U) ∩ T"), a.TermAs[Set[A]]("{M.zero}"))))
			directL := a.Have(
				"so the sum over l is direct",
				"«span»(l, U) ∩ «chart»(T) ⊆ {M.zero}",
				chartW.RwRev(),
				meet.RwRev(),
				By(zeroMeet))
			chartsNested := a.Have(
				"the chart of T lies in the chart of S",
				"«chart»(T) ⊆ «chart»(S)",
				Unfold(ConstantChartDef),
				By(TInS, submodule.SpanMono.At(lScalars, ambient, T, S)))
			UInChart := a.Have(
				"U lies in the chart of S",
				"U ⊆ «chart»(S)",
				BySets(UInS, SInChart))
			a.Show(
				"both dimensions are the size of U",
				By(
					lModule,
					fieldsOverK,
					chartSSubmodule,
					chartTSubmodule,
					chartsNested,
					finiteU,
					UInChart,
					lifted,
					chartSInSum,
					directL,
					sizeU,
					module_dimension.QuotientComplementDim.At(
						lScalars, ambient, inverse, a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chart»(T)"), U)))
		}),
})}
