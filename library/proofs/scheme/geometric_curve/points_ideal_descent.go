package geometric_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
)

// An ideal generated in a smaller chart extends to the ideal on the same
// generators in the larger chart. The ambient field may also increase.
func extendGeneratedChartIdeal(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀K S T G:set(A).",
		Hypotheses: []string{
			"subfield(L,K)",
			"subring(field_ring(L),S)",
			"subring(field_ring(L),T)",
			"S⊆K",
			"S⊆T",
			"G⊆S",
			"invertible_fractional(field_ring(restrict_field(L,K)),S,«sourceIdeal»)",
		},
		Conclusion: "invertible_fractional(field_ring(L),T,«targetIdeal»)",
		Abbrev: Abbrev{
			{Name: "sourceRing", Text: "restrict_ring(field_ring(L),S)"},
			{Name: "targetRing", Text: "restrict_ring(field_ring(L),T)"},
			{Name: "ambient", Text: "regular_module(field_ring(L))"},
			{Name: "sourceIdeal", Text: "ideal_span(«sourceRing»,G)"},
			{Name: "targetIdeal", Text: "ideal_span(«targetRing»,G)"},
			{Name: "sourceSpan", Text: "module_span(«sourceRing»,«ambient»)"},
			{Name: "targetSpan", Text: "module_span(«targetRing»,«ambient»)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], K, S, T, G *Expr[Set[A]], data Fact) {
		ring := field.RingOn.Read(L)
		source := a.TermAs[Set[A]]("«sourceIdeal»")
		changedField := a.Have(
			"the ideal stays invertible in the larger field",
			"invertible_fractional(field_ring(L),S,«sourceIdeal»)",
			By(
				data,
				At(fractional_ideal.InvertibleFieldExtension, a.TermAs[FieldOps[A]]("L"), K, S, source),
				L))
		changedRing := a.Have(
			"spanning over the larger chart preserves invertibility",
			"invertible_fractional(field_ring(L),T,«targetSpan»(«sourceIdeal»))",
			By(data, changedField, subring_localization.ExtensionOfInvertible.Read(L).At(S, T, source)))
		inside := a.Have(
			"the generators lie in the target chart and in the field",
			"G⊆T ∧ G⊆L.carrier",
			BySets(data, comm_ring.SubringRingOn.Read(ring).At(S)))
		ideals := a.Have(
			"the two module spans are their respective ideal spans",
			"«sourceSpan»(G)=«sourceIdeal» ∧ «targetSpan»(G)=«targetIdeal»",
			By(
				data,
				inside,
				fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(S, G),
				fractional_ideal.SpanInSubringIsIdealSpan.Read(L).At(T, G)))
		ambient := a.Have(
			"the larger chart acts on the ambient field",
			"module_on(«targetRing»,«ambient»)",
			By(data, module.RegularModuleOverSubring.Read(ring).At(T)))
		tower := a.Have(
			"spanning twice over nested scalars is spanning over the larger chart",
			"«targetSpan»(«sourceSpan»(G))=«targetSpan»(G)",
			By(
				data,
				inside,
				submodule.SpanOfSubringSpan.Read(ambient).At(
					a.TermAs[module_record.RingOps[A]]("«sourceRing»"), G)))
		a.Show(
			"the extended ideal is precisely the ideal generated in T",
			By(changedRing, ideals, tower))
	})
}

// A finite set of generators lies in one level. The ideal it generates
// there is nonzero, and extension gives back the original ideal.
func chartIdealThroughFiniteLevel(ctx *Script, extend *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀k T H:set(A). ∀E U:(num→set(A)).",
		Hypotheses: []string{"subring(field_ring(L),T)", "subfield(L,k)", "k⊆T",
			"∀J:set(A). " +
				"    ring_ideal(«targetRing»,J) ∧ J≠{L.zero} ⇒ " +
				"    finite_dimensional(restrict_ring(field_ring(L),k),quotient_module(«vectors»,J))",
			"ring_ideal(«targetRing»,H)", "H≠{L.zero}",
			"∀G:set(A). finite(G) ∧ G⊆T ⇒ ∃r:num. 0<r ∧ G⊆U(r)",
			"∀r:num. 0<r ⇒ «levelData»(r)"},
		Conclusion: "invertible_fractional(field_ring(L),T,H)",
		Abbrev: Abbrev{
			{Name: "targetRing", Text: "restrict_ring(field_ring(L),T)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)),T)"},
			{Name: "sourceLevelRing", Text: "λr:num. restrict_ring(field_ring(L),U(r))"},
			{Name: "sourceLevelFieldRing", Text: "λr:num. field_ring(restrict_field(L,E(r)))"},
			{Name: "levelData", Text: "λr:num. " +
				"    subfield(L,E(r)) ∧ " +
				"    subring(field_ring(L),U(r)) ∧ " +
				"    U(r)⊆E(r) ∧ " +
				"    U(r)⊆T ∧ " +
				"    (∀J:set(A). " +
				"        ring_ideal(«sourceLevelRing»(r),J) ∧ J≠{L.zero} ⇒ " +
				"        invertible_fractional(«sourceLevelFieldRing»(r),U(r),J))"},
			{Name: "levelIdeal", Text: "ideal_span(«sourceLevelRing»(r),G)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, T, H *Expr[Set[A]],
		E, U *Arrow2[Nat, A, Bool],
		data Fact,
	) {
		fieldOps := a.TermAs[FieldOps[A]]("L")
		rt := a.TermAs[module_record.RingOps[A]]("«targetRing»")
		G, generates := a.ObtainAs[Set[A]](
			"choose finite generators of H",
			"∃G:set(A). finite(G) ∧ G⊆H ∧ H=ideal_span(«targetRing»,G)",
			By(data, ideal_factorization.FiniteColengthFinitelyGenerated.Read(L).At(T, k, H)))
		inside := a.Have(
			"the generators lie in T",
			"G⊆T",
			BySets(generates, data, ring_ideal.IdealSubset.At(rt, H)))
		_, contains := a.ObtainAs[Nat](
			"place these generators in one positive level",
			"∃r:num. 0<r ∧ G⊆U(r)",
			By(data, inside, generates))
		level := a.Have(
			"the chosen level has invertible nonzero ideals",
			"«levelData»(r)",
			By(data, contains))
		ru := a.TermAs[module_record.RingOps[A]]("«sourceLevelRing»(r)")
		u := a.TermAs[Set[A]]("U(r)")
		e := a.TermAs[Set[A]]("E(r)")
		rings := a.Have(
			"the two charts are commutative rings",
			"comm_ring_on(«targetRing») ∧ comm_ring_on(«sourceLevelRing»(r))",
			By(
				data,
				level,
				field.RingOn.Read(L),
				comm_ring.SubringRingOn.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"), T),
				comm_ring.SubringRingOn.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"), u)))
		zero := a.Have(
			"zero belongs to H and the zero ideal is an ideal",
			"ring_ideal(«targetRing»,{L.zero}) ∧ L.zero∈H",
			By(data, rings, ring_ideal.ZeroIdeal.At(rt), ring_ideal.IdealZero.At(rt, H)))
		zeroGenerators := a.Have(
			"generators lying in the zero ideal generate only zero",
			"G⊆{L.zero} ⇒ H⊆{L.zero}",
			By(zero, generates, ring_ideal.SpanLeast.At(rt, G, a.TermAs[Set[A]]("{L.zero}"))))
		nonzeroGenerator := a.Have(
			"some generator is nonzero",
			"¬(G⊆{L.zero})",
			BySets(data, zeroGenerators, zero))
		atLevel := a.Have(
			"the ideal generated at the finite level contains G",
			"ring_ideal(«sourceLevelRing»(r),«levelIdeal») ∧ G⊆«levelIdeal»",
			By(rings, contains, ring_ideal.SpanIdeal.At(ru, G), ring_ideal.SpanContains.At(ru, G)))
		nonzero := a.Have(
			"the ideal at that level is nonzero",
			"«levelIdeal»≠{L.zero}",
			BySets(nonzeroGenerator, atLevel))
		invertible := a.Have(
			"it is invertible over its original field",
			"invertible_fractional(«sourceLevelFieldRing»(r),U(r),«levelIdeal»)",
			By(level, atLevel, nonzero))
		a.Show(
			"extension to T recovers H",
			By(L, data, level, contains, invertible, generates, At(extend, fieldOps, e, u, T, G)))
	})
}
