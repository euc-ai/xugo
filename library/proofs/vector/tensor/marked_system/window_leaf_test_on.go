package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafTestOn reads m coordinates with admissible alphabets and sectors at one
// depth, without masks or windows. These coordinate taps separate assignments
// because all remaining coordinates are padded with zero.
var WindowLeafTestOn = windowLeafTestOnThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafTestOn",
	Key:  "prop_152ca739ea670cb5",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀Θ:set(real). ∀T:window_test. ∀m:num. ∀h:real.",
		Hypotheses: []string{
			"∀i:num. " +
				"    i < m ⇒ " +
				"    finite(T.alphabet(i)) ∧ " +
				"    T.alphabet(i) ≠ ∅ ∧ " +
				"    fst(T.sector(i)) < snd(T.sector(i)) ∧ " +
				"    fst(T.sector(i)) ∈ Θ ∧ " +
				"    snd(T.sector(i)) ∈ Θ",
		},
		Conclusion: "∃P:window_test. " +
			"    window_test_on(E, Θ, P) ∧ " +
			"    P.arity = m ∧ " +
			"    P.alphabet = T.alphabet ∧ " +
			"    P.sector = T.sector ∧ " +
			"    P.legs = m ∧ " +
			"    P.tapped = «coordinate» ∧ " +
			"    P.site = «vertical» ∧ " +
			"    P.masks = 0 ∧ " +
			"    P.windows = 0",
		Abbrev: Abbrev{
			{Name: "coordinate", Text: "λj:num. λy:(num → num). y(j)"},
			{Name: "vertical", Text: "λj:num. depth_site(h)"},
			{Name: "leaf", Text: "window_test_of(m, " +
				"    T.alphabet, " +
				"    T.sector, " +
				"    m, " +
				"    «coordinate», " +
				"    «vertical», " +
				"    0, " +
				"    T.mask_leg, " +
				"    T.mask_group, " +
				"    T.mask_type, " +
				"    T.mask_across, " +
				"    T.mask_top, " +
				"    0, " +
				"    T.window_leg, " +
				"    T.number, " +
				"    T.denominator, " +
				"    T.window_type, " +
				"    T.window_across, " +
				"    T.band, " +
				"    T.top)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		m *Expr[Nat],
		h *Expr[Real],
		variables Fact,
	) {

		a.Take(a.TermAs[WindowTest]("«leaf»"))
		valid := a.Have(
			"The coordinate test is admissible",
			"window_test_on(E, Θ, «leaf»)",
			Unfold(window_product_formula.WindowTestOnDef),
			SplitConjAll(
				Case(
					"The m variables have the prescribed alphabets and sectors",
					By(variables)),
				Case(
					"Every leg stands on the vertical at depth h",
					By(plane_sector.DepthSiteInPlane)),
				Case(
					"The taps read every active coordinate",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
					Derive(func(b *Argument) {
						x, y := b.FixAs[Fun[Nat, Nat]](), b.FixAs[Fun[Nat, Nat]]()
						agree := b.Assume()
						b.Show(
							"Both assignments extend the same letters by zero",
							BySets(
								agree,
								indexed_functions.IndexedFunctionsExtensional.At(
									b.TermAs[Set[Nat]]("{i:num | i < m}"),
									b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
									b.TermAs[Fun[Nat, Set[Nat]]]("T.alphabet"),
									x, y)))
					})),
				Case(
					"There are no masks",
					By(nat_order.LessThanZeroClause)),
				Case(
					"There are no windows",
					By(nat_order.LessThanZeroClause))))
		a.Show(
			"The record has the prescribed fields",
			By(Normalized, valid))
	}),
})}
