package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshContextWindow realizes the fresh variables by tapping each coordinate
// once at the origin. Nonempty alphabets allow every letter to occur, so the
// labels of these taps give the same basis words over every field.
var FreshContextWindow = freshContextWindowThm{family.Add(registry.ProofEntry{
	Name: "FreshContextWindow",
	Key:  "prop_1dd230fa03fe3f83",
	Build: family.Sections(Statement{
		Binders: "∀m:num. ∀Q:(num → set(num)). ∀S:(num → prod(real, real)).",
		Hypotheses: []string{
			"∀j:num. j < m ⇒ Q(j) ≠ ∅",
		},
		Conclusion: "∃T:window_test. " +
			"    T.arity = m ∧ " +
			"    T.alphabet = Q ∧ " +
			"    T.sector = S ∧ " +
			"    T.legs = m ∧ " +
			"    T.tapped = «coordinate» ∧ " +
			"    T.site = «origin» ∧ " +
			"    T.masks = 0 ∧ " +
			"    T.windows = 0 ∧ " +
			"    (∀K:field_ops(A). window_test_body(K, T) = fresh_context(K, m, Q, S))",
		Abbrev: Abbrev{
			{Name: "coordinate", Text: "λj:num. λy:(num → num). y(j)"},
			{Name: "origin", Text: "λj:num. depth_site(&0)"},
			{Name: "ranges", Text: "λn:num. λP:window_test. λj:num. " +
				"    COND(j < n, " +
				"        {number_label(y(j)) | " +
				"            y | " +
				"            y ∈ indexed_functions({i:num | i < P.arity}, λi:num. 0, P.alphabet)}, " +
				"        {λk:num. 0})"},
			{Name: "labels", Text: "λn:num. λR:(num → set(num)). λj:num. " +
				"    COND(j < n, {number_label(c) | c | c ∈ R(j)}, {λk:num. 0})"},
			{Name: "leaf", Text: "window_test_of(m, " +
				"    Q, " +
				"    S, " +
				"    m, " +
				"    «coordinate», " +
				"    «origin», " +
				"    0, " +
				"    λj:num. 0, " +
				"    λj:num. mk_group(λa:num. λc:num. 0, 0, λa:num. 0, {0}), " +
				"    λj:num. (&0, &0), " +
				"    λj:num. (&0, &0), " +
				"    λj:num. &0, " +
				"    0, " +
				"    λj:num. 0, " +
				"    λj:num. λa:num. complex_of_real(&0), " +
				"    λj:num. complex_of_real(&0), " +
				"    λj:num. (&0, &0), " +
				"    λj:num. (&0, &0), " +
				"    λj:num. (&0, &0), " +
				"    λj:num. λξ:(num → real). &0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			ranges := ctx.Lemma(Statement{
				Binders:    "∀T:window_test.",
				Hypotheses: []string{"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅"},
				Conclusion: "«ranges»(T.arity, T) = «labels»(T.arity, T.alphabet)",
			}, func(a *Argument, T *Expr[WindowTest], nonempty Fact) {
				a.Show(
					"Compare the label sets at each coordinate",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Fix()
						b.Cases(b.TermAs[Bool]("j < T.arity"))
						b.When(
							"Each letter occurs as a coordinate of some assignment",
							Simp(Fwd(WindowLeafLabels), Fwd(set_basic.ImageDef)),
							BySets())
						b.Otherwise(
							"Both sets contain only the padding label",
							func(c *Argument, outside Fact) { c.Do(By(outside)) })
					}))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				m *Expr[Nat],
				Q *Arrow2[Nat, Nat, Bool],
				S *Arrow[Nat, Prod[Real, Real]],
				nonempty Fact,
			) {
				leaf := a.TermAs[WindowTest]("«leaf»")
				a.Take(leaf)
				labels := a.Have(
					"The coordinate taps have exactly the prescribed label sets",
					"«ranges»(m, «leaf») = «labels»(m, Q)",
					By(nonempty, At(ranges, leaf)))
				a.Show(
					"The sites are at the origin and each word reads its own coordinates",
					Simp(
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(convolution_window.FreshContextDef),
						Fwd(plane_sector.DepthSiteDef),
						Fwd(labels)),
					Basic())
			})
		}),
})}
