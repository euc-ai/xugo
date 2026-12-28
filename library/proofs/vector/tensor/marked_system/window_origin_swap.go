package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowOriginSwap exchanges the two blocks of taps at the origin.
// Rotating the legs preserves every reading, so the identity on assignments
// gives a cone extension and the bodies restrict to one another.
var WindowOriginSwap = windowOriginSwapThm{family.Add(registry.ProofEntry{
	Name: "WindowOriginSwap",
	Key:  "prop_32ee339add315aff",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀T R:window_test.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"T.arity = R.arity",
			"T.alphabet = R.alphabet",
			"T.sector = R.sector",
			"T.site = λj:num. depth_site(&0)",
			"R.site = λj:num. depth_site(&0)",
			"cone_context_on(K, ν, window_test_body(K, «C»))",
			"cone_context_on(K, ν, window_test_body(K, «D»))",
		},
		Conclusion: "window_test_body(K, «D»).arity = window_test_body(K, «C»).arity ∧ " +
			"window_test_body(K, «D»).legs = window_test_body(K, «C»).legs ∧ " +
			"«sites»(«D») = «sites»(«C») ∧ " +
			"cone_extension(K, ν, window_test_body(K, «C»), window_test_body(K, «D»), λj:num. j) ∧ " +
			"(∃S:set(num → real). " +
			"    finite(S) ∧ " +
			"    S ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        «assignments»(«C»), " +
			"        «tensor»(«D»), " +
			"        «sites»(«D»), " +
			"        «tensor»(«C»), " +
			"        «sites»(«C»))) ∧ " +
			"(∃H:set(num → real). " +
			"    finite(H) ∧ " +
			"    H ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        H, " +
			"        «assignments»(«D»), " +
			"        «tensor»(«C»), " +
			"        «sites»(«C»), " +
			"        «tensor»(«D»), " +
			"        «sites»(«D»)))",
		Abbrev: Abbrev{
			{Name: "sites", Text: "λU:window_test. window_test_body(K, U).site"},
			{Name: "assignments", Text: "λU:window_test. cone_assignments(window_test_body(K, U))"},
			{Name: "tensor", Text: "λU:window_test. λx:(num → num). window_test_body(K, U).body(x)"},
			{Name: "C", Text: "window_test_taps(T, R.legs, R.tapped, λj:num. &0)"},
			{Name: "D", Text: "window_test_taps(R, T.legs, T.tapped, λj:num. &0)"},
			{Name: "v", Text: "λj:num. COND(j < T.legs, j + R.legs, j - T.legs)"},
			{Name: "w", Text: "λj:num. COND(j < R.legs, j + T.legs, j - R.legs)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			rotate := ctx.Lemma(Statement{
				Binders:    "∀T R:window_test. ∀j:num.",
				Hypotheses: []string{"j < «C».legs"},
				Conclusion: "«v»(j) < «D».legs ∧ «D».tapped(«v»(j)) = «C».tapped(j) ∧ «w»(«v»(j)) = j",
			}, func(a *Argument, T, R *Expr[WindowTest], j *Expr[Nat], active Fact) {
				bound := a.Simplified(active, Fwd(WindowTestTapsDef), Fwd(window_product_formula.WindowTestLegsDef))
				a.Do(Simp(
					Fwd(WindowTestTapsDef),
					Fwd(window_product_formula.WindowTestLegsDef),
					Fwd(window_product_formula.WindowTestTappedDef)))
				a.Cases(a.TermAs[Bool]("j < T.legs"))
				a.When(
					"A leg of T moves past all the legs of R",
					func(b *Argument, first Fact) {
						b.Do(ByArith(first))
					})
				a.Otherwise(
					"A leg of R moves to the front by subtracting the length of T",
					func(b *Argument, second Fact) {
						b.Do(ByArith(second, bound))
					})
			})
			return ctx.Theorem(headline, func(a *Argument,
				K *Expr[FieldOps[A]], isField field.FieldFact[on.K], ν *Arrow[A, Real], integral Fact,
				T, R *Expr[WindowTest], arity, alphabet, sector, originT, originR Fact,
				source, target cone_context.ConeContextFact[on.K],
			) {
				C := a.TermAs[WindowTest]("«C»")
				D := a.TermAs[WindowTest]("«D»")
				v := a.TermAs[Fun[Nat, Nat]]("«v»")
				w := a.TermAs[Fun[Nat, Nat]]("«w»")
				shared := a.Have(
					"Both orders have the same variables, sector and total number of legs",
					"«C».arity = «D».arity ∧ "+
						"«C».alphabet = «D».alphabet ∧ "+
						"«C».sector = «D».sector ∧ "+
						"«C».legs = «D».legs",
					Simp(
						Fwd(WindowTestTapsDef),
						Fwd(window_product_formula.WindowTestArityDef),
						Fwd(window_product_formula.WindowTestAlphabetDef),
						Fwd(window_product_formula.WindowTestSectorDef),
						Fwd(window_product_formula.WindowTestLegsDef)),
					ByArith(alphabet, sector, arity))
				sites := a.Have(
					"Both the original and the appended taps lie at the origin",
					"«C».site = (λj:num. depth_site(&0)) ∧ «D».site = «C».site",
					Simp(
						Fwd(WindowTestTapsDef),
						Fwd(window_product_formula.WindowTestSiteDef),
						Fwd(originT),
						Fwd(originR)),
					ByArith())
				injective := a.Have(
					"The reverse rotation undoes the forward rotation",
					"injective_on({j:num | j < «C».legs}, «v»)",
					Simp(Fwd(functions.InjectiveOnLeftInverse)),
					Witness(w),
					By(At(rotate, T, R)))
				onto := a.Have(
					"Every leg of the swapped test has a preimage",
					"∀l:num. l < «D».legs ⇒ ∃j:num. j < «C».legs ∧ «v»(j) = l",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						active := b.Assume()
						b.Take(b.TermAs[Nat]("«w»(l)"))
						b.Show(
							"Rotating back gives the required leg",
							By(active, At(rotate, R, T, l)))
					}))
				a.Show(
					"The two rotations preserve the taps in both directions",
					By(
						isField,
						integral,
						source,
						target,
						shared,
						sites,
						At(rotate, T, R),
						At(rotate, R, T),
						injective,
						onto,
						WindowOriginPermutation.At(K, ν, C, D, w, v)))
			})
		}),
})}
