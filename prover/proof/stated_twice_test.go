package proof

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// statedTwiceLeaf parses `∀…. H₁ ⇒ … ⇒ Hₙ ⇒ C` and returns the leaf
// `H₁, …, Hₙ ⊢ C` over the statement's binders, left free.
func statedTwiceLeaf(t *testing.T, text string, hyps int) Prop {
	t.Helper()
	res := dsl.ParsePropTextInScope(text, &dsl.ParseScope{})
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	body := res.Prop.Conclusion()
	for abs := ext.MatchesFORALL(body); !abs.IsZero(); abs = ext.MatchesFORALL(body) {
		body = abs.Body()
	}
	var antecedents []core.Term
	for range hyps {
		h, c, ok := ext.MatchesIMPLY(body)
		require.True(t, ok, "%s: an antecedent is missing", text)
		antecedents, body = append(antecedents, h), c
	}
	return core.MakeProp(body, antecedents...)
}

const statedTwiceVars = "∀P Q R:(num → bool). ∀S:(num → num → bool). ∀A:bool. "

// TestStatedTwice_ClosesOnTheIdentityOfTwoNormalForms: a leaf whose
// refute set holds a statement and its negation up to the pre-CNF
// normal form is proved from the two normalizations, whichever two
// members they are — the conclusion and a hypothesis, or two
// hypotheses under any conclusion.
func TestStatedTwice_ClosesOnTheIdentityOfTwoNormalForms(t *testing.T) {
	for _, row := range []struct {
		name, text string
		hyps       int
	}{
		{"the conclusion is a hypothesis with a conjunction regrouped",
			"(∃x:num. P(x) ∧ (Q(x) ∧ R(x))) ⇒ (∃x:num. P(x) ∧ Q(x) ∧ R(x))", 1},
		{"the conclusion is a hypothesis with its conjuncts in another order",
			"(∀x:num. Q(x) ∧ P(x)) ⇒ (∀y:num. P(y) ∧ Q(y))", 1},
		{"an implication against its disjunction",
			"(∀x:num. P(x) ⇒ Q(x)) ⇒ (∀x:num. ¬P(x) ∨ Q(x))", 1},
		{"a quantifier block in another order",
			"(∀x y:num. S(x, y)) ⇒ (∀y x:num. S(x, y))", 1},
		// The negation of an equivalence keeps the side it was written
		// on, `¬(a ⇔ b)` as `¬a ⇔ b`, so these two meet at the
		// conclusion's own form and not at the two negations.
		{"an equivalence with its sides exchanged",
			"(∀x:num. Q(x) ⇔ P(x)) ⇒ (∀x:num. P(x) ⇔ Q(x))", 1},
		{"an equivalence with its sides exchanged, in refutation form",
			"(∀x:num. Q(x) ⇔ P(x)) ⇒ ¬(∀x:num. P(x) ⇔ Q(x)) ⇒ ⊥", 2},
		{"the leaf in refutation form",
			"(∃x:num. P(x) ∧ (Q(x) ∧ R(x))) ⇒ ¬(∃x:num. P(x) ∧ Q(x) ∧ R(x)) ⇒ ⊥", 2},
		{"two hypotheses that contradict, under a conclusion of its own",
			"(∀x:num. P(x) ⇒ Q(x)) ⇒ (∃x:num. P(x) ∧ ¬Q(x)) ⇒ A", 2},
		{"beside a hypothesis that takes no part",
			"A ⇒ (∀x:num. P(x) ⇒ Q(x)) ⇒ (∀x:num. ¬P(x) ∨ Q(x))", 2},
	} {
		t.Run(row.name, func(t *testing.T) {
			leaf := statedTwiceLeaf(t, statedTwiceVars+row.text, row.hyps)
			thm := makeStepTestEnv().statedTwice(t.Context(), leaf)
			require.NotNil(t, thm, "the leaf holds one statement twice")
			require.True(t, prop.IsStronger(thm, leaf), "%s does not prove %s", prop.PrintProp(thm), prop.PrintProp(leaf))
			_ = thm.AsThmCert()
		})
	}
}

// TestStatedTwice_LeavesEveryOtherLeafToTheRefuter: where no two
// members of the refute set meet, there is nothing to close on — a
// statement another one only implies included.
func TestStatedTwice_LeavesEveryOtherLeafToTheRefuter(t *testing.T) {
	for _, row := range []struct {
		name, text string
		hyps       int
	}{
		{"a conclusion its hypothesis implies",
			"(∀x:num. P(x) ∧ Q(x)) ⇒ (∀x:num. P(x))", 1},
		{"a conclusion with a conjunct its hypothesis lacks",
			"(∃x:num. P(x) ∧ Q(x)) ⇒ (∃x:num. P(x) ∧ Q(x) ∧ R(x))", 1},
		{"hypotheses that contradict only through a third",
			"(∀x:num. P(x) ⇒ Q(x)) ⇒ (∀x:num. Q(x) ⇒ R(x)) ⇒ (∃x:num. P(x) ∧ ¬R(x)) ⇒ ⊥", 3},
		{"no hypothesis", "(∀x:num. P(x) ⇒ P(x))", 0},
	} {
		t.Run(row.name, func(t *testing.T) {
			leaf := statedTwiceLeaf(t, statedTwiceVars+row.text, row.hyps)
			require.Nil(t, makeStepTestEnv().statedTwice(t.Context(), leaf))
		})
	}
}
