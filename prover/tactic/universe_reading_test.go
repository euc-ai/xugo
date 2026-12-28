package tactic

import (
	"sync"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

var (
	universeVocabOnce  sync.Once
	universeVocabMetas map[string]core.ConstTermMeta
)

// universeVocabulary is readingVocabulary with the whole-type set minted
// with its definition, as the set_basic chapter defines it.
func universeVocabulary() map[string]core.ConstTermMeta {
	universeVocabOnce.Do(func() {
		metas := map[string]core.ConstTermMeta{}
		for name, m := range readingVocabulary() {
			metas[name] = m
		}
		x := ext.Var("x", core.TypeA())
		metas["universe"] = core.NewConstDef(x.To(ext.T).Core(), "universe").Meta()
		universeVocabMetas = metas
	})
	return universeVocabMetas
}

// universeScope is readingScope over universeVocabulary, with a truth
// value, a set and a function beside its predicates and points.
func universeScope() *dsl.ParseScope {
	scope := readingScope(false)
	scope.ConstMetas = universeVocabulary()
	scope.Vars["Q"] = core.TypeBool()
	scope.Vars["s"] = core.MakeFun(ext.NumType, core.TypeBool())
	scope.Vars["f"] = core.MakeFun(ext.NumType, ext.NumType)
	return scope
}

// A membership in the whole-type set reads ⊤, and the constant is folded
// out of what holds it; the kernel's bridge states the same equation.
func TestUniverseReading_ShapesAgree(t *testing.T) {
	scope := universeScope()
	for _, c := range []struct{ term, read string }{
		{"a ∈ 𝕌", "⊤"},
		{"a ∉ 𝕌", "⊥"},
		{"a ∈ 𝕌 ∧ P(a)", "P(a)"},
		{"a ∈ 𝕌 ∧ b ∈ 𝕌", "⊤"},
		{"a ∈ 𝕌 ⇒ Q", "Q"},
		{"P(a) ⇒ a ∈ 𝕌", "⊤"},
		// Under a binder, the point the bound variable or a term over it.
		{"∀x:num. x ∈ 𝕌 ⇒ P(x)", "∀x:num. P(x)"},
		{"∀i:num. f(i) ∈ 𝕌", "⊤"},
		{"∃x:num. x ∈ 𝕌 ∧ P(x)", "∃x:num. P(x)"},
		// The point a set: the whole type of sets.
		{"s ∈ 𝕌 ∧ P(a)", "P(a)"},
		// Beside a membership the reading leaves alone.
		{"a ∈ 𝕌 ∧ b ∈ s", "b ∈ s"},
	} {
		term, want := readingTerm(t, scope, c.term), readingTerm(t, scope, c.read)
		require.True(t, SpellsUniverseMembership(term), "%s spells a membership in 𝕌", c.term)
		got := UniverseNormal(term)
		require.True(t, got.AlphaEquals(want), "%s reads as %s, want %s", c.term, ext.PrintTerm(got), c.read)
		bridge := UniverseBridge(term)
		require.NotNil(t, bridge, "%s has a bridge", c.term)
		require.Equal(t, 0, bridge.NumHyps())
		require.True(t, prop.Lhs(bridge).AlphaEquals(term), "the bridge's left side is the term")
		require.True(t, prop.Rhs(bridge).AlphaEquals(want), "the bridge's right side is the reading: %s", ext.PrintTerm(prop.Rhs(bridge)))
	}
}

// What is read is the membership in 𝕌 alone: a membership in another
// set, an inclusion in 𝕌, an equation with 𝕌 and 𝕌 at a point are left
// as written, and so is a membership spelled with a constant that
// carries no definition.
func TestUniverseReading_ReadsNothingElse(t *testing.T) {
	scope := universeScope()
	for _, text := range []string{
		"a ∈ s",
		"a ∈ {p:num | P(p)}",
		"s = 𝕌",
		"P(a) ∧ Q",
	} {
		term := readingTerm(t, scope, text)
		require.False(t, SpellsUniverseMembership(term), text)
		require.Nil(t, UniverseBridge(term), text)
		require.True(t, UniverseNormal(term).Equals(term), text)
	}

	// The surface constants a parse falls back to carry no definition.
	surface := readingTerm(t, readingScope(false), "a ∈ 𝕌 ⇒ P(a)")
	require.False(t, SpellsUniverseMembership(surface), "a membership spelled with undefined constants is not read")
	require.Nil(t, UniverseBridge(surface))

	// The whole-type set applied at a point is no membership.
	num := ext.NumType
	universe := core.MakeConstTerm(universeVocabulary()["universe"], core.MakeFun(num, core.TypeBool()))
	applied := core.Apply(universe, ext.Var("a", num).Core())
	require.False(t, SpellsUniverseMembership(applied))
	require.Nil(t, UniverseBridge(applied))
}

// A membership in the η-long form of the whole-type set, `a ∈ (λy. 𝕌(y))`
// — what a βη normal form spells — is the same membership, and reads ⊤.
func TestUniverseReading_EtaLongUniverse(t *testing.T) {
	scope := universeScope()
	spelled := readingTerm(t, scope, "a ∈ 𝕌 ∧ P(a)")
	long := ext.BetaEtaNormalize(t.Context(), spelled)
	require.False(t, long.AlphaEquals(spelled), "fixture: the βη normal form spells 𝕌 η-long: %s", ext.PrintTerm(long))
	require.True(t, SpellsUniverseMembership(long))
	bridge := UniverseBridge(long)
	require.NotNil(t, bridge)
	require.True(t, prop.Lhs(bridge).AlphaEquals(long), "the bridge's left side is the term as spelled")
	require.True(t, prop.Rhs(bridge).AlphaEquals(readingTerm(t, scope, "P(a)")), "it reads as the membership does: %s", ext.PrintTerm(prop.Rhs(bridge)))
}

// The step on a leaf: a conclusion that reads ⊤ closes it, a hypothesis
// that reads ⊥ closes it, and any other leaf that spells a membership in
// 𝕌 is read, conclusion and hypotheses, into one child.
func TestUniverseReadTactic(t *testing.T) {
	scope := universeScope()
	term := func(text string) core.Term { return readingTerm(t, scope, text) }

	closed := UniverseReadTactic(core.MakeProp(term("∀i:num. f(i) ∈ 𝕌"), term("P(a)")))
	require.NotNil(t, closed, "a conclusion that reads ⊤")
	require.Equal(t, 0, closed.Size())

	closed = UniverseReadTactic(core.MakeProp(term("P(b)"), term("a ∉ 𝕌")))
	require.NotNil(t, closed, "a hypothesis that reads ⊥")
	require.Equal(t, 0, closed.Size())

	read := UniverseReadTactic(core.MakeProp(term("a ∈ 𝕌 ∧ P(a)"), term("b ∈ 𝕌 ⇒ P(b)"), term("K(n)")))
	require.NotNil(t, read)
	require.Equal(t, 1, read.Size())
	child := read.ChildGoal(0)
	require.True(t, child.Conclusion().AlphaEquals(term("P(a)")), "the conclusion read: %s", ext.PrintTerm(child.Conclusion()))
	require.True(t, child.HasHyp(term("P(b)")), "the guarded hypothesis read as its consequent")
	require.True(t, child.HasHyp(term("K(n)")), "a hypothesis that spells no membership in 𝕌 stands")

	require.Nil(t, UniverseReadTactic(core.MakeProp(term("P(a)"), term("a ∈ s"))), "a leaf that spells none is refused")
}
