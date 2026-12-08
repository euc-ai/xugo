package emit

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
)

// A statement's canonical form and its install form are computed at the
// first ask and read from the emitter after it, for the statement and
// for every statement α-equal to it.
func TestForms_EachStatementIsNormalizedOnce(t *testing.T) {
	parse := func(text string) core.Prop {
		p := dsl.ParsePropTextInScope(text, nil)
		require.Empty(t, p.Errors)
		return p.Prop
	}
	stated := parse("∀P:(B → bool). ∀f:(A → B). ∀x:A. (∀y:B. P(y)) ⇒ P(f(x))")
	twin := parse("∀Q:(B → bool). ∀g:(A → B). ∀z:A. (∀w:B. Q(w)) ⇒ Q(g(z))")
	require.Equal(t, stated.AlphaKey(), twin.AlphaKey())

	e := new(_Emitter)
	canonical, _ := proof.Normalize(stated)
	require.True(t, e.normalize(stated).AlphaEquals(canonical))
	require.Equal(t, 1, e.forms.canonical.PropCacheSize())
	require.True(t, e.normalize(twin).AlphaEquals(canonical))
	require.Equal(t, 1, e.forms.canonical.PropCacheSize())

	install := e.installForm(stated)
	require.True(t, install.form.AlphaEquals(proof.InstallForm(stated)))
	require.Equal(t, proof.OrderedPropTypeVars(install.form), install.typeVars)
	require.Len(t, install.typeVars, 2)
	// What the emitter holds under the statement's α-key is what a
	// later ask answers.
	kept := _InstallForm{form: canonical}
	e.forms.install.Store(stated.AlphaKey(), kept)
	require.Equal(t, kept, e.installForm(stated))
	require.Equal(t, kept, e.installForm(twin))
	require.Equal(t, 1, e.forms.install.Size())
}

// A premise judged against the sections it may cite asks each
// section's forms once, however often it is judged.
func TestForms_ASectionIsAskedOnceForAllItsPremises(t *testing.T) {
	parse := func(text string) core.Prop {
		p := dsl.ParsePropTextInScope(text, nil)
		require.Empty(t, p.Errors)
		return p.Prop
	}
	decoy := parse("∀f:(A → B). ∀P:(B → bool). ∀x:A. (∀y:B. P(y)) ⇒ P(f(x))")
	stated := parse("∀P:(B → bool). ∀f:(A → B). ∀x:A. (∀y:B. P(y)) ⇒ P(f(x))")
	monomorphic := parse("∀p:bool. p ⇒ p")
	install := core.PropTypeInst(stated,
		core.MakeTypeSubst(core.MakeVarType("A"), core.MakeVarType("B")),
		core.MakeTypeSubst(core.MakeVarType("B"), core.MakeVarType("A")))
	other := core.PropTypeInst(stated,
		core.MakeTypeSubst(core.MakeVarType("A"), core.TypeBool()))
	readers := []*ext.PoolReader{{}, {}, {}, {}}
	e := &_Emitter{
		reader: readers[3], printer: &ext.GoTermPrinter{BareNames: true},
		sections: []*_SectionEmit{
			{reader: readers[0], goal: monomorphic, varName: "monomorphic"},
			{reader: readers[1], goal: decoy, varName: "differentOrder"},
			{reader: readers[2], goal: stated, varName: "chosen"},
			{reader: readers[3], goal: install, varName: "consumer"},
		},
	}
	numberSections(e)
	for range 3 {
		_, _, ok := e.bySectionInstanceExpr(install)
		require.True(t, ok)
	}
	// The three sections before the consumer, by their install forms;
	// the two with type variables and the premise, by their canonical
	// forms.
	require.Equal(t, 3, e.forms.install.Size())
	require.Equal(t, 3, e.forms.canonical.PropCacheSize())
	_, _, ok := e.bySectionInstanceExpr(other)
	require.True(t, ok)
	require.Equal(t, 3, e.forms.install.Size())
	require.Equal(t, 4, e.forms.canonical.PropCacheSize(), "the second premise alone is new")
}

// An external leaf the resolver answers at the payload's own key is
// found without the payload's normal form.
func TestResolveExternalLeafProp_RawKeyAsksNoNormalForm(t *testing.T) {
	p := dsl.ParsePropTextInScope("∀p:bool. ∀q:bool. q ∧ p ⇒ p", nil)
	require.Empty(t, p.Errors)
	payload := p.Prop
	normalized, _ := proof.Normalize(payload)
	require.NotEqual(t, payload.AlphaKey(), normalized.AlphaKey())
	answering := func(key core.PropKey) *_Emitter {
		return &_Emitter{opts: EmitOptions{ResolveExternalLeaf: func(k core.PropKey) (ExternalLeaf, bool) {
			return ExternalLeaf{Key: k}, k == key
		}}}
	}

	e := answering(payload.AlphaKey())
	leaf, ok := e.resolveExternalLeafProp(payload)
	require.True(t, ok)
	require.Equal(t, payload.AlphaKey(), leaf.Key)
	require.Zero(t, e.forms.canonical.PropCacheSize())

	e = answering(normalized.AlphaKey())
	leaf, ok = e.resolveExternalLeafProp(payload)
	require.True(t, ok)
	require.Equal(t, normalized.AlphaKey(), leaf.Key)

	e = answering("")
	leaf, ok = e.resolveExternalLeafProp(payload)
	require.False(t, ok)
	require.Equal(t, ExternalLeaf{}, leaf)
}
