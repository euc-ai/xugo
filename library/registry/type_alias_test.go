package registry

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
)

// A chapter's type alias is a spelling: a definition and a member
// written with it mint and state what the type it stands for would,
// under the same keys, and are served with the alias where their
// author wrote it.
func TestWithTypeAlias(t *testing.T) {
	const chart = "prod(set(A), A → num → real)"
	fam := NewFamily("zz_type_alias", nil).WithTypeAlias("zz_reg_chart(A)", chart)
	require.Len(t, fam.TypeAliases(), 1)
	require.Equal(t, "zz_reg_chart(A)", fam.TypeAliases()[0].Head())
	require.Equal(t, chart, fam.TypeAliases()[0].Type)

	// The constant is minted at the type the alias stands for.
	equation := "∀c:zz_reg_chart(A). zz_reg_chart_domain(c) = fst(c)"
	def := fam.Define(DefEntry{
		Name:      "ChartDomainDef",
		Const:     "zz_reg_chart_domain",
		Type:      "zz_reg_chart(A) → set(A)",
		Equations: []string{equation},
	})
	meta, ok := GetConstMetaManager().LoadConstMeta(core.TermName("zz_reg_chart_domain"))
	require.True(t, ok)
	want, err := dsl.ParseTypeText(chart + " → set(A)")
	require.NoError(t, err)
	require.True(t, meta.AbsType().Equals(want), "minted at %v, want %v", meta.AbsType(), want)

	// The definition's statement is the door's print, and takes the
	// binder type its equation wrote.
	require.Equal(t, equation, def.StatementText())

	// A member stated with the alias is the member stated without it.
	aliased := "∀𝒜:set(zz_reg_chart(A)). ∀c:zz_reg_chart(A). c ∈ 𝒜 ⇒ zz_reg_chart_domain(c) = fst(c)"
	expanded := "∀𝒜:set(" + chart + "). ∀c:" + chart + ". c ∈ 𝒜 ⇒ zz_reg_chart_domain(c) = fst(c)"
	card := fam.Add(ProofEntry{Name: "DomainOfMember", Build: fam.Card(aliased, "the domain is the first component")})
	withAlias, err := card.KeyOfText(aliased)
	require.NoError(t, err)
	without, err := card.KeyOfText(expanded)
	require.NoError(t, err)
	require.Equal(t, without, withAlias, "the alias changed the member's key")
	require.Equal(t, aliased, card.StatementText(), "a member's text is served as its author wrote it")

	// A second alias of one type is a second name for a use of it.
	NewFamily("zz_type_alias_second", nil).WithTypeAlias("zz_reg_local_frame(A)", chart)
	other, err := card.KeyOfText("∀𝒜:set(zz_reg_local_frame(A)). ∀c:zz_reg_chart(A). c ∈ 𝒜 ⇒ zz_reg_chart_domain(c) = fst(c)")
	require.NoError(t, err)
	require.Equal(t, without, other)
}

func TestWithTypeAliasRefusals(t *testing.T) {
	fam := NewFamily("zz_type_alias_refusals", nil).WithTypeAlias("zz_reg_refused_alias(A)", "set(A)")
	fam.Define(DefEntry{
		Name:      "ConstDef",
		Const:     "zz_reg_alias_const",
		Type:      "bool → bool",
		Equations: []string{"∀p:bool. zz_reg_alias_const(p) ⇔ ¬p"},
	})
	// A type the corpus holds: one a registered constant's type mentions.
	tag := core.MakeCompositeType(core.MakeMetaType("zz_reg_alias_tag", 0))
	GetConstMetaManager().LoadOrStoreConstMeta(core.MakeConstMeta("zz_reg_alias_tag_of", core.MakeFun(tag, core.TypeBool())))
	for name, declare := range map[string]func(){
		"a constant's name":       func() { fam.WithTypeAlias("zz_reg_alias_const(A)", "set(A)") },
		"a minted type's name":    func() { fam.WithTypeAlias("zz_reg_alias_tag", "num") },
		"a name declared already": func() { fam.WithTypeAlias("zz_reg_refused_alias(A)", "set(A)") },
		"an unknown type":         func() { fam.WithTypeAlias("zz_reg_refused_other(A)", "zz_reg_no_such_type(A)") },
	} {
		require.Panics(t, declare, name)
	}
	require.Len(t, fam.TypeAliases(), 1, "a refused declaration joined the family's aliases")

	// No type is minted under an alias's name.
	_, err := proof.AnalyzeDataDefinition("zz_reg_refused_alias", []string{"A"}, []proof.DataConstructorSpec{
		{Name: "zz_reg_refused_mk", Args: []string{"A"}},
	}, nil, nil)
	require.ErrorContains(t, err, "zz_reg_refused_alias(A) = set(A)")
}
