package proof

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/require"
)

// TestScript_ConstAtLeavesTheParseScope: Const registers the constant
// at the instance it is handed, and a later text then reads the bare
// name at that instance; ConstAt builds the same value and registers
// nothing, so the text reads the name as the scope served it before —
// here through the resolver, at the instance the text's own types give.
func TestScript_ConstAtLeavesTheParseScope(t *testing.T) {
	a, b := core.MakeVarType("A"), core.MakeVarType("B")
	atA := MakeFun(a, TypeBool)
	const text = "∀s:(B → bool). s = zz_const_at_empty ⇒ s = zz_const_at_empty"
	for _, tc := range []struct {
		name    string
		declare func(*Script) Term
		atB     bool
	}{
		{"ConstAt", func(s *Script) Term { return s.ConstAt("zz_const_at_empty", atA) }, true},
		{"Const", func(s *Script) Term { return s.Const("zz_const_at_empty", atA) }, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			env := makeStepTestEnv()
			meta := core.MakeConstMeta("zz_const_at_empty", atA)
			env.ProofService.LoadOrStoreConstMeta(meta)
			ctx := NewScript(env)
			ctx.ParseScope.ConstResolver = func(name string) core.ConstTermMeta {
				if name == "zz_const_at_empty" {
					return meta
				}
				return core.ConstTermMeta{}
			}
			value := tc.declare(ctx)
			require.True(t, value.Type().Equals(atA), "the value is the constant at the instance asked for")

			read := func() (p Prop, refused any) {
				defer func() { refused = recover() }()
				return ctx.MakePropText(text), nil
			}
			p, refused := read()
			if !tc.atB {
				require.NotNil(t, refused, "Const pins the name at A → bool, where the text needs B → bool; read %v", p)
				return
			}
			require.Nil(t, refused)
			found := false
			for _, c := range collectConsts(p.Conclusion()) {
				if string(c.Name()) == "zz_const_at_empty" {
					found = true
					require.True(t, c.Type().Equals(MakeFun(b, TypeBool)), "read at %s", c.Type())
				}
			}
			require.True(t, found, "the text reads the constant")
		})
	}
}

// collectConsts lists the constant occurrences of t.
func collectConsts(t core.Term) []core.ConstTerm {
	switch tt := t.(type) {
	case core.ConstTerm:
		return []core.ConstTerm{tt}
	case core.AppliedTerm:
		return append(collectConsts(tt.Fun()), collectConsts(tt.Arg())...)
	case core.AbsTerm:
		return collectConsts(tt.Body())
	}
	return nil
}
