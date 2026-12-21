package proofcert

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/require"
)

func recordingProcess(t *testing.T) bool {
	t.Helper()
	if os.Getenv("XUGO_CERT_MODE") != "record" {
		bin, err := os.Executable()
		require.NoError(t, err)
		cmd := exec.Command(bin, "-test.run=^"+t.Name()+"$", "-test.v")
		cmd.Env = append(os.Environ(), "XUGO_CERT_MODE=record")
		out, err := cmd.CombinedOutput()
		require.NoError(t, err, "%s", out)
		return false
	}
	return true
}

func TestRoundTrip(t *testing.T) {
	if !recordingProcess(t) {
		return
	}
	x, y := core.Var("x", core.TypeBool()), core.Var("y", core.TypeBool())
	f := core.Var("f", core.MakeFun(core.TypeBool(), core.TypeBool()))
	r := core.Refl(x)
	a := core.Assume(x)
	promise := core.Promise(r, func(core.Forcer) core.ThmCert { return r })
	lazy := core.EqTrans(core.EqSym(promise), r)
	ax := core.NewAxiom(core.Eq(x, x))
	root := core.Promise(ax, func(core.Forcer) core.ThmCert { panic("not executed") })
	trusted, _ := core.ForceWithBoundary(context.Background(), root, func(core.Prop) bool { return true })
	def := core.NewConstDef(core.Abs(x, x), "cert_identity")
	absType := core.Abs(x, core.Eq(x, x))
	source := core.EqMP(core.EqSym(core.Beta(core.Apply(absType, x))), r)
	_, abs, _ := core.NewTypeDef(source, "cert_type", "cert_abs", "cert_rep")
	first, second := abs.Meta().TypeDefExpand(source)
	typeRule := core.PropTypeInst(core.Refl(core.Var("z", core.TypeA())), core.MakeTypeSubst(core.TypeA(), core.TypeBool()))
	subst := []core.TermSubst{core.MakeTermSubst(x, y)}
	termRule := core.PropTermInst(r, subst...)
	subst[0] = core.TermSubst{}
	_, _, _, exported := termRule.AsThmCert().Derivation().Inspect()
	exported.([]core.TermSubst)[0] = core.TermSubst{}
	var roots []core.ThmCert
	for _, p := range []core.Prop{r, a, ax, trusted, core.Beta(core.Apply(core.Abs(x, x), x)), core.Eta(core.Apply(f, x)),
		core.Select(core.Apply(f, x)), core.PropApply(core.Refl(f), r), core.PropLeftApply(f, r), core.PropRightApply(core.Refl(f), x),
		core.PropAbs(x, r), core.EqMP(r, a), core.Deduct(a, a), core.DeriveTrans(a, a), lazy, typeRule, termRule, def.DefThm(), first, second} {
		roots = append(roots, core.Force(context.Background(), core.AsThm(p)))
	}
	data := Encode("example", roots)
	resolve := func(p core.Prop, door core.AssumptionDoor) core.ThmCert {
		if door == core.AxiomDoor {
			return ax
		}
		return trusted
	}
	got, err := Replay(data, "example", resolve)
	require.NoError(t, err)
	require.NoError(t, Compare(roots, got))
	require.Error(t, Compare(roots, got[:len(got)-1]))
	require.Error(t, Compare([]core.ThmCert{ax}, []core.ThmCert{trusted}))
	require.Panics(t, func() { Encode("test", []core.ThmCert{core.TestThm(x)}) })
	_, err = Replay(data, "wrong", resolve)
	require.Error(t, err)
	_, err = Replay(data, "example", func(core.Prop, core.AssumptionDoor) core.ThmCert { return ax })
	require.Error(t, err)
	for i := range len(data) {
		result, err := Replay(data[:i], "example", resolve)
		require.Error(t, err)
		require.Nil(t, result)
	}
	_, err = Replay(append(slices.Clone(data), 0), "example", resolve)
	require.Error(t, err)
}

// A v1 file can give two identical instructions distinct IDs. Both
// references must remain valid when reading such a file.
func TestReplayRepeatedInstructions(t *testing.T) {
	p := packet(Magic)
	p.str("repeated")
	p.put(2, 3)
	p.put(1)
	p.str("A")
	p.put(3)
	p.str("x")
	p.put(1)
	p.put(int(core.RuleRefl), 2, int(core.RuleRefl), 2)
	p.put(int(core.RuleEqTrans), 1, 2)
	p.put(1, 3)
	got, err := Replay(p, "repeated", nil)
	require.NoError(t, err)
	want := core.Refl(core.Var("x", core.MakeVarType("A")))
	require.NoError(t, Compare([]core.ThmCert{want}, got))
}

func TestRejectBadInstructions(t *testing.T) {
	for _, name := range []string{"%", "%0", "%-1", "%01", "%+1", "%abc", "%99999999999999999999999"} {
		p := packet(Magic)
		p.str("bad")
		p.put(2, 1, 1)
		p.str("A")
		p.put(3)
		p.str(name)
		p.put(1, int(core.RuleRefl), 2, 1, 1)
		got, err := Replay(p, "bad", nil)
		require.ErrorContains(t, err, "invalid de Bruijn variable name")
		require.Nil(t, got)
	}

	for _, body := range [][]byte{
		{0, 1, 255, 1, 1, 1},                  // unknown rule
		{0, 1, byte(core.RuleEqSym), 1, 1, 1}, // forward reference
		{0, 1, byte(core.RuleEqSym), 0, 1, 1},
		{0, 0, 0},                  // no theorem
		{0, 0, 255, 255, 255, 127}, // invalid allocation
		{1, 0, 5, 1, 1, 1, 1},      // term cycle
	} {
		in := packet(Magic)
		in.str("bad")
		_, err := Replay(append(in, body...), "bad", nil)
		require.Error(t, err)
	}
}

func TestAuditBinding(t *testing.T) {
	dir := t.TempDir()
	s := Store(dir)
	obj, err := s.Save([]byte("proof"), "key", 2)
	require.NoError(t, err)
	a := Audit{"binary", map[string]File{"entry": obj}}
	pin, err := s.Publish(a)
	require.NoError(t, err)
	restored, err := s.Open(pin, "binary")
	require.NoError(t, err)
	require.Equal(t, a, restored)
	_, err = s.Open(pin, "other")
	require.Error(t, err)
	_, err = s.Open("../other", "binary")
	require.Error(t, err)
	b, err := s.Load(obj)
	require.NoError(t, err)
	require.Equal(t, "proof", string(b))
	require.NoError(t, os.WriteFile(filepath.Join(dir, obj.Digest), []byte("wrong"), 0600))
	_, err = s.Load(obj)
	require.Error(t, err)
	require.NoError(t, os.WriteFile(filepath.Join(dir, pin), []byte("{}"), 0600))
	_, err = s.Open(pin, "binary")
	require.Error(t, err)
}

func TestStableEncoding(t *testing.T) {
	if !recordingProcess(t) {
		return
	}
	encode := func(t *testing.T, ps ...core.Prop) []byte {
		t.Helper()
		roots := make([]core.ThmCert, len(ps))
		for i, p := range ps {
			roots[i] = p.AsThmCert()
		}
		data := Encode("stable", roots)
		got, err := Replay(data, "stable", nil)
		require.NoError(t, err)
		require.NoError(t, Compare(roots, got))
		require.Equal(t, data, Encode("stable", got))
		return data
	}
	t.Run("reserved binder names", func(t *testing.T) {
		ty := core.TypeBool()
		x := core.Var("x", ty)
		// Var escapes the reserved prefix, so this free variable is named ˍ1.
		free := core.Var("%1", ty)
		source := core.Abs(x, core.Eq(x, free)).DeBruijn(0)
		require.True(t, source.HasFree(free))
		encode(t, core.Refl(source))
	})
	t.Run("sharing", func(t *testing.T) {
		branch := func() core.Prop { return core.EqSym(core.Refl(core.Var("x", core.TypeBool()))) }
		a, b := branch(), branch()
		require.False(t, a.AsThmCert().Derivation() == b.AsThmCert().Derivation())
		shared := core.EqTrans(a, a)
		split := core.EqTrans(a, b)
		data := encode(t, shared, a, shared)
		require.Equal(t, data, encode(t, split, branch(), core.EqTrans(branch(), branch())))
		p := packet(data[len(Magic):])
		require.Equal(t, "stable", p.name())
		p.get()                      // term and type count
		require.Equal(t, 3, p.get()) // Refl, EqSym, EqTrans
		// All of these roots prove the same sequent, by distinct instructions.
		require.NotEqual(t, encode(t, shared), encode(t, a))
		require.NotEqual(t, encode(t, core.EqTrans(a, shared)), encode(t, core.EqTrans(shared, a)))
	})
	t.Run("term substitutions", func(t *testing.T) {
		ty := core.TypeBool()
		x, y := core.Var("x", ty), core.Var("y", ty)
		f := core.Var("x", core.MakeFun(ty, ty))
		g := core.Var("g", f.Type())
		p := core.Refl(core.Apply(f, core.Eq(x, y)))
		a := core.MakeTermSubst(x, core.Var("a", ty))
		b := core.MakeTermSubst(y, core.Var("b", ty))
		c := core.MakeTermSubst(f, g)
		first := core.PropTermInst(p, c, b, a)
		require.Equal(t, encode(t, first), encode(t, core.PropTermInst(p, a, c, b)))
		_, _, _, arg := first.AsThmCert().Derivation().Inspect()
		require.Equal(t, []core.TermSubst{c, b, a}, arg)
		// Repeated bindings are read in order. Both lists must replay as given.
		d := core.MakeTermSubst(x, y)
		require.NotEqual(t, encode(t, core.PropTermInst(p, b, a, d)), encode(t, core.PropTermInst(p, b, d, a)))
	})
	t.Run("type substitutions", func(t *testing.T) {
		x, y := core.MakeVarType("X"), core.MakeVarType("Y")
		ty := core.TypeBool()
		p := core.Refl(core.Var("h", core.MakeFun(x, y)))
		a := core.MakeTypeSubst(x, ty)
		b := core.MakeTypeSubst(y, core.MakeFun(ty, ty))
		c := core.MakeTypeSubst(x, y)
		require.Equal(t, encode(t, core.PropTypeInst(p, b, a)), encode(t, core.PropTypeInst(p, a, b)))
		require.NotEqual(t, encode(t, core.PropTypeInst(p, b, a, c)), encode(t, core.PropTypeInst(p, b, c, a)))
	})
}
