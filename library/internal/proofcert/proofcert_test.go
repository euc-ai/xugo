package proofcert

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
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
	resolve := func(p core.Prop, door core.AssumptionDoor) core.ThmCert {
		if door == core.AxiomDoor {
			return ax
		}
		return trusted
	}
	data := Encode("example", roots, resolve)
	got, err := Replay(data, "example", resolve)
	require.NoError(t, err)
	require.NoError(t, Compare(roots, got))
	require.Error(t, Compare(roots, got[:len(got)-1]))
	require.Error(t, Compare([]core.ThmCert{ax}, []core.ThmCert{trusted}))
	require.Panics(t, func() { Encode("test", []core.ThmCert{core.TestThm(x)}, nil) })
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

// program assembles a file by hand: the names, then the instructions.
func program(member string, names []string, body ...int) packet {
	p := packet(Magic)
	p.str(member)
	p.put(len(names))
	for _, n := range names {
		p.str(n)
	}
	for _, b := range body {
		p = append(p, byte(b))
	}
	return p
}

func rule(r core.InferenceRule) int { return opRule + int(r) }

// A program may write one instruction twice where the encoder would
// keep its result. Both theorems must be usable.
func TestReplayRepeatedInstructions(t *testing.T) {
	p := program("repeated", []string{"A", "x"},
		opVarType, 0, opVar, 1, rule(core.RuleRefl),
		opVarType, 0, opVar, 1, rule(core.RuleRefl),
		rule(core.RuleEqTrans), opEnd)
	got, err := Replay(p, "repeated", nil)
	require.NoError(t, err)
	want := core.Refl(core.Var("x", core.MakeVarType("A")))
	require.NoError(t, Compare([]core.ThmCert{want}, got))
}

func TestRejectBadInstructions(t *testing.T) {
	for _, name := range []string{"%", "%0", "%-1", "%01", "%+1", "%abc", "%99999999999999999999999"} {
		p := program("bad", []string{"A", name}, opVarType, 0, opVar, 1, rule(core.RuleRefl), opEnd)
		got, err := Replay(p, "bad", nil)
		require.ErrorContains(t, err, "invalid de Bruijn variable name")
		require.Nil(t, got)
	}

	x := []int{opVarType, 0, opVar, 1}
	refl := append(slices.Clone(x), rule(core.RuleRefl))
	with := func(head []int, tail ...int) []int { return append(slices.Clone(head), tail...) }
	for wanted, body := range map[string][]int{
		"missing end":               with(refl),
		"missing theorem":           {opEnd},
		"unused type or term":       with(refl, opVarType, 0, opEnd),
		"trailing bytes":            with(refl, opEnd, opEnd),
		"unknown instruction":       {keep},
		"unknown table entry":       {opTable},
		"unknown kept type or term": with(x, opKeptNode, 0),
		"unknown kept theorem":      with(refl, opKeptThm, 0),
		"missing premise":           {rule(core.RuleEqSym)},
		"missing type or term":      {opApply},
		"missing type argument":     {opType, 0, 1},
		"missing binding":           with(refl, rule(core.RuleTermInst), 1),
		"invalid integer":           {opType, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 127},
		"index out of range":        {opVarType, 2},
		"interface conversion":      with(x, opVarType, 0, opApply),
	} {
		_, err := Replay(program("bad", []string{"A", "x"}, body...), "bad", nil)
		require.ErrorContains(t, err, wanted)
	}
}

// With more shared terms than the table holds, the rest are kept and
// named by distance.
func TestKeptBeyondTable(t *testing.T) {
	if !recordingProcess(t) {
		return
	}
	ty := core.TypeBool()
	var roots []core.ThmCert
	for i := range 2 * tableSize {
		// Every variable is in two theorems, the early ones in three.
		v := core.Var("v"+strconv.Itoa(i), ty)
		roots = append(roots, core.Assume(v), core.Refl(v))
		if i < tableSize {
			roots = append(roots, core.Refl(core.Eq(v, v)))
		}
	}
	data := Encode("kept", roots, nil)
	m := machine{in: packet(data)}
	require.NoError(t, m.start("kept"))
	m.run()
	require.Len(t, m.table, tableSize)
	require.NotEmpty(t, m.keptNodes)
	got, err := Replay(data, "kept", nil)
	require.NoError(t, err)
	require.NoError(t, Compare(roots, got))
	require.Equal(t, data, Encode("kept", got, nil))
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
		data := Encode("stable", roots, nil)
		got, err := Replay(data, "stable", nil)
		require.NoError(t, err)
		require.NoError(t, Compare(roots, got))
		require.Equal(t, data, Encode("stable", got, nil))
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
		p := core.Var("p", core.TypeBool())
		branch := func() core.Prop { return core.Deduct(core.Assume(p), core.Assume(p)) }
		a, b := branch(), branch()
		require.False(t, a.AsThmCert().Derivation() == b.AsThmCert().Derivation())
		assumed := core.Assume(p)
		data := encode(t, a, a, assumed)
		require.Equal(t, data, encode(t, a, b, core.Assume(p)))
		// Assume and Deduct are written once each: the second premise
		// and the later roots name what was kept.
		require.Equal(t, []byte(program("stable", []string{"bool", "p"},
			opType, 0, 0, opVar, 1, keep+rule(core.RuleAssume),
			opKeptThm, 0, keep+rule(core.RuleDeduct),
			opKeptThm, 0, opKeptThm, 1, opEnd)), data)
		require.NotEqual(t, data, encode(t, a, assumed, a))
	})
	t.Run("one step for a theorem", func(t *testing.T) {
		x := core.Var("x", core.TypeBool())
		refl := core.Refl(x)
		// Three derivations of ⊢ x = x, and a transitivity that returns
		// its premise.
		again := core.EqSym(refl)
		round := core.EqTrans(again, refl)
		data := encode(t, round, again, refl)
		require.Equal(t, data, encode(t, refl, refl, refl))
		require.Equal(t, []byte(program("stable", []string{"bool", "x"},
			opType, 0, 0, opVar, 1, keep+rule(core.RuleRefl),
			opKeptThm, 0, opKeptThm, 0, opEnd)), data)
		// What only a later derivation used is not written. The first
		// derivation of a theorem stays, whatever its length.
		y := core.Var("y", core.TypeBool())
		detour := core.PropTermInst(core.Refl(y), core.MakeTermSubst(y, x))
		require.Equal(t, encode(t, refl, refl), encode(t, refl, detour))
		require.Equal(t, encode(t, refl, refl, core.Refl(y)), encode(t, refl, detour, core.Refl(y)))
		require.NotEqual(t, encode(t, refl, refl), encode(t, detour, refl))
		// The same statement from another assumption is another theorem.
		p := core.Assume(core.Eq(x, x))
		require.NotEqual(t, encode(t, refl, refl), encode(t, refl, p))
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
