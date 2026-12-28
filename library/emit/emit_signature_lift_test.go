package emit

import (
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/types/known/emptypb"
)

// TestLift_ParameterDoesNotRegisterANameAtTwoTypes: a binder whose name
// the symbol table holds at two types leaves the name unregistered, so
// no two ctx.Var lines declare it.
func TestLift_ParameterDoesNotRegisterANameAtTwoTypes(t *testing.T) {
	first := ext.Var("P", core.TypeBool()).Core().(core.VarTerm)
	other := ext.Var("P", core.MakeFun(core.TypeBool(), core.TypeBool())).Core().(core.VarTerm)
	e := &_Emitter{
		varDecl:   map[string]core.VarTerm{"P_1": first, "P_2": other},
		goUsedVar: map[string]bool{"P_1": true, "P_2": true},
		goalFrees: map[_VarKey]bool{
			{first.Name(), first.Type().Key()}: true,
			{other.Name(), other.Type().Key()}: true,
		},
	}
	e.computeRegisterableVarNames()
	skolem := ext.Var("P_0", first.Type()).Core().(core.VarTerm)
	e.bindSurface(boundSkolem{binder: "P", skolem: skolem})
	require.False(t, e.registersVar("P_1"))
	require.False(t, e.registersVar("P_2"))
	require.True(t, e.boundVars["P"])
}

// TestLift_ABinderNameReadsAsItsAliasWhereItRegistersNothing: where no
// ctx.Var registers a binder's name — the member holds it at two types
// — a term the closure's Argument reads still spells the Skolem under
// the binder's name, at the Skolem's type: the Argument's alias reads
// it. A variable of that name the renaming did not spell is no alias,
// and keeps its Go expression.
func TestLift_ABinderNameReadsAsItsAliasWhereItRegistersNothing(t *testing.T) {
	first := ext.Var("P", core.TypeBool()).Core().(core.VarTerm)
	other := ext.Var("P", core.MakeFun(core.TypeBool(), core.TypeBool())).Core().(core.VarTerm)
	skolem := ext.Var("P_0", first.Type()).Core().(core.VarTerm)
	e := &_Emitter{
		varDecl:   map[string]core.VarTerm{"P_0": skolem, "P_1": first, "P_2": other},
		goalFrees: map[_VarKey]bool{{first.Name(), first.Type().Key()}: true, {other.Name(), other.Type().Key()}: true},
	}
	e.computeRegisterableVarNames()
	sk := boundSkolem{binder: "P", skolem: skolem}
	e.bindSurface(sk)
	e.surfaceSkolems = []boundSkolem{sk}

	text, _, ok := e.witnessText(ext.Not(skolem).Core())
	require.True(t, ok)
	assert.Equal(t, "¬P", text)
	_, _, ok = e.witnessText(ext.Not(first).Core())
	assert.False(t, ok, "P at bool is the alias's at the Argument; the variable P_1 is not")
}

// TestLift_AParameterNameAVariableHoldsMovesTheVariable: the symbol
// walk registers every variable a member's payloads hold — a λ-binder
// of a cited statement among them — and allocates the Go identifier
// `c` to whichever variable named c it meets first. A statement
// binding `c` as its bundle lifts all the same: the parameter is
// named c, and the variable that held the identifier takes another
// (determinant.MultilinearColumnExpansion, whose ring c met a cited
// lemma's set c, rendered with its strips as steps until it did).
func TestLift_AParameterNameAVariableHoldsMovesTheVariable(t *testing.T) {
	ring := ext.MakeType("ring_ops", core.MakeVarType("A"))
	set := core.MakeFun(core.MakeVarType("A"), core.TypeBool())
	binder := ext.Var("c", ring).Core().(core.VarTerm)
	other := ext.Var("c", set).Core().(core.VarTerm)
	skolem := ext.Var("c_0", ring).Core().(core.VarTerm)
	e := &_Emitter{
		varIdent: map[_VarKey]string{
			{other.Name(), other.Type().Key()}:   "c",
			{binder.Name(), binder.Type().Key()}: "c_2",
			{skolem.Name(), skolem.Type().Key()}: "c_0",
		},
		varDecl:   map[string]core.VarTerm{"c": other, "c_2": binder, "c_0": skolem},
		goUsedVar: map[string]bool{"c": true},
	}
	root, rest := &msNode{step: &proof.StepProto{}}, &msNode{step: &proof.StepProto{}}
	slots := []liftSlot{{forall: true, binder: "c", typ: ring, skolem: skolem}}

	b := e.liftSlots(root, slots, rest, e.declSet())
	require.True(t, b.bound(), "the binder lifts although a variable holds its name")
	require.Equal(t, rest, b.rest)
	assert.Equal(t, ", c Term", b.signature())

	e.installBinding(b)
	assert.Equal(t, "c", e.varIdent[_VarKey{skolem.Name(), skolem.Type().Key()}], "the Skolem is the parameter")
	moved := e.varIdent[_VarKey{other.Name(), other.Type().Key()}]
	assert.NotEqual(t, "c", moved, "the variable that held the name moved aside")
	assert.True(t, any(other) == any(e.varDecl[moved]))
	assert.True(t, e.goUsedVar[moved], "the declaration under the fresh name still has its use")
	assert.NotContains(t, e.goUsedVar, "c", "the parameter does not inherit the old declaration use")
	_, declared := e.varDecl["c"]
	assert.False(t, declared, "no declaration binds the parameter's name")

	// A name a constant's identifier holds is no variable's to move:
	// the lift declines, and the tree renders from its root.
	e = &_Emitter{
		constIdent: map[_ConstKey]string{{core.TermName("c"), ring.Key()}: "c"},
		varIdent:   map[_VarKey]string{{skolem.Name(), skolem.Type().Key()}: "c_0"},
		varDecl:    map[string]core.VarTerm{"c_0": skolem},
	}
	b = e.liftSlots(root, slots, rest, e.declSet())
	assert.False(t, b.bound())
	assert.Equal(t, root, b.rest)
}

// TestLift_AFactHandleIsNoBindersName: a statement that binds `h` and
// then assumes a premise lifts both — the term parameter keeps the
// binder's name, and the Fact parameter takes the first of h, h2, …
// that no parameter holds. `func(a *Argument, h, x Term, h Fact)` binds
// one Go name twice.
func TestLift_AFactHandleIsNoBindersName(t *testing.T) {
	fun := core.MakeFun(dsl.NumType, dsl.NumType)
	h := ext.Var("h_0", fun).Core().(core.VarTerm)
	x := ext.Var("x_0", dsl.NumType).Core().(core.VarTerm)
	ante := ext.Var("p", core.TypeBool()).Core()
	e := &_Emitter{varIdent: map[_VarKey]string{}, varDecl: map[string]core.VarTerm{}}
	root, rest := &msNode{step: &proof.StepProto{}}, &msNode{step: &proof.StepProto{}}
	slots := []liftSlot{
		{forall: true, binder: "h", typ: fun, skolem: h},
		{forall: true, binder: "x", typ: dsl.NumType, skolem: x},
		{ante: ante},
		{ante: ante},
	}
	b := e.liftSlots(root, slots, rest, e.declSet())
	require.True(t, b.bound())
	assert.Equal(t, ", h *Arrow[Nat, Nat], x *Expr[Nat], h2, h3 Fact", b.signature())
}

// TestLift_EndsBeforeFactsTheBoundaryBindsOtherwise: the boundary reads
// an antecedent as its conjuncts, and fact parameters standing together
// take one each, so two Facts for `p ∧ q ⇒ r ∧ s ⇒ …` are refused there.
// The lift binds the slots before such a run, and the body renders from
// the run's first strip; with nothing before it, from the root. A lone
// Fact takes its conjunction whole, Facts of one hypothesis each lift
// together, and a Fact that a later premise over the binders before it
// would join ends the lift before it too.
func TestLift_EndsBeforeFactsTheBoundaryBindsOtherwise(t *testing.T) {
	p := ext.Var("p", core.TypeBool())
	q := ext.Var("q", core.TypeBool())
	r := ext.Var("r", core.TypeBool())
	s := ext.Var("s", core.TypeBool())
	x := ext.Var("x_0", dsl.NumType).Core().(core.VarTerm)
	y := ext.Var("y_0", dsl.NumType).Core().(core.VarTerm)
	R := ext.Var("R", core.MakeFun(dsl.NumType, core.TypeBool()))
	node := func() *msNode { return &msNode{step: &proof.StepProto{}} }
	root, rest := node(), node()
	quant, first, second, third := node(), node(), node(), node()
	fix := func(skolem core.VarTerm, binder string, at *msNode) liftSlot {
		return liftSlot{forall: true, binder: binder, typ: dsl.NumType, skolem: skolem, node: at}
	}
	assume := func(ante *ext.TermWrapper, at *msNode) liftSlot { return liftSlot{ante: ante.Core(), node: at} }
	e := &_Emitter{varIdent: map[_VarKey]string{}, varDecl: map[string]core.VarTerm{}}

	for _, tc := range []struct {
		name      string
		slots     []liftSlot
		signature string
		rest      *msNode
	}{
		{"two conjunctions", []liftSlot{fix(x, "x", quant), assume(p.And(q), first), assume(r.And(s), second)}, ", x *Expr[Nat]", first},
		{"a conjunction second", []liftSlot{fix(x, "x", quant), assume(p, first), assume(r.And(s), second)}, ", x *Expr[Nat]", first},
		{"a conjunction first", []liftSlot{fix(x, "x", quant), assume(p.And(q), first), assume(s, second)}, ", x *Expr[Nat]", first},
		{"nothing before the run", []liftSlot{assume(p.And(q), first), assume(r.And(s), second)}, "", root},
		{"a lone conjunction", []liftSlot{fix(x, "x", quant), assume(p.And(q), first)}, ", x *Expr[Nat], h Fact", rest},
		{"one hypothesis each", []liftSlot{fix(x, "x", quant), assume(p, first), assume(s, second)}, ", x *Expr[Nat], h, h2 Fact", rest},
		{"a later premise over x", []liftSlot{fix(x, "x", quant), assume(p, first), fix(y, "y", second), assume(R.Apply(x), third)}, ", x *Expr[Nat]", first},
		{"a later premise over y", []liftSlot{fix(x, "x", quant), assume(p, first), fix(y, "y", second), assume(R.Apply(y), third)}, ", x *Expr[Nat], h Fact, y *Expr[Nat], h2 Fact", rest},
	} {
		binding := e.liftSlots(root, tc.slots, rest, e.declSet())
		assert.Equal(t, tc.signature, binding.signature(), tc.name)
		assert.Equal(t, tc.signature != "", binding.bound(), tc.name)
		assert.Same(t, tc.rest, binding.rest, tc.name)
	}
}

// TestEmit_ConjunctivePremisesLiftTheirBinders: a session that strips
// `∀p q r s. p ∧ q ⇒ r ∧ s ⇒ q ∧ t` binds the binders on the boundary
// and keeps its two assumptions as steps — the boundary would split
// each conjunction between two Fact parameters — rather than rendering
// every strip as a step.
func TestEmit_ConjunctivePremisesLiftTheirBinders(t *testing.T) {
	env := makeTestEnv(t)
	b := core.TypeBool()
	p, q, r, s := ext.Var("p", b), ext.Var("q", b), ext.Var("r", b), ext.Var("s", b)
	p0, q0, r0, s0 := ext.Var("p_0", b), ext.Var("q_0", b), ext.Var("r_0", b), ext.Var("s_0", b)
	// t is a proposition the statement leaves free, which keeps it from
	// normalizing to ⊤.
	t0 := ext.Var("t", b)
	root := prop.MakeProp(ext.ForAll(p, q, r, s)(p.And(q).Imply(r.And(s).Imply(q.And(t0)))).Core())
	stripped := prop.MakeProp(p0.And(q0).Imply(r0.And(s0).Imply(q0.And(t0))).Core())
	once := prop.MakeProp(r0.And(s0).Imply(q0.And(t0)).Core(), p0.And(q0).Core())
	twice := prop.MakeProp(q0.And(t0).Core(), p0.And(q0).Core(), r0.And(s0).Core())
	pb := ext.NewPoolBuilder()
	step := func(goal, child core.Prop, ministep *proof.StepProto) *proof.StepProto {
		ministep.Goal = pb.PropRef(goal)
		ministep.SubGoals = []*ext.HolPropProto{pb.PropRef(child)}
		return ministep
	}
	record := detailed(pb,
		step(root, stripped, &proof.StepProto{Step: &proof.StepProto_StripQuant{}}),
		step(stripped, once, &proof.StepProto{Step: &proof.StepProto_StripImp{}}),
		step(once, twice, &proof.StepProto{Step: &proof.StepProto_StripImp{}}),
		&proof.StepProto{Goal: pb.PropRef(twice), Step: &proof.StepProto_TrivialSimplify{}},
	)
	src := emitMember(t, env, EmitOptions{FuncName: "Build_ConjunctivePremises"}, record).Source
	assert.Contains(t, src, "func(a *Argument, p, q, r, s ", "--- source: ---\n%s", src)
	assert.Equal(t, 2, strings.Count(src, "StripImp()"), "--- source: ---\n%s", src)
	assert.NotContains(t, src, "StripQuant()", "--- source: ---\n%s", src)
}

// TestBinderComment_TheSuggestedSignatureIsGo: the signature a comment
// suggests above a closure the lift bound nothing for is one a landing
// can paste. A Fact parameter takes no binder's name, the receiver
// steps aside for a binder named a, a subscripted binder is spelled as
// a lifted signature spells it, and the signature stops before a
// binder Go cannot take beside the ones before it.
func TestBinderComment_TheSuggestedSignatureIsGo(t *testing.T) {
	e := &_Emitter{}
	for _, c := range []struct {
		slots []string
		want  string
	}{
		{[]string{"x"}, "func(a *Argument, x Term)"},
		{[]string{"h", "x", ""}, "func(a *Argument, h, x Term, h2 Fact)"},
		{[]string{"h", "a", "u", "v", ""}, "func(arg *Argument, h, a, u, v Term, h2 Fact)"},
		{[]string{"h", "h2", "", ""}, "func(a *Argument, h, h2 Term, h3, h4 Fact)"},
		{[]string{"x₁", "c'", ""}, "func(a *Argument, x1, cPrime Term, h Fact)"},
		{[]string{"x", "", "x", ""}, "func(a *Argument, x Term, h Fact)"},
		{[]string{"x", "func", "y"}, "func(a *Argument, x Term)"},
	} {
		got, ok := e.familyBinderSignature(c.slots)
		require.True(t, ok, "%v", c.slots)
		assert.Equal(t, c.want, got, "%v", c.slots)
	}
	_, ok := e.familyBinderSignature([]string{"type", "x"})
	assert.False(t, ok, "a signature that would bind nothing is no suggestion")
}

// TestLift_ASkolemAnotherSectionMintsKeepsBothSignatures: a lemma
// strips `∀x`, and the theorem strips `∀a` and, under a split, a `∀x`
// of its own, which mints the variable the lemma's strip minted. That
// variable is the lemma's parameter inside the lemma and a variable of
// the script in the theorem; each section's opening strip is still its
// closure's parameter, and the theorem's inner strip the one
// `StripQuant()` left.
func TestLift_ASkolemAnotherSectionMintsKeepsBothSignatures(t *testing.T) {
	env := makeTestEnv(t)
	num := dsl.NumType
	x, a := ext.Var("x", num), ext.Var("a", num)
	x0, a0 := ext.Var("x_0", num), ext.Var("a_0", num)
	strip := func() *proof.StepProto_StripQuant {
		return &proof.StepProto_StripQuant{StripQuant: &proof.StripQuantProto{}}
	}
	closed := func(pb *ext.PoolBuilder, goal core.Prop) *proof.StepProto {
		return &proof.StepProto{Goal: pb.PropRef(goal), Step: &proof.StepProto_TrivialSimplify{}}
	}

	// R is a predicate the statements leave free: a fixture's stand-in
	// for a constant, which keeps them from normalizing to ⊤.
	R := ext.Var("R", core.MakeFun(num, core.TypeBool()))
	lemmaGoal := prop.MakeProp(ext.ForAll(x)(R.Apply(x).Core()).Core())
	lemmaBody := prop.MakeProp(R.Apply(x0).Core())
	pb := ext.NewPoolBuilder()
	lemma := detailed(pb,
		&proof.StepProto{Goal: pb.PropRef(lemmaGoal), SubGoals: []*ext.HolPropProto{pb.PropRef(lemmaBody)}, Step: strip()},
		closed(pb, lemmaBody),
	)

	cited := ext.ForAll(x)(R.Apply(x).Core())
	inner := ext.ForAll(x)(R.Apply(x).And(R.Apply(a0)).Core())
	goal := prop.MakeProp(ext.ForAll(a)(ext.WrapTerm(cited.Core()).And(ext.ForAll(x)(R.Apply(x).And(R.Apply(a)).Core())).Core()).Core())
	opened := prop.MakeProp(ext.WrapTerm(cited.Core()).And(inner).Core())
	left, right := prop.MakeProp(cited.Core()), prop.MakeProp(inner.Core())
	stripped := prop.MakeProp(R.Apply(x0).And(R.Apply(a0)).Core())
	pb = ext.NewPoolBuilder()
	theorem := detailed(pb,
		&proof.StepProto{Goal: pb.PropRef(goal), SubGoals: []*ext.HolPropProto{pb.PropRef(opened)}, Step: strip()},
		&proof.StepProto{
			Goal:     pb.PropRef(opened),
			SubGoals: []*ext.HolPropProto{pb.PropRef(left), pb.PropRef(right)},
			Step:     &proof.StepProto_SplitConj{SplitConj: &emptypb.Empty{}},
		},
		&proof.StepProto{Goal: pb.PropRef(left), Step: &proof.StepProto_KnownThm{
			KnownThm: &proof.KnownThmProto{StrongerGoal: pb.PropRef(lemmaGoal)}}},
		&proof.StepProto{Goal: pb.PropRef(right), SubGoals: []*ext.HolPropProto{pb.PropRef(stripped)}, Step: strip()},
		closed(pb, stripped),
	)

	src := emitMember(t, env, EmitOptions{Family: "nat_num/nat_order", FuncName: "Build_InnerSkolem"}, lemma, theorem).Source
	for _, want := range []string{
		"func(a *Argument, x *Expr[Nat]) {",
		"func(arg *Argument, a *Expr[Nat]) {",
	} {
		assert.Contains(t, src, want, "--- source: ---\n%s", src)
	}
	assert.Equal(t, 1, strings.Count(src, "StripQuant()"), "the theorem's inner strip alone is a step\n--- source: ---\n%s", src)
	assert.NotContains(t, src, "can bind them with", "--- source: ---\n%s", src)
}

func TestEmit_BoundAntecedentDoesNotOutliveClearedHypothesis(t *testing.T) {
	env := makeTestEnv(t)
	p := ext.Var("p", core.TypeBool())
	p0 := ext.Var("p_0", core.TypeBool())
	q := ext.Var("q", core.TypeBool())
	q0 := ext.Var("q_0", core.TypeBool())
	again := p0.Imply(q0)
	root := prop.MakeProp(ext.ForAll(p, q)(p.Imply(q.And(p.Imply(q)))).Core())
	stripped := prop.MakeProp(p0.Imply(q0.And(again)).Core())
	conjunction := prop.MakeProp(q0.And(again).Core(), p0.Core())
	wrapper := prop.MakeProp(again.Core(), p0.Core())
	dropped := prop.MakeProp(again.Core())
	held := prop.MakeProp(q0.Core(), p0.Core())
	pb := ext.NewPoolBuilder()
	step := func(goal, child core.Prop, ministep *proof.StepProto) *proof.StepProto {
		ministep.Goal = pb.PropRef(goal)
		ministep.SubGoals = []*ext.HolPropProto{pb.PropRef(child)}
		return ministep
	}
	premise := &proof.ByPremiseProto{Install: pb.PropRef(prop.MakeProp(p0.Core())), Resident: true}
	record := detailed(pb,
		step(root, stripped, &proof.StepProto{Step: &proof.StepProto_StripQuant{}}),
		step(stripped, conjunction, &proof.StepProto{Step: &proof.StepProto_StripImp{}}),
		&proof.StepProto{
			Goal:     pb.PropRef(conjunction),
			SubGoals: []*ext.HolPropProto{pb.PropRef(held), pb.PropRef(wrapper)},
			Step:     &proof.StepProto_SplitConj{SplitConj: &emptypb.Empty{}},
		},
		byStep(pb.PropRef(held), premise),
		step(wrapper, dropped, &proof.StepProto{
			Step: &proof.StepProto_ClearHyps{ClearHyps: &proof.ClearHypsProto{HypIndices: []int32{0}}},
		}),
		step(dropped, held, &proof.StepProto{Step: &proof.StepProto_StripImp{}}),
		byStep(pb.PropRef(held), premise),
	)
	src := emitMember(t, env, EmitOptions{FuncName: "Build_BoundHypothesisScope"}, record).Source
	require.Equal(t, 1, strings.Count(src, "By(h)"), src)
	require.Contains(t, src, "By(ResidentHyp(", src)
}
