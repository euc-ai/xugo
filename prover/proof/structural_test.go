package proof

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// structuralTestEnv: a judgment `stOn(J, t)` over a term algebra with a
// pair, a unit and a wrapper that is polymorphic in what it wraps.
type structuralTestEnv struct {
	on, fin, pair, unit *ext.TermWrapper
	wrapA, wrapInd      *ext.TermWrapper
	holdsA, boxA, bind  *ext.TermWrapper
	boxInd              *ext.TermWrapper
	J, t, u, x          *ext.TermWrapper
}

func makeStructuralTestEnv() *structuralTestEnv {
	env := makeStepTestEnv()
	ctx := NewScript(env)
	judge := MakeFun(TypeInd, MakeFun(TypeInd, TypeBool))
	binary := MakeFun(TypeInd, MakeFun(TypeInd, TypeInd))
	wrapA := MakeFun(core.TypeA(), TypeInd)
	wrapInd := MakeFun(TypeInd, TypeInd)
	holdsA := MakeFun(TypeInd, MakeFun(core.TypeA(), TypeBool))
	boxA := MakeFun(core.TypeA(), core.TypeA())
	for name, typ := range map[core.TermName]core.HolType{
		"stHolds": holdsA, "stBox": boxA, "stBind": MakeFun(wrapInd, TypeInd),
		"stOn": judge, "stFin": MakeFun(TypeInd, TypeBool), "stPair": binary, "stUnit": TypeInd, "stWrap": wrapA,
	} {
		env.ProofService.LoadOrStoreConstMeta(core.MakeConstMeta(name, typ))
	}
	return &structuralTestEnv{
		on: ctx.Const("stOn", judge), fin: ctx.Const("stFin", MakeFun(TypeInd, TypeBool)),
		pair: ctx.Const("stPair", binary), unit: ctx.Const("stUnit", TypeInd),
		wrapA: ctx.Const("stWrap", wrapA), wrapInd: ctx.Const("stWrap", wrapInd),
		holdsA: ctx.Const("stHolds", holdsA), boxA: ctx.Const("stBox", boxA), boxInd: ctx.Const("stBox", wrapInd),
		bind: ctx.Const("stBind", MakeFun(wrapInd, TypeInd)),
		J:    ext.WrapTerm(Var("J", TypeInd)), t: ext.WrapTerm(Var("t", TypeInd)),
		u: ext.WrapTerm(Var("u", TypeInd)), x: ext.WrapTerm(Var("x", core.TypeA())),
	}
}

func (e *structuralTestEnv) forall(vs ...*ext.TermWrapper) func(*ext.TermWrapper) core.Term {
	vars := make([]core.Term, len(vs))
	for i, v := range vs {
		vars[i] = v.Core()
	}
	return func(body *ext.TermWrapper) core.Term { return ext.ForAll(vars...)(body).Core() }
}

func (e *structuralTestEnv) pairLaw() core.Term {
	return e.forall(e.J, e.t, e.u)(e.on.Apply(e.J, e.t).And(e.on.Apply(e.J, e.u)).Imply(e.on.Apply(e.J, e.pair.Apply(e.t, e.u))))
}

func (e *structuralTestEnv) unitLaw() core.Term {
	return e.forall(e.J)(e.fin.Apply(e.J).Imply(e.on.Apply(e.J, e.unit)))
}

func TestStructuralRuleReading(t *testing.T) {
	e := makeStructuralTestEnv()
	rule, err := readStructuralRule("st.PairOn", e.pairLaw())
	require.NoError(t, err)
	require.Len(t, rule.binders, 3)
	require.Equal(t, "stOn", rule.concl.pred)
	require.Len(t, rule.obligations, 2)
	require.False(t, rule.transport)

	// A side condition with another predicate is no obligation on a part.
	rule, err = readStructuralRule("st.UnitOn", e.unitLaw())
	require.NoError(t, err)
	require.Empty(t, rule.obligations)

	// A binder only an antecedent has as an argument is anchored there.
	rule, err = readStructuralRule("st.Anchored", e.forall(e.J, e.t, e.u)(e.on.Apply(e.J, e.u).Imply(e.on.Apply(e.J, e.pair.Apply(e.t, e.t)))))
	require.NoError(t, err)
	require.Equal(t, []bool{false, false, true}, rule.anchored)
	require.Len(t, rule.obligations, 1)

	// A conclusion that judges a variable carries the judgment along its antecedents.
	// One that composes its own judgment through one anchored term is a chain,
	// and one that repeats a variable needs no antecedent.
	rule, err = readStructuralRule("st.Trans", e.forall(e.J, e.t, e.u)(e.on.Apply(e.J, e.t).And(e.on.Apply(e.t, e.u)).Imply(e.on.Apply(e.J, e.u))))
	require.NoError(t, err)
	require.True(t, rule.transport)
	require.Len(t, rule.obligations, 2)
	require.Equal(t, &chainShape{from: 0, to: 1, last: 2, mid: 1}, rule.chain)
	rule, err = readStructuralRule("st.Refl", e.forall(e.t)(e.fin.Apply(e.t).Imply(e.on.Apply(e.t, e.t))))
	require.NoError(t, err)
	require.True(t, rule.transport)
	require.Empty(t, rule.obligations)

	for _, tc := range []struct {
		name, fault string
		stated      core.Term
	}{
		{"a variable no antecedent has as an argument", "does not determine",
			e.forall(e.J, e.t, e.u)(e.fin.Apply(e.pair.Apply(e.u, e.u)).Imply(e.on.Apply(e.J, e.pair.Apply(e.t, e.t))))},
		{"a variable judged from nothing", "judges no constructed term",
			e.forall(e.J, e.t)(e.fin.Apply(e.J).Imply(e.on.Apply(e.J, e.t)))},
		{"a premise about a larger term", "not about a part",
			e.forall(e.J, e.t)(e.on.Apply(e.J, e.pair.Apply(e.t, e.t)).Imply(e.on.Apply(e.J, e.pair.Apply(e.t, e.unit))))},
		{"a premise that repeats the conclusion", "repeats the conclusion",
			e.forall(e.J, e.t)(e.on.Apply(e.J, e.pair.Apply(e.t, e.t)).Imply(e.on.Apply(e.J, e.pair.Apply(e.t, e.t))))},
		{"a relation between any two terms", "judges no constructed term", e.forall(e.J, e.t)(e.on.Apply(e.J, e.t))},
	} {
		_, err := readStructuralRule("st.Fault", tc.stated)
		require.ErrorContains(t, err, tc.fault, tc.name)
	}
}

func TestStructuralDerivation(t *testing.T) {
	e := makeStructuralTestEnv()
	DeclareStructuralLaw("st.PairOn", e.pairLaw)
	DeclareStructuralLaw("st.UnitOn", e.unitLaw)
	// The wrapper's law is stated at the letter A and read at ind.
	DeclareStructuralLaw("st.WrapOn", func() core.Term {
		return e.forall(e.J, e.x)(e.on.Apply(e.J, e.wrapA.Apply(e.x)))
	})
	require.Panics(t, func() { DeclareStructuralLaw("st.PairOn", e.pairLaw) })

	j := ext.WrapTerm(Var("j", TypeInd))
	a := ext.WrapTerm(Var("a", TypeInd))
	b := ext.WrapTerm(Var("b", TypeInd))
	atom := func(term *ext.TermWrapper) structAtom {
		return structAtom{"stOn", []core.Term{j.Core(), term.Core()}}
	}
	derive := func(goal *ext.TermWrapper, listed ...*ext.TermWrapper) ([]InferredLaw, error) {
		var facts []core.Term
		for _, l := range listed {
			facts = append(facts, e.on.Apply(j, l).Core())
		}
		d := newTestDeriver(facts...)
		err := d.derive(atom(goal))
		return d.laws, err
	}

	// Parts first, each node once, witnesses in the stated order.
	inner := e.pair.Apply(a, e.unit)
	laws, err := derive(e.pair.Apply(inner, e.pair.Apply(inner, e.wrapInd.Apply(a))), a)
	require.NoError(t, err)
	var names []string
	for _, law := range laws {
		names = append(names, law.Name)
	}
	require.Equal(t, []string{"st.UnitOn", "st.PairOn", "st.WrapOn", "st.PairOn", "st.PairOn"}, names)
	require.True(t, sameByTerms(laws[1].Witnesses, []core.Term{j.Core(), a.Core(), e.unit.Core()}))
	require.True(t, sameByTerms(laws[2].Witnesses, []core.Term{j.Core(), a.Core()}))

	// A law stated at the letter A is read at ind, its premise too.
	DeclareStructuralLaw("st.BoxHolds", func() core.Term {
		return e.forall(e.J, e.x)(e.holdsA.Apply(e.J, e.x).Imply(e.holdsA.Apply(e.J, e.boxA.Apply(e.x))))
	})
	d := newTestDeriver()
	d.listed[structAtom{"stHolds", []core.Term{j.Core(), a.Core()}}.key()] = true
	require.NoError(t, d.derive(structAtom{"stHolds", []core.Term{j.Core(), e.boxInd.Apply(e.boxInd.Apply(a)).Core()}}))
	require.Len(t, d.laws, 2)
	require.True(t, sameByTerms(d.laws[1].Witnesses, []core.Term{j.Core(), e.boxInd.Apply(a).Core()}))

	// A λ in the conclusion matches by its body, under any bound name,
	// and binds no rule variable to a term that holds the goal's bound one.
	k, l := ext.WrapTerm(Var("k", TypeInd)), ext.WrapTerm(Var("l", TypeInd))
	lam := func(v, body *ext.TermWrapper) *ext.TermWrapper {
		return ext.WrapTerm(core.Abs(mustVar(v), body.Core()))
	}
	DeclareStructuralLaw("st.BindOn", func() core.Term {
		return e.forall(e.J, e.t)(e.on.Apply(e.J, e.bind.Apply(lam(k, e.pair.Apply(k, e.t)))))
	})
	laws, err = derive(e.bind.Apply(lam(l, e.pair.Apply(l, a))))
	require.NoError(t, err)
	require.Len(t, laws, 1)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{j.Core(), a.Core()}))
	_, err = derive(e.bind.Apply(lam(l, e.pair.Apply(l, l))))
	require.ErrorContains(t, err, "no structural law concludes it")
	_, err = derive(e.bind.Apply(lam(l, e.pair.Apply(a, l))))
	require.ErrorContains(t, err, "no structural law concludes it")

	// A part may stand under a λ of the conclusion when it is a variable of the rule.
	DeclareStructuralLaw("st.UnderOn", func() core.Term {
		return e.forall(e.J, e.t)(e.on.Apply(e.J, e.t).Imply(e.on.Apply(e.J, e.bind.Apply(lam(k, e.pair.Apply(e.t, k))))))
	})
	laws, err = derive(e.bind.Apply(lam(l, e.pair.Apply(e.pair.Apply(a, e.unit), l))), a)
	require.NoError(t, err)
	names = names[:0]
	for _, law := range laws {
		names = append(names, law.Name)
	}
	require.Equal(t, []string{"st.UnitOn", "st.PairOn", "st.UnderOn"}, names)

	// A listed judgment of a compound term is a leaf.
	laws, err = derive(e.pair.Apply(inner, a), inner, a)
	require.NoError(t, err)
	require.Len(t, laws, 1)

	// A part that no rule concludes and no fact lists is named.
	_, err = derive(e.pair.Apply(a, b), a)
	require.ErrorContains(t, err, "stOn(j, b)")
}

func TestStructuralAmbiguity(t *testing.T) {
	e := makeStructuralTestEnv()
	env := makeStepTestEnv()
	ctx := NewScript(env)
	judge := MakeFun(TypeInd, MakeFun(TypeInd, TypeBool))
	env.ProofService.LoadOrStoreConstMeta(core.MakeConstMeta("stTwice", judge))
	twice := ctx.Const("stTwice", judge)
	law := func() core.Term { return e.forall(e.J)(twice.Apply(e.J, e.unit)) }
	DeclareStructuralLaw("st.TwiceA", law)
	DeclareStructuralLaw("st.TwiceB", law)
	j := Var("j", TypeInd)
	_, _, err := structuralStep(structAtom{"stTwice", []core.Term{j, e.unit.Core()}})
	require.ErrorContains(t, err, "st.TwiceA and st.TwiceB")
}

// A judgment saNz(t) whose pair law reads the sites of saOn(J, t) from
// the facts, and a relation saRel(J, t, u) that carries it from t to u.
func TestStructuralAnchors(t *testing.T) {
	e := makeStructuralTestEnv()
	env := makeStepTestEnv()
	ctx := NewScript(env)
	judge := MakeFun(TypeInd, MakeFun(TypeInd, TypeBool))
	holds := MakeFun(TypeInd, TypeBool)
	relates := MakeFun(TypeInd, judge)
	for name, typ := range map[core.TermName]core.HolType{"saOn": judge, "saNz": holds, "saRel": relates} {
		env.ProofService.LoadOrStoreConstMeta(core.MakeConstMeta(name, typ))
	}
	on, nz, rel := ctx.Const("saOn", judge), ctx.Const("saNz", holds), ctx.Const("saRel", relates)
	pairNz := e.forall(e.J, e.t, e.u)(on.Apply(e.J, e.t).And(on.Apply(e.J, e.u)).And(nz.Apply(e.t)).And(nz.Apply(e.u)).
		Imply(nz.Apply(e.pair.Apply(e.t, e.u))))
	carry := e.forall(e.J, e.t, e.u)(rel.Apply(e.J, e.t, e.u).And(nz.Apply(e.t)).Imply(nz.Apply(e.u)))

	// The obligations stand part by part: the sites and the judgment of t, then of u.
	rule, err := readStructuralRule("sa.PairNz", pairNz)
	require.NoError(t, err)
	require.Equal(t, []bool{true, false, false}, rule.anchored)
	var preds []string
	for _, o := range rule.obligations {
		preds = append(preds, o.pred)
	}
	require.Equal(t, []string{"saOn", "saNz", "saOn", "saNz"}, preds)

	DeclareStructuralLaw("sa.PairOn", func() core.Term {
		return e.forall(e.J, e.t, e.u)(on.Apply(e.J, e.t).And(on.Apply(e.J, e.u)).Imply(on.Apply(e.J, e.pair.Apply(e.t, e.u))))
	})
	DeclareStructuralLaw("sa.UnitOn", func() core.Term { return e.forall(e.J)(on.Apply(e.J, e.unit)) })
	DeclareStructuralLaw("sa.PairNz", func() core.Term { return pairNz })
	DeclareStructuralLaw("sa.UnitNz", func() core.Term { return nz.Apply(e.unit).Core() })
	DeclareStructuralLaw("sa.Carry", func() core.Term { return carry })

	j, k := ext.WrapTerm(Var("j", TypeInd)), ext.WrapTerm(Var("k", TypeInd))
	a, b, c := ext.WrapTerm(Var("a", TypeInd)), ext.WrapTerm(Var("b", TypeInd)), ext.WrapTerm(Var("c", TypeInd))
	ab := e.pair.Apply(a, b)
	both := []*ext.TermWrapper{nz.Apply(a), nz.Apply(b)}
	onJ := []*ext.TermWrapper{on.Apply(j, a), on.Apply(j, b)}
	derive := func(goal *ext.TermWrapper, target *ext.TermWrapper, listed ...[]*ext.TermWrapper) ([]string, []InferredLaw, error) {
		var facts []core.Term
		for _, group := range listed {
			for _, l := range group {
				facts = append(facts, l.Core())
			}
		}
		d := newTestDeriver(facts...)
		if target != nil {
			at, _ := asStructAtom(target.Core())
			d.targets = append(d.targets, at)
		}
		at, _ := asStructAtom(goal.Core())
		err := d.derive(at)
		var names []string
		for _, law := range d.laws {
			names = append(names, law.Name)
		}
		return names, d.laws, err
	}

	// The sites come from the listed formats of the parts, and the parts below inherit them.
	names, laws, err := derive(nz.Apply(e.pair.Apply(e.pair.Apply(a, e.unit), b)), nil, both, onJ)
	require.NoError(t, err)
	require.Equal(t, []string{"sa.UnitOn", "sa.PairOn", "sa.UnitNz", "sa.PairNz", "sa.PairNz"}, names)
	require.True(t, sameByTerms(laws[3].Witnesses, []core.Term{j.Core(), a.Core(), e.unit.Core()}))
	require.Empty(t, laws[2].Witnesses)

	// A site set on which one part has no format is no proposal.
	_, laws, err = derive(nz.Apply(ab), nil, both, onJ, []*ext.TermWrapper{on.Apply(k, a)})
	require.NoError(t, err)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{j.Core(), a.Core(), b.Core()}))

	// Two site sets that both fit are refused, unless a format of the whole term chooses:
	// the goal's own conjunct first, then a listed one.
	onK := []*ext.TermWrapper{on.Apply(k, a), on.Apply(k, b)}
	_, _, err = derive(nz.Apply(ab), nil, both, onJ, onK)
	require.ErrorContains(t, err, "sa.PairNz reads J from the listed facts, which give both j and k")
	_, laws, err = derive(nz.Apply(ab), on.Apply(k, ab), both, onJ, onK)
	require.NoError(t, err)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{k.Core(), a.Core(), b.Core()}))
	_, laws, err = derive(nz.Apply(ab), nil, both, onJ, onK, []*ext.TermWrapper{on.Apply(j, ab)})
	require.NoError(t, err)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{j.Core(), a.Core(), b.Core()}))
	_, laws, err = derive(nz.Apply(ab), on.Apply(k, ab), both, onJ, onK, []*ext.TermWrapper{on.Apply(j, ab)})
	require.NoError(t, err)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{k.Core(), a.Core(), b.Core()}))

	// An anchor in an obligation with the conclusion's own predicate is read from the facts
	// about the part, never from the goal's own conjunct.
	DeclareStructuralLaw("sa.Moved", func() core.Term {
		return e.forall(e.J, e.t, e.u)(on.Apply(e.u, e.t).And(rel.Apply(e.u, e.J, e.t)).Imply(on.Apply(e.J, e.wrapInd.Apply(e.t))))
	})
	moved := on.Apply(j, e.wrapInd.Apply(a))
	_, laws, err = derive(moved, moved, []*ext.TermWrapper{rel.Apply(k, j, a), on.Apply(k, a)})
	require.NoError(t, err)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{j.Core(), a.Core(), k.Core()}))
	_, _, err = derive(moved, moved, []*ext.TermWrapper{rel.Apply(k, j, a)})
	require.ErrorContains(t, err, "sa.Moved reads u")

	// With no format listed nothing gives the sites.
	_, _, err = derive(nz.Apply(ab), nil, both)
	require.ErrorContains(t, err, "sa.PairNz reads J from a listed saOn fact")

	// A transport needs its relation and its premise listed, and goes before the constructor's law.
	names, laws, err = derive(nz.Apply(b), nil, []*ext.TermWrapper{rel.Apply(j, a, b), nz.Apply(a)})
	require.NoError(t, err)
	require.Equal(t, []string{"sa.Carry"}, names)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{j.Core(), a.Core(), b.Core()}))
	_, _, err = derive(nz.Apply(b), nil, []*ext.TermWrapper{rel.Apply(j, b, a), nz.Apply(a)})
	require.ErrorContains(t, err, "saNz(b) is not listed")
	_, _, err = derive(nz.Apply(b), nil, []*ext.TermWrapper{rel.Apply(j, e.unit, b)})
	require.ErrorContains(t, err, "saNz(b) is not listed")
	names, _, err = derive(nz.Apply(b), nil, []*ext.TermWrapper{rel.Apply(j, c, b), rel.Apply(k, a, b), nz.Apply(a)})
	require.NoError(t, err)
	require.Equal(t, []string{"sa.Carry"}, names)
	names, _, err = derive(nz.Apply(ab), nil, both, onJ, []*ext.TermWrapper{rel.Apply(k, c, ab), nz.Apply(c)})
	require.NoError(t, err)
	require.Equal(t, []string{"sa.Carry"}, names)

	// The closer takes a conjunction of judgments, and a conjunct fixes the anchors of the others.
	facts := func(listed ...[]*ext.TermWrapper) []core.Term {
		var out []core.Term
		for _, group := range listed {
			for _, l := range group {
				out = append(out, l.Core())
			}
		}
		return out
	}
	laws, err = structureLaws("ByTest", on.Apply(k, ab).And(nz.Apply(ab)).Core(), facts(both, onJ, onK))
	require.NoError(t, err)
	require.Len(t, laws, 2)
	require.Equal(t, "sa.PairOn", laws[0].Name)
	require.True(t, sameByTerms(laws[1].Witnesses, []core.Term{k.Core(), a.Core(), b.Core()}))

	// Under ∀ the law that would name the bound variable is selected uninstantiated,
	// and the obligation about that variable is left to the closer.
	laws, err = structureLaws("ByTest", e.forall(e.u)(on.Apply(j, e.pair.Apply(a, e.u))), facts(onJ))
	require.NoError(t, err)
	require.Len(t, laws, 1)
	require.Equal(t, "sa.PairOn", laws[0].Name)
	require.Empty(t, laws[0].Witnesses)

	// Every conjunct must be a judgment some law concludes, and the goal more than the listed facts.
	mixed := nz.Apply(ab).And(e.fin.Apply(j)).Core()
	_, err = structureLaws("ByTest", mixed, facts(both, onJ))
	require.ErrorContains(t, err, "stFin(j) is not listed and no structural law concludes it")
	_, err = structureLaws("ByTest", nz.Apply(ab).And(ext.WrapTerm(Var("p", TypeBool))).Core(), facts(both, onJ))
	require.ErrorContains(t, err, "p is no predicate applied to arguments")
	_, err = structureLaws("ByTest", nz.Apply(a).Core(), facts(both))
	require.ErrorContains(t, err, "cite them directly")

	// Inside another closer a group derives the conjuncts it can from its own facts and
	// leaves the rest, and a group that derives none says why.
	laws, err = groupStructure("TestLaws", mixed, facts(both, onJ))
	require.NoError(t, err)
	require.Len(t, laws, 1)
	require.Equal(t, "sa.PairNz", laws[0].Name)
	both2 := on.Apply(k, ab).And(nz.Apply(ab)).Core()
	laws, err = groupStructure("TestLaws", both2, facts(onK))
	require.NoError(t, err)
	require.Len(t, laws, 1)
	require.Equal(t, "sa.PairOn", laws[0].Name)
	_, err = groupStructure("TestLaws", e.fin.Apply(j).Core(), facts(both, onJ))
	require.ErrorContains(t, err, "TestLaws: stFin(j) is not listed")
}

func newTestDeriver(facts ...core.Term) *structDeriver {
	return newStructDeriver("ByTest", facts)
}

func mustVar(t *ext.TermWrapper) core.VarTerm {
	v, ok := t.Core().AsVar()
	if !ok {
		panic("not a variable")
	}
	return v
}

// A relation saLe(p, x, y) with a parameter: reflexive, transitive with a
// side condition on the middle term, and compatible with the pair in both
// arguments, covariant in the first part and contravariant in the second.
func TestStructuralPreorder(t *testing.T) {
	e := makeStructuralTestEnv()
	env := makeStepTestEnv()
	ctx := NewScript(env)
	relates := MakeFun(TypeInd, MakeFun(TypeInd, MakeFun(TypeInd, TypeBool)))
	env.ProofService.LoadOrStoreConstMeta(core.MakeConstMeta("saLe", relates))
	le := ctx.Const("saLe", relates)
	v := ext.WrapTerm(Var("v", TypeInd))
	w := ext.WrapTerm(Var("w", TypeInd))
	DeclareStructuralLaw("sp.Refl", func() core.Term { return e.forall(e.J, e.t)(le.Apply(e.J, e.t, e.t)) })
	DeclareStructuralLaw("sp.Trans", func() core.Term {
		return e.forall(e.J, e.t, e.u, v)(e.fin.Apply(e.u).And(le.Apply(e.J, e.t, e.u)).And(le.Apply(e.J, e.u, v)).Imply(le.Apply(e.J, e.t, v)))
	})
	DeclareStructuralLaw("sp.Pair", func() core.Term {
		return e.forall(e.J, e.t, e.u, v, w)(le.Apply(e.J, e.t, e.u).And(le.Apply(e.J, w, v)).
			Imply(le.Apply(e.J, e.pair.Apply(e.t, v), e.pair.Apply(e.u, w))))
	})

	p, q := ext.WrapTerm(Var("p", TypeInd)), ext.WrapTerm(Var("q", TypeInd))
	a, b, c, d := ext.WrapTerm(Var("a", TypeInd)), ext.WrapTerm(Var("b", TypeInd)), ext.WrapTerm(Var("c", TypeInd)), ext.WrapTerm(Var("d", TypeInd))
	select_ := func(goal *ext.TermWrapper, listed ...*ext.TermWrapper) ([]string, []InferredLaw, error) {
		var facts []core.Term
		for _, l := range listed {
			facts = append(facts, l.Core())
		}
		laws, err := structureLaws("ByTest", goal.Core(), facts)
		var names []string
		for _, law := range laws {
			names = append(names, law.Name)
		}
		return names, laws, err
	}

	// The diagonal needs no fact.
	names, laws, err := select_(le.Apply(p, a, a))
	require.NoError(t, err)
	require.Equal(t, []string{"sp.Refl"}, names)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{p.Core(), a.Core()}))

	// A chain of listed comparisons under one parameter composes from its start,
	// one law for each fact after the first. A fact under another parameter is no step.
	names, laws, err = select_(le.Apply(p, a, d), le.Apply(p, a, b), le.Apply(q, b, d), le.Apply(p, b, c), le.Apply(p, c, d))
	require.NoError(t, err)
	require.Equal(t, []string{"sp.Trans", "sp.Trans"}, names)
	require.True(t, sameByTerms(laws[0].Witnesses, []core.Term{p.Core(), a.Core(), b.Core(), c.Core()}))
	require.True(t, sameByTerms(laws[1].Witnesses, []core.Term{p.Core(), a.Core(), c.Core(), d.Core()}))
	_, _, err = select_(le.Apply(p, d, a), le.Apply(p, a, b), le.Apply(p, b, c), le.Apply(p, c, d))
	require.ErrorContains(t, err, "saLe(p, d, a) is not listed")

	// The shortest chain is taken, and a cycle of facts ends the search.
	names, _, err = select_(le.Apply(p, a, d), le.Apply(p, a, b), le.Apply(p, b, a), le.Apply(p, b, c), le.Apply(p, a, c), le.Apply(p, c, d))
	require.NoError(t, err)
	require.Equal(t, []string{"sp.Trans"}, names)
	_, _, err = select_(le.Apply(p, a, d), le.Apply(p, a, b), le.Apply(p, b, a))
	require.ErrorContains(t, err, "not listed")

	// A comparison of two pairs compares their parts, the second part the other way round,
	// each by the diagonal, a chain or the pair law again.
	names, laws, err = select_(le.Apply(p, e.pair.Apply(a, d), e.pair.Apply(c, d)), le.Apply(p, a, b), le.Apply(p, b, c))
	require.NoError(t, err)
	require.Equal(t, []string{"sp.Trans", "sp.Refl", "sp.Pair"}, names)
	require.True(t, sameByTerms(laws[2].Witnesses, []core.Term{p.Core(), a.Core(), c.Core(), d.Core(), d.Core()}))
	names, _, err = select_(le.Apply(p, e.pair.Apply(a, c), e.pair.Apply(a, b)), le.Apply(p, b, c))
	require.NoError(t, err)
	require.Equal(t, []string{"sp.Refl", "sp.Pair"}, names)
	_, _, err = select_(le.Apply(p, e.pair.Apply(a, b), e.pair.Apply(a, c)), le.Apply(p, b, c))
	require.ErrorContains(t, err, "saLe(p, c, b) is not listed")
}
