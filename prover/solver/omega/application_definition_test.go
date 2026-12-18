package omega

import (
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

// natApp is `f(x)` for a function variable f of ℕ.
func natApp(f string, x Term) Term {
	return ext.Apply(ext.Var(ext.TermName(f), core.MakeFun(dsl.NumType, dsl.NumType)), x)
}

// An equation that gives an application no ring reads as a sum defines the
// application, as an equation with a variable side defines the variable: a
// goal that spells the sum multiplied out by a cofactor is decided with the
// application read at the sum.
func TestArithCtx_AnApplicationDefinitionIsRead(t *testing.T) {
	installTestBundle(t)
	p, q, r, u := numVar("p"), numVar("q"), numVar("r"), numVar("u")
	fp, fq, fr := natApp("f", p), natApp("f", q), natApp("f", r)
	goal := eqT(plus(star(fp, u), star(fq, u)), star(fr, u))
	if !closesUnder(t, []Term{eqT(fr, plus(fp, fq))}, goal) {
		t.Error("f(p)·u + f(q)·u = f(r)·u is not decided under f(r) = f(p) + f(q)")
	}
	// The equation the other way round defines the application as well.
	if !closesUnder(t, []Term{eqT(plus(fp, fq), fr)}, goal) {
		t.Error("f(p)·u + f(q)·u = f(r)·u is not decided under f(p) + f(q) = f(r)")
	}
	// A hypothesis spelled at the application is read with the goal.
	bound := le(star(fr, u), Numeral(3))
	if !closesUnder(t, []Term{eqT(fr, plus(fp, fq)), bound}, le(star(fp, u), Numeral(3))) {
		t.Error("f(p)·u ≤ 3 is not decided under f(r) = f(p) + f(q) and f(r)·u ≤ 3")
	}
	// Control: the definition is what decides it.
	if closesUnder(t, nil, goal) {
		t.Error("f(p)·u + f(q)·u = f(r)·u is decided with no equation for f(r)")
	}
}

// Two definitions are read in one decision: the product of two
// applications, each a sum, is the sum of the four products.
func TestArithCtx_TwoApplicationDefinitions(t *testing.T) {
	installTestBundle(t)
	p, q, a, b := numVar("p"), numVar("q"), numVar("a"), numVar("b")
	fp, fq, fa, fb := natApp("f", p), natApp("f", q), natApp("f", a), natApp("f", b)
	fpq, fab := natApp("f", plus(p, q)), natApp("f", plus(a, b))
	hyps := []Term{eqT(fpq, plus(fp, fq)), eqT(fab, plus(fa, fb))}
	goal := eqT(star(fpq, fab), plus(plus(plus(star(fp, fa), star(fp, fb)), star(fq, fa)), star(fq, fb)))
	if !closesUnder(t, hyps, goal) {
		t.Error("f(p + q)·f(a + b) is not multiplied out under the two definitions")
	}
}

// The same reading at a structure ring on a carrier set, the applications'
// memberships resident.
func TestArithCtx_AnApplicationDefinitionAtAStructureRing(t *testing.T) {
	fa := installFakeStructureRing(t)
	w := fa.abstract()
	h := ext.Var("h", core.MakeFun(fa.A, fa.A)).Core()
	at := func(x core.Term) core.Term { return ext.Apply(h, x) }
	p, q, r, u := w.x("p"), w.x("q"), w.x("r"), w.x("u")
	members := []Term{w.SOn, w.in(at(p)), w.in(at(q)), w.in(at(r)), w.in(u)}
	goal := core.Eq(w.p(w.t(at(p), u), w.t(at(q), u)), w.t(at(r), u))
	def := core.Eq(at(r), w.p(at(p), at(q)))
	if !structureDecides(t, append(members, def), goal) {
		t.Error("h(p)·u + h(q)·u = h(r)·u is not decided under h(r) = h(p) + h(q)")
	}
	if structureDecides(t, members, goal) {
		t.Error("h(p)·u + h(q)·u = h(r)·u is decided with no equation for h(r)")
	}
}

// Which equations are rules: the application is not the bigger side, it
// does not occur in its definition, and no rule's definition is a proper
// subterm of a rule's application or holds one.
func TestAppEqSubst_WhichEquationsAreRules(t *testing.T) {
	installTestBundle(t)
	c, d, x := numVar("c"), numVar("d"), numVar("x")
	fx := natApp("f", x)
	rules := func(hyps ...Term) []varSubst {
		elem, _ := ruleScopeUnder(hyps)
		anyHyp := func(pred func(Term) bool) bool { return slices.ContainsFunc(hyps, pred) }
		return appEqSubsts(hyps, make([]bool, len(hyps)), elem, nil, ringReading(hyps, UnscopedArithPolicy(), nil), anyHyp)
	}
	if got := rules(eqT(fx, plus(c, d))); len(got) != 1 || !got[0].from.AlphaEquals(fx) {
		t.Errorf("f(x) = c + d must define f(x), got %v", got)
	}
	if got := rules(eqT(fx, plus(fx, c))); len(got) != 0 {
		t.Errorf("f(x) = f(x) + c is read as a rule for %v", got[0].from)
	}
	// An application bigger than what it equals is the congruence pass's.
	big := natApp("f", plus(plus(x, x), plus(x, x)))
	if got := rules(eqT(big, plus(c, d))); len(got) != 0 {
		t.Errorf("f(x + x + (x + x)) = c + d is read as a rule for %v", got[0].from)
	}
	// g(c + d) holds the definition of f(x) as a proper subterm: read at
	// f(x)'s rule, a term g(f(x)) would become the application of the first.
	g := natApp("g", plus(c, d))
	first := eqT(g, plus(star(c, c), star(d, d)))
	if got := rules(first, eqT(fx, plus(c, d))); len(got) != 1 || !got[0].from.AlphaEquals(g) {
		t.Errorf("want the rule of g(c + d) alone, got %v", got)
	}
	// Two rules that define each other's application are one rule.
	gx := natApp("g", x)
	if got := rules(eqT(fx, plus(gx, c)), eqT(gx, plus(fx, d))); len(got) != 1 || !got[0].from.AlphaEquals(fx) {
		t.Errorf("want the rule of f(x) alone of f(x) = g(x) + c and g(x) = f(x) + d, got %v", got)
	}
}

// The rules are kept solved: a definition that names another rule's
// application is read at that rule, whichever of the two comes first.
func TestArithCtx_ApplicationDefinitionsChain(t *testing.T) {
	installTestBundle(t)
	a, b, c, u := numVar("a"), numVar("b"), numVar("c"), numVar("u")
	fa, fb, fc := natApp("f", a), natApp("f", b), natApp("f", c)
	fab, fabc := natApp("f", plus(a, b)), natApp("f", plus(plus(a, b), c))
	outer, inner := eqT(fabc, plus(fab, fc)), eqT(fab, plus(fa, fb))
	goal := eqT(star(fabc, u), plus(plus(star(fa, u), star(fb, u)), star(fc, u)))
	for _, hyps := range [][]Term{{outer, inner}, {inner, outer}} {
		if !closesUnder(t, hyps, goal) {
			t.Errorf("f(a + b + c)·u is not multiplied out under %v", hyps)
		}
	}
	if closesUnder(t, []Term{outer}, goal) {
		t.Error("f(a + b + c)·u is multiplied out with no equation for f(a + b)")
	}
}

// The rounds' reading of a leaf holds no application rule: the equation of
// an application stays in the leaf.
func TestArithCtx_ALeafIsNotReadAtAnApplicationDefinition(t *testing.T) {
	installTestBundle(t)
	p, q, r, u := numVar("p"), numVar("q"), numVar("r"), numVar("u")
	fp, fq, fr := natApp("f", p), natApp("f", q), natApp("f", r)
	ctx := NewArithCtx([]Term{eqT(fr, plus(fp, fq))})
	if _, ok := ctx.LeafAtDefinitions(le(star(fr, u), u)); ok {
		t.Error("the leaf is read at f(r) = f(p) + f(q)")
	}
	// And a goal the decision does not make is not respelled by it.
	if w := ctx.Decide(le(star(fr, u), u)); w != nil {
		t.Errorf("the goal was rewritten to %v", prop.Rhs(w))
	}
}
