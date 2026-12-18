package omega

import (
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// A target that denies a variable a value.
//
// A hypothesis `v = e` defines v, and a decision reads the definition into
// the places the linear core does not reach: under a product, inside an
// opaque atom (variable_subst.go). A target `¬(v = e)` asks for the same
// equation's refutation, and the linear core refutes it as two inequalities
// beside the hypotheses, which reaches v where it stands alone in a linear
// form and nowhere else. `0 < r ∧ r = g * v ∧ v = 0 ⊢ ⊥` and
// `0 < r ∧ r = g * v ⊢ ¬(v = 0)` are one fact on the two sides of the
// turnstile, and the definition's reading decides the first.
//
// So a target that denies a value is decided by the value's own reading. The
// equation joins the hypotheses; where it is then a rule, every hypothesis
// whose reading it changes is decided under the others at the definitions,
// and one that reads ⊥ refutes the equation:
//
//	{hyps, v = e} ⊢ ⊥    hence    {hyps} ⊢ ¬(v = e)
//
// Only the hypotheses the value is read into are asked. A contradiction among
// the others is the hypotheses' own, found without the value.
//
// What denies a value. A disequation with a variable side, at a carrier of
// the rule, as it is written. On ℕ a comparison in one variable that
// `0 < v` implies linearly — `0 < v` itself, `1 ≤ v`, `v > 0` — since there
// a variable is positive exactly where it is not zero (PosIffNonzero). And a
// strict comparison at a number carrier, `a < b` in any spelling: it denies
// `b ≤ a`, which is half of an equation, and beside a resident `a ≤ b` the
// two are the pair that makes one (paired_equation.go). So
// `x ≤ y ∧ ¬(f(x) = f(y)) ⊢ x < y` is `x ≤ y ∧ y ≤ x ∧ ¬(f(x) = f(y)) ⊢ ⊥`
// from the other side of the turnstile, as the disequation is the stated
// value's.
//
// A value denied to an application. An application no ring reads is an
// unknown as a variable is, and `u * g(w) = w ∧ ¬(w = &0) ⊢ ¬(g(w) = &0)`
// is the variable's fact at it. An application is no variable of a rule:
// a hypothesis `g(w) = e` is the ground-congruence pass's to orient, and
// nothing defines `g(w)`. So its denied value is read as a rewrite — the
// equation joins the hypotheses, every hypothesis that spells the
// application is read with the value in its place, and one that reads ⊥
// under the others so read refutes the equation. The value may be any
// term that does not spell the application. On ℕ a comparison that
// `0 < g(w)` implies linearly denies `g(w) = 0`, as it does for a variable.
//
// A close reads an application's denied value in its last rung alone
// (ArithPolicy.Applications): a close that is made without the reading is
// made as it was, by the steps and on the library reads it recorded.
//
// The reading decides a target; it rewrites none. It is asked last, of a
// target the hypotheses as written and at their definitions leave open.

// denial is one reading of a target as the denial of a hypothesis: value,
// the hypothesis denied, and from, which gives the `{¬value} ⊢ t` that
// carries the denial to the target — nil where the target is `¬value`
// itself. paired marks a value that is a comparison, a rule only as one of
// a pair.
type denial struct {
	value  Term
	from   func() *prop.PropWrapper
	paired bool
}

// denials lists the readings of t as a denial, in the order they are
// tried; none where t denies nothing.
func denials(t Term, elem func(Term) bool, policy ArithPolicy) []denial {
	if inner := ext.MatchesNOT(t); inner != nil {
		if l, r, isEq := ext.MatchesEQ(inner); isEq {
			if !elem(l) || !(isVar(l) || isVar(r)) || l.AlphaEquals(r) {
				return nil
			}
			return []denial{{value: inner}}
		}
	}
	var out []denial
	if d, ok := deniedNatZero(t, policy); ok {
		out = append(out, d)
	}
	for _, c := range comparisonCarriers(policy) {
		if d, ok := c.deniedBound(t); ok {
			out = append(out, d)
		}
	}
	return out
}

// deniedNatZero reads a comparison of ℕ in one variable v that `0 < v`
// implies linearly as the denial of `v = 0`.
func deniedNatZero(t Term, policy ArithPolicy) (denial, bool) {
	if !policy.Nat || !IsLinComparisonGoal(t) {
		return denial{}, false
	}
	if _, _, isEq := ext.MatchesEQ(t); isEq {
		return denial{}, false
	}
	frees := t.Frees(func(core.VarTerm) bool { return true })
	if len(frees) != 1 || !isNat(frees[0]) || posIffNonzeroThm() == nil {
		return denial{}, false
	}
	v := frees[0]
	value := eqT(v, natZero)
	linear, ok := proveLinThenInt(slices.Values([]Term{lt(natZero, v)}), t) // {0 < v} ⊢ t
	if !ok {
		return denial{}, false
	}
	return denial{value: value, from: func() *prop.PropWrapper {
		positive := natPosIffNonzero(v).EqMP(prop.Assume(not(value))) // {¬(v = 0)} ⊢ 0 < v
		return prop.WrapProp(positive.MaybeDeriveTrans(linear))
	}}, true
}

// deniedBound reads a strict comparison of the carrier as the denial of
// the non-strict one it negates: `a < b`, or `b > a`, of `b ≤ a`, and a
// negated `a ≤ b` of that comparison as written.
func (c comparisonCarrier) deniedBound(t Term) (denial, bool) {
	if inner := ext.MatchesNOT(t); inner != nil {
		_, _, isLe := c.d.matchLe(inner)
		_, _, isGe := c.d.matchGe(inner)
		if !isLe && !isGe {
			return denial{}, false
		}
		return denial{value: inner, paired: true}, true
	}
	a, b, ok := c.d.matchLt(t)
	if !ok {
		if b, a, ok = c.d.matchGt(t); !ok {
			return denial{}, false
		}
	}
	value := c.le(b, a)
	return denial{value: value, paired: true, from: func() *prop.PropWrapper {
		w, ok := c.prove([]Term{not(value)}, t) // {¬(b ≤ a)} ⊢ a < b
		if !ok {
			return nil
		}
		return w
	}}, true
}

// withHyp is the context of c's hypotheses and h after them. The pre-simp
// of a hypothesis reads that hypothesis alone, so c's is kept.
func (c *ArithCtx) withHyp(h Term) *ArithCtx {
	simplified, bridges := preSimpHyps([]Term{h}, c.hypFreeSimp)
	hyps := append(slices.Clone(c.hyps), h)
	defs, leafDefs := decisionAndLeafDefinitions(hyps, c.policy, c.reader)
	return &ArithCtx{
		hyps:           hyps,
		simplifiedHyps: append(slices.Clone(c.simplifiedHyps), simplified...),
		bridges:        append(slices.Clone(c.bridges), bridges...),
		defs:           defs,
		leafDefs:       leafDefs,
		hypFreeSimp:    c.hypFreeSimp,
		policy:         c.policy,
		reader:         c.reader,
	}
}

// decideDeniedValue decides a target that denies a value to ⊤ by refuting
// the value read into the hypotheses: `{hyps} ⊢ t = ⊤`, or nil.
func (c *ArithCtx) decideDeniedValue(t Term) *prop.PropWrapper {
	elem, _ := ruleScopeUnder(c.hyps)
	for _, d := range denials(t, elem, c.policy) {
		if w := c.refuteDenied(d); w != nil {
			return w
		}
	}
	if !c.policy.Applications {
		return nil
	}
	for _, d := range c.applicationDenials(t, elem) {
		if w := c.refuteDeniedApplication(d); w != nil {
			return w
		}
	}
	return nil
}

// refuteDenied is `{hyps} ⊢ t = ⊤` for the target d reads, where d's value
// joined to the hypotheses is a rule that reads one of them ⊥; nil
// otherwise.
func (c *ArithCtx) refuteDenied(d denial) *prop.PropWrapper {
	joined := len(c.hyps)
	if d.paired {
		// A comparison is a rule only beside its opposite: the pairs it
		// would be a member of are asked before the context is built.
		anySide := func(l, r Term) bool { return isVar(l) || isVar(r) }
		if len(pairedEquations(append(slices.Clone(c.hyps), d.value), c.policy, anySide, joined)) == 0 {
			return nil
		}
	}
	with := c.withHyp(d.value)
	if with.defs == nil || !with.defs.defines[joined] {
		return nil // v is fixed, or defined already: the value is no rule
	}
	for j, h := range c.hyps {
		if with.defs.defines[j] || !c.readsDifferently(with, j) {
			continue
		}
		at := with.decideAtDefinitions(j, h) // {hyps∖j, value} ⊢ h = ⊥
		if at == nil || !prop.Rhs(at).Equals(prop.F) {
			continue
		}
		denied := at.EqMP(prop.Assume(h)).NegHyp(d.value) // {hyps} ⊢ ¬value
		if d.from == nil {
			return eqtIntro(denied)
		}
		from := d.from() // {¬value} ⊢ t
		if from == nil {
			return nil
		}
		return eqtIntro(prop.WrapProp(denied.MaybeDeriveTrans(from)))
	}
	return nil
}

// readsDifferently reports whether hypothesis j reads otherwise at with's
// definitions than at c's: the reading names a variable with defines and c
// does not, or j was a definition of c's that with's displaced.
func (c *ArithCtx) readsDifferently(with *ArithCtx, j int) bool {
	if c.defs == nil {
		return !with.defs.read[j].AlphaEquals(c.hyps[j])
	}
	return c.defs.defines[j] || !with.defs.read[j].AlphaEquals(c.defs.read[j])
}

// applicationDenial is one reading of a target as the denial of a value to
// an application no ring reads: atom, the application, and at, the
// `{value} ⊢ atom = e` that puts it at the value.
type applicationDenial struct {
	denial
	atom Term
	at   *prop.PropWrapper
}

// applicationDenials lists the readings of t as the denial of a value to
// an application no ring reads, in the order they are tried: a disequation
// at a carrier of the rule by each side that is such an application and
// that the other side does not spell, and on ℕ a comparison `0 < u`
// implies linearly, u the application it compares.
func (c *ArithCtx) applicationDenials(t Term, elem func(Term) bool) []applicationDenial {
	unread := func(u Term) bool {
		read := ringReading(c.hyps, c.policy, c.reader)
		return read.carrier(u) && read.unread(u)
	}
	if inner := ext.MatchesNOT(t); inner != nil {
		l, r, isEq := ext.MatchesEQ(inner)
		if !isEq || !elem(l) || l.AlphaEquals(r) {
			return nil
		}
		var out []applicationDenial
		given := prop.Assume(inner)
		if unread(l) && !spells(r, l) {
			out = append(out, applicationDenial{denial: denial{value: inner}, atom: l, at: given})
		}
		if unread(r) && !spells(l, r) {
			out = append(out, applicationDenial{denial: denial{value: inner}, atom: r, at: given.EqSym()})
		}
		return out
	}
	if d, ok := deniedNatZeroAt(t, unread, c.policy); ok {
		return []applicationDenial{d}
	}
	return nil
}

// deniedNatZeroAt reads a comparison of ℕ that `0 < u` implies linearly as
// the denial of `u = 0`, u the one application no ring reads that t spells
// outside every other.
func deniedNatZeroAt(t Term, unread func(Term) bool, policy ArithPolicy) (applicationDenial, bool) {
	if !policy.Nat || !IsLinComparisonGoal(t) || posIffNonzeroThm() == nil {
		return applicationDenial{}, false
	}
	if _, _, isEq := ext.MatchesEQ(t); isEq {
		return applicationDenial{}, false
	}
	atoms := collectBinderFreeSubterms([]Term{t}, func(u Term) bool { return isNat(u) && unread(u) })
	outer := slices.DeleteFunc(slices.Clone(atoms), func(u Term) bool {
		return slices.ContainsFunc(atoms, func(v Term) bool { return !v.AlphaEquals(u) && spells(v, u) })
	})
	if len(outer) != 1 {
		return applicationDenial{}, false
	}
	u := outer[0]
	value := eqT(u, natZero)
	linear, ok := proveLinThenInt(slices.Values([]Term{lt(natZero, u)}), t) // {0 < u} ⊢ t
	if !ok {
		return applicationDenial{}, false
	}
	from := func() *prop.PropWrapper {
		positive := natPosIffNonzero(u).EqMP(prop.Assume(not(value))) // {¬(u = 0)} ⊢ 0 < u
		return prop.WrapProp(positive.MaybeDeriveTrans(linear))
	}
	return applicationDenial{denial: denial{value: value, from: from}, atom: u, at: prop.Assume(value)}, true
}

// spells reports whether u is t or a subterm of it.
func spells(t, u Term) bool {
	hit := false
	walkTerm(t, func(s Term) bool {
		hit = s.AlphaEquals(u)
		return !hit
	})
	return hit
}

// refuteDeniedApplication is `{hyps} ⊢ t = ⊤` for the target d reads,
// where a hypothesis that spells d's application reads ⊥ with the value in
// its place, under the others read the same way; nil otherwise.
func (c *ArithCtx) refuteDeniedApplication(d applicationDenial) *prop.PropWrapper {
	rewrite := compoundSubstRewrite(append(slices.Clone(c.hyps), d.value), []compoundSubst{{from: d.atom, eq: d.at}})
	read := slices.Clone(c.hyps)
	bridges := make([]*prop.PropWrapper, len(c.hyps)) // {hyps[j], value} ⊢ read[j]
	var spelled []int
	for j, h := range c.hyps {
		if w := rewrite(h); w != nil {
			read[j], bridges[j] = prop.Rhs(w), w.EqMP(prop.Assume(h))
			spelled = append(spelled, j)
		}
	}
	if len(spelled) == 0 {
		return nil
	}
	with := NewArithCtxWithPolicy(read, c.policy, c.reader)
	for _, j := range spelled {
		at := with.DecideExcept(j, read[j]) // {read∖j} ⊢ read[j] = ⊥
		if at == nil || !prop.Rhs(at).Equals(prop.F) {
			continue
		}
		falsum := at.EqMP(bridges[j]) // {read∖j, hyps[j], value} ⊢ ⊥
		for _, k := range spelled {
			if k != j {
				falsum = prop.WrapProp(bridges[k].MaybeDeriveTrans(falsum))
			}
		}
		denied := falsum.NegHyp(d.value) // {hyps} ⊢ ¬value
		if d.from == nil {
			return eqtIntro(denied)
		}
		from := d.from() // {¬value} ⊢ t
		if from == nil {
			return nil
		}
		return eqtIntro(prop.WrapProp(denied.MaybeDeriveTrans(from)))
	}
	return nil
}
