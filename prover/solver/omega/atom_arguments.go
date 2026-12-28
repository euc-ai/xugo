package omega

import (
	"slices"

	"github.com/euc-ai/xugo/ext/prop"
)

// The applications a leaf spells, at one spelling.
//
// Two applications of one head that no ring reads are one unknown where
// their arguments decide equal (argument_congruence.go). A decision reads
// that where the two are the whole sides of its target, or a hypothesis
// states the target up to its arguments. Under an operation of a ring —
// `g(x + y - y) + &1 = g(x) + &1`, a law's `g(a * inv(a))` beside a
// resident `g(one) = one` — the equation is the ring's own, and the ring
// holds the two as two unknowns. Which applications a leaf spells apart is
// a question about the leaf, and no one target of a decision asks it.
//
// So the leaf is read whole, in the rounds of a close, last (prover/tactic,
// leafAtomArguments over LeafAtomArguments here), under a policy that
// admits the reading (ArithPolicy.Applications): where a round has no
// other firing, the applications no ring reads that the hypotheses and the
// conclusion spell outside a binder, each at a carrier a ring reads, are
// compared head by head and argument by argument, an argument equation
// asked of the context's decision (ArithCtx.Decide) under the leaf's
// hypotheses. An application equal to an earlier one is rewritten to it in
// every hypothesis and in the conclusion, so the leaf the next firing is
// handed spells one term where this one spelled two.
//
// It comes last because it is the dearest reading of a leaf: a comparison
// asks a decision for each argument that differs, and one that declines
// has run the decider to its end, reading the library as it goes. So a
// close admits it only once it has failed as written (prover/proof, the
// By ladder's last arith rung): a leaf another firing advances has no
// need of it, and a close made without it is made on the library reads it
// recorded. An application is compared with the earlier ones that stand
// for their classes, so applications all equal cost one comparison each,
// and applications all different one for every two of a head.
//
// The order is the ground-congruence pass's size (congSize), the term
// order between two of one size. A rewrite takes an application to a
// strictly earlier one, so the rewrites end; and the trivial simplifier
// between two firings, which orients a resident equation by the same
// size, takes none back.
//
// Two applications the deciders' own rewrite takes to one spelling are one
// unknown to them already and are left as they stand. A firing that
// normalized `log(&2 ^ n)` to `log(&(2 ^ n))` leaves the first beside the
// second, in the equation it keeps of the two (the arith tactic's
// bridges); the smaller is the one that firing rewrote away, and a rewrite
// back to it would hand the next round the leaf an earlier one was handed.

// A power is an application as well, of its base to its exponent, and a
// ring reads it: as the monomial of its base's factors at the exponent
// (monomial.go), so two powers of one base whose exponents normalize to
// one form over num are one unknown to it already. Two whose exponents are
// equal only under the hypotheses — `2 ^ (k + (w - k))` and `2 ^ w` beside
// `k ≤ w` — are two unknowns, and so are a product of powers and the power
// it multiplies to, `2 ^ k * 2 ^ (w - k)` and `2 ^ w`. So the terms a ring
// reads as one monomial under a symbolic exponent are compared here too:
// two of the same bases, base by base, each pair of exponents asked as an
// equation of the context's decision (monomialEquation).

// LeafAtomArguments reads the context's hypotheses and concl with every
// application no ring reads rewritten to the earliest one its arguments
// decide it equal to, and every monomial under a symbolic exponent to the
// earliest one of its bases its exponents decide it equal to. Bridges[j]
// is `{hyps} ⊢ Hyps[j]` and Concl `{hyps} ⊢ concl = concl′`, nil where
// nothing was rewritten. from and to are the first term rewritten and what
// it was rewritten to; ok=false where the leaf spells no two that are
// equal.
func (c *ArithCtx) LeafAtomArguments(concl Term) (leaf LeafReading, from, to Term, ok bool) {
	read := ringReading(c.hyps, c.policy, c.reader)
	terms := append(slices.Clone(c.hyps), concl)
	atoms := collectBinderFreeSubterms(terms, func(t Term) bool {
		return read.carrier(t) && read.unread(t)
	})
	policy := c.policyFor(-1)
	powers := collectBinderFreeSubterms(terms, func(t Term) bool {
		_, symbolic := readSymbolicMonomial(t, policy)
		return symbolic
	})
	if len(atoms) < 2 && len(powers) < 2 {
		return LeafReading{}, nil, nil, false
	}
	bySize := func(a, b Term) int {
		if d := congSize(a) - congSize(b); d != 0 {
			return d
		}
		return a.Compare(b)
	}
	slices.SortStableFunc(atoms, bySize)
	slices.SortStableFunc(powers, bySize)
	cmp := newArgumentComparison(c.hyps, c.Decide)
	// normal is an application as the deciders' own rewrite spells it.
	simplify := arithSimplifyWithHypsRawPolicy(c.simplifiedHyps, c.policyFor(-1), c.reader)
	normal := func(t Term) Term {
		if w := simplify(t); w != nil {
			return prop.Rhs(w)
		}
		return t
	}
	// stands holds one application for each class met so far, the
	// earliest of it.
	var stands []Term
	var rules []compoundSubst
	for _, a := range atoms {
		var eq *prop.PropWrapper // {hyps} ⊢ a = s, s standing for a's class
		var stand Term
		for _, s := range stands {
			if eq = cmp.equal(a, s); eq != nil {
				stand = s
				break
			}
		}
		switch {
		case eq == nil:
			stands = append(stands, a)
		case normal(a).AlphaEquals(normal(stand)):
			// One unknown to the deciders already, in two spellings.
		default:
			rules = append(rules, compoundSubst{from: a, eq: eq})
		}
	}
	// monomials holds one monomial for each class met so far, the earliest
	// of it.
	var monomials []_SymbolicMonomial
	for _, p := range powers {
		m, _ := readSymbolicMonomial(p, policy)
		var eq *prop.PropWrapper // {hyps} ⊢ p = s, s standing for p's class
		same := false
		for _, s := range monomials {
			if same = sameLinForm(m.form, s.form); same {
				break // one unknown to the ring already, in two spellings
			}
			if eq = m.equation(cmp, s); eq != nil {
				break
			}
		}
		switch {
		case same:
		case eq == nil:
			monomials = append(monomials, m)
		default:
			rules = append(rules, compoundSubst{from: p, eq: eq})
		}
	}
	if len(rules) == 0 {
		return LeafReading{}, nil, nil, false
	}
	rewrite := compoundSubstRewrite(c.hyps, rules)
	leaf = LeafReading{
		Hyps:    slices.Clone(c.hyps),
		Bridges: make([]*prop.PropWrapper, len(c.hyps)),
		Concl:   rewrite(concl),
	}
	for j, h := range c.hyps {
		if w := rewrite(h); w != nil {
			leaf.Hyps[j] = prop.Rhs(w)
			leaf.Bridges[j] = w.EqMP(prop.Assume(h))
		}
	}
	return leaf, rules[0].from, prop.Rhs(rules[0].eq), true
}

// _SymbolicMonomial is a term a ring reads as one monomial some factor of
// which stands under a symbolic exponent.
type _SymbolicMonomial struct {
	term    Term
	ring    *ringVocab
	form    linForm        // one monomial, no constant
	factors []_PowerFactor // the monomial's, sorted by base
}

// readSymbolicMonomial reads t as a monomial under a symbolic exponent, at
// a number carrier the policy admits; ok=false for any other term.
func readSymbolicMonomial(t Term, policy ArithPolicy) (_SymbolicMonomial, bool) {
	v := ringVocabOf(t, policy)
	if v == nil {
		return _SymbolicMonomial{}, false
	}
	if _, _, product := v.dom.matchStar(t); !product {
		if _, _, power := v.dom.readPower(t); !power {
			return _SymbolicMonomial{}, false
		}
	}
	lf, ok := v.dom.linOf(t)
	if !ok || len(lf.monos) != 1 || !lf.konst.isZero() {
		return _SymbolicMonomial{}, false
	}
	factors := v.dom.powerFactors(lf.monos[0].atom)
	if !slices.ContainsFunc(factors, func(f _PowerFactor) bool { return !f.exp.isConst() }) {
		return _SymbolicMonomial{}, false
	}
	return _SymbolicMonomial{term: t, ring: v, form: lf, factors: factors}, true
}

// equation is `{…} ⊢ m.term = s.term` for two monomials of one ring, of
// one coefficient and of the same bases, whose exponents decide equal base
// by base; nil otherwise.
func (m _SymbolicMonomial) equation(cmp *argumentComparison, s _SymbolicMonomial) *prop.PropWrapper {
	v := m.ring
	if s.ring != v || len(m.factors) != len(s.factors) || !m.form.monos[0].coeff.equal(s.form.monos[0].coeff) {
		return nil
	}
	for i, f := range m.factors {
		if f.base.Compare(s.factors[i].base) != 0 {
			return nil
		}
	}
	var atoms *prop.PropWrapper // {…} ⊢ m's monomial = s's
	for i, f := range m.factors {
		g := s.factors[i]
		factor := prop.Refl(v.dom.factorTerm(f))
		if !sameLinForm(f.exp, g.exp) {
			exponents := cmp.decided(exponentTerm(f.exp), exponentTerm(g.exp))
			if exponents == nil {
				return nil
			}
			// f's factor as a power, the exponents' equation under the
			// power, and g's power as its factor.
			factor = v.asPower(v.dom.factorTerm(f), f).
				EqTrans(exponents.LeftApply(v.powHead(f.base))).
				EqTrans(v.asPower(v.dom.factorTerm(g), g).EqSym())
		}
		if atoms == nil {
			atoms = factor
		} else {
			atoms = atoms.LeftApply(v.starOp).Apply(factor)
		}
	}
	_, wm, ok := v.normalizeProof(m.term) // ⊢ m.term = coeff·monomial + 0
	if !ok {
		return nil
	}
	_, ws, ok := v.normalizeProof(s.term)
	if !ok {
		return nil
	}
	coeff := v.dom.numeral(m.form.monos[0].coeff)
	forms := atoms.LeftApply(v.starLeft(coeff)).LeftApply(v.plusOp).RightApply(v.dom.numeral(_Integer{}))
	return wm.EqTrans(forms).EqTrans(ws.EqSym())
}
