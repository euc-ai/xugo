package omega

import (
	"iter"
	"slices"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// A COND on a comparison of another carrier than the atom it stands in.
//
// A real equation between two CONDs on `k = i` and `k < j` at ℕ — a
// coordinate given by the ranges of an index — is an atom of ℝ, and ℝ's
// chain decides it by splitting each COND on the atoms of its condition
// (cond_split.go), each branch handed to ℝ's provers. Those read another
// carrier's fact only as far as a cast carries it: ℤ and ℝ hold a ℕ
// order or equation as a row over its images (Domain.liftHyp), and
// nothing else of another carrier — not the negation of a ℕ equation,
// not a truncated subtraction, and ℕ nothing of ℤ or ℝ. A branch that
// holds `¬(k < i)`, `k ≠ i` and `¬(i < k)` is contradictory at ℕ and
// open at ℝ; an inner condition `i < k` that `¬(k < i)` and the outer
// split's `k ≠ i` settle at ℕ is split as if nothing were known of it;
// and two values `t(k - 1 + 1)` and `t(k)` that are one where `i < k`
// are two unknowns.
//
// The same equation under `⇒` is the boolean case analysis's
// (proveBoolGoal): its ℕ atoms split one by one, each branch read by
// the whole rewrite under the atom. This leaf gives the atom standing
// alone that reading. Each comparison of another carrier in the
// condition of a COND in sight is settled at its own carrier
// (guardReading.settled):
//
//	the hypotheses decide a at its carrier     a, or ¬a, joins them as a fact
//	they do not                                a ∨ ¬a   [excluded middle], an arm for each
//
// and under each the atom is read by the collapse rewrite
// (guardReading.read): the conditions fold at the facts, the carrier's
// chain meets in each COND a hypothesis holds one arm that a hypothesis
// denies (deniedArm), and what is left is every layer's to decide, the
// comparison of two applications by their arguments among them. Read ⊤
// the atom is proved; what is left otherwise has its next comparison
// settled in its turn, on a goal the earlier ones have shortened.
//
// A branch still open with nothing left to settle is read at the
// definitions its hypotheses hold (guardReading.atDefinitions), as a
// decision at the root is (ArithCtx.Decide): a comparison settled as
// `j = i` is the equation of a variable that the branch alone holds, and
// the ring holds `t(i + 1)` and `t(j + 1)` as two unknowns until j is
// read at i.
//
// The CONDs in sight are those the atom holds, of any type, and those
// of the atom's carrier that a hypothesis holds; a COND under a binder
// is not read, its atoms naming the bound variable.
//
// The leaf is one of the full decider's (arithDecideWithHypsRawPolicy),
// beside the boolean case analysis, and like it no leaf of the collapse
// rewrite: the reading recurses by itself, on a comparison fewer each
// time, and the first branch it cannot prove ends it. An atom is settled
// by its carrier's chain alone, which asks nothing of this leaf.
//
// It stands behind the carriers' own leaves, so an atom one of them
// decides never reaches it. It is paid by an atom they leave undecided:
// one scan for such a COND, and where there is one, a decision of each
// comparison at its carrier and a collapse down the first path that
// does not close.

// guardCarrier is a carrier as the reader of the comparisons in a COND's
// condition.
type guardCarrier struct {
	// reads reports whether an atom of a condition is one of the
	// carrier's comparisons.
	reads func(Term) bool
	// decide is `Γ ⊢ atom ⇔ ⊤` or `Γ ⊢ atom ⇔ ⊥` for Γ among hyps;
	// ok=false where the carrier's chain proves neither.
	decide func(hyps []Term, atom Term) (*prop.PropWrapper, bool)
	// complement is the carrier's negComparison: for a `<` or `≤` atom,
	// `{¬atom} ⊢` the comparison its negation is.
	complement func(atom Term) (Term, *prop.PropWrapper, bool)
}

// guardCarriers is the carriers the policy admits other than own, each
// deciding through its chain as the unified rewrite's leaf of that
// carrier does (composeArithLeavesWithPolicy).
func (p ArithPolicy) guardCarriers(own *Domain, reader *LibraryReader) []guardCarrier {
	var out []guardCarrier
	if p.Nat && own != natDomain {
		out = append(out, guardCarrier{
			reads: IsLinComparisonGoal,
			decide: func(hyps []Term, atom Term) (*prop.PropWrapper, bool) {
				return decideCmp(func(hyps iter.Seq[Term], goal Term) (*prop.PropWrapper, bool) {
					return proveDecAtomWithin(p.Stop, hyps, goal)
				}, slices.Values(hyps), atom)
			},
			complement: negComparison,
		})
	}
	if realLemmaBundle != nil && p.Real && own != realDomain {
		prove := p.realProver(reader)
		out = append(out, guardCarrier{
			reads: isRealComparisonGoal,
			decide: func(hyps []Term, atom Term) (*prop.PropWrapper, bool) {
				return realDecideCmp(prove, slices.Values(hyps), atom)
			},
			complement: realNegComparison,
		})
	}
	if intLemmaBundle != nil && p.Int && own != intDomain {
		out = append(out, guardCarrier{
			reads: isIntComparisonGoal,
			decide: func(hyps []Term, atom Term) (*prop.PropWrapper, bool) {
				return intDecideCmp(intProverNoSignSplit(p.Stop), slices.Values(hyps), atom)
			},
			complement: intNegComparison,
		})
	}
	return out
}

// atomCarrier is the admitted carrier that t is a comparison of, t or
// the statement t negates; nil where there is none.
func (p ArithPolicy) atomCarrier(t Term) *Domain {
	if inner := ext.MatchesNOT(t); inner != nil {
		t = inner
	}
	switch {
	case p.Nat && IsLinComparisonGoal(t):
		return natDomain
	case realLemmaBundle != nil && p.Real && isRealComparisonGoal(t):
		return realDomain
	case intLemmaBundle != nil && p.Int && isIntComparisonGoal(t):
		return intDomain
	}
	return nil
}

// guardsSettledLeaf is the leaf under hyps: `Γ ⊢ t ⇔ ⊤` for a
// comparison t of a carrier, or the negation of one, that the reading
// proves; nil for any other t, where no COND in sight holds a
// comparison of another carrier to settle, and where the reading does
// not prove t.
func guardsSettledLeaf(hyps []Term, policy ArithPolicy, reader *LibraryReader) prop.Rewrite {
	return func(t Term) *prop.PropWrapper {
		own := policy.atomCarrier(t)
		if own == nil {
			return nil
		}
		g := guardReading{policy: policy, own: own, carriers: policy.guardCarriers(own, reader),
			collapse: func(h []Term) prop.Rewrite { return arithCollapseRewriteWithPolicy(h, policy, reader) }}
		if w, ok := g.settled(hyps, t); ok {
			return eqtIntro(w)
		}
		return nil
	}
}

// guardReading reads an atom of the carrier own with the comparisons of
// the other carriers settled: carriers are those, collapse is the
// rewrite an atom is read by under the hypotheses given, and policy says
// which definitions a hypothesis set holds.
type guardReading struct {
	policy   ArithPolicy
	own      *Domain
	carriers []guardCarrier
	collapse func(hyps []Term) prop.Rewrite
}

// settled is `Γ ⊢ goal` for Γ among hyps, with the first unsettled
// comparison settled — a fact of the hypotheses where its carrier
// decides it, the hypothesis of an arm each way where it does not — and
// goal proved under the hypotheses so enlarged. A comparison goal holds
// folds goal, which is read again at once (read). One a hypothesis
// holds leaves goal as it reads, so the hypotheses' other comparisons
// are settled first and goal read once, after the last. ok=false where
// no comparison is left to settle.
func (g guardReading) settled(hyps []Term, goal Term) (*prop.PropWrapper, bool) {
	a, carrier, inGoal, more := g.next(hyps, goal)
	if !more {
		return nil, false
	}
	read := func(h []Term) (*prop.PropWrapper, bool) {
		if !inGoal {
			if _, _, _, more := g.next(h, goal); more {
				return g.settled(h, goal)
			}
		}
		return g.read(h, goal)
	}
	no := not(a)
	_, bridge, compared := carrier.complement(a) // {¬a} ⊢ the comparison ¬a is
	if w, ok := carrier.decide(hyps, a); ok {
		if prop.Rhs(w).Equals(prop.T) {
			return enrichAndCut(read, hyps, []*prop.PropWrapper{iffTrueElim(w)}) // Γ ⊢ a
		}
		denial := prop.BooleanThms["p ⇔ ⊥"](a).EqMP(w) // Γ ⊢ ¬a
		facts := []*prop.PropWrapper{denial}
		if compared {
			facts = append(facts, prop.WrapProp(denial.MaybeDeriveTrans(bridge))) // Γ ⊢ the comparison
		}
		return enrichAndCut(read, hyps, facts)
	}
	denied := []*prop.PropWrapper{prop.Assume(no)}
	if compared {
		denied = append(denied, bridge)
	}
	return splitByCases(splittableAtom{
		atom:      a,
		disjProof: prop.ExcludedMiddle(a), // a ∨ ¬a
		branches: [2]splitBranch{
			{guard: a, facts: []*prop.PropWrapper{prop.Assume(a)}},
			{guard: no, facts: denied},
		},
	}, hyps, goal, read)
}

// read is `Γ ⊢ goal` for Γ among hyps, goal as the collapse rewrite
// reads it under hyps: proved where that is ⊤, refused where it is ⊥,
// and otherwise what is left of goal — the CONDs the settled
// comparisons decide folded away — proved with its next comparison
// settled, or, where none is left, at the definitions hyps hold.
func (g guardReading) read(hyps []Term, goal Term) (*prop.PropWrapper, bool) {
	w := g.collapse(hyps)(goal) // Γ ⊢ goal = left
	left := goal
	if w != nil {
		left = prop.Rhs(w)
		switch {
		case left.Equals(prop.T):
			return iffTrueElim(w), true
		case left.Equals(prop.F):
			return nil, false
		}
	}
	prove := g.atDefinitions
	if _, _, _, more := g.next(hyps, left); more {
		prove = g.settled
	}
	proof, ok := prove(hyps, left)
	if !ok {
		return nil, false
	}
	if w == nil {
		return proof, true
	}
	return prop.WrapProp(w.EqSym().EqMP(proof)), true
}

// atDefinitions is `Γ ⊢ goal` for Γ among hyps, with goal and hyps read
// at the definitions hyps hold (readAtDefinitions) — the definitions'
// own equations left out, the variables they defined being gone — and
// goal read ⊤ there by the collapse rewrite. ok=false where hyps hold no
// definition, and where goal does not read ⊤.
func (g guardReading) atDefinitions(hyps []Term, goal Term) (*prop.PropWrapper, bool) {
	defs := readAtDefinitions(hyps, g.policy, nil)
	if defs == nil {
		return nil, false
	}
	target := goal
	reading := defs.target(goal) // {definitions} ⊢ goal = target
	if reading != nil {
		target = prop.Rhs(reading)
	}
	var read []Term
	var bridges []*prop.PropWrapper // {hyps[j], definitions} ⊢ read[j]
	for j := range hyps {
		if !defs.defines[j] {
			read = append(read, defs.read[j])
			bridges = append(bridges, defs.bridges[j])
		}
	}
	w := g.collapse(read)(target)
	if w == nil || !prop.Rhs(w).Equals(prop.T) {
		return nil, false
	}
	proof := iffTrueElim(bridgeBackHyps(w, bridges)) // Γ ⊢ target
	if reading != nil {
		proof = reading.EqSym().EqMP(proof)
	}
	return proof, true
}

// next is the first comparison to settle: an atom that one of the other
// carriers reads, in the condition of a COND in sight, that no
// hypothesis states or denies. In sight are the CONDs goal holds and
// then those of own's carrier that hyps hold, outside a binder; inGoal
// says which. A condition's atoms are taken in the order it spells them
// (guardAtoms).
func (g guardReading) next(hyps []Term, goal Term) (a Term, carrier guardCarrier, inGoal, ok bool) {
	isCond := func(t Term) bool {
		_, _, _, ok := ext.MatchesCond(t)
		return ok
	}
	first := func(conds []Term) bool {
		for _, c := range conds {
			guard, _, _, _ := ext.MatchesCond(c)
			for atom := range guardAtoms(guard) {
				i := slices.IndexFunc(g.carriers, func(carrier guardCarrier) bool { return carrier.reads(atom) })
				if i < 0 || slices.ContainsFunc(hyps, func(h Term) bool { return settles(h, atom) }) {
					continue
				}
				a, carrier = atom, g.carriers[i]
				return true
			}
		}
		return false
	}
	if first(collectBinderFreeSubterms([]Term{goal}, isCond)) {
		return a, carrier, true, true
	}
	if first(collectBinderFreeSubterms(hyps, func(t Term) bool { return isCond(t) && g.own.isElem(t) })) {
		return a, carrier, false, true
	}
	return nil, guardCarrier{}, false, false
}

// settles reports whether the hypothesis h is the atom a or its negation.
func settles(h, a Term) bool {
	if inner := prop.MatchesNOT(h); inner != nil {
		return inner.AlphaEquals(a)
	}
	return h.AlphaEquals(a)
}
