package next_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// FullRecordFibres — the pairs of a record with one of its states lie over the records, and over
// a record there are as many of them as it has states: a pair over r is r with a state of r, so
// the pairs over r are in the image of the states of r under y ↦ (r, y).
var FullRecordFibres = fullRecordFibresThm{family.Add(registry.ProofEntry{
	Name: "FullRecordFibres",
	Key:  "prop_3d270a70b68dee4f",
	Reading: "Q is a set of records and Φ(r) the set of states of a record r, at " +
		"most b(r) of them. A full record is a record paired with one of its states, " +
		"and the first projection sends it to the record it lies over: these are the " +
		"full records, the map and the fibres that FullRecordCount and NextWell read.",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(A). ∀Φ:(A → set(B)). ∀b:(A → num).",
		Hypotheses: []string{
			"∀r:A. r ∈ Q ⇒ finite(Φ(r)) ∧ card(Φ(r)) ≤ b(r)",
		},
		Conclusion: "image(fst, «pairs») ⊆ Q ∧ " +
			"(∀r:A. " +
			"    r ∈ Q ⇒ " +
			"    finite({q:prod(A, B) | q ∈ «pairs» ∧ fst(q) = r}) ∧ " +
			"    card({q:prod(A, B) | q ∈ «pairs» ∧ fst(q) = r}) ≤ b(r))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{q:prod(A, B) | fst(q) ∈ Q ∧ snd(q) ∈ Φ(fst(q))}"},
		},
	}, func(a *Argument, Q *Expr[Set[A]], Φ *Arrow[A, Set[B]], b *Arrow[A, Nat], counted Fact) {
		a.Show(
			"the pairs lie over the records, with the states of a record as its fibre",
			SplitConj(
				Case(
					"the first component of a pair is a record",
					BySets()),
				Case(
					"a pair over r is r with one of its states",
					Derive(func(p *Argument) {
						r := p.FixAs[A]("r")
						inQ := p.Assume()
						bound := p.TermAs[Nat]("b(r)")
						p.Show(
							"so the pairs over r are in the image of the states of r under y ↦ (r, y)",
							BySets(
								counted.At(r),
								inQ,
								cardinality.BoundedCountOfImage.At(
									p.TermAs[Fun[B, Prod[A, B]]]("λy:B. (r, y)"),
									p.TermAs[Set[B]]("Φ(r)"),
									bound),
								cardinality.BoundedCountOfSubset.At(
									p.TermAs[Set[Prod[A, B]]]("{q:prod(A, B) | q ∈ «pairs» ∧ fst(q) = r}"),
									p.TermAs[Set[Prod[A, B]]]("image(λy:B. (r, y), Φ(r))"),
									bound),
								pairs.PairEta))
					}))))
	}),
})}
