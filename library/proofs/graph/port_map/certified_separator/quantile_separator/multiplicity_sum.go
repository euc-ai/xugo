package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// MultiplicitySum — the multiplicities from the key κ to the keys of a set K
// add up to the number of darts from κ whose far key lies in K: each such dart
// has exactly one far key, and the darts towards a key j number its
// multiplicity.
var MultiplicitySum = multiplicitySumThm{family.Add(registry.ProofEntry{
	Name: "MultiplicitySum",
	Key:  "prop_67abdab3b9103cb6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀K:set(num). " +
			"∀κ:num.",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "sum(K, port_multiplicity(V, σ, q, κ)) = card(«towards»)",
		Abbrev: Abbrev{
			{Name: "towards", Text: "{d:prod(num, num) | " +
				"    d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) ∈ K}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, Nat],
		K *Expr[Set[Nat]],
		κ *Expr[Nat],
		portMap Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes what is not a dart",
			"σ is an involution of the darts")
		darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
		finite := a.Have(
			"the darts counted are finitely many",
			"finite(«towards»)",
			By(
				parts[0],
				port_map.PortDartsFinite.At(V),
				finite_set.FiniteRestrict.At(
					darts,
					a.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = κ ∧ q(fst(σ(d))) ∈ K"))))
		farKey := a.Have(
			"each of them has exactly one far key in K",
			"∀d:prod(num, num). d ∈ «towards» ⇒ ∃!j:num. j ∈ K ∧ q(fst(σ(d))) = j",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, Nat]]("d")
				counted := b.Assume()
				b.Take(b.TermAs[Nat]("q(fst(σ(d)))"))
				b.Show(
					"its far key",
					By(counted))
			}))
		fibres := a.Have(
			"the darts towards a key j of K number the multiplicity of j",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ K"},
				Conclusion: "has_size({d:prod(num, num) | d ∈ «towards» ∧ q(fst(σ(d))) = j}, " +
					"    port_multiplicity(V, σ, q, κ, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inK := b.Assume()
				same := b.Have(
					"they are the darts from κ to j",
					"{d:prod(num, num) | d ∈ «towards» ∧ q(fst(σ(d))) = j} = "+
						"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) = j}",
					BySets(inK))
				pair := b.TermAs[Set[Prod[Nat, Nat]]](
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) = j}")
				finitePair := b.Have(
					"they are finitely many",
					"finite({d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(d)) = κ ∧ q(fst(σ(d))) = j})",
					By(
						parts[0],
						port_map.PortDartsFinite.At(V),
						finite_set.FiniteRestrict.At(
							darts,
							b.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). q(fst(d)) = κ ∧ q(fst(σ(d))) = j"))))
				b.Show(
					"a finite set has its number of elements",
					same.Rw(),
					By(
						finitePair,
						certified_separator.PortMultiplicityDef.At(V, σ, q, κ, j),
						cardinality.FiniteHasSize.At(pair)))
			}))
		a.Show(
			"the darts add up over the far keys",
			By(
				finite,
				fibres,
				farKey,
				nat_sum.CardByFibres.At(
					a.TermAs[Set[Prod[Nat, Nat]]]("«towards»"),
					K,
					a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). λj:num. q(fst(σ(d))) = j"),
					a.TermAs[Fun[Nat, Nat]]("port_multiplicity(V, σ, q, κ)"))))
	}),
})}
