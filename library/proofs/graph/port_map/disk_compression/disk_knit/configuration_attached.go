package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationAttached — for a knit of every slab an occurrence reads, with its letters, a
// tuple of configurations, one for each occurrence and empty elsewhere, of at most M records in all
// is attached through its rows of indicators. Each row is the indicator of a configuration, so it
// satisfies the letters of its slab (AttachedConfiguration); the rows add up to the sizes of the
// sets (ConfigurationRows), and a configuration taking a record makes M at least one.
var ConfigurationAttached = configurationAttachedThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationAttached",
	Key:  "prop_8d7becb6b58ec2a8",
	Build: family.Theorem(Statement{
		Binders: "∀W M:num. " +
			"∀s r:(num → num). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x t β:(num → num → num). " +
			"∀κ:(num → num → num → prod(B, B)). " +
			"∀ν:(num → prod(B, B) → num). " +
			"∀C:(num → set(num)).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. i ∈ J ⇒ disk_knit({j:num | j < r(a(i))}, s(a(i)), t(a(i)), κ(a(i)))",
			"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
			"∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ β(a(i), j) < 2",
			"∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2",
			"∀i:num. i ∈ J ⇒ injective_on(«sockets»(a(i)), ν(a(i)))",
			"∀i:num. ∀k:prod(B, B). i ∈ J ∧ k ∈ «sockets»(a(i)) ⇒ ν(a(i), k) < 2 ^ W",
			"C ∈ indexed_functions(J, λi:num. ∅, «configuration»)",
			"Σ_{i∈J} card(C(i)) ≤ M",
		},
		Conclusion: "disk_attached(W, " +
			"    M, " +
			"    s, " +
			"    r, " +
			"    «socket letters», " +
			"    «terminal letters», " +
			"    J, " +
			"    a, " +
			"    x, " +
			"    λi:num. λj:num. bit_value(j ∈ C(i)))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λq:num. " +
				"    {κ(q, j, p) | j:num, p:num | j < r(q) ∧ p < 4} ∪ " +
				"    {pair_swap(κ(q, j, p)) | j:num, p:num | j < r(q) ∧ p < 4}"},
			{Name: "socket letters", Text: "λq:num. λj:num. λℓ:num. socket_letter(κ(q), ν(q), j, ℓ)"},
			{Name: "terminal letters", Text: "λq:num. λj:num. λk:num. terminal_letter(t(q), β(q), j, k)"},
			{Name: "configuration", Text: "λi:num. " +
				"    disk_configurations({j:num | j < r(a(i))}, s(a(i)), t(a(i)), β(a(i)), κ(a(i)), x(i))"},
		},
	},
		func(
			arg *Argument,
			W, M *Expr[Nat],
			s, r *Arrow[Nat, Nat],
			J *Expr[Set[Nat]],
			a *Arrow[Nat, Nat],
			x, t, β *Arrow2[Nat, Nat, Nat],
			κ *Expr[Fun3[Nat, Nat, Nat, Prod[B, B]]],
			ν *Arrow2[Nat, Prod[B, B], Nat],
			C *Arrow[Nat, Set[Nat]],
			finite, knits, positive, bits, inputs, oneToOne, coded, tuple, total Fact,
		) {
			none := arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅")
			configurations := arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("«configuration»")
			configured := arg.Have(
				"the set of each occurrence is a configuration of its slab",
				"∀i:num. i ∈ J ⇒ C(i) ∈ «configuration»(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					occurs := b.Assume()
					b.Show(
						"a coordinate of the tuple at an occurrence",
						By(occurs, tuple, indexed_functions.IndexedFunctionsCoordinate.At(J, none, configurations, i, C)))
				}))
			empty := arg.Have(
				"off the occurrences the sets are empty",
				"∀i:num. ¬(i ∈ J) ⇒ C(i) = ∅",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					outside := b.Assume()
					b.Show(
						"a coordinate of the tuple off the occurrences",
						By(outside, tuple, indexed_functions.IndexedFunctionsInactive.At(J, none, configurations, i, C)))
				}))
			inside := arg.Have(
				"each set takes records of its slab",
				"∀i:num. i ∈ J ⇒ C(i) ⊆ {j:num | j < r(a(i))}",
				BySets(configured))
			rows := arg.Conjuncts(
				GroupPremises(inside, At(ConfigurationRows, J, r, a, C)),
				"the record sums of the rows are those of the sets",
				"so are their products of powers",
				"and the rows add up to the sizes of the sets")
			atMost := arg.Have(
				"a taken record is one of at most M",
				"∀i j:num. i ∈ J ∧ j ∈ C(i) ⇒ 1 ≤ M",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					taken := b.Assume()
					finiteSet := b.Have(
						"C(i) is finite",
						"finite(C(i))",
						By(
							GroupPremises(taken, inside.At(i)),
							num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("r(a(i))")),
							finite_set.FiniteSubset))
					single := b.Have(
						"{j} lies in C(i)",
						"{j} ⊆ C(i)",
						BySets(taken))
					b.Show(
						"C(i) has at least the one record, and its size is part of the total",
						ByArith(
							total,
							cardinality.CardSing.At(j),
							cardinality.CardSubset.At(b.TermAs[Set[Nat]]("{j}"), b.TermAs[Set[Nat]]("C(i)")),
							finiteSet,
							single,
							GroupPremises(
								finite,
								taken,
								nat_sum.TermLeSum.At(b.TermAs[Fun[Nat, Nat]]("λi:num. card(C(i))"), J, i))))
				}))
			entries := arg.Have(
				"the rows are 1 on the sets and 0 elsewhere, within M",
				"(∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ bit_value(j ∈ C(i)) ≤ M) ∧ "+
					"(∀i j:num. i ∈ J ∧ ¬(j < r(a(i))) ⇒ bit_value(j ∈ C(i)) = 0) ∧ "+
					"(∀i j:num. ¬(i ∈ J) ⇒ bit_value(j ∈ C(i)) = 0)",
				SplitConjAll(
					Case(
						"on its records an occurrence's row is at most M",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							record := b.Assume()
							b.Cases(b.TermAs[Bool]("j ∈ C(i)"))
							b.When(
								"a taken record counts 1, and M is at least 1",
								func(d *Argument, member Fact) {
									d.Show(
										"1 ≤ M",
										ByArith(GroupPremises(record, member, atMost.At(i, j)), member, machine_word.BitValueDef))
								})
							b.Otherwise(
								"a record not taken counts 0",
								func(d *Argument, outside Fact) {
									d.Show(
										"0 ≤ M",
										ByArith(outside, machine_word.BitValueDef))
								})
						})),
					Case(
						"past its records the row is 0",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.FixAs[Nat]("j")
							past := b.Assume()
							notTaken := b.Have(
								"a record past those of the slab is not taken",
								"¬(j ∈ C(i))",
								BySets(GroupPremises(past, inside.At(i)), past))
							b.Show(
								"so it counts 0",
								ByArith(notTaken, machine_word.BitValueDef))
						})),
					Case(
						"off the occurrences the row is 0",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.FixAs[Nat]("j")
							outside := b.Assume()
							notTaken := b.Have(
								"the set of a non-occurrence is empty",
								"¬(j ∈ C(i))",
								BySets(GroupPremises(outside, empty.At(i))))
							b.Show(
								"so it counts 0",
								ByArith(notTaken, machine_word.BitValueDef))
						}))))
			// The row of an occurrence is the indicator of a configuration of its slab, so it satisfies
			// the letters of that slab.
			rowLetters := func(b *Argument) {
				i := b.FixAs[Nat]("i")
				occurs := b.Assume()
				b.Show(
					"its row is the indicator of a configuration",
					By(
						occurs,
						knits,
						positive,
						bits,
						inputs,
						oneToOne,
						coded,
						GroupPremises(occurs, configured.At(i)),
						GroupPremises(occurs, inside.At(i)),
						At(
							AttachedConfiguration,
							b.TermAs[Nat]("r(a(i))"),
							b.TermAs[Nat]("s(a(i))"),
							W,
							b.TermAs[Fun[Nat, Nat]]("t(a(i))"),
							b.TermAs[Fun[Nat, Nat]]("β(a(i))"),
							b.TermAs[Fun[Nat, Nat]]("x(i)"),
							b.TermAs[Fun[Nat, Nat]]("λj:num. bit_value(j ∈ C(i))"),
							b.TermAs[Fun2[Nat, Nat, Prod[B, B]]]("κ(a(i))"),
							b.TermAs[Fun[Prod[B, B], Nat]]("ν(a(i))"),
							b.TermAs[Set[Nat]]("C(i)"))))
			}
			arg.Do(Simp(Fwd(DiskAttachedDef)))
			arg.Show(
				"the rows are attached",
				SplitConjAll(
					Case(
						"they are indexed by the occurrences, each entry at most M",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(entries)),
					Case(
						"they add up to at most M",
						By(rows[2], total)),
					Case(
						"each row satisfies the socket letters of its slab",
						Derive(rowLetters)),
					Case(
						"and the terminal letters",
						Derive(rowLetters))))
		}),
})}
