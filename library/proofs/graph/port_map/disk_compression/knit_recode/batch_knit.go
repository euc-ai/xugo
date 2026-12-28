package knit_recode

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/initial_kit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchKnitRecoded — the initial kit of a batch of slabs with its sockets on pairs of numbers:
// BatchKnit's kit, the sockets of each slab coded beside their reverses by numbers. The coded
// records of a slab are still a knit (KnitRecode), a set of them is a configuration for the
// coded sockets exactly when it is one for the sockets (ConfigurationsRecode), and so the tuples
// of configurations, their sizes and their weights are those of BatchKnit.
var BatchKnitRecoded = batchKnitRecodedThm{family.Add(registry.ProofEntry{
	Name: "BatchKnitRecoded",
	Key:  "prop_520bfd2ab034ad3a",
	Build: family.Theorem(Statement{
		Binders: "∀K w:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int).",
		Hypotheses: []string{
			"disk_batch(K, w, I, s, F)",
		},
		Conclusion: "∃r:(num → num). " +
			"∃τ β:(num → num → num). " +
			"∃κ:(num → num → num → prod(num, num)). " +
			"∃g:(num → num → int). " +
			"    (∀q:num. " +
			"        q ∈ I ⇒ " +
			"        disk_knit({j:num | j < r(q)}, s(q), τ(q), κ(q)) ∧ " +
			"        r(q) ≤ (K + s(q)) * (2 ^ w + 2) ^ 4 ∧ " +
			"        (∀j:num. j < r(q) ⇒ β(q, j) < 2 ∧ τ(q, j) ≤ s(q) ∧ |g(q, j)| ≤ int_of_num(2 ^ w))) ∧ " +
			"    (∀q:num. ∀y:(num → num). ∀S:set(num). " +
			"        q ∈ I ∧ " +
			"        (∀k:num. k < s(q) ⇒ y(k) < 2) ∧ " +
			"        S ∈ disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), κ(q), y) ⇒ " +
			"        card(S) ≤ K + s(q)) ∧ " +
			"    (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). " +
			"        finite(J) ∧ image(a, J) ⊆ I ∧ (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ⇒ " +
			"        (∀C:(num → set(num)). " +
			"            C ∈ «tuples»(r, κ, τ, β, J, a, x) ⇒ (∀i:num. i ∈ J ⇒ card(C(i)) ≤ K + s(a(i)))) ∧ " +
			"        Σ_{C∈«tuples»(r, κ, τ, β, J, a, x)} real_of_int(Π_{i∈J} Π_{j∈C(i)} g(a(i), j)) = " +
			"        Π_{i∈J} real_of_int(F(a(i), x(i))))",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "λr:(num → num). " +
				"λκ:(num → num → num → prod(num, num)). " +
				"λτ:(num → num → num). " +
				"λβ:(num → num → num). " +
				"λJ:set(num). " +
				"λa:(num → num). " +
				"λx:(num → num → num). " +
				"    indexed_functions(J, " +
				"        λi:num. ∅, " +
				"        λi:num. " +
				"            disk_configurations({j:num | j < r(a(i))}, " +
				"                s(a(i)), " +
				"                τ(a(i)), " +
				"                β(a(i)), " +
				"                κ(a(i)), " +
				"                x(i)))"},
			// The entries below are read by the proof's claims only: ν is the coding it chooses.
			{Name: "slab sockets", Text: "λq:num. " +
				"    {κ(q, j, p) | j:num, p:num | j ∈ {i:num | i < r(q)} ∧ p < 4} ∪ " +
				"    {pair_swap(κ(q, j, p)) | j:num, p:num | j ∈ {i:num | i < r(q)} ∧ p < 4}"},
			{Name: "coded", Text: "λq:num. λj:num. λp:num. (ν(q, κ(q, j, p)), ν(q, pair_swap(κ(q, j, p))))"},
			{Name: "slab configurations", Text: "λq:num. λy:(num → num). " +
				"    disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), κ(q), y)"},
		},
	},
		func(
			arg *Argument,
			K, w *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			F *Arrow2[Nat, Fun[Nat, Nat], Int],
			batch Fact,
		) {
			r, τ, β, _, g, kit := arg.Unpack5As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], Fun3[Nat, Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]], Fun2[Nat, Nat, Int]](
				GroupPremises(batch, At(initial_kit.BatchKnit, K, w, I, s, F)),
				"r",
				"τ",
				"β",
				"κ",
				"g")
			parts := arg.Conjuncts(
				kit,
				"the records of each slab form a knit with their "+
					"bounds and configurations of at most K + s(q) records",
				"and the tuples of configurations have their sizes and weigh the product of the values")
			slabs, bundles := parts[0], parts[1]
			each := arg.Have(
				"the sockets of a slab's records and their reverses are coded one-to-one by numbers",
				"∀q:num. ∃n:(prod(prod(prod(num, num), num), prod(prod(num, num), num)) → num). "+
					"    injective_on(«slab sockets»(q), n)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("q")
					records := b.TermAs[Set[Nat]]("{i:num | i < r(q)}")
					b.Show(
						"the records of the slab are finitely many (SocketPairCodes)",
						By(
							num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("r(q)")),
							set_order.SubsetRefl.At(records),
							At(
								knit_reset.SocketPairCodes,
								records,
								records,
								b.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]]]("κ(q)"))))
				}))
			_, codes := arg.ObtainAs[Fun2[Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]], Nat]](
				"choose a coding ν(q) for each slab q",
				"∃ν:(num → prod(prod(prod(num, num), num), prod(prod(num, num), num)) → num). ∀q:num. "+
					"    injective_on(«slab sockets»(q), ν(q))",
				By(each))
			same := arg.Have(
				"the configurations of a slab for the coded sockets are its configurations for the sockets",
				"∀q:num. ∀y:(num → num). "+
					"    disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), «coded»(q), y) = "+
					"    «slab configurations»(q, y)",
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					b.FixAs[Fun[Nat, Nat]]("y")
					records := b.TermAs[Set[Nat]]("{j:num | j < r(q)}")
					pointwise := b.Have(
						"a set of records is a configuration for the coded sockets exactly when it is one for the sockets",
						"∀S:set(num). "+
							"    S ∈ disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), «coded»(q), y) ⇔ "+
							"    S ∈ «slab configurations»(q, y)",
						Derive(func(e *Argument) {
							S := e.FixAs[Set[Nat]]("S")
							recoded := e.Have(
								"a set of records of the slab balances on the coded sockets "+
									"exactly when it balances on the sockets (ConfigurationsRecode)",
								Statement{
									Hypotheses: []string{
										"S ⊆ {j:num | j < r(q)}",
									},
									Conclusion: "disk_balanced(S, «coded»(q), λj:num. 1) ⇔ disk_balanced(S, κ(q), λj:num. 1)",
								},
								By(
									codes.At(q),
									ConfigurationsRecode.At(
										records,
										S,
										e.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]]]("κ(q)"),
										e.TermAs[Fun[Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]], Nat]]("ν(q)"))))
							e.Show(
								"and the other clauses of a configuration are the same",
								BySets(recoded))
						}))
					b.Show(
						"so the two sets of configurations have the same members",
						By(
							pointwise,
							set_basic.Extension.At(
								b.TermAs[Set[Set[Nat]]]("disk_configurations({j:num | j < r(q)}, s(q), τ(q), β(q), «coded»(q), y)"),
								b.TermAs[Set[Set[Nat]]]("«slab configurations»(q, y)"))))
				}))
			arg.Take(r)
			arg.Take(τ)
			arg.Take(β)
			arg.Take(arg.TermAs[Fun3[Nat, Nat, Nat, Prod[Nat, Nat]]]("«coded»"))
			arg.Take(g)
			arg.Show(
				"the kit of BatchKnit with its sockets coded is a kit with sockets on pairs of numbers",
				SplitConjAll(
					Case(
						"the coded records of a slab are a knit, with the bounds of the kit",
						Derive(func(b *Argument) {
							q := b.FixAs[Nat]("q")
							inI := b.Assume()
							b.Show(
								"recoding keeps a knit (KnitRecode)",
								By(
									inI,
									slabs.At(q),
									codes.At(q),
									KnitRecode.At(
										b.TermAs[Set[Nat]]("{j:num | j < r(q)}"),
										s.Apply(q),
										b.TermAs[Fun[Nat, Nat]]("τ(q)"),
										b.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]]]("κ(q)"),
										b.TermAs[Fun[Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]], Nat]]("ν(q)"))))
						})),
					Case(
						"a configuration of a slab at an input of bits has at most K + s(q) records",
						Derive(func(b *Argument) {
							q := b.FixAs[Nat]("q")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							b.FixAs[Set[Nat]]("S")
							given := b.Conjuncts(
								b.Assume(),
								"q is a slab of the batch",
								"y is an input of bits",
								"and S is a configuration of q for the coded sockets")
							inI, bits, configured := given[0], given[1], given[2]
							b.Show(
								"it is a configuration for the sockets, which BatchKnit bounds",
								By(inI, bits, configured, same.At(q, y), slabs.At(q)))
						})),
					Case(
						"the tuples of configurations are those of BatchKnit, with their sizes and their weights",
						Derive(func(b *Argument) {
							J := b.FixAs[Set[Nat]]("J")
							slabOf := b.FixAs[Fun[Nat, Nat]]("a")
							x := b.FixAs[Fun2[Nat, Nat, Nat]]("x")
							occurrences := b.Assume()
							tuples := b.Have(
								"a tuple of configurations for the coded sockets is one for the sockets",
								"indexed_functions(J, "+
									"    λi:num. ∅, "+
									"    λi:num. "+
									"        disk_configurations({j:num | j < r(a(i))}, "+
									"            s(a(i)), "+
									"            τ(a(i)), "+
									"            β(a(i)), "+
									"            «coded»(a(i)), "+
									"            x(i))) = "+
									"indexed_functions(J, λi:num. ∅, λi:num. «slab configurations»(a(i), x(i)))",
								By(
									same,
									indexed_functions.IndexedFunctionsCongruence.At(
										J,
										b.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅"),
										b.TermAs[Fun[Nat, Set[Set[Nat]]]](
											"λi:num. "+
												"    disk_configurations({j:num | j < r(a(i))}, s(a(i)), τ(a(i)), β(a(i)), «coded»(a(i)), x(i))"),
										b.TermAs[Fun[Nat, Set[Set[Nat]]]]("λi:num. «slab configurations»(a(i), x(i))"))))
							b.Do(tuples.Rw())
							b.Show(
								"and these have the sizes and the weights of BatchKnit",
								By(occurrences, bundles.At(J, slabOf, x)))
						}))))
		}),
})}
