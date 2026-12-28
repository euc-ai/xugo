package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_bundle_round"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// TrimTupleBudget — the budget of a tuple of configurations of copies at the last round: when
// the records of every slab of the batch form a knit, the copies of TrimCopies lie over them,
// and the stage's budget holds for the accepted tuples of configurations of records, an accepted
// tuple U of configurations of copies, each copy charged as its record, takes at most
// N·B(z)·B(1) copies and has an exponent at least −D. At an occurrence the copies of U lie
// one-to-one over a configuration of records (ConfigurationsAbove), with the same exponent and
// the same charges, so the records under U form an accepted tuple Y (BundleTupleImage) with the
// exponent of U; U has as many copies as Y has records, at most the volume of Y, every record
// weighing at least 1 in it, and the last quota is N·B(z)·B(1).
var TrimTupleBudget = trimTupleBudgetThm{family.Add(registry.ProofEntry{
	Name: "TrimTupleBudget",
	Key:  "prop_626cf77b55bfcdd7",
	Reading: "The slabs q ∈ I, their kits Φ(q) and the gate G are those of the stage " +
		"of round T; m, π, γ, ℓ, ν are the copies of TrimCopies at every slab. J, a, x, " +
		"b are a bundle, «copy configurations»(i) the configurations of copies at the " +
		"occurrence i, and «accepted copies» the tuples of them that pass the gate, a " +
		"copy charged as its record, with an exponent at most 0. B(i) = diag_budget(T, i).",
	Build: family.Theorem(Statement{
		Binders: "∀α K T N D z W:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀G:disk_gate. " +
			"∀Φ:(num → disk_slab_kit). " +
			"∀m:(num → num). " +
			"∀π:(num → num → num). " +
			"∀γ:(num → num → int). " +
			"∀ℓ:(num → num → num → num). " +
			"∀ν:(num → prod(prod(num, num), prod(num, num)) → num). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int. " +
			"∀U:(num → set(num)).",
		Hypotheses: []string{
			"0 < α",
			"0 < T",
			"∀q:num. q ∈ I ⇒ disk_knit({j:num | j < Φ(q).size}, s(q), Φ(q).terminal, Φ(q).socket)",
			"∀q:num. " +
				"    q ∈ I ⇒ " +
				"    «trimmed»(W, " +
				"        Φ(q).size, " +
				"        s(q), " +
				"        Φ(q).terminal, " +
				"        Φ(q).socket, " +
				"        Φ(q).weight, " +
				"        m(q), " +
				"        π(q), " +
				"        γ(q), " +
				"        ℓ(q), " +
				"        ν(q))",
			"finite(J)",
			"image(a, J) ⊆ I",
			"∀C:(num → set(num)). " +
				"    C ∈ «kit accepted»(s, G, Φ, J, a, x, b) ⇒ " +
				"    Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ(a(i)).heat(j) ≤ «quota»(α, T, N, z, T) ∧ " +
				"    (0 < T ⇒ -int_of_num(D) ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(j))",
			"U ∈ «accepted copies»",
		},
		Conclusion: "Σ_{i∈J} card(U(i)) ≤ N * diag_budget(T, z) * diag_budget(T, 1) ∧ " +
			"-int_of_num(D) ≤ b + Σ_{i∈J} Σ_{j∈U(i)} Φ(a(i)).exponent(π(a(i), j))",
		Abbrev: Abbrev{
			{Name: "copy configurations", Text: "λi:num. " +
				"    disk_configurations({j:num | j < m(a(i))}, " +
				"        s(a(i)), " +
				"        λj:num. Φ(a(i)).terminal(π(a(i), j)), " +
				"        λj:num. Φ(a(i)).bit(π(a(i), j)), " +
				"        «socket»(Φ(a(i)).socket, π(a(i)), ℓ(a(i))), " +
				"        x(i))"},
			{Name: "accepted copies", Text: "disk_accepted_tuples(J, " +
				"    «copy configurations», " +
				"    λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j)), " +
				"    λi:num. λj:num. Φ(a(i)).charge(π(a(i), j)), " +
				"    G, " +
				"    b)"},
		},
	},
		func(
			arg *Argument,
			α, K, T, N, D, z, W *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			G Term,
			Φ Term,
			m *Arrow[Nat, Nat],
			π *Arrow2[Nat, Nat, Nat],
			γ *Arrow2[Nat, Nat, Int],
			ℓ *Expr[Fun3[Nat, Nat, Nat, Nat]],
			ν *Arrow2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat],
			J *Expr[Set[Nat]],
			a *Arrow[Nat, Nat],
			x *Arrow2[Nat, Nat, Nat],
			b *Expr[Int],
			U *Arrow[Nat, Set[Nat]],
			positive, started, knits, slabs, finite, inside, budget, accepted Fact,
		) {
			occurs := arg.Have(
				"every occurrence reads a slab of the batch",
				"∀i:num. i ∈ J ⇒ a(i) ∈ I",
				BySets(inside))
			lies := arg.Have(
				"a configuration of copies lies one-to-one over a configuration of records",
				Statement{
					Binders: "∀i:num. ∀S:set(num).",
					Hypotheses: []string{
						"i ∈ J",
						"S ∈ «copy configurations»(i)",
					},
					Conclusion: "injective_on(S, π(a(i))) ∧ " +
						"image(π(a(i)), S) ∈ «kit configurations»(s(a(i)), Φ(a(i)), x(i))",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					p.FixAs[Set[Nat]]("S")
					given := p.Conjuncts(
						p.Assume(),
						"i is an occurrence",
						"S is a configuration of copies there")
					occurrence, configured := given[0], given[1]
					slabIn := p.Have(
						"the occurrence reads a slab of the batch",
						"a(i) ∈ I",
						By(occurs.At(i), occurrence))
					slab := slabCopies(p, slabIn, slabs.At(a.Apply(i)))
					over := p.Have(
						"the copies are finitely many and lie over the records",
						"finite({j:num | j < m(a(i))}) ∧ "+
							"image(π(a(i)), {j:num | j < m(a(i))}) ⊆ {j:num | j < Φ(a(i)).size}",
						BySets(slab.over, num_segment.FiniteBelowStrict.At(m.Apply(a.Apply(i)))))
					p.Show(
						"the copies carry the sockets of their records beside a label (ConfigurationsAbove)",
						By(
							GroupPremises(slabIn, knits.At(a.Apply(i))),
							over,
							configured,
							At(
								disk_bundle_round.ConfigurationsAbove,
								p.TermAs[Set[Nat]]("{j:num | j < Φ(a(i)).size}"),
								p.TermAs[Nat]("s(a(i))"),
								p.Term("Φ(a(i)).terminal"),
								p.Term("Φ(a(i)).bit"),
								p.Term("Φ(a(i)).socket"),
								p.TermAs[Set[Nat]]("{j:num | j < m(a(i))}"),
								p.TermAs[Fun[Nat, Nat]]("π(a(i))"),
								p.TermAs[Fun2[Nat, Nat, Nat]]("ℓ(a(i))"),
								p.TermAs[Fun[Nat, Nat]]("x(i)"))))
				}))
			kept := arg.Have(
				"the records under a configuration of copies form "+
					"a configuration with its exponent and its charges",
				Statement{
					Binders: "∀i:num. ∀S:set(num).",
					Hypotheses: []string{
						"i ∈ J",
						"S ∈ «copy configurations»(i)",
					},
					Conclusion: "image(π(a(i)), S) ∈ «kit configurations»(s(a(i)), Φ(a(i)), x(i)) ∧ " +
						"Σ_{q∈image(π(a(i)), S)} Φ(a(i)).exponent(q) = Σ_{j∈S} Φ(a(i)).exponent(π(a(i), j)) ∧ " +
						"(∀k:num. " +
						"    k < G.size ⇒ " +
						"    Σ_{q∈image(π(a(i)), S)} Φ(a(i)).charge(q, k) = Σ_{j∈S} Φ(a(i)).charge(π(a(i), j), k))",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					S := p.FixAs[Set[Nat]]("S")
					given := p.Conjuncts(
						p.Assume(),
						"i is an occurrence",
						"S is a configuration of copies there")
					occurrence, configured := given[0], given[1]
					below := p.Conjuncts(
						GroupPremises(occurrence, configured, lies.At(i, S)),
						"the projection is one-to-one on S",
						"and the records under S form a configuration")
					oneToOne, configuration := below[0], below[1]
					under := p.TermAs[Fun[Nat, Nat]]("π(a(i))")
					p.Show(
						"the image is a configuration, and a sum over the records under S runs over S",
						SplitConjAll(
							Case(
								"the image is a configuration of records",
								By(configuration)),
							Case(
								"its exponent is that of S",
								By(oneToOne, int_sum.Image.At(S, under, p.TermAs[Fun[Nat, Int]]("Φ(a(i)).exponent")))),
							Case(
								"and so is each charge",
								Derive(func(q *Argument) {
									k := q.FixAs[Nat]("k")
									q.Assume()
									q.Show(
										"the charge k",
										By(oneToOne, int_sum.Image.At(S, under, q.TermAs[Fun[Nat, Int]]("λq:num. Φ(a(i)).charge(q, k)"))))
									_ = k
								}))))
				}))
			Y, under := arg.UnpackAs[Fun[Nat, Set[Nat]]](
				GroupPremises(
					kept,
					accepted,
					At(
						disk_bundle_round.BundleTupleImage,
						J,
						arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("«copy configurations»"),
						arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("λi:num. «kit configurations»(s(a(i)), Φ(a(i)), x(i))"),
						arg.TermAs[Fun2[Nat, Set[Nat], Set[Nat]]]("λi:num. λS:set(num). image(π(a(i)), S)"),
						arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j))"),
						arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi:num. λj:num. Φ(a(i)).charge(π(a(i), j))"),
						arg.TermAs[Fun2[Nat, Nat, Int]]("λi:num. Φ(a(i)).exponent"),
						arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi:num. Φ(a(i)).charge"),
						G,
						b,
						U)),
				"Y")
			records := arg.Conjuncts(
				under,
				"the records under U form an accepted tuple Y",
				"at an occurrence Y holds the records under the configuration of U",
				"and Y has the exponent of U")
			acceptedY, readsUnder, sameExponent := records[0], records[1], records[2]
			budgeted := arg.Conjuncts(
				GroupPremises(acceptedY, budget.At(Y)),
				"the volume of Y is within the last quota",
				"and its exponent is at least −D")
			volume, deep := budgeted[0], budgeted[1]
			last := lastQuota(arg, T)
			sizes := arg.Have(
				"at an occurrence U has at most as many copies as the volume of Y",
				"∀i:num. i ∈ J ⇒ card(U(i)) ≤ Σ_{q∈Y(i)} «q»(α, K) ^ Φ(a(i)).heat(q)",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					occurrence := p.Assume()
					at := p.Conjuncts(
						GroupPremises(occurrence, readsUnder.At(i)),
						"Y holds the records under the copies of U",
						"which form a configuration of copies")
					imageOfU, configured := at[0], at[1]
					lying := p.Conjuncts(
						GroupPremises(occurrence, configured, lies.At(i, U.Apply(i))),
						"the projection is one-to-one on the copies of U",
						"and the records under them form a configuration")
					oneToOne := lying[0]
					within := p.Have(
						"the copies of U are copies of the slab",
						"U(i) ⊆ {j:num | j < m(a(i))}",
						BySets(configured))
					finiteC := p.Have(
						"so they are finitely many",
						"finite(U(i))",
						By(
							within,
							num_segment.FiniteBelowStrict.At(m.Apply(a.Apply(i))),
							finite_set.FiniteSubset.At(U.Apply(i), p.TermAs[Set[Nat]]("{j:num | j < m(a(i))}"))))
					under := p.TermAs[Fun[Nat, Nat]]("π(a(i))")
					count := p.Have(
						"Y has as many records as U has copies, finitely many",
						"card(Y(i)) = card(U(i)) ∧ finite(Y(i))",
						By(
							Normalized,
							imageOfU,
							oneToOne,
							finiteC,
							cardinality.CardImageInj.At(under, U.Apply(i)),
							finite_set.FiniteImage.At(under, U.Apply(i))))
					heavy := p.Have(
						"every record weighs at least 1 in the volume",
						"∀q:num. q ∈ Y(i) ⇒ 1 ≤ «q»(α, K) ^ Φ(a(i)).heat(q)",
						Derive(func(q *Argument) {
							q.FixAs[Nat]("q")
							q.Assume()
							q.Show(
								"a power of a positive number is positive",
								ByArith(
									positive,
									nat_order.PowPositive.At(
										q.TermAs[Nat]("«q»(α, K)"), q.TermAs[Nat]("Φ(a(i)).heat(q)"))))
						}))
					p.Show(
						"so the volume of Y is at least its number of records",
						ByArith(
							count,
							heavy,
							nat_sum.SumOfOnes.At(p.TermAs[Set[Nat]]("Y(i)")),
							nat_sum.Monotone.At(
								p.TermAs[Set[Nat]]("Y(i)"),
								p.TermAs[Fun[Nat, Nat]]("λq:num. 1"),
								p.TermAs[Fun[Nat, Nat]]("λq:num. «q»(α, K) ^ Φ(a(i)).heat(q)"))))
				}))
			total := arg.Have(
				"so U takes at most as many copies as the volume of Y",
				"Σ_{i∈J} card(U(i)) ≤ Σ_{i∈J} Σ_{q∈Y(i)} «q»(α, K) ^ Φ(a(i)).heat(q)",
				By(
					finite,
					sizes,
					nat_sum.Monotone.At(
						J,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. card(U(i))"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈Y(i)} «q»(α, K) ^ Φ(a(i)).heat(q)"))))
			arg.Show(
				"the budget of Y is the budget of U",
				SplitConj(
					Case(
						"U takes at most N·B(z)·B(1) copies",
						ByArith(total, volume, last)),
					Case(
						"and its exponent, that of Y, is at least −D",
						ByArith(deep, started, sameExponent))))
		}),
})}
