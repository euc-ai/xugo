package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// AttachedTuple — for a knit of every slab an occurrence reads, with its letters, every
// attached row of multiplicities is the tuple of indicators of configurations, one for each
// occurrence and empty elsewhere: C(i) is the set of records the row of i takes. The letters of a
// row take no record twice (AttachedRow), so the row is the indicator of C(i), and an indicator row
// satisfying the letters is the row of a configuration (AttachedConfiguration). Off the occurrences,
// and past the records of a slab, an attached row is 0.
var AttachedTuple = attachedTupleThm{family.Add(registry.ProofEntry{
	Name: "AttachedTuple",
	Key:  "prop_e16e6ad390a48d73",
	Build: family.Theorem(Statement{
		Binders: "∀W M:num. " +
			"∀s r:(num → num). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x t β:(num → num → num). " +
			"∀κ:(num → num → num → prod(B, B)). " +
			"∀ν:(num → prod(B, B) → num). " +
			"∀m:(num → num → num).",
		Hypotheses: []string{
			"∀i:num. i ∈ J ⇒ disk_knit({j:num | j < r(a(i))}, s(a(i)), t(a(i)), κ(a(i)))",
			"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
			"∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ β(a(i), j) < 2",
			"∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2",
			"∀i:num. i ∈ J ⇒ injective_on(«sockets»(a(i)), ν(a(i)))",
			"∀i:num. ∀k:prod(B, B). i ∈ J ∧ k ∈ «sockets»(a(i)) ⇒ ν(a(i), k) < 2 ^ W",
			"disk_attached(W, M, s, r, «socket letters», «terminal letters», J, a, x, m)",
		},
		Conclusion: "∃C:(num → set(num)). " +
			"    C ∈ indexed_functions(J, λi:num. ∅, «configuration») ∧ " +
			"    m = (λi:num. λj:num. bit_value(j ∈ C(i)))",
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
			m *Arrow2[Nat, Nat, Nat],
			knits, positive, bits, inputs, oneToOne, coded, attached Fact,
		) {
			row := arg.Conjuncts(
				arg.Simplified(attached, Fwd(DiskAttachedDef)),
				"the rows are indexed by the occurrences, within M",
				"they add up to at most M",
				"each row satisfies the socket letters of its slab",
				"and the terminal letters")
			indexed := arg.Conjuncts(
				arg.Unfolded(row[0], indexed_functions.IndexedFunctionsDef),
				"the row of an occurrence is within M on its records and 0 past them",
				"off the occurrences the row is 0")
			zero := arg.Have(
				"an attached row is 0 past the records of its slab and off the occurrences",
				"∀i j:num. ¬(i ∈ J ∧ j < r(a(i))) ⇒ m(i, j) = 0",
				BySets(indexed[0], indexed[1]))
			C, sets := arg.LetAs[Fun[Nat, Set[Nat]]]("C", "λi:num. {j:num | j < r(a(i)) ∧ m(i, j) = 1}")
			arg.Take(C)
			takenOnce := arg.Have(
				"the row of an occurrence takes no record twice",
				"∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ m(i, j) ≤ 1",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					record := b.Assume()
					read := b.Have(
						"its letters make it a balanced row with one root",
						"(∀j:num. j < r(a(i)) ⇒ m(i, j) ≤ 1) ∧ "+
							"disk_balanced({j:num | j < r(a(i))}, κ(a(i)), m(i)) ∧ "+
							"Σ_{j∈{j:num | j < r(a(i)) ∧ t(a(i), j) = 1}} m(i, j) = 1 ∧ "+
							"(∀j z:num. j < r(a(i)) ∧ 0 < m(i, j) ∧ z < s(a(i)) ∧ t(a(i), j) = z + 1 ⇒ β(a(i), j) = x(i, z))",
						By(
							record,
							knits,
							positive,
							bits,
							inputs,
							oneToOne,
							coded,
							row[2],
							row[3],
							At(
								AttachedRow,
								b.TermAs[Nat]("r(a(i))"),
								b.TermAs[Nat]("s(a(i))"),
								W,
								b.TermAs[Fun[Nat, Nat]]("t(a(i))"),
								b.TermAs[Fun[Nat, Nat]]("β(a(i))"),
								b.TermAs[Fun[Nat, Nat]]("x(i)"),
								b.TermAs[Fun[Nat, Nat]]("m(i)"),
								b.TermAs[Fun2[Nat, Nat, Prod[B, B]]]("κ(a(i))"),
								b.TermAs[Fun[Prod[B, B], Nat]]("ν(a(i))"))))
					b.Show(
						"in particular at the record j",
						By(read, record))
				}))
			indicator := arg.Have(
				"so the row of an occurrence is the indicator of the records it takes",
				"∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ m(i, j) = bit_value(j ∈ C(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					record := b.Assume()
					membership := b.Have(
						"j is taken exactly when the row takes it once",
						"j ∈ C(i) ⇔ m(i, j) = 1",
						BySets(sets, record))
					b.Cases(b.TermAs[Bool]("m(i, j) = 1"))
					b.When(
						"a record taken once is in C(i)",
						func(d *Argument, once Fact) {
							d.Show(
								"its indicator is 1",
								ByArith(once, GroupPremises(membership, once), machine_word.BitValueDef))
						})
					b.Otherwise(
						"a record not taken once is not taken at all",
						func(d *Argument, notOnce Fact) {
							d.Show(
								"its indicator is 0",
								ByArith(notOnce, membership, GroupPremises(record, takenOnce.At(i, j)), machine_word.BitValueDef))
						})
				}))
			configured := arg.Have(
				"the set of an occurrence is a configuration of its slab",
				"∀i:num. i ∈ J ⇒ C(i) ∈ «configuration»(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					occurs := b.Assume()
					inside := b.Have(
						"it takes records of its slab",
						"C(i) ⊆ {j:num | j < r(a(i))}",
						BySets(sets))
					letters := b.Have(
						"the row of i satisfies the letters of its slab",
						"(∀ℓ:num. "+
							"    ℓ < 2 ^ W ⇒ "+
							"    Σ_{j<r(a(i))} int_of_num(m(i, j)) * socket_letter(κ(a(i)), ν(a(i)), j, ℓ) = "+
							"    int_of_num(0)) ∧ "+
							"(∀k:num. "+
							"    k < 2 * s(a(i)) ⇒ "+
							"    Σ_{j<r(a(i))} int_of_num(m(i, j)) * terminal_letter(t(a(i)), β(a(i)), j, k) = "+
							"    int_of_num(bit_value(rem(k, 2) = x(i, div(k, 2)))))",
						By(occurs, row[2], row[3]))
					b.Show(
						"its row is its indicator, so its letters make it a configuration",
						By(
							inside,
							letters,
							occurs,
							knits,
							positive,
							bits,
							inputs,
							oneToOne,
							coded,
							indicator,
							At(
								AttachedConfiguration,
								b.TermAs[Nat]("r(a(i))"),
								b.TermAs[Nat]("s(a(i))"),
								W,
								b.TermAs[Fun[Nat, Nat]]("t(a(i))"),
								b.TermAs[Fun[Nat, Nat]]("β(a(i))"),
								b.TermAs[Fun[Nat, Nat]]("x(i)"),
								b.TermAs[Fun[Nat, Nat]]("m(i)"),
								b.TermAs[Fun2[Nat, Nat, Prod[B, B]]]("κ(a(i))"),
								b.TermAs[Fun[Prod[B, B], Nat]]("ν(a(i))"),
								b.TermAs[Set[Nat]]("C(i)"))))
				}))
			empty := arg.Have(
				"off the occurrences the row takes nothing",
				"∀i:num. ¬(i ∈ J) ⇒ C(i) = ∅",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					outside := b.Assume()
					b.Show(
						"its row is 0",
						BySets(sets, outside, zero.At(i), nat_arith.OneNotZero))
				}))
			arg.Show(
				"C is a tuple of configurations whose indicators are the row",
				SplitConj(
					Case(
						"the sets of the occurrences are configurations, empty elsewhere",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(configured, empty)),
					Case(
						"the row is the tuple of indicators",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							b.Cases(b.TermAs[Bool]("i ∈ J ∧ j < r(a(i))"))
							b.When(
								"on the records of an occurrence the row is the indicator",
								func(d *Argument, record Fact) {
									d.Show(
										"by the indicator",
										By(GroupPremises(record, indicator.At(i, j))))
								})
							b.Otherwise(
								"elsewhere both are 0",
								func(d *Argument, elsewhere Fact) {
									notTaken := d.Have(
										"j is not taken",
										"¬(j ∈ C(i))",
										BySets(sets, GroupPremises(elsewhere, zero.At(i, j)), nat_arith.OneNotZero))
									d.Show(
										"the row is 0 and so is the indicator",
										ByArith(GroupPremises(elsewhere, zero.At(i, j)), notTaken, machine_word.BitValueDef))
								})
						}))))
		}),
})}
