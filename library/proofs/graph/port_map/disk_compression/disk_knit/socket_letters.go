package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketLetters — with the sockets of r records and their reverses coded one-to-one by letters
// below 2^W, the letter of a socket counting its copies on a record less the copies of its reverse,
// a row m of multiplicities has every letter balanced exactly when every socket is carried, with
// multiplicity, as often as its reverse. Letter c(k) of a socket k sums to the copies of k less
// those of its reverse; a socket that is neither on a record nor the reverse of one is carried
// nowhere, and a letter that codes no socket is zero on every record.
var SocketLetters = socketLettersThm{family.Add(registry.ProofEntry{
	Name: "SocketLetters",
	Key:  "prop_f66eae38c18695df",
	Build: family.Sections(Statement{
		Binders: "∀r W:num. ∀κ:(num → num → prod(B, B)). ∀c:(prod(B, B) → num). ∀m:(num → num).",
		Hypotheses: []string{
			"injective_on(«sockets», c)",
			"∀k:prod(B, B). k ∈ «sockets» ⇒ c(k) < 2 ^ W",
		},
		Conclusion: "(∀ℓ:num. " +
			"    ℓ < 2 ^ W ⇒ Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)) ⇔ " +
			"disk_balanced({j:num | j < r}, κ, m)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "{κ(j, p) | j:num, p:num | j < r ∧ p < 4} ∪ " +
				"{pair_swap(κ(j, p)) | j:num, p:num | j < r ∧ p < 4}"},
		},
	}, socketLettersSections),
})}

func socketLettersSections(ctx *Script, headline string) *GoalStackNode {
	// A sum of multiplicities weighted by a difference of counts is the difference of the weighted
	// counts, read in ℤ.
	difference := ctx.Lemma(Statement{
		Binders: "∀s:set(A). ∀m a b:(A → num).",
		Hypotheses: []string{
			"finite(s)",
		},
		Conclusion: "Σ_{j∈s} int_of_num(m(j)) * (int_of_num(a(j)) - int_of_num(b(j))) = " +
			"int_of_num(Σ_{j∈s} m(j) * a(j)) - int_of_num(Σ_{j∈s} m(j) * b(j))",
	},
		func(arg *Argument, s *Expr[Set[A]], m, a, b *Arrow[A, Nat], finite Fact) {
			pointwise := arg.Have(
				"each term is the difference of the two weighted counts",
				"∀j:A. "+
					"    int_of_num(m(j)) * (int_of_num(a(j)) - int_of_num(b(j))) = "+
					"    int_of_num(m(j) * a(j)) - int_of_num(m(j) * b(j))",
				arg.ForEach(func(j *Expr[A]) Action { return ByArith() }))
			arg.Show(
				"sum the differences",
				By(
					finite,
					pointwise,
					int_sum.Congruence.At(
						s,
						arg.TermAs[Fun[A, Int]]("λj:A. int_of_num(m(j)) * (int_of_num(a(j)) - int_of_num(b(j)))"),
						arg.TermAs[Fun[A, Int]]("λj:A. int_of_num(m(j) * a(j)) - int_of_num(m(j) * b(j))")),
					int_sum.Sub.At(
						s,
						arg.TermAs[Fun[A, Int]]("λj:A. int_of_num(m(j) * a(j))"),
						arg.TermAs[Fun[A, Int]]("λj:A. int_of_num(m(j) * b(j))")),
					int_sum.IntOfNatSum.At(s, arg.TermAs[Fun[A, Nat]]("λj:A. m(j) * a(j)")),
					int_sum.IntOfNatSum.At(s, arg.TermAs[Fun[A, Nat]]("λj:A. m(j) * b(j)"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		r, W *Expr[Nat],
		κ *Arrow2[Nat, Nat, Prod[B, B]],
		c *Arrow[Prod[B, B], Nat],
		m *Arrow[Nat, Nat],
		oneToOne, coded Fact,
	) {
		records := a.TermAs[Set[Nat]]("{j:num | j < r}")
		finite := num_segment.FiniteBelowStrict.At(r)
		carried := a.Have(
			"the sockets of the records and their reverses are sockets",
			"∀j p:num. j < r ∧ p < 4 ⇒ κ(j, p) ∈ «sockets» ∧ pair_swap(κ(j, p)) ∈ «sockets»",
			BySets())
		atSocket := a.Have(
			"the letter of a socket k on record j counts the copies of k less those of its reverse",
			Statement{
				Binders: "∀k:prod(B, B). ∀j:num.",
				Hypotheses: []string{
					"k ∈ «sockets»",
					"j < r",
				},
				Conclusion: "socket_letter(κ, c, j, c(k)) = " +
					"int_of_num(card({p:num | p < 4 ∧ κ(j, p) = k})) - " +
					"int_of_num(card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Prod[B, B]]("k")
				j := b.FixAs[Nat]("j")
				socket := b.Assume()
				injective := b.Unfolded(oneToOne, functions.InjectiveOnDef)
				port := b.Have(
					"at a port of j, the code of the socket or of its reverse "+
						"is that of k only when the socket is k or its reverse",
					Statement{
						Binders: "∀p:num.",
						Hypotheses: []string{
							"p < 4",
						},
						Conclusion: "(c(κ(j, p)) = c(k) ⇔ κ(j, p) = k) ∧ " +
							"(c(pair_swap(κ(j, p))) = c(k) ⇔ κ(j, p) = pair_swap(k))",
					},
					Derive(func(c *Argument) {
						p := c.FixAs[Nat]("p")
						onRecord := c.Assume()
						c.Show(
							"c is one-to-one on the sockets",
							By(
								GroupPremises(socket, onRecord, carried.At(j, p)),
								socket,
								injective.At(c.TermAs[Prod[B, B]]("κ(j, p)"), k),
								injective.At(c.TermAs[Prod[B, B]]("pair_swap(κ(j, p))"), k),
								pairs.PairSwapSwap,
								pairs.PairSwapEq))
					}))
				same := b.Have(
					"so the ports coding k are those carrying k",
					"{p:num | p < 4 ∧ c(κ(j, p)) = c(k)} = {p:num | p < 4 ∧ κ(j, p) = k}",
					BySets(port))
				reversed := b.Have(
					"and the ports whose reverse codes k are those carrying the reverse of k",
					"{p:num | p < 4 ∧ c(pair_swap(κ(j, p))) = c(k)} = {p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}",
					BySets(port))
				b.Show(
					"read the letter",
					By(SocketLetterDef.At(κ, c, j, b.TermAs[Nat]("c(k)")), same, reversed))
			}))
		a.Iff()
		a.Forward(
			"balanced letters balance every socket",
			func(b *Argument, balanced Fact) {
				b.Do(Unfold(DiskBalancedDef))
				k := b.FixAs[Prod[B, B]]("k")
				b.Cases(b.TermAs[Bool]("k ∈ «sockets»"))
				b.When(
					"a socket of the records reads its letter",
					func(d *Argument, socket Fact) {
						letter := d.Have(
							"the letter of k sums to the copies of k less those of its reverse",
							"Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, c(k)) = "+
								"int_of_num(Σ_{j<r} m(j) * card({p:num | p < 4 ∧ κ(j, p) = k})) - "+
								"int_of_num(Σ_{j<r} m(j) * card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}))",
							CalcEq(
								Leg(
									d.TermAs[Int]("Σ_{j<r} int_of_num(m(j)) * "+
										"(int_of_num(card({p:num | p < 4 ∧ κ(j, p) = k})) - "+
										"    int_of_num(card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})))"),
									"read each record's letter",
									By(socket, atSocket, int_sum.Congruence)),
								FinalLeg(
									"and sum the differences",
									By(
										finite,
										At(
											difference,
											records,
											m,
											d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = k})"),
											d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})"))))))
						d.Show(
							"the letter of k is below 2^W, so it is balanced",
							ByArith(letter, GroupPremises(socket, coded.At(k)), balanced.At(d.TermAs[Nat]("c(k)"))))
					})
				b.Otherwise(
					"a socket on no record, nor the reverse of one, is carried nowhere",
					func(d *Argument, absent Fact) {
						nowhere := d.Have(
							"no port carries k or its reverse, so every record weighs zero on both",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j < r",
								},
								Conclusion: "m(j) * card({p:num | p < 4 ∧ κ(j, p) = k}) = 0 ∧ " +
									"m(j) * card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}) = 0",
							},
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								record := e.Assume()
								empty := e.Have(
									"the ports of j carrying k or its reverse are none",
									"{p:num | p < 4 ∧ κ(j, p) = k} = ∅ ∧ {p:num | p < 4 ∧ κ(j, p) = pair_swap(k)} = ∅",
									BySets(absent, record, pairs.PairSwapSwap))
								none := e.Have(
									"so they count none",
									"card({p:num | p < 4 ∧ κ(j, p) = k}) = 0 ∧ card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}) = 0",
									By(empty, cardinality.CardClauses))
								e.Show(
									"and weigh nothing",
									ByArith(none))
							}))
						copies := d.Have(
							"the copies of k weigh nothing",
							"Σ_{j<r} m(j) * card({p:num | p < 4 ∧ κ(j, p) = k}) = 0",
							By(
								finite,
								nowhere,
								nat_sum.EqZero.At(
									records,
									d.TermAs[Fun[Nat, Nat]]("λj:num. m(j) * card({p:num | p < 4 ∧ κ(j, p) = k})"))))
						reverses := d.Have(
							"nor do the copies of its reverse",
							"Σ_{j<r} m(j) * card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}) = 0",
							By(
								finite,
								nowhere,
								nat_sum.EqZero.At(
									records,
									d.TermAs[Fun[Nat, Nat]]("λj:num. m(j) * card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})"))))
						d.Show(
							"both sides are zero",
							By(copies, reverses))
					})
			})
		a.Backward(
			"balanced sockets balance every letter",
			func(b *Argument, balanced Fact) {
				ℓ := b.FixAs[Nat]("ℓ")
				b.Assume()
				b.Cases(b.TermAs[Bool]("∃k:prod(B, B). k ∈ «sockets» ∧ c(k) = ℓ"))
				b.When(
					"the letter codes a socket k",
					func(d *Argument, codes Fact) {
						k, coding := d.UnpackAs[Prod[B, B]](codes, "k")
						d.Show(
							"its sum is the copies of k less those of its reverse, which balance",
							CalcEq(
								Leg(
									d.TermAs[Int]("Σ_{j<r} int_of_num(m(j)) * "+
										"(int_of_num(card({p:num | p < 4 ∧ κ(j, p) = k})) - "+
										"    int_of_num(card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})))"),
									"read each record's letter at the socket it codes",
									By(coding, atSocket, int_sum.Congruence)),
								FinalLeg(
									"sum the differences, which the balance of k makes zero",
									ByArith(
										finite,
										d.Unfolded(balanced, DiskBalancedDef).At(k),
										At(
											difference,
											records,
											m,
											d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = k})"),
											d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})"))))))
					})
				b.Otherwise(
					"the letter codes no socket: it is zero on every record",
					func(d *Argument, codesNone Fact) {
						zero := d.Have(
							"no port of a record codes the letter, by its socket or its reverse",
							"∀j:num. j < r ⇒ int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								record := e.Assume()
								empty := e.Have(
									"the ports of j coding the letter are none",
									"{p:num | p < 4 ∧ c(κ(j, p)) = ℓ} = ∅ ∧ {p:num | p < 4 ∧ c(pair_swap(κ(j, p))) = ℓ} = ∅",
									BySets(codesNone, carried.At(j), record))
								none := e.Have(
									"so they count none",
									"card({p:num | p < 4 ∧ c(κ(j, p)) = ℓ}) = 0 ∧ "+
										"card({p:num | p < 4 ∧ c(pair_swap(κ(j, p))) = ℓ}) = 0",
									By(empty, cardinality.CardClauses))
								e.Show(
									"and its letter weighs nothing",
									ByArith(SocketLetterDef.At(κ, c, j, ℓ), none))
							}))
						d.Show(
							"so the letter sums to zero",
							By(zero, int_sum.Vanish))
					})
			})
	})
}
