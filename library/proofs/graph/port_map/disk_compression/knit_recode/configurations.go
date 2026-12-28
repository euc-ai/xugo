package knit_recode

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationsRecode — recoding the sockets of a knit keeps the balanced sets of records: for a
// coding one-to-one on the sockets of the records R and their reverses, the sockets of a set
// S ⊆ R recoded as in KnitRecode balance — every coded socket is carried as often as its
// reverse — exactly when the sockets themselves balance. A pair of codes that is the coded form
// of a socket of R is carried, as it stands and reversed, at the ports that carry that socket
// and its reverse; any other pair is carried at no port of S, either way round, and neither is
// a socket that is no socket of R.
var ConfigurationsRecode = configurationsRecodeThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationsRecode",
	Key:  "prop_db30bfbbf47a2492",
	Build: family.Theorem(Statement{
		Binders: "∀R S:set(A). ∀κ:(A → num → prod(B, B)). ∀c:(prod(B, B) → C).",
		Hypotheses: []string{
			"S ⊆ R",
			"injective_on(«sockets»(R), c)",
		},
		Conclusion: "disk_balanced(S, «coded», λj:A. 1) ⇔ disk_balanced(S, κ, λj:A. 1)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {κ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (c(κ(j, p)), c(pair_swap(κ(j, p))))"},
		},
	},
		func(
			a *Argument,
			R, S *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			c *Arrow[Prod[B, B], C],
			inside, coding Fact,
		) {
			sockets := a.TermAs[Set[Prod[B, B]]]("«sockets»(R)")
			reversed := a.Have(
				"the reverse of a socket of R is a socket of R",
				"∀k:prod(B, B). k ∈ «sockets»(R) ⇒ pair_swap(k) ∈ «sockets»(R)",
				BySets(pairs.PairSwapSwap))
			twice := a.Have(
				"and a socket reversed twice is the socket",
				"∀k:prod(B, B). k = pair_swap(pair_swap(k))",
				By(pairs.PairSwapSwap))
			carried := a.Have(
				"a port of S carries the coded form of a socket k of R exactly when it carries k",
				Statement{
					Binders: "∀k r:prod(B, B). ∀j:A. ∀p:num.",
					Hypotheses: []string{
						"k ∈ «sockets»(R)",
						"r = pair_swap(k)",
						"j ∈ S",
						"p < 4",
					},
					Conclusion: "«coded»(j, p) = (c(k), c(r)) ⇔ κ(j, p) = k",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[B, B]]("k")
					b.FixAs[Prod[B, B]]("r")
					b.FixAs[A]("j")
					b.FixAs[Nat]("p")
					port := b.Assume()
					socket := b.Have(
						"the socket at the port is a socket of R",
						"κ(j, p) ∈ «sockets»(R)",
						BySets(inside, port))
					b.Show(
						"and the coding tells the sockets of R apart",
						By(coding, socket, port, functions.InjectiveOnDef.At(sockets, c), pairs.PairEq))
				}))
			counts := a.Have(
				"so S carries the coded form of a socket of R as often as the socket",
				Statement{
					Binders: "∀k r:prod(B, B).",
					Hypotheses: []string{
						"k ∈ «sockets»(R)",
						"r = pair_swap(k)",
					},
					Conclusion: "Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = (c(k), c(r))}) = " +
						"Σ_{j∈S} card({p:num | p < 4 ∧ κ(j, p) = k})",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Prod[B, B]]("k")
					r := b.FixAs[Prod[B, B]]("r")
					socket := b.Assume()
					termwise := b.Have(
						"a record of S carries the coded form at as many ports as it carries k",
						Statement{
							Binders: "∀j:A.",
							Hypotheses: []string{
								"j ∈ S",
							},
							Conclusion: "card({p:num | p < 4 ∧ «coded»(j, p) = (c(k), c(r))}) = " +
								"card({p:num | p < 4 ∧ κ(j, p) = k})",
						},
						Derive(func(e *Argument) {
							e.FixAs[A]("j")
							inS := e.Assume()
							same := e.Have(
								"the ports carrying the coded form are the ports carrying k",
								"{p:num | p < 4 ∧ «coded»(j, p) = (c(k), c(r))} = {p:num | p < 4 ∧ κ(j, p) = k}",
								BySets(carried.At(k, r), inS, socket))
							e.Show(
								"so they are as many",
								By(same))
						}))
					b.Show(
						"summed over the records of S",
						By(
							termwise,
							nat_sum.Congruence.At(
								S,
								b.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ «coded»(j, p) = (c(k), c(r))})"),
								b.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ κ(j, p) = k})"))))
				}))
			a.Iff()
			a.Forward(
				"if the coded sockets balance, the sockets balance",
				func(b *Argument, codedBalance Fact) {
					balanced := b.Simplified(b.Unfolded(codedBalance, disk_knit.DiskBalancedDef), Fwd(nat_arith.OneMul))
					plain := b.Have(
						"the sockets of S balance, counted plainly",
						"∀k:prod(B, B). "+
							"    Σ_{j∈S} card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}) = "+
							"    Σ_{j∈S} card({p:num | p < 4 ∧ κ(j, p) = k})",
						Derive(func(b *Argument) {
							k := b.FixAs[Prod[B, B]]("k")
							reverse := b.TermAs[Prod[B, B]]("pair_swap(k)")
							b.Cases(b.TermAs[Bool]("k ∈ «sockets»(R)"))
							b.When(
								"a socket of R and its reverse are carried as often as their coded forms, which balance",
								func(e *Argument, socket Fact) {
									code := e.TermAs[C]("c(k)")
									codeOfReverse := e.TermAs[C]("c(pair_swap(k))")
									atCodes := e.Have(
										"the coded form of the reverse of k is carried as often as the coded form of k",
										"Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = (c(pair_swap(k)), c(k))}) = "+
											"Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = (c(k), c(pair_swap(k)))})",
										By(
											balanced.At(e.TermAs[Prod[C, C]]("(c(k), c(pair_swap(k)))")),
											pairs.PairSwapDef.At(e.TermAs[Prod[C, C]]("(c(k), c(pair_swap(k)))")),
											pairs.Fst.At(code, codeOfReverse),
											pairs.Snd.At(code, codeOfReverse)))
									e.Show(
										"and these are the counts of the reverse of k and of k",
										By(atCodes, socket, reversed.At(k), twice.At(k), counts.At(k, reverse), counts.At(reverse, k)))
								})
							b.Otherwise(
								"a k that is no socket of R is carried at no port of S, either way round",
								func(e *Argument, foreign Fact) {
									termwise := e.Have(
										"a record of S carries the reverse of k at as many ports as k",
										Statement{
											Binders: "∀j:A.",
											Hypotheses: []string{
												"j ∈ S",
											},
											Conclusion: "card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)}) = card({p:num | p < 4 ∧ κ(j, p) = k})",
										},
										Derive(func(g *Argument) {
											g.FixAs[A]("j")
											inS := g.Assume()
											none := g.Have(
												"no port of the record carries k or its reverse, a socket of R whose reverse is k",
												"{p:num | p < 4 ∧ κ(j, p) = pair_swap(k)} = ∅ ∧ {p:num | p < 4 ∧ κ(j, p) = k} = ∅",
												BySets(foreign, inS, inside, reversed.At(reverse), twice.At(k)))
											g.Show(
												"so both counts are 0",
												By(none))
										}))
									e.Show(
										"summed over the records of S",
										By(
											termwise,
											nat_sum.Congruence.At(
												S,
												e.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})"),
												e.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ κ(j, p) = k})"))))
								})
						}))
					b.Show(
						"which is their balance at multiplicity one",
						Unfold(disk_knit.DiskBalancedDef),
						Simp(Fwd(nat_arith.OneMul)),
						By(plain))
				})
			a.Backward(
				"if the sockets balance, the coded sockets balance",
				func(b *Argument, plainBalance Fact) {
					balanced := b.Simplified(b.Unfolded(plainBalance, disk_knit.DiskBalancedDef), Fwd(nat_arith.OneMul))
					plain := b.Have(
						"the coded sockets of S balance, counted plainly",
						"∀h:prod(C, C). "+
							"    Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = pair_swap(h)}) = "+
							"    Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = h})",
						Derive(func(b *Argument) {
							h := b.FixAs[Prod[C, C]]("h")
							b.Cases(b.TermAs[Bool]("∃q:prod(B, B). q ∈ «sockets»(R) ∧ h = (c(q), c(pair_swap(q)))"))
							b.When(
								"the coded form of a socket q of R and its reverse are carried as often as q and its reverse",
								func(e *Argument, isCoded Fact) {
									q, form := e.UnpackAs[Prod[B, B]](isCoded)
									reverse := e.TermAs[Prod[B, B]]("pair_swap(q)")
									code := e.TermAs[C]("c(q)")
									codeOfReverse := e.TermAs[C]("c(pair_swap(q))")
									atCodes := e.Have(
										"the coded form of the reverse of q is carried as often as the coded form of q",
										"Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = (c(pair_swap(q)), c(q))}) = "+
											"Σ_{j∈S} card({p:num | p < 4 ∧ «coded»(j, p) = (c(q), c(pair_swap(q)))})",
										By(form, reversed.At(q), twice.At(q), balanced.At(q), counts.At(q, reverse), counts.At(reverse, q)))
									hIs := e.Conjuncts(
										form,
										"q is a socket of R",
										"and h is its coded form")[1]
									swapped := e.Have(
										"h reversed is the coded form of the reverse of q",
										"pair_swap(h) = (c(pair_swap(q)), c(q))",
										By(
											Normalized,
											hIs,
											pairs.PairSwapDef.At(h),
											pairs.Fst.At(code, codeOfReverse),
											pairs.Snd.At(code, codeOfReverse)))
									e.Show(
										"and these are h reversed and h",
										swapped.Rw(),
										hIs.Rw(),
										By(atCodes))
								})
							b.Otherwise(
								"a pair of codes that is no coded form of a socket of R is carried at no port of S",
								func(e *Argument, foreign Fact) {
									none := e.Have(
										"no socket of R has the coded form h",
										"∀q:prod(B, B). q ∈ «sockets»(R) ⇒ h ≠ (c(q), c(pair_swap(q)))",
										By(foreign))
									noneReversed := e.Have(
										"and none has the coded form h reversed",
										"∀q:prod(B, B). q ∈ «sockets»(R) ⇒ pair_swap(h) ≠ (c(q), c(pair_swap(q)))",
										Derive(func(g *Argument) {
											q := g.FixAs[Prod[B, B]]("q")
											socket := g.Assume()
											g.Show(
												"or h would be the coded form of the reverse of q",
												By(
													none.At(g.TermAs[Prod[B, B]]("pair_swap(q)")),
													reversed.At(q),
													socket,
													twice.At(q),
													pairs.PairEq.At(
														g.TermAs[C]("snd(h)"),
														g.TermAs[C]("fst(h)"),
														g.TermAs[C]("c(q)"),
														g.TermAs[C]("c(pair_swap(q))")),
													pairs.PairSwapDef.At(h),
													pairs.PairEta.At(h)))
										}))
									termwise := e.Have(
										"a record of S carries h reversed at as many ports as h",
										Statement{
											Binders: "∀j:A.",
											Hypotheses: []string{
												"j ∈ S",
											},
											Conclusion: "card({p:num | p < 4 ∧ «coded»(j, p) = pair_swap(h)}) = " +
												"card({p:num | p < 4 ∧ «coded»(j, p) = h})",
										},
										Derive(func(g *Argument) {
											g.FixAs[A]("j")
											inS := g.Assume()
											absent := g.Have(
												"no port of the record carries h or h reversed: its socket is a socket of R",
												"{p:num | p < 4 ∧ «coded»(j, p) = pair_swap(h)} = ∅ ∧ {p:num | p < 4 ∧ «coded»(j, p) = h} = ∅",
												BySets(none, noneReversed, inS, inside))
											g.Show(
												"so both counts are 0",
												By(absent))
										}))
									e.Show(
										"summed over the records of S",
										By(
											termwise,
											nat_sum.Congruence.At(
												S,
												e.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ «coded»(j, p) = pair_swap(h)})"),
												e.TermAs[Fun[A, Nat]]("λj:A. card({p:num | p < 4 ∧ «coded»(j, p) = h})"))))
								})
						}))
					b.Show(
						"which is their balance at multiplicity one",
						Unfold(disk_knit.DiskBalancedDef),
						Simp(Fwd(nat_arith.OneMul)),
						By(plain))
				})
		}),
})}
