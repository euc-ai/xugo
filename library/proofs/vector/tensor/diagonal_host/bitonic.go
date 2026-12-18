package diagonal_host

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ThresholdVote — the addresses where a stage leaves a value at least a are exactly where
// the stage's vote on the threshold signal "at least a" holds: a minimum is at least a when
// both values are, a maximum when one is.
var ThresholdVote = thresholdVoteThm{family.Add(registry.ProofEntry{
	Name: "ThresholdVote",
	Key:  "prop_32e9ff1f2bf9c858",
	Build: family.Theorem(
		"∀b i a:num. ∀s:(num → bool). ∀x:(num → num). ∀j:num. "+
			"    a ≤ cable_stage(b, i, s, x, j) ⇔ cable_vote(b, i, s, λk:num. a ≤ x(k), j)",
		func(arg *Argument, b, i, a *Expr[Nat], s *Expr[Set[Nat]], x *Expr[Fun[Nat, Nat]], j *Expr[Nat]) {
			stage := CableStageDef.At(b, i, s, x, j)
			vote := CableVoteDef.At(b, i, s, arg.TermAs[Set[Nat]]("λk:num. a ≤ x(k)"), j)
			own, partner := arg.TermAs[Nat]("x(j)"), arg.TermAs[Nat]("x(cable_flip(b, i, j))")
			arg.Cases(arg.TermAs[Bool]("s(j)"))
			arg.When(
				"j takes the minimum, at least a exactly when both values are",
				func(c *Argument, takesMin Fact) {
					both := c.Have(
						"the minimum is at least a exactly when both values are",
						"a ≤ cable_stage(b, i, s, x, j) ⇔ a ≤ x(j) ∧ a ≤ x(cable_flip(b, i, j))",
						ByArith(takesMin, stage, nat_order.NatMinDef.At(own, partner)))
					c.Show(
						"which is the vote of the threshold signal",
						By(both, takesMin, vote))
				})
			arg.Otherwise(
				"j takes the maximum, at least a exactly when one value is",
				func(c *Argument, takesMax Fact) {
					either := c.Have(
						"the maximum is at least a exactly when one value is",
						"a ≤ cable_stage(b, i, s, x, j) ⇔ a ≤ x(j) ∨ a ≤ x(cable_flip(b, i, j))",
						ByArith(takesMax, stage, nat_order.NatMaxDef.At(own, partner)))
					c.Show(
						"which is the vote of the threshold signal",
						By(either, takesMax, vote))
				})
		}),
})}

// StagePermutes — a comparator stage whose directions are opposite across every cable
// moves no value: it reads the records through an involution of the addresses, which
// swaps a pair exactly when the stage exchanges its values.
var StagePermutes = stagePermutesThm{family.Add(registry.ProofEntry{
	Name: "StagePermutes",
	Key:  "prop_653159b3007d5d94",
	Build: family.Theorem(Statement{
		Binders: "∀b d:num. ∀s:(num → bool). ∀y:(num → num).",
		Hypotheses: []string{
			"d < b",
			"∀j:num. j < 2 ^ b ⇒ (s(j) ⇔ ¬s(cable_flip(b, d, j)))",
		},
		Conclusion: "∃π:(num → num). ∀j:num. " +
			"    j < 2 ^ b ⇒ π(j) < 2 ^ b ∧ π(π(j)) = j ∧ cable_stage(b, d, s, y, j) = y(π(j))",
	}, func(
		a *Argument,
		b, d *Expr[Nat],
		s *Expr[Set[Nat]],
		y *Expr[Fun[Nat, Nat]],
		dBelow, opposite Fact,
	) {
		a.Take(
			a.TermAs[Fun[Nat, Nat]]("λj:num. COND(cable_stage(b, d, s, y, j) = y(j), j, cable_flip(b, d, j))"))
		j := a.FixAs[Nat]("j")
		jBelow := a.Assume()
		partner := a.TermAs[Nat]("cable_flip(b, d, j)")
		pairing := a.Have(
			"the partner of j is another address below 2^b, with the opposite direction",
			"cable_flip(b, d, j) < 2 ^ b ∧ "+
				"cable_flip(b, d, cable_flip(b, d, j)) = j ∧ "+
				"cable_flip(b, d, j) ≠ j ∧ "+
				"(s(cable_flip(b, d, j)) ⇔ ¬s(j))",
			By(dBelow, jBelow, opposite, CableFlipInvolution.At(b, d, j)))
		a.Cases(a.TermAs[Bool]("cable_stage(b, d, s, y, j) = y(j)"))
		a.When(
			"the stage keeps y(j): the involution fixes j",
			func(c *Argument, kept Fact) {
				c.Show(
					"j is read at itself",
					By(jBelow, kept))
			})
		a.Otherwise(
			"the stage exchanges the pair: the involution swaps j and its partner",
			func(c *Argument, moved Fact) {
				exchanged := c.Have(
					"j takes its partner's value, and the partner gives its own away",
					"cable_stage(b, d, s, y, j) = y(cable_flip(b, d, j)) ∧ "+
						"cable_stage(b, d, s, y, cable_flip(b, d, j)) ≠ y(cable_flip(b, d, j))",
					ByArith(
						moved,
						pairing,
						CableStageDef.At(b, d, s, y, j),
						CableStageDef.At(b, d, s, y, partner),
						nat_order.NatMinDef,
						nat_order.NatMaxDef))
				c.Show(
					"j is read at its partner, and the partner back at j",
					By(moved, exchanged, pairing))
			})
	}),
})}

// RelabelingKeepsCounts — reading the records through an involution of the first n
// addresses changes no count of a value: the addresses holding a after the relabeling are
// the image of those holding it before.
var RelabelingKeepsCounts = relabelingKeepsCountsThm{family.Add(registry.ProofEntry{
	Name: "RelabelingKeepsCounts",
	Key:  "prop_5331dcf453e47544",
	Build: family.Theorem(Statement{
		Binders: "∀n a:num. ∀π y z:(num → num).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ π(j) < n ∧ π(π(j)) = j ∧ z(j) = y(π(j))",
		},
		Conclusion: "card({i:num | i < n ∧ z(i) = a}) = card({i:num | i < n ∧ y(i) = a})",
	}, func(arg *Argument, n, a *Expr[Nat], π, y, z *Expr[Fun[Nat, Nat]], relabel Fact) {
		holders := arg.TermAs[Set[Nat]]("{i:num | i < n ∧ y(i) = a}")
		finitely := arg.Have(
			"the holders of a sit among the first n addresses",
			"finite({i:num | i < n ∧ y(i) = a})",
			By(
				At(
					finite_set.FiniteRestrict,
					arg.TermAs[Set[Nat]]("{x:num | x < n}"),
					arg.TermAs[Set[Nat]]("λi:num. y(i) = a")),
				At(num_segment.FiniteBelowStrict, n)))
		oneToOne := arg.Have(
			"an involution is one-to-one",
			"injective_on({i:num | i < n ∧ y(i) = a}, π)",
			BySets(relabel, functions.InjectiveOnDef))
		moved := arg.Have(
			"after the relabeling the holders of a are the image of the holders before",
			"{i:num | i < n ∧ z(i) = a} = image(π, {i:num | i < n ∧ y(i) = a})",
			BySets(relabel))
		arg.Show(
			"a one-to-one image has as many points",
			By(finitely, oneToOne, moved, At(cardinality.CardImageInj, π, holders)))
	}),
})}

// BitonicOfInterval — a signal whose ones below n form an interval is bitonic.
var BitonicOfInterval = bitonicOfIntervalThm{family.Add(registry.ProofEntry{
	Name: "BitonicOfInterval",
	Key:  "prop_9908009ae8ad1429",
	Build: family.Theorem(Statement{
		Binders: "∀n a e:num. ∀q:(num → bool).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ (q(i) ⇔ a ≤ i ∧ i < e)",
		},
		Conclusion: "bitonic(n, q)",
	}, func(arg *Argument, n, a, e *Expr[Nat], q *Expr[Set[Nat]], ones Fact) {
		interval := arg.Have(
			"the ones form an interval",
			"(∃u v:num. ∀i:num. i < n ⇒ (q(i) ⇔ u ≤ i ∧ i < v)) ∨ "+
				"(∃u v:num. ∀i:num. i < n ⇒ (q(i) ⇔ ¬(u ≤ i ∧ i < v)))",
			Derive(func(c *Argument) {
				c.Do(Left())
				c.Take(a)
				c.Take(e)
				c.Show(
					"the interval [a, e)",
					By(ones))
			}))
		arg.Show(
			"so q is bitonic",
			By(interval, BitonicDef.At(n, q)))
	}),
})}

// BitonicOfCoInterval — a signal whose zeros below n form an interval is bitonic.
var BitonicOfCoInterval = bitonicOfCoIntervalThm{family.Add(registry.ProofEntry{
	Name: "BitonicOfCoInterval",
	Key:  "prop_f01a411ad2eecbcd",
	Build: family.Theorem(Statement{
		Binders: "∀n a e:num. ∀q:(num → bool).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ (q(i) ⇔ ¬(a ≤ i ∧ i < e))",
		},
		Conclusion: "bitonic(n, q)",
	}, func(arg *Argument, n, a, e *Expr[Nat], q *Expr[Set[Nat]], zeros Fact) {
		gap := arg.Have(
			"the zeros form an interval",
			"(∃u v:num. ∀i:num. i < n ⇒ (q(i) ⇔ u ≤ i ∧ i < v)) ∨ "+
				"(∃u v:num. ∀i:num. i < n ⇒ (q(i) ⇔ ¬(u ≤ i ∧ i < v)))",
			Derive(func(c *Argument) {
				c.Do(Right())
				c.Take(a)
				c.Take(e)
				c.Show(
					"the interval [a, e)",
					By(zeros))
			}))
		arg.Show(
			"so q is bitonic",
			By(gap, BitonicDef.At(n, q)))
	}),
})}

// HalfCleaner — Batcher's half-cleaner: comparing each address of a bitonic 0–1 signal of
// length 2m with the address m above it, and keeping the minimum below and the maximum
// above, leaves two bitonic halves one of which is clean — all zeros below or all ones
// above. When the ones of q are an interval, folding it onto the first m addresses gives
// the two halves as an intersection and a union of two intervals. When the zeros are,
// the complements of q and of the two halves, the halves exchanged, are a half-cleaner
// on a signal whose ones are an interval, and complementing back keeps each half bitonic.
var HalfCleaner = halfCleanerThm{family.Add(registry.ProofEntry{
	Name: "HalfCleaner",
	Key:  "prop_e1944baca7845382",
	Build: family.Sections(Statement{
		Binders: "∀m:num. ∀q r:(num → bool).",
		Hypotheses: []string{
			"∀j:num. j < m ⇒ (r(j) ⇔ q(j) ∧ q(j + m)) ∧ (r(j + m) ⇔ q(j) ∨ q(j + m))",
			"bitonic(2 * m, q)",
		},
		Conclusion: "bitonic(m, r) ∧ " +
			"bitonic(m, λi:num. r(i + m)) ∧ " +
			"((∀j:num. j < m ⇒ ¬r(j)) ∨ (∀j:num. j < m ⇒ r(j + m)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The half-cleaner on a signal whose ones are the interval [a, e) of the addresses
		// below 2m, with L the meet and U the join of the two halves.
		onesInterval := ctx.Lemma(Statement{
			Binders: "∀m a e:num. ∀q L U:(num → bool).",
			Hypotheses: []string{
				"∀j:num. j < m ⇒ (L(j) ⇔ q(j) ∧ q(j + m)) ∧ (U(j) ⇔ q(j) ∨ q(j + m))",
				"∀i:num. i < 2 * m ⇒ (q(i) ⇔ a ≤ i ∧ i < e)",
			},
			Conclusion: "bitonic(m, L) ∧ bitonic(m, U) ∧ ((∀j:num. j < m ⇒ ¬L(j)) ∨ (∀j:num. j < m ⇒ U(j)))",
		}, func(arg *Argument, m, a, e *Expr[Nat], q, L, U *Expr[Set[Nat]], cleaner, ones Fact) {
			inRange := arg.Have(
				"j and j + m both lie below 2m, and the fold keeps a ≤ j and j + m < e",
				"∀j:num. j < m ⇒ j < 2 * m ∧ j + m < 2 * m ∧ (a ≤ j ⇒ a ≤ j + m) ∧ (j + m < e ⇒ j < e)",
				ByArith())
			bothIn := arg.Have(
				"both halves in [a, e) is the interval [a, e − m)",
				"∀j:num. a ≤ j ∧ j + m < e ⇔ a ≤ j ∧ j < e - m",
				ByArith())
			straddleFold := arg.Have(
				"when [a, e) straddles m, either half in it misses only [e − m, a)",
				"a < m ∧ m < e ⇒ (∀j:num. j < m ⇒ (a ≤ j ∧ j < e ∨ a ≤ j + m ∧ j + m < e ⇔ ¬(e - m ≤ j ∧ j < a)))",
				ByArith())
			oneSideFold := arg.Have(
				"when [a, e) lies on one side of m, either half in it is one interval",
				"¬(a < m ∧ m < e) ⇒ "+
					"(∀j:num. "+
					"    j < m ⇒ "+
					"    (a ≤ j ∧ j < e ∨ a ≤ j + m ∧ j + m < e ⇔ "+
					"        COND(m ≤ a, a - m, a) ≤ j ∧ j < COND(m ≤ a, e - m, e)))",
				ByArith())
			coverFold := arg.Have(
				"when [a, a + m] fits in [a, e) with a < m, every j has a half in [a, e)",
				"a < m ∧ a + m < e ⇒ (∀j:num. j < m ⇒ a ≤ j ∧ j < e ∨ a ≤ j + m ∧ j + m < e)",
				ByArith())
			missFold := arg.Have(
				"otherwise no j has both halves in [a, e)",
				"¬(a < m ∧ a + m < e) ⇒ (∀j:num. j < m ⇒ ¬(a ≤ j ∧ j + m < e))",
				ByArith())
			halves := arg.Have(
				"L(j) holds when j and j + m are both ones, U(j) when either is",
				"∀j:num. j < m ⇒ (L(j) ⇔ a ≤ j ∧ j + m < e) ∧ (U(j) ⇔ a ≤ j ∧ j < e ∨ a ≤ j + m ∧ j + m < e)",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					jBelow := d.Assume()
					d.Show(
						"read q at j and at j + m",
						By(jBelow, cleaner.At(j), inRange.At(j), ones.At(j), ones.At(d.TermAs[Nat]("j + m"))))
				}))
			meet := arg.Have(
				"the lower half is the interval [a, e − m)",
				"∀j:num. j < m ⇒ (L(j) ⇔ a ≤ j ∧ j < e - m)",
				Derive(func(d *Argument) {
					j := d.FixAs[Nat]("j")
					jBelow := d.Assume()
					d.Show(
						"both halves in [a, e)",
						By(jBelow, halves.At(j), bothIn.At(j)))
				}))
			lower := arg.Have(
				"so the lower half is bitonic",
				"bitonic(m, L)",
				By(meet, BitonicOfInterval.At(m, a, arg.TermAs[Nat]("e - m"), L)))
			upper := arg.Have(
				"the upper half is bitonic",
				"bitonic(m, U)",
				Derive(func(d *Argument) {
					d.Cases(d.TermAs[Bool]("a < m ∧ m < e"))
					d.When(
						"[a, e) straddles m: the upper half misses only [e − m, a)",
						func(f *Argument, straddles Fact) {
							join := f.Have(
								"the join misses [e − m, a)",
								"∀j:num. j < m ⇒ (U(j) ⇔ ¬(e - m ≤ j ∧ j < a))",
								Derive(func(g *Argument) {
									j := g.FixAs[Nat]("j")
									jBelow := g.Assume()
									g.Show(
										"either half in [a, e)",
										By(jBelow, halves.At(j), straddles, straddleFold.At(j)))
								}))
							f.Show(
								"a co-interval",
								By(join, BitonicOfCoInterval.At(m, f.TermAs[Nat]("e - m"), a, U)))
						})
					d.Otherwise(
						"[a, e) lies on one side of m: the upper half is one interval",
						func(f *Argument, oneSide Fact) {
							join := f.Have(
								"the join is one interval",
								"∀j:num. j < m ⇒ (U(j) ⇔ COND(m ≤ a, a - m, a) ≤ j ∧ j < COND(m ≤ a, e - m, e))",
								Derive(func(g *Argument) {
									j := g.FixAs[Nat]("j")
									jBelow := g.Assume()
									g.Show(
										"either half in [a, e)",
										By(jBelow, halves.At(j), oneSide, oneSideFold.At(j)))
								}))
							f.Show(
								"an interval",
								By(
									join,
									BitonicOfInterval.At(
										m,
										f.TermAs[Nat]("COND(m ≤ a, a - m, a)"),
										f.TermAs[Nat]("COND(m ≤ a, e - m, e)"),
										U)))
						})
				}))
			arg.Cases(arg.TermAs[Bool]("a < m ∧ a + m < e"))
			arg.When(
				"[a, a + m] fits in [a, e): every address has a half among the ones",
				func(d *Argument, fits Fact) {
					clean := d.Have(
						"so the upper half is all ones",
						"∀j:num. j < m ⇒ U(j)",
						Derive(func(f *Argument) {
							j := f.FixAs[Nat]("j")
							jBelow := f.Assume()
							f.Show(
								"either half in [a, e)",
								By(jBelow, halves.At(j), fits, coverFold.At(j)))
						}))
					d.Show(
						"both halves bitonic, the upper one clean",
						By(lower, upper, clean))
				})
			arg.Otherwise(
				"otherwise no address has both halves among the ones",
				func(d *Argument, misses Fact) {
					clean := d.Have(
						"so the lower half is all zeros",
						"∀j:num. j < m ⇒ ¬L(j)",
						Derive(func(f *Argument) {
							j := f.FixAs[Nat]("j")
							jBelow := f.Assume()
							f.Show(
								"not both halves in [a, e)",
								By(jBelow, halves.At(j), misses, missFold.At(j)))
						}))
					d.Show(
						"both halves bitonic, the lower one clean",
						By(lower, upper, clean))
				})
		})
		// A signal whose complement is bitonic is bitonic: an interval of ones of the
		// complement is an interval of zeros of the signal, and the other way round.
		complement := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀q:(num → bool).",
			Hypotheses: []string{
				"bitonic(n, λi:num. ¬q(i))",
			},
			Conclusion: "bitonic(n, q)",
		}, func(arg *Argument, n *Expr[Nat], q *Expr[Set[Nat]], bitonicNot Fact) {
			arg.Show(
				"the ones or the zeros of the complement are an interval [a, e)",
				arg.Unfolded(bitonicNot, BitonicDef).SplitDisj(
					LeftHolds(
						"the ones of the complement are the zeros of q",
						Given(func(c *Argument, interval Fact) {
							a, e, ones := c.Unpack2As[Nat, Nat](interval, "a", "e")
							c.Show(
								"q is a co-interval",
								By(ones, BitonicOfCoInterval.At(n, a, e, q)))
						})),
					RightHolds(
						"the zeros of the complement are the ones of q",
						Given(func(c *Argument, gap Fact) {
							a, e, zeros := c.Unpack2As[Nat, Nat](gap, "a", "e")
							c.Show(
								"q is an interval",
								By(zeros, BitonicOfInterval.At(n, a, e, q)))
						}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			m *Expr[Nat],
			q, r *Expr[Set[Nat]],
			cleaner, bitonicQ Fact,
		) {
			upperHalf := arg.TermAs[Set[Nat]]("λi:num. r(i + m)")
			arg.Show(
				"q's ones or its zeros are an interval [a, e)",
				arg.Unfolded(bitonicQ, BitonicDef).SplitDisj(
					LeftHolds(
						"the ones of q are an interval: the lower half is their meet, the upper half their join",
						Given(func(c *Argument, interval Fact) {
							a, e, ones := c.Unpack2As[Nat, Nat](interval, "a", "e")
							c.Show(
								"fold the interval onto the first m addresses",
								By(cleaner, ones, At(onesInterval, m, a, e, q, r, upperHalf)))
						})),
					RightHolds(
						"the zeros of q are an interval: complement q and exchange the halves",
						Given(func(c *Argument, gap Fact) {
							a, e, zeros := c.Unpack2As[Nat, Nat](gap, "a", "e")
							complements := c.Have(
								"the complement of the upper half is the meet of the "+
									"complement of q, the complement of the lower half its join",
								"∀j:num. j < m ⇒ (¬r(j + m) ⇔ ¬q(j) ∧ ¬q(j + m)) ∧ (¬r(j) ⇔ ¬q(j) ∨ ¬q(j + m))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									jBelow := d.Assume()
									d.Show(
										"complement the half-cleaner at j",
										By(Normalized, jBelow, cleaner.At(j)))
								}))
							notOnes := c.Have(
								"the ones of the complement of q are the interval [a, e)",
								"∀i:num. i < 2 * m ⇒ (¬q(i) ⇔ a ≤ i ∧ i < e)",
								By(zeros))
							swapped := c.Have(
								"so the complemented halves are bitonic, and the "+
									"upper half is all ones or the lower half all zeros",
								"bitonic(m, λi:num. ¬r(i + m)) ∧ "+
									"bitonic(m, λi:num. ¬r(i)) ∧ "+
									"((∀j:num. j < m ⇒ r(j + m)) ∨ (∀j:num. j < m ⇒ ¬r(j)))",
								By(
									complements,
									notOnes,
									At(onesInterval,
										m,
										a,
										e,
										c.TermAs[Set[Nat]]("λi:num. ¬q(i)"),
										c.TermAs[Set[Nat]]("λi:num. ¬r(i + m)"),
										c.TermAs[Set[Nat]]("λi:num. ¬r(i)"))))
							c.Show(
								"complementing back, each half is bitonic",
								By(swapped, At(complement, m, r), At(complement, m, upperHalf)))
						}))))
		})
	}),
})}

// ConstantBlockPersists — a 0–1 signal that is constant on the first 2^k addresses stays
// constant there through any comparator stages at bits below k: each vote reads two
// addresses of the block, both carrying the constant.
var ConstantBlockPersists = constantBlockPersistsThm{family.Add(registry.ProofEntry{
	Name: "ConstantBlockPersists",
	Key:  "prop_f788f5acc43404a7",
	Build: family.Theorem(Statement{
		Binders: "∀k n:num. ∀w:(num → num). ∀s p:(num → num → bool). ∀c:bool. ∀a:num.",
		Hypotheses: []string{
			"∀t:num. t < n ⇒ w(t) < k",
			"cable_vote_run(k, n, w, s, p)",
			"∀j:num. j < 2 ^ k ⇒ (p(0, j) ⇔ c)",
			"a < 2 ^ k",
		},
		Conclusion: "p(n, a) ⇔ c",
	}, func(
		arg *Argument,
		k, n *Expr[Nat],
		w *Expr[Fun[Nat, Nat]],
		s, p *Expr[Fun2[Nat, Nat, Bool]],
		c *Expr[Bool],
		a *Expr[Nat],
		dims, votes, initial, aBelow Fact,
	) {
		run := arg.Unfolded(votes, CableVoteRunDef)
		constant := arg.Have(
			"at every time up to n the block carries the constant",
			"∀t:num. t ≤ n ⇒ ∀j:num. j < 2 ^ k ⇒ (p(t, j) ⇔ c)",
			Derive(func(b *Argument) {
				b.Induct("t")
				b.Base(
					"at time 0 by hypothesis",
					By(initial))
				b.Step(
					"a vote of two copies of the constant is the constant",
					func(d *Argument, earlier Fact) {
						t := d.TermAs[Nat]("t")
						stillRunning := d.Assume()
						j := d.FixAs[Nat]("j")
						jBelow := d.Assume()
						dim := d.TermAs[Nat]("w(t)")
						times := d.Have(
							"the stage at time t is one of the n stages",
							"t < n ∧ t ≤ n ∧ suc(t) = t + 1",
							ByArith(stillRunning))
						partner := d.Have(
							"the partner of j lies in the block",
							"cable_flip(k, w(t), j) < 2 ^ k",
							By(times, jBelow, dims.At(t), CableFlipInvolution.At(k, dim, j)))
						d.Show(
							"both votes read the constant",
							By(
								times,
								jBelow,
								partner,
								run.At(t, j),
								earlier.At(j),
								earlier.At(d.TermAs[Nat]("cable_flip(k, w(t), j)")),
								CableVoteDef.At(k, dim, d.TermAs[Set[Nat]]("s(t)"), d.TermAs[Set[Nat]]("p(t)"), j)))
					})
			}))
		arg.Show(
			"at time n in particular",
			By(aBelow, constant.At(n, a), nat_order.LessEqRefl))
	}),
})}

// SortedStaysSorted — ascending comparator stages, each sending the minimum of a pair to
// its lower address, leave a sorted 0–1 signal as it is.
var SortedStaysSorted = sortedStaysSortedThm{family.Add(registry.ProofEntry{
	Name: "SortedStaysSorted",
	Key:  "prop_9a1ecf2afe8d996b",
	Build: family.Theorem(Statement{
		Binders: "∀k n:num. ∀w:(num → num). ∀s p:(num → num → bool).",
		Hypotheses: []string{
			"∀t:num. t < n ⇒ w(t) < k",
			"cable_ascending(k, n, w, s)",
			"cable_vote_run(k, n, w, s, p)",
			"cable_sorted(2 ^ k, p(0))",
		},
		Conclusion: "cable_sorted(2 ^ k, p(n))",
	}, func(
		arg *Argument,
		k, n *Expr[Nat],
		w *Expr[Fun[Nat, Nat]],
		s, p *Expr[Fun2[Nat, Nat, Bool]],
		dims, ascendingStages, votes, sortedStart Fact,
	) {
		ascending := arg.Unfolded(ascendingStages, CableAscendingDef)
		run := arg.Unfolded(votes, CableVoteRunDef)
		sorted := arg.Unfolded(sortedStart, CableSortedDef)
		unchanged := arg.Have(
			"at every time up to n the signal is the initial one",
			"∀t:num. t ≤ n ⇒ ∀j:num. j < 2 ^ k ⇒ (p(t, j) ⇔ p(0, j))",
			Derive(func(b *Argument) {
				b.Induct("t")
				b.Base(
					"at time 0 trivially",
					Basic())
				b.Step(
					"an ascending vote on a sorted signal keeps each value",
					func(d *Argument, earlier Fact) {
						t := d.TermAs[Nat]("t")
						stillRunning := d.Assume()
						j := d.FixAs[Nat]("j")
						jBelow := d.Assume()
						dim := d.TermAs[Nat]("w(t)")
						partnerOf := d.TermAs[Nat]("cable_flip(k, w(t), j)")
						times := d.Have(
							"the stage at time t is one of the n stages",
							"t < n ∧ t ≤ n ∧ suc(t) = t + 1",
							ByArith(stillRunning))
						partner := d.Have(
							"the partner of j is another address of the block",
							"cable_flip(k, w(t), j) < 2 ^ k ∧ cable_flip(k, w(t), j) ≠ j",
							By(times, jBelow, dims.At(t), CableFlipInvolution.At(k, dim, j)))
						order := d.Have(
							"j and its partner are comparable",
							"(j < cable_flip(k, w(t), j) ⇒ j ≤ cable_flip(k, w(t), j)) ∧ "+
								"(¬(j < cable_flip(k, w(t), j)) ⇒ cable_flip(k, w(t), j) ≤ j)",
							ByArith(partner))
						d.Show(
							"the lower address keeps the minimum, the upper the maximum",
							By(
								times,
								jBelow,
								partner,
								order,
								run.At(t, j),
								ascending.At(t, j),
								earlier.At(j),
								earlier.At(partnerOf),
								sorted.At(j, partnerOf),
								sorted.At(partnerOf, j),
								CableVoteDef.At(k, dim, d.TermAs[Set[Nat]]("s(t)"), d.TermAs[Set[Nat]]("p(t)"), j)))
					})
			}))
		arg.Do(Unfold(CableSortedDef))
		x, y := arg.FixAs[Nat]("x"), arg.FixAs[Nat]("y")
		given := arg.Conjuncts(
			arg.Assume(),
			"x is at most y",
			"y is an address",
			"p(n) holds at x")
		within := arg.Have(
			"both addresses lie in the block",
			"x < 2 ^ k ∧ n ≤ n",
			ByArith(given[0], given[1]))
		arg.Show(
			"the signal at time n is the sorted initial one",
			By(given[0], given[1], given[2], within, unchanged.At(n, x), unchanged.At(n, y), sorted.At(x, y)))
	}),
})}

// SortedThreshold — a sorted 0–1 signal on the first n addresses is a threshold: its ones
// are exactly the addresses from a on, a being its first one, or n when it has none.
var SortedThreshold = sortedThresholdThm{family.Add(registry.ProofEntry{
	Name: "SortedThreshold",
	Key:  "prop_724cd3085ff4f720",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀q:(num → bool).",
		Hypotheses: []string{
			"cable_sorted(n, q)",
		},
		Conclusion: "∃a:num. a ≤ n ∧ ∀i:num. i < n ⇒ (q(i) ⇔ a ≤ i)",
	}, func(arg *Argument, n *Expr[Nat], q *Expr[Set[Nat]], isSorted Fact) {
		sorted := arg.Unfolded(isSorted, CableSortedDef)
		arg.Cases(arg.TermAs[Bool]("∃i:num. i < n ∧ q(i)"))
		arg.When(
			"q has a one: take the first",
			func(b *Argument, some Fact) {
				least := b.Have(
					"there is a first one",
					"∃a:num. (a < n ∧ q(a)) ∧ (∀m:num. m < a ⇒ ¬(m < n ∧ q(m)))",
					By(some, nat_order.WellOrdering.At(b.TermAs[Set[Nat]]("λi:num. i < n ∧ q(i)"))))
				a, first := b.UnpackAs[Nat](least, "a")
				b.Take(a)
				below := b.Have(
					"a lies below n, and an address not below a is at least a",
					"a ≤ n ∧ (∀i:num. ¬(i < a) ⇒ a ≤ i)",
					ByArith(first))
				b.Show(
					"ones from the first one on, by sortedness",
					By(Normalized, sorted, first, below))
			})
		arg.Otherwise(
			"q has no one: take n",
			func(b *Argument, none Fact) {
				b.Take(n)
				below := b.Have(
					"no address below n is at least n",
					"n ≤ n ∧ (∀i:num. i < n ⇒ ¬(n ≤ i))",
					ByArith())
				b.Show(
					"no ones below n",
					By(none, below))
			})
	}),
})}

// BitonicMerge — Batcher's bitonic merger: the k stages comparing along bits k − 1, …, 0,
// each sending the minimum of a pair to its lower address, sort every bitonic 0–1 signal
// on 2^k addresses. By induction on k: the first stage is a half-cleaner, after which each
// half is bitonic and merged by the remaining stages as a k-bit network, the clean half
// staying constant.
var BitonicMerge = bitonicMergeThm{family.Add(registry.ProofEntry{
	Name: "BitonicMerge",
	Key:  "prop_c0590c943cc53106",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀w:(num → num). ∀s p:(num → num → bool).",
		Hypotheses: []string{
			"∀t:num. t < k ⇒ w(t) = k - 1 - t",
			"cable_ascending(k, k, w, s)",
			"cable_vote_run(k, k, w, s, p)",
			"bitonic(2 ^ k, p(0))",
		},
		Conclusion: "cable_sorted(2 ^ k, p(k))",
	}, func(arg *Argument) {
		arg.Induct("k")
		arg.Base(
			"a network of no stages on one address: that address is sorted",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("w")
				b.FixAs[Fun2[Nat, Nat, Bool]]("s")
				b.FixAs[Fun2[Nat, Nat, Bool]]("p")
				b.Assume()
				b.Do(Unfold(CableSortedDef))
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				given := b.Assume()
				same := b.Have(
					"below 2⁰ = 1 the two addresses coincide",
					"x = y",
					ByArith(given))
				b.Show(
					"p(0, x) is p(0, y)",
					By(Normalized, same, given))
			})
		arg.Step(
			"half-clean along the top bit, then merge each half with the k-bit network",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				k := b.TermAs[Nat]("k")
				b.FixAs[Fun[Nat, Nat]]("w")
				b.FixAs[Fun2[Nat, Nat, Bool]]("s")
				b.FixAs[Fun2[Nat, Nat, Bool]]("p")
				parts := b.Conjuncts(
					b.Assume(),
					"the stage at time t compares along bit k − t",
					"each stage sends the minimum to the lower address",
					"p runs the network",
					"p(0) is bitonic")
				schedule, bitonicStart := parts[0], parts[3]
				ascending := b.Unfolded(parts[1], CableAscendingDef)
				run := b.Unfolded(parts[2], CableVoteRunDef)
				half := b.TermAs[Nat]("2 ^ k")
				doubled := b.Have(
					"2^(k+1) is twice 2^k",
					"2 ^ (k + 1) = 2 * 2 ^ k",
					ByArith(nat_arith.PowAdd.At(b.TermAs[Nat]("2"), k, b.TermAs[Nat]("1"))))
				topFirst := b.Have(
					"the first stage compares along bit k",
					"w(0) = k",
					ByArith(schedule.At(b.TermAs[Nat]("0"))))
				cleaned := b.Have(
					"the first stage is a half-cleaner: the minimum of j and j + 2^k below, the maximum above",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 2 ^ k",
						},
						Conclusion: "(p(1, j) ⇔ p(0, j) ∧ p(0, j + 2 ^ k)) ∧ (p(1, j + 2 ^ k) ⇔ p(0, j) ∨ p(0, j + 2 ^ k))",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						jBelow := c.Assume()
						upper := c.TermAs[Nat]("j + 2 ^ k")
						zero := c.TermAs[Nat]("0")
						top := c.Have(
							"the top cable pairs j with j + 2^k",
							"cable_flip(k + 1, w(0), j) = j + 2 ^ k ∧ cable_flip(k + 1, w(0), j + 2 ^ k) = j",
							By(Normalized, jBelow, topFirst, CableFlipHalves.At(k, j)))
						bounds := c.Have(
							"both addresses lie below 2^(k+1), j the lower",
							"0 < k + 1 ∧ "+
								"j < 2 ^ (k + 1) ∧ "+
								"j + 2 ^ k < 2 ^ (k + 1) ∧ "+
								"j < j + 2 ^ k ∧ "+
								"¬(j + 2 ^ k < j) ∧ "+
								"0 + 1 = 1",
							ByArith(jBelow, doubled))
						c.Show(
							"the lower address takes the minimum, the upper the maximum",
							By(
								Normalized,
								top,
								bounds,
								run.At(zero, j),
								run.At(zero, upper),
								ascending.At(zero, j),
								ascending.At(zero, upper),
								CableVoteDef.At(
									c.TermAs[Nat]("k + 1"),
									c.TermAs[Nat]("w(0)"),
									c.TermAs[Set[Nat]]("s(0)"),
									c.TermAs[Set[Nat]]("p(0)"),
									j),
								CableVoteDef.At(
									c.TermAs[Nat]("k + 1"),
									c.TermAs[Nat]("w(0)"),
									c.TermAs[Set[Nat]]("s(0)"),
									c.TermAs[Set[Nat]]("p(0)"),
									upper)))
					}))
				halves := b.Conjuncts(
					GroupPremises(
						cleaned,
						b.Have(
							"p(0) is bitonic on 2 · 2^k addresses",
							"bitonic(2 * 2 ^ k, p(0))",
							By(doubled, bitonicStart)),
						HalfCleaner.At(half, b.TermAs[Set[Nat]]("p(0)"), b.TermAs[Set[Nat]]("p(1)"))),
					"after the first stage the lower half is bitonic",
					"so is the upper half",
					"and one half is clean")
				lowerBitonic, upperBitonic, clean := halves[0], halves[1], halves[2]
				later := b.Have(
					"stages 1, …, k form the k-bit merger on each half, the upper half read shifted down by 2^k",
					Statement{
						Binders: "∀t j:num.",
						Hypotheses: []string{
							"t < k",
							"j < 2 ^ k",
						},
						Conclusion: "w(t + 1) = k - 1 - t ∧ " +
							"(s(t + 1, j) ⇔ j < cable_flip(k, w(t + 1), j)) ∧ " +
							"(s(t + 1, j + 2 ^ k) ⇔ j < cable_flip(k, w(t + 1), j)) ∧ " +
							"(p(t + 1 + 1, j) ⇔ cable_vote(k, w(t + 1), s(t + 1), p(t + 1), j)) ∧ " +
							"(p(t + 1 + 1, j + 2 ^ k) ⇔ " +
							"    cable_vote(k, w(t + 1), λi:num. s(t + 1, i + 2 ^ k), λi:num. p(t + 1, i + 2 ^ k), j))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("t")
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						next := c.TermAs[Nat]("t + 1")
						upper := c.TermAs[Nat]("j + 2 ^ k")
						dim := c.TermAs[Nat]("w(t + 1)")
						bounds := c.Have(
							"stage t + 1 compares along bit k − 1 − t, below k",
							"t + 1 < k + 1 ∧ j < 2 ^ (k + 1) ∧ j + 2 ^ k < 2 ^ (k + 1) ∧ w(t + 1) = k - 1 - t ∧ w(t + 1) < k",
							ByArith(below, doubled, schedule.At(next)))
						flips := c.Have(
							"along that bit the cables act half by half",
							"cable_flip(k + 1, w(t + 1), j) = cable_flip(k, w(t + 1), j) ∧ "+
								"cable_flip(k + 1, w(t + 1), j + 2 ^ k) = cable_flip(k, w(t + 1), j) + 2 ^ k",
							By(below, bounds, CableFlipHalves.At(k, j)))
						shifted := c.Have(
							"shifting both addresses by 2^k keeps their order",
							"j + 2 ^ k < cable_flip(k, w(t + 1), j) + 2 ^ k ⇔ j < cable_flip(k, w(t + 1), j)",
							ByArith())
						c.Show(
							"read the (k+1)-bit stage on each half",
							By(
								below,
								bounds,
								flips,
								shifted,
								run.At(next, j),
								run.At(next, upper),
								ascending.At(next, j),
								ascending.At(next, upper),
								CableVoteHalves.At(k, dim, c.TermAs[Set[Nat]]("s(t + 1)"), c.TermAs[Set[Nat]]("p(t + 1)"), j)))
					}))
				belowK := b.Have(
					"stages 1, …, k compare along bits below k",
					"∀t:num. t < k ⇒ w(t + 1) < k",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("t")
						below := c.Assume()
						c.Show(
							"bit k − 1 − t",
							ByArith(below, schedule.At(c.TermAs[Nat]("t + 1"))))
					}))
				lowerW := b.TermAs[Fun[Nat, Nat]]("λt:num. w(t + 1)")
				lowerS := b.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. s(t + 1, j)")
				lowerP := b.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. p(t + 1, j)")
				upperS := b.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. s(t + 1, j + 2 ^ k)")
				upperP := b.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. p(t + 1, j + 2 ^ k)")
				lowerSchedule := b.Have(
					"stages 1, …, k compare along bits k − 1, …, 0",
					"∀t:num. t < k ⇒ w(t + 1) = k - 1 - t",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("t")
						below := c.Assume()
						c.Show(
							"bit k − 1 − t",
							ByArith(below, schedule.At(c.TermAs[Nat]("t + 1"))))
					}))
				lowerStages := b.Have(
					"on the lower half the stages are ascending, and p runs them",
					"cable_ascending(k, k, λt:num. w(t + 1), λt:num. λj:num. s(t + 1, j)) ∧ "+
						"cable_vote_run(k, k, λt:num. w(t + 1), λt:num. λj:num. s(t + 1, j), λt:num. λj:num. p(t + 1, j))",
					By(
						later,
						CableAscendingDef.At(k, k, lowerW, lowerS),
						CableVoteRunDef.At(k, k, lowerW, lowerS, lowerP)))
				upperStages := b.Have(
					"and so on the upper half, read shifted down by 2^k",
					"cable_ascending(k, k, λt:num. w(t + 1), λt:num. λj:num. s(t + 1, j + 2 ^ k)) ∧ "+
						"cable_vote_run(k, "+
						"    k, "+
						"    λt:num. w(t + 1), "+
						"    λt:num. λj:num. s(t + 1, j + 2 ^ k), "+
						"    λt:num. λj:num. p(t + 1, j + 2 ^ k))",
					By(
						later,
						CableAscendingDef.At(k, k, lowerW, upperS),
						CableVoteRunDef.At(k, k, lowerW, upperS, upperP)))
				lowerSorted := b.Have(
					"by induction the lower half ends sorted",
					"∀i j:num. i ≤ j ∧ j < 2 ^ k ∧ p(k + 1, i) ⇒ p(k + 1, j)",
					By(
						ih.At(lowerW, lowerS, lowerP),
						lowerSchedule,
						lowerStages,
						lowerBitonic,
						CableSortedDef.At(half, b.TermAs[Set[Nat]]("λj:num. p(k + 1, j)"))))
				upperSorted := b.Have(
					"and so does the upper half",
					"∀i j:num. i ≤ j ∧ j < 2 ^ k ∧ p(k + 1, i + 2 ^ k) ⇒ p(k + 1, j + 2 ^ k)",
					By(
						ih.At(lowerW, upperS, upperP),
						lowerSchedule,
						upperStages,
						upperBitonic,
						CableSortedDef.At(half, b.TermAs[Set[Nat]]("λj:num. p(k + 1, j + 2 ^ k)"))))
				stillClean := b.Have(
					"the clean half stays constant",
					"(∀j:num. j < 2 ^ k ⇒ ¬p(k + 1, j)) ∨ (∀j:num. j < 2 ^ k ⇒ p(k + 1, j + 2 ^ k))",
					clean.SplitDisj(
						LeftHolds(
							"the lower half stays all zeros",
							Given(func(c *Argument, zeros Fact) {
								c.Show(
									"a constant block persists",
									By(
										lowerStages,
										belowK,
										zeros,
										At(ConstantBlockPersists, k, k, lowerW, lowerS, lowerP, c.TermAs[Bool]("⊥"))))
							})),
						RightHolds(
							"the upper half stays all ones",
							Given(func(c *Argument, ones Fact) {
								c.Show(
									"a constant block persists",
									By(
										upperStages,
										belowK,
										ones,
										At(ConstantBlockPersists, k, k, lowerW, upperS, upperP, c.TermAs[Bool]("⊤"))))
							}))))
				b.Do(Unfold(CableSortedDef))
				x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is at most y",
					"y is an address",
					"p ends true at x")
				sides := b.Have(
					"x and y lie in one half, or x below and y above",
					"(y < 2 ^ k ⇒ x < 2 ^ k) ∧ "+
						"(¬(y < 2 ^ k) ⇒ y - 2 ^ k + 2 ^ k = y ∧ y - 2 ^ k < 2 ^ k) ∧ "+
						"(2 ^ k ≤ x ⇒ x - 2 ^ k + 2 ^ k = x ∧ x - 2 ^ k ≤ y - 2 ^ k) ∧ "+
						"(2 ^ k ≤ x ∨ x < 2 ^ k)",
					ByArith(doubled, given[0], given[1]))
				b.Show(
					"within a half by induction, across the halves by the clean half",
					By(
						Normalized,
						lowerSorted.At(x, y),
						upperSorted.At(b.TermAs[Nat]("x - 2 ^ k"), b.TermAs[Nat]("y - 2 ^ k")),
						given[0],
						given[1],
						given[2],
						sides,
						stillClean))
			})
	}),
})}

// BitonicSortSignals — Batcher's bitonic sorter on 0–1 signals: for every k there is a
// schedule of k² comparator stages on k-bit addresses, each stage's directions opposite
// across its cables, that sorts every 0–1 signal. By induction on k: the k-bit network
// sorts the lower half up and, with every direction reversed, the upper half down; the
// two sorted halves make one bitonic signal, which the (k+1)-bit merger sorts; k more
// ascending stages leave the sorted signal as it is.
var BitonicSortSignals = bitonicSortSignalsThm{family.Add(registry.ProofEntry{
	Name: "BitonicSortSignals",
	Key:  "prop_2076e9ab6701f2e",
	Build: family.Theorem(
		"∀k:num. ∃w:(num → num). ∃s:(num → num → bool). "+
			"    (∀t j:num. t < k ^ 2 ∧ j < 2 ^ k ⇒ w(t) < k ∧ (s(t, j) ⇔ ¬s(t, cable_flip(k, w(t), j)))) ∧ "+
			"    (∀p:(num → num → bool). cable_vote_run(k, k ^ 2, w, s, p) ⇒ cable_sorted(2 ^ k, p(k ^ 2)))",
		func(arg *Argument) {
			arg.Induct("k")
			arg.Base(
				"on one address no stage is needed",
				func(b *Argument) {
					b.Take(b.TermAs[Fun[Nat, Nat]]("λt:num. 0"))
					b.Take(b.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. ⊤"))
					trivial := b.Have(
						"there are no stages, and below 2⁰ = 1 there is one address",
						"0 ^ 2 = 0 ∧ 2 ^ 0 = 1 ∧ (∀i j:num. i ≤ j ∧ j < 1 ⇒ i = j)",
						ByArith())
					b.Do(SplitConjAll(
						Case(
							"no stage to constrain",
							ByArith(trivial)),
						Case(
							"a single address is sorted",
							By(trivial, CableSortedDef))))
				})
			arg.Step(
				"sort the halves in opposite directions, merge, and pad with ascending stages",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					k := b.TermAs[Nat]("k")
					w, s, network := b.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Bool]](ih, "w", "s")
					known := b.Conjuncts(
						network,
						"the k-bit stages are comparators",
						"the k-bit network sorts")
					comparators, sorts := known[0], known[1]
					W, scheduleDef := b.LetAs[Fun[Nat, Nat]](
						"W",
						"λt:num. COND(t < k ^ 2, w(t), COND(t < k ^ 2 + k + 1, k ^ 2 + k - t, 0))")
					D, directionsDef := b.LetAs[Fun2[Nat, Nat, Bool]](
						"D",
						"λt:num. λj:num. "+
							"    COND(t < k ^ 2, COND(j < 2 ^ k, s(t, j), ¬s(t, j - 2 ^ k)), j < cable_flip(k + 1, W(t), j))")
					b.Take(W)
					b.Take(D)
					sizes := b.Have(
						"(k + 1)² stages split as k², k + 1 and k; 2^(k+1) addresses as two halves",
						"(k + 1) ^ 2 = k ^ 2 + (k + 1) + k ∧ 2 ^ (k + 1) = 2 * 2 ^ k",
						ByArith(nat_arith.PowAdd.At(b.TermAs[Nat]("2"), k, b.TermAs[Nat]("1"))))
					bits := b.Conjuncts(
						b.Have(
							"the schedule: the k-bit sorter, then bits k, …, 0, then bit 0",
							"(∀t:num. t < k ^ 2 ⇒ W(t) = w(t)) ∧ "+
								"(∀u:num. u < k + 1 ⇒ W(k ^ 2 + u) = k - u) ∧ "+
								"(∀v:num. W(k ^ 2 + k + 1 + v) = 0)",
							ByArith(scheduleDef)),
						"first the k-bit schedule",
						"then the merger, from the top bit down",
						"then padding along bit 0")
					sorterBits, mergerBits, paddingBits := bits[0], bits[1], bits[2]
					dirs := b.Conjuncts(
						b.Have(
							"the directions: up on the lower half and down on the upper half, then ascending",
							"(∀t j:num. t < k ^ 2 ∧ j < 2 ^ k ⇒ (D(t, j) ⇔ s(t, j)) ∧ (D(t, j + 2 ^ k) ⇔ ¬s(t, j))) ∧ "+
								"(∀t j:num. k ^ 2 ≤ t ⇒ (D(t, j) ⇔ j < cable_flip(k + 1, W(t), j)))",
							ByArith(directionsDef)),
						"the sorter's directions, reversed on the upper half",
						"ascending afterwards")
					sorterDirs, ascending := dirs[0], dirs[1]
					b.Do(SplitConjAll(
						Case(
							"every stage is a comparator along a bit below k + 1",
							Derive(func(c *Argument) {
								t := c.FixAs[Nat]("t")
								j := c.FixAs[Nat]("j")
								inRange := c.Assume()
								flipped := c.TermAs[Nat]("cable_flip(k + 1, W(t), j)")
								c.Cases(c.TermAs[Bool]("t < k ^ 2"))
								c.When(
									"a stage of the sorter acts on each half as the k-bit stage",
									func(d *Argument, early Fact) {
										dim := d.TermAs[Nat]("w(t)")
										d.Cases(d.TermAs[Bool]("j < 2 ^ k"))
										d.When(
											"j in the lower half: its partner is its k-bit partner",
											func(f *Argument, lower Fact) {
												flips := f.Have(
													"the stage compares along w(t) < k, pairing j inside the lower half",
													"W(t) = w(t) ∧ "+
														"w(t) < k ∧ "+
														"W(t) < k + 1 ∧ "+
														"cable_flip(k + 1, W(t), j) = cable_flip(k, w(t), j) ∧ "+
														"cable_flip(k, w(t), j) < 2 ^ k",
													ByArith(
														early,
														lower,
														sorterBits.At(t),
														comparators.At(t, j),
														CableFlipHalves.At(k, j),
														CableFlipInvolution.At(k, dim, j)))
												f.Show(
													"the k-bit directions are opposite across the cable",
													By(
														early,
														lower,
														flips,
														comparators.At(t, j),
														sorterDirs.At(t, j),
														sorterDirs.At(t, f.TermAs[Nat]("cable_flip(k, w(t), j)"))))
											})
										d.Otherwise(
											"j in the upper half: its partner is its k-bit partner shifted up",
											func(f *Argument, upper Fact) {
												low := f.TermAs[Nat]("j - 2 ^ k")
												shift := f.Have(
													"j is j − 2^k shifted up",
													"j - 2 ^ k < 2 ^ k ∧ j - 2 ^ k + 2 ^ k = j",
													ByArith(upper, inRange, sizes))
												flips := f.Have(
													"the stage compares along w(t) < k, pairing j inside the upper half",
													"W(t) = w(t) ∧ "+
														"w(t) < k ∧ "+
														"W(t) < k + 1 ∧ "+
														"cable_flip(k + 1, W(t), j) = cable_flip(k, w(t), j - 2 ^ k) + 2 ^ k ∧ "+
														"cable_flip(k, w(t), j - 2 ^ k) < 2 ^ k",
													ByArith(
														early,
														shift,
														sorterBits.At(t),
														comparators.At(t, low),
														CableFlipHalves.At(k, low),
														CableFlipInvolution.At(k, dim, low)))
												f.Show(
													"the reversed directions are still opposite across the cable",
													By(
														early,
														shift,
														flips,
														comparators.At(t, low),
														sorterDirs.At(t, low),
														sorterDirs.At(t, f.TermAs[Nat]("cable_flip(k, w(t), j - 2 ^ k)"))))
											})
									})
								c.Otherwise(
									"a later stage is ascending along a bit at most k",
									func(d *Argument, late Fact) {
										bound := d.Have(
											"the stage's bit is below k + 1, and the stage comes after the sorter",
											"W(t) < k + 1 ∧ k ^ 2 ≤ t",
											ByArith(late, scheduleDef))
										paired := d.Have(
											"j and its partner are distinct and comparable",
											"cable_flip(k + 1, W(t), cable_flip(k + 1, W(t), j)) = j ∧ "+
												"(j < cable_flip(k + 1, W(t), j) ⇔ ¬(cable_flip(k + 1, W(t), j) < j))",
											ByArith(bound, inRange, CableFlipInvolution.At(d.TermAs[Nat]("k + 1"), d.TermAs[Nat]("W(t)"), j)))
										d.Show(
											"the lower address of the pair takes the minimum",
											By(bound, paired, ascending.At(t, j), ascending.At(t, flipped)))
									})
							})),
						Case(
							"the network sorts every 0–1 signal",
							Derive(func(c *Argument) {
								p := c.FixAs[Fun2[Nat, Nat, Bool]]("p")
								run := c.Unfolded(c.Assume(), CableVoteRunDef)
								half := c.TermAs[Nat]("2 ^ k")
								sorterRuns := c.Have(
									"during the sorter p runs the k-bit network on the "+
										"lower half, and its complement runs it on the upper half",
									Statement{
										Binders: "∀t j:num.",
										Hypotheses: []string{
											"t < k ^ 2",
											"j < 2 ^ k",
										},
										Conclusion: "(p(t + 1, j) ⇔ cable_vote(k, w(t), s(t), p(t), j)) ∧ " +
											"(¬p(t + 1, j + 2 ^ k) ⇔ cable_vote(k, w(t), s(t), λi:num. ¬p(t, i + 2 ^ k), j))",
									},
									Derive(func(d *Argument) {
										t := d.FixAs[Nat]("t")
										j := d.FixAs[Nat]("j")
										below := d.Assume()
										upper := d.TermAs[Nat]("j + 2 ^ k")
										dim := d.TermAs[Nat]("w(t)")
										facts := d.Have(
											"the stage is one of the (k+1)-bit network's, along w(t) < k",
											"t < (k + 1) ^ 2 ∧ j < 2 ^ (k + 1) ∧ j + 2 ^ k < 2 ^ (k + 1) ∧ W(t) = w(t) ∧ w(t) < k",
											ByArith(below, sizes, sorterBits.At(t), comparators.At(t, j)))
										halves := d.Have(
											"the (k+1)-bit vote is the k-bit vote on each half",
											"(cable_vote(k + 1, W(t), D(t), p(t), j) ⇔ cable_vote(k, w(t), D(t), p(t), j)) ∧ "+
												"(cable_vote(k + 1, W(t), D(t), p(t), j + 2 ^ k) ⇔ "+
												"    cable_vote(k, w(t), λi:num. D(t, i + 2 ^ k), λi:num. p(t, i + 2 ^ k), j))",
											By(
												below,
												facts,
												CableVoteHalves.At(k, dim, d.TermAs[Set[Nat]]("D(t)"), d.TermAs[Set[Nat]]("p(t)"), j)))
										d.Show(
											"with the directions reversed on the upper half, the complement votes as the k-bit stage",
											By(
												below,
												facts,
												halves,
												run.At(t, j),
												run.At(t, upper),
												sorterDirs.At(t, j),
												CableVoteDef.At(k, dim, d.TermAs[Set[Nat]]("D(t)"), d.TermAs[Set[Nat]]("p(t)"), j),
												CableVoteDef.At(k, dim, d.TermAs[Set[Nat]]("s(t)"), d.TermAs[Set[Nat]]("p(t)"), j),
												CableVoteDef.At(
													k,
													dim,
													d.TermAs[Set[Nat]]("λi:num. D(t, i + 2 ^ k)"),
													d.TermAs[Set[Nat]]("λi:num. p(t, i + 2 ^ k)"),
													j),
												CableVoteDef.At(
													k,
													dim,
													d.TermAs[Set[Nat]]("s(t)"),
													d.TermAs[Set[Nat]]("λi:num. ¬p(t, i + 2 ^ k)"),
													j)))
									}))
								complement := c.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. ¬p(t, j + 2 ^ k)")
								kSquared := c.TermAs[Nat]("k ^ 2")
								halfRuns := c.Have(
									"p runs the k-bit sorter on the lower half, its complement on the upper half",
									"cable_vote_run(k, k ^ 2, w, s, p) ∧ "+
										"cable_vote_run(k, k ^ 2, w, s, λt:num. λj:num. ¬p(t, j + 2 ^ k))",
									By(
										sorterRuns,
										CableVoteRunDef.At(k, kSquared, w, s, p),
										CableVoteRunDef.At(k, kSquared, w, s, complement)))
								sortedHalves := c.Conjuncts(
									c.Have(
										"after the sorter the lower half is sorted up and the upper half sorted down",
										"cable_sorted(2 ^ k, p(k ^ 2)) ∧ cable_sorted(2 ^ k, λi:num. ¬p(k ^ 2, i + 2 ^ k))",
										By(halfRuns, sorts.At(p), sorts.At(complement))),
									"the lower half is sorted up",
									"the upper half is sorted down")
								thresholds := c.Conjuncts(
									c.Have(
										"so each half is a threshold",
										"(∃a:num. a ≤ 2 ^ k ∧ ∀i:num. i < 2 ^ k ⇒ (p(k ^ 2, i) ⇔ a ≤ i)) ∧ "+
											"(∃c:num. c ≤ 2 ^ k ∧ ∀i:num. i < 2 ^ k ⇒ (¬p(k ^ 2, i + 2 ^ k) ⇔ c ≤ i))",
										By(
											sortedHalves[0],
											sortedHalves[1],
											SortedThreshold.At(half, c.TermAs[Set[Nat]]("p(k ^ 2)")),
											SortedThreshold.At(half, c.TermAs[Set[Nat]]("λi:num. ¬p(k ^ 2, i + 2 ^ k)")))),
									"the lower half's ones start at some a",
									"the upper half's ones end at some c")
								a, rising := c.UnpackAs[Nat](thresholds[0], "a")
								_, falling := c.UnpackAs[Nat](thresholds[1], "c")
								ramp := c.Have(
									"so the ones of p(k²) are the interval [a, 2^k + c)",
									"∀i:num. i < 2 ^ (k + 1) ⇒ (p(k ^ 2, i) ⇔ a ≤ i ∧ i < 2 ^ k + c)",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("i")
										below := d.Assume()
										located := d.Have(
											"i lies in the lower half, or is i − 2^k shifted up",
											"(i < 2 ^ k ⇒ i < 2 ^ k + c) ∧ "+
												"(¬(i < 2 ^ k) ⇒ "+
												"    i - 2 ^ k < 2 ^ k ∧ i - 2 ^ k + 2 ^ k = i ∧ a ≤ i ∧ (i < 2 ^ k + c ⇔ ¬(c ≤ i - 2 ^ k)))",
											ByArith(below, sizes, rising))
										d.Show(
											"read the two thresholds",
											By(below, located, rising, falling))
									}))
								start := c.Have(
									"the merger starts from a bitonic signal",
									"bitonic(2 ^ (k + 1), λj:num. p(k ^ 2 + 0, j))",
									By(
										c.Have(
											"k² + 0 is k²",
											"k ^ 2 + 0 = k ^ 2",
											ByArith()),
										ramp,
										BitonicOfInterval.At(
											c.TermAs[Nat]("2 ^ (k + 1)"),
											a,
											c.TermAs[Nat]("2 ^ k + c"),
											c.TermAs[Set[Nat]]("λj:num. p(k ^ 2, j)"))))
								ascendingRun := c.Have(
									"after the sorter every stage is ascending, and p runs it",
									Statement{
										Binders: "∀o l:num.",
										Hypotheses: []string{
											"k ^ 2 ≤ o",
											"o + l ≤ (k + 1) ^ 2",
										},
										Conclusion: "∀t j:num. " +
											"    t < l ∧ j < 2 ^ (k + 1) ⇒ " +
											"    (D(o + t, j) ⇔ j < cable_flip(k + 1, W(o + t), j)) ∧ " +
											"    (p(o + (t + 1), j) ⇔ cable_vote(k + 1, W(o + t), D(o + t), p(o + t), j))",
									},
									Derive(func(d *Argument) {
										d.FixAs[Nat]("o")
										d.FixAs[Nat]("l")
										window := d.Assume()
										d.FixAs[Nat]("t")
										j := d.FixAs[Nat]("j")
										below := d.Assume()
										time := d.TermAs[Nat]("o + t")
										facts := d.Have(
											"stage o + t comes after the sorter and before the end",
											"k ^ 2 ≤ o + t ∧ o + t < (k + 1) ^ 2 ∧ o + (t + 1) = o + t + 1",
											ByArith(window, below))
										d.Show(
											"read the schedule",
											By(below, facts, ascending.At(time, j), run.At(time, j)))
									}))
								windows := c.Have(
									"the merger's k + 1 stages and the padding's k stages both fit after the sorter",
									"k ^ 2 + (k + 1) ≤ (k + 1) ^ 2 ∧ k ^ 2 ≤ k ^ 2 + k + 1 ∧ k ^ 2 + k + 1 + k ≤ (k + 1) ^ 2",
									ByArith(sizes))
								mergerRun := c.Have(
									"stages k², …, k² + k are the (k+1)-bit merger",
									"(∀t:num. t < k + 1 ⇒ W(k ^ 2 + t) = k + 1 - 1 - t) ∧ "+
										"(∀t j:num. "+
										"    t < k + 1 ∧ j < 2 ^ (k + 1) ⇒ "+
										"    (D(k ^ 2 + t, j) ⇔ j < cable_flip(k + 1, W(k ^ 2 + t), j)) ∧ "+
										"    (p(k ^ 2 + (t + 1), j) ⇔ cable_vote(k + 1, W(k ^ 2 + t), D(k ^ 2 + t), p(k ^ 2 + t), j)))",
									Derive(func(d *Argument) {
										d.Do(SplitConjAll(
											Case(
												"along bits k, …, 0",
												ByArith(mergerBits)),
											Case(
												"ascending, as p runs",
												By(
													windows,
													nat_order.LessEqRefl,
													ascendingRun.At(d.TermAs[Nat]("k ^ 2"), d.TermAs[Nat]("k + 1"))))))
									}))
								next := c.TermAs[Nat]("k + 1")
								mergerW := c.TermAs[Fun[Nat, Nat]]("λu:num. W(k ^ 2 + u)")
								mergerD := c.TermAs[Fun2[Nat, Nat, Bool]]("λu:num. λj:num. D(k ^ 2 + u, j)")
								mergerP := c.TermAs[Fun2[Nat, Nat, Bool]]("λu:num. λj:num. p(k ^ 2 + u, j)")
								mergerStages := c.Have(
									"the merger's stages are ascending, and p runs them",
									"cable_ascending(k + 1, k + 1, λu:num. W(k ^ 2 + u), λu:num. λj:num. D(k ^ 2 + u, j)) ∧ "+
										"cable_vote_run(k + 1, "+
										"    k + 1, "+
										"    λu:num. W(k ^ 2 + u), "+
										"    λu:num. λj:num. D(k ^ 2 + u, j), "+
										"    λu:num. λj:num. p(k ^ 2 + u, j))",
									By(
										mergerRun,
										CableAscendingDef.At(next, next, mergerW, mergerD),
										CableVoteRunDef.At(next, next, mergerW, mergerD, mergerP)))
								merged := c.Have(
									"after the merger p is sorted",
									"cable_sorted(2 ^ (k + 1), p(k ^ 2 + (k + 1)))",
									By(mergerRun, mergerStages, start, BitonicMerge.At(next, mergerW, mergerD, mergerP)))
								paddingRun := c.Have(
									"the last k stages are ascending along bit 0",
									"(∀t:num. t < k ⇒ W(k ^ 2 + k + 1 + t) < k + 1) ∧ "+
										"(∀t j:num. "+
										"    t < k ∧ j < 2 ^ (k + 1) ⇒ "+
										"    (D(k ^ 2 + k + 1 + t, j) ⇔ j < cable_flip(k + 1, W(k ^ 2 + k + 1 + t), j)) ∧ "+
										"    (p(k ^ 2 + k + 1 + (t + 1), j) ⇔ "+
										"        cable_vote(k + 1, W(k ^ 2 + k + 1 + t), D(k ^ 2 + k + 1 + t), p(k ^ 2 + k + 1 + t), j)))",
									Derive(func(d *Argument) {
										d.Do(SplitConjAll(
											Case(
												"bit 0 is below k + 1",
												ByArith(paddingBits)),
											Case(
												"ascending, as p runs",
												By(windows, ascendingRun.At(d.TermAs[Nat]("k ^ 2 + k + 1"), k)))))
									}))
								paddingW := c.TermAs[Fun[Nat, Nat]]("λt:num. W(k ^ 2 + k + 1 + t)")
								paddingD := c.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. D(k ^ 2 + k + 1 + t, j)")
								paddingP := c.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λj:num. p(k ^ 2 + k + 1 + t, j)")
								paddingStages := c.Have(
									"the padding's stages are ascending, and p runs them",
									"cable_ascending(k + 1, "+
										"    k, "+
										"    λt:num. W(k ^ 2 + k + 1 + t), "+
										"    λt:num. λj:num. D(k ^ 2 + k + 1 + t, j)) ∧ "+
										"cable_vote_run(k + 1, "+
										"    k, "+
										"    λt:num. W(k ^ 2 + k + 1 + t), "+
										"    λt:num. λj:num. D(k ^ 2 + k + 1 + t, j), "+
										"    λt:num. λj:num. p(k ^ 2 + k + 1 + t, j))",
									By(
										paddingRun,
										CableAscendingDef.At(next, k, paddingW, paddingD),
										CableVoteRunDef.At(next, k, paddingW, paddingD, paddingP)))
								padded := c.Have(
									"ascending stages keep the sorted signal",
									"cable_sorted(2 ^ (k + 1), p(k ^ 2 + k + 1 + k))",
									By(
										paddingRun,
										paddingStages,
										c.Have(
											"the padding starts from the merged signal",
											"cable_sorted(2 ^ (k + 1), p(k ^ 2 + k + 1 + 0))",
											By(
												merged,
												c.Have(
													"k² + k + 1 + 0 is k² + (k + 1)",
													"k ^ 2 + k + 1 + 0 = k ^ 2 + (k + 1)",
													ByArith()))),
										SortedStaysSorted.At(next, k, paddingW, paddingD, paddingP)))
								c.Show(
									"k² + (k + 1) + k stages are all (k + 1)² of them",
									By(
										padded,
										c.Have(
											"the stages add up",
											"k ^ 2 + k + 1 + k = (k + 1) ^ 2",
											ByArith(sizes))))
							})),
					))
				})
		}),
})}

// BitonicNetwork — the bitonic sorting network on b-bit addresses: b² comparator stages,
// each comparing along one bit with opposite directions across every cable, sort every
// array of records and keep how often each value occurs. The schedule is the one that
// sorts every 0–1 signal; a stage commutes with every threshold "at least a", so the
// network sorts each threshold signal and hence the records, and each stage only
// relabels the records, so every count is kept.
var BitonicNetwork = bitonicNetworkThm{family.Add(registry.ProofEntry{
	Name: "BitonicNetwork",
	Key:  "prop_92da8061696818f4",
	Reading: "A bitonic sorting network of b² comparator stages on b-bit " +
		"addresses sorts every array of records and keeps how often each value occurs.",
	Build: family.Theorem(
		"∀b:num. ∃w:(num → num). ∃s:(num → num → bool). "+
			"    (∀t j:num. t < b ^ 2 ∧ j < 2 ^ b ⇒ w(t) < b ∧ (s(t, j) ⇔ ¬s(t, cable_flip(b, w(t), j)))) ∧ "+
			"    (∀x:(num → num). ∃r:(num → num → num). "+
			"        r(0) = x ∧ "+
			"        (∀t:num. t < b ^ 2 ⇒ r(t + 1) = cable_stage(b, w(t), s(t), r(t))) ∧ "+
			"        (∀i j:num. i ≤ j ∧ j < 2 ^ b ⇒ r(b ^ 2, i) ≤ r(b ^ 2, j)) ∧ "+
			"        (∀a:num. "+
			"            card({i:num | i < 2 ^ b ∧ r(b ^ 2, i) = a}) = card({i:num | i < 2 ^ b ∧ x(i) = a})))",
		func(arg *Argument, b *Expr[Nat]) {
			w, s, network := arg.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Bool]](
				BitonicSortSignals.At(b), "w", "s")
			known := arg.Conjuncts(
				network,
				"the stages are comparators",
				"the network sorts every 0–1 signal")
			comparators, sortsSignals := known[0], known[1]
			arg.Take(w)
			arg.Take(s)
			arg.Do(SplitConjAll(
				Case(
					"every stage compares along a bit below b, in opposite directions",
					By(comparators)),
				Case(
					"run from any input, the network sorts it and keeps its counts",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						r, recursion := c.ObtainAs[Fun2[Nat, Nat, Nat]](
							"the run of the stages from x",
							"∃r:(num → num → num). ∀n:num. x = r(0) ∧ r(suc(n)) = cable_stage(b, w(n), s(n), r(n))",
							By(nat_arith.PrimRecursion.At(
								c.TermAs[Fun2[Fun[Nat, Nat], Nat, Fun[Nat, Nat]]](
									"λy:(num → num). λn:num. cable_stage(b, w(n), s(n), y)"),
								x)))
						c.Take(r)
						steps := c.Conjuncts(
							c.Have(
								"r starts at x and takes one stage at a time",
								"r(0) = x ∧ (∀t:num. r(t + 1) = cable_stage(b, w(t), s(t), r(t)))",
								By(recursion, nat_arith.Add1)),
							"r starts at x",
							"r takes one stage at a time")
						starts, runs := steps[0], steps[1]
						counts := c.Have(
							"no stage changes how often a value occurs",
							Statement{
								Binders: "∀t:num.",
								Hypotheses: []string{
									"t ≤ b ^ 2",
								},
								Conclusion: "∀a:num. " +
									"    card({i:num | i < 2 ^ b ∧ r(t, i) = a}) = card({i:num | i < 2 ^ b ∧ x(i) = a})",
							},
							Derive(func(d *Argument) {
								d.Induct("t")
								d.Base(
									"at time 0, r is x",
									By(starts))
								d.Step(
									"a stage relabels the records through an involution",
									func(e *Argument, earlier Fact) {
										t := e.TermAs[Nat]("t")
										stillRunning := e.Assume()
										a := e.FixAs[Nat]("a")
										times := e.Have(
											"stage t is one of the b² stages",
											"t < b ^ 2 ∧ t ≤ b ^ 2 ∧ 0 < 2 ^ b ∧ suc(t) = t + 1",
											ByArith(stillRunning))
										π, permutes := e.ObtainAs[Fun[Nat, Nat]](
											"the involution the stage reads the records through",
											"∃π:(num → num). ∀j:num. "+
												"    j < 2 ^ b ⇒ π(j) < 2 ^ b ∧ π(π(j)) = j ∧ cable_stage(b, w(t), s(t), r(t), j) = r(t, π(j))",
											By(
												times,
												comparators.At(t),
												StagePermutes.At(
													b,
													e.TermAs[Nat]("w(t)"),
													e.TermAs[Set[Nat]]("s(t)"),
													e.TermAs[Fun[Nat, Nat]]("r(t)"))))
										relabel := e.Have(
											"so r(t + 1) is r(t) read through π",
											"∀j:num. j < 2 ^ b ⇒ π(j) < 2 ^ b ∧ π(π(j)) = j ∧ r(t + 1, j) = r(t, π(j))",
											By(runs.At(t), permutes))
										e.Show(
											"a relabeling keeps every count",
											By(
												times,
												relabel,
												earlier.At(a),
												RelabelingKeepsCounts.At(
													e.TermAs[Nat]("2 ^ b"),
													a,
													π,
													e.TermAs[Fun[Nat, Nat]]("r(t)"),
													e.TermAs[Fun[Nat, Nat]]("r(t + 1)"))))
									})
							}))
						c.Do(SplitConjAll(
							Case(
								"r starts at x",
								By(starts)),
							Case(
								"r runs the b² stages",
								By(runs)),
							Case(
								"r ends sorted: the threshold at r(b², i) is a 0–1 signal the network sorts",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									d.FixAs[Nat]("j")
									ordered := d.Assume()
									level := d.TermAs[Nat]("r(b ^ 2, i)")
									thresholds := d.Have(
										"the threshold signal at r(b², i) runs the network",
										"cable_vote_run(b, b ^ 2, w, s, λt:num. λk:num. r(b ^ 2, i) ≤ r(t, k))",
										Simp(Fwd(CableVoteRunDef)),
										Derive(func(e *Argument) {
											t := e.FixAs[Nat]("t")
											k := e.FixAs[Nat]("k")
											e.Assume()
											e.Show(
												"a stage commutes with the threshold",
												By(
													runs.At(t),
													ThresholdVote.At(
														b,
														e.TermAs[Nat]("w(t)"),
														level,
														e.TermAs[Set[Nat]]("s(t)"),
														e.TermAs[Fun[Nat, Nat]]("r(t)"),
														k)))
										}))
									d.Show(
										"r(b², i) is at least itself, so r(b², j) is at least r(b², i)",
										By(
											thresholds,
											ordered,
											nat_order.LessEqRefl,
											sortsSignals.At(d.TermAs[Fun2[Nat, Nat, Bool]]("λt:num. λk:num. r(b ^ 2, i) ≤ r(t, k)")),
											CableSortedDef.At(
												d.TermAs[Nat]("2 ^ b"),
												d.TermAs[Set[Nat]]("λk:num. r(b ^ 2, i) ≤ r(b ^ 2, k)"))))
								})),
							Case(
								"every count is kept",
								By(counts.At(c.TermAs[Nat]("b ^ 2")), nat_order.LessEqRefl))))
					})),
			))
		}),
})}
