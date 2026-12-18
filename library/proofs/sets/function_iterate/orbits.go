package function_iterate

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IterateStaysIn — the iterates of a point of S under a map of S into itself
// stay in S: by induction on the number of steps.
var IterateStaysIn = iterateStaysInThm{family.Add(registry.ProofEntry{
	Name: "IterateStaysIn",
	Key:  "prop_481cc3a7683af5e4",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀T:(A → A). ∀d:A. ∀k:num.",
		Hypotheses: []string{"∀x:A. x ∈ S ⇒ T(x) ∈ S", "d ∈ S"},
		Conclusion: "function_iterate(T, k, d) ∈ S",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Arrow[A, A],
		d *Expr[A],
		k *Expr[Nat],
		preserves, start Fact,
	) {
		a.Induct(k)
		a.Base(
			"the zero iterate is the starting point",
			Simp(Fwd(nat_arith.FunctionIterateZero)),
			By(start))
		a.Step(
			"one more application stays in S",
			func(b *Argument, previous Fact) {
				b.Do(Simp(Fwd(nat_arith.FunctionIterateSuc)))
				b.Show(
					"apply the map to an iterate already in S",
					By(previous, preserves.At(b.TermAs[A]("function_iterate(T, k, d)"))))
			})
	}),
})}

// IterateRepeats — a map of a finite set S into itself revisits a point
// within card(S) steps: among the first N + 1 iterates, N at least card(S),
// two coincide, and the earlier of the two comes first.
var IterateRepeats = iterateRepeatsThm{family.Add(registry.ProofEntry{
	Name: "IterateRepeats",
	Key:  "prop_ddab2650ebb61066",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀T:(A → A). ∀d:A. ∀N:num.",
		Hypotheses: []string{"finite(S)", "∀x:A. x ∈ S ⇒ T(x) ∈ S", "d ∈ S", "card(S) ≤ N"},
		Conclusion: "∃i j:num. i < j ∧ j ≤ N ∧ function_iterate(T, i, d) = function_iterate(T, j, d)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Arrow[A, A],
		d *Expr[A],
		N *Expr[Nat],
		finite, preserves, start, many Fact,
	) {
		orbit := a.TermAs[Fun[Nat, A]]("λk:num. function_iterate(T, k, d)")
		i, j, repeat := a.Obtain2(
			"two of the first N + 1 iterates coincide",
			"∃i j:num. i ≤ N ∧ j ≤ N ∧ i ≠ j ∧ function_iterate(T, i, d) = function_iterate(T, j, d)",
			By(
				finite,
				preserves,
				start,
				many,
				At(IterateStaysIn, S, T, d),
				num_segment.FiniteRangeRepeats.At(S, orbit, N)))
		a.Cases(a.TermAs[Bool]("i < j"))
		a.When(
			"the first index is the earlier visit",
			func(b *Argument, earlier Fact) {
				b.Take(i)
				b.Take(j)
				b.Show(
					"the two visits agree at the ordered indices",
					By(earlier, repeat))
			})
		a.Otherwise(
			"the second index is the earlier visit",
			func(b *Argument, earlier Fact) {
				b.Take(j)
				b.Take(i)
				b.Show(
					"the distinct indices are in the opposite order",
					ByArith(earlier, repeat))
			})
	}),
})}

// IterateShortcut — an orbit that revisits a point can skip the loop: if the
// i-th and the j-th iterates agree, i < j ≤ k, then k − j + i steps end where
// k steps do, the tail after the later visit attached at the earlier one.
var IterateShortcut = iterateShortcutThm{family.Add(registry.ProofEntry{
	Name: "IterateShortcut",
	Key:  "prop_54401907eac5c4f6",
	Build: family.Theorem(Statement{
		Binders:    "∀T:(A → A). ∀d:A. ∀i j k:num.",
		Hypotheses: []string{"i < j", "j ≤ k", "function_iterate(T, i, d) = function_iterate(T, j, d)"},
		Conclusion: "k - j + i < k ∧ function_iterate(T, k - j + i, d) = function_iterate(T, k, d)",
	}, func(
		a *Argument,
		T *Arrow[A, A],
		d *Expr[A],
		i, j, k *Expr[Nat],
		earlier, within, same Fact,
	) {
		a.Do(SplitConj(
			Case(
				"deleting the positive interval shortens the orbit",
				ByArith(earlier, within)),
			Case(
				"the same tail follows either visit to the repeated point",
				Derive(func(b *Argument) {
					tail := b.TermAs[Nat]("k - j")
					splitLength := b.Have(
						"the later visit and its tail account for the original length",
						"k - j + j = k",
						ByArith(within))
					b.Show(
						"attach the tail at the earlier visit",
						By(
							splitLength,
							same,
							nat_arith.FunctionIterateAdd.At(T, tail, i, d),
							nat_arith.FunctionIterateAdd.At(T, tail, j, d)))
				}))))
	}),
})}

// FirstHitBound — under a map of a finite set S into itself, the first time
// the orbit of a point of S reaches r is below card(S): an orbit of at least
// card(S) steps revisits a point, and skipping the loop reaches r sooner.
var FirstHitBound = firstHitBoundThm{family.Add(registry.ProofEntry{
	Name: "FirstHitBound",
	Key:  "prop_dc079f2a8787409d",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:(A → A). ∀d r:A. ∀k:num.",
		Hypotheses: []string{
			"finite(S)",
			"∀x:A. x ∈ S ⇒ T(x) ∈ S",
			"d ∈ S",
			"function_iterate(T, k, d) = r",
			"∀m:num. m < k ⇒ function_iterate(T, m, d) ≠ r",
		},
		Conclusion: "k < card(S)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Arrow[A, A],
		d, r *Expr[A],
		k *Expr[Nat],
		finite, preserves, start, hits, missesBefore Fact,
	) {
		many := a.Assuming(
			a.TermAs[Bool]("card(S) ≤ k"),
			"if k is below the size of S, the bound already holds",
			Given(func(b *Argument, few Fact) {
				b.Show(
					"S is larger than the length",
					ByArith(few))
			}))
		i, j, repeat := a.Obtain2As[Nat, Nat](
			"take two visits to the same point within the first k steps",
			"∃i j:num. i < j ∧ j ≤ k ∧ function_iterate(T, i, d) = function_iterate(T, j, d)",
			By(finite, preserves, start, many, IterateRepeats.At(S, T, d, k)))
		shortcut := a.Have(
			"remove the loop between the visits without changing the final point",
			"k - j + i < k ∧ function_iterate(T, k - j + i, d) = function_iterate(T, k, d)",
			By(repeat, IterateShortcut.At(T, d, i, j, k)))
		a.Show(
			"the shortcut contradicts the choice of the first hit",
			By(hits, shortcut, missesBefore.At(a.TermAs[Nat]("k - j + i"))))
	}),
})}

// IterateDropFirst — an orbit of positive length k from d is an orbit of
// length k − 1 from T(d).
var IterateDropFirst = iterateDropFirstThm{family.Add(registry.ProofEntry{
	Name: "IterateDropFirst",
	Key:  "prop_b213350e63efcd26",
	Build: family.Theorem(Statement{
		Binders:    "∀T:(A → A). ∀d r:A. ∀k:num.",
		Hypotheses: []string{"0 < k", "function_iterate(T, k, d) = r"},
		Conclusion: "function_iterate(T, k - 1, T(d)) = r",
	}, func(
		a *Argument,
		T *Arrow[A, A],
		d, r *Expr[A],
		k *Expr[Nat],
		positive, hits Fact,
	) {
		remaining := a.TermAs[Nat]("k - 1")
		count := a.Have(
			"the remaining length is one step shorter",
			"suc(k - 1) = k",
			ByArith(positive))
		a.Show(
			"start the remaining orbit at the image of d",
			By(count, hits, nat_arith.FunctionIterateSucInner.At(T, remaining, d)))
	}),
})}

// EventuallyPeriodic — the orbit of a point of a finite set S under a map of
// S into itself reaches a periodic point: the first iterate that the orbit
// revisits, with the gap between the two visits as its period.
var EventuallyPeriodic = eventuallyPeriodicThm{family.Add(registry.ProofEntry{
	Name: "EventuallyPeriodic",
	Key:  "prop_a391b8cf6c57a656",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀T:(A → A). ∀d:A.",
		Hypotheses: []string{"finite(S)", "∀x:A. x ∈ S ⇒ T(x) ∈ S", "d ∈ S"},
		Conclusion: "∃r:A. " +
			"    (∃k:num. function_iterate(T, k, d) = r) ∧ (∃p:num. 0 < p ∧ function_iterate(T, p, r) = r)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Arrow[A, A],
		d *Expr[A],
		finite, preserves, start Fact,
	) {
		size := a.TermAs[Nat]("card(S)")
		i, _, repeat := a.Obtain2(
			"the orbit revisits a point within card(S) steps",
			"∃i j:num. i < j ∧ j ≤ card(S) ∧ function_iterate(T, i, d) = function_iterate(T, j, d)",
			By(finite, preserves, start, nat_order.LessEqRefl.At(size), IterateRepeats.At(S, T, d, size)))
		a.Take(a.TermAs[A]("function_iterate(T, i, d)"))
		a.Do(SplitConj(
			Case(
				"the repeated point is visited at step i",
				Witness(i),
				Basic()),
			Case(
				"the gap between the visits is a positive period",
				Derive(func(b *Argument) {
					p := b.TermAs[Nat]("j - i")
					b.Take(p)
					b.Do(SplitConj(
						Case(
							"the two visits are at distinct steps",
							ByArith(repeat)),
						Case(
							"advancing by the gap gives the second visit",
							Derive(func(c *Argument) {
								sum := c.Have(
									"the gap added to the earlier step gives the later step",
									"j - i + i = j",
									ByArith(repeat))
								c.Show(
									"the two visits have the same value",
									By(sum, repeat, At(nat_arith.FunctionIterateAdd, T, p, i, d)))
							}))))
				}))))
	}),
})}

// PeriodicRepresentative — a map T of a finite set S into itself picks in
// every orbit a periodic point that the orbit reaches, the same for a point
// and its image: choose a point of the set of periodic points the orbit of d
// reaches, a set the orbit of T(d) reaches too, since a full period makes an
// orbit long enough to drop its first step.
var PeriodicRepresentative = periodicRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "PeriodicRepresentative",
	Key:  "prop_8c02849d8b0fbe33",
	Build: family.Sections(Statement{
		Binders:    "∀S:set(A). ∀T:(A → A).",
		Hypotheses: []string{"finite(S)", "∀x:A. x ∈ S ⇒ T(x) ∈ S"},
		Conclusion: "∃r:(A → A). " +
			"    (∀d:A. d ∈ S ⇒ ∃k:num. function_iterate(T, k, d) = r(d)) ∧ (∀d:A. r(d) = r(T(d)))",
		Abbrev: Abbrev{
			{Name: "periodic points", Text: "λ(T:A → A) (u:A). " +
				"    {z:A | " +
				"        (∃k:num. function_iterate(T, k, u) = z) ∧ " +
				"        (∃p:num. 0 < p ∧ function_iterate(T, p, z) = z)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		pickPoint := ctx.Lemma("∃q:(set(A) → A). ∀K:set(A). K ≠ ∅ ⇒ q(K) ∈ K",
			func(a *Argument) {
				nonemptySets := a.TermAs[Set[Set[A]]]("{K:set(A) | K ≠ ∅}")
				membership := a.TermAs[Fun2[Set[A], A, Bool]]("λ(K:set(A)) (z:A). z ∈ K")
				inEach := a.Have(
					"every nonempty set offers a point to choose",
					"∀K:set(A). K ∈ {K:set(A) | K ≠ ∅} ⇒ ∃z:A. z ∈ K",
					BySets())
				a.Show(
					"make the choice a function of the set alone",
					By(inEach, functions.ChooseOn.At(membership, nonemptySets)))
			})

		shiftReach := ctx.Lemma(Statement{
			Binders:    "∀T:(A → A). ∀d r:A.",
			Hypotheses: []string{"∃p:num. 0 < p ∧ function_iterate(T, p, r) = r"},
			Conclusion: "(∃k:num. function_iterate(T, k, d) = r) ⇔ (∃k:num. function_iterate(T, k, T(d)) = r)",
		}, func(a *Argument, T *Arrow[A, A], d, r *Expr[A], periodic Fact) {
			a.Iff()
			a.Forward(
				"a full period makes the orbit long enough to drop its first step",
				func(b *Argument, reaches Fact) {
					p, period := b.Unpack(periodic, "p")
					k, hit := b.Unpack(reaches, "k")
					longer := b.TermAs[Nat]("p + k")
					positive := b.Have(
						"the additional period makes the length positive",
						"0 < p + k",
						ByArith(period))
					returns := b.Have(
						"the added steps return to the same point",
						"function_iterate(T, p + k, d) = r",
						By(Normalized, period, hit, At(nat_arith.FunctionIterateAdd, T, p, k, d)))
					b.Take(b.TermAs[Nat]("p + k - 1"))
					b.Show(
						"remove the first step from the longer orbit",
						By(positive, returns, IterateDropFirst.At(T, d, r, longer)))
				})
			a.Backward(
				"prefix the first step to an orbit from the image",
				func(b *Argument, reaches Fact) {
					k, hit := b.Unpack(reaches, "k")
					b.Take(b.TermAs[Nat]("suc(k)"))
					b.Show(
						"the prefixed orbit ends at r",
						By(Normalized, hit, At(nat_arith.FunctionIterateSucInner, T, k, d)))
				})
		})

		periodicStep := ctx.Lemma("∀T:(A → A). ∀d:A. «periodic points»(T, d) = «periodic points»(T, T(d))",
			func(a *Argument, T *Arrow[A, A], d *Expr[A]) {
				a.Do(Simp(
					Fwd(set_basic.Extension),
					Fwd(set_basic.SetComprehensionDef),
					Fwd(set_basic.SetMemberDef),
					Fwd(set_basic.ComprehensionSpecDef)))
				a.FixAs[A]()
				a.Iff()
				a.Forward(
					"a periodic point stays reachable after the first step",
					func(b *Argument, inSet Fact) {
						z, candidate := b.Unpack(inSet, "z")
						b.Take(z)
						b.Show(
							"keep the same periodic point and shift the orbit",
							By(candidate, At(shiftReach, T, d, z)))
					})
				a.Backward(
					"a periodic point reachable from the image is reachable from d",
					func(b *Argument, inSet Fact) {
						z, candidate := b.Unpack(inSet, "z")
						b.Take(z)
						b.Show(
							"keep the same point and prefix a step",
							By(candidate, At(shiftReach, T, d, z)))
					})
			})

		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[Set[A]],
			T *Arrow[A, A],
			finite, preserves Fact,
		) {
			_, chosen := a.Unpack(pickPoint, "q")
			a.Take(a.TermAs[Fun[A, A]]("λd:A. q(«periodic points»(T, d))"))
			a.Do(SplitConj(
				Case(
					"the point chosen from the eventual cycle is reached by an iterate",
					Derive(func(b *Argument) {
						d := b.FixAs[A]()
						inS := b.Assume()
						points := b.TermAs[Set[A]]("«periodic points»(T, d)")
						inhabited := b.Have(
							"the orbit reaches a periodic point",
							"∃z:A. z ∈ «periodic points»(T, d)",
							BySets(finite, preserves, inS, EventuallyPeriodic.At(S, T, d)))
						nonempty := b.Have(
							"there is a periodic point to choose",
							"«periodic points»(T, d) ≠ ∅",
							By(inhabited, set_basic.MemberNotEmpty.At(points)))
						inCycle := b.Have(
							"the chosen point belongs to the eventual cycle",
							"q(«periodic points»(T, d)) ∈ «periodic points»(T, d)",
							By(nonempty, chosen.At(points)))
						b.Show(
							"membership supplies an orbit to the representative",
							BySets(inCycle))
					})),
				Case(
					"a point and its image have the same eventual cycle and hence the same choice",
					Derive(func(b *Argument) {
						d := b.FixAs[A]()
						b.Show(
							"the choice function gets the same set from both points",
							By(At(periodicStep, T, d)))
					}))))
		})
	}),
})}

// FirstHitZero — the orbit of d first reaches r at step 0 exactly when d is r.
var FirstHitZero = firstHitZeroThm{family.Add(registry.ProofEntry{
	Name: "FirstHitZero",
	Key:  "prop_a248f07eb89949f6",
	Build: family.Theorem(Statement{
		Binders: "∀T:(A → A). ∀d r:A. ∀k:num.",
		Hypotheses: []string{
			"function_iterate(T, k, d) = r",
			"∀m:num. m < k ⇒ function_iterate(T, m, d) ≠ r",
		},
		Conclusion: "k = 0 ⇔ d = r",
	}, func(
		a *Argument,
		T *Arrow[A, A],
		d, r *Expr[A],
		k *Expr[Nat],
		hits, missesBefore Fact,
	) {
		a.Iff()
		a.Forward(
			"the zero iterate is the starting point",
			func(b *Argument, zeroLength Fact) {
				b.Show(
					"the starting point equals r",
					By(zeroLength, hits, nat_arith.FunctionIterateZero.At(T, d)))
			})
		a.Backward(
			"an orbit starting at its target already reaches it at step zero",
			func(b *Argument, startsAt Fact) {
				zero := b.TermAs[Nat]("0")
				reaches := b.Have(
					"the zero iterate reaches r",
					"function_iterate(T, 0, d) = r",
					By(Normalized, startsAt, nat_arith.FunctionIterateZero.At(T, d)))
				b.Show(
					"the first hit therefore is at step zero",
					ByArith(reaches, missesBefore.At(zero)))
			})
	}),
})}

// FirstHitStep — away from r, the orbit of d first reaches r one step later
// than the orbit of T(d) does: dropping the first step of the one gives an
// orbit from T(d), and prefixing it to the other an orbit from d.
var FirstHitStep = firstHitStepThm{family.Add(registry.ProofEntry{
	Name: "FirstHitStep",
	Key:  "prop_da357f7d7ff87f68",
	Build: family.Theorem(Statement{
		Binders: "∀T:(A → A). ∀d r:A. ∀k l:num.",
		Hypotheses: []string{
			"d ≠ r",
			"function_iterate(T, k, d) = r",
			"∀m:num. m < k ⇒ function_iterate(T, m, d) ≠ r",
			"function_iterate(T, l, T(d)) = r",
			"∀m:num. m < l ⇒ function_iterate(T, m, T(d)) ≠ r",
		},
		Conclusion: "k = 1 + l",
	}, func(
		a *Argument,
		T *Arrow[A, A],
		d, r *Expr[A],
		k, l *Expr[Nat],
		away, hits, missesBefore, nextHits, nextMissesBefore Fact,
	) {
		nonzero := a.Have(
			"the orbit from a point other than r first reaches it at a nonzero step",
			"k ≠ 0",
			By(away, hits, missesBefore, FirstHitZero.At(T, d, r, k)))
		positive := a.Have(
			"the orbit has a first step to remove",
			"0 < k",
			ByArith(nonzero))
		remainder := a.TermAs[Nat]("k - 1")
		prefixed := a.TermAs[Nat]("suc(l)")
		dropped := a.Have(
			"dropping the first step gives an orbit from T(d)",
			"function_iterate(T, k - 1, T(d)) = r",
			By(positive, hits, IterateDropFirst.At(T, d, r, k)))
		lower := a.Have(
			"the remaining length bounds the first hit from T(d)",
			"l ≤ k - 1",
			ByArith(dropped, nextMissesBefore.At(remainder)))
		prefix := a.Have(
			"prefixing the step gives an orbit from d",
			"function_iterate(T, suc(l), d) = r",
			By(Normalized, nextHits, nat_arith.FunctionIterateSucInner.At(T, l, d)))
		upper := a.Have(
			"the prefixed length bounds the first hit from d",
			"k ≤ suc(l)",
			ByArith(prefix, missesBefore.At(prefixed)))
		a.Show(
			"the two first hits differ by exactly one step",
			ByArith(lower, upper, positive))
	}),
})}

// FirstHitChoice — when the orbit of every point d of S reaches r(d), some
// h(d) is the first step at which it does: the least such step, by
// well-ordering, chosen at each point.
var FirstHitChoice = firstHitChoiceThm{family.Add(registry.ProofEntry{
	Name: "FirstHitChoice",
	Key:  "prop_1194ad6b5b1fa8f0",
	Build: family.Theorem(Statement{
		Binders:    "∀S:set(A). ∀T r:(A → A).",
		Hypotheses: []string{"∀d:A. d ∈ S ⇒ ∃k:num. function_iterate(T, k, d) = r(d)"},
		Conclusion: "∃h:(A → num). ∀d:A. " +
			"    d ∈ S ⇒ " +
			"    function_iterate(T, h(d), d) = r(d) ∧ (∀m:num. m < h(d) ⇒ function_iterate(T, m, d) ≠ r(d))",
	}, func(a *Argument, S *Expr[Set[A]], T, r *Arrow[A, A], reaches Fact) {
		leastPredicate := a.TermAs[Fun2[A, Nat, Bool]](
			"λ(d:A) (k:num). " +
				"    function_iterate(T, k, d) = r(d) ∧ (∀m:num. m < k ⇒ function_iterate(T, m, d) ≠ r(d))")
		least := a.Have(
			"the steps at which the orbit of a point of S reaches its representative have a least element",
			Statement{
				Binders:    "∀d:A.",
				Hypotheses: []string{"d ∈ S"},
				Conclusion: "∃k:num. " +
					"    function_iterate(T, k, d) = r(d) ∧ (∀m:num. m < k ⇒ function_iterate(T, m, d) ≠ r(d))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[A]()
				inS := b.Assume()
				hits := b.TermAs[Set[Nat]]("λk:num. function_iterate(T, k, d) = r(d)")
				b.Show(
					"apply well-ordering to those steps",
					By(inS, reaches.At(d), nat_order.WellOrdering.At(hits)))
			}))
		a.Show(
			"choose the least step at each point",
			By(least, functions.ChooseOn.At(leastPredicate, S)))
	}),
})}

// IterateWalks — when every step x ↦ T(x) from a point of S, a set T maps
// into itself, is joined both ways by walks of E, so is every iterate: by
// induction on the number of steps, a walk to the iterate before extended by
// one more step.
var IterateWalks = iterateWalksThm{family.Add(registry.ProofEntry{
	Name: "IterateWalks",
	Key:  "prop_9f3862a8b943d1c5",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:(A → A). ∀E:(A → A → bool). ∀d:A. ∀k:num.",
		Hypotheses: []string{
			"∀x:A. x ∈ S ⇒ T(x) ∈ S",
			"∀x:A. x ∈ S ⇒ reflexive_transitive_closure(E, x, T(x)) ∧ reflexive_transitive_closure(E, T(x), x)",
			"d ∈ S",
		},
		Conclusion: "reflexive_transitive_closure(E, d, function_iterate(T, k, d)) ∧ " +
			"reflexive_transitive_closure(E, function_iterate(T, k, d), d)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Arrow[A, A],
		E *Arrow2[A, A, Bool],
		d *Expr[A],
		k *Expr[Nat],
		preserves, localWalk, start Fact,
	) {
		a.Induct(k)
		a.Base(
			"the zero iterate gives empty walks in both directions",
			Simp(Fwd(nat_arith.FunctionIterateZero)),
			By(closure.ReflexiveTransitiveClosureDef.At(E, d, d)))
		a.Step(
			"extend each walk by one more step",
			func(b *Argument, previous Fact) {
				b.Do(Simp(Fwd(nat_arith.FunctionIterateSuc)))
				mid := b.TermAs[A]("function_iterate(T, k, d)")
				next := b.TermAs[A]("T(function_iterate(T, k, d))")
				inS := b.Have(
					"the iterate is still in S",
					"function_iterate(T, k, d) ∈ S",
					By(preserves, start, IterateStaysIn.At(S, T, d, k)))
				step := b.Have(
					"the next step has walks in both directions",
					"reflexive_transitive_closure(E, function_iterate(T, k, d), T(function_iterate(T, k, d))) ∧ "+
						"reflexive_transitive_closure(E, T(function_iterate(T, k, d)), function_iterate(T, k, d))",
					By(inS, localWalk.At(mid)))
				b.Show(
					"concatenate at the previous iterate in each direction",
					By(
						previous,
						step,
						closure.ReflexiveTransitiveClosureTransitive.At(E, d, mid, next),
						closure.ReflexiveTransitiveClosureTransitive.At(E, next, mid, d)))
			})
	}),
})}
