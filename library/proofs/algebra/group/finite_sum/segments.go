// segments.go — finite sums over the naturals below a bound and over the
// segments 0 .. n, under a commutative monoid on a set: the clauses as the
// bound or the end grows by one, the prefix sums of a family summing to e
// as a primitive around the cycle of its indices, and the first term split
// off a segment.

package finite_sum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ModuleSumBelowClauses — the sum over the naturals below a bound, as
// the bound grows by one: below 0 there is nothing, and raising the
// bound from k to suc k adds the term at k, on the right as in the
// whole-type sums' clauses. The range below suc k is the range below k
// with the new index k laid in (BelowStrictClauses), where
// ModuleSumInsert adds F(k) on the left; the two terms commute.
var ModuleSumBelowClauses = moduleSumBelowClausesThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumBelowClauses",
	Key:  "prop_6e3a2160cb874c5c",
	Reading: "The terms are asked to lie in c only below suc(k): off the range the family " +
		"is not read. The clause at 0 needs no monoid law — the sum over ∅ is the fold's start.",
	Build: comm_monoid.CommMonoidOn.Law("∀F:(num → A). "+
		"    module_sum(op, e, {i:num | i < 0}, F) = e ∧ "+
		"    (∀k:num. "+
		"        (∀i:num. i < suc(k) ⇒ F(i) ∈ c) ⇒ "+
		"        module_sum(op, e, {i:num | i < suc(k)}, F) = "+
		"        op(module_sum(op, e, {i:num | i < k}, F), F(k)))",
		func(a *Argument, monoid comm_monoid.CommMonoidFact[on.C], F *Arrow[Nat, A]) {
			a.Do(SplitConj(
				Case(
					"below 0: the range is ∅, and the empty sum is e",
					Derive(func(b *Argument) {
						noneBelow := b.Have(
							"no natural stands below 0",
							"{i:num | i < 0} = ∅",
							Cite(num_segment.BelowStrictClauses))
						b.Show(
							"and the sum over ∅ is the fold's start",
							noneBelow.Rw(),
							Cite(ModuleSumEmpty, b.TermAs[Op[A]]("op"), b.TermAs[A]("e"), F))
					})),
				Case(
					"below suc k: one new index, k, is laid into the finite range below k",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						terms := b.Assume()
						below := b.TermAs[Set[Nat]]("{i:num | i < k}")
						oneMore := b.Have(
							"the range below suc k is the range below k with k laid in",
							"{i:num | i < suc(k)} = insert(k, {i:num | i < k})",
							Cite(num_segment.BelowStrictClauses))
						fresh := b.Have(
							"and k is not among them, nothing being below itself",
							"k ∉ {i:num | i < k}",
							BySets(nat_order.LessThanIrrefl.At(k)))
						top := b.MemberOf[on.C](F.Apply(k), b.Have(
							"F(k) lies in c",
							"F(k) ∈ c",
							ByArith(terms.At(k))))
						lower := b.Have(
							"and so do the terms below k",
							"∀i:num. i ∈ {i:num | i < k} ⇒ F(i) ∈ c",
							b.ForEach(func(i *Expr[Nat]) Action { return ByArith(terms.At(i)) }))
						finite := num_segment.FiniteBelowStrict.At(k)
						sum := b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, {i:num | i < k}, F)"),
							b.Have(
								"so the sum below k lies in c",
								"module_sum(op, e, {i:num | i < k}, F) ∈ c",
								By(finite, lower, ModuleSumIn.Read(monoid).At(below, F))))
						b.Show(
							"the sum below suc k is F(k) combined with the sum below k",
							CalcEq(
								Leg(
									b.TermAs[A]("op(F(k), module_sum(op, e, {i:num | i < k}, F))"),
									"k is a new index of the range below k",
									By(oneMore, finite, fresh, top, lower, ModuleSumInsert.Read(monoid).At(below, k, F))),
								FinalLeg(
									"and the two terms commute",
									By(comm_monoid.CommOn.Read(monoid).At(top, sum))),
							))
					})),
			))
		}),
})}

// ModuleSumCyclicPrimitive — a family F(0), …, F(d − 1) in c that sums to
// e has a primitive around the cycle 0 → 1 → … → d − 1 → 0: the prefix
// sums p(i) = Σ_{j<i} F(j) step by F(i), and the last step returns to the
// empty sum.
var ModuleSumCyclicPrimitive = moduleSumCyclicPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumCyclicPrimitive",
	Key:  "prop_2873cc3b8288d1b7",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀F:(num → A). ∀d:num.",
		Hypotheses: []string{
			"∀i:num. i < d ⇒ F(i) ∈ c",
			"«prefix»(d) = e",
		},
		Conclusion: "∃p:(num → A). ∀i:num. " +
			"    i < d ⇒ p(i) ∈ c ∧ p(COND(i + 1 = d, 0, i + 1)) = op(p(i), F(i))",
		Abbrev: Abbrev{{Name: "prefix", Text: "λj:num. module_sum(op, e, {i:num | i < j}, F)"}},
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			F *Arrow[Nat, A],
			d *Expr[Nat],
			hypotheses Fact,
		) {
			parts := a.Conjuncts(
				hypotheses,
				"the terms below d lie in c",
				"and sum to e")
			values, total := parts[0], parts[1]
			a.Take(a.TermAs[Fun[Nat, A]]("«prefix»"))
			i := a.FixAs[Nat]("i")
			iIn := a.Assume()
			below := a.Have(
				"the terms up to F(i) lie in c",
				"∀j:num. j < suc(i) ⇒ F(j) ∈ c",
				ByArith(values, iIn))
			prefixTerms := a.Have(
				"the terms of the prefix up to i lie in c",
				"∀j:num. j ∈ {k:num | k < i} ⇒ F(j) ∈ c",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					jIn := b.Assume()
					b.Show(
						"j < i < d",
						ByArith(
							values,
							iIn,
							b.Have(
								"j < i",
								"j < i",
								BySets(jIn))))
				}))
			prefixIn := a.Have(
				"so the prefix sum up to i lies in c",
				"«prefix»(i) ∈ c",
				By(
					prefixTerms,
					num_segment.FiniteBelowStrict.At(i),
					ModuleSumIn.Read(monoid).At(a.TermAs[Set[Nat]]("{k:num | k < i}"), F)))
			clauses := a.Conjuncts(
				ModuleSumBelowClauses.Read(monoid).At(F),
				"the empty prefix sums to e",
				"a prefix sum extends by its next term")
			next := a.Have(
				"adding F(i) to it gives the next prefix sum",
				"«prefix»(i + 1) = op(«prefix»(i), F(i))",
				By(below, clauses[1].At(i), nat_arith.Add1.At(i)))
			a.Cases(a.Term("i + 1 = d"))
			a.When(
				"the last step returns to the empty sum",
				func(b *Argument, last Fact) {
					b.Do(By(Normalized, last, prefixIn, next, total, clauses[0]))
				})
			a.Otherwise(
				"an earlier step reaches the next prefix sum",
				func(b *Argument, earlier Fact) {
					b.Do(By(earlier, prefixIn, next))
				})
		}),
})}

// ModuleSumSegmentClauses — the sum over the segment 0 .. n as n grows:
// over 0 .. 0 it is the one term F(0), and raising the end from n to
// n + 1 adds the term at n + 1, on the right as in ModuleSumBelowClauses.
var ModuleSumSegmentClauses = moduleSumSegmentClausesThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSegmentClauses",
	Key:  "prop_bdaea4abc1c8fcbc",
	Build: comm_monoid.CommMonoidOn.Law("∀F:(num → A). "+
		"    (F(0) ∈ c ⇒ module_sum(op, e, 0 .. 0, F) = F(0)) ∧ "+
		"    (∀n:num. "+
		"        (∀i:num. i ≤ n + 1 ⇒ F(i) ∈ c) ⇒ "+
		"        module_sum(op, e, 0 .. n + 1, F) = op(module_sum(op, e, 0 .. n, F), F(n + 1)))",
		func(a *Argument, monoid comm_monoid.CommMonoidFact[on.C], F *Arrow[Nat, A]) {
			zero := a.TermAs[Nat]("0")
			a.Do(SplitConj(
				Case(
					"over 0 .. 0 = {0} the sum is its one term",
					Derive(func(b *Argument) {
						first := b.Assume()
						b.Show(
							"a sum over a singleton is its term",
							Simp(Fwd(num_segment.Sing)),
							By(
								first,
								finite_set.FiniteSing.At(zero),
								set_basic.InSing,
								ModuleSumAtOneIndex.Read(monoid).At(b.TermAs[Set[Nat]]("{0}"), zero, F)))
					})),
				Case(
					"raising the end to n + 1 lays one new index into the segment",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						terms := b.Assume()
						top := b.TermAs[Nat]("n + 1")
						lower := b.TermAs[Set[Nat]]("0 .. n")
						oneMore := b.Have(
							"the segment to n + 1 is the segment to n with n + 1 laid in",
							"0 .. n + 1 = insert(n + 1, 0 .. n)",
							Simp(Rev(nat_arith.Add1)),
							ByArith(num_segment.Rec.At(zero, n)))
						fresh := b.Have(
							"and n + 1 is not in the segment to n",
							"n + 1 ∉ 0 .. n",
							Simp(Fwd(num_segment.Membership)),
							ByArith())
						last := b.MemberOf[on.C](F.Apply(top), b.Have(
							"F(n + 1) lies in c",
							"F(n + 1) ∈ c",
							ByArith(terms.At(top))))
						onLower := b.Have(
							"and so do the terms up to n",
							"∀i:num. i ∈ 0 .. n ⇒ F(i) ∈ c",
							Simp(Fwd(num_segment.Membership)),
							ByArith(terms))
						finite := num_segment.Finite.At(zero, n)
						sum := b.MemberOf[on.C](b.TermAs[A]("module_sum(op, e, 0 .. n, F)"), b.Have(
							"so the sum up to n lies in c",
							"module_sum(op, e, 0 .. n, F) ∈ c",
							By(finite, onLower, ModuleSumIn.Read(monoid).At(lower, F))))
						b.Show(
							"the sum to n + 1 is F(n + 1) combined with the sum to n",
							CalcEq(
								Leg(
									b.TermAs[A]("op(F(n + 1), module_sum(op, e, 0 .. n, F))"),
									"n + 1 is a new index of the segment to n",
									By(oneMore, finite, fresh, last, onLower, ModuleSumInsert.Read(monoid).At(lower, top, F))),
								FinalLeg(
									"and the two terms commute",
									By(comm_monoid.CommOn.Read(monoid).At(last, sum))),
							))
					})),
			))
		}),
})}

// ModuleSumSegmentFirst — a sum over the segment 0 .. n + 1 is its first
// term F(0) combined with the sum of the shifted terms F(i + 1) over
// 0 .. n: the segment is 0 laid into 1 .. n + 1 (num_segment.RecLeft), and
// 1 .. n + 1 is 0 .. n shifted by one (num_segment.OffsetImage).
var ModuleSumSegmentFirst = moduleSumSegmentFirstThm{family.Add(registry.ProofEntry{
	Name: "ModuleSumSegmentFirst",
	Key:  "prop_b14ffb82428b3a3",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀n:num. ∀F:(num → A).",
		Hypotheses: []string{
			"∀j:num. j ≤ n + 1 ⇒ F(j) ∈ c",
		},
		Conclusion: "module_sum(op, e, 0 .. n + 1, F) = " +
			"op(F(0), module_sum(op, e, 0 .. n, λi:num. F(i + 1)))",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			n *Expr[Nat],
			F *Arrow[Nat, A],
			terms Fact,
		) {
			zero, one, top := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("n + 1")
			lower, tail := a.TermAs[Set[Nat]]("0 .. n"), a.TermAs[Set[Nat]]("1 .. n + 1")
			split := a.Have(
				"the segment to n + 1 is 0 laid into 1 .. n + 1",
				"0 .. n + 1 = insert(0, 1 .. n + 1)",
				ByArith(num_segment.RecLeft.At(zero, top)))
			shifted := a.Have(
				"and 1 .. n + 1 is 0 .. n shifted by one",
				"1 .. n + 1 = image(λi:num. i + 1, 0 .. n)",
				By(num_segment.OffsetImage.At(zero, n, one)))
			fresh := a.Have(
				"0 is not in 1 .. n + 1",
				"0 ∉ 1 .. n + 1",
				Simp(Fwd(num_segment.Membership)),
				ByArith())
			first := a.Have(
				"F(0) lies in c",
				"F(0) ∈ c",
				ByArith(terms))
			onTail := a.Have(
				"and so do the terms on 1 .. n + 1",
				"∀j:num. j ∈ 1 .. n + 1 ⇒ F(j) ∈ c",
				Simp(Fwd(num_segment.Membership)),
				ByArith(terms))
			shiftedIn := a.Have(
				"so the shifted terms on 0 .. n lie in c",
				"∀i:num. i ∈ 0 .. n ⇒ F(i + 1) ∈ c",
				Simp(Fwd(num_segment.Membership)),
				ByArith(terms))
			injective := a.Have(
				"the shift by one is one-to-one",
				"injective_on(0 .. n, λi:num. i + 1)",
				Unfold(functions.InjectiveOnDef),
				ByArith())
			a.Show(
				"split off the first term, then shift the rest back by one",
				CalcEq(
					Leg(
						a.TermAs[A]("op(F(0), module_sum(op, e, 1 .. n + 1, F))"),
						"0 is a new index of 1 .. n + 1",
						By(
							split,
							fresh,
							first,
							onTail,
							num_segment.Finite.At(one, top),
							ModuleSumInsert.Read(monoid).At(tail, zero, F))),
					FinalLeg(
						"the sum over 1 .. n + 1 is the shifted sum over 0 .. n",
						By(
							shifted,
							shiftedIn,
							injective,
							num_segment.Finite.At(zero, n),
							ModuleSumImage.Read(monoid).At(lower, a.TermAs[Fun[Nat, Nat]]("λi:num. i + 1"), F))),
				))
		}),
})}
