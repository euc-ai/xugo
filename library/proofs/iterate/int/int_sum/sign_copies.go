package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SignCopies — integer weights g(j), j < r, each at most G in absolute value, are the sums of at
// most r·G signs: there are n ≤ r·G copies, the copy i lying over the record π(i) < r with a
// weight γ(i) of absolute value at most 1, and the weights of the copies over a record j add up
// to g(j). By induction on r: the record r receives |g(r)| new copies, numbered from n on, each
// with the sign of g(r) as its weight.
var SignCopies = signCopiesThm{family.Add(registry.ProofEntry{
	Name: "SignCopies",
	Key:  "prop_76b725755a40ef2b",
	Build: family.Sections(Statement{
		Binders: "∀r G:num. ∀g:(num → int).",
		Hypotheses: []string{
			"∀j:num. j < r ⇒ |g(j)| ≤ int_of_num(G)",
		},
		Conclusion: "∃n:num. ∃π:(num → num). ∃γ:(num → int). " +
			"    n ≤ r * G ∧ " +
			"    (∀i:num. i < n ⇒ π(i) < r ∧ |γ(i)| ≤ int_of_num(1)) ∧ " +
			"    (∀j:num. j < r ⇒ Σ_{i∈{i:num | i < n ∧ π(i) = j}} γ(i) = g(j))",
	}, signCopiesSections),
})}

func signCopiesSections(ctx *Script, headline string) *GoalStackNode {
	// There are k numbers from n on below n + k.
	segment := ctx.Lemma(
		"∀n k:num. finite({i:num | n ≤ i ∧ i < n + k}) ∧ card({i:num | n ≤ i ∧ i < n + k}) = k",
		func(a *Argument, n, k *Expr[Nat]) {
			upper := a.TermAs[Set[Nat]]("{i:num | i < n + k}")
			lower := a.TermAs[Set[Nat]]("{i:num | i < n}")
			top := a.TermAs[Nat]("n + k")
			difference := a.Have(
				"they are the numbers below n + k that are not below n",
				"{i:num | n ≤ i ∧ i < n + k} = {i:num | i < n + k} ∖ {i:num | i < n}",
				BySets(nat_order.NotLessThan))
			a.Show(
				"of the n + k numbers below n + k, the n below n are left out",
				ByArith(
					difference,
					cardinality.CardDiff.At(upper, lower),
					finite_set.FiniteDiff.At(upper, lower),
					num_segment.FiniteBelowStrict.At(top),
					num_segment.CardBelowStrict.At(top),
					num_segment.CardBelowStrict.At(n),
					num_segment.BelowStrictMono.At(n, top)))
		})

	return ctx.Theorem(headline, func(a *Argument, r, G *Expr[Nat], g *Arrow[Nat, Int]) {
		a.Induct(r)
		a.Base(
			"with no record there is nothing to copy",
			func(b *Argument) {
				b.Assume()
				b.Take(b.TermAs[Nat]("0"))
				b.Take(b.TermAs[Fun[Nat, Nat]]("λi:num. 0"))
				b.Take(b.TermAs[Fun[Nat, Int]]("λi:num. int_of_num(0)"))
				b.Show(
					"every clause speaks of a number below 0",
					ByArith())
			})
		a.Step(
			"the record r receives |g(r)| new copies, numbered after the old ones, with the sign of g(r)",
			func(b *Argument, ih Fact) {
				bounded := b.Assume()
				n, _, γ, old := b.Obtain3As[Nat, Fun[Nat, Nat], Fun[Nat, Int]](
					"the records below r have their copies",
					"∃n:num. ∃π:(num → num). ∃γ:(num → int). "+
						"    n ≤ r * G ∧ "+
						"    (∀i:num. i < n ⇒ π(i) < r ∧ |γ(i)| ≤ int_of_num(1)) ∧ "+
						"    (∀j:num. j < r ⇒ Σ_{i∈{i:num | i < n ∧ π(i) = j}} γ(i) = g(j))",
					ByArith(bounded, ih))
				copies := b.Conjuncts(
					old,
					"at most r·G of them",
					"each over a record below r, with a weight at most 1 in size",
					"and the weights over each record below r add up to its weight")
				oldCount, oldLies, oldSums := copies[0], copies[1], copies[2]
				k, size := b.ObtainAs[Nat](
					"the size of g(r) is a natural number k",
					"∃k:num. |g(r)| = int_of_num(k)",
					ByArith(int_embed.OfNumExists.At(b.TermAs[Int]("|g(r)|"))))
				over, overDef := b.LetAs[Fun[Nat, Nat]]("π'", "λi:num. COND(i < n, π(i), r)")
				weight, weightDef := b.LetAs[Fun[Nat, Int]]("γ'", "λi:num. COND(i < n, γ(i), int_sgn(g(r)))")
				kept := b.Have(
					"the copies below n keep their records and weights",
					"∀i:num. i < n ⇒ π'(i) = π(i) ∧ γ'(i) = γ(i)",
					ByArith(weightDef, overDef))
				added := b.Have(
					"the copies from n on lie over r with the sign of g(r)",
					"∀i:num. n ≤ i ⇒ π'(i) = r ∧ γ'(i) = int_sgn(g(r))",
					ByArith(weightDef, overDef))
				count := b.Have(
					"with the k new copies there are at most (r + 1)·G",
					"n + k ≤ suc(r) * G",
					ByArith(bounded.At(r), oldCount, size))
				bounds := b.Have(
					"each copy lies over a record up to r, with a weight at most 1 in size",
					"∀i:num. i < n + k ⇒ π'(i) < suc(r) ∧ |γ'(i)| ≤ int_of_num(1)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Assume()
						c.Cases(c.TermAs[Bool]("i < n"))
						c.When(
							"an old copy has its old record and weight",
							func(d *Argument, isOld Fact) {
								d.Show(
									"which the hypothesis bounds",
									ByArith(oldLies.At(i), kept.At(i), isOld))
							})
						c.Otherwise(
							"a new copy lies over r",
							func(d *Argument, isNew Fact) {
								d.Show(
									"and a sign is at most 1 in size",
									ByArith(isNew, added.At(i)))
							})
					}))
				sums := b.Have(
					"the weights of the copies over each record up to r add up to its weight",
					"∀j:num. j < suc(r) ⇒ Σ_{i∈{i:num | i < n + k ∧ π'(i) = j}} γ'(i) = g(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						upTo := c.Assume()
						c.Cases(c.TermAs[Bool]("j < r"))
						c.When(
							"a record below r keeps its copies",
							func(d *Argument, below Fact) {
								same := d.Have(
									"the copies over j are the old ones",
									"{i:num | i < n + k ∧ π'(i) = j} = {i:num | i < n ∧ π(i) = j}",
									Simp(Fwd(set_basic.Extension)),
									d.ForEach(func(x *Expr[Nat]) Action {
										return ByArith(kept.At(x), added.At(x), below)
									}))
								d.Show(
									"with their old weights, which add up to g(j)",
									By(
										same,
										oldSums.At(j),
										below,
										kept,
										Congruence.At(d.TermAs[Set[Nat]]("{i:num | i < n ∧ π(i) = j}"), weight, γ)))
							})
						c.Otherwise(
							"the record r has the new copies",
							func(d *Argument, notBelow Fact) {
								fresh := d.TermAs[Set[Nat]]("{i:num | n ≤ i ∧ i < n + k}")
								sign := d.TermAs[Int]("int_sgn(g(r))")
								onlyNew := d.Have(
									"the copies over j are the k numbers from n on",
									"{i:num | i < n + k ∧ π'(i) = j} = {i:num | n ≤ i ∧ i < n + k}",
									Simp(Fwd(set_basic.Extension)),
									d.ForEach(func(x *Expr[Nat]) Action {
										return ByArith(notBelow, oldLies.At(x), kept.At(x), added.At(x), upTo)
									}))
								signs := d.Have(
									"k copies of the sign add up to k times the sign",
									"Σ_{i∈{i:num | n ≤ i ∧ i < n + k}} int_sgn(g(r)) = int_of_num(k) * int_sgn(g(r))",
									ByArith(Const.At(fresh, sign), At(segment, n, k)))
								d.Show(
									"and |g(r)| times the sign of g(r) is g(r)",
									ByArith(
										notBelow,
										upTo,
										onlyNew,
										added,
										size,
										signs,
										Congruence.At(fresh, weight, d.TermAs[Fun[Nat, Int]]("λi:num. int_sgn(g(r))"))))
							})
					}))
				b.Take(b.TermAs[Nat]("n + k"))
				b.Take(over)
				b.Take(weight)
				b.Show(
					"these are copies for the records up to r",
					By(count, bounds, sums))
			})
	})
}
