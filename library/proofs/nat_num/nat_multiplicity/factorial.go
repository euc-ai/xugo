// factorial.go — Legendre's formula for the multiplicity of a prime in n!,
// its descent from k! to ⌊k/p⌋!, and the bound (p − 1)·v_p(k!) < k.

package nat_multiplicity

import (
	"github.com/euc-ai/xugo/ext"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// Legendre — Legendre's formula: the multiplicity of a prime p in n! is
// Σ_{i∈1 .. n} div(n, pⁱ). By induction on n. At 0, 0! = 1 has multiplicity
// 0 and the sum is empty. From n to n + 1: (n + 1)! = (n + 1)·n!, so the
// multiplicity grows by v_p(n + 1) (MultiplicityMul); each quotient
// div(n, pⁱ) grows by one exactly when pⁱ divides n + 1
// (nat_divides.DivSucIndicator), and the indicators count v_p(n + 1)
// (MultiplicityAsCount); the new term div(n, pⁿ⁺¹) is 0, as n < pⁿ⁺¹.
var Legendre = legendreThm{family.Add(registry.ProofEntry{
	Name: "Legendre",
	Key:  "prop_3cad985cfcd7081e",
	Build: family.Theorem(Statement{
		Binders: "∀p n:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "nat_multiplicity(p, factorial(n)) = Σ_{i∈1 .. n} div(n, p ^ i)",
	}, func(a *Argument, p *Expr[Nat], prime Fact) {
		base := a.Have(
			"a prime is at least 2",
			"2 ≤ p",
			By(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		n := ext.As[Nat](a.Binder("n"))
		a.Induct(n)
		a.Base(
			"0! = 1 has multiplicity 0, and the sum over 1 .. 0 is empty",
			func(b *Argument) {
				one, zero := b.TermAs[Nat]("1"), b.TermAs[Nat]("0")
				atOne := b.Have(
					"p⁰ = 1 divides 1 and p¹ = p does not, so the multiplicity of p in 1 is 0",
					"nat_multiplicity(p, 1) = 0",
					ByArith(
						base,
						MultiplicityUnique.At(p, one, zero),
						nat_arith.NatPow,
						nat_divides.DividesRefl.At(one),
						nat_arith.PowOne.At(p),
						nat_divides.DividesOne.At(p)))
				b.Show(
					"both sides are 0",
					ByArith(
						atOne,
						nat_arith.Factorial,
						nat_sum.IntervalClauses.At(one, zero, b.TermAs[Fun[Nat, Nat]]("λi:num. div(0, p ^ i)"))))
			})
		a.Step(
			"from n to n + 1 both sides grow by the multiplicity of p in n + 1",
			func(b *Argument, ih Fact) {
				one := b.TermAs[Nat]("1")
				sn := b.TermAs[Nat]("suc(n)")
				quotients := b.TermAs[Fun[Nat, Nat]]("λi:num. div(n, p ^ i)")
				product := b.Have(
					"(n + 1)! = (n + 1)·n!, and the multiplicity adds over the product",
					"nat_multiplicity(p, factorial(suc(n))) = "+
						"nat_multiplicity(p, suc(n)) + nat_multiplicity(p, factorial(n))",
					By(
						prime,
						nat_arith.Factorial,
						peano.SucNotZero.At(n),
						MultiplicityMul.At(p, sn, b.TermAs[Nat]("factorial(n)")),
						nat_arith.FactorialNonzero.At(n)))
				grows := b.Have(
					"each quotient by pⁱ grows by one exactly when pⁱ divides n + 1",
					"∀i:num. div(suc(n), p ^ i) = div(n, p ^ i) + COND(p ^ i ∣ suc(n), 1, 0)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						nonzero := c.Have(
							"pⁱ ≠ 0, as p ≥ 2",
							"p ^ i ≠ 0",
							ByArith(base, nat_arith.PowEqZero.At(p, i)))
						c.Show(
							"DivSucIndicator at d = pⁱ",
							By(
								Normalized,
								nonzero,
								nat_divides.DivSucIndicator.At(n, c.TermAs[Nat]("p ^ i")),
								nat_arith.Add1.At(n)))
					}))
				split := b.Have(
					"so the quotients at n + 1 sum to those of n over 1 .. n + 1, plus the count",
					"Σ_{i∈1 .. suc(n)} div(suc(n), p ^ i) = "+
						"Σ_{i∈1 .. suc(n)} div(n, p ^ i) + Σ_{i∈1 .. suc(n)} COND(p ^ i ∣ suc(n), 1, 0)",
					By(
						grows,
						nat_sum.Add.At(
							quotients,
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(p ^ i ∣ suc(n), 1, 0)"),
							b.TermAs[Set[Nat]]("1 .. suc(n)")),
						num_segment.Finite.At(one, sn)))
				vanish := b.Have(
					"the new quotient div(n, pⁿ⁺¹) is 0, as n < pⁿ⁺¹",
					"Σ_{i∈1 .. suc(n)} div(n, p ^ i) = Σ_{i∈1 .. n} div(n, p ^ i)",
					ByArith(
						base,
						nat_sum.IntervalClauses.At(one, n, quotients),
						nat_div_mod.DivEqZero.At(n, b.TermAs[Nat]("p ^ suc(n)")),
						nat_order.LessThanPowSelf.At(p, sn),
						nat_arith.PowEqZero.At(p, sn)))
				b.Show(
					"both sides grow by the multiplicity of p in n + 1, which counts the powers of p dividing it",
					ByArith(ih, product, split, vanish, base, peano.SucNotZero.At(n), MultiplicityAsCount.At(p, sn)))
			})
	}),
})}

// FactorialMultiplicityDescent — v_p(k!) = ⌊k/p⌋ + v_p(⌊k/p⌋!), read off
// Legendre's formula. With q = ⌊k/p⌋, the quotient of q by pⁱ is the
// quotient of k by pⁱ⁺¹, so Legendre's sum for q! is the sum for k! less its
// first term ⌊k/p⌋. The two sums run over different ranges; both are read
// over 1 .. k + 1, since a quotient of n by pⁱ with n < i is 0.
var FactorialMultiplicityDescent = factorialMultiplicityDescentThm{family.Add(registry.ProofEntry{
	Name: "FactorialMultiplicityDescent",
	Key:  "prop_60d719dae8b4a0ce",
	Build: family.Theorem(Statement{
		Binders: "∀p k:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "nat_multiplicity(p, factorial(k)) = " +
			"div(k, p) + nat_multiplicity(p, factorial(div(k, p)))",
	}, func(a *Argument, p, k *Expr[Nat], prime Fact) {
		one := a.TermAs[Nat]("1")
		atLeastTwo := a.Have(
			"a prime is at least 2",
			"2 ≤ p",
			By(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		vanish := a.Have(
			"a quotient of n by pⁱ with n < i is 0, as i < pⁱ",
			"∀n i:num. n < i ⇒ div(n, p ^ i) = 0",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"pⁱ is not 0 and exceeds n",
					ByArith(
						below,
						atLeastTwo,
						nat_div_mod.DivEqZero.At(n, b.TermAs[Nat]("p ^ i")),
						nat_order.LessThanPowSelf.At(p, i),
						nat_arith.PowEqZero.At(p, i)))
			}))
		widen := a.Have(
			"Legendre's sum for n! may run past n, as the terms beyond vanish",
			"∀n N:num. n ≤ N ⇒ Σ_{i∈1 .. n} div(n, p ^ i) = Σ_{i∈1 .. N} div(n, p ^ i)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				upper := b.FixAs[Nat]("N")
				le := b.Assume()
				inside := b.Have(
					"1 .. n lies in 1 .. N",
					"1 .. n ⊆ 1 .. N",
					ByArith(le, num_segment.Subset.At(one, n, one, upper)))
				zeros := b.Have(
					"the terms of 1 .. N past n vanish",
					"∀x:num. x ∈ 1 .. N ∧ x ∉ 1 .. n ⇒ div(n, p ^ x) = 0",
					Derive(func(c *Argument) {
						x := c.FixAs[Nat]("x")
						beyond := c.Assume()
						c.Show(
							"x lies past n",
							ByArith(
								beyond,
								vanish.At(n, x),
								num_segment.Membership.At(x, one, upper),
								num_segment.Membership.At(x, one, n)))
					}))
				b.Show(
					"so the two sums agree",
					By(
						inside,
						zeros,
						nat_sum.Superset.At(
							b.TermAs[Set[Nat]]("1 .. n"),
							b.TermAs[Set[Nat]]("1 .. N"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. div(n, p ^ i)"))))
			}))
		quotients := a.Have(
			"the quotient of ⌊k/p⌋ by pⁱ is the quotient of k by pⁱ⁺¹",
			"∀i:num. div(div(k, p), p ^ i) = div(k, p ^ (i + 1))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"pⁱ⁺¹ = p·pⁱ",
					ByArith(nat_div_mod.DivDiv.At(k, p, b.TermAs[Nat]("p ^ i")), nat_arith.PowAdd.At(p, i, one)))
			}))
		terms := a.TermAs[Fun[Nat, Nat]]("λi:num. div(k, p ^ i)")
		shifted := a.Have(
			"shifting the index by one",
			"Σ_{i∈1 .. k} div(k, p ^ (i + 1)) = Σ_{i∈2 .. k + 1} div(k, p ^ i)",
			By(nat_sum.Shift.At(one, k, one, terms)))
		reindexed := a.Have(
			"so Legendre's terms for ⌊k/p⌋ over 1 .. k are those for k over 2 .. k + 1",
			"Σ_{i∈1 .. k} div(div(k, p), p ^ i) = Σ_{i∈2 .. k + 1} div(k, p ^ i)",
			By(
				quotients,
				shifted,
				nat_sum.Congruence.At(
					a.TermAs[Set[Nat]]("1 .. k"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. div(div(k, p), p ^ i)"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. div(k, p ^ (i + 1))"))))
		peeled := a.Have(
			"the first of Legendre's terms for k is ⌊k/p⌋",
			"Σ_{i∈1 .. k + 1} div(k, p ^ i) = div(k, p) + Σ_{i∈2 .. k + 1} div(k, p ^ i)",
			ByArith(nat_sum.PeelLeft.At(one, a.TermAs[Nat]("k + 1"), terms), nat_arith.PowOne.At(p)))
		q := a.TermAs[Nat]("div(k, p)")
		a.Show(
			"Legendre's formula at k and at ⌊k/p⌋ ≤ k, both sums read over 1 .. k + 1",
			ByArith(
				prime,
				Legendre.At(p, k),
				Legendre.At(p, q),
				nat_div_mod.DivLessEq.At(k, p),
				widen.At(k, a.TermAs[Nat]("k + 1")),
				widen.At(q, k),
				reindexed,
				peeled))
	}),
})}

// FactorialMultiplicityBound — (p − 1)·v_p(k!) < k for k ≥ 1, the sharp
// form of v_p(k!) ≤ (k − 1)/(p − 1). By strong induction on k through the
// descent: with q = ⌊k/p⌋, v_p(k!) = q + v_p(q!). If q = 0 there is no
// factor p at all; otherwise 0 < q < k, so (p − 1)·v_p(q!) < q and
// (p − 1)·v_p(k!) < (p − 1)q + q = pq ≤ k.
var FactorialMultiplicityBound = factorialMultiplicityBoundThm{family.Add(registry.ProofEntry{
	Name: "FactorialMultiplicityBound",
	Key:  "prop_e7d43f4c74591cc1",
	Build: family.Theorem(Statement{
		Binders: "∀p k:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"0 < k",
		},
		Conclusion: "(p - 1) * nat_multiplicity(p, factorial(k)) < k",
	}, func(a *Argument, p *Expr[Nat], prime Fact) {
		atLeastTwo := a.Have(
			"a prime is at least 2",
			"2 ≤ p",
			By(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		a.Show(
			"by strong induction on k",
			ByInduction(nat_order.StrongInduction,
				Case(
					"the bound below k gives it at k",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						ih := b.Assume()
						positive := b.Assume()
						q := b.TermAs[Nat]("div(n, p)")
						descent := b.Have(
							"p divides n! exactly q = ⌊n/p⌋ times more than q!",
							"nat_multiplicity(p, factorial(n)) = div(n, p) + nat_multiplicity(p, factorial(div(n, p)))",
							By(prime, At(FactorialMultiplicityDescent, p, n)))
						b.Cases(b.Term("div(n, p) = 0"))
						b.When(
							"q = 0: n! has no factor p, as 0! = 1",
							func(c *Argument, none Fact) {
								c.Show(
									"(p − 1)·0 < n",
									ByArith(
										none,
										positive,
										descent,
										atLeastTwo,
										nat_arith.Factorial,
										nat_divides.DividesOne.At(p),
										MultiplicityOfNonDivisor.At(p, c.TermAs[Nat]("1"))))
							})
						b.Otherwise(
							"q > 0: then q < n, and the bound at q carries over",
							func(c *Argument, some Fact) {
								below := c.Have(
									"pq ≤ n",
									"p * div(n, p) ≤ n",
									By(nat_div_mod.DivMulLessEq.At(n, p)))
								atQ := c.Have(
									"the bound at q, as 0 < q < n",
									"(p - 1) * nat_multiplicity(p, factorial(div(n, p))) < div(n, p)",
									ByArith(some, atLeastTwo, below, ih.At(q)))
								c.Show(
									"(p − 1)·v_p(n!) < (p − 1)q + q = pq ≤ n",
									ByArith(
										atQ,
										below,
										descent,
										atLeastTwo,
										nat_monus.RightSubDistrib.At(p, c.TermAs[Nat]("1"), q),
										nat_arith.LeftAddDistrib.At(
											c.TermAs[Nat]("p - 1"),
											q,
											c.TermAs[Nat]("nat_multiplicity(p, factorial(div(n, p)))"))))
							})
					}))))
	}),
})}

// MultiplicityBound — (p − 1)·v_p(i) < i for a prime p and i ≥ 1: i divides
// i!, so p divides i no more often than i!, which it divides fewer than
// i/(p − 1) times.
var MultiplicityBound = multiplicityBoundThm{family.Add(registry.ProofEntry{
	Name: "MultiplicityBound",
	Key:  "prop_cfc11bb0d9386e44",
	Build: family.Theorem(Statement{
		Binders: "∀p i:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"0 < i",
		},
		Conclusion: "(p - 1) * nat_multiplicity(p, i) < i",
	}, func(a *Argument, p, i *Expr[Nat], prime, positive Fact) {
		back := a.Have(
			"i is (i − 1) + 1",
			"suc(i - 1) = i",
			ByArith(positive))
		peel := a.Have(
			"i! is i·(i − 1)!",
			"factorial(i) = i * factorial(i - 1)",
			By(back, nat_arith.Factorial))
		a.Show(
			"the multiplicity of p in i! is that in i plus that in (i − 1)!",
			ByArith(
				prime,
				peel,
				positive,
				nat_arith.FactorialNonzero.At(a.TermAs[Nat]("i - 1")),
				FactorialMultiplicityBound.At(p, i),
				MultiplicityMul.At(p, i, a.TermAs[Nat]("factorial(i - 1)")),
				nat_arith.LeftAddDistrib.At(
					a.TermAs[Nat]("p - 1"),
					a.TermAs[Nat]("nat_multiplicity(p, i)"),
					a.TermAs[Nat]("nat_multiplicity(p, factorial(i - 1))"))))
	}),
})}
