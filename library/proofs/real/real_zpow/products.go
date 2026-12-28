package real_zpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductOfIntegerPowers — a finite product of integer powers of one nonzero real is its power at the sum of
// the exponents: t ↦ x^t carries integer addition to real multiplication and 0 to 1, so it
// carries the fold of the exponents to the fold of the powers.
var ProductOfIntegerPowers = productOfIntegerPowersThm{family.Add(registry.ProofEntry{
	Name: "ProductOfIntegerPowers",
	Key:  "prop_c17943c177dd991d",
	Build: family.Theorem(Statement{
		Binders: "∀x:real. ∀s:set(A). ∀e:(A → int).",
		Hypotheses: []string{
			"x ≠ &0",
			"finite(s)",
		},
		Conclusion: "Π_{i∈s} real_zpow(x, e(i)) = real_zpow(x, Σ_{i∈s} e(i))",
	},
		func(a *Argument, x *Expr[Real], s *Expr[Set[A]], e *Arrow[A, Int], nonzero, finite Fact) {
			a.Do(Unfold(int_sum.IntSumDef), Unfold(real_product.RealProductDef))
			neutral := a.Have(
				"the power at the integer zero is one",
				"real_zpow(x, neutral_elem(int_add)) = neutral_elem(real_mul)",
				Simp(Fwd(int_ring.NeutralAdd), Fwd(real_ring.NeutralMul), Fwd(ZpowZero)),
				Basic())
			additive := a.Have(
				"the power at a sum is the product of the powers",
				"∀m n:int. real_zpow(x, m + n) = real_zpow(x, m) * real_zpow(x, n)",
				By(nonzero, ZpowAdd))
			a.Show(
				"so the power carries the fold of the exponents to the fold of the powers",
				By(finite, additive, neutral, monoidal.Homomorphic, int_ring.MonoidalAdd, real_ring.MonoidalMul))
		}),
})}

// DyadicProductBound — a finite product of factors each at most 2^k in size is at most 2^(card(s)·k)
// in size: by induction on the index set, the new factor multiplies the bound by 2^k.
var DyadicProductBound = dyadicProductBoundThm{family.Add(registry.ProofEntry{
	Name: "DyadicProductBound",
	Key:  "prop_7d5efbe3a94b62ec",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀g:(A → real). ∀k:int.",
		Hypotheses: []string{
			"finite(s)",
			"∀i:A. i ∈ s ⇒ |g(i)| ≤ real_zpow(&2, k)",
		},
		Conclusion: "|Π_{i∈s} g(i)| ≤ real_zpow(&2, card(s) * k)",
	},
		func(a *Argument, s *Expr[Set[A]], g *Arrow[A, Real], k *Expr[Int], finite, bounded Fact) {
			two := a.TermAs[Real]("&2")
			motive := a.TermAs[Fun[Set[A], Bool]](
				"λt:set(A). " +
					"    (∀i:A. i ∈ t ⇒ |g(i)| ≤ real_zpow(&2, k)) ⇒ |Π_{i∈t} g(i)| ≤ real_zpow(&2, card(t) * k)")
			a.Show(
				"by induction on the finite set s, the bound carried for every bounded family of factors",
				ByInduction(At(finite_set.FiniteInductFresh, motive, s), finite, bounded,
					Case(
						"over ∅ the product is 1 and the bound 2^0",
						ByArith(real_product.ProductClauses, cardinality.CardClauses, ZpowZero.At(two))),
					Case(
						"a new index x multiplies the product by g(x) and the bound by 2^k",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							b.FixAs[Set[A]]("t")
							step := b.Assume()
							boundedHere := b.Assume()
							parts := b.Conjuncts(
								step,
								"the bound holds over t for bounded factors",
								"x is not in t",
								"t is finite")
							below := b.Have(
								"the factors over t are bounded",
								"∀i:A. i ∈ t ⇒ |g(i)| ≤ real_zpow(&2, k)",
								BySets(boundedHere))
							previous := b.Have(
								"so the product over t is at most 2^(card(t)·k)",
								"|Π_{i∈t} g(i)| ≤ real_zpow(&2, card(t) * k)",
								By(below, parts[0]))
							here := b.Have(
								"and the new factor is at most 2^k",
								"|g(x)| ≤ real_zpow(&2, k)",
								BySets(boundedHere))
							product := b.TermAs[Real]("Π_{i∈t} g(i)")
							b.Show(
								"|g(x)·Π_{i∈t} g(i)| = |g(x)|·|Π_{i∈t} g(i)|, and 2^k·2^(card(t)·k) = 2^((card(t) + 1)·k)",
								ByArith(
									parts[1],
									parts[2],
									here,
									previous,
									real_product.ProductClauses,
									cardinality.CardClauses,
									real_sgn_abs.AbsMul.At(g.Apply(x), product),
									real_sgn_abs.AbsNonneg.At(g.Apply(x)),
									real_sgn_abs.AbsNonneg.At(product),
									real_order_ring.LessEqMul2.At(
										b.TermAs[Real]("|g(x)|"),
										b.TermAs[Real]("real_zpow(&2, k)"),
										b.TermAs[Real]("|Π_{i∈t} g(i)|"),
										b.TermAs[Real]("real_zpow(&2, card(t) * k)")),
									ZpowAdd.At(two, k, b.TermAs[Int]("card(t) * k"))))
						}))))
		}),
})}
