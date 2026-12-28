// prices.go — the price bookkeeping of the reveal: a tensor power and a numbered diagonal add their
// prices, and a fixed overhead drops out of a bound that holds at every positive power.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// poweredDiagonalPrice adds the price of a shared numbered diagonal to the price of a tensor power.
var poweredDiagonalPrice = poweredDiagonalPriceThm{family.Add(registry.ProofEntry{
	Name: "poweredDiagonalPrice",
	Key:  "prop_d31a2927548851c",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M J S:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀U:site_tensor(A, B). " +
			"∀n m:num.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃x y:B. x ∈ M ∧ y ∈ M ∧ x ≠ y",
			"S ⊆ J",
			"J ⊆ M",
			"site_tensor_on(R, J, U)",
			"site_nonzero(R, U)",
			"0 < m",
		},
		Conclusion: "H(site_product(R, site_power(R, U, n), site_diagonal(R, S, number_labels(m)))) = " +
			"&n * H(U) + price_diversity(R, H, S) * log(&m) / log(&2)",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M, J, S *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		U *Expr[SiteTensor[A, B]],
		n, m *Expr[Nat],
		prices, twoSites, sharedSites, sitesInM, tensorOnSites, nonzeroTensor, positiveSize Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		finiteSites := site_tensor.OnFinite.Read(tensorOnSites)
		power, powerDef := a.LetAs[SiteTensor[A, B]]("P", "site_power(R, U, n)")
		diagonal, diagonalDef := a.LetAs[SiteTensor[A, B]]("D", "site_diagonal(R, S, number_labels(m))")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
		powerFormat := a.Have(
			"the tensor power is nonzero and on the original sites",
			"site_tensor_on(R, J, P) ∧ site_nonzero(R, P)",
			powerDef.Rw(),
			ByStructure(R, commutative, tensorOnSites, nonzeroTensor))
		alphabet := a.Have(
			"the numbered alphabet is finite, nonempty and has size m",
			"finite(number_labels(m)) ∧ number_labels(m) ≠ ∅ ∧ card(number_labels(m)) = m",
			ByArith(positiveSize, site_tensor.NumberLabelsCard.At(m), cardinality.CardEqZero.At(labels)))
		diagonalFormat := a.Have(
			"the shared numbered diagonal is nonzero and on J",
			"site_tensor_on(R, J, D) ∧ site_nonzero(R, D)",
			diagonalDef.Rw(),
			ByStructure(commutative, finiteSites, sharedSites, alphabet, integral_domain.OneNotZero.Read(R)))
		productPrice := a.Have(
			"the product price is the sum of the power and diagonal prices",
			"H(site_product(R, P, D)) = H(P) + H(D)",
			By(
				R,
				prices,
				twoSites,
				sitesInM,
				powerFormat,
				diagonalFormat,
				spectral_prices.PriceProduct.At(ops, M, H, J, power, diagonal)))
		finiteSharedSites := a.Have(
			"the shared sites form a finite subset of M",
			"finite(S) ∧ S ⊆ M",
			BySets(finiteSites, sharedSites, sitesInM, finite_set.FiniteSubset.At(S, J)))
		sharedPrice := a.Have(
			"the diagonal costs the diversity times log base two of its size",
			"H(D) = price_diversity(R, H, S) * log(&m) / log(&2)",
			By(
				Normalized,
				commutative,
				diagonalDef,
				prices,
				twoSites,
				finiteSharedSites,
				alphabet,
				spectral_prices.PriceDiagonal.At(ops, M, H, S, labels)))
		a.Show(
			"combine the power and diagonal prices",
			ByArith(
				Normalized,
				powerDef,
				diagonalDef,
				productPrice,
				sharedPrice,
				R,
				prices,
				twoSites,
				sitesInM,
				tensorOnSites,
				nonzeroTensor,
				spectral_prices.TensorPowerPrice.At(ops, M, J, H, U, n)))
	}),
})}

// discardFixedPriceCost uses boundedness of the price overhead for all tensor powers.
func discardFixedPriceCost(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀x y u v:real. ∀d C:num.",
		Hypotheses: []string{
			"0 < d", "0 < C",
			"∀n:num. 1 ≤ n ⇒ &n * x + &n * u * log(&d) / log(&2) ≤ &n * y + v * log(&(d ^ n * C)) / log(&2)",
		},
		Conclusion: "x - y ≤ (v - u) * log(&d) / log(&2)",
	}, func(
		a *Argument,
		x, y, u, v *Expr[Real],
		d, C *Expr[Nat],
		alphabetPositive, overheadPositive, estimates Fact,
	) {
		boundedGap := a.Have(
			"after expanding the logarithm, multiples of the gap are uniformly bounded",
			"∀n:num. 1 ≤ n ⇒ &n * (x - y - (v - u) * log(&d) / log(&2)) ≤ v * log(&C) / log(&2)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				positivePower := b.Assume()
				logExpansion := b.Have(
					"the borrowed diagonal logarithm is linear up to the fixed overhead",
					"log(&(d ^ n * C)) = &n * log(&d) + log(&C)",
					By(alphabetPositive, overheadPositive, real_exp_log.LogOfNatPowMul.At(d, C, n)))
				b.Show(
					"move the linear terms to the gap side of the inequality",
					ByArith(estimates.At(n), positivePower, logExpansion))
			}))
		gap := a.TermAs[Real]("x - y - (v - u) * log(&d) / log(&2)")
		overhead := a.TermAs[Real]("v * log(&C) / log(&2)")
		gapNonpositive := a.Have(
			"the uniformly bounded multiples force a nonpositive price gap",
			"x - y - (v - u) * log(&d) / log(&2) ≤ &0",
			By(boundedGap, real_archimedean.NonposOfBoundedMultiples.At(gap, overhead)))
		a.Show(
			"move the diversity term to the other side",
			ByArith(gapNonpositive))
	})
}
