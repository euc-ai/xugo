// prices.go — the price bookkeeping of the reveal: a tensor power and a numbered diagonal add their
// prices, an order of spectral values is an order of prices, and a fixed overhead drops out of a
// bound that holds at every positive power.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorPowerPrice — over an integral domain, in a system of spectral prices on M, the n-th tensor
// power of a nonzero tensor on a set of sites of M costs n times the price of the tensor. The proof
// is an induction on n: the zeroth power is the unit, which costs nothing, and each further factor
// adds its price.
var TensorPowerPrice = tensorPowerPriceThm{family.Add(registry.ProofEntry{
	Name: "TensorPowerPrice",
	Key:  "prop_5dd989da87235b53",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M J:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀U:site_tensor(A, B). " +
			"∀n:num.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃x y:B. x ∈ M ∧ y ∈ M ∧ x ≠ y",
			"J ⊆ M",
			"site_tensor_on(R, J, U)",
			"site_nonzero(R, U)",
		},
		Conclusion: "H(site_power(R, U, n)) = &n * H(U)",
	}, func(a *Argument, R integral_domain.IntegralDomainFact[on.R], M, J *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real], U *Expr[SiteTensor[A, B]], n *Expr[Nat],
		prices, twoSites, sitesInM, tensorOnSites, nonzeroTensor Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		a.Induct(n)
		a.Base(
			"the zeroth tensor power is the unit, whose price is zero",
			ByArith(
				prices,
				twoSites,
				commutative,
				tensor_spectrum_geometry.SitePowerClauses.At(ops, U, a.TermAs[Nat]("0")),
				spectral_prices.PriceUnit.At(ops, M, H),
			))
		a.Step(
			"multiplying by U increases the price by H(U)",
			func(b *Argument, previousPrice Fact) {
				power := b.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
				powerOnSites := b.Have(
					"the preceding power is on J",
					"site_tensor_on(R, J, site_power(R, U, n))",
					By(
						Normalized,
						commutative,
						tensorOnSites,
						tensor_spectrum_geometry.SitePowerDef.At(ops, U, n),
						site_tensor.PowerOn.At(ops, J, U, n)))
				nonzeroPower := b.Have(
					"the preceding power is nonzero",
					"site_nonzero(R, site_power(R, U, n))",
					By(
						R,
						tensorOnSites,
						nonzeroTensor,
						tensor_spectrum_geometry.SitePowerDef.At(ops, U, n),
						site_tensor.SiteNonzeroDef.At(ops, U),
						site_tensor.PowerNonzero.AsFact()))
				successorPrice := b.Have(
					"the next price is the sum of the factor prices",
					"H(site_power(R, U, suc(n))) = H(U) + H(site_power(R, U, n))",
					By(
						R,
						prices,
						twoSites,
						sitesInM,
						tensorOnSites,
						nonzeroTensor,
						powerOnSites,
						nonzeroPower,
						tensor_spectrum_geometry.SitePowerClauses.At(ops, U, n),
						spectral_prices.PriceProduct.At(ops, M, H, J, U, power)))
				b.Show(
					"add one further copy of the factor price",
					ByArith(previousPrice, successorPrice))
			})
	}),
})}

// poweredDiagonalPrice adds the price of a shared numbered diagonal to the price of a tensor power.
var poweredDiagonalPrice = poweredDiagonalPriceThm{family.Add(registry.ProofEntry{
	Name: "poweredDiagonalPrice",
	Key:  "prop_73358c6b651db403",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M J S:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀U:site_tensor(A, B). " +
			"∀n m:num.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃x y:B. x ∈ M ∧ y ∈ M ∧ x ≠ y",
			"finite(J)",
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
		prices, twoSites, finiteSites, sharedSites, sitesInM, tensorOnSites, nonzeroTensor, positiveSize Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		commutative := integral_domain.Ring.Read(R)
		power, powerDef := a.LetAs[SiteTensor[A, B]]("P", "site_power(R, U, n)")
		diagonal, diagonalDef := a.LetAs[SiteTensor[A, B]]("D", "site_diagonal(R, S, number_labels(m))")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
		powerFormat := a.Have(
			"the tensor power is nonzero and on the original sites",
			"site_tensor_on(R, J, P) ∧ site_nonzero(R, P)",
			By(
				R,
				commutative,
				powerDef,
				tensorOnSites,
				nonzeroTensor,
				tensor_spectrum_geometry.SitePowerDef.At(ops, U, n),
				site_tensor.SiteNonzeroDef.At(ops, U),
				site_tensor.PowerNonzero.AsFact(),
				site_tensor.PowerOn.At(ops, J, U, n)))
		alphabet := a.Have(
			"the numbered alphabet is finite, nonempty and has size m",
			"finite(number_labels(m)) ∧ number_labels(m) ≠ ∅ ∧ card(number_labels(m)) = m",
			ByArith(positiveSize, site_tensor.NumberLabelsCard.At(m), cardinality.CardEqZero.At(labels)))
		diagonalFormat := a.Have(
			"the shared numbered diagonal is nonzero and on J",
			"site_tensor_on(R, J, D) ∧ site_nonzero(R, D)",
			By(
				Normalized,
				commutative,
				diagonalDef,
				finiteSites,
				sharedSites,
				alphabet,
				prices,
				twoSites,
				site_tensor.DiagonalOn.At(ops, J, S, labels),
				site_tensor.DiagonalNonzero.At(ops, S, labels),
				spectral_prices.PriceRingNonzero.At(ops, M, H)))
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
				TensorPowerPrice.At(ops, M, J, H, U, n)))
	}),
})}

// spectralComparisonPrices turns an inequality of spectral values into an inequality of prices.
func spectralComparisonPrices(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M J:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀U Z:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)", "finite(J)", "J ⊆ M", "∃x y:B. x ∈ J ∧ y ∈ J ∧ x ≠ y",
			"site_tensor_on(R, J, U)", "site_tensor_on(R, J, Z)", "site_nonzero(R, U)",
			"asymptotic_spectrum(R, J, f)", "f(U) ≤ f(Z)",
			"∀T:site_tensor(A, B). " +
				"    site_tensor_on(R, J, T) ∧ site_nonzero(R, T) ⇒ " +
				"    f(T) = real_rpow(&2, H(T) / price_diversity(R, H, J))",
		},
		Conclusion: "H(U) ≤ H(Z)",
		Abbrev: Abbrev{
			{Name: "relativePrice", Text: "λT:site_tensor(A, B). H(T) / price_diversity(R, H, J)"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], M, J *Expr[Set[B]], H, f *Arrow[SiteTensor[A, B], Real],
		U, Z *Expr[SiteTensor[A, B]], prices, finiteSites, sitesInM, twoSites, targetFormat, sourceFormat,
		nonzeroTarget, spectrum, comparison, priceReading Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		two := a.TermAs[Real]("&2")
		targetPrice := a.TermAs[Real]("«relativePrice»(U)")
		sourcePrice := a.TermAs[Real]("«relativePrice»(Z)")
		positiveDiversity := a.Have(
			"the site set has positive price diversity",
			"&0 < price_diversity(R, H, J)",
			By(
				R,
				prices,
				finiteSites,
				sitesInM,
				twoSites,
				spectral_prices.PriceDiversityPositive.At(ops, M, H, J)))
		readTarget := a.Have(
			"the spectral value of the nonzero target reads its price",
			"f(U) = real_rpow(&2, «relativePrice»(U))",
			By(targetFormat, nonzeroTarget, priceReading.At(U)))
		positiveSource := a.Have(
			"the source has positive spectral value because the target does",
			"&0 < f(Z)",
			ByArith(readTarget, comparison, real_rpow.RpowPositive.At(two, targetPrice)))
		nonzeroSource := a.Have(
			"a tensor of positive spectral value is nonzero",
			"site_nonzero(R, Z)",
			ByArith(
				R,
				positiveSource,
				sourceFormat,
				spectrum,
				asymptotic_spectrum.SpectralZero.At(ops, J, f, Z),
				site_tensor.SiteNonzeroDef.At(ops, Z)))
		readSource := a.Have(
			"the spectral value of the nonzero source reads its price",
			"f(Z) = real_rpow(&2, «relativePrice»(Z))",
			By(sourceFormat, nonzeroSource, priceReading.At(Z)))
		reversed := a.SupposeNot()
		reversedPrices := a.Have(
			"a reversed price order would survive division by positive diversity",
			"«relativePrice»(Z) < «relativePrice»(U)",
			ByArith(reversed, positiveDiversity))
		reversedValues := a.Have(
			"base two exponentiation would then reverse the spectral order",
			"f(Z) < f(U)",
			ByArith(
				readTarget,
				readSource,
				reversedPrices,
				real_rpow.RpowLessExponent.At(two, sourcePrice, targetPrice)))
		a.Show(
			"the spectral values already have the opposite weak order",
			ByArith(reversedValues, comparison))
	})
}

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
