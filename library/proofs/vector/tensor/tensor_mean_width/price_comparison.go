package tensor_mean_width

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// PriceFromSpectralOrder — spectral prices follow the spectral order: when every spectral point on a
// finite set J of at least two sites values a nonzero tensor T at most another nonzero tensor U, the
// price of T is at most that of U. The prices on J are read by one spectral point φ, as 2 raised to
// the price over the positive price of a bit; a price of T above that of U would put φ(T) above φ(U).
var PriceFromSpectralOrder = priceFromSpectralOrderThm{family.Add(registry.ProofEntry{
	Name: "PriceFromSpectralOrder",
	Key:  "prop_17de95d77838c458",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M J:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(J)",
			"J ⊆ M",
			"∃a b:B. a ∈ J ∧ b ∈ J ∧ a ≠ b",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
			"∀φ:(site_tensor(A, B) → real). asymptotic_spectrum(R, J, φ) ⇒ φ(T) ≤ φ(U)",
		},
		Conclusion: "H(T) ≤ H(U)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		M, J *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		T, U *Expr[SiteTensor[A, B]],
		prices, finiteJ, inside, twoSites, onT, onU, nonzeroT, nonzeroU, spectrallyBelow Fact,
	) {
		ring := arg.TermAs[RingOps[A]]("R")
		positiveBit := arg.Have(
			"a bit on J has a positive price",
			"&0 < price_diversity(R, H, J)",
			By(R, prices, finiteJ, inside, twoSites, spectral_prices.PriceDiversityPositive.At(ring, M, H, J)))
		φ, reading := arg.ObtainAs[Fun[SiteTensor[A, B], Real]](
			"one spectral point on J reads the prices of the nonzero tensors on J",
			"∃φ:(site_tensor(A, B) → real). "+
				"    asymptotic_spectrum(R, J, φ) ∧ "+
				"    (∀X:site_tensor(A, B). "+
				"        site_tensor_on(R, J, X) ∧ site_nonzero(R, X) ⇒ "+
				"        φ(X) = real_rpow(&2, H(X) / price_diversity(R, H, J)))",
			By(prices, finiteJ, inside, twoSites, spectral_prices.SpectralPricesDef.At(ring, M, H)))
		point := arg.Conjuncts(
			reading,
			"φ is a spectral point on J",
			"φ(X) is 2 to the price of X over that of a bit")
		spectral, reads := point[0], point[1]
		readT := arg.Have(
			"φ reads the price of T",
			"φ(T) = real_rpow(&2, H(T) / price_diversity(R, H, J))",
			By(onT, nonzeroT, reads.At(T)))
		readU := arg.Have(
			"and that of U",
			"φ(U) = real_rpow(&2, H(U) / price_diversity(R, H, J))",
			By(onU, nonzeroU, reads.At(U)))
		ordered := arg.Have(
			"φ values T at most U",
			"φ(T) ≤ φ(U)",
			By(spectral, spectrallyBelow.At(φ)))
		reverse := arg.Assuming(
			arg.TermAs[Bool]("H(U) < H(T)"),
			"without a reverse strict inequality of prices the order holds",
			Given(func(b *Argument, notReverse Fact) {
				b.Show(
					"the prices are ordered",
					ByArith(notReverse))
			}))
		normalized := arg.Have(
			"dividing by the positive price of a bit keeps the reverse gap",
			"H(U) / price_diversity(R, H, J) < H(T) / price_diversity(R, H, J)",
			ByArith(reverse, positiveBit))
		reverseSpectral := arg.Have(
			"so φ would value U strictly below T",
			"φ(U) < φ(T)",
			By(
				normalized,
				readT,
				readU,
				real_rpow.RpowLessExponent.At(
					arg.TermAs[Real]("&2"),
					arg.TermAs[Real]("H(U) / price_diversity(R, H, J)"),
					arg.TermAs[Real]("H(T) / price_diversity(R, H, J)"))))
		arg.Show(
			"contradicting the spectral order",
			ByArith(ordered, reverseSpectral))
	}),
})}
