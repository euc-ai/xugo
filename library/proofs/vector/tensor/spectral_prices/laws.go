// laws.go — the laws prices obey: how the price of a tensor moves under the
// operations on tensors, and along the spectral order.

package spectral_prices

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PriceMetric — the wire prices of a system of spectral prices on M make M a
// metric space.
var PriceMetric = priceMetricThm{family.Add(registry.ProofEntry{
	Name:  "PriceMetric",
	Key:   "prop_8b3f67c8888c3386",
	Build: SpectralPricesDef.Entry().Conjunct("metric_space(M, price_distance(R, H))"),
})}

// PriceDistanceSym — the wire from b to a is the wire from a to b: both are
// the price of the bit shared by the set {a, b}.
var PriceDistanceSym = priceDistanceSymThm{family.Add(registry.ProofEntry{
	Name: "PriceDistanceSym",
	Key:  "prop_5725c4c4aff2f8b6",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀H:(site_tensor(A, B) → real). ∀a b:B. "+
			"    price_distance(R, H, b, a) = price_distance(R, H, a, b)",
		func(
			arg *Argument,
			R *Expr[RingOps[A]],
			H *Arrow[site_tensor.SiteTensor[A, B], Real],
			a, b *Expr[B],
		) {
			arg.Show(
				"{b, a} and {a, b} are one set",
				By(
					PriceDistanceDef.At(R, H, a, b),
					PriceDistanceDef.At(R, H, b, a),
					set_algebra.InsertComm.At(arg.TermAs[Set[B]]("∅"), a, b)))
		}),
})}

// PriceRestriction — in a system of spectral prices on M, a restriction T of a
// tensor U on a finite set S of sites of M costs at most what U costs, once T has
// a nonzero coefficient: the logarithm increases. The prices give S a finite set
// J of sites of M around it and a spectral point φ on J that reads them, the bit
// shared by J having a positive price δ. T is a restriction of U on J too, so
// φ(T) ≤ φ(U). T has a nonzero coefficient, so φ(T) is positive and the price of
// T is δ times log₂ φ(T). So φ(U) is positive, and U has a nonzero coefficient as
// well, φ being zero at a tensor whose coefficients all vanish: the price of U is
// δ times log₂ φ(U). The logarithm increases, and δ and log 2 are positive.
var PriceRestriction = priceRestrictionThm{family.Add(registry.ProofEntry{
	Name: "PriceRestriction",
	Key:  "prop_e0501201700bcd08",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"S ⊆ M",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"site_restriction(R, S, T, U)",
			"site_nonzero(R, T)",
		},
		Conclusion: "H(T) ≤ H(U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		prices, inside, twoSites, restricted, nonzero Fact,
	) {
		onS := a.Have(
			"T, a restriction on S, is a tensor on S",
			"site_tensor_on(R, S, T)",
			By(restricted, Read(site_tensor.RestrictionOn, R).At(S, T, U)))
		finiteS := site_tensor.OnFinite.Read(onS)
		J, φ, reading := a.Unpack2As[Set[B], Fun[SiteTensor[A, B], Real]](
			GroupPremises(prices, finiteS, inside, twoSites, priceReading.Read(R).At(M, H, S)),
			"J",
			"φ")
		found := a.Conjuncts(
			reading,
			"J is finite",
			"J holds S",
			"J lies in M",
			"J has two distinct sites",
			"φ is a spectral point on J",
			"the bit shared by J has a positive price δ",
			"φ reads the price of each tensor on J with a nonzero coefficient as δ·log₂ φ")
		monotone := asymptotic_spectrum.SpectralMonotone.Read(found[4])

		restrictedThere := a.Have(
			"T is a restriction of U on the larger set J as well",
			"site_restriction(R, J, T, U)",
			By(restricted, found[0], found[1], site_tensor.RestrictionMono))
		below := a.Have(
			"φ is monotone under restriction",
			"φ(T) ≤ φ(U)",
			By(restrictedThere, monotone.At(T, U)))
		atT := a.Have(
			"T, a restriction on J, is a tensor there with a nonzero coefficient: φ reads its price",
			"&0 < φ(T) ∧ H(T) = price_diversity(R, H, J) * log(φ(T)) / log(&2)",
			By(nonzero, restrictedThere, Read(site_tensor.RestrictionOn, R).At(J, T, U), found[6].At(T)))
		ring := a.TermAs[RingOps[A]]("R")
		atU := a.Have(
			"φ(U) ≥ φ(T) > 0 and φ vanishes where all coefficients do: "+
				"so U, a tensor on J, has a nonzero one, and φ reads its price",
			"&0 < φ(U) ∧ H(U) = price_diversity(R, H, J) * log(φ(U)) / log(&2)",
			ByArith(
				atT,
				below,
				restrictedThere,
				site_tensor.SiteNonzeroDef,
				site_tensor.SiteRestrictionDef.At(ring, J, T, U),
				found[4],
				Read(asymptotic_spectrum.SpectralZero, R).At(J, φ, U),
				found[6].At(U)))
		logs := a.Have(
			"the logarithm increases: log φ(T) ≤ log φ(U)",
			"log(φ(T)) ≤ log(φ(U))",
			ByArith(
				atT,
				atU,
				below,
				real_exp_log.LogLessIff.At(a.TermAs[Real]("φ(U)"), a.TermAs[Real]("φ(T)"))))
		logTwo := a.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		a.Show(
			"each price is δ·log₂ φ, and δ and log 2 are positive",
			real_order_ring.OrderCalc(a.Ctx()).CalcLeibniz(a.TermAs[Real]("H(T)"),
				EqLeg(
					a.TermAs[Real]("price_diversity(R, H, J) * log(φ(T)) / log(&2)"),
					"the price of T",
					By(atT)),
				LeLeg(
					a.TermAs[Real]("price_diversity(R, H, J) * log(φ(U)) / log(&2)"),
					"log φ(T) ≤ log φ(U), scaled by the positive δ / log 2",
					ByArith(logs, found[5], logTwo)),
				EqLeg(
					a.TermAs[Real]("H(U)"),
					"the price of U",
					By(atU))))
	}),
})}

// PriceMutualRestriction — in a system of spectral prices on M, two tensors on a
// set S of sites of M, each a restriction of the other and each with a nonzero
// coefficient, cost the same: each costs at most the other (PriceRestriction).
var PriceMutualRestriction = priceMutualRestrictionThm{family.Add(registry.ProofEntry{
	Name: "PriceMutualRestriction",
	Key:  "prop_39478e0784113a56",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"S ⊆ M",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"site_restriction(R, S, T, U)",
			"site_restriction(R, S, U, T)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
		},
		Conclusion: "H(T) = H(U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		prices, inside, twoSites, restrictedTU, restrictedUT, nonzeroT, nonzeroU Fact,
	) {
		a.Show(
			"each is a nonzero restriction of the other, so each costs at most the other",
			ByArith(
				prices,
				inside,
				twoSites,
				restrictedTU,
				restrictedUT,
				nonzeroT,
				nonzeroU,
				PriceRestriction.Read(R).At(M, H, S, T, U),
				PriceRestriction.Read(R).At(M, H, S, U, T)))
	}),
})}

// PriceFromSpectralOrder — prices follow the spectral order: in a system of
// spectral prices on M, when every spectral point on a set J of at least two
// sites of M values a nonzero tensor T on J at most a tensor U on J, T costs at
// most U. The prices on J are read by one spectral point φ, as 2 raised to the
// price over the positive price of a bit. φ(T) is positive and φ(U) is at least
// as large, so U is nonzero as well, φ being zero at a tensor whose coefficients
// all vanish, and φ reads both prices; a price of T above that of U would put
// φ(T) above φ(U).
var PriceFromSpectralOrder = priceFromSpectralOrderThm{family.Add(registry.ProofEntry{
	Name: "PriceFromSpectralOrder",
	Key:  "prop_f58d6b0e4461cd67",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M J:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"J ⊆ M",
			"∃a b:B. a ∈ J ∧ b ∈ J ∧ a ≠ b",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"site_nonzero(R, T)",
			"∀φ:(site_tensor(A, B) → real). asymptotic_spectrum(R, J, φ) ⇒ φ(T) ≤ φ(U)",
		},
		Conclusion: "H(T) ≤ H(U)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		M, J *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		T, U *Expr[SiteTensor[A, B]],
		prices, inside, twoSites, onT, onU, nonzeroT, spectrallyBelow Fact,
	) {
		ring := arg.TermAs[RingOps[A]]("R")
		two := arg.TermAs[Real]("&2")
		priceT := arg.TermAs[Real]("H(T) / price_diversity(R, H, J)")
		priceU := arg.TermAs[Real]("H(U) / price_diversity(R, H, J)")
		finiteJ := site_tensor.OnFinite.Read(onT)
		positiveBit := arg.Have(
			"a bit on J has a positive price",
			"&0 < price_diversity(R, H, J)",
			By(prices, finiteJ, inside, twoSites, PriceDiversityPositive.Read(R).At(M, H, J)))
		φ, reading := arg.ObtainAs[Fun[SiteTensor[A, B], Real]](
			"one spectral point on J reads the prices of the nonzero tensors on J",
			"∃φ:(site_tensor(A, B) → real). "+
				"    asymptotic_spectrum(R, J, φ) ∧ "+
				"    (∀X:site_tensor(A, B). "+
				"        site_tensor_on(R, J, X) ∧ site_nonzero(R, X) ⇒ "+
				"        φ(X) = real_rpow(&2, H(X) / price_diversity(R, H, J)))",
			By(prices, finiteJ, inside, twoSites, SpectralPricesDef.At(ring, M, H)))
		point := arg.Conjuncts(
			reading,
			"φ is a spectral point on J",
			"φ(X) is 2 to the price of X over that of a bit")
		spectral, reads := point[0], point[1]
		readT := arg.Have(
			"φ reads the price of T",
			"φ(T) = real_rpow(&2, H(T) / price_diversity(R, H, J))",
			By(onT, nonzeroT, reads.At(T)))
		ordered := arg.Have(
			"φ values T at most U",
			"φ(T) ≤ φ(U)",
			By(spectral, spectrallyBelow.At(φ)))
		positiveU := arg.Have(
			"φ(T), a power of 2, is positive, and φ(U) is at least as large",
			"&0 < φ(U)",
			ByArith(readT, ordered, real_rpow.RpowPositive.At(two, priceT)))
		nonzeroU := arg.Have(
			"φ vanishes where all coefficients do, so U has a nonzero one",
			"site_nonzero(R, U)",
			ByArith(
				R,
				positiveU,
				onU,
				spectral,
				asymptotic_spectrum.SpectralZero.At(ring, J, φ, U),
				site_tensor.SiteNonzeroDef.At(ring, U)))
		readU := arg.Have(
			"so φ reads the price of U as well",
			"φ(U) = real_rpow(&2, H(U) / price_diversity(R, H, J))",
			By(onU, nonzeroU, reads.At(U)))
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
			By(normalized, readT, readU, real_rpow.RpowLessExponent.At(two, priceU, priceT)))
		arg.Show(
			"contradicting the spectral order",
			ByArith(ordered, reverseSpectral))
	}),
})}

// PriceProduct — over an integral domain, in a system of spectral prices on M,
// the tensor product of two tensors on a finite set S of sites of M, each with
// a nonzero coefficient, costs the sum of their prices: the spectral point
// multiplies, and its logarithm adds. The prices give S a finite set J of sites
// of M around it and a spectral point φ on J that reads them, δ the price of the
// bit shared by J. The product of T and U stays nonzero over the domain,
// so the price of each of the three tensors on J is δ times log₂ φ,
// and φ is positive at T and at U. φ is multiplicative, and the logarithm of a
// product of positive numbers is the sum of their logarithms.
var PriceProduct = priceProductThm{family.Add(registry.ProofEntry{
	Name: "PriceProduct",
	Key:  "prop_91451c7ee90b2f1",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"S ⊆ M",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
		},
		Conclusion: "H(site_product(R, T, U)) = H(T) + H(U)",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		prices, inside, twoSites, onT, onU, nonzeroT, nonzeroU Fact,
	) {
		finiteS := site_tensor.OnFinite.Read(onT)
		commRing := integral_domain.Ring.Read(R)
		J, _, reading := a.Unpack2As[Set[B], Fun[SiteTensor[A, B], Real]](
			GroupPremises(prices, finiteS, inside, twoSites, priceReading.Read(commRing).At(M, H, S)),
			"J",
			"φ")
		found := a.Conjuncts(
			reading,
			"J is finite",
			"J holds S",
			"J lies in M",
			"J has two distinct sites",
			"φ is a spectral point on J",
			"the bit shared by J has a positive price δ",
			"φ reads the price of each tensor on J with a nonzero coefficient as δ·log₂ φ")
		multiplicative := asymptotic_spectrum.SpectralProduct.Read(found[4])

		ring := a.TermAs[RingOps[A]]("R")
		tensors := a.Have(
			"T and U, tensors on S ⊆ J, are tensors on the finite J, and so is their product",
			"site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ∧ site_tensor_on(R, J, site_product(R, T, U))",
			By(
				found[0],
				found[1],
				onT,
				onU,
				site_tensor.OnMono.At(ring, S, J, T),
				site_tensor.OnMono.At(ring, S, J, U),
				Read(site_tensor.ProductOn, commRing).At(J, T, U)))
		factors := a.Have(
			"T and U are tensors on J with a nonzero coefficient: φ is positive at each and reads its price",
			"&0 < φ(T) ∧ "+
				"H(T) = price_diversity(R, H, J) * log(φ(T)) / log(&2) ∧ "+
				"&0 < φ(U) ∧ "+
				"H(U) = price_diversity(R, H, J) * log(φ(U)) / log(&2)",
			By(nonzeroT, nonzeroU, tensors, found[6].At(T), found[6].At(U)))
		product := a.Have(
			"the product is nonzero over the domain, so φ also reads its price",
			"H(site_product(R, T, U)) = price_diversity(R, H, J) * log(φ(site_product(R, T, U))) / log(&2)",
			By(
				nonzeroT,
				nonzeroU,
				tensors,
				site_tensor.SiteProductNonzero.Read(R).At(J, T, U),
				found[6].At(a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"))))
		logs := a.Have(
			"φ multiplies its values at T and U, and the logarithm of a "+
				"product of positive numbers is the sum of their logarithms",
			"log(φ(site_product(R, T, U))) = log(φ(T)) + log(φ(U))",
			ByArith(
				factors,
				tensors,
				multiplicative.At(T, U),
				real_exp_log.LogMul.At(a.TermAs[Real]("φ(T)"), a.TermAs[Real]("φ(U)"))))
		a.Show(
			"each price is δ·log₂ φ: the prices add as the logarithms do",
			ByArith(product, factors, Scaled(a.TermAs[Real]("price_diversity(R, H, J) / log(&2)"), logs)))
	}),
})}

// TensorPowerPrice — over an integral domain, in a system of spectral prices on
// M, the n-th tensor power of a nonzero tensor on a set of sites of M costs n
// times the price of the tensor. The proof is an induction on n: the zeroth
// power is the unit, which costs nothing, and each further factor adds its
// price.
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
				site_tensor.SitePowerClauses.At(ops, U, a.TermAs[Nat]("0")),
				PriceUnit.At(ops, M, H),
			))
		a.Step(
			"multiplying by U increases the price by H(U)",
			func(b *Argument, previousPrice Fact) {
				power := b.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
				powerFormat := b.Have(
					"the preceding power is a nonzero tensor on J",
					"site_tensor_on(R, J, site_power(R, U, n)) ∧ site_nonzero(R, site_power(R, U, n))",
					ByStructure(R, commutative, tensorOnSites, nonzeroTensor))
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
						powerFormat,
						site_tensor.SitePowerClauses.At(ops, U, n),
						PriceProduct.At(ops, M, H, J, U, power)))
				b.Show(
					"add one further copy of the factor price",
					ByArith(previousPrice, successorPrice))
			})
	}),
})}

// PriceSum — in a system of spectral prices on M, the sum of two tensors with
// the same labels on a finite set S of at least two sites of M costs at most a
// bound that both summands keep, plus the price of one bit shared by S; a
// summand that is zero needs no bound. Take the spectral point φ of S and
// write δ for the price of the bit shared by S, which is positive. The sum is
// a restriction of the direct sum on S, so a tensor on S, and it has a nonzero
// coefficient: φ reads its price, 2^(H/δ). At each summand φ is at most
// 2^(c/δ): it vanishes where every coefficient does, and otherwise reads the
// summand's price, at most c. φ is subadditive, so at the sum it is at most
// 2 · 2^(c/δ) = 2^(c/δ + 1); as 2^x increases strictly the sum's price over δ
// is at most c/δ + 1, and δ, positive, clears the divisor.
var PriceSum = priceSumThm{family.Add(registry.ProofEntry{
	Name: "PriceSum",
	Key:  "prop_f6073b29fee28c9e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀c:real.",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"S ⊆ M",
			"∃a b:B. a ∈ S ∧ b ∈ S ∧ a ≠ b",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"T.labels = U.labels",
			"∃y:(B → num → num). T.coeff(y) + U.coeff(y) ≠ R.zero",
			"(∀y:(B → num → num). T.coeff(y) = R.zero) ∨ H(T) ≤ c",
			"(∀y:(B → num → num). U.coeff(y) = R.zero) ∨ H(U) ≤ c",
		},
		Conclusion: "H(site_sum(R, T, U)) ≤ c + price_diversity(R, H, S)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		c *Expr[Real],
		prices, inside, twoSites, onT, onU, sameLabels, nonzero, boundT, boundU Fact,
	) {
		finiteS := site_tensor.OnFinite.Read(onT)
		priced := a.Conjuncts(
			a.Unfolded(prices, SpectralPricesDef),
			"the wire prices make M a metric space",
			"on each finite set of at least two sites of M a spectral point reads the prices")
		φ, point := a.UnpackAs[Fun[SiteTensor[A, B], Real]](
			GroupPremises(finiteS, inside, twoSites, priced[1].At(S)), "φ")
		spectral := a.Conjuncts(
			point,
			"φ is a spectral point on S",
			"φ reads the price of each tensor on S with a nonzero coefficient")
		vanishing := Read(asymptotic_spectrum.SpectralZero, R)

		positive := a.Have(
			"the price δ of the bit shared by S, which has two distinct sites, is positive",
			"&0 < price_diversity(R, H, S)",
			By(prices, finiteS, inside, twoSites, Read(PriceDiversityPositive, R).At(M, H, S)))
		nonempty := a.Have(
			"S, holding two distinct sites, is not empty",
			"S ≠ ∅",
			BySets(twoSites))
		sum := a.TermAs[SiteTensor[A, B]]("site_sum(R, T, U)")
		sumOn := a.Have(
			"the sum is a restriction of the direct sum on S, so a tensor on S",
			"site_tensor_on(R, S, site_sum(R, T, U))",
			By(
				nonempty,
				sameLabels,
				onT,
				onU,
				Read(site_tensor.SumBelowDirectSum, R).At(S, T, U),
				Read(site_tensor.RestrictionOn, R)))
		atSum := a.Have(
			"the sum's coefficients are T's plus U's, one of them nonzero: φ reads the sum's price",
			"φ(site_sum(R, T, U)) = real_rpow(&2, H(site_sum(R, T, U)) / price_diversity(R, H, S))",
			By(
				nonzero,
				sumOn,
				site_tensor.SiteNonzeroDef,
				spectral[1].At(sum),
				site_tensor.SiteSumDef,
				At(
					function_module.FunAddDef,
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("T.coeff"),
					a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("U.coeff"))))

		two := a.TermAs[Real]("&2")
		δ := a.TermAs[Real]("price_diversity(R, H, S)")
		exponentC := a.TermAs[Real]("c / price_diversity(R, H, S)")
		bound := a.Have(
			"at a tensor on S that is zero or costs at most c, φ is at most 2^(c/δ)",
			Statement{
				Binders: "∀X:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(R, S, X)",
					"(∀y:(B → num → num). X.coeff(y) = R.zero) ∨ H(X) ≤ c",
				},
				Conclusion: "φ(X) ≤ real_rpow(&2, c / price_diversity(R, H, S))",
			},
			Derive(func(b *Argument) {
				X := b.FixAs[SiteTensor[A, B]]()
				given := b.Assume()
				nonzeroX := b.Unless(
					b.TermAs[Bool]("∀y:(B → num → num). X.coeff(y) = R.zero"),
					"φ vanishes at X when all its coefficients do",
					Given(func(d *Argument, zero Fact) {
						d.Show(
							"so φ(X) = 0, below the positive 2^(c/δ)",
							ByArith(zero, given, spectral[0], vanishing.At(S, φ, X), real_rpow.RpowPositive.At(two, exponentC)))
					}))
				nonzero := b.Have(
					"so X is nonzero",
					"site_nonzero(R, X)",
					By(nonzeroX, site_tensor.SiteNonzeroDef))
				b.Show(
					"X has a nonzero coefficient, so H(X) ≤ c and φ reads "+
						"its price: 2^(H(X)/δ) ≤ 2^(c/δ), δ being positive",
					ByArith(
						nonzeroX,
						nonzero,
						given,
						positive,
						spectral[1].At(X),
						real_rpow.RpowLessEqExponent.At(two, b.TermAs[Real]("H(X) / price_diversity(R, H, S)"), exponentC),
						real_order_field.LessEqDivMulRight.At(b.TermAs[Real]("H(X)"), exponentC, δ)))
			}))
		doubled := a.Have(
			"φ is subadditive and at most 2^(c/δ) at each summand: "+
				"at the sum it is at most 2 · 2^(c/δ) = 2^(c/δ + 1)",
			"φ(site_sum(R, T, U)) ≤ real_rpow(&2, c / price_diversity(R, H, S) + &1)",
			ByArith(
				spectral[0],
				onT,
				onU,
				sameLabels,
				nonempty,
				boundT,
				boundU,
				Read(asymptotic_spectrum.SpectralSum, R).At(S, φ, T, U),
				bound.At(T),
				bound.At(U),
				real_rpow.RpowAdd.At(two, exponentC, a.TermAs[Real]("&1")),
				real_rpow.RpowOneExponent.At(two)))
		exponentSum := a.TermAs[Real]("H(site_sum(R, T, U)) / price_diversity(R, H, S)")
		exponentBound := a.TermAs[Real]("c / price_diversity(R, H, S) + &1")
		a.Show(
			"φ reads the sum's price and 2^x increases strictly in x: the "+
				"price over δ is at most c/δ + 1, and δ > 0 clears the divisor",
			ByArith(
				atSum,
				doubled,
				positive,
				real_rpow.RpowLessExponent.At(two, exponentBound, exponentSum),
				real_order_field.LessEqDivMulRight.At(a.TermAs[Real]("H(site_sum(R, T, U))"), exponentBound, δ)))
	}),
})}
