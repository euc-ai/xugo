// diversity.go — the scale of the prices: the price of a bit shared by a set
// of sites, which every price on the set is read at, and what the reading
// through one spectral point gives: the prices of the diagonals and of the
// unit, and a nonzero ring.

package spectral_prices

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PriceDiversityPositive — in a system of spectral prices, the price of a bit
// shared by a finite set of at least two sites is positive. Take the spectral
// point φ of the set S and write δ for the price of the bit shared by S. At a
// tensor on S where φ does not vanish some coefficient is nonzero, so φ reads
// the tensor's price there. The bit shared by S is the diagonal with two labels
// on all of S, where φ is 2: so 2^(δ/δ) = 2, which keeps δ off zero — division
// by zero gives zero in this logic, and were δ zero, δ/δ would be 0 and 2^0 = 1.
// The unit restricts to the bit shared by two distinct sites a and b, so φ is
// at least 1 there, and it reads the price d of the wire between them: 2^(d/δ)
// ≥ 1, and d/δ is not negative. The wire prices are a metric, so d is
// positive, and with it δ.
var PriceDiversityPositive = priceDiversityPositiveThm{family.Add(registry.ProofEntry{
	Name: "PriceDiversityPositive",
	Key:  "prop_7418002567a6a723",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀S:set(B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃a b:B. a ∈ S ∧ b ∈ S ∧ a ≠ b",
		},
		Conclusion: "&0 < price_diversity(R, H, S)",
		Abbrev: Abbrev{
			{Name: "bit", Text: "λK:set(B). site_diagonal(R, K, number_labels(2))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		prices, finiteS, inside, twoSites Fact,
	) {
		priced := a.Conjuncts(
			a.Unfolded(prices, SpectralPricesDef),
			"the wire prices make M a metric space",
			"on each finite set of at least two sites of M a spectral point reads the prices")
		metric := priced[0]
		φ, point := a.UnpackAs[Fun[SiteTensor[A, B], Real]](
			GroupPremises(finiteS, inside, twoSites, priced[1].At(S)), "φ")
		spectral := a.Conjuncts(
			point,
			"φ is a spectral point on S",
			"φ reads the price of each tensor on S with a nonzero coefficient")
		atUnit := asymptotic_spectrum.SpectralUnit.Read(spectral[0])
		vanishing := Read(asymptotic_spectrum.SpectralZero, R)
		monotone := asymptotic_spectrum.SpectralMonotone.Read(spectral[0])
		siteA, siteB, sites := a.Unpack2As[B, B](twoSites, "a", "b")
		apart := a.Conjuncts(
			sites,
			"a is a site of S",
			"b is a site of S",
			"a and b are distinct")

		ring := a.TermAs[RingOps[A]]("R")
		twoLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		two := a.TermAs[Nat]("2")
		twoReal := a.TermAs[Real]("&2")

		reads := a.Have(
			"φ reads the price of each tensor on S where it does not "+
				"vanish: φ is zero at a tensor whose coefficients all vanish",
			Statement{
				Binders: "∀T:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(R, S, T)",
					"φ(T) ≠ &0",
				},
				Conclusion: "φ(T) = real_rpow(&2, H(T) / price_diversity(R, H, S))",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]()
				nonzero := b.Assume()
				b.Show(
					"so some coefficient of T is nonzero, and φ reads its price",
					By(nonzero, spectral[0], vanishing.At(S, φ, T), site_tensor.SiteNonzeroDef, spectral[1].At(T)))
			}))

		bit := a.TermAs[SiteTensor[A, B]]("«bit»(S)")
		atBit := a.Have(
			"φ is 2 at the bit shared by S, and reads there the price δ of that bit: 2^(δ/δ) = 2",
			"real_rpow(&2, price_diversity(R, H, S) / price_diversity(R, H, S)) = &2",
			Derive(func(b *Argument) {
				value := b.Have(
					"the bit shared by S is the diagonal with two labels "+
						"on all of the nonempty S, where a spectral point is 2",
					"φ(«bit»(S)) = &2",
					By(
						spectral[0],
						finiteS,
						apart[0],
						set_basic.MemberNotEmpty.At(S),
						site_tensor.NumberLabelsCard.At(two),
						Read(asymptotic_spectrum.SpectralDiagonal, R).At(S, φ, twoLabels)))
				b.Show(
					"the bit is a tensor on S where φ does not vanish, and its price is δ",
					ByArith(
						value,
						finiteS,
						reads.At(bit),
						site_tensor.NumberLabelsCard.At(two),
						set_order.SubsetRefl.At(S),
						Read(site_tensor.DiagonalOn, R).At(S, S, twoLabels),
						PriceDiversityDef.At(ring, H, S)))
			}))

		inM := a.Unfolded(inside, set_basic.SubsetDef)
		wire := a.Have(
			"the wire between the distinct sites a and b of M "+
				"has a positive price, the wire prices being a metric",
			"&0 < price_distance(R, H, a, b)",
			ByArith(
				inM,
				apart[0],
				apart[1],
				apart[2],
				metric_space.DistNonneg.Read(metric).AsFact().At(siteA, siteB),
				metric_space.DistZeroIff.Read(metric).AsFact().At(siteA, siteB)))

		pairBit := a.TermAs[SiteTensor[A, B]]("«bit»({a, b})")
		atPair := a.Have(
			"φ is at least 1 at the bit shared by a and b, and "+
				"reads there the price d of the wire: 1 ≤ 2^(d/δ)",
			"&1 ≤ real_rpow(&2, price_distance(R, H, a, b) / price_diversity(R, H, S))",
			Derive(func(b *Argument) {
				pair := b.TermAs[Set[B]]("{a, b}")
				single := b.TermAs[Set[B]]("{b}")
				labelZero := b.TermAs[Fun[Nat, Nat]]("number_label(0)")
				oneLabel := b.TermAs[Set[Fun[Nat, Nat]]]("{number_label(0)}")
				oneDiagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {a, b}, {number_label(0)})")
				unit := b.TermAs[SiteTensor[A, B]]("site_unit(R)")
				onS := b.Have(
					"a and b are sites of S",
					"{a, b} ⊆ S",
					By(
						apart[0],
						apart[1],
						set_order.InsertSubset.At(single, S, siteA),
						set_order.SingSubset.At(S, siteB)))
				fewer := b.Have(
					"the label 0 alone is a set of one label: not empty, and no larger than the two labels below 2",
					"{number_label(0)} ≠ ∅ ∧ card({number_label(0)}) ≤ card(number_labels(2))",
					ByArith(
						cardinality.CardSing.At(labelZero),
						site_tensor.NumberLabelsCard.At(two),
						finite_set.FiniteSing.At(labelZero),
						cardinality.CardEqZero.At(oneLabel)))
				aboveOne := b.Have(
					"the unit restricts to the diagonal with one label on {a, b}, and "+
						"that to the bit, and φ, monotone under restriction, is one at the unit",
					"&1 ≤ φ(«bit»({a, b}))",
					ByArith(
						atUnit,
						finiteS,
						onS,
						fewer,
						monotone.At(unit, oneDiagonal),
						monotone.At(oneDiagonal, pairBit),
						finite_set.FiniteSing.At(labelZero),
						site_tensor.NumberLabelsCard.At(two),
						Read(site_tensor.DiagonalSingletonUnit, R).At(S, pair, labelZero),
						Read(site_tensor.DiagonalBelow, R).At(S, pair, oneLabel, twoLabels)))
				b.Show(
					"the bit shared by a and b is a tensor on S where φ does not vanish, and its price is d",
					ByArith(
						aboveOne,
						finiteS,
						onS,
						reads.At(pairBit),
						site_tensor.NumberLabelsCard.At(two),
						Read(site_tensor.DiagonalOn, R).At(S, pair, twoLabels),
						PriceDistanceDef.At(ring, H, siteA, siteB),
						PriceDiversityDef.At(ring, H, pair)))
			}))

		a.Show(
			"2^t increases strictly in t, so δ/δ ≥ 1 and d/δ ≥ 0: were δ zero, "+
				"δ/δ would be 0 and 2^0 = 1, so δ ≠ 0, with the sign of the positive d",
			ByArith(
				atBit,
				atPair,
				wire,
				real_rpow.RpowOneExponent.At(twoReal),
				real_rpow.RpowZeroExponent.At(twoReal),
				real_rpow.RpowLessExponent.At(
					twoReal,
					a.TermAs[Real]("price_diversity(R, H, S) / price_diversity(R, H, S)"),
					a.TermAs[Real]("&1")),
				real_rpow.RpowLessExponent.At(
					twoReal,
					a.TermAs[Real]("price_distance(R, H, a, b) / price_diversity(R, H, S)"),
					a.TermAs[Real]("&0"))))
	}),
})}

// priceReading — in a system of spectral prices on M with two distinct sites,
// each finite set S of sites of M lies in a finite set J of sites of M, with two
// distinct sites, on which one spectral point φ reads every price: the bit shared
// by J has a positive price δ, and at a tensor on J with a nonzero coefficient φ
// is positive and the price is δ times log₂ φ. Take J = S ∪ {a, b} for two
// distinct sites a and b of M, and φ the spectral point the prices give J; δ is
// positive, J having two distinct sites. At a tensor T on J with a nonzero
// coefficient φ(T) = 2^(H(T)/δ), a positive number whose logarithm is H(T)/δ
// times log 2; log 2 is positive as well, and solving for H(T) gives the reading.
var priceReading = priceReadingThm{family.Add(registry.ProofEntry{
	Name: "priceReading",
	Key:  "prop_4a5f2e32a3b3c872",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀S:set(B).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
		},
		Conclusion: "∃J:set(B). ∃φ:(site_tensor(A, B) → real). " +
			"    finite(J) ∧ " +
			"    S ⊆ J ∧ " +
			"    J ⊆ M ∧ " +
			"    (∃a b:B. a ∈ J ∧ b ∈ J ∧ a ≠ b) ∧ " +
			"    asymptotic_spectrum(R, J, φ) ∧ " +
			"    &0 < price_diversity(R, H, J) ∧ " +
			"    (∀T:site_tensor(A, B). " +
			"        site_tensor_on(R, J, T) ∧ site_nonzero(R, T) ⇒ " +
			"        &0 < φ(T) ∧ H(T) = price_diversity(R, H, J) * log(φ(T)) / log(&2))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		prices, finiteS, inside, twoSites Fact,
	) {
		priced := a.Conjuncts(
			a.Unfolded(prices, SpectralPricesDef),
			"the wire prices make M a metric space",
			"on each finite set of at least two sites of M a spectral point reads the prices")
		siteA, siteB, sites := a.Unpack2As[B, B](twoSites, "a", "b")
		J, sitesOfJ := a.LetAs[Set[B]]("J", "S ∪ {a, b}")
		onJ := a.Have(
			"J = S ∪ {a, b} is a finite set of sites of M that holds S and has two distinct sites",
			"finite(J) ∧ S ⊆ J ∧ J ⊆ M ∧ (∃x y:B. x ∈ J ∧ y ∈ J ∧ x ≠ y)",
			Simp(Fwd(sitesOfJ)),
			BySets(
				finiteS,
				inside,
				sites,
				finite_set.FiniteSing.At(siteB),
				finite_set.FiniteInsert.At(siteA, a.TermAs[Set[B]]("{b}")),
				finite_set.FiniteUnionImp.At(S, a.TermAs[Set[B]]("{a, b}"))))
		φ, point := a.UnpackAs[Fun[SiteTensor[A, B], Real]](GroupPremises(onJ, priced[1].At(J)), "φ")
		spectral := a.Conjuncts(
			point,
			"φ is a spectral point on J",
			"φ reads the price of each tensor on J with a nonzero coefficient")
		a.Take(J)
		a.Take(φ)

		scale := a.Have(
			"the price δ of the bit shared by J is positive, J having two distinct sites",
			"&0 < price_diversity(R, H, J)",
			By(prices, onJ, Read(PriceDiversityPositive, R).At(M, H, J)))
		twoReal := a.TermAs[Real]("&2")
		reads := a.Have(
			"φ reads the price of each tensor on J with a nonzero "+
				"coefficient as δ·log₂ φ, and is positive there",
			Statement{
				Binders: "∀T:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_nonzero(R, T)",
				},
				Conclusion: "&0 < φ(T) ∧ H(T) = price_diversity(R, H, J) * log(φ(T)) / log(&2)",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[SiteTensor[A, B]]()
				nonzero := b.Assume()
				exponent := b.TermAs[Real]("H(T) / price_diversity(R, H, J)")
				logs := b.Have(
					"φ(T) is 2 to the power H(T)/δ: take logarithms",
					"log(φ(T)) = H(T) / price_diversity(R, H, J) * log(&2)",
					By(nonzero, spectral[1].At(T), real_rpow.LogRpow.At(twoReal, exponent)))
				b.Show(
					"2^(H(T)/δ) is positive, and so is log 2, 2 exceeding 1: solve for H(T), δ being positive",
					logs.Rw(),
					ByArith(
						nonzero,
						scale,
						spectral[1].At(T),
						real_rpow.RpowPositive.At(twoReal, exponent),
						real_exp_log.LogPos.At(twoReal)))
			}))
		a.Show(
			"J holds S in M with two distinct sites, φ is a spectral "+
				"point on it, δ is positive and φ reads the prices",
			By(onJ, spectral[0], scale, reads))
	}),
})}

// PriceDiagonal — in a system of spectral prices, the diagonal on a finite set of
// sites S with k labels costs log₂ k times the price of a bit shared by S: a
// label the sites share, chosen among k, is log₂ k bits. On two sites it is the
// price of a wire, its length times log₂ of its dimension. The prices give S a
// finite set J of sites of M around it and a spectral point φ on J that reads
// them: the bit shared by J has a positive price δ, and at a tensor on J with a
// nonzero coefficient the price is δ times log₂ φ. A diagonal on S is a tensor
// on J, where φ is a power of its number of labels with exponent c, the base-2
// logarithm of φ at the bit shared by S; so φ does not vanish there, nor does
// some coefficient, and the diagonal with k labels costs δ·c·log₂ k. With the
// two labels below 2 it is the bit shared by S, which therefore costs δ·c, and
// with the labels L it costs δ·c·log₂ card(L).
var PriceDiagonal = priceDiagonalThm{family.Add(registry.ProofEntry{
	Name: "PriceDiagonal",
	Key:  "prop_dc62979beec11d6d",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀L:set(num → num).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"finite(S)",
			"S ⊆ M",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"finite(L)",
			"L ≠ ∅",
		},
		Conclusion: "H(site_diagonal(R, S, L)) = price_diversity(R, H, S) * log(&(card(L))) / log(&2)",
		Abbrev: Abbrev{
			{Name: "bit", Text: "λK:set(B). site_diagonal(R, K, number_labels(2))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		S *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		prices, finiteS, inside, twoSites, finiteL, nonempty Fact,
	) {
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
		vanishing := Read(asymptotic_spectrum.SpectralZero, R)

		ring := a.TermAs[RingOps[A]]("R")
		two := a.TermAs[Nat]("2")
		twoReal := a.TermAs[Real]("&2")
		logTwo := a.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(twoReal)))

		exponent := a.TermAs[Real]("log(φ(«bit»(S))) / log(&2)")
		diagonals := a.Have(
			"the diagonal on S with the labels K costs δ·c·log₂ "+
				"card(K), c the base-2 logarithm of φ at the bit shared by S",
			Statement{
				Binders: "∀K:set(num → num).",
				Hypotheses: []string{
					"finite(K)",
					"K ≠ ∅",
				},
				Conclusion: "H(site_diagonal(R, S, K)) = " +
					"price_diversity(R, H, J) * (log(φ(«bit»(S))) / log(&2) * log(&(card(K)))) / log(&2)",
			},
			Derive(func(b *Argument) {
				K := b.FixAs[Set[Fun[Nat, Nat]]]()
				given := b.Assume()
				count := b.Have(
					"K, finite and not empty, has a positive number of labels",
					"0 < card(K)",
					ByArith(given, cardinality.CardEqZero.At(K)))
				labels := b.TermAs[Real]("&(card(K))")
				power := b.Have(
					"φ is card(K) to the power c at the diagonal on S with "+
						"the labels K: not zero, its logarithm c·log card(K)",
					"φ(site_diagonal(R, S, K)) ≠ &0 ∧ "+
						"log(φ(site_diagonal(R, S, K))) = log(φ(«bit»(S))) / log(&2) * log(&(card(K)))",
					ByArith(
						count,
						given,
						found[0],
						found[1],
						found[4],
						Read(asymptotic_spectrum.SpectralDiagonalPower, R).At(J, S, φ, K),
						real_rpow.RpowPositive.At(labels, exponent),
						real_rpow.LogRpow.At(labels, exponent)))
				diagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, K)")
				b.Show(
					"the diagonal is a tensor on J where φ does not vanish, so neither do "+
						"all its coefficients, φ being zero where they do: φ reads its price",
					By(
						given,
						power,
						found[0],
						found[1],
						Read(site_tensor.DiagonalOn, R).At(J, S, K),
						found[4],
						vanishing.At(J, φ, diagonal),
						site_tensor.SiteNonzeroDef,
						found[6].At(diagonal)))
			}))

		twoLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		atBit := a.Have(
			"with the two labels below 2 the diagonal is the "+
				"bit shared by S, and log₂ 2 = 1: the bit costs δ·c",
			"price_diversity(R, H, S) = price_diversity(R, H, J) * (log(φ(«bit»(S))) / log(&2))",
			ByArith(
				logTwo,
				PriceDiversityDef.At(ring, H, S),
				diagonals.At(twoLabels),
				site_tensor.NumberLabelsCard.At(two),
				cardinality.CardEqZero.At(twoLabels)))
		a.Show(
			"with the labels L the diagonal costs δ·c·log₂ "+
				"card(L), and δ·c is the price of the bit shared by S",
			atBit.Rw(),
			ByArith(finiteL, nonempty, diagonals.At(L)))
	}),
})}

// PriceUnit — in a system of spectral prices on a set M with two distinct
// sites, the unit tensor costs nothing. Read at the empty set of sites, the
// prices give a finite set J of sites of M and a spectral point φ on J that reads
// them. A spectral point on a finite set of sites leaves the unit a nonzero
// coefficient, and φ is one at the unit, a tensor on J: so φ reads the price of
// the unit as δ times log₂ 1, which is zero.
var PriceUnit = priceUnitThm{family.Add(registry.ProofEntry{
	Name: "PriceUnit",
	Key:  "prop_e1528de458958686",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
		},
		Conclusion: "H(site_unit(R)) = &0",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[SiteTensor[A, B], Real],
		prices, twoSites Fact,
	) {
		J, φ, reading := a.Unpack2As[Set[B], Fun[SiteTensor[A, B], Real]](
			GroupPremises(
				prices,
				twoSites,
				finite_set.FiniteRules.Inst[B](),
				set_order.EmptySubset.At(M),
				priceReading.Read(R).At(M, H, a.TermAs[Set[B]]("∅"))),
			"J",
			"φ")
		found := a.Conjuncts(
			reading,
			"J is finite",
			"J holds the empty set",
			"J lies in M",
			"J has two distinct sites",
			"φ is a spectral point on J",
			"the bit shared by J has a positive price δ",
			"φ reads the price of each tensor on J with a nonzero coefficient as δ·log₂ φ")
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		a.Show(
			"the unit, a tensor on J, has a nonzero coefficient and φ is "+
				"one there: so φ reads its price as δ·log₂ 1, which is zero",
			ByArith(
				found[0],
				found[4],
				Read(site_tensor.UnitOn, R).At(J),
				asymptotic_spectrum.SpectralOneNotZero.Read(R).At(J, φ),
				asymptotic_spectrum.SpectralUnit.Read(found[4]),
				found[6].At(unit),
				real_exp_log.LogOne))
	}),
})}

// PriceRingNonzero — spectral prices on a set with two distinct sites are
// prices over a nonzero ring. On two distinct sites a and b of M the prices are
// read by a spectral point φ on the finite set {a, b}, and a spectral point on a
// finite set of sites lives over a nonzero ring.
var PriceRingNonzero = priceRingNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PriceRingNonzero",
	Key:  "prop_e4c4b259fab46e0a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
		},
		Conclusion: "R.one ≠ R.zero",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		M *Expr[Set[B]],
		H *Arrow[site_tensor.SiteTensor[A, B], Real],
		prices, twoSites Fact,
	) {
		siteA, siteB, sites := a.Unpack2As[B, B](twoSites, "a", "b")
		pair := a.TermAs[Set[B]]("{a, b}")
		onPair := a.Have(
			"{a, b} is a finite set of sites of M with two distinct sites",
			"finite({a, b}) ∧ {a, b} ⊆ M ∧ (∃x y:B. x ∈ {a, b} ∧ y ∈ {a, b} ∧ x ≠ y)",
			BySets(
				sites,
				finite_set.FiniteInsert.At(siteA, a.TermAs[Set[B]]("{b}")),
				finite_set.FiniteSing.At(siteB)))
		priced := a.Conjuncts(
			a.Unfolded(prices, SpectralPricesDef),
			"the wire prices make M a metric space",
			"on each finite set of at least two sites of M a spectral point reads the prices")
		φ, spectral := a.ObtainAs[Fun[site_tensor.SiteTensor[A, B], Real]](
			"the prices on {a, b} are read by a spectral point φ",
			"∃φ:(site_tensor(A, B) → real). asymptotic_spectrum(R, {a, b}, φ)",
			By(onPair, priced[1].At(pair)))
		a.Show(
			"a spectral point on the finite set {a, b} lives over a nonzero ring",
			By(onPair, spectral, asymptotic_spectrum.SpectralOneNotZero.Read(R).At(pair, φ)))
	}),
})}
