package phase_schedule

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

var ReciprocalPeriodSelection = reciprocalPeriodSelectionThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPeriodSelection",
	Key:  "prop_33e1a33e44e9236b",
	Reading: "From n finite sets of natural numbers at least 2, each of more than " +
		"(2N + 1)ⁿ elements, one can pick a number from each so that the logarithms of " +
		"the picks satisfy no reciprocal relation with integer coefficients of absolute " +
		"value at most N. The count compares the relations excluded with the candidates.",
	Deps: []registry.EntryLike{
		real_exp_log.LogLessIff,
		real_exp_log.LogPos,
		cardinality.CardDiff,
		cardinality.BoundedCountOfImage,
	},
	Build: family.Card(Statement{
		Binders: "∀n N:num. ∀Q:(num → set(num)).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ finite(Q(i)) ∧ (2 * N + 1) ^ n < card(Q(i)) ∧ (∀q:num. q ∈ Q(i) ⇒ 2 ≤ q)",
		},
		Conclusion: "∃P:(num → num). " +
			"    (∀i:num. i < n ⇒ P(i) ∈ Q(i)) ∧ reciprocal_nonresonant(n, N, λi:num. log(&P(i)))",
	},
		"Pick the numbers in the order of their index. A relation whose last nonzero coefficient stands "+
			"at the index i determines the i-th logarithm from the earlier picks, so it excludes at most "+
			"one member of the i-th set, and fewer than (2N + 1)^(i + 1) coefficient vectors have that last "+
			"index. A pick outside the excluded members therefore exists at every index, and every relation "+
			"is avoided at its last nonzero index, the logarithm of a number at least 2 being positive."),
})}

var CalibratedPeriodsExist = calibratedPeriodsExistThm{family.Add(registry.ProofEntry{
	Name: "CalibratedPeriodsExist",
	Key:  "prop_f7774ff29da8a835",
	Reading: "If every interval (X, 2X] with X large holds at least X/(2·[E:ℚ]·log(2X)) " +
		"primes that split completely in E, then at every large calibration integer and for " +
		"every admissible set of forbidden primes there are calibrated periods: three " +
		"completion primes and an auxiliary prime free of reciprocal relations.",
	Deps: []registry.EntryLike{
		ReciprocalPeriodSelection,
		real_exp_log.ExpLog,
		real_exp_log.LogMul,
		real_exp_log.LogLessIff,
		cardinality.CardDiff,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀k:num.",
		Hypotheses: []string{
			"split_prime_supply(E)",
		},
		Conclusion: "∃G₀:num. ∀G:num. ∀F:set(num). " +
			"    G₀ ≤ G ∧ calibration_forbidden(k, G, F) ⇒ ∃P:(num → num). calibrated_periods(E, G, F, P)",
	},
		"Write y = log G and take X = exp((i + 1)·y⁸) for i = 0, 1, 2 and X = exp(G⁶). The hypothesis "+
			"puts at least X/(2·[E:ℚ]·log(2X)) split primes in (X, 2X], a number whose logarithm is at "+
			"least y⁸ − O(log y), while F has at most y⁴/log 2 members and (2N + 1)⁴, N the phase order, "+
			"has logarithm 12·y² + O(y). For large G each of the four intervals so holds more than (2N + "+
			"1)⁴ split primes outside F, the selection of numbers free of reciprocal relations applies to "+
			"them, and a prime in (X, 2X] has its logarithm within log 2 above log X."),
})}

var NonresonantPhaseHit = nonresonantPhaseHitThm{family.Add(registry.ProofEntry{
	Name: "NonresonantPhaseHit",
	Key:  "prop_45518e524c63ba2d",
	Reading: "If n periods have no reciprocal relation with coefficients up to N " +
		"and (2N + 1)ⁿ·exp(−4Nη²) < 1, then after any time T there is a time t at which " +
		"every t/R(i) is within η of its target α(i) modulo 1. No rational independence " +
		"of the reciprocals is asked, only the absence of the relations up to N.",
	Deps: []registry.EntryLike{
		binomial.CentralBinomialLowerBound,
		binomial.Expansion,
		real_trigonometry.CosAbsLessEqOne,
		real_trigonometry.CosPeriodicInteger,
		real_exp_log.ExpTangent,
	},
	Build: family.Card(Statement{
		Binders: "∀n N:num. ∀R α:(num → real). ∀η T:real.",
		Hypotheses: []string{
			"reciprocal_nonresonant(n, N, R)",
			"&0 < η",
			"&(2 * N + 1) ^ n * exp(-(&4 * &N * η ^ 2)) < &1",
		},
		Conclusion: "∃t:real. T ≤ t ∧ (∀i:num. i < n ⇒ ∃m:int. |t / R(i) - α(i) - real_of_int(m)| < η)",
	},
		"Let F(t) be the product over i < n of cos(π·(t/R(i) − α(i)))^(2N). The binomial "+
			"theorem writes each factor as a sum of 2N + 1 exponentials, so F is a sum of "+
			"exponentials whose frequencies are the reciprocal combinations with coefficients "+
			"between −N and N; only the zero vector gives frequency zero, and the mean of F over "+
			"[T, T + L] tends to (4^(−N)·C(2N, N))ⁿ ≥ (2N + 1)^(−n) as L grows. If at every t ≥ "+
			"T some coordinate were at distance at least η from the integers, then cos²(πy) ≤ 1 "+
			"− 4y² ≤ exp(−4y²) for ∣y∣ ≤ 1/2 would bound F by exp(−4Nη²) there, below that mean."),
})}

var CalibratedPhaseHit = calibratedPhaseHitThm{family.Add(registry.ProofEntry{
	Name: "CalibratedPhaseHit",
	Key:  "prop_100d1fd816d4e8f6",
	Reading: "At a calibration integer G ≥ 1, four periods of absolute value at most " +
		"2·G⁶ with no reciprocal relation up to the phase order have, after any time T, a " +
		"time within a twentieth of the slack of a prescribed residue modulo each of them.",
	Deps: []registry.EntryLike{
		NonresonantPhaseHit,
		real_exp_log.ExpTangent,
		real_exp_log.ExpLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀G:num. ∀R a:(num → real). ∀T:real.",
		Hypotheses: []string{
			"1 ≤ G",
			"reciprocal_nonresonant(4, phase_order(G), R)",
			"∀i:num. i < 4 ⇒ |R(i)| ≤ &2 * &G ^ 6",
		},
		Conclusion: "∃t:real. " +
			"    T ≤ t ∧ " +
			"    (∀i:num. i < 4 ⇒ ∃m:int. |t - a(i) - real_of_int(m) * R(i)| ≤ calibration_slack(G) / &20)",
	},
		"Put η for the phase precision and N for the phase order, so that η ≤ 1/40 and 1/η³ "+
			"≤ N < 1/η³ + 1. Then 4Nη² ≥ 4/η and 2N + 1 < 2/η³ + 3, and log(2u³ + 3) < u for u "+
			"≥ 40, so (2N + 1)⁴·exp(−4Nη²) < 1. The periods are nonzero, and the phase hit at "+
			"the targets a(i)/R(i) gives a time t ≥ T with every t/R(i) within η of its target "+
			"modulo 1; multiplying by ∣R(i)∣ ≤ 2·G⁶ turns η into a twentieth of the slack."),
})}

var WindowMarkLengths = windowMarkLengthsThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkLengths",
	Key:  "prop_8eb9c17d0d2a25db",
	Reading: "The mark of the symbol 1 has logarithmic length b on the leaf 0 at the " +
		"labels over the identity, that of the symbol 2 has length b on the far leaves at the " +
		"labels over c, and every other mark length is zero, the blank symbol's among them.",
	Deps: []registry.EntryLike{
		double_window.WindowMarkDef,
		double_window.WindowBandDef,
		real_exp_log.LogExp,
		real_exp_log.LogDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀s l:num. ∀g:permutation(complex).",
		Hypotheses: []string{
			"&0 < 𝒲.width",
		},
		Conclusion: "window_mark_length(𝒲, s, l, g) = " +
			"COND(s = 1 ∧ l = 0 ∧ permutation_restrict(𝒲.base.carrier, g) = permutation_identity, " +
			"    𝒲.width, " +
			"    COND(s = 2 ∧ " +
			"        0 < l ∧ " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        permutation_restrict(𝒲.base.carrier, g) = 𝒲.frobenius, " +
			"        𝒲.width, " +
			"        &0))",
	},
		"A mark is the zero profile or the indicator of a band exp(h) ≤ u < exp(h + "+
			"b) at the labels whose restriction is prescribed. The integral of 1/u over "+
			"that band is b, and the integrand vanishes identically at every other label."),
})}

var FillerTilingExact = fillerTilingExactThm{family.Add(registry.ProofEntry{
	Name: "FillerTilingExact",
	Key:  "prop_a685c8c63b131d08",
	Reading: "For a filler partition and a symbol s ≤ 2, at every pair of a leaf " +
		"and a label the period [0, log P(s)) is the disjoint union of the mark of " +
		"s, placed at the cut, and the fillers of the groups 0, …, s at their tiling " +
		"offsets. One cut of the group 0 serves the blank symbol and both marks.",
	Deps: []registry.EntryLike{
		WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀P:(num → num). " +
			"∀F:set(num). " +
			"∀T:filler_table. " +
			"∀s l:num. " +
			"∀g:permutation(complex).",
		Hypotheses: []string{
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"filler_partition(𝒲, G, P, F, T)",
			"s ≤ 2",
			"l ≤ window_far_leaves(𝒲.offset)",
			"g ∈ nf_group(𝒲.host).carrier",
		},
		Conclusion: "⟦&0, log(&P(s))⟭ = " +
			"«mark» ∪ ⋃{«filler»(i, j) | i:num, j:num | i ≤ s ∧ j < T.steps(i)} ∧ " +
			"(∀i j:num. " +
			"    i ≤ s ∧ j < T.steps(i) ⇒ " +
			"    «mark» ∩ «filler»(i, j) = ∅ ∧ " +
			"    (∀i' j':num. " +
			"        i' ≤ s ∧ j' < T.steps(i') ∧ (i ≠ i' ∨ j ≠ j') ⇒ «filler»(i, j) ∩ «filler»(i', j') = ∅))",
		Abbrev: Abbrev{
			{Name: "mark", Text: "⟦filler_cut(𝒲.offset, l), " +
				"    filler_cut(𝒲.offset, l) + window_mark_length(𝒲, s, l, g)⟭"},
			{Name: "filler", Text: "λi:num. λj:num. " +
				"    ⟦tiling_offset(𝒲, T, s, i, j, l, g), " +
				"        tiling_offset(𝒲, T, s, i, j, l, g) + T.length(i, j, l, g)⟭"},
		},
	},
		"The two pieces of the group 0 have lengths the cut and log P(0) less the cut, both "+
			"positive, and every other filler has length zero or at least log 2. Laid from zero in their "+
			"order, with the mark of s inserted at the cut, the pieces are consecutive intervals: the "+
			"group 0 and the mark end at log P(0) plus the mark length of s, and the length identity of "+
			"the group i moves the end to log P(i) plus the mark length of s less that of i, which at i "+
			"= s is log P(s). A mark has length b or 0, and the cut is positive because 0 < b < x."),
})}

var CompletionStepCoversPeriod = completionStepCoversPeriodThm{family.Add(registry.ProofEntry{
	Name: "CompletionStepCoversPeriod",
	Key:  "prop_f5eac0e79b82ad7a",
	Reading: "In a placement of a filler partition, at a level, a candidate, a symbol s ≤ 2 and a " +
		"pair of a leaf and a label, the bands of the completion step, each enlarged by the slack at " +
		"both ends, cover the circle of the period of s: every real number has a translate by a multiple " +
		"of log P(s) in the enlarged mark of s at the candidate or in an enlarged filler of a group i ≤ s.",
	Deps: []registry.EntryLike{
		FillerTilingExact,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀P:(num → num). " +
			"∀F:set(num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀a k s l:num. " +
			"∀g:permutation(complex). " +
			"∀w:real.",
		Hypotheses: []string{
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"filler_partition(𝒲, G, P, F, T)",
			"band_placement(𝒲, G, P, T, Λ, Y)",
			"1 ≤ a",
			"a ≤ G",
			"1 ≤ k",
			"k ≤ G ^ 2",
			"s ≤ 2",
			"l ≤ window_far_leaves(𝒲.offset)",
			"g ∈ nf_group(𝒲.host).carrier",
		},
		Conclusion: "∃m:int. " +
			"    &0 < window_mark_length(𝒲, s, l, g) ∧ " +
			"    w + real_of_int(m) * log(&P(s)) ∈ " +
			"    ⟦«pattern» - calibration_slack(G), " +
			"        «pattern» + window_mark_length(𝒲, s, l, g) + calibration_slack(G)⟧ ∨ " +
			"    (∃i j:num. " +
			"        i ≤ s ∧ " +
			"        j < T.steps(i) ∧ " +
			"        &0 < T.length(i, j, l, g) ∧ " +
			"        w + real_of_int(m) * log(&P(s)) ∈ " +
			"        ⟦Y.segment(a, i, j, l, g) - calibration_slack(G), " +
			"            Y.segment(a, i, j, l, g) + T.length(i, j, l, g) + calibration_slack(G)⟧)",
		Abbrev: Abbrev{
			{Name: "pattern", Text: "Y.candidate(a, k) + filler_cut(𝒲.offset, l) - filler_cut(𝒲.offset, 0)"},
		},
	},
		"Reduce w modulo log P(s) into [0, log P(s)), which the mark of s and the fillers of the "+
			"groups up to s tile. The candidate scale is at the cut of the leaf 0 modulo the period "+
			"up to a tenth of the slack, so the band of the mark, which begins at the candidate "+
			"scale plus the difference of the two cuts, is within that error of the mark's tile; "+
			"each filler of a group i ≤ s is within the same error of its tile. A point of a tile "+
			"therefore has a translate within a tenth of the slack of the band placed for it."),
})}

var FillerPartitionCounts = fillerPartitionCountsThm{family.Add(registry.ProofEntry{
	Name: "FillerPartitionCounts",
	Key:  "prop_bb4ba4cf3cf637fb",
	Reading: "A filler partition at calibrated periods has, in each of the groups 1 and 2, " +
		"at most (M + 1)·[E:ℚ]·(D + log 2 + b)/log 2 steps, D the calibration span and M the " +
		"number of far leaves; every filler and the logarithm of every step prime is at most D + " +
		"log 2 + b; and the fillers of a pair total log P(2) less the mark length of the symbol 2.",
	Deps: []registry.EntryLike{
		WindowMarkLengths,
		galois_primes.RelativeGaloisGroup,
		real_exp_log.LogLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀G:num. ∀P:(num → num). ∀F:set(num). ∀T:filler_table.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"calibrated_periods(𝒲.host, G, F, P)",
			"filler_partition(𝒲, G, P, F, T)",
		},
		Conclusion: "(∀i:num. " +
			"    1 ≤ i ∧ i ≤ 2 ⇒ " +
			"    &T.steps(i) * log(&2) ≤ &(window_far_leaves(𝒲.offset) + 1) * &nf_degree(𝒲.host) * «bound» ∧ " +
			"    (∀j:num. j < T.steps(i) ⇒ log(&T.prime(i, j)) ≤ «bound») ∧ " +
			"    (∀j l:num. ∀g:permutation(complex). " +
			"        j < T.steps(i) ∧ l ≤ window_far_leaves(𝒲.offset) ∧ g ∈ nf_group(𝒲.host).carrier ⇒ " +
			"        &0 ≤ T.length(i, j, l, g) ∧ T.length(i, j, l, g) ≤ «bound»)) ∧ " +
			"(∀l:num. ∀g:permutation(complex). " +
			"    l ≤ window_far_leaves(𝒲.offset) ∧ g ∈ nf_group(𝒲.host).carrier ⇒ " +
			"    filler_before(T, 3, 0, l, g) = log(&P(2)) - window_mark_length(𝒲, 2, l, g))",
		Abbrev: Abbrev{
			{Name: "bound", Text: "calibration_span(G) + log(&2) + 𝒲.width"},
		},
	},
		"At a pair the fillers of the group i are nonnegative and add up to log P(i) − log P(i − 1) plus "+
			"the mark length of i − 1 less that of i, which is below the bound because the two logarithms "+
			"lie within log 2 above i + 1 and i spans and a mark length is 0 or b. A filler of positive "+
			"length is at least the logarithm of its step's prime, at least log 2, so a pair is touched by "+
			"at most bound/log 2 steps; every step touches a pair, and there are (M + 1)·[E:ℚ] pairs, the "+
			"group of E having [E:ℚ] elements. The three length identities telescope to the total."),
})}

var FillerMultiplierLength = fillerMultiplierLengthThm{family.Add(registry.ProofEntry{
	Name: "FillerMultiplierLength",
	Key:  "prop_1bc243ce11b04697",
	Reading: "On a leaf, the product A of the multipliers of the group i of a filler " +
		"partition is a positive integer whose logarithm falls short of the nominal value, " +
		"log P(i) − log P(i − 1) plus the mean over the labels of the mark length of i − 1 " +
		"less that of i, by at most the slack. Every embedding sees the same growth log A.",
	Deps: []registry.EntryLike{
		galois_primes.GaloisPrimeAction,
		number_field_places.ResidueDegree,
		number_field_places.IdealProductNorm,
		galois_primes.RelativeGaloisGroup,
		ideal_norm.PrincipalIdealIndexAbsNorm,
		ideal_norm.IdealNormMultiplicative,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀G:num. ∀P:(num → num). ∀F:set(num). ∀T:filler_table. ∀i l A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"filler_partition(𝒲, G, P, F, T)",
			"1 ≤ i",
			"i ≤ 2",
			"l ≤ window_far_leaves(𝒲.offset)",
			"Π_{j<T.steps(i)} T.multiplier(i, j, l) = complex_of_real(&A)",
		},
		Conclusion: "0 < A ∧ «nominal» - calibration_slack(G) ≤ log(&A) ∧ log(&A) ≤ «nominal»",
		Abbrev: Abbrev{
			{Name: "nominal", Text: "log(&P(i)) - " +
				"log(&P(i - 1)) + " +
				"(Σ_{g∈nf_group(𝒲.host).carrier} (window_mark_length(𝒲, i - 1, l, g) - window_mark_length(𝒲, i, l, g))) / " +
				"&nf_degree(𝒲.host)"},
		},
	},
		"A step's prime q splits completely, so the primes g⁻¹(v) over the labels g of the group "+
			"of E are distinct and of norm q, and the multiplier of the step on the leaf generates "+
			"the product of those at the labels it touches: its norm has absolute value q to the "+
			"number of touched labels. Norms multiply and the norm of the integer A is A^[E:ℚ], so "+
			"[E:ℚ]·log A is the sum over the labels of the logarithms of the primes of the steps "+
			"touching the pair. At each label that sum is at most the total length of the fillers "+
			"and at least that length less the slack, and the length identity evaluates the totals."),
})}

var BandPlacementExists = bandPlacementExistsThm{family.Add(registry.ProofEntry{
	Name: "BandPlacementExists",
	Key:  "prop_65648846f48be002",
	Reading: "For every large calibration integer, calibrated periods and a filler " +
		"partition have a placement with any prescribed gap Λ: G levels of G² candidates and " +
		"all their fillers, every phase realized and all bands disjoint modulo the auxiliary " +
		"period. The gap is chosen before any level is, and may exceed any threshold.",
	Deps: []registry.EntryLike{
		CalibratedPhaseHit,
		FillerPartitionCounts,
		galois_primes.RelativeGaloisGroup,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
		},
		Conclusion: "∃G₀:num. ∀G:num. ∀P:(num → num). ∀F:set(num). ∀T:filler_table. ∀Λ:real. " +
			"    G₀ ≤ G ∧ calibrated_periods(𝒲.host, G, F, P) ∧ filler_partition(𝒲, G, P, F, T) ⇒ " +
			"    ∃Y:band_positions. band_placement(𝒲, G, P, T, Λ, Y)",
	},
		"There are G³ candidate intervals of length x + b and, at each level, O(D) fillers of "+
			"length O(D), D the calibration span, the constants depending on the number of leaves "+
			"and the degree of E; with a margin of 1 around each band their total length is O(G³ "+
			"+ G·D²), below G⁶ for large G, so the bands receive disjoint arcs of the circle of "+
			"the auxiliary period. Place the bands one at a time in the prescribed order. Each "+
			"asks for at most four residues, its tiling offset or the candidate phase modulo the "+
			"completion periods and the left end of its arc modulo the auxiliary period, and the "+
			"calibrated phase hit supplies a translation beyond the previous band by Λ and by 1 "+
			"realizing them within a twentieth of the slack, which leaves the arcs a half apart."),
})}

var OldMarkerFrequencyGap = oldMarkerFrequencyGapThm{family.Add(registry.ProofEntry{
	Name: "OldMarkerFrequencyGap",
	Key:  "prop_1d42505705dbb2fb",
	Reading: "In a placement with gap Λ ≥ 0, every band that can be an old marker " +
		"while a candidate of the level a is current begins at least Λ above the end of " +
		"that candidate's interval: the fillers of the level a itself, and the fillers and " +
		"the candidate intervals of the levels before it. A prime that carries a frequency " +
		"of the candidate's interval into such a band is therefore at least exp(Λ).",
	Deps: []registry.EntryLike{
		galois_primes.RelativeGaloisGroup,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀P:(num → num). " +
			"∀F:set(num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀a k:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ Λ",
			"filler_partition(𝒲, G, P, F, T)",
			"band_placement(𝒲, G, P, T, Λ, Y)",
			"1 ≤ a",
			"a ≤ G",
			"1 ≤ k",
			"k ≤ G ^ 2",
		},
		Conclusion: "(∀a' i j l:num. ∀g:permutation(complex). " +
			"    1 ≤ a' ∧ " +
			"    a' ≤ a ∧ " +
			"    i ≤ 2 ∧ " +
			"    j < T.steps(i) ∧ " +
			"    l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"    g ∈ nf_group(𝒲.host).carrier ∧ " +
			"    &0 < T.length(i, j, l, g) ⇒ " +
			"    Y.candidate(a, k) + 𝒲.offset + 𝒲.width + Λ ≤ Y.segment(a', i, j, l, g)) ∧ " +
			"(∀a' k':num. " +
			"    1 ≤ a' ∧ a' < a ∧ 1 ≤ k' ∧ k' ≤ G ^ 2 ⇒ " +
			"    Y.candidate(a, k) + 𝒲.offset + 𝒲.width + Λ ≤ Y.candidate(a', k'))",
	},
		"The fillers of the level a lie above its candidates by the placement. The first "+
			"piece of the group 0 on the leaf 0 at the identity label is a filler of positive "+
			"length of the level a, above the candidate by Λ and below every candidate of an "+
			"earlier level by Λ, which gives the candidates of the earlier levels; their "+
			"fillers lie above their candidates again, and x + b + Λ is nonnegative."),
})}

var BlockPhaseScheduleExists = blockPhaseScheduleExistsThm{family.Add(registry.ProofEntry{
	Name: "BlockPhaseScheduleExists",
	Key:  "prop_ae6ce3186fa73ed7",
	Reading: "Given enough primes splitting completely in E and a supply of filler partitions " +
		"that are blocks, every large calibration integer has a schedule with a block table for each " +
		"admissible forbidden set and each gap Λ: calibrated periods, a filler partition whose " +
		"lengths on a leaf depend only on whether the label lies in the marked fibre of the leaf, and " +
		"a placement of its bands. The block table is the one the supply gives, and the placement is " +
		"of that table, so its positions can be moved by a leaf rotation. What carries it is that the " +
		"placement theorem places every filler partition, with a threshold chosen before the table. " +
		"The threshold is the largest of three that depend on the window and the truncation alone.",
	Deps: []registry.EntryLike{
		CalibratedPeriodsExist,
		BandPlacementExists,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
			"𝒲.width < 𝒲.offset",
			"split_prime_supply(𝒲.host)",
			"block_filler_partition_supply(𝒲, k)",
		},
		Conclusion: "∃G₀:num. ∀G:num. ∀F:set(num). ∀Λ:real. " +
			"    G₀ ≤ G ∧ calibration_forbidden(k, G, F) ⇒ " +
			"    ∃P:(num → num). ∃T:filler_table. ∃Y:band_positions. " +
			"        calibrated_periods(𝒲.host, G, F, P) ∧ " +
			"        filler_partition(𝒲, G, P, F, T) ∧ " +
			"        filler_block(𝒲, T) ∧ " +
			"        band_placement(𝒲, G, P, T, Λ, Y)",
	},
		"Beyond the three thresholds, the split primes give calibrated periods outside the "+
			"forbidden set, the supply gives at those periods a filler partition that is a "+
			"block, and the placement theorem places the bands of that partition with the gap Λ."),
})}

var BandPlacementRotation = bandPlacementRotationThm{family.Add(registry.ProofEntry{
	Name: "BandPlacementRotation",
	Key:  "prop_b1ab72e2c7187b38",
	Reading: "If Y places the bands of a filler table that is a block and ρ is a leaf rotation, the " +
		"positions with the labels moved by ρ are a placement of the same table, with the same periods " +
		"and the same gap, and they occupy the same set of bands: a rotation changes which label a " +
		"filler band carries and nothing else. The table need not be a filler partition, and nothing is " +
		"asked of the fields or of the sign of the width. Of the rotation the statement uses that on " +
		"each leaf it maps the group of the host one-to-one onto itself and fixes the marked fibre, and " +
		"of the marks that a label and its image carry the same mark profile on the leaf.",
	Deps: []registry.EntryLike{
		double_window.WindowLeafClassDef,
		double_window.WindowLeafLabelsDef,
		double_window.WindowMarkDef,
		double_window.WindowBandDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀P:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀ρ:(num → permutation(complex) → permutation(complex)).",
		Hypotheses: []string{
			"band_placement(𝒲, G, P, T, Λ, Y)",
			"filler_block(𝒲, T)",
			"leaf_rotation(𝒲, ρ)",
		},
		Conclusion: "band_placement(𝒲, G, P, T, Λ, rotated_positions(ρ, Y)) ∧ " +
			"placed_bands(𝒲, G, T, rotated_positions(ρ, Y)) = placed_bands(𝒲, G, T, Y)",
	},
		"On a leaf ρ maps the group of the host one-to-one onto itself and fixes the marked fibre, "+
			"so it maps the complement of the fibre onto itself: a label and its image are both in the "+
			"fibre or both outside. The table being a block, the filler of a step has one length at "+
			"the two, hence one total length before the step; and the mark of a symbol on the leaf is "+
			"one profile at the two, a mark being zero or the indicator of a band at the labels of the "+
			"fibre, so the tiling offsets agree. Every clause of the placement at a label is therefore "+
			"the clause of Y at its image: the order against the candidates and between the steps, and "+
			"the phases. Two labels of one step on one leaf have distinct images, which keeps them "+
			"apart. The band of a label in the rotated positions is the band of its image in Y and "+
			"every label is an image, so the two sets of bands are equal, and with them the clause on "+
			"the bands modulo the auxiliary period. The candidates are those of Y."),
})}

var LeafRotationOrbit = leafRotationOrbitThm{family.Add(registry.ProofEntry{
	Name: "LeafRotationOrbit",
	Key:  "prop_c207ed41c85f6700",
	Reading: "For Galois number fields K ⊆ E with m = [K:ℚ] > 1 and c in the group of K there are " +
		"m − 1 leaf rotations R(0), …, R(m − 2) under which the position of every label σ outside the " +
		"marked fibre of a leaf receives a label of each of the m − 1 other fibres, in one copy each. " +
		"It is stated as a sum: over the copies i, a function of the restriction to K of the label g " +
		"with R(i, l, g) = σ, the one label whose filler rotated_positions(R(i), Y) puts where Y has " +
		"that of σ, adds up to the sum of the function over the group of K without the marked element " +
		"of the leaf, window_leaf_class. At m = 2 there is one copy; without c in the group of K the " +
		"far leaves have no marked fibre and the count of the copies fails: at the constant function " +
		"1 the left side is m − 1 and the right side m. The hypothesis 1 < m is not needed for the " +
		"truth, both sums being empty at m = 1, and at m = 2 the one rotation can be the identity.",
	Deps: []registry.EntryLike{
		double_window.WindowLeafClassDef,
		double_window.WindowLeafLabelsDef,
		galois_window.GaloisTowerRestriction,
		galois_primes.RelativeGaloisGroup,
		cardinality.CardEqBijection,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois_tower(𝒲.base, 𝒲.host)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
		},
		Conclusion: "∃R:(num → num → permutation(complex) → permutation(complex)). " +
			"    (∀i:num. i < nf_degree(𝒲.base) - 1 ⇒ leaf_rotation(𝒲, R(i))) ∧ " +
			"    (∀l:num. ∀σ:permutation(complex). ∀w:(permutation(complex) → real). " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"        σ ∉ window_leaf_labels(𝒲, l) ⇒ " +
			"        Σ_{i<nf_degree(𝒲.base) - 1} Σ_{g∈{g:permutation(complex) | g ∈ nf_group(𝒲.host).carrier ∧ R(i, l, g) = σ}} w(permutation_restrict(𝒲.base.carrier, g)) = " +
			"        Σ_{d∈nf_group(𝒲.base).carrier ∖ {window_leaf_class(𝒲, l)}} w(d))",
	},
		"On a leaf with the marked element a, arrange the m − 1 other elements of the group of K "+
			"in a cycle. The fibres of the restriction to K all have [E : K] elements; choose a "+
			"bijection from the fibre of each element of the cycle onto the fibre of the next, and let "+
			"ρ be their union, extended by the identity on the marked fibre and outside the group of "+
			"E. Then ρ maps the group of E one-to-one onto itself and fixes the marked fibre, and so "+
			"does each of its powers. Let R(i) be the i-th power, of the ρ for the identity on the "+
			"leaf 0 and of the ρ for c on the other leaves. For a label σ over the element d of the "+
			"cycle, the label that the i-th power carries to σ lies over the element i steps before d, "+
			"and as i runs through 0, …, m − 2 these are the m − 1 elements of the cycle, each once."),
})}
