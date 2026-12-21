package short_row

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

var ShortRowPoleValue = shortRowPoleValueThm{family.Add(registry.ProofEntry{
	Name: "ShortRowPoleValue",
	Key:  "prop_e55e7209bc0c6671",
	Reading: "At a prime P above a prime p unramified in a Galois field E, with Frobenius element " +
		"φ, the pole a band with lower end z allows a row of the label σ is read off the restriction " +
		"of φ⁻¹σ to K. It is 1 if that restriction is the identity and p is at most z and above exp(δ " +
		"− b)·z, plus the number of far leaves if it is c and p·exp(x) lies in that same range.",
	Deps: []registry.EntryLike{
		valuation_tilt.UnramifiedFrobenius,
		number_field_lattice.BelowPrime,
		real_exp_log.ExpLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀σ:permutation(complex). " +
			"∀δ:real. " +
			"∀n p:num. " +
			"∀P:set(complex). " +
			"∀φ:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"nf_unramified(𝒲.host, p)",
			"P ∈ nf_above(𝒲.host, p)",
			"φ ∈ nf_group(𝒲.host).carrier",
			"∀a:complex. " +
				"    a ∈ nf_integers(𝒲.host).carrier ⇒ " +
				"    permutation_map(φ, a) - monoid_pow(complex_mul, &1, a, p) ∈ P",
			"&0 ≤ δ",
		},
		Conclusion: "short_row_pole(𝒲, σ, δ, n, P) = " +
			"COND(permutation_restrict(𝒲.base.carrier, permutation_inverse(φ) * σ) = permutation_identity ∧ " +
			"    exp(&(n + 1) * δ - 𝒲.width) < &p ∧ " +
			"    &p ≤ exp(&n * δ), " +
			"    1, " +
			"    0) + " +
			"window_far_leaves(𝒲.offset) * " +
			"COND(permutation_restrict(𝒲.base.carrier, permutation_inverse(φ) * σ) = 𝒲.frobenius ∧ " +
			"    exp(&(n + 1) * δ - 𝒲.offset - 𝒲.width) < &p ∧ " +
			"    &p ≤ exp(&n * δ - 𝒲.offset), " +
			"    1, " +
			"    0)",
	},
		"The prime below P is p, and φ is the one element of the group that satisfies the congruence, "+
			"so the sum is the interval order at the label φ⁻¹σ of the interval from exp(n·δ)/p to exp((n "+
			"+ 1)·δ)/p, which is not empty. A band holds that interval exactly when it holds its two ends: "+
			"the label restricts to the element of the band, the lower end is at least the lower end of "+
			"the band and the upper end is below its upper end. Multiply the two inequalities through by p."),
})}

var ShortRowPoleBounds = shortRowPoleBoundsThm{family.Add(registry.ProofEntry{
	Name: "ShortRowPoleBounds",
	Key:  "prop_6dbbfe8d76d940a",
	Reading: "When the width is at most the height, the pole a band allows at a prime of a Galois " +
		"field E is at most the number of far leaves. Where it is not zero, the rational prime below " +
		"is unramified in E, at most the lower end of the band and above that end over exp(x + b).",
	Deps: []registry.EntryLike{
		ShortRowPoleValue,
		valuation_tilt.UnramifiedFrobenius,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀σ:permutation(complex). ∀δ:real. ∀n:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"nf_prime(𝒲.host, P)",
			"&0 ≤ δ",
			"𝒲.width ≤ 𝒲.offset",
		},
		Conclusion: "short_row_pole(𝒲, σ, δ, n, P) ≤ window_far_leaves(𝒲.offset) ∧ " +
			"(short_row_pole(𝒲, σ, δ, n, P) ≠ 0 ⇒ " +
			"    nf_unramified(𝒲.host, nf_below(𝒲.host, P)) ∧ " +
			"    exp(&n * δ - 𝒲.offset - 𝒲.width) < &nf_below(𝒲.host, P) ∧ " +
			"    &nf_below(𝒲.host, P) ≤ exp(&n * δ))",
	},
		"Above a ramified prime the pole is zero. Above an unramified prime p take the Frobenius "+
			"element of P and the closed form of the pole. Its two conditions exclude each other: the first "+
			"needs p above exp((n + 1)·δ − b), the second p at most exp(n·δ − x), and b ≤ x with δ ≥ 0 "+
			"leaves no such p. So the pole is 0, 1 or the number of far leaves, which is at least 1. Either "+
			"condition forces δ < b, hence 0 < b ≤ x, and then both ranges of p lie in the one stated."),
})}

var ShortRowBandsCoverCircle = shortRowBandsCoverCircleThm{family.Add(registry.ProofEntry{
	Name: "ShortRowBandsCoverCircle",
	Key:  "prop_1a91ed2fe996fde7",
	Reading: "Under the supply of short rows, for every tolerance and every sufficiently small band " +
		"ratio exp δ, every sufficiently large number P has a run of consecutive bands, the first being " +
		"the first band that starts at or above P, each with a short row at every label, and as soon as " +
		"the run has at least log P/δ bands they cover the circle of logarithmic frequency modulo log P.",
	Deps: []registry.EntryLike{
		real_archimedean.Archimedean,
		real_archimedean.NaturalFloor,
		real_exp_log.ExpLog,
		real_exp_log.ExpLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀η:real.",
		Hypotheses: []string{
			"short_row_supply(𝒲)",
			"&0 < η",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ δ < δ₀ ⇒ " +
			"        ∃P₀:real. ∀P N:num. " +
			"            P₀ ≤ &P ∧ log(&P) ≤ &N * δ ⇒ " +
			"            ∃n:num. " +
			"                &P ≤ exp(&n * δ) ∧ " +
			"                exp(&n * δ) < exp(δ) * &P ∧ " +
			"                (∀j:num. ∀σ:permutation(complex). " +
			"                    j < N ∧ σ ∈ nf_group(𝒲.host).carrier ⇒ " +
			"                    ∃χ:complex. short_row(𝒲, σ, η, δ, n + j, χ)) ∧ " +
			"                (∀t:real. ∃j:num. ∃m:int. " +
			"                    j < N ∧ " +
			"                    &(n + j) * δ ≤ t + real_of_int(m) * log(&P) ∧ " +
			"                    t + real_of_int(m) * log(&P) ≤ &(n + j + 1) * δ))",
	},
		"Take δ₀ from the supply at η and, for δ below it, the index n₀ from which every band has "+
			"its rows; let P₀ be the larger of 2 and exp(n₀·δ). For P ≥ P₀ let n be the least index with "+
			"P ≤ exp(n·δ): it is positive, so exp(n·δ) < exp(δ)·P, and it is at least n₀. The N bands "+
			"from n on fill the logarithmic interval from n·δ to (n + N)·δ, of length at least log P > "+
			"0, so every real t has a translate by a multiple of log P in it, and that translate lies in "+
			"the band of index n + j for the integer part j of its distance from n·δ over δ."),
})}
