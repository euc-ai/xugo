// cards.go — the density of the primes on bands of a fixed ratio, read off
// ψ(n) ~ n: the weight log(p)/p summed over the primes of a band (A, B] is
// log(B/A) up to a small multiple of 2 + log(B/A).

package prime_asymptotics

import (
	"github.com/euc-ai/xugo/library/proofs/complex/prime_tauberian"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/registry"
)

var PrimeBands = primeBandsThm{family.Add(registry.ProofEntry{
	Name: "PrimeBands",
	Key:  "prop_fc6199ed901c89e3",
	Reading: "The primes have the density 1 on bands: for every δ > 0, past some point the " +
		"sum of log(p)/p over the primes p of a band (A, B] differs from log(B/A) by at most " +
		"δ·(2 + log(B/A)), uniformly in the band's length. The weight is the constant 1, read " +
		"at the primes alone, and the proper prime powers are not in the sum. Its content is " +
		"that the sum θ(x) of log p over the primes p ≤ x has θ(x)/x → 1 along the real x: the " +
		"prime number theorem, passed from ψ to θ and from the natural numbers to the reals. " +
		"The threshold is positive, so a band has B/A > 1 and holds finitely many primes.",
	Deps: []registry.EntryLike{
		PsiAsymptotic,
		prime_distribution.MangoldtPrimePowersConverge,
		prime_distribution.MangoldtPrimePower,
		prime_distribution.MangoldtNonneg,
		real_archimedean.NaturalFloor,
		real_archimedean.ExistsNumStrictlyAbove,
		prime_tauberian.TauberianBandDensity,
	},
	Build: family.Card(
		"prime_band_density(λp:num. &1, &1)",
		"Let θ(x) be the sum of log p over the primes p ≤ x, the Tauberian sum of the constant "+
			"weight 1, and ψ(n) the sum of the von Mangoldt function up to n. At a natural number n the "+
			"difference ψ(n) − θ(n) is the sum of the von Mangoldt function over the proper prime "+
			"powers up to n, which is not negative. The series of Λ(m)/m over the proper prime powers "+
			"converges, so for ε > 0 its tail beyond some N is below ε, and the difference is at most "+
			"the sum up to N, a constant, plus ε·n. With ψ(n)/n → 1 this gives θ(n)/n → 1 along the "+
			"natural numbers, and along the reals as well, θ(x) being θ at the integer part of x, which "+
			"is within 1 of x. A prime weight with a Tauberian density has the same density on bands."),
})}
