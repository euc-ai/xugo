// split_phase_cover.go — the simultaneous approximation of phases on the
// circles of finitely many completely split primes, within one length.

package phase_schedule

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_euler"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

var SplitPhaseCover = splitPhaseCoverThm{family.Add(registry.ProofEntry{
	Name: "SplitPhaseCover",
	Key:  "prop_7b857abd8cc1f21a",
	Reading: "For a Galois number field E, a number n of circles, a precision a > 0 and a finite " +
		"set S of natural numbers there are n numbers outside S that split completely in E, hence " +
		"primes, and a length L such that every interval [T, T + L] holds, for every choice of n " +
		"targets, a point within a of the i-th target modulo log P(i) for every i at once. Putting the " +
		"numbers up to a bound into S takes the primes beyond the bound. The length is chosen after " +
		"the primes and serves every T and every targets. No rational independence of the reciprocals " +
		"of the logarithms is asked or claimed. With n = 0 any L ≥ 0 serves. It holds without " +
		"independence because the primes are chosen one after another, each with its logarithm close " +
		"to a small step plus a number that is nearly a period of every circle chosen before it.",
	Deps: []registry.EntryLike{
		dedekind_euler.SplitPrimeIntervals,
		real_sequences.BolzanoWeierstrass,
		real_archimedean.NaturalFloor,
		real_exp_log.LogLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀n:num. ∀a:real. ∀S:set(num).",
		Hypotheses: []string{
			"nf_galois(E)",
			"&0 < a",
			"finite(S)",
		},
		Conclusion: "∃P:(num → num). ∃L:real. " +
			"    (∀i:num. i < n ⇒ nf_split(E, P(i)) ∧ P(i) ∉ S) ∧ " +
			"    (∀T:real. ∀y:(num → real). ∃v:real. " +
			"        T ≤ v ∧ " +
			"        v ≤ T + L ∧ " +
			"        (∀i:num. i < n ⇒ ∃m:int. |v - y(i) - real_of_int(m) * log(&P(i))| < a))",
	},
		"Induct on n; one circle is served by a translation by a multiple of its period, within one "+
			"period. Let n − 1 primes serve the precision a/3 within the length L₀, and put s = a/3 and "+
			"J the least integer above L₀/s. The multiples of one positive number have, on the product "+
			"of the old circles, two terms as far apart and as close as one likes, a bounded sequence "+
			"having a convergent subsequence, so some arbitrarily large T₀ is within s/(2J) of zero on "+
			"every old circle. The primes that split completely in E meet every interval of a fixed "+
			"ratio from some point on, so one of them outside S has its logarithm b within s/(2J) of T₀ "+
			"+ s, and b is then within s/J of the step s on every old circle. For given targets take u "+
			"in [0, b) on the new target, let w in [0, L₀] serve the old targets less u, and put v = u "+
			"+ k·b with k the integer part of w/s: the new circle is hit exactly and each old one "+
			"within a/3 + s + s = a. The length (J + 1)·b serves, and a general T shifts the targets."),
})}
