package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPrimeScales — the active primes form a finite set. At each one,
// the positive digit count controls the batch size after scaling by
// eight times the field degree and admits the full dyadic subdivision.
var RawPrimeScales = rawPrimeScalesThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeScales",
	Key:  "prop_30f6f977ba0c3323",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G p d H:num. " +
			"∀δ:complex. " +
			"∀F:set(num). " +
			"∀a₁ a₂ n:num. " +
			"∀S:set(set(complex)).",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"H = raw_modulus(x, F, p, a₁, a₂, n)",
			"S = {P:set(complex) | nf_prime(E, P) ∧ 0 < «m»(P)}",
		},
		Abbrev: Abbrev{{Name: "m", Text: "raw_digits(E, G, p, d, H)"}},
		Conclusion: "finite(S) ∧ " +
			"&1 ≤ &8 * &nf_degree(E) ∧ " +
			"(∀P:set(complex). P ∈ S ⇒ 0 < «m»(P) ∧ &calibration_batch(G) ≤ &8 * &nf_degree(E) * &«m»(P)) ∧ " +
			"(∀P:set(complex). P ∈ S ⇒ 2 ^ (window_tree_depth(x) + 1) ∣ «m»(P))",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G, p, d, H *Expr[Nat],
			δ *Expr[Complex],
			F *Expr[Set[Nat]],
			a1, a2, n *Expr[Nat],
			S *Expr[Set[Set[Complex]]],
			host, frame, modulus, support Fact,
		) {
			scale := a.Have(
				"A positive field degree gives a scale of at least one",
				"&1 ≤ &8 * &nf_degree(E)",
				ByArith(host, number_field_places.DegreePositive.At(E)))
			counts := a.Have(
				"Each active prime meets the batch bound and the dyadic divisibility condition",
				Statement{
					Binders:    "∀P:set(complex).",
					Hypotheses: []string{"P ∈ S"},
					Conclusion: "0 < «m»(P) ∧ " +
						"&calibration_batch(G) ≤ &8 * &nf_degree(E) * &«m»(P) ∧ " +
						"2 ^ (window_tree_depth(x) + 1) ∣ «m»(P)",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					inside := b.Assume()
					active := b.Have(
						"Membership gives primality and a positive digit count",
						"nf_prime(E, P) ∧ 0 < «m»(P)",
						BySets(support, inside))
					bound := b.Have(
						"The digit count is a multiple of twice the far leaf count and covers the scaled batch",
						"2 * window_far_leaves(x) ∣ «m»(P) ∧ calibration_batch(G) ≤ 8 * nf_degree(E) * «m»(P)",
						By(host, frame, modulus, active, RawDigitsDivisible.At(E, x, G, F, p, d, a1, a2, n, δ, P)))
					b.Show(
						"Embed the bound in the reals and count the extra factor of two as one more level",
						ByArith(active, bound, double_window.WindowFarLeavesDef.At(x)))
				}))
			finite := a.Have(
				"Only finitely many primes carry digits",
				"finite(S)",
				support.Rw(),
				modulus.Rw(),
				By(host, frame, RawActivePrimes.At(E, x, G, F, p, d, a1, a2, n, δ)))
			a.Show(
				"The same scale works throughout the finite support",
				By(finite, scale, counts))
		}),
})}
