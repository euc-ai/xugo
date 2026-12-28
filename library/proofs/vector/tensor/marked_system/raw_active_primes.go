package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RawActivePrimes — only finitely many prime ideals carry digits, and
// δ has order one at each of them. They lie over the auxiliary prime
// and the fixed primes, each of which has a finite fibre.
var RawActivePrimes = rawActivePrimesThm{family.Add(registry.ProofEntry{
	Name: "RawActivePrimes",
	Key:  "prop_7c82c9b03b401365",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀p d a₁ a₂ n:num. ∀δ:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
		},
		Conclusion: "finite(«S») ∧ (∀P:set(complex). P ∈ «S» ⇒ nf_order(E, P, δ) = 1)",
		Abbrev: Abbrev{
			{Name: "H", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "S", Text: "{P:set(complex) | nf_prime(E, P) ∧ 0 < raw_digits(E, G, p, d, «H», P)}"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G *Expr[Nat],
			F *Expr[Set[Nat]],
			p, d, a1, a2, n *Expr[Nat],
			δ *Expr[Complex],
			host, frame Fact,
		) {
			data := a.Unfolded(frame, DigitFrameDef)
			indices := a.Have(
				"Adding the auxiliary prime leaves a finite index set",
				"finite(insert(p, F))",
				By(data, finite_set.FiniteInsert.At(p, F)))
			auxiliary := a.Have(
				"The splitting condition makes p prime",
				"nat_prime(p)",
				By(data, number_field_places.NfSplitDef.At(E, p), number_field_places.NfUnramifiedDef.At(E, p)))
			primes := a.Have(
				"Every index is a rational prime",
				"∀q:num. q ∈ insert(p, F) ⇒ nat_prime(q)",
				By(auxiliary, data, set_basic.ForallInInsert.At(a.TermAs[Set[Nat]]("nat_prime"), p, F)))
			fibres := a.Have(
				"Only finitely many prime ideals lie above each index",
				"∀q:num. q ∈ insert(p, F) ⇒ finite(nf_above(E, q))",
				By(primes, host, At(number_field_places.PrimeDegreeSum, E)))
			above := a.TermAs[Fun[Nat, Set[Set[Complex]]]]("nf_above(E)")
			sources := a.TermAs[Set[Nat]]("insert(p, F)")
			finite := a.Have(
				"The union of the fibres is finite",
				"finite(⋃image(nf_above(E), insert(p, F)))",
				By(
					indices,
					fibres,
					finite_set.FiniteImage.At(above, sources),
					set_image.ForallInImage.At(above, sources,
						a.TermAs[Set[Set[Set[Complex]]]]("λt:set(set(complex)). finite(t)")),
					finite_set.FiniteUnions.At(a.TermAs[Set[Set[Set[Complex]]]]("image(nf_above(E), insert(p, F))"))))
			support := a.Have(
				"Every active prime contains p or a member of the fixed set",
				Statement{
					Binders:    "∀P:set(complex).",
					Hypotheses: []string{"P ∈ «S»"},
					Conclusion: "nf_prime(E, P) ∧ " +
						"(complex_of_real(&p) ∈ P ∨ (∃q:num. q ∈ F ∧ complex_of_real(&q) ∈ P))",
				},
				BySets(host, At(RawDigitsSupport, E, x, G, F, p, d, a1, a2, n)))
			order := a.Have(
				"The frame gives δ order one at all these primes",
				"∀P:set(complex). P ∈ «S» ⇒ nf_order(E, P, δ) = 1",
				By(support, data))
			covered := a.Have(
				"Thus the fibres cover the active primes",
				"«S» ⊆ ⋃image(nf_above(E), insert(p, F))",
				Simp(Fwd(number_field_places.NfAboveDef), Fwd(set_image.UnionsImage)),
				BySets(support))
			a.Show(
				"The active primes form a finite set with the required orders",
				By(
					covered,
					finite,
					order,
					finite_set.FiniteSubset.At(a.TermAs[Set[Set[Complex]]]("«S»"),
						a.TermAs[Set[Set[Complex]]]("⋃image(nf_above(E), insert(p, F))"))))
		}),
})}

// DigitFramePrime — one prime above p suffices for a separating
// truncation, regardless of the precision needed for the other primes.
var DigitFramePrime = digitFramePrimeThm{family.Add(registry.ProofEntry{
	Name: "DigitFramePrime",
	Key:  "prop_7103c84e4cb63ee6",
	Build: family.Theorem(Statement{
		Binders:    "∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀p d a₁ a₂:num. ∀δ:complex.",
		Hypotheses: []string{"nf_host(E)", "digit_frame(E, x, G, F, p, d, a₁, a₂, δ)"},
		Conclusion: "calibration_batch(G) ≠ 0 ∧ " +
			"δ ≠ &0 ∧ " +
			"(∃P:set(complex). nf_prime(E, P) ∧ complex_of_real(&p) ∈ P ∧ nf_order(E, P, δ) = 1)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G *Expr[Nat],
		F *Expr[Set[Nat]],
		p, d, a1, a2 *Expr[Nat],
		δ *Expr[Complex],
		host, frame Fact,
	) {
		data := a.Unfolded(frame, DigitFrameDef)
		positive := a.Have(
			"The frame reserves a positive block of auxiliary digits",
			"0 < d ∧ 4 * nf_degree(E) * d ≤ calibration_batch(G)",
			By(data))
		width := a.Have(
			"The batch has room for this block",
			"calibration_batch(G) ≠ 0",
			ByArith(
				positive,
				host,
				number_field_places.DegreePositive.At(E),
				nat_order.MulPositive.At(a.TermAs[Nat]("4 * nf_degree(E)"), d)))
		prime := a.Have(
			"The splitting condition makes p prime",
			"nat_prime(p)",
			By(data, number_field_places.NfSplitDef.At(E, p), number_field_places.NfUnramifiedDef.At(E, p)))
		_, above := a.ObtainAs[Set[Complex]](
			"Choose a prime of the host above p",
			"∃P:set(complex). P ∈ nf_above(E, p)",
			BySets(host, prime, number_field_places.PrimesAboveNonempty.At(E, p)))
		fibre := a.Have(
			"This prime contains the auxiliary rational prime",
			"nf_prime(E, P) ∧ complex_of_real(&p) ∈ P",
			BySets(above, number_field_places.NfAboveDef.At(E, p)))
		order := a.Have(
			"The shift has order one at the chosen prime",
			"nf_order(E, P, δ) = 1",
			By(data, fibre))
		a.Show(
			"Use the nonzero shift and the chosen prime",
			By(width, data, fibre, order))
	}),
})}
