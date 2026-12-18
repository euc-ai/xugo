package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// Places — a number field of degree d in ℂ has d embeddings; above each
// rational prime there are finitely many primes, with Σ e·f = d; one constant
// bounds the coordinates in an integral basis by the embeddings and back, and
// counts the embedding box; and each nonzero prime lies above a rational prime
// p, with positive e and f, norm p^f and a discrete order. Each part is a
// theorem of the chapter: EmbeddingCount, PrimeDegreeSum, CoordinateBox and
// FinitePlaceData.
var Places = placesThm{family.Add(registry.ProofEntry{
	Name: "Places",
	Key:  "prop_73dc03bc2482955",
	Reading: "A degree-d number field has d embeddings and Σ ef = d above each prime. Finite places " +
		"have norm p^f and discrete order. An integral basis gives two-sided coordinate bounds and at " +
		"most (2n+1)^d elements in the embedding box when Cr < n+1.", Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "finite(nf_embeddings(K)) ∧ " +
			"card(nf_embeddings(K)) = nf_degree(K) ∧ " +
			"(∀p:num. " +
			"    nat_prime(p) ⇒ " +
			"    finite(nf_above(K, p)) ∧ " +
			"    nat_sum(nf_above(K, p), λP:set(complex). nf_e(K, P) * nf_f(K, P)) = nf_degree(K)) ∧ " +
			"(∃C:real. " +
			"    &1 ≤ C ∧ " +
			"    (∀r:real. " +
			"        &0 ≤ r ⇒ " +
			"        finite(nf_box(K, r)) ∧ " +
			"        (∀n:num. C * r < &suc(n) ⇒ card(nf_box(K, r)) ≤ (2 * n + 1) ^ nf_degree(K)) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_box(K, r) ⇒ ∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ C * r) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ∧ " +
			"            (∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ r) ⇒ " +
			"            x ∈ nf_box(K, C * r)))) ∧ " +
			"(∀P:set(complex). " +
			"    nf_prime(K, P) ⇒ " +
			"    nat_prime(nf_below(K, P)) ∧ " +
			"    P ∈ nf_above(K, nf_below(K, P)) ∧ " +
			"    0 < nf_e(K, P) ∧ " +
			"    0 < nf_f(K, P) ∧ " +
			"    number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P) ∧ " +
			"    valuation_order(field_ring(K), nf_order(K, P)))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], b *Arrow[Nat, Complex], host, basis Fact) {
		a.Show(
			"the embedding count, the degree sum above each prime, the "+
				"coordinate box and the finite places, each a theorem of the chapter",
			By(
				host,
				basis,
				EmbeddingCount.At(K),
				At(PrimeDegreeSum, K),
				CoordinateBox.At(K, b),
				At(FinitePlaceData, K)))
	}),
})}
