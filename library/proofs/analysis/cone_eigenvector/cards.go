package cone_eigenvector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/registry"
)

var CommutingConeEigenvector = commutingConeEigenvectorThm{family.Add(registry.ProofEntry{
	Name: "CommutingConeEigenvector",
	Key:  "prop_8b08824a829a7f2a",
	Reading: "On a closed cone of nonnegative functions with compact normalized slice and " +
		"commuting positive continuous translations, a common normalized eigenvector retains " +
		"every positive target power threshold attained infinitely often by the given input.",
	Deps: []registry.EntryLike{
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀op:(A → A → A). ∀u x:A. ∀C:set(A → real). ∀p:(A → real).",
		Hypotheses: []string{
			"comm_monoid_on(M, op, u)",
			"x ∈ M",
			"p ∈ C",
			"(λa:A. real_of_num(0)) ∈ C",
			"p(u) = &1",
			"closed_in(indexed_product_topology(𝕌, λx:A. real_of_num(0), λx:A. real_topology), C)",
			"∀a:A. ∃k:real. ∀f:(A → real). f ∈ C ⇒ &0 ≤ f(a) ∧ f(a) ≤ k * f(u) ∧ (a ∉ M ⇒ f(a) = &0)",
			"∀a:A. ∀f:(A → real). a ∈ M ∧ f ∈ C ⇒ (λy:A. COND(y ∈ M, f(op(a, y)), &0)) ∈ C",
			"∀f g:(A → real). ∀t:real. f ∈ C ∧ g ∈ C ∧ &0 ≤ t ⇒ (λa:A. t * f(a) + g(a)) ∈ C",
		},
		Conclusion: "∃q:(A → real). " +
			"    q ∈ C ∧ " +
			"    q(u) = &1 ∧ " +
			"    (∀a b:A. a ∈ M ∧ b ∈ M ⇒ q(op(a, b)) = q(a) * q(b)) ∧ " +
			"    (∀r:real. &0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(monoid_pow(op, u, x, n))) ⇒ r ≤ q(x))",
	},
		"P18 · §4 · Schanuel/ThermalPrice/Eigenvector. Impose the target lower bound first. For "+
			"each translation T and b > 0 enforce either Tq ≥ bq everywhere or Tq ≤ bq everywhere. "+
			"Normalize partial sums of (T/b)ⁱq. Unbounded normalizers give the first inequality by a "+
			"cluster limit, bounded ones give the second by summing the series. Commutation preserves "+
			"earlier choices. Intersect the closed conditions and read eigenvalues at the unit."),
})}
