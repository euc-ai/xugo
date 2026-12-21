package tensor_tag

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_dwork"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/registry"
)

var DworkEstimate = dworkEstimateThm{family.Add(registry.ProofEntry{
	Name: "DworkEstimate",
	Key:  "prop_cb6b174740b74e1",
	Reading: "The degree j coefficient of exp(u(Z − Zᵖ)) " +
		"has p-adic valuation at least j(p−1)/p² for uᵖ⁻¹ = −p.",
	Deps: []registry.EntryLike{
		formal_dwork.ArtinHasseIntegral,
		relative_primes.ProductFormula,
		finite_field.FrobeniusRingHomomorphism,
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀u:complex.",
		Hypotheses: []string{
			"tag_place(K, v, p, u)",
		},
		Conclusion: "tag_slope(K, " +
			"    v, " +
			"    p, " +
			"    0, " +
			"    tag_phase({0}, " +
			"        u, " +
			"        λa:(num → num). " +
			"            complex_of_real(COND(a = monomial_var(0), &1, &0) - " +
			"                COND(a ∈ monomials({0}) ∧ a(0) = p, &1, &0))))",
	},
		"Factor out the Artin–Hasse exponential at uZ. In each remaining "+
			"exponential indexed by r ≥ 2 bound the factorial valuation by k/(p−1) "+
			"at degree kpʳ. Only finitely many factors affect a given coefficient."),
})}
