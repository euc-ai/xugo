package formal_dwork

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/registry"
)

var ArtinHasseIntegral = artinHasseIntegralThm{family.Add(registry.ProofEntry{
	Name: "ArtinHasseIntegral",
	Key:  "prop_35380789dc92f073",
	Reading: "A rational series F with constant term one is p-integral exactly when F(T)ᵖ/F(Tᵖ) " +
		"belongs to 1+pTℤ₍ₚ₎[[T]]. In particular the Artin–Hasse exponential is p-integral.",
	Deps: []registry.EntryLike{
		formal_series.FormalExpCoefficients,
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀F:(num → real).",
		Hypotheses: []string{
			"nat_prime(p)",
			"F(0) = &1",
			"∀i:num. rational(F(i))",
		},
		Conclusion: "((∀i:num. dwork_integral(p, F(i))) ⇔ " +
			"    ∃G:(num → real). " +
			"        G(0) = &1 ∧ " +
			"        (∀i:num. 0 < i ⇒ dwork_integral(p, G(i) / &p)) ∧ " +
			"        monoid_pow(polynomial_mul(real_add, real_of_num(0), real_mul), " +
			"            basis_vector(real_of_num(0), real_of_num(1), 0), " +
			"            F, " +
			"            p) = " +
			"        polynomial_mul(real_add, " +
			"            real_of_num(0), " +
			"            real_mul, " +
			"            series_substitute(real_ring, F, p), " +
			"            G)) ∧ " +
			"(∀i:num. dwork_integral(p, artin_hasse(p, i)))",
	},
		"U17 · §9 · Pressure/Tag/ArtinHasse. Prove the Dieudonné–Dwork criterion by induction "+
			"on coefficient degree. For the Artin–Hasse exponential the quotient is exp(pT). Apply "+
			"vₚ(n!)≤n−1 at positive degree and justify the identities by coefficientwise truncation."),
})}
