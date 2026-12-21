package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/complex/gamma_factors"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/euclidean_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var ZetaUnfold = zetaUnfoldThm{family.Add(registry.ProofEntry{
	Name: "ZetaUnfold",
	Key:  "prop_611406ea4223d90f",
	Reading: "For Re s > 1 the theta Mellin integral over ideal classes and any unit fundamental " +
		"domain equals the ideal Dirichlet series times its discriminant and archimedean factors.",
	Deps: []registry.EntryLike{
		unit_theorem.UnitLattice,
		gamma_factors.GammaFactors,
		IdealTheta,
		holomorphic_integral.HolomorphicIntegral,
		class_number.ClassNumberFinite,
		unit_theorem.UnitStripOrbitRepresentative,
		euclidean_integral.TranslatedFundamentalDomainIntegral,
		euclidean_integral.PeriodicMeasurableFromDomain,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀s:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"&1 < re(s)",
		},
		Conclusion: "dirichlet_sums(λn:num. complex_of_real(&card(nf_ideals(K, n))), " +
			"    s, " +
			"    nf_dirichlet(K, s)) ∧ " +
			"(∃T:set(prod(set(complex), complex)). " +
			"    (∀z:prod(set(complex), complex). " +
			"        z ∈ T ⇒ " +
			"        fst(z) ∈ invertible_ideals(field_ring(K), nf_integers(K).carrier) ∧ " +
			"        snd(z) ∈ fst(z) ∧ " +
			"        snd(z) ≠ &0) ∧ " +
			"    image(λz:prod(set(complex), complex). " +
			"            image(K.mul(snd(z)), " +
			"                fractional_inverse(field_ring(K), nf_integers(K).carrier, fst(z))), " +
			"        T) = " +
			"    {J:set(complex) | ring_ideal(nf_integers(K), J) ∧ J ≠ {complex_of_real(&0)}} ∧ " +
			"    unordered_complex_sums(T, " +
			"        λz:prod(set(complex), complex). " +
			"            complex_cpow(complex_of_real(nf_volume(K, fst(z))), s) * " +
			"            nf_orbit_mellin(K, snd(z), s), " +
			"        nf_completion_factor(K, s) * nf_dirichlet(K, s))) ∧ " +
			"(∃n:num. ∃u:(num → complex → complex). ∃B:set(num → real). ∃T:set(set(complex)). " +
			"    nf_class_section(K, T) ∧ nf_unit_strip(K, n, u, nf_units(K), B)) ∧ " +
			"(∀n:num. ∀u:(num → complex → complex). ∀B:set(num → real). ∀T:set(set(complex)). " +
			"    nf_class_section(K, T) ∧ nf_unit_strip(K, n, u, nf_units(K), B) ⇒ " +
			"    (∀I:set(complex). " +
			"        I ∈ T ⇒ " +
			"        complex_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"            borel_sets(euclidean_topology(n)), " +
			"            product_lebesgue(n), " +
			"            nf_theta_integrand(K, n, u, B, s, I))) ∧ " +
			"    complex_of_real(&card(nf_roots(K))) * nf_completion_factor(K, s) * nf_dirichlet(K, s) = " +
			"    complex_of_real(real_of_num(2) ^ nf_degree(K)) * " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        T, " +
			"        λI:set(complex). " +
			"            complex_measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"                borel_sets(euclidean_topology(n)), " +
			"                product_lebesgue(n), " +
			"                nf_theta_integrand(K, n, u, B, s, I))))",
	},
		"Group nonzero lattice points into unit orbits, divide by the torsion multiplicity and evaluate "+
			"the radial factors by the gamma integral. The identity holds for every class section and unit "+
			"strip: a strip is a Borel fundamental domain of the unit-log lattice and the uncut integrand is "+
			"unit-periodic, so every strip unfolds to the same orbit sum, integrable by Tonelli for Re s > 1."),
})}
