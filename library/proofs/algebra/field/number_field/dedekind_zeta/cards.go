package dedekind_zeta

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/class_number"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/gamma_factors"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/registry"
)

var IdealTheta = idealThetaThm{family.Add(registry.ProofEntry{
	Name: "IdealTheta",
	Key:  "prop_f7a5f4fcca9a7717",
	Reading: "The multiparameter ideal theta series transforms by inversion of the " +
		"scales and passage to the dual ideal, with explicit volume and zero-vector factors.",
	Deps: []registry.EntryLike{
		number_field_lattice.MinkowskiLattice,
		lattice_poisson.GaussianPoisson,
		number_field_lattice.TraceIdealDual,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀t:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < t(u)",
		},
		Conclusion: "nf_theta(K, I, t) * " +
			"complex_of_real( " +
			"    nf_volume(K, I) * real_product(nf_arch(K), λu:(complex → complex). t(u) ^ nf_mult(u))) = " +
			"nf_theta(K, nf_dual(K, I), λu:(complex → complex). &1 / t(u)) ∧ " +
			"((∀a:complex. " +
			"        a ∈ nf_units(K) ⇒ " +
			"        nf_theta(K, I, λu:(complex → complex). t(u) * |u(a)|) = nf_theta(K, I, t)) ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ⇒ " +
			"        ∃C d:real. " +
			"            &0 < d ∧ " +
			"            (∀a:real. ∀v:((complex → complex) → real). " +
			"                &1 ≤ a ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ δ ≤ v(u)) ⇒ " +
			"                |nf_theta(K, I, λu:(complex → complex). a * v(u)) - &1| ≤ C * exp(-d * a ^ 2))))",
	},
		"Z08 · §1 · Arith/Thesis/Fourier. Apply Gaussian Poisson summation "+
			"in the self-dual measure. Track the unit action and obtain "+
			"uniform exponential decay on compact sets of norm-one parameters."),
})}

var ZetaUnfold = zetaUnfoldThm{family.Add(registry.ProofEntry{
	Name: "ZetaUnfold",
	Key:  "prop_a5fb64e8152904d",
	Reading: "For Re s > 1 the theta Mellin integral over ideal classes and a unit fundamental " +
		"domain equals the ideal Dirichlet series times its discriminant and archimedean factors.",
	Deps: []registry.EntryLike{
		unit_theorem.UnitLattice,
		gamma_factors.GammaFactors,
		IdealTheta,
		holomorphic_integral.HolomorphicIntegral,
		class_number.ClassNumberFinite,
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
			"    nf_class_section(K, T) ∧ " +
			"    nf_unit_strip(K, n, u, nf_units(K), B) ∧ " +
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
		"Z09 · §1 · Arith/Thesis/Unfold. Group nonzero lattice points into unit orbits "+
			"and divide by the torsion multiplicity. Control the compact directions by the "+
			"unit lattice and evaluate the radial factors by the gamma integral."),
})}

var ZetaFunctionalEquation = zetaFunctionalEquationThm{family.Add(registry.ProofEntry{
	Name: "ZetaFunctionalEquation",
	Key:  "prop_a40991934b8e53cd",
	Reading: "The completed Dedekind zeta function has a meromorphic continuation " +
		"symmetric under s ↦ 1−s with simple poles only at zero and one. " +
		"Multiplication by s(s−1) yields an entire function nonzero at both endpoints.",
	Deps: []registry.EntryLike{
		IdealTheta,
		ZetaUnfold,
		gamma_factors.GammaFactors,
		number_field_lattice.TraceIdealDual,
		number_field_lattice.TraceDeterminant,
		holomorphic_integral.HolomorphicIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃h:(complex → complex). " +
			"    holomorphic_on(𝕌, h) ∧ " +
			"    h(&1) ≠ &0 ∧ " +
			"    h(&0) ≠ &0 ∧ " +
			"    (∀s:complex. " +
			"        h(s) = h(&1 - s) ∧ " +
			"        (&1 < re(s) ⇒ h(s) = s * (s - &1) * nf_completion_factor(K, s) * nf_dirichlet(K, s)))",
	},
		"Z10 · §1 · Zeta/Reflection. Split the radial integral at one. Invert the small end and "+
			"permute the dual ideal classes. Integrate the zero terms explicitly and show the residue at "+
			"one is positive. Exponential decay at the two ends absorbs log t on compact parameter sets."),
})}

var DedekindContinuation = dedekindContinuationThm{family.Add(registry.ProofEntry{
	Name: "DedekindContinuation",
	Key:  "prop_4006f7cf46a09222",
	Reading: "The unique entire regularization of the Dedekind series is nonzero at one. It " +
		"determines the zeta function, its simple pole and the reflection of zeros in the open strip.",
	Deps: []registry.EntryLike{
		ZetaFunctionalEquation,
		gamma_factors.GammaFactors,
		number_field_places.Places,
		number_field_places.FieldHost,
		dirichlet_series.DirichletSumsDef,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A).",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "nf_continuation(F, dedekind_regular(F)) ∧ " +
			"dedekind_regular(F, &1) ≠ &0 ∧ " +
			"(∀h:(complex → complex). nf_continuation(F, h) ⇒ h = dedekind_regular(F)) ∧ " +
			"(∀s:complex. " +
			"    &1 < re(s) ⇒ " +
			"    dirichlet_sums(λn:num. complex_of_real(&card(nf_ideals(F, n))), s, dedekind_zeta(F, s)) ∧ " +
			"    unordered_complex_sums({I:set(A) | ring_ideal(nf_integers(F), I) ∧ I ≠ {F.zero}}, " +
			"        λI:set(A). complex_cpow(complex_of_real(&number_ideal_norm(field_ring(F), I)), -s), " +
			"        dedekind_zeta(F, s))) ∧ " +
			"(∀s:complex. " +
			"    &0 < re(s) ∧ re(s) < &1 ∧ dedekind_zeta(F, s) = &0 ⇒ dedekind_zeta(F, &1 - s) = &0) ∧ " +
			"(∀K:field_ops(complex). ∀u:(A → complex). " +
			"    nf_host(K) ∧ ring_isomorphism(field_ring(F), field_ring(K), u) ⇒ " +
			"    dedekind_zeta(F) = dedekind_zeta(K))",
	},
		"N04 · §1 · Zeta/Continuation. Remove the completion factors and multiply by s−1. The "+
			"reciprocal gamma factors remove the pole at zero and are nonzero throughout the strip. Use the "+
			"identity theorem for uniqueness and transport, then apply reflection and conjugation symmetry."),
})}
