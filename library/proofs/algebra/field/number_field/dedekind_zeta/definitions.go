package dedekind_zeta

import (
	"github.com/euc-ai/xugo/library/registry"
)

var NfThetaDef = nfThetaDefThm{family.Define(registry.DefEntry{
	Name:  "NfThetaDef",
	Key:   "prop_3563b242aa548ebc",
	Deps:  []registry.EntryLike{},
	Const: "nf_theta",
	Type:  "field_ops(complex) → set(complex) → ((complex → complex) → real) → complex",
	Equations: []string{
		"∀K:field_ops(complex). ∀I:set(complex). ∀t:((complex → complex) → real). " +
			"    nf_theta(K, I, t) = " +
			"    unordered_complex_sum(I, " +
			"        λx:complex. " +
			"            complex_of_real(exp(-π * " +
			"                    real_sum(nf_arch(K), " +
			"                        λu:(complex → complex). real_of_num(nf_mult(u)) * (t(u) * |u(x)|) ^ 2))))",
	},
})}

var NfCompletionFactorDef = nfCompletionFactorDefThm{family.Define(registry.DefEntry{
	Name:  "NfCompletionFactorDef",
	Key:   "prop_11186e197e452368",
	Deps:  []registry.EntryLike{},
	Const: "nf_completion_factor",
	Type:  "field_ops(complex) → complex → complex",
	Equations: []string{
		"∀K:field_ops(complex). ∀s:complex. " +
			"    nf_completion_factor(K, s) = " +
			"    complex_cpow(complex_of_real(nf_discriminant(K)), s / &2) * " +
			"    complex_product(nf_arch(K), " +
			"        λu:(complex → complex). " +
			"            COND(nf_mult(u) = 1, gamma_real_place(s), gamma_complex_place(s)))",
	},
})}

var NfDirichletDef = nfDirichletDefThm{family.Define(registry.DefEntry{
	Name:  "NfDirichletDef",
	Key:   "prop_bdf3380581cf10b2",
	Deps:  []registry.EntryLike{},
	Const: "nf_dirichlet",
	Type:  "field_ops(A) → complex → complex",
	Equations: []string{
		"∀F:field_ops(A). ∀s:complex. " +
			"    nf_dirichlet(F, s) = dirichlet_series(λn:num. complex_of_real(&card(nf_ideals(F, n))), s)",
	},
})}

var NfContinuationDef = nfContinuationDefThm{family.Define(registry.DefEntry{
	Name: "NfContinuationDef",
	Key:  "prop_82ab12c97bb70253",
	Deps: []registry.EntryLike{
		NfDirichletDef,
	},
	Const: "nf_continuation",
	Type:  "field_ops(A) → (complex → complex) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀h:(complex → complex). " +
			"    nf_continuation(F, h) ⇔ " +
			"    holomorphic_on(𝕌, h) ∧ (∀s:complex. &1 < re(s) ⇒ h(s) = (s - &1) * nf_dirichlet(F, s))",
	},
})}

var DedekindRegularDef = dedekindRegularDefThm{family.Define(registry.DefEntry{
	Name: "DedekindRegularDef",
	Key:  "prop_bc631fa16655b7b7",
	Deps: []registry.EntryLike{
		NfContinuationDef,
	},
	Const: "dedekind_regular",
	Type:  "field_ops(A) → (complex → complex)",
	Equations: []string{
		"∀F:field_ops(A). dedekind_regular(F) = εh:(complex → complex). nf_continuation(F, h)",
	},
})}

var DedekindZetaDef = dedekindZetaDefThm{family.Define(registry.DefEntry{
	Name: "DedekindZetaDef",
	Key:  "prop_770758e97da58bec",
	Deps: []registry.EntryLike{
		DedekindRegularDef,
	},
	Const: "dedekind_zeta",
	Type:  "field_ops(A) → complex → complex",
	Equations: []string{
		"∀F:field_ops(A). ∀s:complex. " +
			"    dedekind_zeta(F, s) = COND(s = &1, complex_of_real(&0), dedekind_regular(F, s) / (s - &1))",
	},
})}

var NfOrbitMellinDef = nfOrbitMellinDefThm{family.Define(registry.DefEntry{
	Name:  "NfOrbitMellinDef",
	Key:   "prop_e4458aa774b0d48d",
	Deps:  []registry.EntryLike{},
	Const: "nf_orbit_mellin",
	Type:  "field_ops(complex) → complex → complex → complex",
	Equations: []string{
		"∀K:field_ops(complex). ∀x:complex. ∀s:complex. " +
			"    nf_orbit_mellin(K, x, s) = " +
			"    complex_product(nf_arch(K), " +
			"        λu:(complex → complex). " +
			"            COND(nf_mult(u) = 1, gamma_real_place(s), gamma_complex_place(s)) * " +
			"            complex_cpow(complex_of_real(|u(x)|), -(complex_of_real(&nf_mult(u)) * s)))",
	},
})}

var NfClassSectionDef = nfClassSectionDefThm{family.Define(registry.DefEntry{
	Name:  "NfClassSectionDef",
	Key:   "prop_526a2fbba3f00a72",
	Deps:  []registry.EntryLike{},
	Const: "nf_class_section",
	Type:  "field_ops(complex) → set(set(complex)) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:set(set(complex)). " +
			"    nf_class_section(K, T) ⇔ " +
			"    finite(T) ∧ " +
			"    T ⊆ invertible_ideals(field_ring(K), nf_integers(K).carrier) ∧ " +
			"    (∀J:set(complex). " +
			"        J ∈ invertible_ideals(field_ring(K), nf_integers(K).carrier) ⇒ " +
			"        ∃I:set(complex). ∃a:complex. " +
			"            I ∈ T ∧ a ∈ field_units(K).carrier ∧ J = image(K.mul(a), I)) ∧ " +
			"    (∀I J:set(complex). ∀a:complex. " +
			"        I ∈ T ∧ J ∈ T ∧ a ∈ field_units(K).carrier ∧ J = image(K.mul(a), I) ⇒ I = J)",
	},
})}

var NfThetaIntegrandDef = nfThetaIntegrandDefThm{family.Define(registry.DefEntry{
	Name: "NfThetaIntegrandDef",
	Key:  "prop_e9061df1897e50",
	Deps: []registry.EntryLike{
		NfThetaDef,
	},
	Const: "nf_theta_integrand",
	Type: "field_ops(complex) → " +
		"num → " +
		"(num → complex → complex) → " +
		"set(num → real) → " +
		"complex → " +
		"set(complex) → " +
		"(num → real) → " +
		"complex",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀n:num. " +
			"∀u:(num → complex → complex). " +
			"∀B:set(num → real). " +
			"∀s:complex. " +
			"∀I:set(complex). " +
			"∀x:(num → real). " +
			"    nf_theta_integrand(K, n, u, B, s, I, x) = " +
			"    COND(x ∈ B, " +
			"        (nf_theta(K, I, λv:(complex → complex). exp(x(inverse_on({j:num | j < n}, u, v)))) - " +
			"            &1) * " +
			"        exp(s * " +
			"            complex_of_real( " +
			"                real_sum({j:num | j < n}, λj:num. real_of_num(nf_mult(u(j))) * x(j)))) * " +
			"        complex_cpow(complex_of_real(nf_volume(K, I)), s), " +
			"        &0)",
	},
})}
