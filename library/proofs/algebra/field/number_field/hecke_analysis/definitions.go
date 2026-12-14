package hecke_analysis

import (
	"github.com/euc-ai/xugo/library/registry"
)

var HeckeTermDef = heckeTermDefThm{family.Define(registry.DefEntry{
	Name:  "HeckeTermDef",
	Key:   "prop_4a4676d069344632",
	Deps:  []registry.EntryLike{},
	Const: "hecke_term",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"set(complex) → " +
		"complex",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀I:set(complex). " +
			"    hecke_term(K, χ, I) = " +
			"    complex_product({P:set(complex) | nf_prime(K, P) ∧ I ⊆ P}, " +
			"        λP:set(complex). " +
			"            monoid_pow(complex_mul, " +
			"                complex_of_real(&1), " +
			"                hecke_value(K, χ, P), " +
			"                num_of_int(fractional_exponents(field_ring(K), nf_integers(K).carrier, I, P))))",
	},
})}

var HeckeCoeffDef = heckeCoeffDefThm{family.Define(registry.DefEntry{
	Name: "HeckeCoeffDef",
	Key:  "prop_cffe32f8ddec68d7",
	Deps: []registry.EntryLike{
		HeckeTermDef,
	},
	Const: "hecke_coeff",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀n:num. " +
			"    hecke_coeff(K, χ, n) = " +
			"    module_sum(complex_add, complex_of_real(&0), nf_ideals(K, n), hecke_term(K, χ))",
	},
})}

var HeckeLDef = heckeLDefThm{family.Define(registry.DefEntry{
	Name: "HeckeLDef",
	Key:  "prop_8177cbfb07f2224e",
	Deps: []registry.EntryLike{
		HeckeCoeffDef,
	},
	Const: "hecke_l",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"(complex → complex)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    hecke_l(K, χ) = " +
			"    COND(hecke_trivial(K, χ), " +
			"        dedekind_zeta(K), " +
			"        εf:(complex → complex). " +
			"            holomorphic_on({s:complex | &0 < re(s)}, f) ∧ " +
			"            (∀s:complex. &1 < re(s) ⇒ dirichlet_sums(hecke_coeff(K, χ), s, f(s))))",
	},
})}

var SimpleResiduesDef = simpleResiduesDefThm{family.Define(registry.DefEntry{
	Name:  "SimpleResiduesDef",
	Key:   "prop_371aaa9174cec400",
	Deps:  []registry.EntryLike{},
	Const: "simple_residues",
	Type:  "(complex → complex) → (complex → complex) → bool",
	Equations: []string{
		"∀f:(complex → complex). ∀r:(complex → complex). " +
			"    simple_residues(f, r) ⇔ " +
			"    ∀z:complex. " +
			"        real_of_num(1) / &2 < re(z) ⇒ " +
			"        ∃d:real. ∃h:(complex → complex). " +
			"            &0 < d ∧ " +
			"            holomorphic_on({s:complex | |s - z| < d}, h) ∧ " +
			"            (∀s:complex. |s - z| < d ∧ s ≠ z ⇒ f(s) = h(s) + r(z) / (s - z)) ∧ " +
			"            (r(z) = &0 ⇒ f(z) = h(z))",
	},
})}

var RayUnitsDef = rayUnitsDefThm{family.Define(registry.DefEntry{
	Name:  "RayUnitsDef",
	Key:   "prop_46403637fe106bb1",
	Deps:  []registry.EntryLike{},
	Const: "ray_units",
	Type:  "field_ops(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀I:set(complex). " +
			"    ray_units(K, I) = " +
			"    {x:complex | " +
			"        x ∈ nf_units(K) ∧ " +
			"        x - complex_of_real(&1) ∈ I ∧ " +
			"        (∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(u(x)))}",
	},
})}

var RaySliceDef = raySliceDefThm{family.Define(registry.DefEntry{
	Name:  "RaySliceDef",
	Key:   "prop_56685847ae670b05",
	Deps:  []registry.EntryLike{},
	Const: "ray_slice",
	Type:  "field_ops(complex) → set(complex) → set(complex) → set(complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀I:set(complex). ∀J:set(complex). " +
			"    ray_slice(K, I, J) = " +
			"    {x:complex | " +
			"        x ∈ J ∧ " +
			"        x - complex_of_real(&1) ∈ I ∧ " +
			"        x ≠ &0 ∧ " +
			"        (∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(u(x)))}",
	},
})}

var HeckeLogDerivativeDef = heckeLogDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "HeckeLogDerivativeDef",
	Key:   "prop_de58130775f0f562",
	Deps:  []registry.EntryLike{},
	Const: "hecke_log_derivative",
	Type:  "(complex → complex) → complex → complex",
	Equations: []string{
		"∀f:(complex → complex). ∀z:complex. " +
			"    hecke_log_derivative(f, z) = (εw:complex. complex_derivative_at(f, z, w)) / f(z)",
	},
})}
