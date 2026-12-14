package tensor_rational_modular

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ModularBaseDef = modularBaseDefThm{family.Define(registry.DefEntry{
	Name:  "ModularBaseDef",
	Key:   "prop_5e0d0e34163fb246",
	Deps:  []registry.EntryLike{},
	Const: "modular_base",
	Type:  "field_ops(complex)",
	Equations: []string{
		"modular_base = restrict_field(complex_field_ops, rational_image(complex_field_ops))",
	},
})}

var ModularPowerDef = modularPowerDefThm{family.Define(registry.DefEntry{
	Name:  "ModularPowerDef",
	Key:   "prop_a6fe3312c22f7762",
	Deps:  []registry.EntryLike{},
	Const: "modular_power",
	Type:  "site_tensor(complex, B) → num → site_tensor(complex, B)",
	Equations: []string{
		"∀T:site_tensor(complex, B). ∀n:num. " +
			"    modular_power(T, n) = " +
			"    monoid_pow(site_product(complex_ring), site_unit⟨A:complex, B:B⟩(complex_ring), T, n)",
	},
})}

var ModularDigitDef = modularDigitDefThm{family.Define(registry.DefEntry{
	Name:  "ModularDigitDef",
	Key:   "prop_a760c4bdef73fb1e",
	Deps:  []registry.EntryLike{},
	Const: "modular_digit",
	Type:  "(num → num) → num → num → num",
	Equations: []string{
		"∀x:(num → num). ∀i:num. ∀k:num. modular_digit(x, i, k) = x(2 ^ i * (2 * k + 1) - 1)",
	},
})}

var ModularWindowDef = modularWindowDefThm{family.Define(registry.DefEntry{
	Name:  "ModularWindowDef",
	Key:   "prop_b25f2913211fd12e",
	Deps:  []registry.EntryLike{},
	Const: "modular_window",
	Type:  "field_ops(complex) → num → complex → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀h:num. ∀z:complex. " +
			"    modular_window(K, h, z) ⇔ " +
			"    complex_of_real(&2 ^ h) * z ∈ ring_of_integers(field_ring(K)) ∧ " +
			"    (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(z)| ≤ &2 ^ h)",
	},
})}

var ModularErrorDef = modularErrorDefThm{family.Define(registry.DefEntry{
	Name:  "ModularErrorDef",
	Key:   "prop_93806e32164e67aa",
	Deps:  []registry.EntryLike{},
	Const: "modular_error",
	Type:  "field_ops(complex) → num → complex → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀h:num. ∀x:complex. " +
			"    modular_error(K, h, x) ⇔ " +
			"    ∃z:complex. " +
			"        z ∈ ring_of_integers(field_ring(K)) ∧ " +
			"        (∀u:(complex → complex). " +
			"            u ∈ nf_embeddings(K) ⇒ " +
			"            |u(x - complex_of_real(&2 ^ h) * z)| ≤ real_of_num(1) / &2 ^ h)",
	},
})}

var ModularTermDef = modularTermDefThm{family.Define(registry.DefEntry{
	Name:  "ModularTermDef",
	Key:   "prop_2e2fd5c8975df80e",
	Deps:  []registry.EntryLike{},
	Const: "modular_term",
	Type: "set(B) → " +
		"site_tensor(complex, B) → " +
		"(B → (num → num) → (num → num) → complex) → " +
		"(B → num → num) → " +
		"complex",
	Equations: []string{
		"∀S:set(B). " +
			"∀Y:site_tensor(complex, B). " +
			"∀L:(B → (num → num) → (num → num) → complex). " +
			"∀x:(B → num → num). " +
			"    modular_term(S, Y, L, x) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        modular_indices(S, Y), " +
			"        λy:(B → num → num). " +
			"            Y.coeff(y) * module_sum(complex_mul, complex_of_real(&1), S, λi:B. L(i, x(i), y(i))))",
	},
})}

var ModularMapsDef = modularMapsDefThm{family.Define(registry.DefEntry{
	Name: "ModularMapsDef",
	Key:  "prop_12d1366535ccaeca",
	Deps: []registry.EntryLike{
		ModularWindowDef,
	},
	Const: "modular_maps",
	Type:  "field_ops(complex) → set(B) → num → (B → (num → num) → (num → num) → complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(B). ∀h:num. ∀L:(B → (num → num) → (num → num) → complex). " +
			"    modular_maps(K, S, h, L) ⇔ ∀i:B. ∀x y:(num → num). i ∈ S ⇒ modular_window(K, h, L(i, x, y))",
	},
})}

var ModularApproxDef = modularApproxDefThm{family.Define(registry.DefEntry{
	Name: "ModularApproxDef",
	Key:  "prop_cda097c4cb47bc12",
	Deps: []registry.EntryLike{
		ModularErrorDef,
		ModularMapsDef,
		ModularPowerDef,
		ModularTermDef,
		ModularWindowDef,
	},
	Const: "modular_approx",
	Type: "field_ops(complex) → " +
		"set(B) → " +
		"site_tensor(complex, B) → " +
		"site_tensor(complex, B) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"((B → (num → num) → (num → num) → complex) → bool) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(B). " +
			"∀X:site_tensor(complex, B). " +
			"∀Y:site_tensor(complex, B). " +
			"∀n:num. " +
			"∀c:num. " +
			"∀h:num. " +
			"∀e:real. " +
			"∀P:((B → (num → num) → (num → num) → complex) → bool). " +
			"    modular_approx(K, S, X, Y, n, c, h, e, P) ⇔ " +
			"    ∃m:num. ∃a:(num → complex). ∃L:(num → B → (num → num) → (num → num) → complex). " +
			"        &m ≤ exp(e * &n) ∧ " +
			"        (∀i:num. " +
			"            i < m ⇒ " +
			"            modular_window(K, h * n, a(i)) ∧ modular_maps(K, S, h * n, L(i)) ∧ P(L(i))) ∧ " +
			"        (∀x:(B → num → num). " +
			"            x ∈ modular_indices(S, modular_power(X, n)) ⇒ " +
			"            modular_error(K, " +
			"                c * n, " +
			"                modular_power(X, n).coeff(x) - " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {i:num | i < m}, " +
			"                    λi:num. a(i) * modular_term(S, modular_power(Y, n), L(i), x))))",
	},
})}

var ModularRationalDef = modularRationalDefThm{family.Define(registry.DefEntry{
	Name: "ModularRationalDef",
	Key:  "prop_a65b0e716073644b",
	Deps: []registry.EntryLike{
		ModularApproxDef,
		ModularBaseDef,
	},
	Const: "modular_rational",
	Type:  "set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool",
	Equations: []string{
		"∀S:set(B). ∀X:site_tensor(complex, B). ∀Y:site_tensor(complex, B). " +
			"    modular_rational(S, X, Y) ⇔ " +
			"    ∀c:num. ∀e:real. " +
			"        0 < c ∧ &0 < e ⇒ " +
			"        ∃h N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            modular_approx(modular_base, " +
			"                S, " +
			"                X, " +
			"                Y, " +
			"                n, " +
			"                c, " +
			"                h, " +
			"                e, " +
			"                λL:(B → (num → num) → (num → num) → complex). ⊤)",
	},
})}

var ModularCutDef = modularCutDefThm{family.Define(registry.DefEntry{
	Name:  "ModularCutDef",
	Key:   "prop_5bfc44e9d2966fde",
	Deps:  []registry.EntryLike{},
	Const: "modular_cut",
	Type:  "set(B) → set(B) → site_tensor(complex, B) → num → bool",
	Equations: []string{
		"∀S:set(B). ∀U:set(B). ∀T:site_tensor(complex, B). ∀r:num. " +
			"    modular_cut(S, U, T, r) ⇔ " +
			"    ∃a b:(num → (B → num → num) → complex). ∀x:(B → num → num). " +
			"        x ∈ modular_indices(S, T) ⇒ " +
			"        T.coeff(x) = " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {i:num | i < r}, " +
			"            λi:num. " +
			"                a(i, λj:B. COND(j ∈ U, x(j), λk:num. 0)) * " +
			"                b(i, λj:B. COND(j ∈ U, λk:num. 0, x(j))))",
	},
})}

var ModularPointDef = modularPointDefThm{family.Define(registry.DefEntry{
	Name: "ModularPointDef",
	Key:  "prop_a70e442e7edcdc36",
	Deps: []registry.EntryLike{
		ModularBaseDef,
		ModularRationalDef,
	},
	Const: "modular_point",
	Type:  "set(B) → (site_tensor(complex, B) → real) → bool",
	Equations: []string{
		"∀S:set(B). ∀p:(site_tensor(complex, B) → real). " +
			"    modular_point(S, p) ⇔ " +
			"    asymptotic_spectrum(field_ring(modular_base), S, p) ∧ " +
			"    (∀X Y:site_tensor(complex, B). " +
			"        2 ≤ card(S) ∧ " +
			"        site_tensor_on(field_ring(modular_base), S, X) ∧ " +
			"        site_tensor_on(field_ring(modular_base), S, Y) ∧ " +
			"        modular_rational(S, X, Y) ⇒ " +
			"        p(X) ≤ p(Y))",
	},
})}

var ModularLengthDef = modularLengthDefThm{family.Define(registry.DefEntry{
	Name: "ModularLengthDef",
	Key:  "prop_5bd25cd9c75d0077",
	Deps: []registry.EntryLike{
		ModularBaseDef,
	},
	Const: "modular_length",
	Type:  "(site_tensor(complex, B) → real) → B → B → real",
	Equations: []string{
		"∀p:(site_tensor(complex, B) → real). ∀x:B. ∀y:B. " +
			"    modular_length(p, x, y) = " +
			"    log(p(site_diagonal(field_ring(modular_base), {x, y}, number_labels(2)))) / " +
			"    log(real_of_num(2))",
	},
})}
