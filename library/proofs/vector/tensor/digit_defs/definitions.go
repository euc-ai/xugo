package digit_defs

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ApertureProfileDef = apertureProfileDefThm{family.Define(registry.DefEntry{
	Name:  "ApertureProfileDef",
	Key:   "prop_cf40b12360b1da94",
	Deps:  []registry.EntryLike{},
	Const: "aperture_profile",
	Type:  "((num → real) → real) → bool",
	Equations: []string{
		"∀F:((num → real) → real). " +
			"    aperture_profile(F) ⇔ " +
			"    (∃n:num. ∃U:(num → set(num → real)). read_cover(n, U, F)) ∧ " +
			"    (∀P:(num → real). " +
			"        digit_plane(P) ⇒ " +
			"        &0 ≤ F(P) ∧ " +
			"        F(P) ≤ max(P(0), &0) ∧ " +
			"        (&2 * P(0) ≤ P(1) ∧ P(1) ≤ &3 * P(0) ⇒ F(P) = P(0)) ∧ " +
			"        (&10 * P(1) < &19 * P(0) ∨ &31 * P(0) < &10 * P(1) ⇒ F(P) = &0))",
	},
})}

var ApertureMassDef = apertureMassDefThm{family.Define(registry.DefEntry{
	Name:  "ApertureMassDef",
	Key:   "prop_5867bdb7bd790540",
	Deps:  []registry.EntryLike{},
	Const: "aperture_mass",
	Type:  "real",
	Equations: []string{
		"aperture_mass = " +
			"half_arc(λP:(num → real). COND(&0 < P(0) ∧ &2 * P(0) ≤ P(1) ∧ P(1) ≤ &3 * P(0), P(0), &0))",
	},
})}

var DigitPrecisionDef = digitPrecisionDefThm{family.Define(registry.DefEntry{
	Name:  "DigitPrecisionDef",
	Key:   "prop_85a4ea7590c5aaab",
	Deps:  []registry.EntryLike{},
	Const: "digit_precision",
	Type:  "num → num → num → real",
	Equations: []string{
		"∀m:num. ∀b:num. ∀j:num. " +
			"    digit_precision(m, b, j) = " +
			"    COND(2 * j < m * b ^ 2, real_of_num(m) ^ 100, (&(m * b ^ 2 - j) + log(&m)) ^ 20)",
	},
})}

var DigitTagDef = digitTagDefThm{family.Define(registry.DefEntry{
	Name:  "DigitTagDef",
	Key:   "prop_558171e689dc4b4d",
	Deps:  []registry.EntryLike{},
	Const: "digit_tag",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → set(prod(real, real))) → " +
		"(num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀v:(num → real). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀z:(num → complex). " +
			"    digit_tag(K, q, m, I, E, V, D, x, v, B, z) ⇔ " +
			"    ∀k:field_ops(num → real). " +
			"    ∀A:ring_ops(num → real). " +
			"    ∀ι:((num → real) → num → real). " +
			"    ∀S:(num → (num → real) → set((num → real) → real)). " +
			"    ∀ρ:(complex → num → real). " +
			"    ∀φ:((num → num → real) → num → real). " +
			"    ∀l:real. " +
			"    ∀a:real. " +
			"        tag_test(K, q, m, I, E, V, D, x, v, B, k, A, ι, S, ρ, φ, l) ∧ " +
			"        &19 ≤ &10 * a ∧ " +
			"        &10 * a ≤ &31 ⇒ " +
			"        (λu:(num → real). momentum_bound(u(0) + a * u(1))) ∉ S(m, φ(λe:num. ρ(z(e))))",
	},
})}

var DigitSaturationDef = digitSaturationDefThm{family.Define(registry.DefEntry{
	Name: "DigitSaturationDef",
	Key:  "prop_bbad58aea2f8483b",
	Deps: []registry.EntryLike{
		ApertureMassDef,
	},
	Const: "digit_saturation",
	Type: "num → " +
		"num → " +
		"(site_tensor(num, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"((num → real) → real) → " +
		"num → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀n:num. " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀E:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀red:(num → complex → num). " +
			"∀o:(num → num → complex). " +
			"∀F:((num → real) → real). " +
			"∀C:num. " +
			"∀R:real. " +
			"∀τ:real. " +
			"    digit_saturation(q, n, J, E, Z, red, o, F, C, R, τ) ⇔ " +
			"    τ = &1 / real_sqrt(R) ∧ " +
			"    &n * (τ * aperture_mass * log(&q) - &C / R) ≤ " +
			"    read_cost(digit_ring(q), " +
			"        J, " +
			"        cyclic_power_group(q, n), " +
			"        E, " +
			"        Z, " +
			"        λe:num. λi:num. COND(i < n, red(1, o(i, e)), 0), " +
			"        λP:(num → real). τ * F(P))",
	},
})}

var FullDigitDef = fullDigitDefThm{family.Define(registry.DefEntry{
	Name: "FullDigitDef",
	Key:  "prop_1fd7732cedbb23db",
	Deps: []registry.EntryLike{
		DigitPrecisionDef,
		DigitSaturationDef,
		DigitTagDef,
	},
	Const: "full_digit",
	Type: "field_ops(complex) → " +
		"num → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"num → " +
		"((num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀b:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀z:(num → num → complex). " +
			"    full_digit(K, q, β, red, b, m, I, d, F, H, J, C, n, E, V, D, x, h, t, v, U, B, Z, o, z) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    low_ok(K, q, b, m, C, n, E, V, D, x, h, t, v, U, B) ∧ " +
			"    real_sum(D, " +
			"        λi:num. " +
			"            (&1 + h(i)) / " +
			"            t(i) * " +
			"            ((plane_width(U(i) ∪ {digit_axis(&2 * v(i))}) - plane_width(U(i))) / v(i))) ≤ " +
			"    &n * &m * &b ^ 10 ∧ " +
			"    output_labels(E, V, D, x, v, 0, o, red(1), Z) ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        digit_tag(K, q, m, I, E, V, D, x, v, B, z(i)) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            o(i, e) ∈ nf_integers(K).carrier ∧ " +
			"            integral_width(K, " +
			"                z(i, e), " +
			"                &d * digit_cost(K, q) + " +
			"                &C * " +
			"                COND(2 * d < m * b ^ 2, real_of_num(m), real_of_num(1)) * " +
			"                log(&2 + digit_precision(m, b, d)) ^ 4)) ∧ " +
			"        knowledge(digit_ring(q), " +
			"            J, " +
			"            additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"            E, " +
			"            Z, " +
			"            λe:num. red(m * b ^ 2, z(i, e) - β(d) * o(i, e)), " +
			"            F)) ∧ " +
			"    H(label_tensor(field_ring(K), E, V)) + low_charge(q, D, v, U) ≤ " +
			"    J(label_tensor(digit_ring(q), E, Z)) + &n * (&C / digit_precision(m, b, d)) ∧ " +
			"    (∃τ:real. digit_saturation(q, n, J, E, Z, red, o, F, C, digit_precision(m, b, d), τ))",
	},
})}
