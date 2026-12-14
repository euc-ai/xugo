package pulse_tangent

import (
	"github.com/euc-ai/xugo/library/registry"
)

var GradedDepthDef = gradedDepthDefThm{family.Define(registry.DefEntry{
	Name:  "GradedDepthDef",
	Key:   "prop_d4ff2020f8438984",
	Deps:  []registry.EntryLike{},
	Const: "graded_depth",
	Type:  "real → real → real → real → bool",
	Equations: []string{
		"∀c:real. ∀a:real. ∀u:real. ∀ζ:real. graded_depth(c, a, u, ζ) ⇔ c + ζ ≤ min(a, u)",
	},
})}

var PulseTaperDef = pulseTaperDefThm{family.Define(registry.DefEntry{
	Name:  "PulseTaperDef",
	Key:   "prop_2e5942021c4a8664",
	Deps:  []registry.EntryLike{},
	Const: "pulse_taper",
	Type:  "num → real → (real → real) → real → real → real",
	Equations: []string{
		"∀q:num. ∀B:real. ∀ψ:(real → real). ∀a:real. ∀s:real. " +
			"    pulse_taper(q, B, ψ, a, s) = max(min(ψ(s), B ^ 4 * min(s - (&1 + a), &q - a - s)), &0)",
	},
})}

var PulseBandDef = pulseBandDefThm{family.Define(registry.DefEntry{
	Name:  "PulseBandDef",
	Key:   "prop_e984e9c3de5340fe",
	Deps:  []registry.EntryLike{},
	Const: "pulse_band",
	Type:  "real → num → num → real → bool",
	Equations: []string{
		"∀B:real. ∀i:num. ∀k:num. ∀s:real. " +
			"    pulse_band(B, i, k, s) ⇔ |s / &i - &1 / &k| ≤ (&20 * &(k - i) + &1) / B ^ 8",
	},
})}

var PulseProfileDef = pulseProfileDefThm{family.Define(registry.DefEntry{
	Name:  "PulseProfileDef",
	Key:   "prop_9014d664ca2ed399",
	Deps:  []registry.EntryLike{},
	Const: "pulse_profile",
	Type:  "((num → real) → real) → bool",
	Equations: []string{
		"∀g:((num → real) → real). " +
			"    pulse_profile(g) ⇔ pl_profile(g) ∧ (∀P:(num → real). digit_plane(P) ⇒ &0 ≤ g(P))",
	},
})}

var PulseAffineDef = pulseAffineDefThm{family.Define(registry.DefEntry{
	Name:  "PulseAffineDef",
	Key:   "prop_4dfc6ed774d1318b",
	Deps:  []registry.EntryLike{},
	Const: "pulse_affine",
	Type:  "real → real → real → num → (num → real) → real",
	Equations: []string{
		"∀B:real. ∀A₀:real. ∀C₀:real. ∀i:num. ∀P:(num → real). " +
			"    pulse_affine(B, A₀, C₀, i, P) = A₀ * P(0) + &i * C₀ - (&2 * B ^ 120 * P(0) + P(1)) / B ^ 165",
	},
})}

var PulseTangentLineDef = pulseTangentLineDefThm{family.Define(registry.DefEntry{
	Name:  "PulseTangentLineDef",
	Key:   "prop_6ce2baa7477bab45",
	Deps:  []registry.EntryLike{},
	Const: "pulse_tangent_line",
	Type:  "num → real → (real → real) → real → real → real → bool",
	Equations: []string{
		"∀q:num. ∀B:real. ∀ψ:(real → real). ∀A₀:real. ∀C₀:real. ∀t:real. " +
			"    pulse_tangent_line(q, B, ψ, A₀, C₀, t) ⇔ " +
			"    &1 + &2 / B ^ 2 ≤ t ∧ " +
			"    t ≤ &q - &2 / B ^ 2 ∧ " +
			"    (∃s:(num → real). ∃N j:num. " +
			"        pulse_mesh(q, B, s, N, ψ) ∧ " +
			"        j < N ∧ " +
			"        s(j) ≤ t ∧ " +
			"        t ≤ s(j + 1) ∧ " +
			"        A₀ = &1 + (s(j) + s(j + 1) - &3 * &q) / B ^ 2 ∧ " +
			"        C₀ = -(s(j) * s(j + 1)) / B ^ 2)",
	},
})}

var PulseCalculusDef = pulseCalculusDefThm{family.Define(registry.DefEntry{
	Name: "PulseCalculusDef",
	Key:  "prop_45c72979a0c077c0",
	Deps: []registry.EntryLike{
		PulseProfileDef,
	},
	Const: "pulse_calculus",
	Type:  "num → ring_ops(A) → (A → ((num → real) → real) → bool) → bool",
	Equations: []string{
		"∀q:num. ∀R:ring_ops(A). ∀D:(A → ((num → real) → real) → bool). " +
			"    pulse_calculus(q, R, D) ⇔ " +
			"    comm_ring_on(R) ∧ " +
			"    ring_prime_characteristic(R, q) ∧ " +
			"    depth_rules(R, q, D) ∧ " +
			"    (∀x:A. x ∈ R.carrier ⇒ D(x, λP:(num → real). &0)) ∧ " +
			"    (∀f:((num → real) → real). pulse_profile(f) ⇒ D(R.zero, f)) ∧ " +
			"    (∀x:A. ∀f g h:((num → real) → real). " +
			"        x ∈ R.carrier ∧ D(x, f) ∧ pulse_profile(f) ⇒ " +
			"        D(R.neg(x), f) ∧ " +
			"        (pulse_profile(g) ∧ (∀P:(num → real). digit_plane(P) ⇒ g(P) ≤ f(P)) ⇒ D(x, g)) ∧ " +
			"        (pulse_profile(g) ∧ " +
			"            pulse_profile(h) ∧ " +
			"            (∀P:(num → real). digit_plane(P) ⇒ min(g(P), h(P)) ≤ f(P)) ⇒ " +
			"            ∃u:A. u ∈ R.carrier ∧ D(u, g) ∧ D(R.sub(x, u), h)))",
	},
})}

var PulseMainDepthDef = pulseMainDepthDefThm{family.Define(registry.DefEntry{
	Name: "PulseMainDepthDef",
	Key:  "prop_bbdb78e1928d6539",
	Deps: []registry.EntryLike{
		PulseProfileDef,
	},
	Const: "pulse_main_depth",
	Type: "num → " +
		"ring_ops(A) → " +
		"(A → ((num → real) → real) → bool) → " +
		"real → " +
		"(real → real) → " +
		"num → " +
		"A → " +
		"set(num → real) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀B:real. " +
			"∀ψ:(real → real). " +
			"∀i:num. " +
			"∀x:A. " +
			"∀U:set(num → real). " +
			"∀g:((num → real) → real). " +
			"    pulse_main_depth(q, R, D, B, ψ, i, x, U, g) ⇔ " +
			"    x ∈ R.carrier ∧ " +
			"    wall_polygon(U) ∧ " +
			"    pulse_common(B) ⊆ U ∧ " +
			"    pulse_profile(g) ∧ " +
			"    D(x, g) ∧ " +
			"    (∀P:(num → real). " +
			"        digit_plane(P) ⇒ " +
			"        plane_support(U, P) ≤ g(P) ∧ " +
			"        (&1 + &1 / (&2 * B ^ 2) ≤ P(0) / &i ∧ P(0) / &i ≤ &q - &1 / (&2 * B ^ 2) ⇒ " +
			"            &i * ψ(P(0) / &i) ≤ B ^ 60 * g(P)))",
	},
})}

var PulseGradeDef = pulseGradeDefThm{family.Define(registry.DefEntry{
	Name: "PulseGradeDef",
	Key:  "prop_6688b3013e4fe050",
	Deps: []registry.EntryLike{
		PulseAffineDef,
		PulseProfileDef,
	},
	Const: "pulse_grade",
	Type: "ring_ops(A) → " +
		"(A → ((num → real) → real) → bool) → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"real → " +
		"A → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀B:real. " +
			"∀A₀:real. " +
			"∀C₀:real. " +
			"∀i:num. " +
			"∀δ:real. " +
			"∀x:A. " +
			"    pulse_grade(R, D, B, A₀, C₀, i, δ, x) ⇔ " +
			"    x ∈ R.carrier ∧ " +
			"    (∃g:((num → real) → real). " +
			"        pulse_profile(g) ∧ " +
			"        D(x, g) ∧ " +
			"        (∀P:(num → real). digit_plane(P) ⇒ pulse_affine(B, A₀, C₀, i, P) + δ ≤ B ^ 60 * g(P)))",
	},
})}

var PulseProbeModelDef = pulseProbeModelDefThm{family.Define(registry.DefEntry{
	Name: "PulseProbeModelDef",
	Key:  "prop_1a92b8ffa4e448f7",
	Deps: []registry.EntryLike{
		PulseCalculusDef,
		PulseTaperDef,
	},
	Const: "pulse_probe_model",
	Type: "num → " +
		"num → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"(real → real) → " +
		"ring_ops(A) → " +
		"(A → ((num → real) → real) → bool) → " +
		"((num → num) → A) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀n:num. " +
			"∀B:real. " +
			"∀E:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀Y:(num → num → num). " +
			"∀ψ:(real → real). " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ρ:((num → num) → A). " +
			"    pulse_probe_model(q, n, B, E, Z, Y, ψ, R, D, ρ) ⇔ " +
			"    pulse_calculus(q, R, D) ∧ " +
			"    ring_homomorphism(signal_ring(digit_ring(q)), R, ρ) ∧ " +
			"    (∀x y:(num → num). " +
			"        x ∈ signal_ring(digit_ring(q)).carrier ∧ y ∈ signal_ring(digit_ring(q)).carrier ⇒ " +
			"        ((∀e:num. e ∈ E ⇒ x(e) = y(e)) ⇒ ρ(x) = ρ(y)) ∧ " +
			"        (∀U:set(num → real). held_polygon(E, Z, x, U) ⇒ D(ρ(x), plane_support(U)))) ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        D(ρ(λe:num. COND(e ∈ E, Y(e, i), 0)), " +
			"            λP:(num → real). pulse_taper(q, B, ψ, &0, P(0)) / B ^ 60))",
	},
})}

var PulseCongruenceDef = pulseCongruenceDefThm{family.Define(registry.DefEntry{
	Name: "PulseCongruenceDef",
	Key:  "prop_38de5d505377a75f",
	Deps: []registry.EntryLike{
		PulseGradeDef,
	},
	Const: "pulse_congruence",
	Type: "ring_ops(A) → " +
		"(A → ((num → real) → real) → bool) → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"A → " +
		"A → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀B:real. " +
			"∀A₀:real. " +
			"∀C₀:real. " +
			"∀i:num. " +
			"∀x:A. " +
			"∀y:A. " +
			"    pulse_congruence(R, D, B, A₀, C₀, i, x, y) ⇔ " +
			"    pulse_grade(R, D, B, A₀, C₀, i, &0, x) ∧ " +
			"    pulse_grade(R, D, B, A₀, C₀, i, &0, y) ∧ " +
			"    pulse_grade(R, D, B, A₀, C₀, i, &1 / B ^ 40, R.sub(x, y))",
	},
})}

var PulseLocalDef = pulseLocalDefThm{family.Define(registry.DefEntry{
	Name: "PulseLocalDef",
	Key:  "prop_d77e05908cd0d4ab",
	Deps: []registry.EntryLike{
		PulseAffineDef,
		PulseGradeDef,
		PulseProfileDef,
	},
	Const: "pulse_local",
	Type: "ring_ops(A) → " +
		"(A → ((num → real) → real) → bool) → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"A → " +
		"A → " +
		"set(num → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀B:real. " +
			"∀A₀:real. " +
			"∀C₀:real. " +
			"∀t:real. " +
			"∀i:num. " +
			"∀x:A. " +
			"∀y:A. " +
			"∀U:set(num → real). " +
			"    pulse_local(R, D, B, A₀, C₀, t, i, x, y, U) ⇔ " +
			"    x ∈ R.carrier ∧ " +
			"    wall_polygon(U) ∧ " +
			"    pulse_grade(R, D, B, A₀, C₀, i, &0, y) ∧ " +
			"    (∃h r:((num → real) → real). " +
			"        pulse_profile(h) ∧ " +
			"        pulse_profile(r) ∧ " +
			"        D(y, h) ∧ " +
			"        D(R.sub(x, y), r) ∧ " +
			"        (∀P:(num → real). " +
			"            digit_plane(P) ⇒ " +
			"            pulse_affine(B, A₀, C₀, i, P) ≤ B ^ 60 * h(P) ∧ " +
			"            (|P(0) / &i - t| ≤ &1 / (&2 * B ^ 3) ⇒ B ^ 4 ≤ B ^ 60 * r(P)) ∧ " +
			"            (B ^ 60 * h(P) < pulse_affine(B, A₀, C₀, i, P) + &1 / B ^ 40 ⇒ " +
			"                |P(0) / &i - t| < &1 / B ^ 15 ∧ " +
			"                &1 ≤ P(0) ∧ " +
			"                |P(1) / P(0)| < B ^ 130 ∧ " +
			"                plane_support(U, P) < pulse_affine(B, A₀, C₀, i, P) + &1 / B ^ 40 ∧ " +
			"                pulse_affine(B, A₀, C₀, i, P) + &1 / B ^ 40 ≤ B ^ 2)))",
	},
})}
