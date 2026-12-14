package sensor_boost

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SensorEligibleDef = sensorEligibleDefThm{family.Define(registry.DefEntry{
	Name:  "SensorEligibleDef",
	Key:   "prop_cc1bef7263eaba19",
	Deps:  []registry.EntryLike{},
	Const: "sensor_eligible",
	Type:  "set(prod(real, real)) → num → real → real → bool",
	Equations: []string{
		"∀I:set(prod(real, real)). ∀p:num. ∀ρ:real. ∀s:real. " +
			"    sensor_eligible(I, p, ρ, s) ⇔ &0 < s ∧ (∃l:real. l ∈ band_points(I) ∧ |log(&p * s / l)| ≤ ρ)",
	},
})}

var SensorPrimeDef = sensorPrimeDefThm{family.Define(registry.DefEntry{
	Name:  "SensorPrimeDef",
	Key:   "prop_d2a2c4712de38e44",
	Deps:  []registry.EntryLike{},
	Const: "sensor_prime",
	Type:  "field_ops(complex) → num → num → set(complex) → (complex → num) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀m:num. ∀l:num. ∀P:set(complex). ∀πq:(complex → num). " +
			"    sensor_prime(K, m, l, P, πq) ⇔ " +
			"    nf_split(K, l) ∧ " +
			"    &m ^ 2 ≤ log(&l) ∧ " +
			"    log(&l) ≤ &2 * &m ^ 2 ∧ " +
			"    P ∈ nf_above(K, l) ∧ " +
			"    nf_e(K, P) = 1 ∧ " +
			"    nf_f(K, P) = 1 ∧ " +
			"    ring_homomorphism(nf_integers(K), digit_ring(l), πq) ∧ " +
			"    {x:complex | x ∈ nf_integers(K).carrier ∧ πq(x) = 0} = P",
	},
})}

var SensorReachesDef = sensorReachesDefThm{family.Define(registry.DefEntry{
	Name:  "SensorReachesDef",
	Key:   "prop_311d75fbd5708819",
	Deps:  []registry.EntryLike{},
	Const: "sensor_reaches",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → complex) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀w:(num → complex). " +
			"∀s:real. " +
			"∀a:real. " +
			"    sensor_reaches(S, z, w, s, a) ⇔ " +
			"    ∃i:num. i ∈ sensor_rows(S) ∧ sensor_input(S, i) = w ∧ a ≤ sensor_tent(S, z, i, s)",
	},
})}

var SensorPeriodDef = sensorPeriodDefThm{family.Define(registry.DefEntry{
	Name:  "SensorPeriodDef",
	Key:   "prop_6dc496fd0e3d0ee1",
	Deps:  []registry.EntryLike{},
	Const: "sensor_period",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → complex) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀w:(num → complex). " +
			"∀l:num. " +
			"∀D:real. " +
			"    sensor_period(S, z, w, l, D) ⇔ " +
			"    ∃A:set(real). " +
			"        compact_in(real_topology, A) ∧ " +
			"        (∀s:real. &0 < s ⇒ ∃j:int. s * real_zpow(&l, j) ∈ A) ∧ " +
			"        (∀s:real. " +
			"            s ∈ A ⇒ " +
			"            &0 < s ∧ " +
			"            ∃i:num. " +
			"                i ∈ sensor_rows(S) ∧ " +
			"                sensor_input(S, i) = w ∧ " +
			"                s / &100 ≤ sensor_tent(S, z, i, s) ∧ " +
			"                (∀k:num. k ∈ fst(S) ∧ sensor_row(S, k) = i ⇒ |sensor_slope(S, k)| ≤ D))",
	},
})}

var SensorCoreDef = sensorCoreDefThm{family.Define(registry.DefEntry{
	Name:  "SensorCoreDef",
	Key:   "prop_6fbe8ffb593b47b9",
	Deps:  []registry.EntryLike{},
	Const: "sensor_core",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → complex) → " +
		"real → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀w:(num → complex). " +
			"∀d:real. " +
			"∀r:real. " +
			"∀s:real. " +
			"    sensor_core(S, z, w, d, r, s) ⇔ " +
			"    &0 < s ∧ " +
			"    (∃i:num. " +
			"        i ∈ sensor_rows(S) ∧ " +
			"        sensor_input(S, i) = w ∧ " +
			"        sensor_cut(S, z, i, s / &2) ∧ " +
			"        (∀a:real. " +
			"            &0 < a ⇒ " +
			"            sensor_tent(S, z, i, a) < &11 * d * a / &10 ∧ " +
			"            (|log(a / s)| ≤ r ⇒ &4 * d * a / &5 < sensor_tent(S, z, i, a)) ∧ " +
			"            sensor_tent(S, z, i, a) ≤ s))",
	},
})}

var SensorLowDef = sensorLowDefThm{family.Define(registry.DefEntry{
	Name: "SensorLowDef",
	Key:  "prop_fedab6b0a3a2669b",
	Deps: []registry.EntryLike{
		SensorReachesDef,
	},
	Const: "sensor_low",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(num) → " +
		"(num → (num → complex)) → " +
		"(num → real) → " +
		"(num → set(prod(real, real))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀D:set(num). " +
			"∀x:(num → (num → complex)). " +
			"∀v:(num → real). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀ρ:real. " +
			"    sensor_low(S, z, D, x, v, B, ρ) ⇔ " +
			"    &0 < ρ ∧ " +
			"    (∀i:num. ∀s l:real. " +
			"        i ∈ D ∧ &0 < s ∧ l ∈ band_points(B(i)) ∧ |log(s / l)| ≤ ρ ⇒ " +
			"        sensor_reaches(S, z, x(i), s, v(i) * s))",
	},
})}

var SensorCoresDef = sensorCoresDefThm{family.Define(registry.DefEntry{
	Name: "SensorCoresDef",
	Key:  "prop_b64c8a72d07fa6a5",
	Deps: []registry.EntryLike{
		SensorCoreDef,
	},
	Const: "sensor_cores",
	Type: "prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"permutation(complex) → " +
		"(num → (num → complex)) → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"set(real) → " +
		"bool",
	Equations: []string{
		"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀n:num. " +
			"∀g:permutation(complex). " +
			"∀y:(num → (num → complex)). " +
			"∀b:num. " +
			"∀m:num. " +
			"∀d:real. " +
			"∀r:real. " +
			"∀F:set(real). " +
			"    sensor_cores(S, z, n, g, y, b, m, d, r, F) ⇔ " +
			"    finite(F) ∧ " +
			"    &0 < r ∧ " +
			"    r < log(&2) ∧ " +
			"    (∀s:real. " +
			"        s ∈ F ⇒ " +
			"        &0 < s ∧ " +
			"        s ≤ &b / (&m ^ 2 * &b ^ 100) ∧ " +
			"        (∀a:num. a < n ⇒ sensor_core(S, z, (λe:num. permutation_map(g, y(a, e))), d, r, s))) ∧ " +
			"    (∀s t:real. s ∈ F ∧ t ∈ F ∧ s ≠ t ⇒ &2 * r < |log(s / t)|)",
	},
})}

var SensorSourcesDef = sensorSourcesDefThm{family.Define(registry.DefEntry{
	Name:  "SensorSourcesDef",
	Key:   "prop_c5cf4e56f33ccb12",
	Deps:  []registry.EntryLike{},
	Const: "sensor_sources",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(prod(real, real)) → " +
		"permutation(complex) → " +
		"set(real) → " +
		"real → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(num) → " +
		"set(set(complex)) → " +
		"(set(complex) → num → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀g:permutation(complex). " +
			"∀F:set(real). " +
			"∀r:real. " +
			"∀T:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀u:(num → real). " +
			"∀J:set(num). " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"    sensor_sources(K, m, I, g, F, r, T, u, J, L, a) ⇔ " +
			"    ∀i:num. " +
			"        i ∈ J ∧ sensor_live(T, u, i) ⇒ " +
			"        ∃t:real. " +
			"            sensor_active(T, u, i, t) ∧ " +
			"            (∀P:set(complex). " +
			"                P ∈ L ∧ 0 < a(P, i) ⇒ " +
			"                (a(P, i) = m ∧ " +
			"                    &nf_below(K, P) * t ∈ band_points(I) ∧ " +
			"                    nf_unramified(K, nf_below(K, P)) ∧ " +
			"                    (∀u₁₁:complex. " +
			"                        u₁₁ ∈ nf_integers(K).carrier ⇒ " +
			"                        permutation_map(nf_group(K).inv(g), u₁₁) - " +
			"                        monoid_pow(complex_mul, complex_of_real(&1), u₁₁, nf_below(K, P)) ∈ " +
			"                        P)) ∨ " +
			"                (a(P, i) = 1 ∧ " +
			"                    nf_split(K, nf_below(K, P)) ∧ " +
			"                    (∃u₁:real. u₁ ∈ F ∧ |log(&nf_below(K, P) * t / u₁)| ≤ r / &2)))",
	},
})}

var SensorWideDef = sensorWideDefThm{family.Define(registry.DefEntry{
	Name:  "SensorWideDef",
	Key:   "prop_12749d6d1f5ea435",
	Deps:  []registry.EntryLike{},
	Const: "sensor_wide",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"(num → complex) → " +
		"set(real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀w:(num → complex). " +
			"∀A:set(real). " +
			"    sensor_wide(K, v, E, V, S, z, m, p, w, A) ⇔ " +
			"    ∀ε:real. " +
			"        &0 < ε ⇒ " +
			"        ∃Z:prod(set(prod(num, (num → real))), " +
			"                set(prod((num → (num → num) → complex), (num → real)))). " +
			"        ∃d:real. " +
			"        ∃f:((num → real) → real). " +
			"            tag_path(tensor_valuation_ring(K, v), E, V, sensor_system(E, S, z), Z, d) ∧ " +
			"            d ≤ ε ∧ " +
			"            tag_valid(tensor_valuation_ring(K, v), E, V, Z, m, p, tag_label(E, w), m, f) ∧ " +
			"            (∀Q:((num → real) → real). ∀s:real. " +
			"                momentum(Q) ∧ s ∈ A ∧ Q(digit_axis(&1)) = momentum_bound(s) ⇒ " +
			"                tag_above(f, Q, &3 * s / &4))",
	},
})}

var SensorSeedDef = sensorSeedDefThm{family.Define(registry.DefEntry{
	Name: "SensorSeedDef",
	Key:  "prop_cdf7b173d187ee23",
	Deps: []registry.EntryLike{
		SensorLowDef,
	},
	Const: "sensor_seed",
	Type: "field_ops(complex) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → (num → complex)) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → (num → complex)). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀ρ:real. " +
			"    sensor_seed(K, H, q, b, m, n, E, V, D, x, v, U, B, S, z, ρ) ⇔ " +
			"    sensor_data(K, E, S, z) ∧ " +
			"    sensor_low(S, z, D, x, v, B, ρ) ∧ " +
			"    sensor_charged(K, H, E, V, S, z, &n * &m ^ 2 * &b ^ 60) ∧ " +
			"    sensor_bar(H, E, V, S, z) ≤ " +
			"    H(label_tensor(field_ring(K), E, V)) + low_charge(q, D, v, U) + &n",
	},
})}

var SensorBoostStepDef = sensorBoostStepDefThm{family.Define(registry.DefEntry{
	Name: "SensorBoostStepDef",
	Key:  "prop_3989b30a7a1e7651",
	Deps: []registry.EntryLike{
		SensorCoreDef,
		SensorSourcesDef,
	},
	Const: "sensor_boost_step",
	Type: "field_ops(complex) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"num → " +
		"permutation(complex) → " +
		"(num → (num → complex)) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"set(real) → " +
		"real → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀n:num. " +
			"∀g:permutation(complex). " +
			"∀y:(num → (num → complex)). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀F:set(real). " +
			"∀Dp:real. " +
			"∀r:real. " +
			"∀s:real. " +
			"    sensor_boost_step(K, H, q, m, I, n, g, y, E, V, S, z, F, Dp, r, s) ⇔ " +
			"    ∃T:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"    ∃u:(num → real). " +
			"    ∃A₁:real. " +
			"    ∃J:set(num). " +
			"    ∃Pset:set(set(complex)). " +
			"    ∃a:(set(complex) → num → num). " +
			"        sensor_data(K, E, T, u) ∧ " +
			"        sensor_extends(S, z, T, u) ∧ " +
			"        sensor_charged(K, H, E, V, T, u, A₁) ∧ " +
			"        sensor_bar(H, E, V, T, u) ≤ " +
			"        sensor_bar(H, E, V, S, z) + &9 * &n * exp(-(r * &card(F) / (&8 * &nf_degree(K)))) ∧ " +
			"        J = fst(T) ∖ fst(S) ∧ " +
			"        card(sensor_rows(sensor_part(T, J))) = n ∧ " +
			"        sensor_cover(K, E, V, T, u, J, m, Pset, a) ∧ " +
			"        sensor_sources(K, m, I, g, F, r, T, u, J, Pset, a) ∧ " +
			"        (∀i:num. " +
			"            i ∈ J ∧ sensor_live(T, u, i) ⇒ " +
			"            &m * digit_cost(K, q) - &1 + r * &card(F) / (&2 * &nf_degree(K)) ≤ " +
			"            sensor_gain(K, Pset, a, i)) ∧ " +
			"        (∀i:num. " +
			"            i < n ⇒ " +
			"            sensor_core(sensor_part(T, J), u, (λe:num. permutation_map(g, y(i, e))), Dp, r, s))",
	},
})}
