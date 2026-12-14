package erh_upper

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SensorIndependentDef = sensorIndependentDefThm{family.Define(registry.DefEntry{
	Name:  "SensorIndependentDef",
	Key:   "prop_ed90952a3266f477",
	Deps:  []registry.EntryLike{},
	Const: "sensor_independent",
	Type:  "set(num) → (num → complex) → ((num → real) → num → num → num) → bool",
	Equations: []string{
		"∀Z:set(num). ∀w:(num → complex). ∀W:((num → real) → num → num → num). " +
			"    sensor_independent(Z, w, W) ⇔ " +
			"    centered_labels(Z, W) ∧ " +
			"    (∀u:(num → real). ∀i:num. u ≠ digit_axis(&0) ⇒ W(u, i) = (λj:num. 0)) ∧ " +
			"    (∀i j:num. i ∈ Z ∧ j ∈ Z ∧ w(i) = w(j) ⇒ i = j)",
	},
})}

var SensorExactDef = sensorExactDefThm{family.Define(registry.DefEntry{
	Name:  "SensorExactDef",
	Key:   "prop_bb42cea1cd67539b",
	Deps:  []registry.EntryLike{},
	Const: "sensor_exact",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → complex) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀a:(num → complex). " +
			"∀Y:((num → real) → num → num → num). " +
			"    sensor_exact(E, V, a, Y) ⇔ " +
			"    centered_labels(E, Y) ∧ " +
			"    (∀u:(num → real). ∀i j:num. " +
			"        i ∈ E ∧ j ∈ E ⇒ " +
			"        (Y(u, i) = Y(u, j) ⇔ V(u, i) = V(u, j) ∧ (u = digit_axis(&1 / &100) ⇒ a(i) = a(j))))",
	},
})}

var SensorDecoderDef = sensorDecoderDefThm{family.Define(registry.DefEntry{
	Name:  "SensorDecoderDef",
	Key:   "prop_f7017498811ee77f",
	Deps:  []registry.EntryLike{},
	Const: "sensor_decoder",
	Type:  "set(complex) → num → bool",
	Equations: []string{
		"∀A:set(complex). ∀B:num. " +
			"    sensor_decoder(A, B) ⇔ " +
			"    ∃L:(num → (num → complex) → (num → complex) → complex). ∀x y z:(num → complex). " +
			"        image(x, {i:num | i < B}) ⊆ A ∧ image(y, {i:num | i < B}) ⊆ A ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {c:num | 1 ≤ c ∧ c ≤ B * card(A) + 1}, " +
			"            λc:num. " +
			"                L(c, " +
			"                    λi:num. " +
			"                        COND(i < B, z(i) + complex_of_real(&c) * x(i), complex_of_real(&0)), " +
			"                    λi:num. COND(i < B, y(i), complex_of_real(&0)))) = " +
			"        COND(∀i:num. i < B ⇒ x(i) = y(i), complex_of_real(&1), complex_of_real(&0))",
	},
})}

var AngularLowDef = angularLowDefThm{family.Define(registry.DefEntry{
	Name:  "AngularLowDef",
	Key:   "prop_bf92abaaff4b7649",
	Deps:  []registry.EntryLike{},
	Const: "angular_low",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → (num → complex)) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"real → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → (num → complex)). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀τ:real. " +
			"∀ω:real. " +
			"∀M:real. " +
			"    angular_low(K, q, b, m, C, n, E, V, D, x, h, t, v, U, B, τ, ω, M) ⇔ " +
			"    finite(D) ∧ " +
			"    card(D) ≤ n * m ^ C ∧ " +
			"    (∀i:num. " +
			"        i ∈ D ⇒ " +
			"        &0 ≤ h(i) ∧ " +
			"        &0 < t(i) ∧ " +
			"        &0 < v(i) ∧ " +
			"        v(i) ≤ &m ^ C ∧ " +
			"        &1 / t(i) ≤ &m ^ C ∧ " +
			"        fundamental_band(q, B(i)) ∧ " +
			"        card(B(i)) ≤ m ^ C ∧ " +
			"        (∀a:real. a ∈ band_points(B(i)) ⇒ t(i) ≤ a) ∧ " +
			"        finite(U(i)) ∧ " +
			"        U(i) ≠ ∅ ∧ " +
			"        (∀u:(num → real). u ∈ U(i) ⇒ digit_plane(u) ∧ label_holds(E, V, u, x(i))) ∧ " +
			"        (∀e:num. e ∈ E ⇒ integral_width(K, x(i, e), h(i)))) ∧ " +
			"    real_sum(D, " +
			"        λi:num. " +
			"            (&1 + h(i)) / " +
			"            (t(i) * v(i)) * " +
			"            (plane_width(U(i) ∪ {digit_axis(τ * v(i))}) - plane_width(U(i)))) ≤ " +
			"    M * &n * real_rpow((&m ^ 2 * &b ^ 100), &1 - ω)",
	},
})}

var AngularAdmissibleDef = angularAdmissibleDefThm{family.Define(registry.DefEntry{
	Name: "AngularAdmissibleDef",
	Key:  "prop_a86fec41cdde66bf",
	Deps: []registry.EntryLike{
		AngularLowDef,
	},
	Const: "angular_admissible",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"num → " +
		"set(prod(real, real)) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → (num → complex)) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"(num → (num → complex)) → " +
		"real → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → (num → complex)). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀y:(num → (num → complex)). " +
			"∀τ:real. " +
			"∀ω:real. " +
			"∀M:real. " +
			"    angular_admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y, τ, ω, M) ⇔ " +
			"    0 < n ∧ " +
			"    centered_labels(E, V) ∧ " +
			"    angular_low(K, q, b, m, C, n, E, V, D, x, h, t, v, U, B, τ, ω, M) ∧ " +
			"    (∀a e:num. " +
			"        a < n ∧ e ∈ E ⇒ " +
			"        integral_width(K, y(a, e), &m * digit_cost(K, q) + &C * real_sqrt(log(&m)))) ∧ " +
			"    (∀k:field_ops(num → real). " +
			"    ∀A:ring_ops(num → real). " +
			"    ∀ι:((num → real) → (num → real)). " +
			"    ∀S:(num → (num → real) → set((num → real) → real)). " +
			"    ∀ρ:(complex → num → real). " +
			"    ∀φ:((num → num → real) → num → real). " +
			"    ∀l:real. " +
			"    ∀a:num. " +
			"    ∀P:((num → real) → real). " +
			"        tag_test(K, q, m, I, E, V, D, x, v, B, k, A, ι, S, ρ, φ, l) ∧ " +
			"        a < n ∧ " +
			"        P(digit_axis(&1)) = momentum_bound(&1) ⇒ " +
			"        P ∉ S(m, φ(λe:num. ρ(y(a, e)))))",
	},
})}

var SensorCatalystDef = sensorCatalystDefThm{family.Define(registry.DefEntry{
	Name:  "SensorCatalystDef",
	Key:   "prop_9c07e2202f941ba6",
	Deps:  []registry.EntryLike{},
	Const: "sensor_catalyst",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → " +
		"(num → real) → " +
		"(num → complex) → " +
		"set(num) → " +
		"(num → complex) → " +
		"((num → real) → num → num → num) → " +
		"real → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))). " +
			"∀z:(num → real). " +
			"∀a:(num → complex). " +
			"∀Z:set(num). " +
			"∀w:(num → complex). " +
			"∀W:((num → real) → num → num → num). " +
			"∀M:real. " +
			"∀C:(num → real). " +
			"    sensor_catalyst(H, S, z, a, Z, w, W, M, C) ⇔ " +
			"    ∃T:prod(set(prod(num, (num → real))), " +
			"            set(prod((num → (num → num) → complex), (num → real)))). " +
			"    ∃N:num. " +
			"    ∃i:(num → num). " +
			"    ∃f:(num → ((num → real) → real)). " +
			"    ∃D:(num → real). " +
			"        tag_extra(H, W, Z, (∅, ∅), T, N, λj:num. tag_label(Z, w), f, D) ∧ " +
			"        (∀j:num. " +
			"            j < N ⇒ " +
			"            i(j) ∈ sensor_rows(S) ∧ " +
			"            sensor_input(S, i(j)) = a ∧ " +
			"            (∀k:num. k ∈ fst(S) ∧ sensor_row(S, k) = i(j) ⇒ |sensor_slope(S, k)| ≤ M) ∧ " +
			"            (∀X:(num → real). " +
			"                digit_plane(X) ⇒ f(j, X) = min(sensor_tent(S, z, i(j), X(0)), X(0) / &100))) ∧ " +
			"        (∀t:num. " +
			"            0 < t ⇒ " +
			"            C(t) = " +
			"            sup(tag_scores(H, " +
			"                    Z, " +
			"                    W, " +
			"                    T, " +
			"                    (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"                    &t)) - " +
			"            D(t))",
	},
})}
