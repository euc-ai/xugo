package digit_clock

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ClockCellDef = clockCellDefThm{family.Define(registry.DefEntry{
	Name:  "ClockCellDef",
	Key:   "prop_ac0e0f66c47513fb",
	Deps:  []registry.EntryLike{},
	Const: "clock_cell",
	Type:  "(num → real) → num → (num → real) → bool",
	Equations: []string{
		"∀θ:(num → real). ∀i:num. ∀p:(num → real). " +
			"    clock_cell(θ, i, p) ⇔ " +
			"    ∃r s:real. θ(i) < r ∧ r < θ(i + 1) ∧ &0 < s ∧ p = (λj:num. s * polar_direction(r, j))",
	},
})}

var PeelProfileDef = peelProfileDefThm{family.Define(registry.DefEntry{
	Name:  "PeelProfileDef",
	Key:   "prop_ce046a004ba82475",
	Deps:  []registry.EntryLike{},
	Const: "peel_profile",
	Type:  "prod(real, real) → prod(real, real) → (num → real) → real",
	Equations: []string{
		"∀A:prod(real, real). ∀Y:prod(real, real). ∀p:(num → real). " +
			"    peel_profile(A, Y, p) = max(&10 * ((p(1) - snd(A) * p(0)) / (fst(Y) - snd(A))), &0)",
	},
})}

var ClockIndexDef = clockIndexDefThm{family.Define(registry.DefEntry{
	Name:  "ClockIndexDef",
	Key:   "prop_f85b288edcc5a16b",
	Deps:  []registry.EntryLike{},
	Const: "clock_index",
	Type:  "num → num → num → num → num",
	Equations: []string{
		"∀s:num. ∀i:num. ∀j:num. ∀l:num. " +
			"    clock_index(s, i, j, l) = num_pair(num_pair(s, i), num_pair(j, l))",
	},
})}

var FiniteFrequencyDef = finiteFrequencyDefThm{family.Define(registry.DefEntry{
	Name:  "FiniteFrequencyDef",
	Key:   "prop_af58957fa4c04faf",
	Deps:  []registry.EntryLike{},
	Const: "finite_frequency",
	Type:  "(num → real) → ((num → real) → real) → bool",
	Equations: []string{
		"∀p:(num → real). ∀X:((num → real) → real). " +
			"    finite_frequency(p, X) ⇔ " +
			"    digit_plane(p) ∧ " +
			"    (∀v:(num → real). digit_plane(v) ⇒ X(v) = momentum_bound(p(0) * v(0) + p(1) * v(1)))",
	},
})}

var ClockProgramDef = clockProgramDefThm{family.Define(registry.DefEntry{
	Name:  "ClockProgramDef",
	Key:   "prop_bf7435369333d1d0",
	Deps:  []registry.EntryLike{},
	Const: "clock_program",
	Type:  "num → num → num → num → num → (num → real) → real → (num → num → num) → num → bool",
	Equations: []string{
		"∀N:num. ∀B:num. ∀k:num. ∀D:num. ∀m:num. ∀t:(num → real). ∀a:real. ∀f:(num → num → num). ∀r:num. " +
			"    clock_program(N, B, k, D, m, t, a, f, r) ⇔ " +
			"    clock_tree(N, B, f, r) ∧ " +
			"    clock_homogeneous(f, r, D) ∧ " +
			"    (∃l w d c:(num → num). ∃P:set(num). " +
			"        clock_metrics(B, t, a, f, r, l, w, d, c, P) ∧ " +
			"        d(r) ≤ 2 * k ∧ " +
			"        c(r) ≤ D - m ∧ " +
			"        &l(r) ≤ exp(&B ^ 30) ∧ " +
			"        &w(r) ≤ exp(&m * &B ^ 30) ∧ " +
			"        r ∈ P) ∧ " +
			"    (∀j:num. j < r ⇒ ∃!i:num. j < i ∧ i ≤ r ∧ 2 ≤ f(i, 0) ∧ (j = f(i, 1) ∨ j = f(i, 2))) ∧ " +
			"    (∀i:num. i ≤ r ∧ 2 ≤ f(i, 0) ⇒ f(i, 1) ≠ f(i, 2))",
	},
})}

var ClockGridDef = clockGridDefThm{family.Define(registry.DefEntry{
	Name: "ClockGridDef",
	Key:  "prop_35fe7e898b90d9fb",
	Deps: []registry.EntryLike{
		ClockCellDef,
		PeelProfileDef,
	},
	Const: "clock_grid",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"set(num → real) → " +
		"num → " +
		"(num → real) → " +
		"(num → real) → " +
		"set(num) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀m:num. " +
			"∀B:num. " +
			"∀k:num. " +
			"∀D:num. " +
			"∀a:real. " +
			"∀c:real. " +
			"∀M:real. " +
			"∀A:prod(real, real). " +
			"∀Y:prod(real, real). " +
			"∀O:prod(real, real). " +
			"∀U:set(num → real). " +
			"∀N:num. " +
			"∀θ:(num → real). " +
			"∀t:(num → real). " +
			"∀G:set(num). " +
			"    clock_grid(q, m, B, k, D, a, c, M, A, Y, O, U, N, θ, t, G) ⇔ " +
			"    clock_parameters(q, m, B, k, D, a, c) ∧ " +
			"    &1000 * &q ≤ M ∧ " +
			"    M ≤ exp(&B) ∧ " +
			"    packet_ratios(q, M, A, Y, O) ∧ " +
			"    (∀i:num. ∀p:(num → real). " +
			"        i < N ∧ digit_plane(p) ∧ clock_cell(θ, i, p) ∧ &0 < peel_profile(A, Y, p) ⇒ " +
			"        |t(i) - min(&1 + &3 / &q, max(&1 - &1 / &q, &10 * p(0) / peel_profile(A, Y, p)))| ≤ " +
			"        a / &100) ∧ " +
			"    angular_cuts(N, θ) ∧ " +
			"    &N ≤ exp(&B ^ 4) ∧ " +
			"    G ⊆ {ν:num | ν < N} ∧ " +
			"    wall_polygon(U) ∧ " +
			"    (∀i j:num. i < N ∧ j < N ⇒ t(i) - t(j) ≤ &4 / &q) ∧ " +
			"    (∀p:(num → real). " +
			"        digit_plane(p) ⇒ " +
			"        peel_profile(A, Y, p) ≤ plane_support(U, p) ∧ " +
			"        (¬packet_sector(A, p) ⇒ (&m * M) ^ 60 * ‖p‖_2 ≤ plane_support(U, p)) ∧ " +
			"        (∀i:num. " +
			"            i < N ∧ clock_cell(θ, i, p) ⇒ " +
			"            (i ∈ G ⇔ packet_sector(O, p)) ∧ " +
			"            (i ∈ G ⇒ p(0) ≤ peel_profile(A, Y, p)) ∧ " +
			"            (∀j:num. ∀r:(num → real). " +
			"                j < N ∧ digit_plane(r) ∧ clock_cell(θ, j, vec_add(real_add, p, r)) ⇒ " +
			"                (packet_sector(Y, p) ∧ j ∈ G ⇒ &2 * &k * a ≤ t(j) - t(i)) ∧ " +
			"                (a ≤ t(j) - t(i) ⇒ " +
			"                    peel_profile(A, Y, vec_add(real_add, p, r)) ≤ " +
			"                    max(plane_support(U, r), (&m * M) ^ 40 * r(0))))))",
	},
})}

var ClockWallDef = clockWallDefThm{family.Define(registry.DefEntry{
	Name: "ClockWallDef",
	Key:  "prop_40c209774e4d6eaf",
	Deps: []registry.EntryLike{
		ClockCellDef,
	},
	Const: "clock_wall",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → complex) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀y:(num → complex). " +
			"∀θ:(num → real). " +
			"∀i:num. " +
			"∀Z:real. " +
			"    clock_wall(E, V, y, θ, i, Z) ⇔ " +
			"    ∃U:set(num → real). " +
			"        held_polygon(E, V, y, U) ∧ " +
			"        (∀p:(num → real). " +
			"            digit_plane(p) ∧ ¬clock_cell(θ, i, p) ⇒ Z * ‖p‖_2 ≤ plane_support(U, p))",
	},
})}

var ClockSetupDef = clockSetupDefThm{family.Define(registry.DefEntry{
	Name: "ClockSetupDef",
	Key:  "prop_62cf1f3e72242cae",
	Deps: []registry.EntryLike{
		ClockGridDef,
		ClockIndexDef,
	},
	Const: "clock_setup",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(complex) → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"((num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → bool) → " +
		"(num → num → num → num) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"(num → set(num → real)) → " +
		"(num → num) → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → set(num)) → " +
		"(num → complex) → " +
		"(num → num → num → num → complex) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X:set(num). " +
			"∀T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x:(num → num → num → complex). " +
			"∀y:(num → num → num → complex). " +
			"∀u:(num → num → num → complex). " +
			"∀Ix:(num → prod(real, real)). " +
			"∀Iy:(num → prod(real, real)). " +
			"∀Iu:(num → prod(real, real)). " +
			"∀B:num. " +
			"∀k:num. " +
			"∀D:num. " +
			"∀a:real. " +
			"∀c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ:(num → num → real). " +
			"∀t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad:(num → num → complex). " +
			"∀low:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"    clock_setup(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu, " +
			"        B, " +
			"        k, " +
			"        D, " +
			"        a, " +
			"        c, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        z, " +
			"        U, " +
			"        N, " +
			"        θ, " +
			"        t, " +
			"        G, " +
			"        α, " +
			"        bit, " +
			"        I, " +
			"        pad, " +
			"        low, " +
			"        h, " +
			"        τ, " +
			"        Y, " +
			"        A, " +
			"        Z) ⇔ " +
			"    split_projection(E, V, L, W, p) ∧ " +
			"    &0 ≤ z ∧ " +
			"    (∀r:num. " +
			"        r ∈ T ⇒ " +
			"        clock_grid(q, " +
			"            m, " +
			"            B, " +
			"            k, " +
			"            D, " +
			"            a, " +
			"            c, " +
			"            M, " +
			"            Ix(idx(r)), " +
			"            Iy(r), " +
			"            Iu(r), " +
			"            U(idx(r)), " +
			"            N(r), " +
			"            θ(r), " +
			"            t(r), " +
			"            G(r))) ∧ " +
			"    (∀j:num. j < B ^ 3 ⇒ integral_width(K, α(j), &B ^ 2)) ∧ " +
			"    (∀s i:num. " +
			"        s ∈ X ∧ i < n ⇒ " +
			"        (∀j:num. " +
			"            j < B ^ 3 ⇒ " +
			"            held_polygon(L, W, bit(s, i, j), U(s)) ∧ " +
			"            (∀e:num. " +
			"                e ∈ L ⇒ " +
			"                bit(s, i, j, e) = complex_of_real(&0) ∨ " +
			"                bit(s, i, j, e) = complex_of_real(&1))) ∧ " +
			"        (∃y₁:(num → num → complex). ∃r:num. " +
			"            (∀e:num. " +
			"                e ∈ L ⇒ " +
			"                x(s, i, p(e)) = " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {ν:num | ν < B ^ 3}, " +
			"                    λj:num. α(j) * bit(s, i, j, e)) + " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {ν:num | ν < r}, " +
			"                    λj:num. y₁(j, e))) ∧ " +
			"            (∀j:num. " +
			"                j < r ⇒ " +
			"                (∀e:num. e ∈ L ⇒ y₁(j, e) ∈ nf_integers(K).carrier) ∧ " +
			"                (∃V₀:set(num → real). " +
			"                    held_polygon(L, W, y₁(j), V₀) ∧ " +
			"                    (∀P₀:(num → real). " +
			"                        digit_plane(P₀) ⇒ M ^ 10 * ‖P₀‖_2 ≤ plane_support(V₀, P₀)))))) ∧ " +
			"    I = " +
			"    {r:num | ∃s i j l:num. s ∈ X ∧ i < n ∧ j < B ^ 3 ∧ l < B ∧ r = clock_index(s, i, j, l)} ∧ " +
			"    (∀s i j l:num. " +
			"        s ∈ X ∧ i < n ∧ j < B ^ 3 ∧ l < B ⇒ " +
			"        Y(clock_index(s, i, j, l)) = U(s) ∧ " +
			"        held_polygon(L, W, pad(clock_index(s, i, j, l)), U(s)) ∧ " +
			"        (∀e:num. " +
			"            e ∈ L ⇒ " +
			"            pad(clock_index(s, i, j, l), e) = rep(1, red(1, pad(clock_index(s, i, j, l), e))) ∧ " +
			"            integral_width(K, pad(clock_index(s, i, j, l), e), &B ^ 2) ∧ " +
			"            low(clock_index(s, i, j, l), e) = " +
			"            β(B ^ 400) * bit(s, i, j, e) + pad(clock_index(s, i, j, l), e))) ∧ " +
			"    (∀e:num. ∀f:(num → num). " +
			"        e ∈ E ∧ (∀i:num. i ∈ I ⇒ f(i) < q) ⇒ " +
			"        ∃j:num. j ∈ L ∧ p(j) = e ∧ (∀i:num. i ∈ I ⇒ pad(i, j) = rep(1, f(i)))) ∧ " +
			"    low_ok(K, q, b, m, 100 * (C + 1), n, L, W, I, low, h, τ, λi:num. (&m * M) ^ 40, Y, A) ∧ " +
			"    real_sum(I, " +
			"        λi:num. " +
			"            (&1 + h(i)) / " +
			"            τ(i) * " +
			"            ((plane_width(Y(i) ∪ {digit_axis(&2 * (&m * M) ^ 40)}) - plane_width(Y(i))) / " +
			"                (&m * M) ^ 40)) ≤ " +
			"    &n * &m * &b ^ 10 ∧ " +
			"    (∀r:real. " +
			"        &1 / &b ≤ r ∧ r ≤ &b ⇒ " +
			"        ∃l:num. " +
			"            l < B ∧ " +
			"            (∀ξ:real. " +
			"                a / &4 ≤ ξ ∧ ξ ≤ &8 * c ⇒ " +
			"                &1 < (&m * M) ^ 40 * ξ ∧ " +
			"                (∀s i j:num. " +
			"                    s ∈ X ∧ i < n ∧ j < B ^ 3 ⇒ " +
			"                    ∃δ:real. " +
			"                        &0 < δ ∧ " +
			"                        (∀w₀:real. " +
			"                            |w₀ - r * ξ| < δ ⇒ " +
			"                            w₀ ∈ band_points(A(clock_index(s, i, j, l))))))) ∧ " +
			"    output_labels(L, W, I, low, λi:num. (&m * M) ^ 40, 0, low, red(1), Z) ∧ " +
			"    signal_price(field_ring(K), H, E, V) + z ≤ signal_price(field_ring(K), H, L, W) ∧ " +
			"    signal_price(field_ring(K), H, L, W) ≤ " +
			"    signal_price(field_ring(K), H, E, V) + z + &n / &m ^ 200 ∧ " +
			"    signal_price(digit_ring(q), J, E, V) + z + low_charge(q, I, λi:num. (&m * M) ^ 40, Y) ≤ " +
			"    signal_price(digit_ring(q), J, L, Z) ∧ " +
			"    signal_price(digit_ring(q), J, L, Z) ≤ " +
			"    signal_price(digit_ring(q), J, E, V) + " +
			"    z + " +
			"    low_charge(q, I, λi:num. (&m * M) ^ 40, Y) + " +
			"    &n / &m ^ 200 ∧ " +
			"    read_cost(digit_ring(q), " +
			"        J, " +
			"        cyclic_power_group(q, n), " +
			"        E, " +
			"        V, " +
			"        λe:num. λi:num. COND(i < n, red(1, o(i, e)), 0), " +
			"        λP₀:(num → real). (&1 / real_sqrt(digit_precision(m, b, d))) * F(P₀)) ≤ " +
			"    read_cost(digit_ring(q), " +
			"        J, " +
			"        cyclic_power_group(q, n), " +
			"        L, " +
			"        Z, " +
			"        λe:num. λi:num. COND(i < n, red(1, o(i, p(e))), 0), " +
			"        λP₀:(num → real). (&1 / real_sqrt(digit_precision(m, b, d))) * F(P₀)) + " +
			"    &n / &m ^ 200",
	},
})}

var ClockTraceDef = clockTraceDefThm{family.Define(registry.DefEntry{
	Name: "ClockTraceDef",
	Key:  "prop_3e6fb96f7eb51c3b",
	Deps: []registry.EntryLike{
		ClockProgramDef,
		ClockWallDef,
	},
	Const: "clock_trace",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → real) → " +
		"(num → real) → " +
		"set(num) → " +
		"real → " +
		"real → " +
		"real → " +
		"(num → complex) → " +
		"(num → num → complex) → " +
		"(num → num → num) → " +
		"num → " +
		"(num → num → num → num → complex) → " +
		"(num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:num. " +
			"∀k:num. " +
			"∀D:num. " +
			"∀m:num. " +
			"∀N:num. " +
			"∀θ:(num → real). " +
			"∀t:(num → real). " +
			"∀G:set(num). " +
			"∀a:real. " +
			"∀M:real. " +
			"∀η:real. " +
			"∀y:(num → complex). " +
			"∀T:(num → num → complex). " +
			"∀f:(num → num → num). " +
			"∀r:num. " +
			"∀X:(num → num → num → num → complex). " +
			"∀z:(num → complex). " +
			"    clock_trace(K, E, V, B, k, D, m, N, θ, t, G, a, M, η, y, T, f, r, X, z) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    clock_program(N, B, k, D, m, t, a, f, r) ∧ " +
			"    (∀e:num. " +
			"        e ∈ E ⇒ " +
			"        y(e) = " +
			"        module_sum(complex_add, complex_of_real(&0), {ν:num | ν < N}, λj:num. X(r, 0, j, e)) ∧ " +
			"        z(e) = module_sum(complex_add, complex_of_real(&0), G, λj:num. X(r, 1, j, e)) ∧ " +
			"        integral_width(K, z(e), (&(D - m) * η + &m * &B ^ 200))) ∧ " +
			"    (∀i j:num. " +
			"        i ≤ r ∧ j < N ⇒ " +
			"        clock_wall(E, V, X(i, 0, j), θ, j, (&m * M) ^ 60) ∧ " +
			"        clock_wall(E, V, X(i, 1, j), θ, j, (&m * M) ^ 60) ∧ " +
			"        (f(i, 0) = 1 ⇒ clock_wall(E, V, X(i, 2, j), θ, j, (&m * M) ^ 60)) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            integral_width(K, X(i, 0, j, e), (&(D - m) * η + &m * &B ^ 200)) ∧ " +
			"            integral_width(K, X(i, 1, j, e), (&(D - m) * η + &m * &B ^ 200)) ∧ " +
			"            (f(i, 0) = 0 ⇒ " +
			"                X(i, 1, j, e) = " +
			"                COND(f(i, 6 + j) = 0, " +
			"                    complex_of_real(&0), " +
			"                    clock_scalar(complex_ring, clock_z(f, i), X(i, 0, j, e)))) ∧ " +
			"            (f(i, 0) = 1 ⇒ " +
			"                integral_width(K, X(i, 2, j, e), (&(D - m) * η + &m * &B ^ 200)) ∧ " +
			"                T(f(i, 3), e) * X(i, 0, f(i, 2), e) = " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {ν:num | ν < N}, " +
			"                    λl:num. X(i, 2, l, e)) ∧ " +
			"                X(i, 1, j, e) = COND(j = f(i, 1), X(i, 2, j, e), complex_of_real(&0))) ∧ " +
			"            (f(i, 0) = 2 ⇒ " +
			"                X(f(i, 1), 0, j, e) = X(i, 0, j, e) ∧ " +
			"                X(f(i, 2), 0, j, e) = X(i, 0, j, e) ∧ " +
			"                X(i, 1, j, e) = X(f(i, 1), 1, j, e) + X(f(i, 2), 1, j, e)) ∧ " +
			"            (f(i, 0) = 3 ⇒ " +
			"                X(f(i, 2), 0, j, e) = X(i, 0, j, e) ∧ " +
			"                X(f(i, 1), 0, j, e) = X(f(i, 2), 1, j, e) ∧ " +
			"                X(i, 1, j, e) = X(f(i, 1), 1, j, e))))",
	},
})}

var ClockComparisonDef = clockComparisonDefThm{family.Define(registry.DefEntry{
	Name: "ClockComparisonDef",
	Key:  "prop_25d931540689830",
	Deps: []registry.EntryLike{
		ClockIndexDef,
		FiniteFrequencyDef,
	},
	Const: "clock_comparison",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(complex) → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"((num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → bool) → " +
		"(num → num → num → num) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"(num → set(num → real)) → " +
		"(num → num) → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → set(num)) → " +
		"(num → complex) → " +
		"(num → num → num → num → complex) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"(num → num → num → num) → " +
		"(num → num) → " +
		"(num → (num → num → num → num → complex)) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"set(prod(real, real)) → " +
		"field_ops(num → real) → " +
		"ring_ops(num → real) → " +
		"((num → real) → num → real) → " +
		"(num → (num → real) → set((num → real) → real)) → " +
		"(complex → num → real) → " +
		"((num → num → real) → num → real) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → (num → real) → num → real) → " +
		"(num → num → num → (num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X:set(num). " +
			"∀T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x:(num → num → num → complex). " +
			"∀y:(num → num → num → complex). " +
			"∀u:(num → num → num → complex). " +
			"∀Ix:(num → prod(real, real)). " +
			"∀Iy:(num → prod(real, real)). " +
			"∀Iu:(num → prod(real, real)). " +
			"∀B:num. " +
			"∀k:num. " +
			"∀D:num. " +
			"∀a:real. " +
			"∀c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ:(num → num → real). " +
			"∀t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad:(num → num → complex). " +
			"∀low:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁:((num → real) → num → num → num). " +
			"∀Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → (num → num → num → num → complex)). " +
			"∀w₁:(num → num → complex). " +
			"∀corr:(num → num → complex). " +
			"∀O:set(prod(real, real)). " +
			"∀κ:field_ops(num → real). " +
			"∀Ab:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀ρ:(complex → num → real). " +
			"∀φ:((num → num → real) → num → real). " +
			"∀ξ:real. " +
			"∀s:num. " +
			"∀i:num. " +
			"∀j:num. " +
			"∀Δ:(num → (num → real) → num → real). " +
			"∀Y₀:(num → num → num → (num → real) → num → real). " +
			"    clock_comparison(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu, " +
			"        B, " +
			"        k, " +
			"        D, " +
			"        a, " +
			"        c, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        z, " +
			"        U, " +
			"        N, " +
			"        θ, " +
			"        t, " +
			"        G, " +
			"        α, " +
			"        bit, " +
			"        I, " +
			"        pad, " +
			"        low, " +
			"        h, " +
			"        τ, " +
			"        Y, " +
			"        A, " +
			"        Z, " +
			"        L₁, " +
			"        W₁, " +
			"        Z₁, " +
			"        p₁, " +
			"        z₁, " +
			"        f, " +
			"        r, " +
			"        R, " +
			"        w₁, " +
			"        corr, " +
			"        O, " +
			"        κ, " +
			"        Ab, " +
			"        ι, " +
			"        S, " +
			"        ρ, " +
			"        φ, " +
			"        ξ, " +
			"        s, " +
			"        i, " +
			"        j, " +
			"        Δ, " +
			"        Y₀) ⇔ " +
			"    (∀l d₀:num. ∀v₀:(num → real). l < N(s) ∧ v₀ ∈ Ab.carrier ⇒ S(d₀, Δ(l, v₀)) ⊆ S(d₀, v₀)) ∧ " +
			"    (∀l d₀:num. ∀v₀ p₀:(num → real). ∀ω:((num → real) → real). " +
			"        l < N(s) ∧ v₀ ∈ Ab.carrier ∧ finite_frequency(p₀, ω) ∧ ω ∈ S(d₀, Δ(l, v₀)) ⇒ " +
			"        ω ∈ S(d₀, v₀) ∧ " +
			"        (∃g u₀:real. " +
			"            θ(s, l) ≤ g ∧ " +
			"            g ≤ θ(s, l + 1) ∧ " +
			"            &0 ≤ u₀ ∧ " +
			"            p₀ = (λj₀:num. u₀ * polar_direction(g, j₀)))) ∧ " +
			"    (∀l:num. l < N(s) ⇒ tag_linear(κ, Ab, ι, Δ(l))) ∧ " +
			"    (∀v₀:(num → real). " +
			"        v₀ ∈ Ab.carrier ⇒ " +
			"        module_sum(Ab.add, Ab.zero, {ν:num | ν < N(s)}, λl:num. Δ(l, v₀)) = v₀) ∧ " +
			"    (∀l u₀ v₀:num. " +
			"        l ≤ 2 * B ∧ u₀ < N(s) ∧ v₀ < N(s) ⇒ " +
			"        Y₀(l, u₀, v₀) ∈ endomorphism_ring(additive_group(Ab)).carrier ∧ " +
			"        (∀x₀:(num → real). " +
			"            x₀ ∈ Ab.carrier ⇒ " +
			"            Y₀(l, u₀, v₀, x₀) = " +
			"            Δ(u₀, " +
			"                Ab.mul(Ab.mul(ι(κ.inv(ρ(monoid_pow(complex_mul, " +
			"                                        complex_of_real(&1), " +
			"                                        β(B ^ 400), " +
			"                                        COND(l = 0, 0, 1))))), " +
			"                        φ(λe:num. " +
			"                                ρ(COND(l = 0, " +
			"                                        bit(idx(s), i, j, p₁(e)), " +
			"                                        COND(l ≤ B, " +
			"                                            low(clock_index(idx(s), i, j, l - 1), p₁(e)), " +
			"                                            pad(clock_index(idx(s), i, j, l - B - 1), " +
			"                                                p₁(e))))))), " +
			"                    x₀)))) ∧ " +
			"    (∀p₀:(num → real). ∀ω:((num → real) → real). " +
			"        finite_frequency(p₀, ω) ∧ " +
			"        &9 ≤ &10 * p₀(0) ∧ " +
			"        &10 * p₀(0) ≤ &11 ∧ " +
			"        fst(Iu(s)) * p₀(0) ≤ p₀(1) ∧ " +
			"        p₀(1) ≤ snd(Iu(s)) * p₀(0) ⇒ " +
			"        ω ∉ " +
			"        S(m, " +
			"            Ab.sub(Ab.mul( " +
			"                    ι(κ.inv(ρ(monoid_pow(complex_mul, complex_of_real(&1), β(B ^ 400), D)))), " +
			"                    φ(λe:num. ρ(w₁(num_pair(s, num_pair(i, j)), e)))), " +
			"                module_sum(Ab.add, " +
			"                    Ab.zero, " +
			"                    G(s), " +
			"                    λl:num. " +
			"                        module_sum(Ab.add, " +
			"                            Ab.zero, " +
			"                            {ν:num | ν < N(s)}, " +
			"                            λj₀:num. " +
			"                                clock_value(endomorphism_ring(additive_group(Ab)), " +
			"                                    N(s), " +
			"                                    f(s), " +
			"                                    r(s), " +
			"                                    Y₀, " +
			"                                    l, " +
			"                                    j₀, " +
			"                                    Δ(j₀, φ(λe:num. ρ(y(s, i, p(p₁(e))))))))))))",
	},
})}

var IntegralCorrectionDef = integralCorrectionDefThm{family.Define(registry.DefEntry{
	Name: "IntegralCorrectionDef",
	Key:  "prop_4c253ff5826756e8",
	Deps: []registry.EntryLike{
		ClockIndexDef,
		ClockSetupDef,
		ClockTraceDef,
	},
	Const: "integral_correction",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(complex) → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"((num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(num, num → real) → real) → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → bool) → " +
		"(num → num → num → num) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"(num → prod(real, real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"(num → set(num → real)) → " +
		"(num → num) → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → set(num)) → " +
		"(num → complex) → " +
		"(num → num → num → num → complex) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"real → " +
		"(num → num → num → num) → " +
		"(num → num) → " +
		"(num → (num → num → num → num → complex)) → " +
		"(num → num → complex) → " +
		"(num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b:num. " +
			"∀m:num. " +
			"∀d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X:set(num). " +
			"∀T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x:(num → num → num → complex). " +
			"∀y:(num → num → num → complex). " +
			"∀u:(num → num → num → complex). " +
			"∀Ix:(num → prod(real, real)). " +
			"∀Iy:(num → prod(real, real)). " +
			"∀Iu:(num → prod(real, real)). " +
			"∀B:num. " +
			"∀k:num. " +
			"∀D:num. " +
			"∀a:real. " +
			"∀c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ:(num → num → real). " +
			"∀t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad:(num → num → complex). " +
			"∀low:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁:((num → real) → num → num → num). " +
			"∀Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → (num → num → num → num → complex)). " +
			"∀w₁:(num → num → complex). " +
			"∀corr:(num → num → complex). " +
			"    integral_correction(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu, " +
			"        B, " +
			"        k, " +
			"        D, " +
			"        a, " +
			"        c, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        z, " +
			"        U, " +
			"        N, " +
			"        θ, " +
			"        t, " +
			"        G, " +
			"        α, " +
			"        bit, " +
			"        I, " +
			"        pad, " +
			"        low, " +
			"        h, " +
			"        τ, " +
			"        Y, " +
			"        A, " +
			"        Z, " +
			"        L₁, " +
			"        W₁, " +
			"        Z₁, " +
			"        p₁, " +
			"        z₁, " +
			"        f, " +
			"        r, " +
			"        R, " +
			"        w₁, " +
			"        corr) ⇔ " +
			"    clock_setup(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu, " +
			"        B, " +
			"        k, " +
			"        D, " +
			"        a, " +
			"        c, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        z, " +
			"        U, " +
			"        N, " +
			"        θ, " +
			"        t, " +
			"        G, " +
			"        α, " +
			"        bit, " +
			"        I, " +
			"        pad, " +
			"        low, " +
			"        h, " +
			"        τ, " +
			"        Y, " +
			"        A, " +
			"        Z) ∧ " +
			"    split_birth(L, W, L₁, W₁, p₁, z₁, &n / digit_precision(m, b, d)) ∧ " +
			"    (∀s:num. " +
			"        s ∈ T ⇒ " +
			"        (∀Ab:ring_ops(num → real). " +
			"            ring_on(Ab) ⇒ " +
			"            clock_formula(endomorphism_ring(additive_group(Ab)), " +
			"                N(s), " +
			"                q, " +
			"                m, " +
			"                B, " +
			"                k, " +
			"                D, " +
			"                a, " +
			"                c, " +
			"                t(s), " +
			"                f(s), " +
			"                r(s))) ∧ " +
			"        (∀i j:num. " +
			"            i < n ∧ j < B ^ 3 ⇒ " +
			"            clock_trace(K, " +
			"                L₁, " +
			"                W₁, " +
			"                B, " +
			"                k, " +
			"                D, " +
			"                m, " +
			"                N(s), " +
			"                θ(s), " +
			"                t(s), " +
			"                G(s), " +
			"                a, " +
			"                M, " +
			"                &(B ^ 400) * digit_cost(K, q), " +
			"                λe:num. y(s, i, p(p₁(e))), " +
			"                λl e:num. " +
			"                    COND(l = 0, " +
			"                        bit(idx(s), i, j, p₁(e)), " +
			"                        COND(l ≤ B, " +
			"                            low(clock_index(idx(s), i, j, l - 1), p₁(e)), " +
			"                            pad(clock_index(idx(s), i, j, l - B - 1), p₁(e)))), " +
			"                f(s), " +
			"                r(s), " +
			"                R(num_pair(s, num_pair(i, j))), " +
			"                w₁(num_pair(s, num_pair(i, j)))))) ∧ " +
			"    output_labels(L₁, " +
			"        W₁, " +
			"        I, " +
			"        λi e:num. low(i, p₁(e)), " +
			"        λi:num. (&m * M) ^ 40, " +
			"        0, " +
			"        corr, " +
			"        red(1), " +
			"        Z₁) ∧ " +
			"    β(d) / monoid_pow(complex_mul, complex_of_real(&1), β(B ^ 400), D) ∈ " +
			"    nf_integers(K).carrier ∧ " +
			"    (∀i e:num. " +
			"        i < n ∧ e ∈ L₁ ⇒ " +
			"        corr(i, e) = " +
			"        (β(d) / monoid_pow(complex_mul, complex_of_real(&1), β(B ^ 400), D)) * " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            T, " +
			"            λs:num. " +
			"                COND(sgn(s), " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {ν:num | ν < B ^ 3}, " +
			"                        λj:num. α(j) * w₁(num_pair(s, num_pair(perm(s, p(p₁(e)), i), j)), e)), " +
			"                    -(module_sum(complex_add, " +
			"                            complex_of_real(&0), " +
			"                            {ν:num | ν < B ^ 3}, " +
			"                            λj:num. " +
			"                                α(j) * " +
			"                                w₁(num_pair(s, num_pair(perm(s, p(p₁(e)), i), j)), e))))) ∧ " +
			"        integral_width(K, corr(i, e), &d * digit_cost(K, q))) ∧ " +
			"    signal_price(field_ring(K), H, E, V) + (z + z₁) ≤ signal_price(field_ring(K), H, L₁, W₁) ∧ " +
			"    signal_price(field_ring(K), H, L₁, W₁) ≤ " +
			"    signal_price(field_ring(K), H, E, V) + " +
			"    (z + z₁) + " +
			"    &n / &m ^ 200 + " +
			"    &n / digit_precision(m, b, d) ∧ " +
			"    signal_price(digit_ring(q), J, E, V) + " +
			"    (z + z₁) + " +
			"    low_charge(q, I, λi:num. (&m * M) ^ 40, Y) ≤ " +
			"    signal_price(digit_ring(q), J, L₁, Z₁) ∧ " +
			"    signal_price(digit_ring(q), J, L₁, Z₁) ≤ " +
			"    signal_price(digit_ring(q), J, E, V) + " +
			"    (z + z₁) + " +
			"    low_charge(q, I, λi:num. (&m * M) ^ 40, Y) + " +
			"    &n / &m ^ 200 + " +
			"    &n / digit_precision(m, b, d) ∧ " +
			"    read_cost(digit_ring(q), " +
			"        J, " +
			"        cyclic_power_group(q, n), " +
			"        E, " +
			"        V, " +
			"        λe:num. λi:num. COND(i < n, red(1, o(i, e)), 0), " +
			"        λP₀:(num → real). (&1 / real_sqrt(digit_precision(m, b, d))) * F(P₀)) ≤ " +
			"    read_cost(digit_ring(q), " +
			"        J, " +
			"        cyclic_power_group(q, n), " +
			"        L₁, " +
			"        Z₁, " +
			"        λe:num. λi:num. COND(i < n, red(1, o(i, p(p₁(e)))), 0), " +
			"        λP₀:(num → real). (&1 / real_sqrt(digit_precision(m, b, d))) * F(P₀)) + " +
			"    &n / &m ^ 200 + " +
			"    &n / digit_precision(m, b, d)",
	},
})}
