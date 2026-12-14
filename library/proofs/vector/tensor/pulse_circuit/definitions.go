package pulse_circuit

import (
	"github.com/euc-ai/xugo/library/registry"
)

var PacketSectorDef = packetSectorDefThm{family.Define(registry.DefEntry{
	Name:  "PacketSectorDef",
	Key:   "prop_cf6c7ca959114b17",
	Deps:  []registry.EntryLike{},
	Const: "packet_sector",
	Type:  "prod(real, real) → (num → real) → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀P:(num → real). " +
			"    packet_sector(I, P) ⇔ &0 < P(0) ∧ fst(I) * P(0) < P(1) ∧ P(1) < snd(I) * P(0)",
	},
})}

var PacketRatiosDef = packetRatiosDefThm{family.Define(registry.DefEntry{
	Name:  "PacketRatiosDef",
	Key:   "prop_ccdd643fdc67e4c5",
	Deps:  []registry.EntryLike{},
	Const: "packet_ratios",
	Type:  "num → real → prod(real, real) → prod(real, real) → prod(real, real) → bool",
	Equations: []string{
		"∀q:num. ∀M:real. ∀I:prod(real, real). ∀J:prod(real, real). ∀L:prod(real, real). " +
			"    packet_ratios(q, M, I, J, L) ⇔ " +
			"    &1 ≤ M * (fst(J) - snd(I)) ∧ " +
			"    (∀A:prod(real, real). " +
			"        A ∈ {I, J, L} ⇒ " +
			"        -M ≤ fst(A) ∧ " +
			"        fst(A) < snd(A) ∧ " +
			"        snd(A) ≤ M ∧ " +
			"        &q ^ 2 * (snd(A) - fst(A)) ≤ fst(J) - snd(I)) ∧ " +
			"    (∀a b c:real. " +
			"        fst(I) ≤ a ∧ a ≤ snd(I) ∧ fst(J) ≤ b ∧ b ≤ snd(J) ∧ fst(L) ≤ c ∧ c ≤ snd(L) ⇒ " +
			"        a < c ∧ c < b ∧ &1 ≤ &2 * &q * ((b - c) / (b - a)) ∧ &q * ((b - c) / (b - a)) ≤ &2)",
	},
})}

var SeedHeightDef = seedHeightDefThm{family.Define(registry.DefEntry{
	Name:  "SeedHeightDef",
	Key:   "prop_b9f8ed70b8c7baae",
	Deps:  []registry.EntryLike{},
	Const: "seed_height",
	Type: "field_ops(complex) → " +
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
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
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
			"∀h:real. " +
			"    seed_height(K, q, n, E, V, o, M, X, T, idx, sgn, perm, x, y, u, Ix, Iy, Iu, h) ⇔ " +
			"    ∀i e:num. " +
			"        i < n ∧ e ∈ E ⇒ " +
			"        integral_width(K, o(i, e), h) ∧ " +
			"        (∀t:num. " +
			"            t ∈ T ⇒ " +
			"            integral_width(K, x(idx(t), i, e), h) ∧ " +
			"            integral_width(K, y(t, i, e), h) ∧ " +
			"            integral_width(K, u(t, i, e), h))",
	},
})}

var PulseScaleDef = pulseScaleDefThm{family.Define(registry.DefEntry{
	Name:  "PulseScaleDef",
	Key:   "prop_3e8c5683b9531bc7",
	Deps:  []registry.EntryLike{},
	Const: "pulse_scale",
	Type:  "num → num → real → bool",
	Equations: []string{
		"∀q:num. ∀k:num. ∀B:real. " +
			"    pulse_scale(q, k, B) ⇔ " +
			"    2 ≤ q ∧ 2 ≤ k ∧ (∃j:num. k = q ^ j) ∧ &k ≤ B ∧ &1000 * &q ^ 2 ≤ B ∧ &100000000 ≤ log(B)",
	},
})}

var PulseCommonDef = pulseCommonDefThm{family.Define(registry.DefEntry{
	Name:  "PulseCommonDef",
	Key:   "prop_647a102d4bfe0f8c",
	Deps:  []registry.EntryLike{},
	Const: "pulse_common",
	Type:  "real → set(num → real)",
	Equations: []string{
		"∀B:real. " +
			"    pulse_common(B) = " +
			"    {digit_axis(&0), " +
			"        digit_axis(-(B ^ 5000)), " +
			"        (λi:num. COND(i = 0, -(B ^ 5120), COND(i = 1, -(B ^ 5000), &0)))}",
	},
})}

var PulseControlDef = pulseControlDefThm{family.Define(registry.DefEntry{
	Name:  "PulseControlDef",
	Key:   "prop_4e37797a222ec7ee",
	Deps:  []registry.EntryLike{},
	Const: "pulse_control",
	Type:  "real → set(num → real)",
	Equations: []string{
		"∀B:real. " +
			"    pulse_control(B) = " +
			"    {digit_axis(&0), " +
			"        digit_axis(B ^ 6000), " +
			"        digit_axis(-(B ^ 6000)), " +
			"        (λi:num. COND(i = 0, B ^ 6000, COND(i = 1, -(B ^ 6000), &0))), " +
			"        (λi:num. COND(i = 0, -(B ^ 6000), COND(i = 1, -(B ^ 6000), &0)))}",
	},
})}

var PulseBinsDef = pulseBinsDefThm{family.Define(registry.DefEntry{
	Name:  "PulseBinsDef",
	Key:   "prop_aff18b4ae19ada8e",
	Deps:  []registry.EntryLike{},
	Const: "pulse_bins",
	Type:  "real → num",
	Equations: []string{
		"∀B:real. pulse_bins(B) = εN:num. &2 * B ^ 380 ≤ &N ∧ &N < &2 * B ^ 380 + &1",
	},
})}

var PulseMeshDef = pulseMeshDefThm{family.Define(registry.DefEntry{
	Name:  "PulseMeshDef",
	Key:   "prop_570fcbba90195c18",
	Deps:  []registry.EntryLike{},
	Const: "pulse_mesh",
	Type:  "num → real → (num → real) → num → (real → real) → bool",
	Equations: []string{
		"∀q:num. ∀B:real. ∀t:(num → real). ∀N:num. ∀ψ:(real → real). " +
			"    pulse_mesh(q, B, t, N, ψ) ⇔ " +
			"    0 < N ∧ " +
			"    t(0) = &1 ∧ " +
			"    t(N) = &q ∧ " +
			"    (∀j:num. " +
			"        j < N ⇒ " +
			"        t(j) < t(j + 1) ∧ " +
			"        t(j + 1) - t(j) ≤ &1 / B ^ 50 ∧ " +
			"        (∀s:real. " +
			"            t(j) ≤ s ∧ s ≤ t(j + 1) ⇒ " +
			"            ψ(s) = (&1 + (t(j) + t(j + 1) - &3 * &q) / B ^ 2) * s - t(j) * t(j + 1) / B ^ 2))",
	},
})}

var PulseLowViewDef = pulseLowViewDefThm{family.Define(registry.DefEntry{
	Name:  "PulseLowViewDef",
	Key:   "prop_6e4c531ff875ec1d",
	Deps:  []registry.EntryLike{},
	Const: "pulse_low_view",
	Type: "num → " +
		"bool → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"((num → real) → num → num → num) → " +
		"bool",
	Equations: []string{
		"∀k:num. " +
			"∀low:bool. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀A:(num → num → num). " +
			"∀Z:((num → real) → num → num → num). " +
			"    pulse_low_view(k, low, E, V, A, Z) ⇔ " +
			"    centered_labels(E, Z) ∧ " +
			"    (∀e i:num. ∀u:(num → real). " +
			"        e ∈ E ∧ i ∈ E ⇒ " +
			"        (Z(u, e) = Z(u, i) ⇔ V(u, e) = V(u, i) ∧ (low ∧ u = digit_axis(&10 * &k) ⇒ A(e) = A(i))))",
	},
})}

var PulseMirrorDef = pulseMirrorDefThm{family.Define(registry.DefEntry{
	Name:  "PulseMirrorDef",
	Key:   "prop_3f31bb5d03c0269c",
	Deps:  []registry.EntryLike{},
	Const: "pulse_mirror",
	Type: "num → " +
		"num → " +
		"real → " +
		"(site_tensor(num, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀q:num. " +
			"∀n:num. " +
			"∀B:real. " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀E:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀Y:(num → num → num). " +
			"    pulse_mirror(q, n, B, J, E, Z, p, Y) ⇔ " +
			"    ∃W:((num → real) → num → num → num). " +
			"        centered_labels(E, W) ∧ " +
			"        (∀i j:num. ∀u:(num → real). " +
			"            i ∈ E ∧ j ∈ E ⇒ " +
			"            (W(u, i) = W(u, j) ⇔ " +
			"                Z(u, i) = Z(u, j) ∧ " +
			"                (u = (λi:num. COND(i = 0, -(&1), COND(i = 1, &1, &0))) ⇒ " +
			"                    ∀l:num. l < n ⇒ Y(i, p(i, l)) = Y(j, p(j, l))))) ∧ " +
			"        signal_price(digit_ring(q), J, E, Z) + " +
			"        &n * ((real_sqrt(real_of_num(2)) - &1) / &2 * log(&q) - &1 / B ^ 110) ≤ " +
			"        signal_price(digit_ring(q), J, E, W)",
	},
})}

var PulseReadyDef = pulseReadyDefThm{family.Define(registry.DefEntry{
	Name:  "PulseReadyDef",
	Key:   "prop_e12f2a4e9ecbce29",
	Deps:  []registry.EntryLike{},
	Const: "pulse_ready",
	Type:  "field_ops(complex) → real → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀B:real. " +
			"    pulse_ready(K, B) ⇔ " +
			"    ∃b:(num → complex). ∃a c:real. " +
			"        split_basis(K, b, a, c) ∧ &100 * &nf_degree(K) * (&1 + c) + a ≤ B",
	},
})}

var PulseInputDef = pulseInputDefThm{family.Define(registry.DefEntry{
	Name: "PulseInputDef",
	Key:  "prop_e8486fb715469fa2",
	Deps: []registry.EntryLike{
		PulseCommonDef,
	},
	Const: "pulse_input",
	Type:  "real → set(num → real)",
	Equations: []string{
		"∀B:real. " +
			"    pulse_input(B) = " +
			"    pulse_common(B) ∪ {(λi:num. COND(i = 0, B ^ 5000, COND(i = 1, B ^ 5000, &0)))}",
	},
})}

var PulseGapDef = pulseGapDefThm{family.Define(registry.DefEntry{
	Name: "PulseGapDef",
	Key:  "prop_dda5534a41ae8ba8",
	Deps: []registry.EntryLike{
		PulseCommonDef,
	},
	Const: "pulse_gap",
	Type:  "real → bool → set(num → real)",
	Equations: []string{
		"∀B:real. ∀a:bool. " +
			"    pulse_gap(B, a) = " +
			"    pulse_common(B) ∪ " +
			"    {(λi:num. COND(i = 0, &3 * B ^ 10, COND(i = 1, COND(a, -(B ^ 210), B ^ 210), &0)))}",
	},
})}

var PulseEdgeDef = pulseEdgeDefThm{family.Define(registry.DefEntry{
	Name: "PulseEdgeDef",
	Key:  "prop_dbea82ecc6334ad6",
	Deps: []registry.EntryLike{
		PulseBinsDef,
	},
	Const: "pulse_edge",
	Type:  "real → num → real",
	Equations: []string{
		"∀B:real. ∀j:num. pulse_edge(B, j) = (&2 * &j / &pulse_bins(B) - &1) * B ^ 130",
	},
})}

var PulseParametersDef = pulseParametersDefThm{family.Define(registry.DefEntry{
	Name: "PulseParametersDef",
	Key:  "prop_d7aac6d5b15fe307",
	Deps: []registry.EntryLike{
		PulseBinsDef,
		PulseMeshDef,
		PulseScaleDef,
	},
	Const: "pulse_parameters",
	Type:  "num → num → real → bool",
	Equations: []string{
		"∀q:num. ∀k:num. ∀B:real. " +
			"    pulse_parameters(q, k, B) ⇔ " +
			"    pulse_scale(q, k, B) ∧ " +
			"    &0 < B ∧ " +
			"    &(pulse_bins(B) + 3) ≤ B ^ 400 ∧ " +
			"    &1 / B ^ 15 < &1 / B ^ 12 ∧ " +
			"    &k / B ^ 12 < &1 / B ^ 3 ∧ " +
			"    &3 * &q * &k / B ^ 45 < &1 / B ^ 40 ∧ " +
			"    &10000 * log(B ^ 5000) ^ 2 ≤ log(B) ^ 4 / &10 ∧ " +
			"    &1000 * log(B) ≤ log(B) ^ 4 / &10 ∧ " +
			"    (&(pulse_bins(B) + 3) ^ 2 + &2) / B ^ 5000 ≤ &1 / B ^ 160 ∧ " +
			"    &6 * &k / B ^ 160 ≤ &1 / B ^ 120 ∧ " +
			"    (&1 + &1 / B ^ 45) / B ^ 60 < &1 / B ∧ " +
			"    (∃t:(num → real). ∃N:num. ∃ψ:(real → real). pulse_mesh(q, B, t, N, ψ))",
	},
})}

var PacketWallDef = packetWallDefThm{family.Define(registry.DefEntry{
	Name: "PacketWallDef",
	Key:  "prop_a76f16ab85cfef73",
	Deps: []registry.EntryLike{
		PacketSectorDef,
	},
	Const: "packet_wall",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → complex) → " +
		"prod(real, real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀x:(num → complex). " +
			"∀I:prod(real, real). " +
			"∀M:real. " +
			"    packet_wall(E, V, x, I, M) ⇔ " +
			"    ∃A:set(num → real). " +
			"        held_polygon(E, V, x, A) ∧ " +
			"        (∀P:(num → real). " +
			"            digit_plane(P) ∧ ¬packet_sector(I, P) ⇒ M * ‖P‖_2 ≤ plane_support(A, P))",
	},
})}

var PulseSectorDef = pulseSectorDefThm{family.Define(registry.DefEntry{
	Name: "PulseSectorDef",
	Key:  "prop_6b39c62a8b3a3e92",
	Deps: []registry.EntryLike{
		PacketSectorDef,
		PulseBinsDef,
		PulseEdgeDef,
	},
	Const: "pulse_sector",
	Type:  "real → num → (num → real) → bool",
	Equations: []string{
		"∀B:real. ∀j:num. ∀P:(num → real). " +
			"    pulse_sector(B, j, P) ⇔ " +
			"    (j < pulse_bins(B) ∧ packet_sector((pulse_edge(B, j), pulse_edge(B, j + 1)), P)) ∨ " +
			"    (j = pulse_bins(B) ∧ &0 < P(0) ∧ P(1) < -(B ^ 130) * P(0)) ∨ " +
			"    (j = pulse_bins(B) + 1 ∧ &0 < P(0) ∧ B ^ 130 * P(0) < P(1)) ∨ " +
			"    (j = pulse_bins(B) + 2 ∧ P(0) < &0)",
	},
})}

var PulsePairDef = pulsePairDefThm{family.Define(registry.DefEntry{
	Name: "PulsePairDef",
	Key:  "prop_2bf4624093e1bb70",
	Deps: []registry.EntryLike{
		PulseBinsDef,
		PulseEdgeDef,
	},
	Const: "pulse_pair",
	Type:  "real → num → num → bool",
	Equations: []string{
		"∀B:real. ∀a:num. ∀b:num. " +
			"    pulse_pair(B, a, b) ⇔ " +
			"    a < pulse_bins(B) ∧ " +
			"    b < pulse_bins(B) ∧ " +
			"    pulse_edge(B, a + 1) ≤ -(&1 / B ^ 200) ∧ " +
			"    &1 / B ^ 200 ≤ pulse_edge(B, b)",
	},
})}

var PacketSelectionDef = packetSelectionDefThm{family.Define(registry.DefEntry{
	Name: "PacketSelectionDef",
	Key:  "prop_6cbeb50156bb0727",
	Deps: []registry.EntryLike{
		PacketWallDef,
	},
	Const: "packet_selection",
	Type: "field_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → complex) → " +
		"(num → complex) → " +
		"(num → complex) → " +
		"prod(real, real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀x:(num → complex). " +
			"∀y:(num → complex). " +
			"∀u:(num → complex). " +
			"∀I:prod(real, real). " +
			"    packet_selection(K, E, V, x, y, u, I) ⇔ " +
			"    packet_wall(E, V, u, I, &200) ∧ " +
			"    (∃D:set(num). ∃z:(num → num → complex). " +
			"        finite(D) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            x(e) * y(e) - u(e) = " +
			"            module_sum(complex_add, complex_of_real(&0), D, λj:num. z(j, e))) ∧ " +
			"        (∀j:num. " +
			"            j ∈ D ⇒ " +
			"            (∀e:num. e ∈ E ⇒ z(j, e) ∈ nf_integers(K).carrier) ∧ " +
			"            (∃A:set(num → real). " +
			"                held_polygon(E, V, z(j), A) ∧ " +
			"                (∀P:(num → real). " +
			"                    digit_plane(P) ∧ " +
			"                    &1 ≤ &2 * P(0) ∧ " +
			"                    P(0) ≤ &2 ∧ " +
			"                    fst(I) * P(0) ≤ P(1) ∧ " +
			"                    P(1) ≤ snd(I) * P(0) ⇒ " +
			"                    &100 ≤ plane_support(A, P)))))",
	},
})}

var PulseFanDef = pulseFanDefThm{family.Define(registry.DefEntry{
	Name: "PulseFanDef",
	Key:  "prop_d5c28b27c75f1c25",
	Deps: []registry.EntryLike{
		PulseBinsDef,
		PulseSectorDef,
	},
	Const: "pulse_fan",
	Type: "field_ops(complex) → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num → real) → " +
		"(num → complex) → " +
		"(num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:real. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀U:set(num → real). " +
			"∀x:(num → complex). " +
			"∀y:(num → num → complex). " +
			"    pulse_fan(K, B, E, V, U, x, y) ⇔ " +
			"    (∀e:num. " +
			"        e ∈ E ⇒ " +
			"        x(e) = " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < pulse_bins(B) + 3}, " +
			"            λj:num. y(j, e))) ∧ " +
			"    (∀j:num. " +
			"        j < pulse_bins(B) + 3 ⇒ " +
			"        (∀e:num. e ∈ E ⇒ y(j, e) ∈ nf_integers(K).carrier) ∧ " +
			"        (∃A:set(num → real). " +
			"            held_polygon(E, V, y(j), A) ∧ " +
			"            U ⊆ A ∧ " +
			"            (∀P:(num → real). " +
			"                digit_plane(P) ∧ ¬pulse_sector(B, j, P) ⇒ " +
			"                B ^ 5000 * ‖P‖_2 ≤ plane_support(A, P))))",
	},
})}

var PulseFilterDef = pulseFilterDefThm{family.Define(registry.DefEntry{
	Name: "PulseFilterDef",
	Key:  "prop_2d849a281644a7d",
	Deps: []registry.EntryLike{
		PulseBinsDef,
		PulseEdgeDef,
		PulsePairDef,
	},
	Const: "pulse_filter",
	Type:  "real → num → num → num → num → bool",
	Equations: []string{
		"∀B:real. ∀i:num. ∀a:num. ∀b:num. ∀j:num. " +
			"    pulse_filter(B, i, a, b, j) ⇔ " +
			"    pulse_pair(B, a, b) ∧ " +
			"    j < pulse_bins(B) ∧ " +
			"    (∃s t u:real. " +
			"        pulse_edge(B, a) ≤ s ∧ " +
			"        s ≤ pulse_edge(B, a + 1) ∧ " +
			"        pulse_edge(B, b) ≤ t ∧ " +
			"        t ≤ pulse_edge(B, b + 1) ∧ " +
			"        pulse_edge(B, j) ≤ u ∧ " +
			"        u ≤ pulse_edge(B, j + 1) ∧ " +
			"        |(t - u) / (t - s) - &1 / &i| ≤ &1 / B ^ 12)",
	},
})}

var SeedGeometryDef = seedGeometryDefThm{family.Define(registry.DefEntry{
	Name: "SeedGeometryDef",
	Key:  "prop_e78e4e35683985a0",
	Deps: []registry.EntryLike{
		PacketRatiosDef,
		PacketSelectionDef,
		PacketWallDef,
	},
	Const: "seed_geometry",
	Type: "field_ops(complex) → " +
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
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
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
			"    seed_geometry(K, q, n, E, V, o, M, X, T, idx, sgn, perm, x, y, u, Ix, Iy, Iu) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    &1000 * &q ≤ M ∧ " +
			"    finite(X) ∧ " +
			"    finite(T) ∧ " +
			"    image(idx, T) = X ∧ " +
			"    (∀a:real. card({j:num | j ∈ X ∧ fst(Ix(j)) < a ∧ a < snd(Ix(j))}) ≤ 2) ∧ " +
			"    (∀t:num. " +
			"        t ∈ T ⇒ " +
			"        packet_ratios(q, M, Ix(idx(t)), Iy(t), Iu(t)) ∧ " +
			"        (∀e:num. e ∈ E ⇒ lane_permutation(n, perm(t, e))) ∧ " +
			"        label_holds(E, V, digit_axis(&1000), perm(t)) ∧ " +
			"        label_holds(E, V, digit_axis(-(&1000)), perm(t)) ∧ " +
			"        (∀i:num. " +
			"            i < n ⇒ " +
			"            packet_wall(E, V, x(idx(t), i), Ix(idx(t)), M ^ 10) ∧ " +
			"            packet_wall(E, V, y(t, i), Iy(t), M ^ 10) ∧ " +
			"            packet_selection(K, E, V, x(idx(t), i), y(t, i), u(t, i), Iu(t)))) ∧ " +
			"    (∀i e:num. " +
			"        i < n ∧ e ∈ E ⇒ " +
			"        o(i, e) = " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            T, " +
			"            λt:num. COND(sgn(t), u(t, perm(t, e, i), e), -(u(t, perm(t, e, i), e)))))",
	},
})}

var PulseBranchDef = pulseBranchDefThm{family.Define(registry.DefEntry{
	Name: "PulseBranchDef",
	Key:  "prop_1369064ba4276d47",
	Deps: []registry.EntryLike{
		PulseBinsDef,
		PulseCommonDef,
		PulseFanDef,
		PulseFilterDef,
		PulseGapDef,
		PulsePairDef,
	},
	Const: "pulse_branch",
	Type: "field_ops(complex) → " +
		"real → " +
		"num → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num → real) → " +
		"(num → complex) → " +
		"(num → complex) → " +
		"(num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:real. " +
			"∀i:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀U:set(num → real). " +
			"∀x:(num → complex). " +
			"∀y:(num → complex). " +
			"∀z:(num → complex). " +
			"    pulse_branch(K, B, i, E, V, U, x, y, z) ⇔ " +
			"    ∃X Y:(num → num → complex). ∃W:(num → num → num → num → complex). " +
			"        pulse_fan(K, B, E, V, U, x, X) ∧ " +
			"        pulse_fan(K, B, E, V, pulse_gap(B, ⊤), y, Y) ∧ " +
			"        (∀a b:num. " +
			"            pulse_pair(B, a, b) ⇒ " +
			"            pulse_fan(K, B, E, V, pulse_common(B), λe:num. X(a, e) * Y(b, e), W(a, b))) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            z(e) = " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {a:num | a < pulse_bins(B)}, " +
			"                λa:num. " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {b:num | b < pulse_bins(B)}, " +
			"                        λb:num. " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {j:num | j < pulse_bins(B)}, " +
			"                                λj:num. " +
			"                                    COND(pulse_filter(B, i, a, b, j), " +
			"                                        W(a, b, j, e), " +
			"                                        complex_of_real(&0))))))",
	},
})}

var PulseWalkDef = pulseWalkDefThm{family.Define(registry.DefEntry{
	Name: "PulseWalkDef",
	Key:  "prop_dc6edd431560ec68",
	Deps: []registry.EntryLike{
		PulseBranchDef,
		PulseCommonDef,
		PulseGapDef,
		PulseInputDef,
	},
	Const: "pulse_walk",
	Type: "field_ops(complex) → " +
		"num → " +
		"num → " +
		"real → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀n:num. " +
			"∀k:num. " +
			"∀B:real. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀Y:(num → num → complex). " +
			"∀v:(num → num → num → complex). " +
			"∀a:(num → num → num → complex). " +
			"    pulse_walk(K, n, k, B, E, V, p, Y, v, a) ⇔ " +
			"    (∃X Z:(num → num → num → complex). " +
			"        (∀l e:num. l < n ∧ e ∈ E ⇒ v(1, l, e) + a(1, l, e) = Y(p(e, l), e)) ∧ " +
			"        (∀i l:num. " +
			"            2 ≤ i ∧ i ≤ k ∧ l < n ⇒ " +
			"            pulse_branch(K, " +
			"                B, " +
			"                i, " +
			"                E, " +
			"                V, " +
			"                pulse_input(B), " +
			"                Y(l), " +
			"                λe:num. v(i - 1, εj:num. j < n ∧ p(e, j) = l, e), " +
			"                X(i, l)) ∧ " +
			"            pulse_branch(K, B, i, E, V, pulse_gap(B, ⊥), a(1, l), v(i - 1, l), Z(i, l)) ∧ " +
			"            (∀e:num. e ∈ E ⇒ v(i, l, e) + a(i, l, e) = X(i, p(e, l), e) - Z(i, l, e)))) ∧ " +
			"    (∀i l:num. " +
			"        1 ≤ i ∧ i ≤ k ∧ l < n ⇒ " +
			"        held_polygon(E, V, v(i, l), COND(i < k, pulse_gap(B, ⊤), pulse_common(B))) ∧ " +
			"        held_polygon(E, V, a(i, l), pulse_gap(B, ⊥)) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            v(i, l, e) ∈ nf_integers(K).carrier ∧ " +
			"            a(i, l, e) ∈ nf_integers(K).carrier ∧ " +
			"            (i = k ⇒ a(i, l, e) = complex_of_real(&0))))",
	},
})}

var PulseBatchDef = pulseBatchDefThm{family.Define(registry.DefEntry{
	Name: "PulseBatchDef",
	Key:  "prop_7056a2b5323e71b6",
	Deps: []registry.EntryLike{
		PulseControlDef,
		PulseInputDef,
		PulseWalkDef,
	},
	Const: "pulse_batch",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(complex) → " +
		"(num → complex) → " +
		"(num → complex → num) → " +
		"(num → num → complex) → " +
		"real → " +
		"num → " +
		"real → " +
		"num → " +
		"bool → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"(num → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀low:bool. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀Y:(num → num → num). " +
			"∀A:(num → num → num). " +
			"∀v:(num → num → num → complex). " +
			"∀a:(num → num → num → complex). " +
			"∀f:(num → num → num → complex). " +
			"∀h:(num → num → num → complex). " +
			"    pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    held_polygon(E, V, p, pulse_control(B)) ∧ " +
			"    held_polygon(E, V, Y, pulse_input(B)) ∧ " +
			"    held_polygon(E, V, A, pulse_input(B)) ∧ " +
			"    (∀e:num. " +
			"        e ∈ E ⇒ " +
			"        lane_permutation(n, p(e)) ∧ " +
			"        Y(e) ∈ cyclic_power_group(q, n).carrier ∧ " +
			"        A(e) ∈ cyclic_power_group(q, n).carrier ∧ " +
			"        (¬low ⇒ A(e) = (λl:num. 0))) ∧ " +
			"    (∀h₁ y a₁:(num → num). " +
			"        lane_permutation(n, h₁) ∧ " +
			"        y ∈ cyclic_power_group(q, n).carrier ∧ " +
			"        a₁ ∈ cyclic_power_group(q, n).carrier ∧ " +
			"        (low ∨ a₁ = (λl:num. 0)) ⇒ " +
			"        ∃e:num. e ∈ E ∧ p(e) = h₁ ∧ Y(e) = y ∧ A(e) = a₁) ∧ " +
			"    pulse_walk(K, n, k, B, E, V, p, λl:num. λe:num. rep(1, Y(e, l)), v, a) ∧ " +
			"    pulse_walk(K, " +
			"        n, " +
			"        k, " +
			"        B, " +
			"        E, " +
			"        V, " +
			"        p, " +
			"        λl:num. λe:num. COND(low, rep(1, A(e, l)) + β(1) * rep(1, Y(e, l)), rep(1, Y(e, l))), " +
			"        f, " +
			"        h)",
	},
})}

var HighSeedDef = highSeedDefThm{family.Define(registry.DefEntry{
	Name: "HighSeedDef",
	Key:  "prop_38d304b2448db827",
	Deps: []registry.EntryLike{
		SeedGeometryDef,
		SeedHeightDef,
	},
	Const: "high_seed",
	Type: "field_ops(complex) → " +
		"num → " +
		"(num → complex → num) → " +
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
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀red:(num → complex → num). " +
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
			"    high_seed(K, " +
			"        q, " +
			"        red, " +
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
			"        Iu) ⇔ " +
			"    0 < n ∧ " +
			"    m * b ^ 2 ≤ 2 * d ∧ " +
			"    d < m * b ^ 2 ∧ " +
			"    seed_geometry(K, q, n, E, V, o, M, X, T, idx, sgn, perm, x, y, u, Ix, Iy, Iu) ∧ " +
			"    seed_height(K, " +
			"        q, " +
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
			"        &q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4) ∧ " +
			"    M ≤ &m ^ C ∧ " +
			"    card(X) ≤ m ^ C ∧ " +
			"    card(T) ≤ m ^ C ∧ " +
			"    signal_price(field_ring(K), H, E, V) ≤ " +
			"    signal_price(digit_ring(q), J, E, V) + &n * (&C / digit_precision(m, b, d)) ∧ " +
			"    (∃τ:real. digit_saturation(q, n, J, E, V, red, o, F, C, digit_precision(m, b, d), τ))",
	},
})}
