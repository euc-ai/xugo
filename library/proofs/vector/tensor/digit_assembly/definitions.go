package digit_assembly

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DigitProductDef = digitProductDefThm{family.Define(registry.DefEntry{
	Name:  "DigitProductDef",
	Key:   "prop_10a2f530bc7ff2d2",
	Deps:  []registry.EntryLike{},
	Const: "digit_product",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀T:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀h:(num → num). " +
			"    digit_product(E, V, L, W, T, Z, p, h) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    centered_labels(L, W) ∧ " +
			"    centered_labels(T, Z) ∧ " +
			"    (∀i:num. i ∈ T ⇒ p(i) ∈ E ∧ h(i) ∈ L) ∧ " +
			"    (∀i j:num. i ∈ E ∧ j ∈ L ⇒ ∃!a:num. a ∈ T ∧ p(a) = i ∧ h(a) = j) ∧ " +
			"    (∀i j:num. ∀u:(num → real). " +
			"        i ∈ T ∧ j ∈ T ⇒ (Z(u, i) = Z(u, j) ⇔ V(u, p(i)) = V(u, p(j)) ∧ W(u, h(i)) = W(u, h(j))))",
	},
})}

var ReusedDigitDef = reusedDigitDefThm{family.Define(registry.DefEntry{
	Name:  "ReusedDigitDef",
	Key:   "prop_d28dc482ca26cce5",
	Deps:  []registry.EntryLike{},
	Const: "reused_digit",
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
		"real → " +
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
			"∀j:num. " +
			"∀w:real. " +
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
			"    reused_digit(K, " +
			"        q, " +
			"        β, " +
			"        red, " +
			"        b, " +
			"        m, " +
			"        I, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        j, " +
			"        w, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        D, " +
			"        x, " +
			"        h, " +
			"        t, " +
			"        v, " +
			"        U, " +
			"        B, " +
			"        Z, " +
			"        o, " +
			"        z) ⇔ " +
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
			"                &j * digit_cost(K, q) + " +
			"                &C * COND(2 * d < m * b ^ 2, &m, &1) * log(&2 + digit_precision(m, b, d)) ^ 4 + " +
			"                &2 * w)) ∧ " +
			"        knowledge(digit_ring(q), " +
			"            J, " +
			"            additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"            E, " +
			"            Z, " +
			"            λe:num. red(m * b ^ 2, z(i, e) - β(j) * o(i, e)), " +
			"            F)) ∧ " +
			"    signal_price(field_ring(K), H, E, V) + low_charge(q, D, v, U) ≤ " +
			"    signal_price(digit_ring(q), J, E, Z) + &n * (&C / digit_precision(m, b, d)) ∧ " +
			"    (∃τ:real. digit_saturation(q, n, J, E, Z, red, o, F, C, digit_precision(m, b, d), τ))",
	},
})}

var DigitBlocksDef = digitBlocksDefThm{family.Define(registry.DefEntry{
	Name:  "DigitBlocksDef",
	Key:   "prop_66595faebbaa0e13",
	Deps:  []registry.EntryLike{},
	Const: "digit_blocks",
	Type:  "num → num → num → num → (num → num) → bool",
	Equations: []string{
		"∀b:num. ∀m:num. ∀N:num. ∀l:num. ∀start:(num → num). " +
			"    digit_blocks(b, m, N, l, start) ⇔ " +
			"    2 ≤ b ∧ " +
			"    2 ≤ m ∧ " +
			"    N = m * b ^ 2 ∧ " +
			"    exp(log(log(&m)) ^ 2) ≤ &l ∧ " +
			"    &l < exp(log(log(&m)) ^ 2) + &1 ∧ " +
			"    N < 2 * (N - l) ∧ " +
			"    (∀i j:num. " +
			"        i < N ∧ N ≤ 2 * j ∧ 2 * j < N + 2 ⇒ " +
			"        start(i) = COND(2 * i < N, m, COND(i < N - l, j, N - l)))",
	},
})}

var AssemblyLegDef = assemblyLegDefThm{family.Define(registry.DefEntry{
	Name:  "AssemblyLegDef",
	Key:   "prop_21d1470eb3e1bc3a",
	Deps:  []registry.EntryLike{},
	Const: "assembly_leg",
	Type:  "num → num → (num → real)",
	Equations: []string{
		"∀m:num. ∀i:num. " +
			"    assembly_leg(m, i) = " +
			"    COND(i = 0, " +
			"        digit_axis(&1), " +
			"        COND(i = 1, " +
			"            (λi:num. COND(i = 0, &2 - &2 * &m ^ 10, COND(i = 1, &m ^ 10, &0))), " +
			"            (λi:num. COND(i = 0, &2 + &3 * &m ^ 10, COND(i = 1, -(&m ^ 10), &0)))))",
	},
})}

var ThreeShareAssemblyDef = threeShareAssemblyDefThm{family.Define(registry.DefEntry{
	Name: "ThreeShareAssemblyDef",
	Key:  "prop_b2b95cb57b8f5e71",
	Deps: []registry.EntryLike{
		AssemblyLegDef,
	},
	Const: "three_share_assembly",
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
		"num → " +
		"(num → set(num)) → " +
		"(num → ((num → real) → num → num → num)) → " +
		"(num → set(num)) → " +
		"(num → (num → num → complex)) → " +
		"(num → (num → real)) → " +
		"(num → (num → real)) → " +
		"(num → (num → real)) → " +
		"(num → (num → set(num → real))) → " +
		"(num → (num → set(prod(real, real)))) → " +
		"(num → ((num → real) → num → num → num)) → " +
		"(num → (num → num → complex)) → " +
		"(num → (num → num → complex)) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → complex) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"(num → set(num → real)) → " +
		"(num → set(prod(real, real))) → " +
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
			"∀m:num. " +
			"∀N:num. " +
			"∀n:num. " +
			"∀A:num. " +
			"∀YE:(num → set(num)). " +
			"∀YV:(num → ((num → real) → num → num → num)). " +
			"∀YD:(num → set(num)). " +
			"∀Yx:(num → (num → num → complex)). " +
			"∀Yh:(num → (num → real)). " +
			"∀Yt:(num → (num → real)). " +
			"∀Yv:(num → (num → real)). " +
			"∀YU:(num → (num → set(num → real))). " +
			"∀YB:(num → (num → set(prod(real, real)))). " +
			"∀YZ:(num → ((num → real) → num → num → num)). " +
			"∀Yo:(num → (num → num → complex)). " +
			"∀Yz:(num → (num → num → complex)). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h:(num → real). " +
			"∀t:(num → real). " +
			"∀v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀y:(num → num → complex). " +
			"    three_share_assembly(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        m, " +
			"        N, " +
			"        n, " +
			"        A, " +
			"        YE, " +
			"        YV, " +
			"        YD, " +
			"        Yx, " +
			"        Yh, " +
			"        Yt, " +
			"        Yv, " +
			"        YU, " +
			"        YB, " +
			"        YZ, " +
			"        Yo, " +
			"        Yz, " +
			"        E, " +
			"        V, " +
			"        D, " +
			"        x, " +
			"        h, " +
			"        t, " +
			"        v, " +
			"        U, " +
			"        B, " +
			"        y) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    ∃p:(num → num → num). " +
			"    ∃a:(num → num → num). " +
			"    ∃b₀:(num → num → num). " +
			"    ∃u:(num → num → num → num). " +
			"    ∃carry:(num → num → complex). " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            (∀j:num. m ≤ j ∧ j < N ⇒ p(e, j) ∈ YE(j)) ∧ " +
			"            (∀i:num. " +
			"                i < n ⇒ " +
			"                a(e, i) < q ^ m ∧ " +
			"                b₀(e, i) < q ^ A ∧ " +
			"                (∀j:num. j < 3 ⇒ u(e, j, i) < q ^ N) ∧ " +
			"                red(N, " +
			"                    rep(m, a(e, i)) + " +
			"                    β(m) * rep(A, b₀(e, i)) - " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {j:num | m ≤ j ∧ j < N}, " +
			"                        λj:num. Yz(j, i, p(e, j))) - " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {i:num | i < 3}, " +
			"                        λj:num. rep(N, u(e, j, i)))) = " +
			"                0) ∧ " +
			"            (∀i:num. " +
			"                i < n ⇒ " +
			"                y(i, e) = rep(m, a(e, i)) + β(m) * rep(A, b₀(e, i)) ∧ " +
			"                carry(i, e) ∈ nf_integers(K).carrier ∧ " +
			"                y(i, e) = " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {j:num | m ≤ j ∧ j < N}, " +
			"                    λj:num. Yz(j, i, p(e, j))) + " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {j:num | j < 3}, " +
			"                    λj:num. rep(N, u(e, j, i))) + " +
			"                β(N) * carry(i, e))) ∧ " +
			"        (∀p₀ a₀ b₀₀:(num → num). ∀u₀:(num → num → num). " +
			"            (∀j:num. m ≤ j ∧ j < N ⇒ p₀(j) ∈ YE(j)) ∧ " +
			"            (∀i:num. " +
			"                i < n ⇒ " +
			"                a₀(i) < q ^ m ∧ " +
			"                b₀₀(i) < q ^ A ∧ " +
			"                (∀j:num. j < 3 ⇒ u₀(j, i) < q ^ N) ∧ " +
			"                red(N, " +
			"                    rep(m, a₀(i)) + " +
			"                    β(m) * rep(A, b₀₀(i)) - " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {j:num | m ≤ j ∧ j < N}, " +
			"                        λj:num. Yz(j, i, p₀(j))) - " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {i:num | i < 3}, " +
			"                        λj:num. rep(N, u₀(j, i)))) = " +
			"                0) ⇒ " +
			"            ∃!e:num. " +
			"                e ∈ E ∧ " +
			"                (∀j:num. m ≤ j ∧ j < N ⇒ p(e, j) = p₀(j)) ∧ " +
			"                (∀i:num. " +
			"                    i < n ⇒ " +
			"                    a(e, i) = a₀(i) ∧ " +
			"                    b₀(e, i) = b₀₀(i) ∧ " +
			"                    (∀j:num. j < 3 ⇒ u(e, j, i) = u₀(j, i)))) ∧ " +
			"        (∀e f:num. ∀w₁:(num → real). " +
			"            e ∈ E ∧ f ∈ E ⇒ " +
			"            (V(w₁, e) = V(w₁, f) ⇔ " +
			"                (w₁ = digit_axis(&0) ⇒ e = f) ∧ " +
			"                (∀j:num. m ≤ j ∧ j < N ⇒ YV(j, w₁, p(e, j)) = YV(j, w₁, p(f, j))) ∧ " +
			"                (∀i:num. " +
			"                    i < n ⇒ " +
			"                    (w₁ ∈ " +
			"                        {(λi:num. COND(i = 0, &2 * &m ^ 10, COND(i = 1, -(&m ^ 10), &0))), " +
			"                            (λi:num. COND(i = 0, -(&3 * &m ^ 10), COND(i = 1, &m ^ 10, &0)))} ⇒ " +
			"                        a(e, i) = a(f, i) ∧ b₀(e, i) = b₀(f, i)) ∧ " +
			"                    (∀j:num. j < 3 ∧ w₁ = assembly_leg(m, j) ⇒ u(e, j, i) = u(f, j, i)) ∧ " +
			"                    (w₁ = digit_axis(&1) ⇒ carry(i, e) = carry(i, f))))) ∧ " +
			"        D = {num_pair(j, i):num | j:num, i:num | m ≤ j ∧ j < N ∧ i ∈ YD(j)} ∧ " +
			"        (∀j i:num. " +
			"            m ≤ j ∧ j < N ∧ i ∈ YD(j) ⇒ " +
			"            (∀e:num. e ∈ E ⇒ x(num_pair(j, i), e) = Yx(j, i, p(e, j))) ∧ " +
			"            h(num_pair(j, i)) = Yh(j, i) ∧ " +
			"            t(num_pair(j, i)) = Yt(j, i) ∧ " +
			"            v(num_pair(j, i)) = Yv(j, i) ∧ " +
			"            U(num_pair(j, i)) = YU(j, i) ∧ " +
			"            B(num_pair(j, i)) = YB(j, i))",
	},
})}
