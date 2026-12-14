package digit_assembly

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/digit_clock"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/pulse_secant"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/registry"
)

var FullDigitMono = fullDigitMonoThm{family.Add(registry.ProofEntry{
	Name: "FullDigitMono",
	Key:  "prop_1b5910cd161de7a5",
	Reading: "Increasing the common full-digit bound preserves all " +
		"witnesses at the same position, profile, precision and lane count.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀b m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h t v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀o z:(num → num → complex). " +
			"∀M:num.",
		Hypotheses: []string{
			"2 ≤ m",
			"d < m * b ^ 2",
			"C ≤ M",
			"full_digit(K, q, β, red, b, m, I, d, F, H, J, C, n, E, V, D, x, h, t, v, U, B, Z, o, z)",
		},
		Conclusion: "full_digit(K, " +
			"    q, " +
			"    β, " +
			"    red, " +
			"    b, " +
			"    m, " +
			"    I, " +
			"    d, " +
			"    F, " +
			"    H, " +
			"    J, " +
			"    M, " +
			"    n, " +
			"    E, " +
			"    V, " +
			"    D, " +
			"    x, " +
			"    h, " +
			"    t, " +
			"    v, " +
			"    U, " +
			"    B, " +
			"    Z, " +
			"    o, " +
			"    z)",
	},
		"D29 · §13 · Comparison/DigitCircuit. Relax the size, price error "+
			"and fourth-power logarithmic width bounds individually. Keep the "+
			"exact congruence, low budget, read conditions and scale τ unchanged."),
})}

var CarryRead = carryReadThm{family.Add(registry.ProofEntry{
	Name: "CarryRead",
	Key:  "prop_4e554ac3294d5780",
	Reading: "An independent carry perturbs the full-scale read " +
		"by at most the extrapolated error and the auxiliary read cost",
	Deps: []registry.EntryLike{
		tensor_read.FiniteRead,
		tensor_read.FreshRead,
	},
	Build: family.Card(Statement{
		Binders: "∀q n:num. " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀T:set(num). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀p h:(num → num). " +
			"∀o u:(num → num → num). " +
			"∀F:((num → real) → real). " +
			"∀τ ε:real.",
		Hypotheses: []string{
			"nat_prime(q)",
			"0 < n",
			"geom_price(digit_ring(q), J)",
			"digit_product(E, V, L, W, T, Z, p, h)",
			"aperture_profile(F)",
			"&0 < τ",
			"τ ≤ &1",
			"∀i:num. i ∈ E ⇒ o(i) ∈ cyclic_power_group(q, n).carrier",
			"∀i:num. i ∈ L ⇒ u(i) ∈ cyclic_power_group(q, n).carrier",
			"&n * (τ * aperture_mass * log(&q) - ε) ≤ " +
				"read_cost(digit_ring(q), J, cyclic_power_group(q, n), E, V, o, λP:(num → real). τ * F(P))",
		},
		Conclusion: "&n * (aperture_mass * log(&q) - ε / τ - τ * half_arc(F) * log(&q)) ≤ " +
			"read_cost(digit_ring(q), " +
			"    J, " +
			"    cyclic_power_group(q, n), " +
			"    T, " +
			"    Z, " +
			"    λi:num. λj:num. digit_ring(q).sub(u(h(i), j), o(p(i), j)), " +
			"    F)",
	},
		"D15 · Lemma 14.2 · DigitSum/Triangular. Read the carry at scale τ first. Given this "+
			"auxiliary read the difference and the new output determine one another there. Independence "+
			"preserves the standalone price. Extrapolate the convex increment from zero to one, then "+
			"commute the auxiliary read past the difference and charge its full angular budget."),
})}

var DigitTheorem = digitTheoremThm{family.Add(registry.ProofEntry{
	Name: "DigitTheorem",
	Key:  "prop_582471a2a045ed12",
	Reading: "One uniform constant supplies a full digit at every allowed position and aperture " +
		"profile on all sufficiently large scales and lane counts. Both price errors are at most Cn/R " +
		"and the excess width is at most C u log⁴(2+R), with u=m below the midpoint and u=1 above it.",
	Deps: []registry.EntryLike{
		pulse_secant.FilteredPowers,
		digit_clock.HighDigit,
		FullDigitMono,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
		},
		Conclusion: "∃C:num. " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀d:num. " +
			"        ∀F:((num → real) → real). " +
			"            m ≤ d ∧ d < m * b ^ 2 ∧ aperture_profile(F) ⇒ " +
			"            ∃N:num. ∀n:num. " +
			"                N ≤ n ⇒ " +
			"                ∃E:set(num). " +
			"                ∃V:((num → real) → num → num → num). " +
			"                ∃D:set(num). " +
			"                ∃x:(num → num → complex). " +
			"                ∃h t v:(num → real). " +
			"                ∃U:(num → set(num → real)). " +
			"                ∃B:(num → set(prod(real, real))). " +
			"                ∃Z:((num → real) → num → num → num). " +
			"                ∃o z:(num → num → complex). " +
			"                    full_digit(K, " +
			"                        q, " +
			"                        β, " +
			"                        red, " +
			"                        b, " +
			"                        m, " +
			"                        I, " +
			"                        d, " +
			"                        F, " +
			"                        H, " +
			"                        J, " +
			"                        C, " +
			"                        n, " +
			"                        E, " +
			"                        V, " +
			"                        D, " +
			"                        x, " +
			"                        h, " +
			"                        t, " +
			"                        v, " +
			"                        U, " +
			"                        B, " +
			"                        Z, " +
			"                        o, " +
			"                        z))",
	},
		"D13 · Theorem 13.2 · Comparison/DigitCircuit. Choose C by D12, then apply C08 to this "+
			"exponent and intersect the two eventual scale ranges. Fix the position and profile "+
			"before taking the lane threshold from D12. Below half the terminal exponent, promote "+
			"the complete low digit to the larger bound by D29. At and above half, pass the seed "+
			"with its actual observable and lane count to C08. Use the projected observable and "+
			"all the upgraded witnesses together. The same bound works in both branches."),
})}

var BlockReuse = blockReuseThm{family.Add(registry.ProofEntry{
	Name: "BlockReuse",
	Key:  "prop_768ade1ba524746d",
	Reading: "Three head circuits suffice for all positions with " +
		"unchanged low data, initial price, precision and joint read",
	Deps: []registry.EntryLike{
		DigitTheorem,
		number_field_places.Places,
		tensor_read.Knowledge,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b m N l:num. " +
			"∀start:(num → num). " +
			"∀I:set(prod(real, real)). " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀YE:(num → set(num)). " +
			"∀YV:(num → (num → real) → num → num → num). " +
			"∀YD:(num → set(num)). " +
			"∀Yx:(num → num → num → complex). " +
			"∀Yh Yt Yv:(num → num → real). " +
			"∀YU:(num → num → set(num → real)). " +
			"∀YB:(num → num → set(prod(real, real))). " +
			"∀YZ:(num → (num → real) → num → num → num). " +
			"∀Yo Yz:(num → num → num → complex). " +
			"∀j:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"digit_blocks(b, m, N, l, start)",
			"0 < n",
			"aperture_profile(F)",
			"∀d:num. " +
				"    m ≤ d ∧ d < N ∧ start(d) = d ⇒ " +
				"    full_digit(K, " +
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
				"        n, " +
				"        YE(d), " +
				"        YV(d), " +
				"        YD(d), " +
				"        Yx(d), " +
				"        Yh(d), " +
				"        Yt(d), " +
				"        Yv(d), " +
				"        YU(d), " +
				"        YB(d), " +
				"        YZ(d), " +
				"        Yo(d), " +
				"        Yz(d))",
			"m ≤ j",
			"j < N",
		},
		Conclusion: "m ≤ start(j) ∧ " +
			"start(j) ≤ j ∧ " +
			"start(start(j)) = start(j) ∧ " +
			"integral_width(K, β(j) / β(start(j)), &(j - start(j)) * digit_cost(K, q) + &2 * w) ∧ " +
			"reused_digit(K, " +
			"    q, " +
			"    β, " +
			"    red, " +
			"    b, " +
			"    m, " +
			"    I, " +
			"    start(j), " +
			"    F, " +
			"    H, " +
			"    J, " +
			"    C, " +
			"    j, " +
			"    w, " +
			"    n, " +
			"    YE(start(j)), " +
			"    YV(start(j)), " +
			"    YD(start(j)), " +
			"    Yx(start(j)), " +
			"    Yh(start(j)), " +
			"    Yt(start(j)), " +
			"    Yv(start(j)), " +
			"    YU(start(j)), " +
			"    YB(start(j)), " +
			"    YZ(start(j)), " +
			"    Yo(start(j)), " +
			"    λi:num. λe:num. β(j) / β(start(j)) * Yz(start(j), i, e))",
	},
		"D24 · §14 · DigitSum/Successor. Copy each head independently within its "+
			"block. Ideal divisibility makes the quotient of generators integral and the "+
			"two balance bounds cost 2w. Multiply only the tagged output. Its test image "+
			"scales by a scalar, possibly zero. The residual scales by an additive map "+
			"modulo the terminal ideal. All other fields retain the original witnesses."),
})}

var CarryBox = carryBoxThm{family.Add(registry.ProofEntry{
	Name: "CarryBox",
	Key:  "prop_f894595fc522e908",
	Reading: "A common integral carry alphabet has log cardinality at most " +
		"A(1+log log m)⁸ and hence negligible cost on the square-root log scale",
	Deps: []registry.EntryLike{
		BlockReuse,
		number_field_places.Places,
		number_field_places.IntegralLabelCode,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀C:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
		},
		Conclusion: "∃A:real. " +
			"    &0 < A ∧ " +
			"    (∀ε:real. " +
			"        &0 < ε ⇒ " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"            ∃N l:num. " +
			"            ∃start:(num → num). " +
			"                digit_blocks(b, m, N, l, start) ∧ " +
			"                (∃T:set(complex). " +
			"                    finite(T) ∧ " +
			"                    T ≠ ∅ ∧ " +
			"                    log(&card(T)) ≤ A * (&1 + log(log(&m))) ^ 8 ∧ " +
			"                    A * (&1 + log(log(&m))) ^ 8 ≤ ε * real_sqrt(log(&m)) ∧ " +
			"                    (∀y:complex. ∀z:(num → complex). ∀u:(num → num). " +
			"                        integral_width(K, y, &m * digit_cost(K, q) + &C * real_sqrt(log(&m))) ∧ " +
			"                        (∀i:num. i < 3 ⇒ u(i) < q ^ N) ∧ " +
			"                        (∀j₁:num. " +
			"                            m ≤ j₁ ∧ j₁ < N ⇒ " +
			"                            integral_width(K, " +
			"                                z(j₁), " +
			"                                &j₁ * digit_cost(K, q) + " +
			"                                &C * " +
			"                                COND(2 * start(j₁) < m * b ^ 2, &m, &1) * " +
			"                                log(&2 + digit_precision(m, b, start(j₁))) ^ 4 + " +
			"                                &2 * w)) ∧ " +
			"                        red(N, " +
			"                            y - " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {i:num | m ≤ i ∧ i < N}, " +
			"                                λi:num. z(i)) - " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {i:num | i < 3}, " +
			"                                λi:num. rep(N, u(i)))) = " +
			"                        0 ⇒ " +
			"                        (y - " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {i:num | m ≤ i ∧ i < N}, " +
			"                                λi:num. z(i)) - " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {i:num | i < 3}, " +
			"                                λi:num. rep(N, u(i)))) / " +
			"                        β(N) ∈ " +
			"                        T))))",
	},
		"D25 · §14 · DigitSum/Estimates. Fix the box constant before summing or choosing ε. "+
			"Divide by the terminal generator. Its exponential growth absorbs the first block. "+
			"In the second block sum the geometric tail starting at the final block length. The "+
			"last block costs at most the eighth power of 1+log log m. Add the three balanced "+
			"lifts, use the residue kernel for integrality and count basis coordinates."),
})}

var AdmissibleAssembly = admissibleAssemblyThm{family.Add(registry.ProofEntry{
	Name: "AdmissibleAssembly",
	Key:  "prop_1067a0b92963d1a3",
	Reading: "Assemble independent reused digits, the two output " +
		"labels, three shares and the exact carry into one admissible family",
	Deps: []registry.EntryLike{
		DigitTheorem,
		momentum_compact.MomentumClosure,
		number_field_places.IntegralLabelCode,
		BlockReuse,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀C:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
		},
		Conclusion: "∃C₁:num. " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀N l A:num. " +
			"        ∀start:(num → num). " +
			"        ∀n:num. " +
			"        ∀F:((num → real) → real). " +
			"        ∀YE:(num → set(num)). " +
			"        ∀YV:(num → (num → real) → num → num → num). " +
			"        ∀YD:(num → set(num)). " +
			"        ∀Yx:(num → num → num → complex). " +
			"        ∀Yh Yt Yv:(num → num → real). " +
			"        ∀YU:(num → num → set(num → real)). " +
			"        ∀YB:(num → num → set(prod(real, real))). " +
			"        ∀YZ:(num → (num → real) → num → num → num). " +
			"        ∀Yo Yz:(num → num → num → complex). " +
			"            digit_blocks(b, m, N, l, start) ∧ " +
			"            &A ≤ real_sqrt(log(&m)) ∧ " +
			"            real_sqrt(log(&m)) < &(A + 1) ∧ " +
			"            0 < n ∧ " +
			"            aperture_profile(F) ∧ " +
			"            (∀j₁:num. " +
			"                m ≤ j₁ ∧ j₁ < N ⇒ " +
			"                reused_digit(K, " +
			"                    q, " +
			"                    β, " +
			"                    red, " +
			"                    b, " +
			"                    m, " +
			"                    I, " +
			"                    start(j₁), " +
			"                    F, " +
			"                    H, " +
			"                    J, " +
			"                    C, " +
			"                    j₁, " +
			"                    w, " +
			"                    n, " +
			"                    YE(j₁), " +
			"                    YV(j₁), " +
			"                    YD(j₁), " +
			"                    Yx(j₁), " +
			"                    Yh(j₁), " +
			"                    Yt(j₁), " +
			"                    Yv(j₁), " +
			"                    YU(j₁), " +
			"                    YB(j₁), " +
			"                    YZ(j₁), " +
			"                    Yo(j₁), " +
			"                    Yz(j₁))) ⇒ " +
			"            ∃E:set(num). " +
			"            ∃V:((num → real) → num → num → num). " +
			"            ∃D:set(num). " +
			"            ∃x:(num → num → complex). " +
			"            ∃h t v:(num → real). " +
			"            ∃U:(num → set(num → real)). " +
			"            ∃B:(num → set(prod(real, real))). " +
			"            ∃y:(num → num → complex). " +
			"                three_share_assembly(K, " +
			"                    q, " +
			"                    P, " +
			"                    β, " +
			"                    red, " +
			"                    rep, " +
			"                    w, " +
			"                    m, " +
			"                    N, " +
			"                    n, " +
			"                    A, " +
			"                    YE, " +
			"                    YV, " +
			"                    YD, " +
			"                    Yx, " +
			"                    Yh, " +
			"                    Yt, " +
			"                    Yv, " +
			"                    YU, " +
			"                    YB, " +
			"                    YZ, " +
			"                    Yo, " +
			"                    Yz, " +
			"                    E, " +
			"                    V, " +
			"                    D, " +
			"                    x, " +
			"                    h, " +
			"                    t, " +
			"                    v, " +
			"                    U, " +
			"                    B, " +
			"                    y) ∧ " +
			"                admissible(K, q, b, m, I, C₁, n, E, V, D, x, h, t, v, U, B, y))",
	},
		"D14 · Lemma 14.1 · DigitSum/Invariant. Take the full product of the independent label sets and "+
			"all residue decompositions. Give the three shares their reflected segments and copy the "+
			"integral carry at the unit axis. Pull back the low tests through the projections. At "+
			"horizontal coordinate one the output triangle handles infinite slopes and all slopes outside "+
			"the aperture collar. Inside, reduce the exact integer decomposition and use each digit tag and "+
			"the support bounds of the shares and carry. Sum the low budgets over at most mb² positions."),
})}

var AssemblyEstimate = assemblyEstimateThm{family.Add(registry.ProofEntry{
	Name: "AssemblyEstimate",
	Key:  "prop_6c08ebca0d32cf5c",
	Reading: "Uniform constants C and κ>0 give one admissible assembly on " +
		"every sufficiently large scale whose net price gain is at least nκ√log m.",
	Deps: []registry.EntryLike{
		DigitTheorem,
		CarryRead,
		tensor_read.Knowledge,
		tensor_read.FreshRead,
		number_field_places.Places,
		number_field_places.IntegralLabelCode,
		BlockReuse,
		CarryBox,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
		},
		Conclusion: "∃C:num. ∃κ:real. " +
			"    &0 < κ ∧ " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∃n:num. " +
			"        ∃E:set(num). " +
			"        ∃V:((num → real) → num → num → num). " +
			"        ∃D:set(num). " +
			"        ∃x:(num → num → complex). " +
			"        ∃h:(num → real). " +
			"        ∃t:(num → real). " +
			"        ∃v:(num → real). " +
			"        ∃U:(num → set(num → real)). " +
			"        ∃B:(num → set(prod(real, real))). " +
			"        ∃y:(num → num → complex). " +
			"        ∃Z:((num → real) → num → num → num). " +
			"            admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"            output_labels(E, V, D, x, v, n, y, red(1), Z) ∧ " +
			"            H(label_tensor(field_ring(K), E, V)) + " +
			"            low_charge(q, D, v, U) + " +
			"            &n * κ * real_sqrt(log(&m)) ≤ " +
			"            J(label_tensor(digit_ring(q), E, Z)))",
	},
		"D16 · Proposition 14.3 · DigitSum/Estimates. Replace the tagged digits successively by "+
			"their scaled outputs. The sharing baselines cancel in the two prices. With R and τ taken "+
			"at each block head, subtract the sum of C₀/R + C₀/(Rτ) + τ I_F log q per lane from the "+
			"main term vAΔ log q. Deduct the aperture leakage and the D25 carry alphabet cost once each."),
})}

var GainLowerBound = gainLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "GainLowerBound",
	Key:  "prop_ea0bfc25b053c99b",
	Reading: "For digit primes q≥10⁶ and any admissible pair of geometric prices, " +
		"one size exponent works for every target gain on all sufficiently large scales.",
	Deps: []registry.EntryLike{
		AdmissibleAssembly,
		AssemblyEstimate,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
		},
		Conclusion: "∃C:num. ∀R:real. " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∃a:real. " +
			"            admissible_gain(K, q, red, b, m, I, C, H, J, a) ∧ R ≤ a)",
	},
		"D17 · Theorem 5.6 · Comparison/UnboundedGain. Reuse the three blocks with "+
			"a common lane count. The accumulated digit error tends to zero and the log "+
			"carry count is negligible compared with √log m. The positive main term "+
			"grows on that scale. Fix the size exponent before choosing the target."),
})}
