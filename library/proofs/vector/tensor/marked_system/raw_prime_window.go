package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPrimeWindows numbers the field digits of all active primes in one fresh
// context. Exact halving gives the lengths on the two sides of each gate, so
// each prime's coded tree is an admissible list on the fresh context of its
// leaves; the primes are enumerated and FreshProductDigits multiplies these
// lists into one list on the fresh context of all their digits, which reads
// the convolution trees with disjoint labels and counts the logarithmic
// weight of every output digit once.
var RawPrimeWindows = rawPrimeWindowsThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeWindows",
	Key:  "prop_2aeec17c9c3117b1",
	Build: family.Sections(Statement{
		Binders: "∀x:real.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀K:field_ops(complex). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀t:(num → real). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀G p d a₁ a₂ u:num. " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀B:tree_packet. " +
			"    ∀T:set(num). " +
			"    ∀M:num. " +
			"    ∀O:set(set(complex)). " +
			"    ∀F:(set(complex) → field_ops(num)). " +
			"    ∀W:(set(complex) → num → group_ops(num)). " +
			"    ∀ψ γ:(set(complex) → num → num → num → num). " +
			"    ∀h:real. " +
			"        raw_prime_frame(K, Θ, x, G, δ, μ, B, p, d, T, a₁, a₂, u, M, O) ∧ " +
			"        &0 < calibration_pitch(G) ∧ " +
			"        calibration_pitch(G) ≤ e ∧ " +
			"        calibrated_window_system(H, K, Θ, V, C, 2, t, Z, G, x) ∧ " +
			"        &0 ≤ h ∧ " +
			"        (∀q:set(complex). q ∈ O ⇒ residue_convolution_codes(K, q, F(q), W(q), ψ(q), γ(q))) ⇒ " +
			"        ∃m k:num. " +
			"        ∃p₁:(num → set(complex)). " +
			"        ∃l₁ j:(num → num). " +
			"        ∃ι:(set(complex) → num → num → num). " +
			"        ∃σ:(set(complex) → num → num). " +
			"        ∃ρ:(set(complex) → gate_term(prod(num, num)) → gate_term(prod(num, num))). " +
			"        ∃Z₁:(num → prod(num, num) → group_ops(num)). " +
			"        ∃S₁:(num → prod(real, real)). " +
			"        ∃y:(num → prod(num, num) → (num → num) → num). " +
			"        ∃N:set(num). " +
			"        ∃g:(num → prod(set(complex), num)). " +
			"            (∀q:set(complex). " +
			"                q ∈ O ⇒ " +
			"                raw_digits(K, G, p, d, M)(q) = 2 * «level»(raw_digits(K, G, p, d, M)(q), 0) ∧ " +
			"                (∀a:num. " +
			"                    a < window_tree_depth(x) ⇒ " +
			"                    «level»(raw_digits(K, G, p, d, M)(q), a) = " +
			"                    2 * «level»(raw_digits(K, G, p, d, M)(q), suc(a))) ∧ " +
			"                (∀a:num. " +
			"                    a ≤ window_tree_depth(x) ⇒ " +
			"                    0 < «level»(raw_digits(K, G, p, d, M)(q), a) ∧ " +
			"                    «level»(raw_digits(K, G, p, d, M)(q), a) ≤ raw_digits(K, G, p, d, M)(q))) ∧ " +
			"            (∀h:num. " +
			"                h < m ⇒ " +
			"                p₁(h) ∈ O ∧ " +
			"                l₁(h) < «arity» ∧ " +
			"                j(h) < «size»(raw_digits(K, G, p, d, M)(p₁(h)), l₁(h)) ∧ " +
			"                ι(p₁(h), l₁(h), j(h)) = h) ∧ " +
			"            (∀q:set(complex). ∀l z:num. " +
			"                q ∈ O ∧ l < «arity» ∧ z < «size»(raw_digits(K, G, p, d, M)(q), l) ⇒ " +
			"                ι(q, l, z) < m ∧ p₁(ι(q, l, z)) = q ∧ l₁(ι(q, l, z)) = l ∧ j(ι(q, l, z)) = z) ∧ " +
			"            (∀q:set(complex). ∀l:num. " +
			"                q ∈ O ∧ l < «arity» ⇒ " +
			"                ∀i:prod(num, num). ∀x₁:(num → num). " +
			"                    x₁ ∈ " +
			"                    indexed_functions({h:num | h < m}, λh:num. 0, λh:num. F(p₁(h)).carrier) ⇒ " +
			"                    y(σ(q, l), i, x₁) ∈ W(q, «size»(raw_digits(K, G, p, d, M)(q), l)).carrier ∧ " +
			"                    (∀z:num. " +
			"                        z < «size»(raw_digits(K, G, p, d, M)(q), l) ⇒ " +
			"                        ψ(q, «size»(raw_digits(K, G, p, d, M)(q), l), y(σ(q, l), i, x₁), z) = " +
			"                        x₁(ι(q, l, z)))) ∧ " +
			"            (∀b:set(complex). b ∈ O ⇒ («relabels»)(σ(b), ρ(b))) ∧ " +
			"            (∀a:set(complex). ∀l:num. " +
			"                a ∈ O ∧ l < «arity» ⇒ " +
			"                σ(a, l) ∈ N ∧ " +
			"                Z₁(σ(a, l)) = " +
			"                (λi:prod(num, num). W(a, «size»(raw_digits(K, G, p, d, M)(a), l))) ∧ " +
			"                S₁(σ(a, l)) = «leaves»(G, l) ∧ " +
			"                (∀q:set(complex). ∀u:num. " +
			"                    q ∈ O ∧ u < «arity» ∧ σ(a, l) = σ(q, u) ⇒ a = q ∧ l = u)) ∧ " +
			"            (∀s:num. s ∈ N ⇒ ∃a:set(complex). ∃l:num. a ∈ O ∧ l < «arity» ∧ σ(a, l) = s) ∧ " +
			"            (∀i:num. " +
			"                i < k ⇒ fst(g(i)) ∈ O ∧ snd(g(i)) < raw_digits(K, G, p, d, M)(fst(g(i)))) ∧ " +
			"            (Σ_{i < k} log(&card(«letters»(F(fst(g(i)))).carrier))) = " +
			"            &calibration_batch(G) * (&nf_degree(K) * raw_width(G, p, d, M)) ∧ " +
			"            term_list_on(rescaled_system(V, Z).filter, " +
			"                «field»(V, Z), " +
			"                «valuation»(V, Z), " +
			"                «price»(V, Z), " +
			"                «fresh»(V, Z, G, F, m, p₁, l₁), " +
			"                Z₁, " +
			"                S₁, " +
			"                y, " +
			"                N, " +
			"                «terms»(G, raw_digits(K, G, p, d, M), W, γ, ρ, g), " +
			"                «probes»(V, Z, G, raw_digits(K, G, p, d, M), F, W, ψ, h, g), " +
			"                k) ∧ " +
			"            ultra_below(rescaled_system(V, Z).filter, " +
			"                «lower»(G, K, p, d, M, c, h), " +
			"                term_list_cost(rescaled_system(V, Z).filter, " +
			"                    «field»(V, Z), " +
			"                    «valuation»(V, Z), " +
			"                    «price»(V, Z), " +
			"                    «fresh»(V, Z, G, F, m, p₁, l₁), " +
			"                    Z₁, " +
			"                    S₁, " +
			"                    y, " +
			"                    «terms»(G, raw_digits(K, G, p, d, M), W, γ, ρ, g), " +
			"                    «probes»(V, Z, G, raw_digits(K, G, p, d, M), F, W, ψ, h, g), " +
			"                    k)))",
		Abbrev: Abbrev{
			{Name: "ω", Text: "λG:num. sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "field", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    window_price(rescaled_system(V, Z))"},
			{Name: "leaves", Text: "λG:num. leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "lower", Text: "λG:num. λK:field_ops(complex). λq d M:num. λc h:real. λi:prod(num, num). " +
				"    (&calibration_batch(G) * «ω»(G)) * " +
				"    ((&nf_degree(K) * raw_width(G, q, d, M)) * h - " +
				"        (&nf_degree(K) * raw_width(G, q, d, M)) * " +
				"        h * " +
				"        (c * (&8 * &nf_degree(K))) * " +
				"        (&1 / real_sqrt(&calibration_batch(G)) + calibration_pitch(G)))"},
			{Name: "arity", Text: "2 ^ window_tree_depth(x) + 1"},
			{Name: "relabels", Text: "λh:(num → num). " +
				"λg:(gate_term(prod(num, num)) → gate_term(prod(num, num))). " +
				"    (∀m:num. g(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(prod(num, num) → num → num). " +
				"    ∀X:(prod(num, num) → group_ops(num)). " +
				"    ∀O:prod(real, real). " +
				"    ∀v:gate_term(prod(num, num)). " +
				"        g(term_map(α, X, O, v)) = term_map(α, X, O, g(v))) ∧ " +
				"    (∀v w:gate_term(prod(num, num)). g(term_sum(v, w)) = term_sum(g(v), g(w))) ∧ " +
				"    (∀β:(prod(num, num) → num → num → num). " +
				"    ∀X:(prod(num, num) → group_ops(num)). " +
				"    ∀O:prod(real, real). " +
				"    ∀v w:gate_term(prod(num, num)). " +
				"        g(term_gate(β, X, O, v, w)) = term_gate(β, X, O, g(v), g(w)))"},
			{Name: "level", Text: "λm a:num. div(m, 2 ^ (a + 1))"},
			{Name: "size", Text: "λm l:num. COND(l = 0, «level»(m, 0), «level»(m, window_tree_depth(x)))"},
			{Name: "leafLength", Text: "λm l:num. div(m, COND(l = 0, 2, 2 ^ (window_tree_depth(x) + 1)))"},
			{Name: "branch", Text: "λm:num. λW:(num → group_ops(num)). λl:num. " +
				"    COND(l = 0, W(«level»(m, 0)), W(«level»(m, window_tree_depth(x))))"},
			{Name: "decoder", Text: "λm:num. λψ:(num → num → num → num). λl:num. " +
				"    COND(l = 0, ψ(«level»(m, 0)), ψ(«level»(m, window_tree_depth(x))))"},
			{Name: "letters", Text: "λF:field_ops(num). additive_group(field_ring(F))"},
			{Name: "fresh", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG:num. " +
				"λF:(set(complex) → field_ops(num)). " +
				"λm:num. " +
				"λo:(num → set(complex)). " +
				"λb:(num → num). " +
				"λi:prod(num, num). " +
				"    fresh_context(«field»(V, Z, i), " +
				"        m, " +
				"        λj:num. «letters»(F(o(j))).carrier, " +
				"        λj:num. «leaves»(G, b(j)))"},
			{Name: "tree", Text: "λG m:num. λW:(num → group_ops(num)). λγ:(num → num → num → num). " +
				"    tree_gate(calibration_pitch(G), " +
				"        window_tree_depth(x), " +
				"        γ(«level»(m, 0)), " +
				"        W(m), " +
				"        λa j:num. γ(«level»(m, suc(a))), " +
				"        λa j:num. W(«level»(m, a)))"},
			{Name: "tap", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG m:num. " +
				"λF:field_ops(num). " +
				"λW:(num → group_ops(num)). " +
				"λψ:(num → num → num → num). " +
				"λh:real. " +
				"λz:prod(num, num). " +
				"λi:num. " +
				"    probe_pull(«field»(V, Z, z), " +
				"        λb:num. ψ(m, b, i), " +
				"        W(m), " +
				"        depth_site(&0), " +
				"        probe_tap(«field»(V, Z, z), " +
				"            «letters»(F), " +
				"            root_sector(calibration_pitch(G)), " +
				"            depth_site(h)))"},
			{Name: "terms", Text: "λG:num. " +
				"λf:(set(complex) → num). " +
				"λW:(set(complex) → num → group_ops(num)). " +
				"λγ:(set(complex) → num → num → num → num). " +
				"λρ:(set(complex) → gate_term(prod(num, num)) → gate_term(prod(num, num))). " +
				"λg:(num → prod(set(complex), num)). " +
				"λi:num. " +
				"    ρ(fst(g(i)), «tree»(G, f(fst(g(i))), W(fst(g(i))), γ(fst(g(i)))))"},
			{Name: "probes", Text: "λV:set(set(num)). " +
				"λZ:(num → window_system(num)). " +
				"λG:num. " +
				"λf:(set(complex) → num). " +
				"λF:(set(complex) → field_ops(num)). " +
				"λW:(set(complex) → num → group_ops(num)). " +
				"λψ:(set(complex) → num → num → num → num). " +
				"λh:real. " +
				"λg:(num → prod(set(complex), num)). " +
				"λz:prod(num, num). " +
				"λi:num. " +
				"    «tap»(V, Z, G, f(fst(g(i))), F(fst(g(i))), W(fst(g(i))), ψ(fst(g(i))), h, z, snd(g(i)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		dyadic := ctx.Lemma(Statement{
			Binders:    "∀m n:num.",
			Hypotheses: []string{"0 < m", "2 ^ (n + 1) ∣ m"},
			Conclusion: "m = 2 * «level»(m, 0) ∧ " +
				"(∀a:num. a < n ⇒ «level»(m, a) = 2 * «level»(m, suc(a))) ∧ " +
				"(∀a:num. a ≤ n ⇒ 0 < «level»(m, a) ∧ «level»(m, a) ≤ m)",
		}, func(arg *Argument, m, n *Expr[Nat], positive, divisible Fact) {
			exact := arg.Have(
				"Every level divides the digit count exactly",
				"∀a:num. a ≤ n ⇒ 2 ^ (a + 1) * «level»(m, a) = m ∧ 0 < «level»(m, a)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("a")
					inside := b.Assume()
					divisor := b.TermAs[Nat]("2 ^ (a + 1)")
					divides := b.Have(
						"Each smaller power divides the last power and hence m",
						"2 ^ (a + 1) ∣ m",
						ByArith(
							inside,
							divisible,
							nat_divides.PowDividesPow.At(ctx.Nat(2), b.TermAs[Nat]("a + 1"), b.TermAs[Nat]("n + 1")),
							nat_divides.DividesTrans.At(divisor, b.TermAs[Nat]("2 ^ (n + 1)"), m)))
					b.Show(
						"The quotient is positive and recovers m",
						By(divides, positive, nat_divides.DivisorQuotient.At(divisor, m)))
				}))
			arg.Show(
				"The quotients give the tree lengths",
				SplitConjAll(
					Case(
						"The two root inputs have equal length",
						ByArith(exact.At(ctx.Nat(0)))),
					Case(
						"The children have half their parent's length",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("a")
							internal := b.Assume()
							twice := b.Have(
								"Twice the child length fills a parent block",
								"2 ^ (a + 1) * (2 * «level»(m, suc(a))) = m",
								ByArith(internal, exact.At(b.TermAs[Nat]("suc(a)"))))
							b.Show(
								"Divide by the number of parent blocks",
								ByArith(
									twice,
									nat_div_mod.DivMult.At(b.TermAs[Nat]("2 ^ (a + 1)"), b.TermAs[Nat]("2 * «level»(m, suc(a))"))))
						})),
					Case(
						"Every length lies between one and m",
						By(exact, nat_div_mod.DivLessEq))))
		})
		return ctx.Theorem(headline, func(a *Argument, x *Expr[Real]) {
			c, e, estimate := a.Unpack2As[Real, Real](RawPrimeTreeCost.At(x))
			product := a.Conjuncts(
				estimate,
				"The loss coefficient is positive",
				"The pitch cutoff is positive",
				"Coded prime trees satisfy a total cost bound")
			a.Take(c)
			a.Take(e)
			a.Show(
				"Use the same constants for every raw packet",
				SplitConj(Case(
					"The constants are positive",
					By(product[0], product[1])), Case(
					"Number the digits of all prime trees together",
					Derive(func(b *Argument) {
						type index = Prod[Nat, Nat]
						type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
						type prime = Set[Complex]
						type relabel = Fun2[prime, GateTerm[index], GateTerm[index]]
						type inputTable = Fun2[Nat, index, GroupOps[Nat]]
						type gate = Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]
						H := b.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
						K := b.FixAs[FieldOps[Complex]]("K")
						Θ := b.FixAs[Set[Real]]("Θ")
						V := b.FixAs[Set[Set[Nat]]]("V")
						C := b.FixAs[Fun[WindowTest, Real]]("C")
						t := b.FixAs[Fun[Nat, Real]]("t")
						Z := b.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
						G, p, d := b.FixAs[Nat]("G"), b.FixAs[Nat]("p"), b.FixAs[Nat]("d")
						a1, a2, u := b.FixAs[Nat]("a₁"), b.FixAs[Nat]("a₂"), b.FixAs[Nat]("u")
						δ := b.FixAs[Complex]("δ")
						μ := b.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
						B := b.FixAs[TreePacket]("B")
						T := b.FixAs[Set[Nat]]("T")
						M := b.FixAs[Nat]("M")
						O := b.FixAs[Set[prime]]("O")
						F := b.FixAs[Fun[prime, FieldOps[Nat]]]("F")
						b.FixAs[Fun2[prime, Nat, GroupOps[Nat]]]("W")
						b.FixAs[Fun[prime, Fun3[Nat, Nat, Nat, Nat]]]("ψ")
						b.FixAs[Fun[prime, Fun3[Nat, Nat, Nat, Nat]]]("γ")
						h := b.FixAs[Real]("h")
						packet := b.Assume()
						data := b.Conjuncts(
							packet,
							"Raw prime frame",
							"Positive pitch",
							"Pitch below the cutoff",
							"Calibrated window system",
							"Nonnegative height",
							"Residue fields with convolution codes at each active prime")
						positive, small, height := data[1], data[2], data[4]
						frameOpen := b.Unfolded(data[0], RawPrimeFrameDef)
						frameData := b.Conjuncts(
							frameOpen,
							"Number field",
							"Batch ring",
							"Tree packet",
							"Raw packet",
							"Nonzero batch",
							"Digit frame",
							"Raw modulus",
							"Active primes")
						batch := frameData[1]
						window := b.Conjuncts(
							b.Unfolded(data[3], CalibratedWindowSystemDef),
							"Zero cost",
							"Rescaled system",
							"Scale zero",
							"Window limits",
							"Probe limit system",
							"Nonnegative root width",
							"Positive leaf widths",
							"Ordered root sectors",
							"Ordered far sectors")
						system, widths := window[4], window[6]
						fields := b.Simplified(data[5], Fwd(ResidueConvolutionCodesDef))

						lengths := b.Have(
							"All levels have positive integral lengths and every internal gate doubles its input length",
							Statement{
								Binders:    "∀q:set(complex).",
								Hypotheses: []string{"q ∈ O"},
								Conclusion: "raw_digits(K, G, p, d, M)(q) = 2 * «level»(raw_digits(K, G, p, d, M)(q), 0) ∧ " +
									"(∀a:num. " +
									"    a < window_tree_depth(x) ⇒ " +
									"    «level»(raw_digits(K, G, p, d, M)(q), a) = " +
									"    2 * «level»(raw_digits(K, G, p, d, M)(q), suc(a))) ∧ " +
									"(∀a:num. " +
									"    a ≤ window_tree_depth(x) ⇒ " +
									"    0 < «level»(raw_digits(K, G, p, d, M)(q), a) ∧ " +
									"    «level»(raw_digits(K, G, p, d, M)(q), a) ≤ raw_digits(K, G, p, d, M)(q))",
							},
							Derive(func(f *Argument) {
								f.FixAs[prime]("q")
								active := f.Assume()
								f.Show(
									"The last dyadic divisor of the digit count supplies all earlier levels",
									By(
										active,
										frameOpen,
										RawPrimeScales.At(K, x, G, p, d, M, δ, T, a1, a2, u, O),
										At(dyadic, f.TermAs[Nat]("raw_digits(K, G, p, d, M, q)"), f.TermAs[Nat]("window_tree_depth(x)"))))
							}))
						groups := b.Have(
							"The near group and every far level admit the required biadditive gates",
							Statement{
								Binders:    "∀P:set(complex).",
								Hypotheses: []string{"P ∈ O"},
								Conclusion: "abelian_group_on(W(P, «level»(raw_digits(K, G, p, d, M, P), 0))) ∧ " +
									"finite(W(P, «level»(raw_digits(K, G, p, d, M, P), 0)).carrier) ∧ " +
									"(∀a i:num. " +
									"    a ≤ window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
									"    abelian_group_on(W(P, «level»(raw_digits(K, G, p, d, M, P), a))) ∧ " +
									"    finite(W(P, «level»(raw_digits(K, G, p, d, M, P), a)).carrier)) ∧ " +
									"gate_biadditive(W(P, «level»(raw_digits(K, G, p, d, M, P), 0)), " +
									"    W(P, «level»(raw_digits(K, G, p, d, M, P), 0)), " +
									"    W(P, raw_digits(K, G, p, d, M, P)), " +
									"    γ(P, «level»(raw_digits(K, G, p, d, M, P), 0))) ∧ " +
									"(∀a i:num. " +
									"    a < window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
									"    gate_biadditive(W(P, «level»(raw_digits(K, G, p, d, M, P), suc(a))), " +
									"        W(P, «level»(raw_digits(K, G, p, d, M, P), suc(a))), " +
									"        W(P, «level»(raw_digits(K, G, p, d, M, P), a)), " +
									"        γ(P, «level»(raw_digits(K, G, p, d, M, P), suc(a))))) ∧ " +
									"field_on(F(P)) ∧ " +
									"finite(F(P).carrier) ∧ " +
									"vector_coding(F(P), " +
									"    raw_digits(K, G, p, d, M, P), " +
									"    W(P, raw_digits(K, G, p, d, M, P)), " +
									"    ψ(P, raw_digits(K, G, p, d, M, P)))",
							},
							Derive(func(f *Argument) {
								P := f.FixAs[prime]("P")
								active := f.Assume()
								abelian := f.Have(
									"Every block group is abelian",
									"∀l:num. abelian_group_on(W(P, l))",
									Derive(func(g *Argument) {
										l := g.FixAs[Nat]("l")
										g.Show(
											"Read the group law from its vector code",
											By(
												active,
												fields.At(P),
												VectorCodingDef.At(
													g.TermAs[FieldOps[Nat]]("F(P)"),
													l,
													g.TermAs[GroupOps[Nat]]("W(P, l)"),
													g.TermAs[Op[Nat]]("ψ(P, l)"))))
									}))
								f.Show(
									"At each gate the parent group has twice the input length",
									By(active, lengths.At(P), fields.At(P), abelian))
							}))
						coordinates := b.Have(
							"Each decoding takes the corresponding gate to field convolution",
							Statement{
								Binders:    "∀P:set(complex).",
								Hypotheses: []string{"P ∈ O"},
								Conclusion: "vector_coding(F(P), " +
									"    div(raw_digits(K, G, p, d, M, P), 2), " +
									"    W(P, «level»(raw_digits(K, G, p, d, M, P), 0)), " +
									"    ψ(P, «level»(raw_digits(K, G, p, d, M, P), 0))) ∧ " +
									"(∀a i:num. " +
									"    a ≤ window_tree_depth(x) ∧ i < 2 ^ a ⇒ " +
									"    vector_coding(F(P), " +
									"        «level»(raw_digits(K, G, p, d, M, P), a), " +
									"        W(P, «level»(raw_digits(K, G, p, d, M, P), a)), " +
									"        ψ(P, «level»(raw_digits(K, G, p, d, M, P), a)))) ∧ " +
									"(∀a b:num. " +
									"    a ∈ W(P, «level»(raw_digits(K, G, p, d, M, P), 0)).carrier ∧ " +
									"    b ∈ W(P, «level»(raw_digits(K, G, p, d, M, P), 0)).carrier ⇒ " +
									"    γ(P, «level»(raw_digits(K, G, p, d, M, P), 0), a, b) ∈ " +
									"    W(P, raw_digits(K, G, p, d, M, P)).carrier ∧ " +
									"    ψ(P, raw_digits(K, G, p, d, M, P), γ(P, «level»(raw_digits(K, G, p, d, M, P), 0), a, b)) = " +
									"    field_convolution(F(P), " +
									"        div(raw_digits(K, G, p, d, M, P), 2), " +
									"        ψ(P, «level»(raw_digits(K, G, p, d, M, P), 0), a), " +
									"        ψ(P, «level»(raw_digits(K, G, p, d, M, P), 0), b))) ∧ " +
									"(∀a i u v:num. " +
									"    a < window_tree_depth(x) ∧ " +
									"    i < 2 ^ a ∧ " +
									"    u ∈ W(P, «level»(raw_digits(K, G, p, d, M, P), suc(a))).carrier ∧ " +
									"    v ∈ W(P, «level»(raw_digits(K, G, p, d, M, P), suc(a))).carrier ⇒ " +
									"    γ(P, «level»(raw_digits(K, G, p, d, M, P), suc(a)), u, v) ∈ " +
									"    W(P, «level»(raw_digits(K, G, p, d, M, P), a)).carrier ∧ " +
									"    ψ(P, " +
									"        «level»(raw_digits(K, G, p, d, M, P), a), " +
									"        γ(P, «level»(raw_digits(K, G, p, d, M, P), suc(a)), u, v)) = " +
									"    field_convolution(F(P), " +
									"        div(raw_digits(K, G, p, d, M, P), 2 ^ (a + 2)), " +
									"        ψ(P, «level»(raw_digits(K, G, p, d, M, P), suc(a)), u), " +
									"        ψ(P, «level»(raw_digits(K, G, p, d, M, P), suc(a)), v)))",
							},
							Derive(func(f *Argument) {
								P := f.FixAs[prime]("P")
								active := f.Assume()
								exponents := f.Have(
									"The near block has divisor two and the next far level increases the exponent by one",
									"2 ^ (0 + 1) = 2 ∧ (∀a:num. suc(a) + 1 = a + 2)",
									ByArith())
								f.Show(
									"Read both the root and the internal gates at the child length",
									By(active, lengths.At(P), fields.At(P), exponents))
							}))
						angles := b.Conjuncts(
							b.Unfolded(batch, BatchRingOnDef),
							"Galois field",
							"No real places",
							"Scale at least two",
							"Integral shift",
							"Bounded shift",
							"Bounded coefficients",
							"Dense angles",
							"Root start",
							"Root end",
							"Leaf endpoints",
							"Far endpoints")
						near := b.Have(
							"The first leaf supplies the near endpoints",
							"fst(«leaves»(G, 0)) ∈ Θ ∧ snd(«leaves»(G, 0)) ∈ Θ",
							ByArith(angles[9].At(ctx.Nat(0))))
						endpoints := b.Have(
							"The near input is the first child of the root",
							"fst(gate_child(calibration_pitch(G), root_sector(calibration_pitch(G)), 0)) ∈ Θ ∧ "+
								"snd(gate_child(calibration_pitch(G), root_sector(calibration_pitch(G)), 0)) ∈ Θ",
							By(b.Simplified(near, Fwd(LeafSectorDef))))
						norms := b.Have(
							"The residue field sizes are the prime norms",
							"∀q:set(complex). q ∈ O ⇒ card(F(q).carrier) = number_ideal_norm(field_ring(K), q)",
							By(fields))
						trees := product[2].At(H, K, Θ, V, C, ctx.Nat(2), t, Z, G, p, d, a1, a2, u, δ, μ, B, T, M, O,
							b.TermAs[Fun[prime, GroupOps[Nat]]](
								"λq:set(complex). W(q, «level»(raw_digits(K, G, p, d, M, q), 0))"),
							b.TermAs[Fun[prime, GroupOps[Nat]]]("λq:set(complex). W(q, raw_digits(K, G, p, d, M, q))"),
							b.TermAs[Fun3[prime, Nat, Nat, GroupOps[Nat]]](
								"λq:set(complex). λa i:num. W(q, «level»(raw_digits(K, G, p, d, M, q), a))"),
							b.TermAs[Fun[prime, Op[Nat]]]("λq:set(complex). γ(q, «level»(raw_digits(K, G, p, d, M, q), 0))"),
							b.TermAs[Fun[prime, gate]](
								"λq:set(complex). λa i:num. γ(q, «level»(raw_digits(K, G, p, d, M, q), suc(a)))"), F,
							b.TermAs[Fun[prime, Op[Nat]]]("λq:set(complex). ψ(q, raw_digits(K, G, p, d, M, q))"),
							b.TermAs[Fun[prime, Op[Nat]]]("λq:set(complex). ψ(q, «level»(raw_digits(K, G, p, d, M, q), 0))"),
							b.TermAs[Fun[prime, gate]](
								"λq:set(complex). λa i:num. ψ(q, «level»(raw_digits(K, G, p, d, M, q), a))"), b.TermAs[Real](
								"&0"), h)
						sectors := b.Have(
							"The angles of the batch ring are dense and hold the ends of every sector of the tree",
							"dense_sector_angles(Θ, G, x)",
							Simp(Fwd(DenseSectorAnglesDef), Fwd(TreeSectorAnglesDef)),
							By(angles[6], angles[7], angles[8], endpoints, angles[10]))
						coded := b.Have(
							"At each active prime the groups of the levels and "+
								"their gates code the convolution tree of its digits",
							Statement{
								Binders:    "∀q:set(complex).",
								Hypotheses: []string{"q ∈ O"},
								Conclusion: "convolution_tree_coding(x, " +
									"    raw_digits(K, G, p, d, M, q), " +
									"    W(q, «level»(raw_digits(K, G, p, d, M, q), 0)), " +
									"    W(q, raw_digits(K, G, p, d, M, q)), " +
									"    λa i:num. W(q, «level»(raw_digits(K, G, p, d, M, q), a)), " +
									"    γ(q, «level»(raw_digits(K, G, p, d, M, q), 0)), " +
									"    λa i:num. γ(q, «level»(raw_digits(K, G, p, d, M, q), suc(a))), " +
									"    F(q), " +
									"    ψ(q, raw_digits(K, G, p, d, M, q)), " +
									"    ψ(q, «level»(raw_digits(K, G, p, d, M, q), 0)), " +
									"    λa i:num. ψ(q, «level»(raw_digits(K, G, p, d, M, q), a)))",
							},
							Derive(func(f *Argument) {
								q := f.FixAs[prime]("q")
								active := f.Assume()
								f.Show(
									"Read the groups of the levels and their decodings at this prime",
									Simp(Fwd(ConvolutionTreeCodingDef), Fwd(ConvolutionTreeCodesDef)),
									By(active, groups.At(q), coordinates.At(q)))
							}))
						tests := b.Conjuncts(
							GroupPremises(data[0], norms, positive, small, data[3], sectors, height, coded, trees),
							"At each active prime the coded tree is an admissible list on the fresh context of its leaves",
							"The sum of their costs meets the lower bound")
						finite := b.Have(
							"Only finitely many primes carry digits",
							"finite(O)",
							By(
								frameData[0],
								frameData[5],
								frameData[6],
								frameData[7],
								RawPrimeScales.At(K, x, G, p, d, M, δ, T, a1, a2, u, O)))
						primeAt, listing := b.UnpackAs[Fun[Nat, prime]](
							GroupPremises(finite, num_segment.FiniteEnumeration.At(O)),
							"ω₀")
						onto := b.Have(
							"The enumeration lists every active prime exactly once",
							"O = image(ω₀, {m:num | m < card(O)}) ∧ injective_on({m:num | m < card(O)}, ω₀)",
							BySets(listing))
						carriers := b.Have(
							"The leaf alphabet at a prime is the carrier of its leaf group",
							"∀q:set(complex). "+
								"    (λl:num. «branch»(raw_digits(K, G, p, d, M, q), W(q), l).carrier) = "+
								"    (λl:num. "+
								"        COND(l = 0, "+
								"            W(q, «level»(raw_digits(K, G, p, d, M, q), 0)).carrier, "+
								"            W(q, «level»(raw_digits(K, G, p, d, M, q), window_tree_depth(x))).carrier))",
							Derive(func(f *Argument) {
								f.FixAs[prime]("q")
								f.Do(Funext())
								f.FixAs[Nat]("l")
								f.Cases(f.TermAs[Bool]("l = 0"))
								f.When(
									"The near leaf's alphabet is the carrier of the near group",
									func(g *Argument, near Fact) {
										g.Show(
											"Select the near group",
											By(near))
									})
								f.Otherwise(
									"The far leaves' alphabets are the carrier of the last far level",
									func(g *Argument, far Fact) {
										g.Show(
											"Select the far group",
											By(far))
									})
							}))
						valid := b.Simplified(tests[0], Rev(carriers))
						lower := b.Simplified(tests[1], Rev(carriers))
						arityPositive := b.Have(
							"The tree has at least one leaf",
							"0 < «arity»",
							ByArith())
						leaf := b.Have(
							"The leaf group and decoder both use the length chosen at that leaf",
							"∀m l:num. ∀X:(num → group_ops(num)). ∀φ:(num → num → num → num). "+
								"    «leafLength»(m, l) = «size»(m, l) ∧ "+
								"    «branch»(m, X, l) = X(«size»(m, l)) ∧ "+
								"    «decoder»(m, φ, l) = φ(«size»(m, l))",
							Derive(func(f *Argument) {
								f.FixAs[Nat]("m")
								f.FixAs[Nat]("l")
								f.FixAs[Fun[Nat, GroupOps[Nat]]]("X")
								f.FixAs[Fun3[Nat, Nat, Nat, Nat]]("φ")
								f.Cases(f.TermAs[Bool]("l = 0"))
								f.When(
									"The near leaf takes half the digits",
									func(g *Argument, first Fact) {
										g.Show(
											"The first divisor is two",
											ByArith(first))
									})
								f.Otherwise(
									"All other leaves use the final far level",
									func(g *Argument, last Fact) {
										g.Show(
											"Choose the last divisor and its code",
											By(last))
									})
							}))
						codes := b.Have(
							"The leaf alphabets are finite field vectors at the prescribed lengths",
							Statement{
								Binders:    "∀q:set(complex).",
								Hypotheses: []string{"q ∈ O"},
								Conclusion: "field_on(F(q)) ∧ " +
									"finite(F(q).carrier) ∧ " +
									"(∀l:num. " +
									"    l < «arity» ⇒ " +
									"    vector_coding(F(q), " +
									"        «leafLength»(raw_digits(K, G, p, d, M, q), l), " +
									"        «branch»(raw_digits(K, G, p, d, M, q), W(q), l), " +
									"        «decoder»(raw_digits(K, G, p, d, M, q), ψ(q), l)))",
							},
							Simp(Fwd(leaf)),
							By(fields))
						intervals := b.Have(
							"Every sector in the digit test has positive width",
							"∀l:num. l < «arity» ⇒ fst(«leaves»(G, l)) < snd(«leaves»(G, l))",
							ByArith(widths))

						jointDigits := FreshProductDigits.At(
							b.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter"),
							b.TermAs[Fun[index, FieldOps[scalar]]]("«field»(V, Z)"),
							b.TermAs[Fun2[index, scalar, Real]]("«valuation»(V, Z)"),
							b.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(V, Z)"),
							O, b.TermAs[Nat]("«arity»"),
							b.TermAs[Fun2[prime, Nat, GroupOps[Nat]]](
								"λq:set(complex). «branch»(raw_digits(K, G, p, d, M, q), W(q))"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("«leaves»(G)"), F,
							b.TermAs[Fun2[prime, Nat, Nat]]("λq:set(complex). «leafLength»(raw_digits(K, G, p, d, M, q))"),
							b.TermAs[Fun[prime, Fun3[Nat, Nat, Nat, Nat]]](
								"λq:set(complex). «decoder»(raw_digits(K, G, p, d, M, q), ψ(q))"),
							b.TermAs[Fun2[prime, Nat, GateTerm[index]]](
								"λq:set(complex). λi:num. «tree»(G, raw_digits(K, G, p, d, M, q), W(q), γ(q))"),
							b.TermAs[Fun3[prime, index, Nat, ConeProbe[scalar]]](
								"λq:set(complex). «tap»(V, Z, G, raw_digits(K, G, p, d, M, q), F(q), W(q), ψ(q), h)"),
							b.TermAs[Fun[prime, Nat]]("raw_digits(K, G, p, d, M)"), primeAt, b.TermAs[Nat]("card(O)"),
							b.TermAs[Fun[index, Real]]("«lower»(G, K, p, d, M, c, h)"))
						m, k, p1, l1, j, numbering := b.Unpack5As[Nat, Nat, Fun[Nat, prime], Fun[Nat, Nat], Fun[Nat, Nat]](
							GroupPremises(system, arityPositive, onto, intervals, codes, valid, lower, jointDigits))
						ι, σ, ρ, Z1, S1, assignments := b.Unpack5As[Fun3[prime, Nat, Nat, Nat], Fun2[prime, Nat, Nat], relabel, inputTable, Fun[Nat, Prod[Real, Real]]](
							numbering)
						y, N, g, numbered := b.Unpack3As[Fun3[Nat, index, Fun[Nat, Nat], Nat], Set[Nat], Fun[Nat, Prod[prime, Nat]]](
							assignments)
						windows := b.Simplified(numbered, Fwd(leaf))
						evidence := b.Conjuncts(
							windows,
							"Decode the digit at each address",
							"Recover the address of each digit",
							"The assigned letters decode those digits",
							"Relabeling preserves all term constructors",
							"Each leaf has its group and sector and a unique label",
							"All active labels are accounted for",
							"The output digits lie in range",
							"Weights sum with the raw digit multiplicities",
							"The relabeled list is admissible",
							"Its cost realizes the lower bound")
						b.Take(m)
						b.Take(k)
						b.Take(p1)
						b.Take(l1)
						b.Take(j)
						b.Take(ι)
						b.Take(σ)
						b.Take(ρ)
						b.Take(Z1)
						b.Take(S1)
						b.Take(y)
						b.Take(N)
						b.Take(g)
						carrier := b.Have(
							"The additive group has the field's carrier",
							"∀D:field_ops(num). «letters»(D).carrier = D.carrier",
							Simp(Fwd(module_record.AdditiveGroupDef), Fwd(field.FieldRingDef)),
							Basic())
						mass := b.Have(
							"Weight each output digit by the logarithm of its residue field size",
							"(Σ_{i < k} log(&card(F(fst(g(i))).carrier))) = "+
								"&calibration_batch(G) * (&nf_degree(K) * raw_width(G, p, d, M))",
							By(
								frameOpen,
								norms,
								evidence[7].At(b.TermAs[Fun[prime, Real]]("λq:set(complex). log(&card(F(q).carrier))")),
								RawPrimeMass.At(K, Θ, x, G, p, d, M, δ, μ, B, T, a1, a2, u, O, F)))
						b.Show(
							"These assignments realize the raw windows and their total cost",
							Simp(Fwd(carrier)),
							By(lengths, windows, mass))
					}))))
		})
	}),
})}
