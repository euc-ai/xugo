package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeConvolutionSaturation bounds the deficit of the root tap by adding
// the losses of fresh convolution gates at successively tripled depths.
// The far leaves have zero deficit. When the tree has depth zero, the two
// input leaves already form the fresh gate at the root.
var TreeConvolutionSaturation = treeConvolutionSaturationThm{family.Add(registry.ProofEntry{
	Name: "TreeConvolutionSaturation",
	Key:  "prop_26ecc37176c925df",
	Reading: "Fix a tree depth and a small positive pitch η. In a rescaled limit system " +
		"realizing a zero-scale cost, put on each leaf a fresh vector of coefficients of a finite " +
		"field, of the share of the leaf in a length k that the common denominator of the shares " +
		"divides, with only its tap at zero, and at each gate multiply the polynomials and take " +
		"the fragment on the sector of the gate. The deficit of the tap of the root vector at a " +
		"depth u ≥ 0 is at most a constant of the tree times its capacity, u times the mass of " +
		"the root sector times k times the logarithm of the size of the field, times 1/√k + η.",
	Build: family.Sections(Statement{Binders: "∀n:num.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀η:real. " +
			"    ∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀K:field_ops(complex). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀F:field_ops(num). " +
			"    ∀k:num. " +
			"    ∀Y B:group_ops(num). " +
			"    ∀υ χ:(num → num → num). " +
			"    ∀X:(num → num → group_ops(num)). " +
			"    ∀ψ:(num → num → num → num → num). " +
			"    ∀γ:(num → num → num). " +
			"    ∀β:(num → num → num → num → num). " +
			"    ∀u:real. " +
			"        &0 < η ∧ " +
			"        η ≤ e ∧ " +
			"        window_zero_cost(H, K, Θ, V, C) ∧ " +
			"        rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"        (∀T:window_test. " +
			"            window_test_on(K, Θ, T) ⇒ " +
			"            ultra_equal(rescaled_system(V, Z).filter, " +
			"                window_test_values(V, Z, T), " +
			"                λz:prod(num, num). C(T))) ∧ " +
			"        tree_sector_angles(Θ, η, n) ∧ " +
			"        convolution_tree_codes(n, k, B, Y, X, γ, β, F, υ, χ, ψ) ∧ " +
			"        0 < k ∧ " +
			"        2 ^ (n + 1) ∣ k ∧ " +
			"        &0 ≤ u ⇒ " +
			"        ultra_below(rescaled_system(V, Z).filter, " +
			"            term_list_deficit(rescaled_system(V, Z).filter, " +
			"                window_field(rescaled_system(V, Z)), " +
			"                window_valuation(rescaled_system(V, Z)), " +
			"                window_price(rescaled_system(V, Z)), " +
			"                λz:prod(num, num). " +
			"                    fresh_context(window_field(rescaled_system(V, Z), z), " +
			"                        2 ^ n + 1, " +
			"                        λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier), " +
			"                        λi:num. leaf_sector(η, n, i)), " +
			"                λi:num. λz:prod(num, num). COND(i = 0, B, X(n, i - 1)), " +
			"                λi:num. leaf_sector(η, n, i), " +
			"                λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
			"                λi:num. tree_gate(η, n, γ, Y, β, X), " +
			"                λz:prod(num, num). λi:num. " +
			"                    probe_tap(window_field(rescaled_system(V, Z), z), " +
			"                        Y, " +
			"                        root_sector(η), " +
			"                        depth_site(u)), " +
			"                λi:num. &0, " +
			"                1), " +
			"            λz:prod(num, num). " +
			"                c * " +
			"                (u * " +
			"                    sector_width(root_sector(η), {depth_site(&1)}) * " +
			"                    &k * " +
			"                    log(&card(F.carrier))) * " +
			"                (&1 / real_sqrt(&k) + η)))",
		Abbrev: Abbrev{{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "unit", Text: "{depth_site(&1)}"},
			{Name: "mass", Text: "sector_width(root_sector(η), «unit»)"},
			{Name: "retainedSubsectors", Text: "λL J R:prod(real, real). ∃I₁ I₂:prod(real, real). " +
				"    sector_within(I₁, L) ∧ " +
				"    sector_within(I₂, R) ∧ " +
				"    fst(I₁) < snd(I₁) ∧ " +
				"    snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂) ∧ " +
				"    (∀ξ ψ:(num → real). " +
				"        ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ " +
				"        (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)) ∧ " +
				"    (&1 - c * η) * «mass» ≤ min(sector_width(I₁, «unit»), sector_width(I₂, «unit»))"},
			{Name: "factor", Text: "(&1 + &8 / log(&2)) * c"},
			{Name: "budget", Text: "«factor» * " +
				"(«mass» * &k * log(&card(F.carrier))) * " +
				"(&1 / real_sqrt(&k) + η)"},
			{Name: "letters", Text: "λa:num. W(a).carrier"},
			{Name: "groups", Text: "λa:num. λz:prod(num, num). W(a)"},
			{Name: "reads", Text: "λa:num. λz:prod(num, num). λy:(num → num). y(a)"},
			{Name: "pair", Text: "λz:prod(num, num). fresh_context(«field»(z), 2, «letters», S)"},
			{Name: "terms", Text: "λi:num. " +
				"    term_gate(λz:prod(num, num). b, λz:prod(num, num). Y, J, term_leaf(0), term_leaf(1))"},
			{Name: "taps", Text: "λz:prod(num, num). λi:num. probe_tap(«field»(z), Y, J, depth_site(h))"},
			{Name: "charge", Text: "term_list_cost(«U», " +
				"    «field», " +
				"    «valuation», " +
				"    «price», " +
				"    «pair», " +
				"    «groups», " +
				"    S, " +
				"    «reads», " +
				"    «terms», " +
				"    «taps», " +
				"    1)"},
			{Name: "ratio", Text: "(&1 - (&1 / &2 - c * η)) / (&1 / &2 - c * η)"},
			{Name: "floor", Text: "h * " +
				"(log(&card(F.carrier)) - log(«ratio»)) * " +
				"min(sector_width(I₁, «unit»), sector_width(I₂, «unit»)) * " +
				"(&2 * &N - real_sqrt(&2 * &N))"},
			{Name: "far", Text: "far_gate(η, " +
				"    λa:num. λi:num. λz:prod(num, num). β(a, i), " +
				"    λa:num. λi:num. λz:prod(num, num). X(a, i))"},
			{Name: "leaves", Text: "λi:num. COND(i = 0, B, X(n, i - 1))"},
			{Name: "sectors", Text: "λi:num. leaf_sector(η, n, i)"},
			{Name: "deficit", Text: "λs:gate_term(prod(num, num)). " +
				"λA:group_ops(num). " +
				"λI:prod(real, real). " +
				"λv:real. " +
				"    term_list_deficit(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        λz:prod(num, num). " +
				"            fresh_context(window_field(rescaled_system(V, Z), z), " +
				"                2 ^ n + 1, " +
				"                λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier), " +
				"                «sectors»), " +
				"        λi:num. λz:prod(num, num). «leaves»(i), " +
				"        «sectors», " +
				"        λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
				"        λi:num. s, " +
				"        λz:prod(num, num). λi:num. " +
				"            probe_tap(window_field(rescaled_system(V, Z), z), A, I, depth_site(v)), " +
				"        λi:num. &0, " +
				"        1)"},
			{Name: "fresh", Text: "λb:(num → num → num). " +
				"λA:group_ops(num). " +
				"λI:prod(real, real). " +
				"λA₁ A₂:group_ops(num). " +
				"λI₁ I₂:prod(real, real). " +
				"λv:real. " +
				"    term_list_deficit(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        λz:prod(num, num). " +
				"            fresh_context(window_field(rescaled_system(V, Z), z), " +
				"                2, " +
				"                λi:num. COND(i = 0, A₁.carrier, A₂.carrier), " +
				"                λi:num. COND(i = 0, I₁, I₂)), " +
				"        λi:num. λz:prod(num, num). COND(i = 0, A₁, A₂), " +
				"        λi:num. COND(i = 0, I₁, I₂), " +
				"        λi:num. λz:prod(num, num). λy:(num → num). y(i), " +
				"        λi:num. " +
				"            term_gate(λz:prod(num, num). b, " +
				"                λz:prod(num, num). A, " +
				"                I, " +
				"                term_leaf(0), " +
				"                term_leaf(1)), " +
				"        λz:prod(num, num). λi:num. " +
				"            probe_tap(window_field(rescaled_system(V, Z), z), A, I, depth_site(v)), " +
				"        λi:num. &0, " +
				"        1)"},
			{Name: "near", Text: "gate_child(η, root_sector(η), 0)"},
			{Name: "T", Text: "λd:num. λj:num. λv:real. " +
				"    «deficit»(«far»(n - d, d, j), X(d, j), far_sector(η, d, j), v)"},
			{Name: "local", Text: "λd:num. λj:num. λv:real. " +
				"    «fresh»(β(d, j), " +
				"        X(d, j), " +
				"        far_sector(η, d, j), " +
				"        X(suc(d), 2 * j), " +
				"        X(suc(d), 2 * j + 1), " +
				"        far_sector(η, suc(d), 2 * j), " +
				"        far_sector(η, suc(d), 2 * j + 1), " +
				"        v)"},
			{Name: "R", Text: "«deficit»(term_gate(λz:prod(num, num). γ, " +
				"        λz:prod(num, num). Y, " +
				"        root_sector(η), " +
				"        term_leaf(0), " +
				"        «far»(n, 0, 0)), " +
				"    Y, " +
				"    root_sector(η), " +
				"    u)"},
			{Name: "G", Text: "«fresh»(γ, Y, root_sector(η), B, X(0, 0), «near», far_sector(η, 0, 0), u)"},
			{Name: "tree", Text: "&1 + &3 * ((&6 ^ n - &1) / &5)"}}}, func(
		ctx *Script,
		headline string,
	) *GoalStackNode {
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		type index = Prod[Nat, Nat]
		carriers := ctx.Lemma("∀B:group_ops(num). ∀D:(num → group_ops(num)). "+
			"    (λi:num. COND(i = 0, B, D(i)).carrier) = (λi:num. COND(i = 0, B.carrier, D(i).carrier))", func(
			a *Argument,
			B *Expr[GroupOps[Nat]],
			D *Arrow[Nat, GroupOps[Nat]],
		) {
			a.Do(Funext())
			a.FixAs[Nat]("i")
			a.FixAs[Nat]()
			a.Cases(a.Term("i = 0"))
			a.When(
				"The first slot uses the distinguished group",
				func(b *Argument, first Fact) {
					b.Show(
						"Read its carrier",
						By(first))
				})
			a.Otherwise(
				"All other slots use the indexed group",
				func(b *Argument, other Fact) {
					b.Show(
						"Read the indexed carrier",
						By(other))
				})
		})
		activeGate := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀p:num. " +
				"∀t:(num → real). " +
				"∀V:set(set(num)). " +
				"∀Z:(num → window_system(num)). " +
				"∀C:(window_test → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀W:(num → group_ops(num)). " +
				"∀S:(num → prod(real, real)). " +
				"∀Y:group_ops(num). " +
				"∀b:(num → num → num). " +
				"∀J:prod(real, real). " +
				"∀h:real. " +
				"∀F:field_ops(num). " +
				"∀N:num. " +
				"∀χ₁ χ₂ ψ:(num → num → num). " +
				"∀k:num. " +
				"∀c η:real. " +
				"∀A₁ A₂:group_ops(num). " +
				"∀L R:prod(real, real).",
			Hypotheses: []string{
				"rescaled_limit_system(H, p, t, V, Z)",
				"window_zero_cost(H, K, Θ, V, C)",
				"∀T:window_test. " +
					"    window_test_on(K, Θ, T) ⇒ " +
					"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). C(T))",
				"probe_limit_system(«U», «field», «valuation», «price»)",
				"field_on(F)",
				"finite(F.carrier)",
				"&1 ≤ c",
				"&0 < η",
				"c * η ≤ &1 / &8",
				"&0 ≤ «mass»",
				"0 < N",
				"2 * N ≤ k",
				"&0 ≤ h",
				"abelian_group_on(A₁)",
				"finite(A₁.carrier)",
				"abelian_group_on(A₂)",
				"finite(A₂.carrier)",
				"abelian_group_on(Y)",
				"finite(Y.carrier)",
				"fst(L) ∈ Θ",
				"snd(L) ∈ Θ",
				"fst(R) ∈ Θ",
				"snd(R) ∈ Θ",
				"fst(J) ∈ Θ",
				"snd(J) ∈ Θ",
				"gate_biadditive(A₁, A₂, Y, b)",
				"vector_coding(F, N, A₁, χ₁)",
				"vector_coding(F, N, A₂, χ₂)",
				"vector_coding(F, 2 * N, Y, ψ)",
				"∀a r:num. " +
					"    a ∈ A₁.carrier ∧ r ∈ A₂.carrier ⇒ " +
					"    b(a, r) ∈ Y.carrier ∧ ψ(b(a, r)) = field_convolution(F, N, χ₁(a), χ₂(r))",
				"fst(L) < snd(L)",
				"fst(R) < snd(R)",
				"sector_between(L, J, R)",
				"sector_width(J, «unit») ≤ «mass»",
				"&1 / &2 - c * η ≤ gate_share(L, R, J)",
				"&1 / &2 - c * η ≤ gate_share(R, L, J)",
				"«retainedSubsectors»(L, J, R)",
				"W(0) = A₁",
				"W(1) = A₂",
				"S(0) = L",
				"S(1) = R",
			},
			Conclusion: "ultra_below(«U», " +
				"    term_list_deficit(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        «pair», " +
				"        «groups», " +
				"        S, " +
				"        «reads», " +
				"        «terms», " +
				"        «taps», " +
				"        λi:num. &0, " +
				"        1), " +
				"    λz:prod(num, num). h * «budget»)",
		}, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			C *Arrow[WindowTest, Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			W *Arrow[Nat, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			Y *Expr[GroupOps[Nat]],
			b *Arrow2[Nat, Nat, Nat],
			J *Expr[Prod[Real, Real]],
			h *Expr[Real],
			F *Expr[FieldOps[Nat]],
			N *Expr[Nat],
			χ1, χ2, ψ *Arrow2[Nat, Nat, Nat],
			k *Expr[Nat],
			c, η *Expr[Real],
			A1, A2 *Expr[GroupOps[Nat]],
			L, R *Expr[Prod[Real, Real]],
			system, zeroCost, tests, probe Fact,
			field, finite Fact,
			coefficient, pitch, loss, mass Fact,
			positive, length, height Fact,
			leftGroup, leftFinite, rightGroup, rightFinite, outputGroup, outputFinite Fact,
			leftLo, leftHi, rightLo, rightHi, lo, hi Fact,
			additive, first, second, output, product Fact,
			leftWidth, rightWidth, between, width Fact,
			leftShare, rightShare, intervals Fact,
			firstGroup, secondGroup, firstSector, secondSector Fact,
		) {
			a.Do(firstGroup.RwRev(), secondGroup.RwRev(), firstSector.RwRev(), secondSector.RwRev())
			inputs := a.Have(
				"Both active slots are finite groups on admissible sectors",
				Statement{
					Binders:    "∀a:num.",
					Hypotheses: []string{"a < 2"},
					Conclusion: "abelian_group_on(W(a)) ∧ " +
						"finite(W(a).carrier) ∧ " +
						"fst(S(a)) < snd(S(a)) ∧ " +
						"fst(S(a)) ∈ Θ ∧ " +
						"snd(S(a)) ∈ Θ",
				},
				Derive(func(d *Argument) {
					d.FixAs[Nat]("a")
					slot := d.Assume()
					d.Cases(d.Term("a = 0"))
					d.When(
						"The left input",
						func(e *Argument, left Fact) {
							e.Show(
								"Use the left group and endpoints",
								By(Normalized, leftGroup, leftFinite, leftWidth, leftLo, leftHi, left))
						})
					d.Otherwise(
						"The right input",
						func(e *Argument, right Fact) {
							last := e.Have(
								"Only slot one remains",
								"a = 1",
								ByArith(right, slot))
							e.Show(
								"Use the right group and endpoints",
								By(Normalized, rightGroup, rightFinite, rightWidth, rightLo, rightHi, last))
						})
				}))
			share := a.Have(
				"A common positive share reaches at most one half",
				"&0 < &1 / &2 - c * η ∧ &1 / &2 - c * η ≤ &1 / &2",
				ByArith(coefficient, pitch, loss))
			I_1, I_2, inside := a.Unpack2As[Prod[Real, Real], Prod[Real, Real]](intervals, "I₁", "I₂")
			cost := a.Have(
				"Read the convolution on the two inner intervals",
				"ultra_below(«U», λz:prod(num, num). «floor», «charge»)",
				By(
					system,
					zeroCost,
					tests,
					inputs,
					outputGroup,
					outputFinite,
					additive,
					between,
					lo,
					hi,
					height,
					field,
					finite,
					positive,
					first,
					second,
					output,
					product,
					share,
					leftShare,
					rightShare,
					inside,
					GateConvolutionCost.At(
						H,
						p,
						t,
						V,
						Z,
						C,
						K,
						Θ,
						W,
						S,
						Y,
						b,
						J,
						h,
						F,
						N,
						χ1,
						χ2,
						ψ,
						I_1,
						I_2,
						a.TermAs[Real]("&1 / &2 - c * η"))))
			a.Show(
				"The retained cost leaves at most the common allowance for a gate",
				By(
					probe,
					field,
					finite,
					output,
					positive,
					length,
					height,
					coefficient,
					pitch,
					loss,
					mass,
					between,
					width,
					inside,
					cost,
					term_circuit.SectorBetweenDef.At(S.Apply(a.TermAs[Nat]("0")), J, S.Apply(a.TermAs[Nat]("1"))),
					GateConvolutionDeficit.At(
						a.TermAs[Set[Set[index]]]("«U»"),
						a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
						a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
						a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
						a.TermAs[Fun[index, ConeContext[scalar]]]("«pair»"),
						a.TermAs[Fun2[Nat, index, GroupOps[Nat]]]("«groups»"),
						S,
						a.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("«reads»"),
						a.TermAs[Fun[Nat, GateTerm[index]]]("«terms»"),
						F,
						N,
						k,
						Y,
						ψ,
						I_1,
						I_2,
						J,
						h,
						c,
						η,
						a.TermAs[Real]("«mass»"))))
		})
		leafLoss := ctx.Lemma(Statement{
			Binders: "∀n:num. " +
				"∀η:real. " +
				"∀V:set(set(num)). " +
				"∀Z:(num → window_system(num)). " +
				"∀B:group_ops(num). " +
				"∀X:(num → num → group_ops(num)). " +
				"∀β:(num → num → num → num → num).",
			Hypotheses: []string{
				"probe_limit_system(«U», «field», «valuation», «price»)",
				"abelian_group_on(B)",
				"finite(B.carrier)",
				"fst(«near») < snd(«near»)",
				"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)",
				"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ fst(far_sector(η, a, i)) < snd(far_sector(η, a, i))",
			},
			Conclusion: "∀j:num. ∀v:real. " +
				"    j < 2 ^ n ∧ &0 ≤ v ⇒ ultra_below(«U», «T»(n, j, v), λz:prod(num, num). &0)",
		},
			func(
				a *Argument,
				n *Expr[Nat],
				η *Expr[Real],
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[Nat]],
				B *Expr[GroupOps[Nat]],
				X *Arrow2[Nat, Nat, GroupOps[Nat]],
				β *Expr[Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]],
				probe, group, finite, near, groups, widths Fact,
			) {
				inputs := a.Have(
					"The leaf table has finite groups on nonempty sectors",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < 2 ^ n + 1"},
						Conclusion: "abelian_group_on(«leaves»(i)) ∧ " +
							"finite(«leaves»(i).carrier) ∧ " +
							"fst(«sectors»(i)) < snd(«sectors»(i))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						slot := b.Assume()
						b.Do(Simp(Fwd(LeafSectorDef)))
						b.Cases(b.Term("i = 0"))
						b.When(
							"The near leaf uses B",
							func(c *Argument, first Fact) {
								c.Show(
									"Read off the near leaf data",
									By(group, finite, near, first))
							})
						b.Otherwise(
							"A far leaf comes from the last row",
							func(c *Argument, far Fact) {
								j := c.TermAs[Nat]("i - 1")
								c.Show(
									"The index one place earlier belongs to that row",
									ByArith(Normalized, far, slot, widths.At(n, j), groups.At(n, j)))
							})
					}))
				a.FixAs[Nat]("j")
				v := a.FixAs[Real]("v")
				tap := a.Assume()
				table := a.Have(
					"The carriers used for freshness come from the leaf groups",
					"(λi:num. «leaves»(i).carrier) = (λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier))",
					By(At(carriers, B, a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. X(n, i - 1)"))))
				a.Do(table.RwRev())
				height := a.Have(
					"There are no gates below this row",
					"n - n = 0",
					ByArith())
				a.Do(Simp(Fwd(height), Fwd(FarGateDef)))
				place := a.TermAs[Nat]("j + 1")
				offset := a.Have(
					"Slot j + 1 holds the group and sector of the jth far leaf",
					"«leaves»(j + 1) = X(n, j) ∧ «sectors»(j + 1) = far_sector(η, n, j)",
					ByArith(LeafSectorDef.At(η, n, place)))
				a.Show(
					"A fresh leaf pays no deficit",
					ByArith(
						probe,
						inputs,
						tap,
						offset,
						FreshLeafDeficit.At(
							a.TermAs[Set[Set[index]]]("«U»"),
							a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
							a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
							a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
							a.TermAs[Nat]("2 ^ n + 1"),
							a.TermAs[Fun[Nat, GroupOps[Nat]]]("«leaves»"),
							a.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»"),
							place,
							v)))
			})
		return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat]) {
			c, e, pitch := a.Unpack2As[Real, Real](TreeGatePitch.At(n), "c", "e")
			bounds := a.Conjuncts(
				pitch,
				"The loss coefficient is at least one",
				"The pitch cutoff is positive",
				"The width and share bounds hold throughout the tree")
			coefficient, cutoff, pitchBounds := bounds[0], bounds[1], bounds[2]

			a.Take(a.TermAs[Real]("«tree» * «factor»"))
			a.Take(e)
			a.Do(SplitConj(
				Case(
					"The geometric sum and the gate coefficient are positive",
					ByArith(
						coefficient,
						cutoff,
						real_pow.OneLessEqPow.At(a.TermAs[Real]("&6"), n),
						real_exp_log.LogPos.At(a.TermAs[Real]("&2")))),
				Case(
					"Fix a realization and a coded tree below the pitch cutoff",
					Derive(func(b *Argument) {
						η := b.FixAs[Real]("η")
						H := b.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
						K := b.FixAs[FieldOps[Complex]]("K")
						Θ := b.FixAs[Set[Real]]("Θ")
						V := b.FixAs[Set[Set[Nat]]]("V")
						C := b.FixAs[Fun[WindowTest, Real]]("C")
						p := b.FixAs[Nat]("p")
						t := b.FixAs[Fun[Nat, Real]]("t")
						Z := b.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
						F := b.FixAs[FieldOps[Nat]]("F")
						k := b.FixAs[Nat]("k")
						Y := b.FixAs[GroupOps[Nat]]("Y")
						B := b.FixAs[GroupOps[Nat]]("B")
						υ := b.FixAs[Fun2[Nat, Nat, Nat]]("υ")
						χ := b.FixAs[Fun2[Nat, Nat, Nat]]("χ")
						X := b.FixAs[Fun2[Nat, Nat, GroupOps[Nat]]]("X")
						ψ := b.FixAs[Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]]("ψ")
						γ := b.FixAs[Fun2[Nat, Nat, Nat]]("γ")
						β := b.FixAs[Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]]("β")
						u := b.FixAs[Real]("u")
						data := b.Conjuncts(
							b.Assume(),
							"Positive pitch",
							"Pitch within the cutoff",
							"Zero window cost",
							"The rescaled limit system",
							"The windows realize their prescribed costs",
							"The angles hold the ends of the sectors of the tree",
							"The codes of the tree",
							"Positive length",
							"The final split is exact",
							"Nonnegative tap depth")
						positivePitch, withinCutoff := data[0], data[1]
						zeroCost, system := data[2], data[3]
						realize := data[4]
						positiveLength, divisible := data[7], data[8]
						tapDepth := data[9]
						angles := b.Conjuncts(
							b.Unfolded(data[5], TreeSectorAnglesDef),
							"Left endpoint of the root",
							"Right endpoint of the root",
							"Left endpoint of the near child",
							"Right endpoint of the near child",
							"Both endpoints of each far sector")
						rootLo, rootHi := angles[0], angles[1]
						nearLo, nearHi, farEndpoints := angles[2], angles[3], angles[4]
						coding := b.Conjuncts(
							b.Unfolded(data[6], ConvolutionTreeCodesDef),
							"The coefficient field",
							"Finiteness of the field",
							"The output coding",
							"The near input coding",
							"The far codings",
							"Convolution at the root",
							"Convolution at each internal gate")
						field, finiteField := coding[0], coding[1]
						outputCode, nearCode, farCodes := coding[2], coding[3], coding[4]
						rootProduct, farProducts := coding[5], coding[6]
						// The tree term is read as the root gate over the near leaf and the far tree.
						b.Do(Unfold(TreeGateDef))

						probe := b.Have(
							"The rescaled windows give a probe limit system",
							"probe_limit_system(«U», «field», «valuation», «price»)",
							By(system, tensor_window.RescaledSystemLimit.At(H, p, t, V, Z)))
						filter := b.Have(
							"The comparisons use one ultrafilter",
							"ultra_on(«U»)",
							By(
								probe,
								probe_limit.ProbeLimitSystemDef.At(b.TermAs[Set[Set[index]]]("«U»"),
									b.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
									b.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
									b.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"))))
						vectors := b.Conjuncts(
							GroupPremises(
								field,
								finiteField,
								positiveLength,
								divisible,
								outputCode,
								nearCode,
								farCodes,
								rootProduct,
								farProducts,
								TreeVectorGates.At(n, F, k, Y, B, υ, χ, X, ψ, γ, β)),
							"The root group is abelian",
							"The root group is finite",
							"The near group is abelian",
							"The near group is finite",
							"Each far group is finite abelian",
							"The root product is biadditive",
							"The far products are biadditive",
							"Half the length is positive",
							"The two halves exhaust the length",
							"The inner splits have positive halves and exact parent lengths")
						rootGroup, rootFinite := vectors[0], vectors[1]
						nearGroup, nearFinite, farGroups := vectors[2], vectors[3], vectors[4]
						rootAdditive, farAdditive := vectors[5], vectors[6]
						positiveHalf, exactHalves, innerLengths := vectors[7], vectors[8], vectors[9]

						sectors := b.Conjuncts(
							GroupPremises(positivePitch, withinCutoff, pitchBounds.At(η)),
							"The loss is at most one eighth",
							"The root mass is nonnegative",
							"All far sectors have positive width",
							"Each gate has compatible intervals with controlled mass and shares")
						smallLoss, nonnegativeMass := sectors[0], sectors[1]
						farWidths, gateBounds := sectors[2], sectors[3]

						root := b.Have(
							"The two root children admit the uniform gate estimates",
							"fst(«near») < snd(«near») ∧ "+
								"fst(far_sector(η, 0, 0)) < snd(far_sector(η, 0, 0)) ∧ "+
								"sector_between(«near», root_sector(η), far_sector(η, 0, 0)) ∧ "+
								"sector_width(root_sector(η), «unit») ≤ «mass» ∧ "+
								"&1 / &3 ≤ gate_share(«near», far_sector(η, 0, 0), root_sector(η)) ∧ "+
								"&1 / &3 ≤ gate_share(far_sector(η, 0, 0), «near», root_sector(η)) ∧ "+
								"&1 / &2 - c * η ≤ gate_share(«near», far_sector(η, 0, 0), root_sector(η)) ∧ "+
								"&1 / &2 - c * η ≤ gate_share(far_sector(η, 0, 0), «near», root_sector(η)) ∧ "+
								"«retainedSubsectors»(«near», root_sector(η), far_sector(η, 0, 0))",
							By(gateBounds.At(
								b.TermAs[Prod[Real, Real]]("«near»"),
								b.TermAs[Prod[Real, Real]]("root_sector(η)"),
								b.TermAs[Prod[Real, Real]]("far_sector(η, 0, 0)"))))
						leaves := b.Have(
							"Fresh far leaves have no deficit",
							"∀j:num. ∀v:real. j < 2 ^ n ∧ &0 ≤ v ⇒ ultra_below(«U», «T»(n, j, v), λz:prod(num, num). &0)",
							By(probe, nearGroup, nearFinite, root, farGroups, farWidths, At(leafLoss, n, η, V, Z, B, X, β)))
						rootShares := b.Have(
							"Both root shares reach a third",
							"sector_between(gate_child(η, root_sector(η), 0), "+
								"    root_sector(η), "+
								"    gate_child(η, root_sector(η), 1)) ∧ "+
								"&1 / &3 ≤ "+
								"gate_share(gate_child(η, root_sector(η), 0), "+
								"    gate_child(η, root_sector(η), 1), "+
								"    root_sector(η)) ∧ "+
								"&1 / &3 ≤ "+
								"gate_share(gate_child(η, root_sector(η), 1), gate_child(η, root_sector(η), 0), root_sector(η))",
							By(root, FarSectorDef))
						inside := b.Have(
							"Each internal node admits the same gate estimates",
							Statement{
								Binders:    "∀d j:num.",
								Hypotheses: []string{"d < n", "j < 2 ^ d"},
								Conclusion: "fst(far_sector(η, suc(d), 2 * j)) < snd(far_sector(η, suc(d), 2 * j)) ∧ " +
									"fst(far_sector(η, suc(d), 2 * j + 1)) < snd(far_sector(η, suc(d), 2 * j + 1)) ∧ " +
									"sector_between(far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, d, j), " +
									"    far_sector(η, suc(d), 2 * j + 1)) ∧ " +
									"sector_width(far_sector(η, d, j), «unit») ≤ «mass» ∧ " +
									"&1 / &3 ≤ " +
									"gate_share(far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, suc(d), 2 * j + 1), " +
									"    far_sector(η, d, j)) ∧ " +
									"&1 / &3 ≤ " +
									"gate_share(far_sector(η, suc(d), 2 * j + 1), " +
									"    far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, d, j)) ∧ " +
									"&1 / &2 - c * η ≤ " +
									"gate_share(far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, suc(d), 2 * j + 1), " +
									"    far_sector(η, d, j)) ∧ " +
									"&1 / &2 - c * η ≤ " +
									"gate_share(far_sector(η, suc(d), 2 * j + 1), " +
									"    far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, d, j)) ∧ " +
									"«retainedSubsectors»(far_sector(η, suc(d), 2 * j), " +
									"    far_sector(η, d, j), " +
									"    far_sector(η, suc(d), 2 * j + 1))",
							},
							Derive(func(a *Argument) {
								d := a.FixAs[Nat]("d")
								j := a.FixAs[Nat]("j")
								node := a.Assume()
								position := a.Have(
									"The sector triple is indexed by the current node",
									"∃a i:num. "+
										"    a < n ∧ "+
										"    i < 2 ^ a ∧ "+
										"    far_sector(η, suc(d), 2 * j) = far_sector(η, suc(a), 2 * i) ∧ "+
										"    far_sector(η, d, j) = far_sector(η, a, i) ∧ "+
										"    far_sector(η, suc(d), 2 * j + 1) = far_sector(η, suc(a), 2 * i + 1)",
									Derive(func(b *Argument) {
										b.Take(d)
										b.Take(j)
										b.Show(
											"These are the prescribed children",
											By(node))
									}))
								a.Show(
									"Apply the pitch bounds to this triple",
									By(
										position,
										gateBounds.At(
											a.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j)"),
											a.TermAs[Prod[Real, Real]]("far_sector(η, d, j)"),
											a.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j + 1)"))))
							}))
						innerShares := b.Have(
							"At every internal node the two shares reach a third",
							Statement{
								Binders:    "∀a i:num.",
								Hypotheses: []string{"a < n", "i < 2 ^ a"},
								Conclusion: "sector_between(far_sector(η, suc(a), 2 * i), " +
									"    far_sector(η, a, i), " +
									"    far_sector(η, suc(a), 2 * i + 1)) ∧ " +
									"&1 / &3 ≤ " +
									"gate_share(far_sector(η, suc(a), 2 * i), " +
									"    far_sector(η, suc(a), 2 * i + 1), " +
									"    far_sector(η, a, i)) ∧ " +
									"&1 / &3 ≤ " +
									"gate_share(far_sector(η, suc(a), 2 * i + 1), far_sector(η, suc(a), 2 * i), far_sector(η, a, i))",
							},
							Derive(func(d *Argument) {
								level := d.FixAs[Nat]("a")
								i := d.FixAs[Nat]("i")
								node := d.Assume()
								d.Show(
									"Read the two lower bounds at this node",
									By(node, inside.At(level, i)))
							}))
						recursion := b.Have(
							"Every far node charges its own gate and the two children at triple depth",
							Statement{
								Binders:    "∀d j:num. ∀v:real.",
								Hypotheses: []string{"d < n", "j < 2 ^ d", "&0 ≤ v"},
								Conclusion: "ultra_below(«U», " +
									"    «T»(d, j, v), " +
									"    λz:prod(num, num). " +
									"        «local»(d, j, v, z) + «T»(suc(d), 2 * j, &3 * v, z) + «T»(suc(d), 2 * j + 1, &3 * v, z))",
							},
							Derive(func(a *Argument) {
								d := a.FixAs[Nat]("d")
								j := a.FixAs[Nat]("j")
								v := a.FixAs[Real]("v")
								node := a.Assume()
								a.Show(
									"Apply the internal part of the tree recursion",
									By(
										system,
										positivePitch,
										rootShares,
										innerShares,
										rootGroup,
										rootFinite,
										nearGroup,
										nearFinite,
										farGroups,
										rootAdditive,
										farAdditive,
										node,
										TreeDeficitRecursion.At(n, η, H, p, t, V, Z, Y, B, X, γ, β, v, d, j)))
							}))
						zero := b.TermAs[Nat]("0")
						rootLength := b.Have(
							"The first far node and the near leaf split the output length evenly",
							"0 ≤ n ∧ 0 < 2 ^ 0 ∧ 2 * div(k, 2) ≤ k ∧ vector_coding(F, 2 * div(k, 2), Y, υ)",
							ByArith(exactHalves, outputCode))
						rootStep := b.Have(
							"With a nonempty far subtree only that child contributes a further deficit",
							Statement{
								Hypotheses: []string{"0 < n"},
								Conclusion: "ultra_below(«U», " +
									"    «R», " +
									"    λz:prod(num, num). " +
									"        «fresh»(γ, Y, root_sector(η), B, X(0, 0), «near», far_sector(η, 0, 0), u, z) + " +
									"        «T»(0, 0, &3 * u, z))",
							},
							Derive(func(a *Argument) {
								positive := a.Assume()
								depth := a.Have(
									"The first far node has full height",
									"n - 0 = n",
									ByArith())
								a.Do(depth.Rw())
								a.Show(
									"Use the root part of the recursion at the first far node",
									By(a.Unfolded(
										GroupPremises(
											system,
											positivePitch,
											rootShares,
											innerShares,
											rootGroup,
											rootFinite,
											nearGroup,
											nearFinite,
											farGroups,
											rootAdditive,
											farAdditive,
											positive,
											tapDepth,
											rootLength,
											TreeDeficitRecursion.At(n, η, H, p, t, V, Z, Y, B, X, γ, β, u, zero, zero)),
										TreeGateDef)))
							}))
						farInput := b.Have(
							"The first far node supplies the second half of the root product",
							"abelian_group_on(X(0, 0)) ∧ "+
								"finite(X(0, 0).carrier) ∧ "+
								"fst(far_sector(η, 0, 0)) ∈ Θ ∧ "+
								"snd(far_sector(η, 0, 0)) ∈ Θ ∧ "+
								"vector_coding(F, div(k, 2), X(0, 0), ψ(0, 0))",
							ByArith(rootLength, farGroups.At(zero, zero), farCodes.At(zero, zero), farEndpoints.At(zero, zero)))
						// The root estimate uses only the two active slots of the group and sector tables.
						rootGateBound := func(
							a *Argument,
							groups *Expr[Fun[Nat, GroupOps[Nat]]],
							intervals *Expr[Fun[Nat, Prod[Real, Real]]],
							slots Fact,
						) Action {
							return By(
								system,
								zeroCost,
								realize,
								probe,
								field,
								finiteField,
								coefficient,
								positivePitch,
								smallLoss,
								nonnegativeMass,
								positiveHalf,
								rootLength,
								farInput,
								tapDepth,
								nearGroup,
								nearFinite,
								rootGroup,
								rootFinite,
								nearLo,
								nearHi,
								rootLo,
								rootHi,
								rootAdditive,
								nearCode,
								rootProduct,
								root,
								slots,
								At(
									activeGate,
									H,
									p,
									t,
									V,
									Z,
									C,
									K,
									Θ,
									groups,
									intervals,
									Y,
									γ,
									a.TermAs[Prod[Real, Real]]("root_sector(η)"),
									u,
									F,
									a.TermAs[Nat]("div(k, 2)"),
									χ,
									a.TermAs[Fun2[Nat, Nat, Nat]]("ψ(0, 0)"),
									υ,
									k,
									c,
									η,
									B,
									a.TermAs[GroupOps[Nat]]("X(0, 0)"),
									a.TermAs[Prod[Real, Real]]("«near»"),
									a.TermAs[Prod[Real, Real]]("far_sector(η, 0, 0)")))
						}
						rootLoss := b.Have(
							"The root on two fresh inputs obeys the single gate bound",
							"ultra_below(«U», «G», λz:prod(num, num). u * «budget»)",
							Derive(func(a *Argument) {
								table := a.Have(
									"Identify the carrier table with that of the two input groups",
									"(λi:num. COND(i = 0, B, X(0, 0)).carrier) = (λi:num. COND(i = 0, B.carrier, X(0, 0).carrier))",
									By(At(carriers, B, a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. X(0, 0)"))))
								a.Do(table.RwRev())

								inputs := a.Have(
									"Slots zero and one carry the near leaf and the first far group",
									"COND(0 = 0, B, X(0, 0)) = B ∧ "+
										"COND(1 = 0, B, X(0, 0)) = X(0, 0) ∧ "+
										"COND(0 = 0, «near», far_sector(η, 0, 0)) = «near» ∧ "+
										"COND(1 = 0, «near», far_sector(η, 0, 0)) = far_sector(η, 0, 0)",
									ByArith())
								a.Show(
									"The two input dimensions are k divided by two",
									rootGateBound(a,
										a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. COND(i = 0, B, X(0, 0))"),
										a.TermAs[Fun[Nat, Prod[Real, Real]]]("λi:num. COND(i = 0, «near», far_sector(η, 0, 0))"),
										inputs))
							}))
						local := b.Have(
							"Every far gate on fresh inputs satisfies the same bound per unit depth",
							Statement{
								Binders:    "∀d j:num. ∀v:real.",
								Hypotheses: []string{"d < n", "j < 2 ^ d", "&0 ≤ v"},
								Conclusion: "ultra_below(«U», «local»(d, j, v), λz:prod(num, num). v * «budget»)",
							},
							Derive(func(a *Argument) {
								d := a.FixAs[Nat]("d")
								j := a.FixAs[Nat]("j")
								v := a.FixAs[Real]("v")
								node := a.Assume()
								children := a.Have(
									"Both children lie in the next row",
									"d ≤ n ∧ suc(d) ≤ n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d) ∧ suc(d) + 1 = d + 2",
									ByArith(node, nat_arith.PowTwoSuc.At(d)))
								lengths := a.Have(
									"The two positive lengths add to the length of the parent",
									"0 < div(k, 2 ^ (d + 2)) ∧ "+
										"2 * div(k, 2 ^ (d + 2)) = div(k, 2 ^ (d + 1)) ∧ "+
										"2 * div(k, 2 ^ (d + 2)) ≤ k",
									By(node, innerLengths.At(d)))
								next := a.TermAs[Nat]("suc(d)")
								left, right := a.TermAs[Nat]("2 * j"), a.TermAs[Nat]("2 * j + 1")
								codes := a.Have(
									"The child codings use equal halves and the parent uses their sum",
									"vector_coding(F, div(k, 2 ^ (d + 2)), X(suc(d), 2 * j), ψ(suc(d), 2 * j)) ∧ "+
										"vector_coding(F, div(k, 2 ^ (d + 2)), X(suc(d), 2 * j + 1), ψ(suc(d), 2 * j + 1)) ∧ "+
										"vector_coding(F, 2 * div(k, 2 ^ (d + 2)), X(d, j), ψ(d, j))",
									ByArith(
										node,
										children,
										lengths,
										farCodes.At(d, j),
										farCodes.At(next, left),
										farCodes.At(next, right)))
								product := a.Have(
									"The gate reads the convolution at this length",
									Statement{
										Binders:    "∀q r:num.",
										Hypotheses: []string{"q ∈ X(suc(d), 2 * j).carrier", "r ∈ X(suc(d), 2 * j + 1).carrier"},
										Conclusion: "β(d, j, q, r) ∈ X(d, j).carrier ∧ " +
											"ψ(d, j, β(d, j, q, r)) = " +
											"field_convolution(F, div(k, 2 ^ (d + 2)), ψ(suc(d), 2 * j, q), ψ(suc(d), 2 * j + 1, r))",
									},
									By(node, farProducts.At(d, j)))
								table := a.Have(
									"Identify the carrier table with that of the two input groups",
									"(λi:num. COND(i = 0, X(suc(d), 2 * j), X(suc(d), 2 * j + 1)).carrier) = "+
										"(λi:num. COND(i = 0, X(suc(d), 2 * j).carrier, X(suc(d), 2 * j + 1).carrier))",
									By(At(
										carriers,
										a.TermAs[GroupOps[Nat]]("X(suc(d), 2 * j)"),
										a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. X(suc(d), 2 * j + 1)"))))
								a.Do(table.RwRev())

								inputs := a.Have(
									"The two slots use the child groups and sectors",
									"COND(0 = 0, X(suc(d), 2 * j), X(suc(d), 2 * j + 1)) = X(suc(d), 2 * j) ∧ "+
										"COND(1 = 0, X(suc(d), 2 * j), X(suc(d), 2 * j + 1)) = X(suc(d), 2 * j + 1) ∧ "+
										"COND(0 = 0, far_sector(η, suc(d), 2 * j), far_sector(η, suc(d), 2 * j + 1)) = "+
										"far_sector(η, suc(d), 2 * j) ∧ "+
										"COND(1 = 0, far_sector(η, suc(d), 2 * j), far_sector(η, suc(d), 2 * j + 1)) = "+
										"far_sector(η, suc(d), 2 * j + 1)",
									ByArith())
								a.Show(
									"Apply the gate estimate to the two child vectors",
									By(
										system,
										zeroCost,
										realize,
										probe,
										field,
										finiteField,
										coefficient,
										positivePitch,
										smallLoss,
										nonnegativeMass,
										children,
										node,
										lengths,
										codes,
										product,
										inputs,
										farGroups.At(d, j),
										farGroups.At(next, left),
										farGroups.At(next, right),
										farEndpoints.At(d, j),
										farEndpoints.At(next, left),
										farEndpoints.At(next, right),
										farAdditive.At(d, j),
										inside.At(d, j),
										At(
											activeGate,
											H,
											p,
											t,
											V,
											Z,
											C,
											K,
											Θ,
											a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. COND(i = 0, X(suc(d), 2 * j), X(suc(d), 2 * j + 1))"),
											a.TermAs[Fun[Nat, Prod[Real, Real]]](
												"λi:num. COND(i = 0, far_sector(η, suc(d), 2 * j), far_sector(η, suc(d), 2 * j + 1))"),
											a.TermAs[GroupOps[Nat]]("X(d, j)"),
											a.TermAs[Fun2[Nat, Nat, Nat]]("β(d, j)"),
											a.TermAs[Prod[Real, Real]]("far_sector(η, d, j)"),
											v,
											F,
											a.TermAs[Nat]("div(k, 2 ^ (d + 2))"),
											a.TermAs[Fun2[Nat, Nat, Nat]]("ψ(suc(d), 2 * j)"),
											a.TermAs[Fun2[Nat, Nat, Nat]]("ψ(suc(d), 2 * j + 1)"),
											a.TermAs[Fun2[Nat, Nat, Nat]]("ψ(d, j)"),
											k,
											c,
											η,
											a.TermAs[GroupOps[Nat]]("X(suc(d), 2 * j)"),
											a.TermAs[GroupOps[Nat]]("X(suc(d), 2 * j + 1)"),
											a.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j)"),
											a.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j + 1)"))))
							}))
						total := b.Have(
							"Collect the tree factor and the allowance per unit depth",
							"«tree» * «factor» * (u * «mass» * &k * log(&card(F.carrier))) * (&1 / real_sqrt(&k) + η) = "+
								"«tree» * u * «budget»",
							ByArith())
						b.Do(total.Rw())
						b.Cases(b.Term("n = 0"))
						b.Otherwise(
							"The root has a far subtree",
							func(a *Argument, nonzero Fact) {
								base := a.Have(
									"The zero-depth condition is vacuous",
									"n = 0 ⇒ «R» = «G»",
									By(nonzero))
								a.Show(
									"Sum the gate bounds with depth multiplied by three at each step",
									By(
										filter,
										leaves,
										recursion,
										local,
										tapDepth,
										rootLoss,
										base,
										rootStep,
										TreeDeficitBound.At(
											a.TermAs[Set[Set[index]]]("«U»"),
											n,
											a.TermAs[Fun[Nat, Fun3[Nat, Real, index, Real]]]("«T»"),
											a.TermAs[Fun[Nat, Fun3[Nat, Real, index, Real]]]("«local»"),
											a.TermAs[Real]("«budget»"),
											u,
											a.TermAs[Fun[index, Real]]("«R»"),
											a.TermAs[Fun[index, Real]]("«G»"))))
							})
						b.When(
							"At depth zero the root is already a fresh binary gate",
							func(a *Argument, empty Fact) {
								single := a.Have(
									"The geometric sum contains just the root",
									"«tree» = &1",
									ByArith(empty, real_pow.PowExpZeroClause.At(a.TermAs[Real]("&6"))))
								charge := a.Have(
									"Only one gate contributes",
									"«tree» * u * «budget» = u * «budget»",
									ByArith(single))
								a.Do(charge.Rw())
								slots := a.Have(
									"The two active leaves carry precisely the two root inputs",
									"«leaves»(0) = B ∧ "+
										"«leaves»(1) = X(0, 0) ∧ "+
										"«sectors»(0) = «near» ∧ "+
										"«sectors»(1) = far_sector(η, 0, 0)",
									ByArith(empty, LeafSectorDef.At(η, n, zero), LeafSectorDef.At(η, n, a.TermAs[Nat]("1"))))
								leaf := a.Have(
									"The far node is the second leaf",
									"«far»(n, 0, 0) = term_leaf⟨D:prod(num, num)⟩(1)",
									Simp(Fwd(empty), Fwd(FarGateDef)),
									ByArith())
								arity := a.Have(
									"There are exactly two leaves",
									"2 ^ n + 1 = 2",
									ByArith(empty))
								table := a.Have(
									"Take the carrier table of the actual leaves",
									"(λi:num. «leaves»(i).carrier) = (λi:num. COND(i = 0, B.carrier, X(n, i - 1).carrier))",
									By(At(carriers, B, a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. X(n, i - 1)"))))
								a.Do(table.RwRev(), leaf.Rw(), arity.Rw())
								a.Show(
									"Use the gate estimate on the original leaf tables",
									rootGateBound(a,
										a.TermAs[Fun[Nat, GroupOps[Nat]]]("«leaves»"),
										a.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»"),
										slots))
							})
					}))))
		})
	}),
})}
