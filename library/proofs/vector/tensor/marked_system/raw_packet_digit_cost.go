package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketDigitCost transports an upper bound by equality of the quotient
// costs on the letter and digit windows. Each leaf letter depends only on
// the digits in its sector. Its quotient reading agrees with f on assignments.
var RawPacketDigitCost = rawPacketDigitCostThm{family.Add(registry.ProofEntry{
	Name: "RawPacketDigitCost",
	Key:  "prop_24b145585206d83d",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀h:real. " +
			"∀f:((num → complex) → num). " +
			"∀V:set(set(num)). " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀L:window_test. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀β:(num → num → num). " +
			"∀Y:(prod(num, num) → real). " +
			"∀m:num. " +
			"∀R:(num → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀l:(num → num). " +
			"∀v:(num → num → num).",
		Hypotheses: []string{"batch_ring_on(K, Θ, x, G, δ, μ)",
			"tree_packet_on(K, x, G, B)",
			"packet_shadow(K, Θ, x, G, δ, μ, B, «frame», packet_output(K, Θ, x, G, δ, μ, B))",
			"rescaled_limit_system(H, 2, t, V, Z)",
			"L.arity = «count»",
			"L.alphabet = «frame».alphabet",
			"L.sector = «frame».sector",
			"L.legs = «count»",
			"L.tapped = «coord»",
			"L.site = «origin»",
			"window_test_on(K, Θ, L)",
			"probe_limit_system(«U», «field», «valuation», «price»)",
			"probe_limit_context(«U», «field», «valuation», «body»)",
			"literal_quotient(batch_structure(K, calibration_batch(G), δ), «rank», X, φ, β)",
			"∀b:(num → complex). " +
				"    b ∈ batch_vectors(K, calibration_batch(G)) ⇒ φ(batch_coordinates(K, b)) = f(b)",
			"term_formed(«U», «family», «sectors», «rawLeaves», «reduced»)",
			"term_group(«family», «reduced») = «groups»",
			"term_sector(«sectors», «reduced») = «root»",
			"ultra_below(«U», «rawCost», Y)",
			"∀j:num. " +
				"    j < m ⇒ " +
				"    J(j) = «sectors»(l(j)) ∧ " +
				"    l(j) < «arity» ∧ " +
				"    abelian_group_on(R(j)) ∧ " +
				"    finite(R(j).carrier) ∧ " +
				"    (∀b:num. b ∈ B.letters(l(j)) ⇒ v(j, b) ∈ R(j).carrier)",
			"∀k:num. " +
				"    k < «arity» ⇒ " +
				"    ∀y:(num → num). " +
				"        (∀j:num. j < m ∧ l(j) = k ⇒ y(j) ∈ R(j).carrier) ⇒ " +
				"        ∃!b:num. b ∈ B.letters(k) ∧ (∀j:num. j < m ∧ l(j) = k ⇒ v(j, b) = y(j))"},
		Conclusion: "∃a:((num → num) → num → num). " +
			"    (∀y:(num → num). " +
			"        y ∈ «choices» ⇒ " +
			"        (∀k:num. " +
			"            k < «arity» ⇒ " +
			"            a(y, k) ∈ B.letters(k) ∧ «value»(k, a(y, k)) = f(«batch»(k, a(y, k)))) ∧ " +
			"        (∀j:num. j < m ⇒ v(j, a(y, l(j))) = y(j))) ∧ " +
			"    (∀k:num. ∀y y₁:(num → num). " +
			"        k < «arity» ∧ " +
			"        y ∈ «choices» ∧ " +
			"        y₁ ∈ «choices» ∧ " +
			"        (∀j:num. j < m ∧ J(j) = «sectors»(k) ⇒ y(j) = y₁(j)) ⇒ " +
			"        a(y, k) = a(y₁, k)) ∧ " +
			"    term_formed(«U», «family», «sectors», «leaves», «tree») ∧ " +
			"    term_group(«family», «tree») = «groups» ∧ " +
			"    term_sector(«sectors», «tree») = «root» ∧ " +
			"    term_list_on(«U», " +
			"        «field», " +
			"        «valuation», " +
			"        «price», " +
			"        «fresh», " +
			"        «family», " +
			"        «sectors», " +
			"        «packed»(a), " +
			"        «leaves», " +
			"        «list», " +
			"        «outputs», " +
			"        1) ∧ " +
			"    (∀k:num. " +
			"        k ∈ «leaves» ⇒ " +
			"        probe_limit_supplied(«U», " +
			"            «field», " +
			"            «valuation», " +
			"            «price», " +
			"            «fresh», " +
			"            λi:prod(num, num). probe_tap(«field»(i), X, «sectors»(k), depth_site(&0)), " +
			"            («packed»(a))(k))) ∧ " +
			"    ultra_below(«U», «cost»(a), Y)",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(h))"},
			{Name: "taps", Text: "λi:D. λj:num. «tap»(i)"},
			{Name: "inputTap", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a))"},
			{Name: "singleton", Text: "λj:num. t"},
			{Name: "Q", Text: "λj:num. X(j).carrier"},
			{Name: "words", Text: "indexed_functions({j:num | j < m}, λj:num. 0, «Q»)"},
			{Name: "digits", Text: "λi:D. fresh_context(K(i), m, «Q», I)"},
			{Name: "out", Text: "λi:D. probe_tap(K(i), Y, J, depth_site(&0))"},
			{Name: "origin", Text: "λj:num. depth_site(&0)"},
			{Name: "sets", Text: "λj:num. R(j).carrier"},
			{Name: "choices", Text: "indexed_functions({j:num | j < m}, λj:num. 0, «sets»)"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "count", Text: "window_far_leaves(x) + 1"},
			{Name: "arity", Text: "2 ^ window_tree_depth(x) + 1"},
			{Name: "coord", Text: "λk:num. λy:(num → num). y(k)"},
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "body", Text: "λi:prod(num, num). window_test_body(«field»(i), L)"},
			{Name: "rank", Text: "calibration_batch(G) * nf_degree(K)"},
			{Name: "sectors", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "groups", Text: "λi:prod(num, num). X"},
			{Name: "family", Text: "λk:num. «groups»"},
			{Name: "rawLeaves", Text: "{k:num | k ≤ window_far_leaves(x)}"},
			{Name: "leaves", Text: "{k:num | k < «arity»}"},
			{Name: "reduced", Text: "literal_reduce(«sectors», " +
				"    «groups», " +
				"    λi:prod(num, num). φ, " +
				"    λi:prod(num, num). β, " +
				"    tree_term(calibration_pitch(G), log(&G)^5, window_tree_depth(x)))"},
			{Name: "tree", Text: "tree_gate⟨D:prod(num, num)⟩(calibration_pitch(G), " +
				"    window_tree_depth(x), " +
				"    β, " +
				"    X, " +
				"    λs j:num. β, " +
				"    λs j:num. X)"},
			{Name: "batch", Text: "λk b:num. batch_apply(calibration_batch(G), μ(k), B.decode(k, b))"},
			{Name: "value", Text: "λk b:num. φ(batch_coordinates(K, «batch»(k, b)))"},
			{Name: "reading", Text: "λk:num. λi:prod(num, num). λy:(num → num). «value»(k, y(k))"},
			{Name: "outputs", Text: "λi:prod(num, num). λj:num. " +
				"    probe_tap(«field»(i), X, «root», depth_site(h))"},
			{Name: "fresh", Text: "λi:prod(num, num). fresh_context(«field»(i), m, «sets», J)"},
			{Name: "packed", Text: "λa:((num → num) → num → num). λk:num. λi:prod(num, num). λy:(num → num). " +
				"    «value»(k, a(y, k))"},
			{Name: "list", Text: "λj:num. «tree»"},
			{Name: "rawCost", Text: "term_list_cost(«U», " +
				"    «field», " +
				"    «valuation», " +
				"    «price», " +
				"    «body», " +
				"    «family», " +
				"    «sectors», " +
				"    «reading», " +
				"    λj:num. «reduced», " +
				"    «outputs», " +
				"    1)"},
			{Name: "cost", Text: "λa:((num → num) → num → num). " +
				"    term_list_cost(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        «fresh», " +
				"        «family», " +
				"        «sectors», " +
				"        «packed»(a), " +
				"        «list», " +
				"        «outputs», " +
				"        1)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			farReduction := ctx.Lemma("∀η s:real. "+
				"∀S:(num → prod(real, real)). "+
				"∀X:(D → group_ops(num)). "+
				"∀φ:(D → (num → int) → num). "+
				"∀β:(D → num → num → num). "+
				"∀n d j:num. "+
				"    literal_reduce(S, X, φ, β, far_term(η, s, n, d, j)) = "+
				"    far_gate(η, λu v:num. β, λu v:num. X, n, d, j)",
				func(a *Argument) {
					a.Induct("n")
					a.Base(
						"Both trees start at leaf j + 1",
						Simp(Fwd(FarTermDef), Fwd(term_circuit.LiteralReduceDef), Fwd(FarGateDef)),
						Basic())
					a.Step(
						"Reduction puts the same gate over the two reduced children",
						func(b *Argument, children Fact) {
							b.Do(Simp(Fwd(FarTermDef), Fwd(term_circuit.LiteralReduceDef), Fwd(FarGateDef)), By(children))
						})
				})
			singleton := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀Z:(num → D → group_ops(num)). " +
					"∀S:(num → prod(real, real)). " +
					"∀l:(num → D → (num → num) → num). " +
					"∀N:set(num). " +
					"∀t:gate_term(D). " +
					"∀a h:real.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"∀m:num. " +
						"    m ∈ N ⇒ " +
						"    probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m)) ∧ " +
						"    probe_limit_supplied(U, K, ν, p, C, «inputTap»(m), l(m))",
					"term_formed(U, Z, S, N, t)",
				},
				Conclusion: "term_list_on(U, K, ν, p, C, Z, S, l, N, «singleton», «taps», 1)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					Z *Arrow2[Nat, D, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					N *Expr[Set[Nat]],
					t *Expr[GateTerm[D]],
					a, h *Expr[Real],
					system, context, inputs, formed Fact,
				) {
					_, _, _, _, evaluated := arg.Unpack4As[Fun2[D, Nat, ConeProbe[A]], Fun3[D, Nat, Fun[Nat, Nat], Nat], Nat, Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]](
						GroupPremises(
							system,
							context,
							inputs,
							formed,
							term_circuit.TermSingleTapEvaluation.At(U, K, ν, p, C, Z, S, l, N, t, a, a)))
					output := arg.Have(
						"The tempered output has an ordered sector and finite abelian groups on a large set",
						"fst(term_sector(S, t)) < snd(term_sector(S, t)) ∧ "+
							"{i:D | abelian_group_on(term_group(Z, t, i)) ∧ finite(term_group(Z, t, i).carrier)} ∈ U",
						By(arg.Unfolded(evaluated, term_circuit.ProbeLimitTemperedDef)))
					X := arg.TermAs[Fun[D, GroupOps[Nat]]]("term_group(Z, t)")
					I := arg.TermAs[Prod[Real, Real]]("term_sector(S, t)")
					below := arg.Have(
						"The depth h tap lies below itself",
						"probe_limit_below(U, K, p, «tap», «tap»)",
						By(output, system, term_circuit.ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, X, I, h)))
					bounded := arg.Have(
						"Use depth h for both bounds",
						"probe_limit_bounded(U, K, ν, p, term_group(Z, t), term_sector(S, t), «tap»)",
						By(
							output,
							system,
							below,
							term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, X, I, h),
							term_circuit.ProbeLimitBoundedDef.At(U, K, ν, p, X, I, arg.TermAs[Fun[D, ConeProbe[A]]]("«tap»"))))
					arg.Show(
						"The tempered inputs and bounded output make the singleton list admissible",
						By(
							inputs,
							formed,
							bounded,
							term_circuit.TermListOnDef.At(
								U,
								K,
								ν,
								p,
								C,
								Z,
								S,
								l,
								N,
								arg.TermAs[Fun[Nat, GateTerm[D]]]("«singleton»"),
								arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»"),
								arg.TermAs[Nat]("1"))))
				})
			originTap := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀m:num. " +
					"∀X:(num → group_ops(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀Y:group_ops(num). " +
					"∀J:prod(real, real). " +
					"∀g:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"∀j:num. j < m ⇒ abelian_group_on(X(j)) ∧ finite(«Q»(j)) ∧ fst(I(j)) < snd(I(j))",
					"fst(J) < snd(J)",
					"abelian_group_on(Y)",
					"finite(Y.carrier)",
					"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ g(i, x) ∈ Y.carrier",
					"∀i:D. ∀x y:(num → num). " +
						"    x ∈ «words» ∧ y ∈ «words» ∧ (∀j:num. j < m ∧ I(j) = J ⇒ x(j) = y(j)) ⇒ g(i, x) = g(i, y)",
				},
				Conclusion: "probe_limit_supplied(U, K, ν, p, «digits», «out», g)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					m *Expr[Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					Y *Expr[GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					g *Arrow2[D, Fun[Nat, Nat], Nat],
					system, digits, width, abelian, finite, values, local Fact,
				) {
					fixed := a.Have(
						"Placing every coordinate at the origin leaves the fresh context unchanged",
						"(λi:D. cone_place(«digits»(i), «origin»)) = «digits»",
						Simp(
							Fwd(cone_context.ConePlaceDef),
							Fwd(convolution_window.FreshContextDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeBodyDef),
							Fwd(plane_sector.DepthSiteDef)),
						Basic())
					zero := a.TermAs[Real]("&0")
					placed := a.Have(
						"The digit function only needs coordinates in the output sector",
						"probe_limit_supplied(U, K, ν, p, λi:D. cone_place(«digits»(i), «origin»), «out», g)",
						By(
							abelian,
							finite,
							local,
							values,
							digits,
							width,
							system,
							real_order_ring.LessEqRefl.At(zero),
							FreshPlacedFunctionTap.At(
								U, K, ν, p, m, X, I, a.TermAs[Fun[Nat, Real]]("λj:num. &0"), Y, J, zero, g)))
					a.Show(
						"Read the tap on the fresh context",
						fixed.Rw(),
						By(placed))
				})
			uniqueLetter := ctx.Lemma(Statement{
				Binders: "∀m k:num. " +
					"∀R:(num → group_ops(num)). " +
					"∀J S:(num → prod(real, real)). " +
					"∀l:(num → num). " +
					"∀v:(num → num → num). " +
					"∀A:set(num). " +
					"∀y y₁:(num → num). " +
					"∀b c:num.",
				Hypotheses: []string{
					"∀j:num. j < m ⇒ J(j) = S(l(j))",
					"∀z:(num → num). " +
						"    (∀j:num. j < m ∧ l(j) = k ⇒ z(j) ∈ R(j).carrier) ⇒ " +
						"    ∃!u:num. u ∈ A ∧ (∀j:num. j < m ∧ l(j) = k ⇒ v(j, u) = z(j))",
					"y ∈ «choices»", "b ∈ A", "c ∈ A",
					"∀j:num. j < m ∧ l(j) = k ⇒ v(j, b) = y(j)",
					"∀j:num. j < m ∧ l(j) = k ⇒ v(j, c) = y₁(j)",
					"∀j:num. j < m ∧ J(j) = S(k) ⇒ y(j) = y₁(j)"},
				Conclusion: "b = c",
			}, func(
				a *Argument,
				m, k *Expr[Nat],
				R *Arrow[Nat, GroupOps[Nat]],
				J, S *Arrow[Nat, Prod[Real, Real]],
				l *Arrow[Nat, Nat],
				v *Arrow2[Nat, Nat, Nat],
				A *Expr[Set[Nat]],
				y, y1 *Arrow[Nat, Nat],
				b, c *Expr[Nat],
				sectors, unique, word, left, right, first, second, same Fact,
			) {
				matches := a.Have(
					"The second letter also gives the first word on this leaf",
					"∀j:num. j < m ∧ l(j) = k ⇒ v(j, c) = y(j)",
					By(Normalized, sectors, second, same))
				valid := a.Have(
					"The digits at this leaf belong to their carriers",
					"∀j:num. j < m ∧ l(j) = k ⇒ y(j) ∈ R(j).carrier",
					ByIndex(word))
				a.Show(
					"Both letters encode the same admissible digits",
					By(unique.At(y), first, matches, valid, left, right))
			})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					B *Expr[TreePacket],
					h *Expr[Real],
					f *Arrow[Fun[Nat, Complex], Nat],
					V *Expr[Set[Set[Nat]]],
					t *Arrow[Nat, Real],
					Z *Arrow[Nat, WindowSystem[Nat]],
					L *Expr[WindowTest],
					X *Expr[GroupOps[Nat]],
					φ *Arrow[Fun[Nat, Int], Nat],
					β *Arrow2[Nat, Nat, Nat],
					Y *Arrow[Prod[Nat, Nat], Real],
					m *Expr[Nat],
					R *Arrow[Nat, GroupOps[Nat]],
					J *Arrow[Nat, Prod[Real, Real]],
					l *Arrow[Nat, Nat],
					v *Arrow2[Nat, Nat, Nat],
					ring, packet, shadow, rescaled, arity, alphabet, sectors, legs, coordinate, sites, test Fact,
					system, context, quotient, agrees, formed, rootGroup, rootSector, priceBound, digits, unique Fact,
				) {
					type index = Prod[Nat, Nat]
					type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
					U := a.TermAs[Set[Set[index]]]("«U»")
					field := a.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
					ν := a.TermAs[Fun2[index, scalar, Real]]("«valuation»")
					price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
					groups := a.TermAs[Fun2[Nat, index, GroupOps[Nat]]]("«family»")
					S := a.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»")

					tree := a.Have(
						"The near leaf and the reduced far subtree form the homogeneous gate tree",
						"«reduced» = «tree»",
						Simp(Fwd(TreeTermDef), Fwd(term_circuit.LiteralReduceDef), Fwd(TreeGateDef)),
						By(farReduction))
					active := a.Have(
						"A leaf index runs from zero through the number of far leaves",
						"∀k:num. k < «arity» ⇔ k ≤ window_far_leaves(x)",
						ByArith(double_window.WindowFarLeavesDef.At(x)))
					indices := a.Have(
						"The two descriptions give the same leaf set",
						"«rawLeaves» = «leaves»",
						BySets(active))
					count := a.Have(
						"The near leaf contributes one extra coordinate",
						"«count» = «arity»",
						Simp(Fwd(double_window.WindowFarLeavesDef)),
						Basic())
					additive := a.Have(
						"The quotient is additive on the batch coordinates",
						"literal_additive(«rank», X, φ)",
						By(
							quotient,
							term_circuit.LiteralQuotientDef.At(
								a.TermAs[Fun3[Nat, Nat, Nat, Int]]("batch_structure(K, calibration_batch(G), δ)"),
								a.TermAs[Nat]("«rank»"),
								X,
								φ,
								β)))
					image := a.Unfolded(additive, term_circuit.LiteralAdditiveDef)
					inputs := a.Have(
						"The original window supplies every quotient reading at the origin",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k ∈ «rawLeaves»"},
							Conclusion: "probe_limit_tempered(«U», " +
								"    «field», " +
								"    «valuation», " +
								"    «price», " +
								"    «body», " +
								"    «groups», " +
								"    «sectors»(k), " +
								"    «reading»(k)) ∧ " +
								"probe_limit_supplied(«U», " +
								"    «field», " +
								"    «valuation», " +
								"    «price», " +
								"    «body», " +
								"    λi:prod(num, num). probe_tap(«field»(i), X, «sectors»(k), depth_site(&0)), " +
								"    «reading»(k))",
						},
						By(
							shadow,
							rescaled,
							arity,
							sectors,
							legs,
							coordinate,
							sites,
							test,
							additive,
							At(RawPacketLeafTaps, H, K, Θ, V, Z, x, G, δ, μ, B, a.TermAs[Nat]("2"), t, L, X, φ)))
					original := a.Have(
						"Tap the reduced tree at depth h on the original window",
						"term_list_on(«U», "+
							"    «field», "+
							"    «valuation», "+
							"    «price», "+
							"    «body», "+
							"    «family», "+
							"    «sectors», "+
							"    «reading», "+
							"    «rawLeaves», "+
							"    λj:num. «reduced», "+
							"    λi:prod(num, num). λj:num. "+
							"        probe_tap(«field»(i), "+
							"            term_group(«family», «reduced», i), "+
							"            term_sector(«sectors», «reduced»), "+
							"            depth_site(h)), "+
							"    1)",
						By(
							system,
							context,
							inputs,
							formed,
							At(
								singleton,
								U,
								field,
								ν,
								price,
								a.TermAs[Fun[index, ConeContext[scalar]]]("«body»"),
								groups,
								S,
								a.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("«reading»"),
								a.TermAs[Set[Nat]]("«rawLeaves»"),
								a.TermAs[GateTerm[index]]("«reduced»"),
								a.TermAs[Real]("&0"),
								h)))
					a.Do(rootGroup.Rw(), rootSector.Rw(), tree.Rw(), indices.Rw(), count.Rw())

					frame := a.Have(
						"The leaf test inherits each packet alphabet and sector",
						"∀k:num. k < «arity» ⇒ L.alphabet(k) = B.letters(k) ∧ L.sector(k) = «sectors»(k)",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							inside := b.Assume()
							b.Do(alphabet.Rw(), sectors.Rw())
							data := b.Conjuncts(
								b.Unfolded(shadow, PacketShadowDef),
								"The frame has no masks",
								"The frame has no windows",
								"The frame is a test",
								"The leaves fit in the frame",
								"The frame has an extra output leg",
								"The frame reads each packet leaf at its own coordinate",
								"The output lies at the origin",
								"The output has root type",
								"The output reading distinguishes the output fibres",
								"The output is a batch vector",
								"Leaf bounds control each output embedding",
								"Adjoining the packet gives a literal shadow",
								"The shadow has a common price bound")
							b.Show(
								"Read the active coordinate of the packet shadow",
								By(inside, data[5].At(k), active.At(k)))
						}))
					letters := a.Have(
						"Each letter set is finite and inhabited in an ordered sector",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k < «arity»"},
							Conclusion: "«sectors»(k) = L.sector(k) ∧ " +
								"finite(L.alphabet(k)) ∧ " +
								"L.alphabet(k) ≠ ∅ ∧ " +
								"fst(L.sector(k)) < snd(L.sector(k))",
						},
						Derive(func(b *Argument) {
							data := b.Conjuncts(
								b.Unfolded(test, window_product_formula.WindowTestOnDef),
								"The alphabets and sectors are admissible",
								"The test sites lie in the plane",
								"The readings separate assignments",
								"The masks satisfy their bounds",
								"The windows satisfy their bounds")
							b.Do(By(data[0], arity, frame))
						}))
					maps := a.Have(
						"Digit maps on packet letters also act on window letters",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < m"},
							Conclusion: "J(j) = «sectors»(l(j)) ∧ " +
								"l(j) < «arity» ∧ " +
								"abelian_group_on(R(j)) ∧ " +
								"finite(R(j).carrier) ∧ " +
								"(∀b:num. b ∈ L.alphabet(l(j)) ⇒ v(j, b) ∈ R(j).carrier)",
						},
						By(digits, frame))
					coding := a.Have(
						"Each admissible tuple of digits determines a unique window letter",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k < «arity»"},
							Conclusion: "∀y:(num → num). " +
								"    (∀j:num. j < m ∧ l(j) = k ⇒ y(j) ∈ R(j).carrier) ⇒ " +
								"    ∃!b:num. b ∈ L.alphabet(k) ∧ (∀j:num. j < m ∧ l(j) = k ⇒ v(j, b) = y(j))",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							inside := b.Assume()
							same := b.Have(
								"The two alphabets agree on this leaf",
								"L.alphabet(k) = B.letters(k)",
								By(inside, frame.At(k)))
							b.Show(
								"Apply uniqueness in the packet alphabet",
								same.Rw(),
								By(inside, unique.At(k)))
						}))
					values := a.Have(
						"The quotient reads every letter into the finite abelian group X",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k < «arity»"},
							Conclusion: "abelian_group_on(X) ∧ " +
								"finite(X.carrier) ∧ " +
								"(∀b:num. b ∈ L.alphabet(k) ⇒ «value»(k, b) ∈ X.carrier)",
						},
						By(image))
					σ, unpacked := a.UnpackAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
						GroupPremises(system, arity, legs, coordinate, sites, letters, maps, coding, values, original,
							WindowLetterUnpack.At(
								U,
								field,
								ν,
								price,
								L,
								a.TermAs[Nat]("«arity»"),
								m,
								S,
								J,
								l,
								R,
								v,
								a.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. X"),
								a.TermAs[Fun2[Nat, Nat, Nat]]("«value»"),
								a.TermAs[Fun[Nat, GateTerm[index]]]("«list»"),
								a.TermAs[Fun2[index, Nat, ConeProbe[scalar]]]("«outputs»"),
								a.TermAs[Nat]("1"))),
						"σ")
					result := a.Conjuncts(
						unpacked,
						"The decoded window word gives back each digit",
						"The list is admissible on fresh digits",
						"Decoding preserves the list cost")
					inverse := result[0]

					member := a.Have(
						"Each decoded coordinate is a packet letter",
						"∀k:num. ∀y:(num → num). k < «arity» ∧ y ∈ «choices» ⇒ σ(y, k) ∈ B.letters(k)",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							inside := b.Assume()
							window := b.Have(
								"The decoded word lies in the window alphabet at this index",
								"σ(y, k) ∈ L.alphabet(k)",
								ByIndex(inverse.At(y), inside))
							b.Do(By(window, inside, frame.At(k)))
						}))
					reads := a.Have(
						"On admissible words the coordinate quotient agrees with the batch reading",
						Statement{
							Binders:    "∀y:(num → num).",
							Hypotheses: []string{"y ∈ «choices»"},
							Conclusion: "(∀k:num. " +
								"    k < «arity» ⇒ σ(y, k) ∈ B.letters(k) ∧ «value»(k, σ(y, k)) = f(«batch»(k, σ(y, k)))) ∧ " +
								"(∀j:num. j < m ⇒ v(j, σ(y, l(j))) = y(j))",
						},
						Derive(func(b *Argument) {
							y := b.FixAs[Fun[Nat, Nat]]("y")
							word := b.Assume()
							b.Do(SplitConj(
								Case(
									"Each decoded letter yields an integral batch",
									Derive(func(c *Argument) {
										k := c.FixAs[Nat]("k")
										inside := c.Assume()
										c.Do(By(
											word,
											inside,
											member.At(k, y),
											active.At(k),
											RawLeafIntegral.At(K, Θ, x, G, δ, μ, B, k, c.TermAs[Nat]("σ(y, k)")),
											packet,
											ring,
											agrees.At(c.TermAs[Fun[Nat, Complex]]("«batch»(k, σ(y, k))"))))
									})),
								Case(
									"Decoding preserves all the digits",
									By(word, inverse.At(y)))))
						}))
					locality := a.Have(
						"Agreement on one sector fixes its decoded letter",
						Statement{
							Binders: "∀k:num. ∀y y₁:(num → num).",
							Hypotheses: []string{
								"k < «arity»",
								"y ∈ «choices»",
								"y₁ ∈ «choices»",
								"∀j:num. j < m ∧ J(j) = «sectors»(k) ⇒ y(j) = y₁(j)",
							},
							Conclusion: "σ(y, k) = σ(y₁, k)",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							y, y1 := b.FixAs[Fun[Nat, Nat]]("y"), b.FixAs[Fun[Nat, Nat]]("y₁")
							pair := b.Assume()
							recover := b.Have(
								"Restrict the inverse relation to digits assigned to this leaf",
								"∀z:(num → num). z ∈ «choices» ⇒ ∀j:num. j < m ∧ l(j) = k ⇒ v(j, σ(z, k)) = z(j)",
								By(inverse))
							b.Do(By(
								pair,
								digits,
								unique.At(k),
								recover.At(y),
								recover.At(y1),
								member.At(k, y),
								member.At(k, y1),
								At(
									uniqueLetter,
									m,
									k,
									R,
									J,
									S,
									l,
									v,
									b.TermAs[Set[Nat]]("B.letters(k)"),
									y,
									y1,
									b.TermAs[Nat]("σ(y, k)"),
									b.TermAs[Nat]("σ(y₁, k)"))))
						}))

					width := a.Have(
						"The leaf sectors have positive width",
						"∀k:num. k < «arity» ⇒ fst(«sectors»(k)) < snd(«sectors»(k))",
						By(letters))
					domains := a.Have(
						"Every digit group inherits an ordered leaf sector",
						"∀j:num. j < m ⇒ abelian_group_on(R(j)) ∧ finite(R(j).carrier) ∧ fst(J(j)) < snd(J(j))",
						By(digits, width))
					supply := a.Have(
						"The fresh context supplies each quotient reading at the origin",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k ∈ «leaves»"},
							Conclusion: "probe_limit_supplied(«U», " +
								"    «field», " +
								"    «valuation», " +
								"    «price», " +
								"    «fresh», " +
								"    λi:prod(num, num). probe_tap(«field»(i), X, «sectors»(k), depth_site(&0)), " +
								"    («packed»(σ))(k))",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							indexIn := b.Assume()
							inside := b.Have(
								"The leaf is active",
								"k < «arity»",
								BySets(indexIn))
							outputs := b.Have(
								"The reading takes values in X",
								"∀i:prod(num, num). ∀y:(num → num). y ∈ «choices» ⇒ «packed»(σ, k, i, y) ∈ X.carrier",
								By(image))
							depends := b.Have(
								"The reading factors through the letter fixed by this sector",
								Statement{
									Binders: "∀i:prod(num, num). ∀y y₁:(num → num).",
									Hypotheses: []string{
										"y ∈ «choices»",
										"y₁ ∈ «choices»",
										"∀j:num. j < m ∧ J(j) = «sectors»(k) ⇒ y(j) = y₁(j)",
									},
									Conclusion: "«packed»(σ, k, i, y) = «packed»(σ, k, i, y₁)",
								},
								Derive(func(c *Argument) {
									c.FixAs[index]("i")
									y, y1 := c.FixAs[Fun[Nat, Nat]]("y"), c.FixAs[Fun[Nat, Nat]]("y₁")
									agree := c.Assume()
									c.Do(By(inside, agree, locality.At(k, y, y1)))
								}))
							b.Do(By(
								system,
								image,
								domains,
								inside,
								width.At(k),
								outputs,
								depends,
								At(
									originTap,
									U,
									field,
									ν,
									price,
									m,
									R,
									J,
									X,
									b.TermAs[Prod[Real, Real]]("«sectors»(k)"),
									b.TermAs[Fun2[index, Fun[Nat, Nat], Nat]]("«packed»(σ, k)"))))
						}))
					ultra := a.Have(
						"The probe system carries an ultrafilter",
						"ultra_on(«U»)",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, field, ν, price)))
					bound := a.Have(
						"Transport the original upper bound along the cost equality",
						"ultra_below(«U», «cost»(σ), Y)",
						By(
							ultra,
							result[2],
							priceBound,
							probe_limit.UltraEqualBelow.At(
								U,
								a.TermAs[Fun[index, Real]]("«cost»(σ)"),
								a.TermAs[Fun[index, Real]](
									"term_list_cost(«U», "+
										"    «field», "+
										"    «valuation», "+
										"    «price», "+
										"    «body», "+
										"    «family», "+
										"    «sectors», "+
										"    «reading», "+
										"    «list», "+
										"    «outputs», "+
										"    1)"),
								Y)))
					a.Take(σ)
					a.Show(
						"Use this same decoder for the readings, leaf taps and cost bound",
						By(reads, locality, formed, rootGroup, rootSector, result[1], supply, bound))
				})
		}),
})}
