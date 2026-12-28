package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotCurveBounds compares the singleton and pulled field costs at
// zero through two convex curves. The mapped terms share a gradient,
// so the slot readings bound the field curve. For 2e(qM) ≤ 1 the two
// curves agree at each displacement z ≥ 2(qM)h.
var RawSlotCurveBounds = rawSlotCurveBoundsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotCurveBounds",
	Key:  "prop_6bdbae00c1df6ee4",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀n:num. " +
			"∀I:prod(real, real). " +
			"∀Q:group_ops(num). " +
			"∀L j:(num → num). " +
			"∀X Y R:(num → group_ops(num)). " +
			"∀ω φ κ τ ι:(num → num → num). " +
			"∀u:(num → prod(num, num) → num → num). " +
			"∀q M h e:real. " +
			"∀m:num. " +
			"∀B:(num → set(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀d:(num → real). " +
			"∀V:(num → group_ops(num)). " +
			"∀W:(num → D → group_ops(num)). " +
			"∀b:(num → D → (num → num) → num). " +
			"∀T:(num → gate_term(D)). " +
			"∀H:(num → prod(real, real)). " +
			"∀c:(num → D → (num → num) → num). " +
			"∀P:set(num). " +
			"∀s:gate_term(D).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"&0 ≤ h",
			"&0 ≤ e",
			"∀a:num. a < m ⇒ B(a) ≠ ∅ ∧ finite(B(a)) ∧ fst(J(a)) < snd(J(a))",
			"∀z:real. ∀a:num. " +
				"    a ∈ N ⇒ " +
				"    probe_limit_tempered(U, K, ν, p, «base»(z), Z(a), S(a), l(a)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, «base»(z), «leaves»(z, a), l(a))",
			"term_list_on(U, K, ν, p, «fresh», «constantQ», H, c, P, «single», «one», 1)",
			"term_list_on(U, K, ν, p, «fresh», W, S, b, N, T, «pull», n)",
			"∀a:num. " +
				"    a ∈ P ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh», " +
				"        λi:D. probe_tap(K(i), Q, H(a), depth_site(&0)), " +
				"        c(a))",
			"∀a:num. " +
				"    a ∈ N ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh», " +
				"        λi:D. probe_tap(K(i), W(a, i), S(a), depth_site(&0)), " +
				"        b(a))",
			"term_group(«constantQ», s) = (λi:D. Q)",
			"term_sector(H, s) = I",
			"∀k:num. " +
				"    k < n ⇒ " +
				"    «slotData»(k) ∧ " +
				"    abelian_group_on(X(k)) ∧ " +
				"    finite(X(k).carrier) ∧ " +
				"    abelian_group_on(V(k)) ∧ " +
				"    finite(V(k).carrier) ∧ " +
				"    term_formed(U, Z, S, N, t(k)) ∧ " +
				"    term_group(W, T(k)) = (λi:D. V(k)) ∧ " +
				"    term_sector(S, T(k)) = I ∧ " +
				"    group_homomorphism(X(k), Q, ω(k)) ∧ " +
				"    group_homomorphism(X(k), V(k), φ(k)) ∧ " +
				"    group_homomorphism(V(k), R(k), κ(k)) ∧ " +
				"    «slotValues»(k, λx:num. x) ∧ " +
				"    (∀z:real. «supply»(z, k)) ∧ " +
				"    «singleMatch»(k) ∧ " +
				"    «fieldMatch»(k)",
		},
		Conclusion: "∃F D₁:(real → D → real). " +
			"    ultra_below(U, F(&0), «singletonCost») ∧ " +
			"    ultra_below(U, «pullCost», D₁(&0)) ∧ " +
			"    «convex»(F) ∧ " +
			"    «convex»(D₁) ∧ " +
			"    (∀z:real. ultra_below(U, λi:D. &0, D₁(z)) ∧ ultra_below(U, D₁(z), «bound»(z))) ∧ " +
			"    (∀z:real. " +
			"        &0 ≤ z ∧ &2 * (q * M) * h ≤ z ∧ &2 * e * (q * M) ≤ &1 ⇒ ultra_equal(U, F(z), D₁(z)))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λx:num. x"},
			{Name: "fresh", Text: "λi:D. fresh_context(K(i), m, B, J)"},
			{Name: "base", Text: "λz:real. λi:D. cone_place(«fresh»(i), λa:num. depth_site(-d(a) * z))"},
			{Name: "carried", Text: "λC:(D → cone_context(A)). λw:(num → D → (num → num) → num). λa:num. " +
				"    probe_limit_carry(C, «identity», w(a))"},
			{Name: "constantQ", Text: "λa:num. λi:D. Q"},
			{Name: "single", Text: "λk:num. s"},
			{Name: "one", Text: "λi:D. λk:num. probe_tap(K(i), Q, I, depth_site(h))"},
			{Name: "pull", Text: "λi:D. λk:num. " +
				"    probe_pull(K(i), κ(k), V(k), depth_site(&0), probe_tap(K(i), R(k), I, depth_site(h)))"},
			{Name: "slot", Text: "λr:(gate_term(D) → D → (num → num) → num). " +
				"λk:num. " +
				"λv:prod(num, num). " +
				"λi:D. " +
				"λa:(num → num). " +
				"    u(k, v, r(t(k), i, a))"},
			{Name: "profile", Text: "λz:real. λk:num. λv:prod(num, num). " +
				"    (COND(snd(v) = 0, &0, COND(z < &0, &1, &1 / (q * M))) - &fst(v) / &L(k)) * z - e * |z|"},
			{Name: "rate", Text: "λk:num. &j(k) / &L(k)"},
			{Name: "total", Text: "λk x:num. τ(k, ω(k, x))"},
			{Name: "label", Text: "λk x:num. κ(k, φ(k, x))"},
			{Name: "totals", Text: "λk:num. term_map(λi:D. «total»(k), λi:D. Y(k), I, t(k))"},
			{Name: "labels", Text: "λk:num. term_map(λi:D. «label»(k), λi:D. R(k), I, t(k))"},
			{Name: "atHeight", Text: "λG:(num → group_ops(num)). λi:D. λk:num. " +
				"    probe_tap(K(i), G(k), I, depth_site(h))"},
			{Name: "taps", Text: "λz:real. λG:(num → group_ops(num)). λi:D. λk:num. " +
				"    probe_tap(K(i), G(k), I, depth_site(h - «rate»(k) * z))"},
			{Name: "realList", Text: "λz:real. " +
				"    term_list_on(U, K, ν, p, «base»(z), Z, S, l, N, «totals», «taps»(z, Y), n)"},
			{Name: "fieldList", Text: "λz:real. " +
				"    term_list_on(U, K, ν, p, «base»(z), Z, S, l, N, «labels», «taps»(z, R), n)"},
			{Name: "realCost", Text: "λz:real. " +
				"    term_list_cost(U, K, ν, p, «base»(z), Z, S, l, «totals», «taps»(z, Y), n)"},
			{Name: "fieldCost", Text: "λz:real. " +
				"    term_list_cost(U, K, ν, p, «base»(z), Z, S, l, «labels», «taps»(z, R), n)"},
			{Name: "singletonCost", Text: "term_list_cost(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    «fresh», " +
				"    «constantQ», " +
				"    H, " +
				"    c, " +
				"    «single», " +
				"    «one», " +
				"    1)"},
			{Name: "pullCost", Text: "term_list_cost(U, K, ν, p, «fresh», W, S, b, T, «pull», n)"},
			{Name: "mix", Text: "λx y a:real. (&1 - a) * x + a * y"},
			{Name: "convex", Text: "λC:(real → D → real). ∀x y a:real. " +
				"    &0 ≤ a ∧ a ≤ &1 ⇒ ultra_below(U, C(«mix»(x, y, a)), λi:D. «mix»(C(x, i), C(y, i), a))"},
			{Name: "bound", Text: "λz:real. λi:D. " +
				"    (h + e * |z|) * sector_width(I, {depth_site(&1)}) * (Σ_{k<n} log(&card(R(k).carrier)))"},
			{Name: "leaves", Text: "λz:real. λa:num. λi:D. probe_tap(K(i), Z(a, i), S(a), depth_site(-|z|))"},
			{Name: "read", Text: "λψ:(num → num → num). " +
				"λr:(gate_term(D) → D → (num → num) → num). " +
				"λk:num. " +
				"λi:D. " +
				"λx:(num → num). " +
				"    ψ(k, r(t(k), i, x))"},
			{Name: "slotData", Text: "λk:num. " +
				"    0 < L(k) ∧ " +
				"    &L(k) ≤ q * M ∧ " +
				"    j(k) < L(k) ∧ " +
				"    abelian_group_on(Y(k)) ∧ " +
				"    finite(Y(k).carrier) ∧ " +
				"    abelian_group_on(R(k)) ∧ " +
				"    finite(R(k).carrier) ∧ " +
				"    group_homomorphism(Q, Y(k), τ(k)) ∧ " +
				"    injective_on(R(k).carrier, ι(k)) ∧ " +
				"    term_group(Z, t(k)) = (λi:D. X(k)) ∧ " +
				"    term_sector(S, t(k)) = I"},
			{Name: "slotSum", Text: "λk w:num. " +
				"    module_sum(Q.mul, Q.one, slot_positions(L(k)), λv:prod(num, num). u(k, v, w))"},
			{Name: "slotValues", Text: "λk:num. λf:(num → num). ∀w:num. " +
				"    w ∈ X(k).carrier ⇒ " +
				"    f(ω(k, w)) = f(«slotSum»(k, w)) ∧ " +
				"    «label»(k, w) ∈ R(k).carrier ∧ " +
				"    τ(k, u(k, (j(k), 0), w)) = ι(k, «label»(k, w)) ∧ " +
				"    (∀v:prod(num, num). " +
				"        v ∈ slot_positions(L(k)) ⇒ " +
				"        u(k, v, w) ∈ Q.carrier ∧ (j(k) < fst(v) ⇒ τ(k, u(k, v, w)) = Y(k).one))"},
			{Name: "supply", Text: "λz:real. " +
				"λk:num. " +
				"∀E:(D → cone_context(A)). " +
				"∀r:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «base»(z), E, «identity») ∧ " +
				"    term_realized(U, K, ν, p, E, Z, S, «carried»(«base»(z), l), r, t(k)) ⇒ " +
				"    ∀v:prod(num, num). " +
				"        v ∈ slot_positions(L(k)) ⇒ " +
				"        probe_limit_argument(U, E, λi:D. Q, λi:D. I, «slot»(r, k, v)) ∧ " +
				"        probe_limit_supplied(U, " +
				"            K, " +
				"            ν, " +
				"            p, " +
				"            E, " +
				"            λi:D. probe_tap(K(i), Q, I, depth_site(«profile»(z, k, v))), " +
				"            «slot»(r, k, v))"},
			{Name: "singleMatch", Text: "λk:num. " +
				"∀E:(D → cone_context(A)). " +
				"∀r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «fresh», E, «identity») ∧ " +
				"    term_realized(U, K, ν, p, E, Z, S, «carried»(«fresh», l), r₁, t(k)) ∧ " +
				"    term_realized(U, K, ν, p, E, «constantQ», H, «carried»(«fresh», c), r₂, s) ⇒ " +
				"    probe_limit_argument(U, E, λi:D. Q, λi:D. I, «read»(ω, r₁, k)) ∧ " +
				"    probe_limit_congruent(U, K, ν, p, E, λi:D. Q, I, «read»(ω, r₁, k), r₂(s), h)"},
			{Name: "fieldMatch", Text: "λk:num. " +
				"∀E:(D → cone_context(A)). " +
				"∀r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «fresh», E, «identity») ∧ " +
				"    term_realized(U, K, ν, p, E, Z, S, «carried»(«fresh», l), r₁, t(k)) ∧ " +
				"    term_realized(U, K, ν, p, E, W, S, «carried»(«fresh», b), r₂, T(k)) ⇒ " +
				"    probe_limit_argument(U, E, λi:D. V(k), λi:D. I, «read»(φ, r₁, k)) ∧ " +
				"    probe_limit_congruent(U, K, ν, p, E, λi:D. V(k), I, «read»(φ, r₁, k), r₂(T(k)), h)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type inputs = Fun3[Nat, D, Fun[Nat, Nat], Nat]
			type terms = Fun[Nat, GateTerm[D]]
			type probes = Fun2[D, Nat, ConeProbe[A]]
			type curve = Fun2[Real, D, Real]
			mapFormed := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀Z:(num → D → group_ops(num)). " +
					"∀S:(num → prod(real, real)). " +
					"∀N:set(num). " +
					"∀t:gate_term(D). " +
					"∀I:prod(real, real). " +
					"∀X H Y:group_ops(num). " +
					"∀α β:(num → num).",
				Hypotheses: []string{
					"ultra_on(U)",
					"term_formed(U, Z, S, N, t)",
					"term_group(Z, t) = (λi:D. X)",
					"term_sector(S, t) = I",
					"abelian_group_on(Y)",
					"finite(Y.carrier)",
					"group_homomorphism(X, H, α)",
					"group_homomorphism(H, Y, β)",
				},
				Conclusion: "term_formed(U, Z, S, N, «mapped») ∧ " +
					"term_group(Z, «mapped») = (λi:D. Y) ∧ " +
					"term_sector(S, «mapped») = I",
				Abbrev: Abbrev{{Name: "mapped", Text: "term_map(λi:D. λx:num. β(α(x)), λi:D. Y, I, t)"}},
			}, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				Z *Arrow2[Nat, D, GroupOps[Nat]],
				S *Arrow[Nat, Prod[Real, Real]],
				N *Expr[Set[Nat]],
				t *Expr[GateTerm[D]],
				I *Expr[Prod[Real, Real]],
				X, H, Y *Expr[GroupOps[Nat]],
				α, β *Arrow[Nat, Nat],
				filter, formed, source, sector, group, finite, first, second Fact,
			) {
				a.Do(Simp(
					Fwd(term_circuit.TermFormedDef),
					Fwd(term_circuit.TermGroupDef),
					Fwd(term_circuit.TermSectorDef)))
				composite := a.Have(
					"The two homomorphisms compose through the intermediate group",
					"group_homomorphism(X, Y, λx:num. β(α(x)))",
					By(
						Normalized,
						first,
						second,
						group_homomorphism.ComposeHom.At(X, H, α, Y, β),
						functions.ComposeApply.At(β, α)))
				within := a.Have(
					"The map preserves the sector",
					"sector_within(I, I)",
					Simp(Fwd(plane_sector.SectorWithinDef)),
					By(real_order_ring.LessEqRefl))
				a.Show(
					"The same finite target and homomorphism work at every index",
					BySets(
						group,
						finite,
						filter,
						source,
						sector,
						within,
						composite,
						formed,
						ultrafilter.UltraOnDef.At(U)))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				Z *Arrow2[Nat, D, GroupOps[Nat]],
				S *Arrow[Nat, Prod[Real, Real]],
				l *Expr[inputs],
				N *Expr[Set[Nat]],
				t *Arrow[Nat, GateTerm[D]],
				n *Expr[Nat],
				I *Expr[Prod[Real, Real]],
				Q *Expr[GroupOps[Nat]],
				L, j *Arrow[Nat, Nat],
				X, Y, R *Arrow[Nat, GroupOps[Nat]],
				ω, φ, κ, τ, ι *Arrow2[Nat, Nat, Nat],
				u *Expr[Fun3[Nat, Prod[Nat, Nat], Nat, Nat]],
				q, M, h, e *Expr[Real],
				m *Expr[Nat],
				B *Arrow2[Nat, Nat, Bool],
				J *Arrow[Nat, Prod[Real, Real]],
				d *Arrow[Nat, Real],
				V *Arrow[Nat, GroupOps[Nat]],
				W *Arrow2[Nat, D, GroupOps[Nat]],
				b *Expr[inputs],
				T *Arrow[Nat, GateTerm[D]],
				H *Arrow[Nat, Prod[Real, Real]],
				c *Expr[inputs],
				P *Expr[Set[Nat]],
				s *Expr[GateTerm[D]],
				system, interval, group, finite, height, loss, letters, leaves Fact,
				single, pulled, singleFloor, pulledFloor, singleGroup, singleSector, rows Fact,
			) {
				filter := a.Have(
					"The system uses an ultrafilter",
					"ultra_on(U)",
					By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
				totals := a.TermAs[terms]("«totals»")
				labels := a.TermAs[terms]("«labels»")
				rate := a.TermAs[Fun[Nat, Real]]("«rate»")

				totalTerms := a.Have(
					"Each truncated total is a term in the common output sector",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < n"},
						Conclusion: "abelian_group_on(Y(k)) ∧ " +
							"finite(Y(k).carrier) ∧ " +
							"term_formed(U, Z, S, N, «totals»(k)) ∧ " +
							"term_group(Z, «totals»(k)) = (λi:D. Y(k)) ∧ " +
							"term_sector(S, «totals»(k)) = I",
					},
					Derive(func(arg *Argument) {
						k := arg.FixAs[Nat]("k")
						active := arg.Assume()
						arg.Show(
							"Pass through the common group and truncate",
							By(
								filter,
								active,
								rows.At(k),
								At(
									mapFormed,
									U,
									Z,
									S,
									N,
									t.Apply(k),
									I,
									X.Apply(k),
									Q,
									Y.Apply(k),
									arg.TermAs[Fun[Nat, Nat]]("ω(k)"),
									arg.TermAs[Fun[Nat, Nat]]("τ(k)"))))
					}))
				totalCurve := a.Have(
					"Move the totals with their marked depths along the fresh gradient",
					"«base»(&0) = «fresh» ∧ "+
						"(∀z:real. "+
						"    probe_limit_context(U, K, ν, «base»(z)) ∧ "+
						"    «realList»(z) ∧ "+
						"    ultra_below(U, λi:D. &0, «realCost»(z))) ∧ "+
						"«convex»(«realCost»)",
					By(
						system,
						letters,
						interval,
						leaves,
						totalTerms,
						FreshGradientConvex.At(U, K, ν, p, m, B, J, d, Z, S, l, N, totals, Y, I, rate, h, n)))

				labelTerms := a.Have(
					"Each field label is a term in the same sector",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < n"},
						Conclusion: "abelian_group_on(R(k)) ∧ " +
							"finite(R(k).carrier) ∧ " +
							"term_formed(U, Z, S, N, «labels»(k)) ∧ " +
							"term_group(Z, «labels»(k)) = (λi:D. R(k)) ∧ " +
							"term_sector(S, «labels»(k)) = I",
					},
					Derive(func(arg *Argument) {
						k := arg.FixAs[Nat]("k")
						active := arg.Assume()
						arg.Show(
							"Project to the local group and read the label",
							By(
								filter,
								active,
								rows.At(k),
								At(
									mapFormed,
									U,
									Z,
									S,
									N,
									t.Apply(k),
									I,
									X.Apply(k),
									V.Apply(k),
									R.Apply(k),
									arg.TermAs[Fun[Nat, Nat]]("φ(k)"),
									arg.TermAs[Fun[Nat, Nat]]("κ(k)"))))
					}))
				labelCurve := a.Have(
					"Move the labels at the same rates on the same gradient",
					"(∀z:real. "+
						"    probe_limit_context(U, K, ν, «base»(z)) ∧ "+
						"    «fieldList»(z) ∧ "+
						"    ultra_below(U, λi:D. &0, «fieldCost»(z))) ∧ "+
						"«convex»(«fieldCost»)",
					By(
						system,
						letters,
						interval,
						leaves,
						labelTerms,
						FreshGradientConvex.At(U, K, ν, p, m, B, J, d, Z, S, l, N, labels, R, I, rate, h, n)))
				realFacts := a.Conjuncts(
					totalCurve,
					"The gradient starts at the fresh context",
					"The total list is valid all along the gradient",
					"The total cost is convex")
				fieldFacts := a.Conjuncts(
					labelCurve,
					"The label list is valid and has nonnegative cost",
					"The label cost is convex")
				readings := a.Have(
					"The label cost grows at most linearly and equals the total cost above the threshold",
					"∀z:real. "+
						"    ultra_below(U, «fieldCost»(z), «bound»(z)) ∧ "+
						"    (&0 ≤ z ∧ &2 * (q * M) * h ≤ z ∧ &2 * e * (q * M) ≤ &1 ⇒ "+
						"        ultra_equal(U, «realCost»(z), «fieldCost»(z)))",
					Derive(func(arg *Argument) {
						z := arg.FixAs[Real]("z")
						slots := arg.Have(
							"At each coordinate the total and label meet the slot reading hypotheses",
							"∀k:num. k < n ⇒ «slotData»(k) ∧ «slotValues»(k, τ(k)) ∧ «supply»(z, k)",
							Derive(func(r *Argument) {
								k := r.FixAs[Nat]("k")
								active := r.Assume()
								supply := r.Have(
									"The realized root supplies its slots throughout the gradient",
									"∀y:real. «supply»(y, k)",
									By(Normalized, active, rows.At(k)))
								r.Show(
									"Apply truncation to the sum and use the supplied slots at the chosen displacement",
									By(active, rows.At(k), supply.At(z)))
							}))
						arg.Show(
							"Compare the two mapped lists on their common placement",
							By(
								system,
								interval,
								group,
								finite,
								height,
								loss,
								leaves.At(z),
								realFacts[1].At(z),
								fieldFacts[0].At(z),
								slots,
								RawSlotReadingCosts.At(
									U,
									K,
									ν,
									p,
									arg.TermAs[Fun[D, ConeContext[A]]]("«base»(z)"),
									Z,
									S,
									l,
									N,
									t,
									n,
									I,
									Q,
									L,
									j,
									X,
									Y,
									R,
									arg.TermAs[Op[Nat]]("«total»"),
									arg.TermAs[Op[Nat]]("«label»"),
									τ,
									ι,
									u,
									q,
									M,
									h,
									e,
									z)))
					}))
				zero := a.TermAs[Real]("&0")
				taps := a.Have(
					"At zero the two lists read their outputs at the original height",
					"«taps»(&0, Y) = «atHeight»(Y) ∧ «taps»(&0, R) = «atHeight»(R)",
					Simp(Fwd(real_ring.MulRightZero), Fwd(real_ring.SubRightZero)),
					Basic())
				origin := a.Have(
					"At zero both costs use the original context and height",
					"probe_limit_context(U, K, ν, «fresh») ∧ "+
						"term_list_on(U, K, ν, p, «fresh», Z, S, l, N, «totals», «atHeight»(Y), n) ∧ "+
						"term_list_on(U, K, ν, p, «fresh», Z, S, l, N, «labels», «atHeight»(R), n) ∧ "+
						"«realCost»(&0) = term_list_cost(U, K, ν, p, «fresh», Z, S, l, «totals», «atHeight»(Y), n) ∧ "+
						"«fieldCost»(&0) = term_list_cost(U, K, ν, p, «fresh», Z, S, l, «labels», «atHeight»(R), n)",
					By(fieldFacts[0].At(zero), realFacts[1].At(zero), realFacts[0], taps))
				fresh := a.TermAs[Fun[D, ConeContext[A]]]("«fresh»")
				upper := a.Have(
					"At zero the singleton bounds the cost of all the truncated totals",
					"ultra_below(U, «realCost»(&0), «singletonCost»)",
					Derive(func(arg *Argument) {
						matches := arg.Have(
							"Every total projects to the same singleton before truncation",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k < n"},
								Conclusion: "0 < 1 ∧ " +
									"abelian_group_on(Y(k)) ∧ " +
									"finite(Y(k).carrier) ∧ " +
									"group_homomorphism(Q, Y(k), τ(k)) ∧ " +
									"«singleMatch»(k)",
							},
							Derive(func(r *Argument) {
								k := r.FixAs[Nat]("k")
								active := r.Assume()
								r.Show(
									"Select index zero in the singleton list",
									ByArith(Normalized, active, rows.At(k)))
							}))
						arg.Show(
							"Use the constant selector in the singleton comparison",
							By(
								system,
								origin,
								interval,
								single,
								singleFloor,
								group,
								finite,
								singleGroup,
								singleSector,
								matches,
								term_circuit.TermProjectionComparison.At(
									U,
									K,
									ν,
									p,
									fresh,
									Z,
									S,
									l,
									N,
									t,
									n,
									arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«constantQ»"),
									H,
									c,
									P,
									arg.TermAs[terms]("«single»"),
									arg.TermAs[Nat]("1"),
									I,
									h,
									arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. Q"),
									Y,
									τ,
									ω,
									arg.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
									arg.TermAs[probes]("«one»"))))
					}))
				lower := a.Have(
					"At zero the field labels bound the pulled list",
					"ultra_below(U, «pullCost», «fieldCost»(&0))",
					Derive(func(arg *Argument) {
						matches := arg.Have(
							"The local projections match the pulled coordinates before the label maps",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k < n"},
								Conclusion: "k < n ∧ " +
									"abelian_group_on(R(k)) ∧ " +
									"finite(R(k).carrier) ∧ " +
									"group_homomorphism(V(k), R(k), κ(k)) ∧ " +
									"«fieldMatch»(k)",
							},
							Derive(func(r *Argument) {
								k := r.FixAs[Nat]("k")
								active := r.Assume()
								r.Show(
									"Select the same index in the pulled list",
									By(Normalized, active, rows.At(k)))
							}))
						ports := arg.Have(
							"The pullbacks start at finite abelian groups in the common sector",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k < n"},
								Conclusion: "abelian_group_on(V(k)) ∧ " +
									"finite(V(k).carrier) ∧ " +
									"term_group(W, T(k)) = (λi:D. V(k)) ∧ " +
									"term_sector(S, T(k)) = I",
							},
							By(rows))
						arg.Show(
							"Use the identity selector in the coordinate comparison",
							By(
								system,
								origin,
								interval,
								pulled,
								pulledFloor,
								ports,
								matches,
								term_circuit.TermProjectionComparison.At(
									U,
									K,
									ν,
									p,
									fresh,
									Z,
									S,
									l,
									N,
									t,
									n,
									W,
									S,
									b,
									N,
									T,
									n,
									I,
									h,
									V,
									R,
									κ,
									φ,
									arg.TermAs[Fun[Nat, Nat]]("λk:num. k"),
									arg.TermAs[probes]("«pull»"))))
					}))
				a.Take(a.TermAs[curve]("«realCost»"))
				a.Take(a.TermAs[curve]("«fieldCost»"))
				a.Show(
					"Combine the two comparisons at zero with convexity and the slot estimates",
					By(upper, lower, realFacts[2], fieldFacts[1], fieldFacts[0], readings))
			})
		}),
})}
