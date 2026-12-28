package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotReadingCosts bounds the cost of the marked labels at either sign
// of the gradient. If 2e(qM) ≤ 1 and z ≥ max(0, 2(qM)h), the truncated
// totals have the same cost. Both maps read the same realized root.
var RawSlotReadingCosts = rawSlotReadingCostsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotReadingCosts",
	Key:  "prop_50e1e75183fea630",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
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
			"∀α β τ ι:(num → num → num). " +
			"∀u:(num → prod(num, num) → num → num). " +
			"∀q M h e z:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"&0 ≤ h",
			"&0 ≤ e",
			"∀a:num. a ∈ N ⇒ probe_limit_supplied(U, K, ν, p, C, «leaves»(a), l(a))",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, «totals», «taps»(Y), n)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, «labels», «taps»(R), n)",
			"∀k:num. " +
				"    k < n ⇒ " +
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
				"    term_sector(S, t(k)) = I ∧ " +
				"    (∀w:num. " +
				"        w ∈ X(k).carrier ⇒ " +
				"        α(k, w) = " +
				"        τ(k, module_sum(Q.mul, Q.one, slot_positions(L(k)), λv:prod(num, num). u(k, v, w))) ∧ " +
				"        β(k, w) ∈ R(k).carrier ∧ " +
				"        τ(k, u(k, (j(k), 0), w)) = ι(k, β(k, w)) ∧ " +
				"        (∀v:prod(num, num). " +
				"            v ∈ slot_positions(L(k)) ⇒ " +
				"            u(k, v, w) ∈ Q.carrier ∧ (j(k) < fst(v) ⇒ τ(k, u(k, v, w)) = Y(k).one))) ∧ " +
				"    (∀E:(D → cone_context(A)). ∀r:(gate_term(D) → D → (num → num) → num). " +
				"        probe_limit_extension(U, K, ν, C, E, «identity») ∧ " +
				"        term_realized(U, K, ν, p, E, Z, S, «inputs», r, t(k)) ⇒ " +
				"        ∀v:prod(num, num). " +
				"            v ∈ slot_positions(L(k)) ⇒ " +
				"            probe_limit_argument(U, E, λi:D. Q, λi:D. I, «slot»(r, k, v)) ∧ " +
				"            probe_limit_supplied(U, " +
				"                K, " +
				"                ν, " +
				"                p, " +
				"                E, " +
				"                λi:D. probe_tap(K(i), Q, I, depth_site(«profile»(k, v))), " +
				"                «slot»(r, k, v)))",
		},
		Conclusion: "ultra_below(U, " +
			"    «costR», " +
			"    λi:D. «rise» * sector_width(I, {depth_site(&1)}) * Σ_{k<n} log(&card(R(k).carrier))) ∧ " +
			"(&0 ≤ z ∧ &2 * (q * M) * h ≤ z ∧ &2 * e * (q * M) ≤ &1 ⇒ ultra_equal(U, «costY», «costR»))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λx:num. x"},
			{Name: "inputs", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "endpoint", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λb:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), b)"},
			{Name: "totals", Text: "λk:num. term_map(λi:D. α(k), λi:D. Y(k), I, t(k))"},
			{Name: "labels", Text: "λk:num. term_map(λi:D. β(k), λi:D. R(k), I, t(k))"},
			{Name: "level", Text: "λk:num. h - &j(k) / &L(k) * z"},
			{Name: "taps", Text: "λB:(num → group_ops(num)). λi:D. λk:num. " +
				"    probe_tap(K(i), B(k), I, depth_site(«level»(k)))"},
			{Name: "profile", Text: "λk:num. λv:prod(num, num). " +
				"    (COND(snd(v) = 0, &0, COND(z < &0, &1, &1 / (q * M))) - &fst(v) / &L(k)) * z - e * |z|"},
			{Name: "slot", Text: "λr:(gate_term(D) → D → (num → num) → num). " +
				"λk:num. " +
				"λv:prod(num, num). " +
				"λi:D. " +
				"λa:(num → num). " +
				"    u(k, v, r(t(k), i, a))"},
			{Name: "costY", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «totals», «taps»(Y), n)"},
			{Name: "costR", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, «labels», «taps»(R), n)"},
			{Name: "rise", Text: "h + e * |z|"},
			{Name: "floor", Text: "λk:num. «profile»(k, (j(k), 0))"},
			{Name: "end", Text: "λi:D. «endpoint»(P, g, b, i)"},
			{Name: "x", Text: "λi:D. λk:num. r(«totals»(k), i)"},
			{Name: "c", Text: "λi:D. λk:num. r(«labels»(k), i)"},
			{Name: "f", Text: "λk:num. λv:prod(num, num). λi:D. λa:(num → num). «slot»(r, k, v, i, a)"},
			{Name: "readings", Text: "λk:num. λv:prod(num, num). " +
				"    probe_limit_argument(U, «end», λi:D. Q, λi:D. I, «f»(k, v)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «end», " +
				"        λi:D. probe_tap(K(i), Q, I, depth_site(«profile»(k, v))), " +
				"        «f»(k, v))"},
			{Name: "values", Text: "λk:num. " +
				"    {i:D | " +
				"        ∀a:(num → num). " +
				"            a ∈ cone_assignments(«end»(i)) ⇒ " +
				"            «x»(i, k, a) = " +
				"            τ(k, " +
				"                module_sum(Q.mul, " +
				"                    Q.one, " +
				"                    slot_positions(L(k)), " +
				"                    λv:prod(num, num). «f»(k, v, i, a))) ∧ " +
				"            «c»(i, k, a) ∈ R(k).carrier ∧ " +
				"            τ(k, «f»(k, (j(k), 0), i, a)) = ι(k, «c»(i, k, a)) ∧ " +
				"            (∀v:prod(num, num). " +
				"                v ∈ slot_positions(L(k)) ⇒ " +
				"                «f»(k, v, i, a) ∈ Q.carrier ∧ " +
				"                (j(k) < fst(v) ⇒ τ(k, «f»(k, v, i, a)) = Y(k).one))}"},
			{Name: "arguments", Text: "λk:num. " +
				"    probe_limit_argument(U, «end», λi:D. Y(k), λi:D. I, r(«totals»(k))) ∧ " +
				"    probe_limit_argument(U, «end», λi:D. R(k), λi:D. I, r(«labels»(k)))"},
			{Name: "ordinary", Text: "λB:(num → group_ops(num)). λw:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), «end»(i), «taps»(B, i), w(i), n)"},
			{Name: "lower", Text: "λk:num. λi:D. probe_tap(K(i), R(k), I, depth_site(«floor»(k)))"},
			{Name: "leaves", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(-|z|))"},
			{Name: "decoded", Text: "λk:num. " +
				"    {i:D | " +
				"        ∀a:(num → num). " +
				"            a ∈ cone_assignments(«end»(i)) ⇒ " +
				"            «c»(i, k, a) ∈ R(k).carrier ∧ τ(k, «f»(k, (j(k), 0), i, a)) = ι(k, «c»(i, k, a))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type probes = Fun2[D, Nat, ConeProbe[A]]
		type outputs = Fun3[D, Nat, Fun[Nat, Nat], Nat]
		type realization = Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]
		type reading = Fun2[D, Fun[Nat, Nat], Nat]
		type segment = Prod[Real, Real]
		type terms = Fun[Nat, GateTerm[D]]

		together := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀Z:(num → D → group_ops(num)). " +
				"∀S:(num → prod(real, real)). " +
				"∀l:(num → D → (num → num) → num). " +
				"∀N:set(num). " +
				"∀t u:(num → gate_term(D)). " +
				"∀F G:(D → num → cone_probe(A)). " +
				"∀n:num.",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_context(U, K, ν, C)",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, u, G, n)",
			},
			Conclusion: "∃P:(D → num → cone_probe(A)). " +
				"∃g:(D → num → (num → num) → num). " +
				"∃b:num. " +
				"∃r:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_evaluation(U, K, ν, p, C, P, g, b) ∧ " +
				"    (∀k:num. k < n ⇒ term_realized(U, K, ν, p, «endpoint»(P, g, b), Z, S, «inputs», r, t(k))) ∧ " +
				"    (∀k:num. k < n ⇒ term_realized(U, K, ν, p, «endpoint»(P, g, b), Z, S, «inputs», r, u(k)))",
			Abbrev: Abbrev{
				{Name: "joined", Text: "λk:num. COND(k < n, t(k), u(k - n))"},
			},
		}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t, u *Arrow[Nat, GateTerm[D]],
			F, G *Expr[probes],
			n *Expr[Nat],
			system, context, first, second Fact,
		) {
			left := a.Unfolded(first, term_circuit.TermListOnDef)
			right := a.Unfolded(second, term_circuit.TermListOnDef)
			formed := a.Have(
				"Concatenation preserves formation",
				"∀k:num. k < n + n ⇒ term_formed(U, Z, S, N, «joined»(k))",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("k")
					active := d.Assume()
					d.Cases(d.Term("k < n"))
					d.When(
						"The first half reads the original index",
						func(b *Argument, before Fact) {
							b.Show(
								"Use the first list",
								By(before, left))
						})
					d.Otherwise(
						"Subtract the first length in the second half",
						func(b *Argument, after Fact) {
							b.Show(
								"The remaining index lies in the second list",
								ByArith(after, active, right))
						})
				}))
			P, g, b, r, realized := a.Obtain4As[probes, outputs, Nat, realization](
				"Evaluate the concatenated list once",
				"∃P:(D → num → cone_probe(A)). "+
					"∃g:(D → num → (num → num) → num). "+
					"∃b:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, g, b) ∧ "+
					"    (∀k:num. "+
					"        k < n + n ⇒ "+
					"        term_realized(U, K, ν, p, «endpoint»(P, g, b), Z, S, «inputs», r, «joined»(k)))",
				By(
					system,
					context,
					left,
					formed,
					term_circuit.TermStandardEvaluation.At(
						U, K, ν, p, C, Z, S, l, N, a.TermAs[terms]("«joined»"), a.TermAs[Nat]("n + n"))))
			a.Take(P)
			a.Take(g)
			a.Take(b)
			a.Take(r)
			parts := a.Conjuncts(
				realized,
				"The chain is supplied",
				"Its endpoint realizes every entry")
			a.Show(
				"Restrict the realization to each half",
				SplitConj(
					Case(
						"The first half uses this evaluation",
						SplitConj(
							Case(
								"Keep the supplied chain",
								By(parts[0])),
							Case(
								"Read the first list at k",
								Derive(func(d *Argument) {
									k := d.FixAs[Nat]("k")
									active := d.Assume()
									d.Show(
										"The joined list starts with the first list",
										ByArith(active, parts[1].At(k)))
								})))),
					Case(
						"Read the second list at n + k",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("k")
							active := d.Assume()
							d.Show(
								"Subtracting the offset recovers the given index",
								ByArith(active, parts[1].At(d.TermAs[Nat]("n + k"))))
						}))))
		})

		asArgument := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀Z:(num → D → group_ops(num)). " +
				"∀S:(num → prod(real, real)). " +
				"∀l:(num → D → (num → num) → num). " +
				"∀N:set(num). " +
				"∀r:(gate_term(D) → D → (num → num) → num). " +
				"∀t:gate_term(D). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀d:real.",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_context(U, K, ν, C)",
				"∀m:num. " +
					"    m ∈ N ⇒ " +
					"    probe_limit_supplied(U, " +
					"        K, " +
					"        ν, " +
					"        p, " +
					"        C, " +
					"        λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(d)), " +
					"        l(m))",
				"term_formed(U, Z, S, N, t)",
				"term_realized(U, K, ν, p, C, Z, S, l, r, t)",
				"term_group(Z, t) = (λi:D. X)",
				"term_sector(S, t) = I",
			},
			Conclusion: "probe_limit_argument(U, C, λi:D. X, λi:D. I, r(t))",
		}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			r *Expr[realization],
			t *Expr[GateTerm[D]],
			X *Expr[GroupOps[Nat]],
			I *Expr[segment],
			d *Expr[Real],
			data Fact,
		) {
			a.Show(
				"The common input depth makes the realized term tempered, hence an argument",
				By(
					data,
					term_circuit.TermRealizationTapped.At(U, K, ν, p, C, Z, S, l, N, t, r, d),
					term_circuit.ProbeLimitTemperedDef.At(
						U, K, ν, p, C, a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X"), I, a.TermAs[reading]("r(t)"))))
		})

		boundedTap := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀h:real.",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"fst(I) < snd(I)",
			},
			Conclusion: "probe_limit_bounded(U, K, ν, p, λi:D. X, I, «tap»)",
			Abbrev: Abbrev{
				{Name: "tap", Text: "λi:D. probe_tap(K(i), X, I, depth_site(h))"},
			},
		}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[segment],
			h *Expr[Real],
			system, group, finite, interval Fact,
		) {
			inside := a.Have(
				"The constant group is finite abelian at every functional index",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | abelian_group_on(X) ∧ finite(X.carrier)}",
				BySets(group, finite))
			large := a.Have(
				"Those indices form a large set",
				"{i:D | abelian_group_on(X) ∧ finite(X.carrier)} ∈ U",
				By(system, inside, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), ultrafilter.UltraOnDef.At(U)))
			groups := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X")
			a.Show(
				"The tap bounds itself on both sides",
				Unfold(term_circuit.ProbeLimitBoundedDef),
				SplitConj(
					Case(
						"The depth tap is admissible",
						By(system, large, interval, term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, groups, I, h))),
					Case(
						"Use the same depth for both bounds",
						Witness(h),
						Witness(h),
						By(
							system,
							large,
							interval,
							term_circuit.ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, groups, I, h)))))
		})

		slotValues := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀C:(D → cone_context(A)). " +
				"∀L j:num. " +
				"∀Q X Y R:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀α β τ ι:(num → num). " +
				"∀u:(prod(num, num) → num → num). " +
				"∀w x c:(D → (num → num) → num).",
			Hypotheses: []string{
				"ultra_on(U)",
				"probe_limit_argument(U, C, λi:D. X, λi:D. I, w)",
				"«total» ∈ U",
				"«label» ∈ U",
				"∀s:num. " +
					"    s ∈ X.carrier ⇒ " +
					"    α(s) = τ(module_sum(Q.mul, Q.one, slot_positions(L), λv:prod(num, num). u(v, s))) ∧ " +
					"    β(s) ∈ R.carrier ∧ " +
					"    τ(u((j, 0), s)) = ι(β(s)) ∧ " +
					"    (∀v:prod(num, num). " +
					"        v ∈ slot_positions(L) ⇒ u(v, s) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(u(v, s)) = Y.one))",
			},
			Conclusion: "«laws» ∈ U",
			Abbrev: Abbrev{
				{Name: "total", Text: "{i:D | ∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ x(i, a) = α(w(i, a))}"},
				{Name: "label", Text: "{i:D | ∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ c(i, a) = β(w(i, a))}"},
				{Name: "valid", Text: "{i:D | probe_argument(C(i), X, I, w(i))}"},
				{Name: "laws", Text: "{i:D | " +
					"    ∀a:(num → num). " +
					"        a ∈ cone_assignments(C(i)) ⇒ " +
					"        x(i, a) = " +
					"        τ(module_sum(Q.mul, Q.one, slot_positions(L), λv:prod(num, num). u(v, w(i, a)))) ∧ " +
					"        c(i, a) ∈ R.carrier ∧ " +
					"        τ(u((j, 0), w(i, a))) = ι(c(i, a)) ∧ " +
					"        (∀v:prod(num, num). " +
					"            v ∈ slot_positions(L) ⇒ " +
					"            u(v, w(i, a)) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(u(v, w(i, a))) = Y.one))}"},
			},
		}, func(
			d *Argument,
			U *Expr[Set[Set[D]]],
			C *Arrow[D, ConeContext[A]],
			L, j *Expr[Nat],
			Q, X, Y, R *Expr[GroupOps[Nat]],
			I *Expr[segment],
			α, β, τ, ι *Arrow[Nat, Nat],
			u *Arrow[Prod[Nat, Nat], Fun[Nat, Nat]],
			w, x, c *Arrow2[D, Fun[Nat, Nat], Nat],
			filter, root, totals, labels, algebra Fact,
		) {
			valid := d.Unfolded(root, probe_limit.ProbeLimitArgumentDef)
			inside := d.Have(
				"Intersect validity of the root with the two map equations",
				"«valid» ∩ «total» ∩ «label» ⊆ «laws»",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"At such an index the slot laws apply to each root value",
						Statement{
							Binders: "∀i:D.",
							Hypotheses: []string{
								"probe_argument(C(i), X, I, w(i))",
								"(∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ x(i, a) = α(w(i, a)))",
								"(∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ c(i, a) = β(w(i, a)))",
							},
							Conclusion: "∀a:(num → num). " +
								"    a ∈ cone_assignments(C(i)) ⇒ " +
								"    x(i, a) = " +
								"    τ(module_sum(Q.mul, Q.one, slot_positions(L), λv:prod(num, num). u(v, w(i, a)))) ∧ " +
								"    c(i, a) ∈ R.carrier ∧ " +
								"    τ(u((j, 0), w(i, a))) = ι(c(i, a)) ∧ " +
								"    (∀v:prod(num, num). " +
								"        v ∈ slot_positions(L) ⇒ " +
								"        u(v, w(i, a)) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(u(v, w(i, a))) = Y.one))",
						},
						Derive(func(e *Argument) {
							i := e.FixAs[D]("i")
							maps := e.Assume()
							a := e.FixAs[Fun[Nat, Nat]]("a")
							assigned := e.Assume()
							e.Show(
								"The argument takes this assignment into the carrier of X",
								By(
									assigned,
									maps,
									algebra.At(w.Apply(i, a)),
									cone_probe.ProbeArgumentDef.At(C.Apply(i), X, I, e.TermAs[Fun[Fun[Nat, Nat], Nat]]("w(i)"))))
						}))
					b.Show(
						"All assignments at an index in the intersection satisfy the equations",
						BySets(pointwise))
				}))
			d.Show(
				"The intersection and its superset are large",
				By(filter, labels, totals, valid, inside, ultrafilter.UltraOnDef.At(U)))
		})

		labelSupply := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀Q R:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀d:real. " +
				"∀τ ι:(num → num). " +
				"∀f c:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_context(U, K, ν, C)",
				"fst(I) < snd(I)",
				"abelian_group_on(Q)",
				"finite(Q.carrier)",
				"abelian_group_on(R)",
				"finite(R.carrier)",
				"injective_on(R.carrier, ι)",
				"«codes» ∈ U",
				"probe_limit_argument(U, C, λi:D. Q, λi:D. I, f)",
				"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Q, I, depth_site(d)), f)",
			},
			Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), R, I, depth_site(d)), c)",
			Abbrev: Abbrev{
				{Name: "codes", Text: "{i:D | " +
					"    ∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ c(i, a) ∈ R.carrier ∧ τ(f(i, a)) = ι(c(i, a))}"},
				{Name: "determines", Text: "{i:D | " +
					"    fst(I) < snd(I) ∧ " +
					"    abelian_group_on(Q) ∧ " +
					"    finite(Q.carrier) ∧ " +
					"    abelian_group_on(R) ∧ " +
					"    finite(R.carrier) ∧ " +
					"    depth_site(d) ∈ vec_plane ∧ " +
					"    (∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ c(i, a) ∈ R.carrier) ∧ " +
					"    (∀a b:(num → num). " +
					"        a ∈ cone_assignments(C(i)) ∧ b ∈ cone_assignments(C(i)) ∧ f(i, a) = f(i, b) ⇒ " +
					"        c(i, a) = c(i, b))}"},
			},
		}, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Q, R *Expr[GroupOps[Nat]],
			I *Expr[segment],
			d *Expr[Real],
			τ, ι *Arrow[Nat, Nat],
			f, c *Arrow2[D, Fun[Nat, Nat], Nat],
			system, context, interval, source, finiteQ, target, finiteR, injective, codes, argument, supply Fact,
		) {
			inside := arg.Have(
				"The marked slot determines the label wherever the coding equation holds",
				"«codes» ⊆ «determines»",
				Derive(func(e *Argument) {
					fiber := e.Have(
						"Equal slot values give equal codes and injectivity recovers the labels",
						Statement{
							Binders: "∀i:D. ∀a b:(num → num).",
							Hypotheses: []string{
								"(∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ c(i, a) ∈ R.carrier ∧ τ(f(i, a)) = ι(c(i, a)))",
								"a ∈ cone_assignments(C(i))",
								"b ∈ cone_assignments(C(i))",
								"f(i, a) = f(i, b)",
							},
							Conclusion: "c(i, a) = c(i, b)",
						},
						Derive(func(t *Argument) {
							t.FixAs[D]("i")
							t.FixAs[Fun[Nat, Nat]]("a")
							t.FixAs[Fun[Nat, Nat]]("b")
							same := t.Assume()
							t.Show(
								"Both labels lie in the injectivity domain",
								By(injective, same, functions.InjectiveOnDef.At(t.TermAs[Set[Nat]]("R.carrier"), ι)))
						}))
					e.Show(
						"The two taps use finite groups at the same site",
						BySets(fiber, source, target, finiteQ, finiteR, interval, plane_sector.DepthSiteInPlane.At(d)))
				}))
			determined := arg.Have(
				"The fiber implication holds on a large set",
				"«determines» ∈ U",
				By(
					system,
					codes,
					inside,
					probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
					ultrafilter.UltraOnDef.At(U)))
			arg.Show(
				"Supply passes from a reading to its image",
				By(
					system,
					context,
					determined,
					argument,
					supply,
					probe_limit.ProbeLimitTapImageSupplied.At(
						U,
						K,
						ν,
						p,
						C,
						arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Q"),
						arg.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. R"),
						arg.TermAs[Fun[D, segment]]("λi:D. I"),
						arg.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(d)"),
						f,
						c)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			n *Expr[Nat],
			I *Expr[segment],
			Q *Expr[GroupOps[Nat]],
			L, j *Arrow[Nat, Nat],
			X, Y, R *Arrow[Nat, GroupOps[Nat]],
			α, β, τ, ι *Arrow2[Nat, Nat, Nat],
			u *Expr[Fun3[Nat, Prod[Nat, Nat], Nat, Nat]],
			q, M, h, e, z *Expr[Real],
			system, context, interval, group, finite, height, loss, leaves, totalList, labelList, entries Fact,
		) {
			totals := a.TermAs[terms]("«totals»")
			labels := a.TermAs[terms]("«labels»")
			totalTaps := a.TermAs[probes]("«taps»(Y)")
			labelTaps := a.TermAs[probes]("«taps»(R)")
			P, g, b, r, joint := a.Obtain4As[probes, outputs, Nat, realization](
				"Use one realization for the two maps of each root",
				"∃P:(D → num → cone_probe(A)). "+
					"∃g:(D → num → (num → num) → num). "+
					"∃b:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, g, b) ∧ "+
					"    (∀k:num. "+
					"        k < n ⇒ "+
					"        term_realized(U, K, ν, p, «endpoint»(P, g, b), Z, S, «inputs», r, «totals»(k))) ∧ "+
					"    (∀k:num. "+
					"        k < n ⇒ term_realized(U, K, ν, p, «endpoint»(P, g, b), Z, S, «inputs», r, «labels»(k)))",
				By(
					system,
					context,
					totalList,
					labelList,
					At(together, U, K, ν, p, C, Z, S, l, N, totals, labels, totalTaps, labelTaps, n)))
			data := a.Conjuncts(
				joint,
				"The common chain is supplied",
				"All totals are realized",
				"All labels are realized")
			eval, totalRoots, labelRoots := data[0], data[1], data[2]
			base := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			inside := a.Have(
				"Tensor functionals carry ultrametric valuations",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			extension := a.Have(
				"The endpoint of the evaluation extends the original context along the identity",
				"probe_limit_extension(U, K, ν, C, «end», «identity»)",
				By(
					base,
					inside,
					context,
					eval,
					ultrafilter.UltraOnDef.At(U),
					term_circuit.ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, b),
					term_circuit.ProbeLimitChainExtension.At(U, K, ν, C, P, g, b)))
			end := a.TermAs[Fun[D, ConeContext[A]]]("«end»")
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			target := a.Have(
				"The endpoint is a limit context",
				"probe_limit_context(U, K, ν, «end»)",
				By(base, extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, end, identity)))
			carried := a.Have(
				"Every leaf retains its tap at the common input depth",
				"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, «end», «leaves»(m), «inputs»(m))",
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					active := d.Assume()
					d.Show(
						"Carry the given supply to the endpoint",
						By(
							system,
							active,
							leaves.At(m),
							extension,
							probe_limit.ProbeLimitSupplyExtension.At(
								U,
								K,
								ν,
								p,
								C,
								end,
								identity,
								d.TermAs[Fun[D, ConeProbe[A]]]("«leaves»(m)"),
								d.TermAs[reading]("l(m)"))))
				}))
			totalOn := a.Unfolded(totalList, term_circuit.TermListOnDef)
			labelOn := a.Unfolded(labelList, term_circuit.TermListOnDef)
			inputs := a.TermAs[Fun[Nat, reading]]("«inputs»")
			depth := a.TermAs[Real]("-|z|")
			realized := a.Have(
				"Read the slots on the common root and evaluate both maps on each assignment",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k < n",
					},
					Conclusion: "(∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «readings»(k, v)) ∧ " +
						"«values»(k) ∈ U ∧ " +
						"«arguments»(k)",
				},
				Derive(func(d *Argument) {
					k := d.FixAs[Nat]("k")
					active := d.Assume()
					entry := entries.At(k)
					total := d.TermAs[GateTerm[D]]("«totals»(k)")
					label := d.TermAs[GateTerm[D]]("«labels»(k)")
					maps := d.Have(
						"Both mapped terms are formed and realized in the same context",
						"term_formed(U, Z, S, N, «totals»(k)) ∧ "+
							"term_realized(U, K, ν, p, «end», Z, S, «inputs», r, «totals»(k)) ∧ "+
							"term_formed(U, Z, S, N, «labels»(k)) ∧ "+
							"term_realized(U, K, ν, p, «end», Z, S, «inputs», r, «labels»(k))",
						By(active, totalOn, labelOn, totalRoots.At(k), labelRoots.At(k)))
					arguments := d.Have(
						"The two output readings are valid arguments",
						"«arguments»(k)",
						By(
							system,
							target,
							carried,
							maps,
							term_circuit.TermGroupDef,
							term_circuit.TermSectorDef,
							At(asArgument, U, K, ν, p, end, Z, S, inputs, N, r, total, Y.Apply(k), I, depth),
							At(asArgument, U, K, ν, p, end, Z, S, inputs, N, r, label, R.Apply(k), I, depth)))
					root := d.Simplified(maps, Fwd(term_circuit.TermFormedDef), Fwd(term_circuit.TermRealizedDef))
					rootArgument := d.Have(
						"The same input bound gives a valid argument for the unmapped root",
						"probe_limit_argument(U, «end», λi:D. X(k), λi:D. I, r(t(k)))",
						By(
							system,
							target,
							carried,
							root,
							active,
							entry,
							At(asArgument, U, K, ν, p, end, Z, S, inputs, N, r, t.Apply(k), X.Apply(k), I, depth)))
					laws := d.Conjuncts(
						GroupPremises(active, entry),
						"The length is positive",
						"The length satisfies the common bound",
						"The marked degree lies below the length",
						"The total group is abelian",
						"The total group is finite",
						"The label group is abelian",
						"The label group is finite",
						"Truncation is a homomorphism",
						"The label code is injective",
						"The root has group X",
						"The root lies in the given sector",
						"Both maps satisfy the slot equations on the carrier",
						"Extensions supply all slot readings")
					values := d.Have(
						"Evaluate the carrier identities at this root",
						"«values»(k) ∈ U",
						By(
							base,
							root,
							laws[11],
							rootArgument,
							At(
								slotValues,
								U,
								end,
								L.Apply(k),
								j.Apply(k),
								Q,
								X.Apply(k),
								Y.Apply(k),
								R.Apply(k),
								I,
								d.TermAs[Fun[Nat, Nat]]("α(k)"),
								d.TermAs[Fun[Nat, Nat]]("β(k)"),
								d.TermAs[Fun[Nat, Nat]]("τ(k)"),
								d.TermAs[Fun[Nat, Nat]]("ι(k)"),
								d.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("u(k)"),
								d.TermAs[reading]("r(t(k))"),
								d.TermAs[reading]("r(«totals»(k))"),
								d.TermAs[reading]("r(«labels»(k))"))))
					slots := d.Have(
						"Apply the extension hypothesis at this realization",
						"∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «readings»(k, v)",
						By(root, extension, laws[12].At(end, r)))
					d.Show(
						"The slot readings and both output arguments use the same assignments",
						By(slots, values, arguments))
				}))

			a.Show(
				"Bound the label cost and identify it with the total cost in the positive range",
				SplitConj(
					Case(
						"The marked slot supplies each label before a common rise",
						Derive(func(d *Argument) {
							supplied := d.Have(
								"For either sign of the gradient the marked depth "+
									"is exactly one common rise below the requested depth",
								Statement{
									Binders: "∀k:num.",
									Hypotheses: []string{
										"k < n",
									},
									Conclusion: "abelian_group_on(R(k)) ∧ " +
										"finite(R(k).carrier) ∧ " +
										"term_group(Z, «labels»(k)) = (λi:D. R(k)) ∧ " +
										"term_sector(S, «labels»(k)) = I ∧ " +
										"«level»(k) - «floor»(k) = «rise» ∧ " +
										"term_supplied(U, K, ν, p, C, Z, S, l, «labels»(k), «lower»(k))",
								},
								Derive(func(t *Argument) {
									k := t.FixAs[Nat]("k")
									active := t.Assume()
									entry := entries.At(k)
									rise := t.Have(
										"The marked slot has second coordinate zero",
										"«level»(k) - «floor»(k) = «rise»",
										Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
										ByArith())
									codes := t.Have(
										"The coding identity holds on a large set",
										"«decoded»(k) ∈ U",
										Derive(func(c *Argument) {
											inside := c.Have(
												"The marked equation is one of the slot equations",
												"«values»(k) ⊆ «decoded»(k)",
												BySets())
											c.Show(
												"Pass to this superset",
												By(base, inside, active, realized.At(k), ultrafilter.UltraOnDef.At(U)))
										}))
									marked := t.Have(
										"The marked degree occurs in the first row",
										"(j(k), 0) ∈ slot_positions(L(k))",
										Simp(Fwd(SlotPositionsDef)),
										BySets(active, entry))
									floor := t.TermAs[Real]("«floor»(k)")
									label := t.TermAs[GateTerm[D]]("«labels»(k)")
									atDepth := t.Have(
										"At the endpoint the marked reading supplies the label",
										"probe_limit_supplied(U, K, ν, p, «end», «lower»(k), r(«labels»(k)))",
										Derive(func(c *Argument) {
											slots := c.Have(
												"Each slot is supplied at the depth specified by its profile",
												"∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «readings»(k, v)",
												By(Normalized, active, realized.At(k)))
											c.Show(
												"Recover the label from the marked slot by injectivity",
												By(
													system,
													target,
													interval,
													group,
													finite,
													active,
													entry,
													codes,
													marked,
													slots.At(c.TermAs[Prod[Nat, Nat]]("(j(k), 0)")),
													At(
														labelSupply,
														U,
														K,
														ν,
														p,
														end,
														Q,
														R.Apply(k),
														I,
														floor,
														c.TermAs[Fun[Nat, Nat]]("τ(k)"),
														c.TermAs[Fun[Nat, Nat]]("ι(k)"),
														c.TermAs[reading]("«slot»(r, k, (j(k), 0))"),
														c.TermAs[reading]("r(«labels»(k))"))))
										}))
									bounded := t.Have(
										"The label tap is bounded at this depth",
										"probe_limit_bounded(U, K, ν, p, λi:D. R(k), I, «lower»(k))",
										By(system, interval, active, entry, At(boundedTap, U, K, ν, p, R.Apply(k), I, floor)))
									t.Show(
										"This evaluation witnesses supply for the mapped term",
										By(
											system,
											context,
											active,
											entry,
											rise,
											labelOn,
											labelRoots.At(k),
											bounded,
											atDepth,
											eval,
											term_circuit.TermGroupDef,
											term_circuit.TermSectorDef,
											term_circuit.TermSupplyEvaluated.At(
												U, K, ν, p, C, Z, S, l, N, label, t.TermAs[Fun[D, ConeProbe[A]]]("«lower»(k)"), r, P, g, b)))
								}))
							nonnegative := d.Have(
								"Both contributions to the common rise are nonnegative",
								"&0 ≤ «rise»",
								ByArith(loss, height))
							d.Show(
								"Charge the common rise against the logarithms of the label group orders",
								By(
									system,
									context,
									labelList,
									interval,
									nonnegative,
									supplied,
									term_circuit.TermTapRiseBound.At(
										U,
										K,
										ν,
										p,
										C,
										Z,
										S,
										l,
										N,
										labels,
										n,
										R,
										I,
										d.TermAs[Fun[Nat, Real]]("«floor»"),
										d.TermAs[Fun[Nat, Real]]("«level»"),
										d.TermAs[Real]("«rise»"))))
						})),
					Case(
						"In the positive range compare both lists before attachment",
						Derive(func(d *Argument) {
							positive := d.Assume()
							ready := d.Have(
								"The signed profile supplies both positive depth inequalities",
								Statement{
									Binders: "∀k:num.",
									Hypotheses: []string{
										"k < n",
									},
									Conclusion: "abelian_group_on(Q) ∧ " +
										"finite(Q.carrier) ∧ " +
										"abelian_group_on(Y(k)) ∧ " +
										"finite(Y(k).carrier) ∧ " +
										"fst(I) < snd(I) ∧ " +
										"group_homomorphism(Q, Y(k), τ(k)) ∧ " +
										"0 < L(k) ∧ " +
										"&L(k) ≤ q * M ∧ " +
										"(∀i:num. i < L(k) ⇒ (-(&i / &L(k)) - e) * z ≤ «profile»(k, (i, 0))) ∧ " +
										"(∀i:num. i ≤ L(k) ⇒ (&1 / (q * M) - &i / &L(k) - e) * z ≤ «profile»(k, (i, 1))) ∧ " +
										"(∀v:prod(num, num). v ∈ slot_positions(L(k)) ⇒ «readings»(k, v)) ∧ " +
										"j(k) < L(k) ∧ " +
										"abelian_group_on(R(k)) ∧ " +
										"finite(R(k).carrier) ∧ " +
										"injective_on(R(k).carrier, ι(k)) ∧ " +
										"«values»(k) ∈ U ∧ " +
										"«arguments»(k)",
								},
								Derive(func(t *Argument) {
									k := t.FixAs[Nat]("k")
									active := t.Assume()
									first := t.Have(
										"The first row starts at zero",
										"∀i:num. i < L(k) ⇒ (-(&i / &L(k)) - e) * z ≤ «profile»(k, (i, 0))",
										Derive(func(c *Argument) {
											c.FixAs[Nat]("i")
											c.Assume()
											c.Show(
												"Replace the absolute value by the nonnegative gradient",
												Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
												ByArith(positive))
										}))
									second := t.Have(
										"The second row has the positive shift",
										"∀i:num. i ≤ L(k) ⇒ (&1 / (q * M) - &i / &L(k) - e) * z ≤ «profile»(k, (i, 1))",
										Derive(func(c *Argument) {
											c.FixAs[Nat]("i")
											c.Assume()
											c.Show(
												"The nonnegative branch contributes the reciprocal shift",
												Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(nat_arith.OneNotZero)),
												ByArith(positive))
										}))
									t.Show(
										"Combine these inequalities with the slot and output data",
										By(Normalized, group, finite, interval, active, entries.At(k), first, second, realized.At(k)))
								}))
							same := d.Have(
								"The truncated totals and the labels have equal probe costs at the endpoint",
								"ultra_equal(U, «ordinary»(Y, «x»), «ordinary»(R, «c»))",
								By(
									system,
									target,
									positive,
									ready,
									RawPositiveListCost.At(
										U,
										K,
										ν,
										p,
										end,
										q,
										M,
										h,
										z,
										e,
										n,
										L,
										j,
										d.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. Q"),
										Y,
										R,
										I,
										d.TermAs[Fun2[Nat, Prod[Nat, Nat], Real]]("«profile»"),
										d.TermAs[Fun[Nat, Fun3[Prod[Nat, Nat], D, Fun[Nat, Nat], Nat]]]("«f»"),
										τ,
										ι,
										d.TermAs[outputs]("«x»"),
										d.TermAs[outputs]("«c»"))))
							totalCost := d.Have(
								"Attach the realized total readings",
								"ultra_equal(U, «ordinary»(Y, «x»), «costY»)",
								By(
									system,
									context,
									totalList,
									eval,
									totalRoots,
									term_circuit.TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, totals, totalTaps, n)))
							labelCost := d.Have(
								"Attach the realized labels on the same chain",
								"ultra_equal(U, «ordinary»(R, «c»), «costR»)",
								By(
									system,
									context,
									labelList,
									eval,
									labelRoots,
									term_circuit.TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, labels, labelTaps, n)))
							xCost := d.TermAs[Fun[D, Real]]("«ordinary»(Y, «x»)")
							cCost := d.TermAs[Fun[D, Real]]("«ordinary»(R, «c»)")
							left := d.TermAs[Fun[D, Real]]("«costY»")
							d.Show(
								"Transport equality through the two attachments",
								By(
									base,
									labelCost,
									totalCost,
									same,
									probe_limit.UltraEqualSym.At(U, xCost, left),
									probe_limit.UltraEqualTransitive.At(U, left, xCost, cCost),
									probe_limit.UltraEqualTransitive.At(U, left, cCost, d.TermAs[Fun[D, Real]]("«costR»"))))
						}))))
		})
	}),
})}
