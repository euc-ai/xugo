package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// sameSiteRear shows that a tap can be used at its own site.
func sameSiteRear(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀I:prod(real, real). ∀d:(num → real). "+
		"    (λk:num. d(k) - d(k)) ∈ sector_rear_cone(I)", func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		d *Arrow[Nat, Real],
	) {
		a.Do(Simp(Fwd(real_ring.SubRefl), Fwd(plane_sector.SectorRearConeDef), Fwd(euclidean.DotIsSum)))
		plane := a.Have(
			"Zero is the site of depth zero",
			"(λk:num. &0) ∈ vec_plane",
			By(Normalized, plane_sector.DepthSiteInPlane.At(a.TermAs[Real]("&0")), plane_sector.DepthSiteDef))
		projection := a.Have(
			"The zero displacement projects to zero along every slope",
			"∀s:real. Σ_{i<2} &0 * slope_direction(s, i) ≤ &0",
			Simp(Fwd(real_ring.MulLeftZero), Fwd(real_sum.Zero)),
			By(real_order_ring.LessEqRefl))
		a.Show(
			"A site is in its own rear cone",
			BySets(plane, projection))
	})
}

// ProbeLimitTapReadback — suppose W is tapped and two readings have the same
// fibres on each fibre of W. At that site and sector the first tap is supplied
// if and only if the second is supplied.
var ProbeLimitTapReadback = probeLimitTapReadbackThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapReadback",
	Key:  "prop_9f2e0e97b70107d4",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀H X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀d:(D → num → real). " +
			"∀W x c:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «common»(i)} ∈ U",
			"probe_limit_argument(U, C, H, I, W)",
			"probe_limit_argument(U, C, X, I, x)",
			"probe_limit_argument(U, C, Y, I, c)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), H(i), I(i), d(i)), W)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), d(i)), x) ⇔ " +
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), I(i), d(i)), c)",
		Abbrev: Abbrev{
			{Name: "common", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(H(i)) ∧ " +
				"    finite(H(i).carrier) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(C(i)) ∧ v ∈ cone_assignments(C(i)) ∧ W(i, u) = W(i, v) ⇒ " +
				"        (x(i, u) = x(i, v) ⇔ c(i, u) = c(i, v)))"},
			{Name: "A", Text: "λi:D. λj:num. COND(j = 0, H(i), X(i))"},
			{Name: "f", Text: "λi:D. λj:num. COND(j = 0, W(i), x(i))"},
			{Name: "a", Text: "λi:D. λj:num. d(i)"},
			{Name: "out", Text: "λi:D. probe_argument(C(i), Y(i), I(i), c(i))"},
			{Name: "ready", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 2 ⇒ " +
				"        abelian_group_on(«A»(i, j)) ∧ " +
				"        finite(«A»(i, j).carrier) ∧ " +
				"        d(i) ∈ vec_plane ∧ " +
				"        (λk:num. d(i, k) - d(i, k)) ∈ sector_rear_cone(I(i))) ∧ " +
				"    (∀u:(num → num). u ∈ cone_assignments(C(i)) ⇒ c(i, u) ∈ Y(i).carrier) ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(C(i)) ∧ " +
				"        v ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < 2 ⇒ «f»(i, j, u) = «f»(i, j, v)) ⇒ " +
				"        c(i, u) = c(i, v))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			sameSite := sameSiteRear(ctx)
			read := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀H X Y:(D → group_ops(num)). " +
					"∀I:(D → prod(real, real)). " +
					"∀d:(D → num → real). " +
					"∀W x c:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"{i:D | «common»(i)} ∈ U",
					"probe_limit_argument(U, C, H, I, W)",
					"probe_limit_argument(U, C, X, I, x)",
					"probe_limit_argument(U, C, Y, I, c)",
					"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), H(i), I(i), d(i)), W)",
					"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), d(i)), x)",
				},
				Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), I(i), d(i)), c)",
			}, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				H, X, Y *Arrow[D, GroupOps[Nat]],
				I *Arrow[D, Prod[Real, Real]],
				d *Arrow2[D, Nat, Real],
				W, x, c *Arrow2[D, Fun[Nat, Nat], Nat],
				system, context, common, argW, argX, argC, tapW, tapX Fact) {
				inputs := a.Have(
					"Use the taps of W and x as the two inputs",
					Statement{
						Binders: "∀j:num.", Hypotheses: []string{"j < 2"},
						Conclusion: "probe_limit_argument(U, C, λi:D. «A»(i, j), I, λi:D. «f»(i, j)) ∧ " +
							"probe_limit_supplied(U, " +
							"    K, " +
							"    ν, " +
							"    p, " +
							"    C, " +
							"    λi:D. probe_tap(K(i), «A»(i, j), I(i), d(i)), " +
							"    λi:D. «f»(i, j))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Assume()
						b.Cases(b.TermAs[Bool]("j = 0"))
						b.When(
							"The first tap reads W",
							func(d *Argument, first Fact) {
								d.Show(
									"W is a supplied argument",
									By(first, argW, tapW))
							})
						b.Otherwise(
							"The second tap reads x",
							func(d *Argument, second Fact) {
								d.Show(
									"The assumed tap supplies x",
									By(second, argX, tapX))
							})
					}))
				ultra := a.Have(
					"The system has an ultrafilter",
					"ultra_on(U)",
					By(system, ProbeLimitSystemDef))
				determined := a.Have(
					"On a large set c is a function of the two inputs at the common site",
					"{i:D | «ready»(i)} ∈ U",
					Derive(func(b *Argument) {
						large := b.Have(
							"Work where the fibre criterion holds and c is a valid argument",
							"{i:D | «common»(i)} ∩ {i:D | «out»(i)} ∈ U",
							By(ultra, common, argC, ProbeLimitArgumentDef.At(U, C, Y, I, c), ultrafilter.UltraOnDef.At(U)))
						inside := b.Have(
							"These indices satisfy the hypotheses for a function of taps",
							"{i:D | «common»(i)} ∩ {i:D | «out»(i)} ⊆ {i:D | «ready»(i)}",
							Derive(func(e *Argument) {
								each := e.Have(
									"Check the sites, range and fibres at each such index",
									"∀i:D. «common»(i) ∧ «out»(i) ⇒ «ready»(i)",
									Derive(func(h *Argument) {
										i := h.FixAs[D]("i")
										data := h.Assume()
										h.Do(SplitConj(
											Case(
												"All three taps have the same site and c takes values in the target group",
												By(data, At(sameSite, I.Apply(i), h.TermAs[Fun[Nat, Real]]("d(i)")), cone_probe.ProbeArgumentDef)),
											Case(
												"The two input values determine c",
												Derive(func(q *Argument) {
													q.FixAs[Fun[Nat, Nat]]("u")
													q.FixAs[Fun[Nat, Nat]]("v")
													agree := q.Conjuncts(
														q.Assume(),
														"An assignment u",
														"An assignment v",
														"The two readings agree")
													q.Show(
														"At equal W, equality of x implies equality of c",
														By(data, agree[0], agree[1], agree[2].At(q.TermAs[Nat]("0")), agree[2].At(q.TermAs[Nat]("1"))))
												}))))
									}))
								e.Show(
									"Apply this at every index of the intersection",
									BySets(each))
							}))
						b.Show(
							"Enlarge the intersection",
							By(ultra, large, inside, ultrafilter.UltraOnDef.At(U)))
					}))
				a.Show(
					"Supply the tap of the function of W and x",
					By(
						system,
						context,
						determined,
						inputs,
						ProbeLimitTapFunctionSupplied.At(
							U,
							K,
							ν,
							p,
							C,
							a.TermAs[Nat]("2"),
							a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("«A»"),
							Y,
							I,
							a.TermAs[Fun3[D, Nat, Nat, Real]]("«a»"),
							d,
							a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«f»"),
							c)))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				H, X, Y *Arrow[D, GroupOps[Nat]],
				I *Arrow[D, Prod[Real, Real]],
				d *Arrow2[D, Nat, Real],
				W, x, c *Arrow2[D, Fun[Nat, Nat], Nat],
				given Fact) {
				a.Iff()
				a.Forward(
					"Read c from W and x",
					Cite(read))
				a.Backward(
					"Exchange x and c to read x from W and c",
					Cite(read))
			})
		}),
})}
