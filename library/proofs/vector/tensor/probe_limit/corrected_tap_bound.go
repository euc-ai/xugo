package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitCorrectedTapBound — at a common sector and depth, a list costs
// at most another if each requested reading is determined by one tap of
// the other list and a supplied correction. Both choices may vary with
// the requested reading. Attach the given list once and read each pair
// in that extension.
var ProbeLimitCorrectedTapBound = probeLimitCorrectedTapBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCorrectedTapBound",
	Key:  "prop_26f3e193f806b168",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀h:real. " +
			"∀f g:(D → num → (num → num) → num). " +
			"∀k n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"«data»(X, f, k)",
			"«data»(Y, g, n)",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    ∃t:num. ∃Z:group_ops(num). ∃W:(D → (num → num) → num). " +
				"        t < k ∧ " +
				"        abelian_group_on(Z) ∧ " +
				"        finite(Z.carrier) ∧ " +
				"        probe_limit_argument(U, C, λi:D. Z, λi:D. I, W) ∧ " +
				"        probe_limit_supplied(U, K, ν, p, C, «tap»(Z), W) ∧ " +
				"        «determines»(λi:D. f(i, t), W, λi:D. g(i, j)) ∈ U",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. probe_list_cost(K(i), p(i), C(i), «taps»(Y, i), g(i), n), " +
			"    λi:D. probe_list_cost(K(i), p(i), C(i), «taps»(X, i), f(i), k))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λZ:group_ops(num). λi:D. probe_tap(K(i), Z, I, depth_site(h))"},
			{Name: "taps", Text: "λX:(num → group_ops(num)). λi:D. λj:num. «tap»(X(j), i)"},
			{Name: "data", Text: "λX:(num → group_ops(num)). " +
				"λf:(D → num → (num → num) → num). " +
				"λk:num. " +
				"∀j:num. " +
				"    j < k ⇒ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(j), λi:D. I, λi:D. f(i, j))"},
			{Name: "determines", Text: "λr s v:(D → (num → num) → num). " +
				"    {i:D | " +
				"        ∀x y:(num → num). " +
				"            x ∈ cone_assignments(C(i)) ∧ " +
				"            y ∈ cone_assignments(C(i)) ∧ " +
				"            r(i, x) = r(i, y) ∧ " +
				"            s(i, x) = s(i, y) ⇒ " +
				"            v(i, x) = v(i, y)}"},
			{Name: "functional", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "arguments", Text: "λj:num. {i:D | probe_argument(C(i), X(j), I, f(i, j))}"},
			{Name: "together", Text: "{i:D | ∀j:num. j ∈ {j:num | j < k} ⇒ i ∈ «arguments»(j)}"},
			{Name: "valid", Text: "λX:(num → group_ops(num)). λf:(D → num → (num → num) → num). λk:num. " +
				"    {i:D | " +
				"        ∀j:num. " +
				"            j < k ⇒ " +
				"            probe_on(K(i), ν(i), X(j), I, «taps»(X, i, j)) ∧ " +
				"            probe_argument(C(i), X(j), I, f(i, j))}"},
			{Name: "extensions", Text: "{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))}"},
			{Name: "output", Text: "{i:D | probe_argument(C(i), Y, I, g(i))}"},
			{Name: "groups", Text: "λj:num. COND(j = 0, X, Z)"},
			{Name: "inputs", Text: "λi:D. λj:num. " +
				"    COND(j = 0, probe_limit_carry(C, u, f, i), probe_limit_carry(C, u, W, i))"},
			{Name: "ready", Text: "λi:D. " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(Y) ∧ " +
				"    finite(Y.carrier) ∧ " +
				"    depth_site(h) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 2 ⇒ " +
				"        abelian_group_on(«groups»(j)) ∧ " +
				"        finite(«groups»(j).carrier) ∧ " +
				"        depth_site(h) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(h, k) - depth_site(h, k)) ∈ sector_rear_cone(I)) ∧ " +
				"    (∀x:(num → num). " +
				"        x ∈ cone_assignments(E(i)) ⇒ probe_limit_carry(C, u, g, i, x) ∈ Y.carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(E(i)) ∧ " +
				"        y ∈ cone_assignments(E(i)) ∧ " +
				"        (∀j:num. j < 2 ⇒ «inputs»(i, j, x) = «inputs»(i, j, y)) ⇒ " +
				"        probe_limit_carry(C, u, g, i, x) = probe_limit_carry(C, u, g, i, y))"},
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "after", Text: "λi:D. probe_list_attach(K(i), C(i), «taps»(X, i), f(i), k)"},
			{Name: "supplied", Text: "λZ:group_ops(num). λr:(D → (num → num) → num). " +
				"    probe_limit_supplied(U, K, ν, p, «after», «tap»(Z), probe_limit_carry(C, «identity», r))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sameSite := sameSiteRear(ctx)
		validList := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀X:(num → group_ops(num)). " +
				"∀I:prod(real, real). " +
				"∀h:real. " +
				"∀f:(D → num → (num → num) → num). " +
				"∀k:num.",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"fst(I) < snd(I)",
				"«data»(X, f, k)",
			},
			Conclusion: "«valid»(X, f, k) ∈ U",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X *Arrow[Nat, GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				h *Expr[Real],
				f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				k *Expr[Nat],
				system, sector, data Fact,
			) {
				limit := a.Have(
					"Almost every index carries a tensor functional",
					"ultra_on(U) ∧ «functional» ∈ U",
					By(system, ProbeLimitSystemDef))
				each := a.Have(
					"Each reading is an argument on a large set",
					"∀j:num. j < k ⇒ «arguments»(j) ∈ U",
					By(data, ProbeLimitArgumentDef))
				together := a.Have(
					"Intersect the argument sets over the finite list",
					"«together» ∈ U",
					By(
						each,
						limit,
						num_segment.FiniteBelowStrict,
						ultrafilter.UltraFiniteMeet.At(
							U, a.TermAs[Set[Nat]]("{j:num | j < k}"), a.TermAs[Fun[Nat, Set[D]]]("«arguments»"))))
				included := a.Have(
					"The functional admits every tap at the given depth",
					"«functional» ∩ «together» ⊆ «valid»(X, f, k)",
					BySets(data, sector, plane_sector.DepthSiteInPlane, cone_probe.ProbeTapOn))
				a.Show(
					"The probes and their arguments are simultaneously valid",
					By(together, included, limit, ultrafilter.UltraOnDef.At(U)))
			})

		corrected := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C E:(D → cone_context(A)). " +
				"∀u:(D → num → num). " +
				"∀X Z Y:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀h:real. " +
				"∀f W g:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_system(U, K, ν, p)",
				"probe_limit_extension(U, K, ν, C, E, u)",
				"fst(I) < snd(I)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"probe_limit_argument(U, C, λi:D. X, λi:D. I, f)",
				"abelian_group_on(Z)",
				"finite(Z.carrier)",
				"probe_limit_argument(U, C, λi:D. Z, λi:D. I, W)",
				"abelian_group_on(Y)",
				"finite(Y.carrier)",
				"probe_limit_argument(U, C, λi:D. Y, λi:D. I, g)",
				"probe_limit_supplied(U, K, ν, p, E, «tap»(X), probe_limit_carry(C, u, f))",
				"probe_limit_supplied(U, K, ν, p, C, «tap»(Z), W)",
				"«determines»(f, W, g) ∈ U",
			},
			Conclusion: "probe_limit_supplied(U, K, ν, p, E, «tap»(Y), probe_limit_carry(C, u, g))",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C, E *Arrow[D, ConeContext[A]],
				u *Arrow2[D, Nat, Nat],
				X, Z, Y *Expr[GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				h *Expr[Real],
				f, W, g *Arrow2[D, Fun[Nat, Nat], Nat],
				system, extension, sector Fact,
				groupX, finiteX, argF Fact,
				groupZ, finiteZ, argW Fact,
				groupY, finiteY, argG Fact,
				suppliedF, suppliedW, determines Fact,
			) {
				filter := a.Have(
					"The system carries an ultrafilter",
					"ultra_on(U)",
					By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
				laws := ultrafilter.UltraOnDef.At(U)
				target := a.Have(
					"The extension is a limit context",
					"probe_limit_context(U, K, ν, E)",
					By(filter, extension, ProbeLimitExtensionTarget.At(U, K, ν, C, E, u)))
				correction := a.Have(
					"The correction stays supplied after extension",
					"probe_limit_supplied(U, K, ν, p, E, «tap»(Z), probe_limit_carry(C, u, W))",
					By(
						system,
						extension,
						suppliedW,
						ProbeLimitSupplyExtension.At(U, K, ν, p, C, E, u, a.TermAs[Fun[D, ConeProbe[A]]]("«tap»(Z)"), W)))
				sectors := a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I")
				inputs := a.Have(
					"Use the carried reading and correction as two supplied inputs",
					Statement{
						Binders: "∀j:num.", Hypotheses: []string{"j < 2"},
						Conclusion: "probe_limit_argument(U, E, λi:D. «groups»(j), λi:D. I, λi:D. «inputs»(i, j)) ∧ " +
							"probe_limit_supplied(U, K, ν, p, E, «tap»(«groups»(j)), λi:D. «inputs»(i, j))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Assume()
						b.Cases(b.TermAs[Bool]("j = 0"))
						b.When(
							"The first input reads f",
							func(c *Argument, first Fact) {
								c.Show(
									"Carry the argument of the selected tap",
									By(
										first,
										filter,
										extension,
										argF,
										suppliedF,
										ProbeLimitArgumentCarry.At(
											U, K, ν, C, E, u, c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X"), sectors, f)))
							})
						b.Otherwise(
							"The second input reads W",
							func(c *Argument, second Fact) {
								c.Show(
									"Carry the argument of the correction",
									By(
										second,
										filter,
										extension,
										argW,
										correction,
										ProbeLimitArgumentCarry.At(
											U, K, ν, C, E, u, c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Z"), sectors, W)))
							})
					}))

				site := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
				each := a.Have(
					"At every common index the carried readings determine the output",
					"∀i:D. i ∈ «extensions» ∧ i ∈ «output» ∧ i ∈ «determines»(f, W, g) ⇒ «ready»(i)",
					Derive(func(b *Argument) {
						i := b.FixAs[D]("i")
						given := b.Assume()
						b.Show(
							"Check the taps and compare their fibres by projection",
							Simp(Fwd(ProbeLimitCarryDef)),
							SplitConj(
								Case(
									"All taps use the same site and the output has the right range",
									SplitConj(
										Case(
											"Both input sites have zero displacement from the output",
											By(
												sector,
												groupX,
												groupY,
												groupZ,
												finiteX,
												finiteY,
												finiteZ,
												plane_sector.DepthSiteInPlane,
												At(sameSite, I, site))),
										Case(
											"The output on a pulled assignment belongs to the target group",
											By(
												given,
												cone_context.ConeExtensionPull,
												cone_probe.ProbeArgumentDef.At(C.Apply(i), Y, I, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)")))))),
								Case(
									"Equality of both inputs implies equality of the output",
									Derive(func(c *Argument) {
										x := c.FixAs[Fun[Nat, Nat]]("x")
										y := c.FixAs[Fun[Nat, Nat]]("y")
										pair := c.Conjuncts(
											c.Assume(),
											"An assignment x",
											"An assignment y",
											"Both inputs agree")
										valuation := c.TermAs[Fun[A, Real]]("ν(i)")
										projection := c.TermAs[Fun[Nat, Nat]]("u(i)")
										c.Show(
											"Project the two assignments and read the equalities at zero and one",
											By(
												given,
												pair[0],
												pair[1],
												pair[2].At(c.TermAs[Nat]("0")),
												pair[2].At(c.TermAs[Nat]("1")),
												cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), E.Apply(i), projection, x),
												cone_context.ConeExtensionPull.At(K.Apply(i), valuation, C.Apply(i), E.Apply(i), projection, y)))
									}))))
					}))
				included := a.Have(
					"The intersection suffices for all conditions on the pair",
					"«extensions» ∩ «output» ∩ «determines»(f, W, g) ⊆ {i:D | «ready»(i)}",
					BySets(each))
				ready := a.Have(
					"Those conditions hold on a large set",
					"{i:D | «ready»(i)} ∈ U",
					By(
						filter,
						determines,
						a.Unfolded(argG, ProbeLimitArgumentDef),
						a.Unfolded(extension, ProbeLimitExtensionDef),
						included,
						laws))
				a.Show(
					"Supply the output as a function of the two inputs",
					By(
						system,
						target,
						ready,
						inputs,
						ProbeLimitTapFunctionSupplied.At(
							U,
							K,
							ν,
							p,
							E,
							a.TermAs[Nat]("2"),
							a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. «groups»"),
							a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"),
							sectors,
							a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(h)"),
							a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(h)"),
							a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«inputs»"),
							a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_carry(C, u, g)"))))
			})

		return ctx.Theorem(headline,
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				X, Y *Arrow[Nat, GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				h *Expr[Real],
				f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				k, n *Expr[Nat],
				system, context, sector, source, requested, choices Fact,
			) {
				validSource := a.Have(
					"The given taps are simultaneously valid",
					"«valid»(X, f, k) ∈ U",
					By(system, sector, source, At(validList, U, K, ν, p, C, X, I, h, f, k)))
				validTarget := a.Have(
					"The requested taps are simultaneously valid",
					"«valid»(Y, g, n) ∈ U",
					By(system, sector, requested, At(validList, U, K, ν, p, C, Y, I, h, g, n)))
				F := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(X)")
				G := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(Y)")
				sourceGroups := a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. X")
				sectors := a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I")
				attached := a.Conjuncts(
					GroupPremises(
						system,
						context,
						validSource,
						ProbeLimitListSelfSupply.At(U, K, ν, p, C, F, f, sourceGroups, sectors, k)),
					"Attaching the given list extends the context",
					"Every original tap is supplied there")
				extension, available := attached[0], attached[1]
				supplied := a.Have(
					"The same extension supplies each requested tap",
					"∀j:num. j < n ⇒ «supplied»(Y(j), λi:D. g(i, j))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						t, Z, W, choice := b.Unpack3As[Nat, GroupOps[Nat], Fun2[D, Fun[Nat, Nat], Nat]](
							GroupPremises(below, choices.At(j)), "t", "Z", "W")
						b.Show(
							"Read the requested value from tap t and its supplied correction W",
							By(
								system,
								extension,
								sector,
								below,
								choice,
								source.At(t),
								requested.At(j),
								available.At(t),
								At(
									corrected,
									U,
									K,
									ν,
									p,
									C,
									b.TermAs[Fun[D, ConeContext[A]]]("«after»"),
									b.TermAs[Fun2[D, Nat, Nat]]("«identity»"),
									X.Apply(t),
									Z,
									Y.Apply(j),
									I,
									h,
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. f(i, t)"),
									W,
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, j)"))))
					}))
				a.Show(
					"The requested list costs at most the given list",
					By(
						system,
						context,
						validSource,
						validTarget,
						supplied,
						ProbeLimitListSupplyBound.At(
							U,
							K,
							ν,
							p,
							C,
							F,
							G,
							f,
							g,
							sourceGroups,
							a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. Y"),
							sectors,
							sectors,
							k,
							n)))
			})
	}),
})}
