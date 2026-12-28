package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProjectedTapCosts compares g with the images of v at one depth.
// On a large set g_j agrees on assignments with the image of u_j.
// The quotient of u_j by v_j is supplied. On each fibre of this
// quotient the two images differ by a fixed left translation, so g
// supplies the images of v. If every v_j reads the same root, that
// one root tap supplies all of g.
var TermProjectedTapCosts = termProjectedTapCostsThm{family.Add(registry.ProofEntry{
	Name: "TermProjectedTapCosts",
	Key:  "prop_b39cddadbbfb4d7",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀h:real. " +
			"∀α:(num → num → num). " +
			"∀u v:(num → D → (num → num) → num). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    abelian_group_on(Y(j)) ∧ " +
				"    finite(Y(j).carrier) ∧ " +
				"    group_homomorphism(X(j), Y(j), α(j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(j), λi:D. I, u(j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(j), λi:D. I, v(j)) ∧ " +
				"    probe_limit_congruent(U, K, ν, p, C, λi:D. X(j), I, u(j), v(j), h) ∧ " +
				"    {i:D | ∀a:(num → num). a ∈ cone_assignments(C(i)) ⇒ g(i, j, a) = α(j, u(j, i, a))} ∈ U",
		},
		Conclusion: "ultra_below(U, «cost»(«projected»), «cost»(g)) ∧ " +
			"(∀Z:group_ops(num). ∀y:(D → (num → num) → num). " +
			"    abelian_group_on(Z) ∧ " +
			"    finite(Z.carrier) ∧ " +
			"    probe_limit_argument(U, C, λi:D. Z, λi:D. I, y) ∧ " +
			"    (∀j:num. j < n ⇒ v(j) = y) ⇒ " +
			"    ultra_below(U, " +
			"        «cost»(g), " +
			"        λi:D. probe_list_cost(K(i), p(i), C(i), λj:num. «tap»(Z, i), λj:num. y(i), 1)))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:D. X"},
			{Name: "target", Text: "λi:D. Y"},
			{Name: "imageU", Text: "λi:D. λx:(num → num). α(u(i, x))"},
			{Name: "imageV", Text: "λi:D. λx:(num → num). α(v(i, x))"},
			{Name: "W", Text: "probe_limit_quotient(«source», u, v)"},
			{Name: "agree", Text: "{i:D | " +
				"    ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = «imageU»(i, x)}"},
			{Name: "natural", Text: "{i:D | " +
				"    ∀x:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ⇒ " +
				"        Y.mul(«imageU»(i, x), Y.inv(«imageV»(i, x))) = α(«W»(i, x))}"},
			{Name: "fibres", Text: "{i:D | " +
				"    ∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ «W»(i, x) = «W»(i, y) ⇒ " +
				"        (g(i, x) = g(i, y) ⇔ «imageV»(i, x) = «imageV»(i, y))}"},
			{Name: "good", Text: "{i:D | probe_argument(C(i), Y, I, «imageU»(i))} ∩ " +
				"{i:D | probe_argument(C(i), Y, I, «imageV»(i))} ∩ " +
				"«agree» ∩ " +
				"«natural»"},
			{Name: "tap", Text: "λZ:group_ops(num). λi:D. probe_tap(K(i), Z, I, depth_site(h))"},
			{Name: "cost", Text: "λr:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), λj:num. «tap»(Y(j), i), r(i), n)"},
			{Name: "projected", Text: "λi:D. λj:num. λx:(num → num). α(j, v(j, i, x))"},
			{Name: "quotient", Text: "λj:num. probe_limit_quotient(λi:D. X(j), u(j), v(j))"},
			{Name: "determines", Text: "λr s b:(D → (num → num) → num). " +
				"    {i:D | " +
				"        ∀x z:(num → num). " +
				"            x ∈ cone_assignments(C(i)) ∧ " +
				"            z ∈ cone_assignments(C(i)) ∧ " +
				"            r(i, x) = r(i, z) ∧ " +
				"            s(i, x) = s(i, z) ⇒ " +
				"            b(i, x) = b(i, z)}"},
			{Name: "choice", Text: "λt k:num. λT:group_ops(num). λW:(D → (num → num) → num). " +
				"    t < k ∧ " +
				"    abelian_group_on(T) ∧ " +
				"    finite(T.carrier) ∧ " +
				"    probe_limit_argument(U, C, λi:D. T, λi:D. I, W) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, «tap»(T), W)"},
			{Name: "same", Text: "λj:num. " +
				"    {i:D | " +
				"        ∀x z:(num → num). " +
				"            x ∈ cone_assignments(C(i)) ∧ " +
				"            z ∈ cone_assignments(C(i)) ∧ " +
				"            «quotient»(j, i, x) = «quotient»(j, i, z) ⇒ " +
				"            (g(i, j, x) = g(i, j, z) ⇔ «projected»(i, j, x) = «projected»(i, j, z))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			translate := ctx.Lemma(Statement{
				Binders: "∀C:cone_context(A). " +
					"∀Y:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀α:(num → num). " +
					"∀f v g W:((num → num) → num).",
				Hypotheses: []string{
					"group_on(Y)",
					"probe_argument(C, Y, I, f)",
					"probe_argument(C, Y, I, v)",
					"∀x:(num → num). x ∈ cone_assignments(C) ⇒ g(x) = f(x)",
					"∀x:(num → num). x ∈ cone_assignments(C) ⇒ Y.mul(f(x), Y.inv(v(x))) = α(W(x))",
				},
				Conclusion: "probe_argument(C, Y, I, g) ∧ " +
					"(∀x y:(num → num). " +
					"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ W(x) = W(y) ⇒ " +
					"    (g(x) = g(y) ⇔ v(x) = v(y)))",
			},
				func(
					a *Argument,
					C *Expr[ConeContext[A]],
					Y *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					α *Arrow[Nat, Nat],
					f, v, g, W *Arrow[Fun[Nat, Nat], Nat],

					structure, original, denominator, agree, ratio Fact,
				) {
					input := a.Unfolded(original, cone_probe.ProbeArgumentDef)
					other := a.Unfolded(denominator, cone_probe.ProbeArgumentDef)
					local := a.Unfolded(input, cone_context.ConeTypeDef)
					a.Do(SplitConj(
						Case(
							"Agreement on assignments preserves the sector and the carrier",
							Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
							By(agree, local)),
						Case(
							"On a fibre of W the left multiplier is fixed",
							Derive(func(b *Argument) {
								recover := b.Have(
									"Multiply the quotient by its denominator to recover g",
									Statement{
										Binders:    "∀z:(num → num).",
										Hypotheses: []string{"z ∈ cone_assignments(C)"},
										Conclusion: "v(z) ∈ Y.carrier ∧ α(W(z)) ∈ Y.carrier ∧ Y.mul(α(W(z)), v(z)) = g(z)",
									},
									Derive(func(c *Argument) {
										z := c.FixAs[Fun[Nat, Nat]]("z")
										assigned := c.Assume()
										c.Show(
											"Cancel the inverse on the right",
											By(
												assigned,
												input,
												other,
												agree.At(z),
												ratio.At(z),
												group.InvIn.Read(structure).AsFact().At(v.Apply(z)),
												group.MulIn.Read(structure).AsFact().At(f.Apply(z), c.TermAs[Nat]("Y.inv(v(z))")),
												group.InvMulCancelRightOn.Read(structure).AsFact().At(v.Apply(z), f.Apply(z))))
									}))
								x := b.FixAs[Fun[Nat, Nat]]("x")
								y := b.FixAs[Fun[Nat, Nat]]("y")
								same := b.Assume()
								b.Show(
									"Cancel the common image of the correction on the left",
									By(
										same,
										recover.At(x),
										recover.At(y),
										group.LeftCancelOn.Read(structure).AsFact().At(α.Apply(W.Apply(x)), v.Apply(x), v.Apply(y))))
							}))))
				})
			project := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀C:(D → cone_context(A)). " +
					"∀X Y:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀α:(num → num). " +
					"∀u v g:(D → (num → num) → num).",
				Hypotheses: []string{
					"ultra_on(U)",
					"group_homomorphism(X, Y, α)",
					"probe_limit_argument(U, C, «source», λi:D. I, u)",
					"probe_limit_argument(U, C, «source», λi:D. I, v)",
					"«agree» ∈ U",
				},
				Conclusion: "probe_limit_argument(U, C, «target», λi:D. I, g) ∧ " +
					"probe_limit_argument(U, C, «target», λi:D. I, «imageV») ∧ " +
					"probe_limit_argument(U, C, «source», λi:D. I, «W») ∧ " +
					"«fibres» ∈ U",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					C *Arrow[D, ConeContext[A]],
					X, Y *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					α *Arrow[Nat, Nat],
					u, v, g *Arrow2[D, Fun[Nat, Nat], Nat],

					filter, hom, first, second, agree Fact,
				) {
					source := a.TermAs[Fun[D, GroupOps[Nat]]]("«source»")
					target := a.TermAs[Fun[D, GroupOps[Nat]]]("«target»")
					maps := a.TermAs[Fun2[D, Nat, Nat]]("λi:D. α")
					interval := a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I")
					laws := ultrafilter.UltraOnDef.At(U)
					contains := a.Have(
						"The same homomorphism applies at every index of agreement",
						"«agree» ⊆ {i:D | group_homomorphism(X, Y, α)}",
						BySets(hom))
					large := a.Have(
						"The homomorphism law holds on a large set",
						"{i:D | group_homomorphism(X, Y, α)} ∈ U",
						By(filter, agree, contains, laws))
					within := a.Have(
						"Both readings use the same sector",
						"sector_within(I, I)",
						Simp(Fwd(plane_sector.SectorWithinDef)),
						By(real_order_ring.LessEqRefl))
					quotient := a.Have(
						"The quotient is admissible and its image is the quotient of the images",
						"probe_limit_argument(U, C, «source», λi:D. I, «W») ∧ "+
							"{i:D | "+
							"    ∀x:(num → num). "+
							"        x ∈ cone_assignments(C(i)) ⇒ "+
							"        probe_limit_quotient(«target», «imageU», «imageV», i, x) = α(«W»(i, x))} ∈ "+
							"U",
						By(
							filter,
							within,
							large,
							first,
							second,
							ProbeLimitQuotientImage.At(U, C, source, target, maps, I, I, u, v)))
					images := a.Have(
						"Both images are arguments on the target group",
						"probe_limit_argument(U, C, «target», λi:D. I, «imageU») ∧ "+
							"probe_limit_argument(U, C, «target», λi:D. I, «imageV»)",
						By(
							filter,
							large,
							first,
							second,
							ProbeLimitArgumentImage.At(U, C, source, target, maps, I, u),
							ProbeLimitArgumentImage.At(U, C, source, target, maps, I, v)))
					good := a.Have(
						"Intersect the argument, agreement and quotient conditions",
						"«good» ∈ U",
						Simp(Fwd(ProbeLimitQuotientDef)),
						By(
							filter,
							agree,
							a.Unfolded(images, probe_limit.ProbeLimitArgumentDef),
							a.Unfolded(quotient, ProbeLimitQuotientDef),
							laws))
					pointwise := a.Have(
						"Throughout the intersection g is admissible and has the required fibres",
						"∀i:D. i ∈ «good» ⇒ probe_argument(C(i), Y, I, g(i)) ∧ i ∈ «fibres»",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							inside := b.Assume()
							b.Show(
								"Apply left translation to the two projected arguments",
								BySets(
									inside,
									hom,
									group_homomorphism.Target.At(X, Y, α),
									At(translate, C.Apply(i), Y, I, α,
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«imageU»(i)"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«imageV»(i)"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(i)"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«W»(i)"))))
						}))
					included := a.Have(
						"Both conditions hold on supersets of the intersection",
						"«good» ⊆ {i:D | probe_argument(C(i), Y, I, g(i))} ∧ «good» ⊆ «fibres»",
						BySets(pointwise))
					a.Show(
						"Pass the two conclusions to the ultrafilter",
						By(
							filter,
							good,
							included,
							quotient,
							images,
							laws,
							probe_limit.ProbeLimitArgumentDef.At(U, C, target, interval, g)))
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
					α *Arrow2[Nat, Nat, Nat],
					u, v *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],

					system, context, positive, readings Fact,
				) {
					filter := a.Have(
						"The limit system is indexed by an ultrafilter",
						"ultra_on(U)",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
					laws := ultrafilter.UltraOnDef.At(U)
					paired := a.Have(
						"Each supplied quotient identifies the fibres of the two projected readings",
						Statement{Binders: "∀j:num.", Hypotheses: []string{"j < n"},
							Conclusion: "abelian_group_on(Y(j)) ∧ " +
								"finite(Y(j).carrier) ∧ " +
								"probe_limit_argument(U, C, λi:D. Y(j), λi:D. I, λi:D. g(i, j)) ∧ " +
								"probe_limit_argument(U, C, λi:D. Y(j), λi:D. I, λi:D. «projected»(i, j)) ∧ " +
								"abelian_group_on(X(j)) ∧ " +
								"finite(X(j).carrier) ∧ " +
								"probe_limit_argument(U, C, λi:D. X(j), λi:D. I, «quotient»(j)) ∧ " +
								"probe_limit_supplied(U, K, ν, p, C, «tap»(X(j)), «quotient»(j)) ∧ " +
								"«same»(j) ∈ U",
						},
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							index := b.Assume()
							first := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("u(j)")
							second := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("v(j)")
							b.Show(
								"Apply the homomorphism and use congruence to supply the correction",
								By(
									filter,
									index,
									readings.At(j),
									At(
										project,
										U,
										C,
										X.Apply(j),
										Y.Apply(j),
										I,
										b.TermAs[Fun[Nat, Nat]]("α(j)"),
										first,
										second,
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, j)")),
									ProbeLimitCongruentDef.At(
										U, K, ν, p, C, b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(j)"), I, first, second, h)))
						}))
					a.Do(SplitConj(
						Case(
							"Read each projection of v from the corresponding entry of g",
							Derive(func(b *Argument) {
								choices := b.Have(
									"Choose the same index and its supplied quotient",
									Statement{Binders: "∀j:num.", Hypotheses: []string{"j < n"},
										Conclusion: "∃t:num. ∃T:group_ops(num). ∃W:(D → (num → num) → num). " +
											"    «choice»(t, n, T, W) ∧ «determines»(λi:D. g(i, t), W, λi:D. «projected»(i, j)) ∈ U",
									},
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										index := c.Assume()
										c.Take(j)
										c.Take(X.Apply(j))
										c.Take(c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«quotient»(j)"))
										included := c.Have(
											"Equal readings of g give equal projections on a quotient fibre",
											"«same»(j) ⊆ «determines»(λi:D. g(i, j), «quotient»(j), λi:D. «projected»(i, j))",
											BySets())
										c.Show(
											"This determination holds on a large set",
											By(index, filter, paired.At(j), included, laws))
									}))
								b.Show(
									"Charge the projected list to the list of g",
									By(
										system,
										context,
										positive,
										paired,
										choices,
										probe_limit.ProbeLimitCorrectedTapBound.At(
											U, K, ν, p, C, Y, Y, I, h, g, b.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«projected»"), n, n)))
							})),
						Case(
							"A single tap of a common root pays for every entry of g",
							Derive(func(b *Argument) {
								b.FixAs[GroupOps[Nat]]("Z")
								b.FixAs[Fun2[D, Fun[Nat, Nat], Nat]]("y")
								root := b.Assume()
								shared := b.Conjuncts(
									root,
									"The root group is abelian",
									"Its carrier is finite",
									"The root is admissible",
									"Every v reads this root")
								commonRoot := shared[3]
								choices := b.Have(
									"Pair the only root tap with the quotient at the requested index",
									Statement{Binders: "∀j:num.", Hypotheses: []string{"j < n"},
										Conclusion: "∃t:num. ∃T:group_ops(num). ∃W:(D → (num → num) → num). " +
											"    «choice»(t, 1, T, W) ∧ «determines»(y, W, λi:D. g(i, j)) ∈ U",
									},
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										index := c.Assume()
										c.Take(ctx.Nat(0))
										c.Take(X.Apply(j))
										c.Take(c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«quotient»(j)"))
										included := c.Have(
											"Equal root values give equal projections and hence equal g on the fibre",
											"«same»(j) ⊆ «determines»(y, «quotient»(j), λi:D. g(i, j))",
											BySets(index, commonRoot.At(j)))
										c.Show(
											"The same supplied correction works in this direction",
											By(index, filter, paired.At(j), included, laws))
									}))
								b.Show(
									"Apply the list bound with a single input",
									By(
										system,
										context,
										positive,
										root,
										paired,
										choices,
										probe_limit.ProbeLimitCorrectedTapBound.At(
											U,
											K,
											ν,
											p,
											C,
											b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. Z"),
											Y,
											I,
											h,
											b.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. y(i)"),
											g,
											ctx.Nat(1),
											n)))
							}))))
				})
		}),
})}
