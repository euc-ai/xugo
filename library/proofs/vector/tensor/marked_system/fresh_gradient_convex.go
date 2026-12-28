package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshGradientConvex — moving fresh sites and output taps at independent
// signed speeds gives a nonnegative convex list cost on the real line.
// Each letter contributes a linear base price, so the full chord bound
// survives subtraction of that price.
var FreshGradientConvex = freshGradientConvexThm{family.Add(registry.ProofEntry{
	Name: "FreshGradientConvex",
	Key:  "prop_11080610d01c71d3",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀B:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀f:(num → real). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀X:(num → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀g:(num → real). " +
			"∀h:real. " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. j < m ⇒ finite(B(j)) ∧ B(j) ≠ ∅ ∧ fst(I(j)) < snd(I(j))",
			"fst(J) < snd(J)",
			"∀z:real. ∀a:num. a ∈ N ⇒ probe_limit_tempered(U, K, ν, p, «base»(z), Z(a), S(a), l(a))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    term_formed(U, Z, S, N, t(j)) ∧ " +
				"    term_group(Z, t(j)) = (λi:D. X(j)) ∧ " +
				"    term_sector(S, t(j)) = J",
		},
		Conclusion: "«base»(&0) = «fresh» ∧ " +
			"(∀z:real. " +
			"    probe_limit_context(U, K, ν, «base»(z)) ∧ «on»(z) ∧ ultra_below(U, λi:D. &0, «cost»(z))) ∧ " +
			"(∀u v a:real. " +
			"    &0 ≤ a ∧ a ≤ &1 ⇒ " +
			"    ultra_below(U, «cost»(«mix»(u, v, a)), λi:D. «mix»(«cost»(u, i), «cost»(v, i), a)))",
		Abbrev: Abbrev{
			{Name: "d", Text: "λr:real. λj:num. depth_site(-f(j) * r)"},
			{Name: "letter", Text: "λr:real. λj:num. log(&card(B(j))) * sector_width(I(j), {«d»(r, j)})"},
			{Name: "slope", Text: "Σ_{j<m} «letter»(&1, j)"},
			{Name: "fresh", Text: "λi:D. fresh_context(K(i), m, B, I)"},
			{Name: "base", Text: "λr:real. λi:D. cone_place(«fresh»(i), «d»(r))"},
			{Name: "price", Text: "λr:real. λi:D. cone_value(K(i), p(i), «base»(r, i))"},
			{Name: "mix", Text: "λu v a:real. (&1 - a) * u + a * v"},
			{Name: "functional", Text: "λi:D. tensor_functional(K(i), ν(i), p(i))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), G, J, depth_site(b))"},
			{Name: "outputs", Text: "λb:(num → real). λi:D. λj:num. " +
				"    probe_tap(K(i), X(j), J, depth_site(b(j)))"},
			{Name: "depth", Text: "λr:real. λj:num. h - g(j) * r"},
			{Name: "taps", Text: "λr:real. «outputs»(«depth»(r))"},
			{Name: "on", Text: "λr:real. term_list_on(U, K, ν, p, «base»(r), Z, S, l, N, t, «taps»(r), k)"},
			{Name: "cost", Text: "λr:real. term_list_cost(U, K, ν, p, «base»(r), Z, S, l, t, «taps»(r), k)"},
			{Name: "shift", Text: "λr:real. λj:num. depth_site(-g(j) * r)"},
			{Name: "origin", Text: "λi:D. λj:num. probe_tap(K(i), X(j), J, depth_site(h))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			scaleLetters := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀B:(num → set(num)). ∀I:(num → prod(real, real)). ∀f:(num → real). ∀r:real.",
				Hypotheses: []string{
					"∀j:num. j < m ⇒ fst(I(j)) < snd(I(j))",
				},
				Conclusion: "Σ_{j<m} «letter»(r, j) = r * «slope»",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					B *Arrow2[Nat, Nat, Bool],
					I *Arrow[Nat, Prod[Real, Real]],
					f *Arrow[Nat, Real],
					r *Expr[Real],
					sectors Fact,
				) {
					a.Do(Simp(Fwd(real_sum.ScalarLeft)))
					linear := a.Have(
						"Scaling the site scales the letter's contribution by the same signed factor",
						"∀j:num. j < m ⇒ «letter»(r, j) = r * «letter»(&1, j)",
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							active := a.Assume()
							scale := a.Have(
								"Every coordinate is a multiple of its value at one",
								"«d»(r, j) = (λq:num. r * «d»(&1, j, q))",
								Funext(),
								StripQuant(),
								Simp(Fwd(plane_sector.DepthSiteDef)),
								ByArith())
							a.Show(
								"The singleton width is homogeneous for either sign",
								scale.Rw(),
								ByArith(
									sectors.At(j),
									active,
									plane_sector.SectorWidthPointScale.At(I.Apply(j), r, a.TermAs[Fun[Nat, Real]]("«d»(&1, j)"))))
						}))
					a.Show(
						"Sum over the active letters",
						By(linear, real_sum.Congruence))
				})

			baseChord := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀m:num. " +
					"∀B:(num → set(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀f:(num → real).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"∀j:num. j < m ⇒ finite(B(j)) ∧ B(j) ≠ ∅ ∧ fst(I(j)) < snd(I(j))",
				},
				Conclusion: "(∀r:real. probe_limit_context(U, K, ν, «base»(r))) ∧ " +
					"(∀u v a:real. " +
					"    ultra_below(U, λi:D. «mix»(«price»(u, i), «price»(v, i), a), «price»(«mix»(u, v, a))))",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					m *Expr[Nat],
					B *Arrow2[Nat, Nat, Bool],
					I *Arrow[Nat, Prod[Real, Real]],
					f *Arrow[Nat, Real],
					system, letters Fact,
				) {
					prices := a.Have(
						"On every tensor functional the placement is valid and has the same slope",
						Statement{
							Binders:    "∀r:real. ∀i:D.",
							Hypotheses: []string{"«functional»(i)"},
							Conclusion: "cone_context_on(K(i), ν(i), «base»(r, i)) ∧ «price»(r, i) = r * «slope»",
						},
						Derive(func(a *Argument) {
							r := a.FixAs[Real]("r")
							i := a.FixAs[D]("i")
							functional := a.Assume()
							a.Show(
								"Read the fresh value as the sum of the scaled letter contributions",
								By(
									functional,
									letters,
									plane_sector.DepthSiteInPlane,
									convolution_window.FreshPlacedValue.At(
										K.Apply(i),
										a.TermAs[Fun[A, Real]]("ν(i)"),
										a.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										B,
										I,
										a.TermAs[Fun2[Nat, Nat, Real]]("«d»(r)"),
										m),
									At(scaleLetters, m, B, I, f, r)))
						}))
					large := a.Have(
						"Any set containing all tensor functionals belongs to the ultrafilter",
						"∀T:set(D). {i:D | «functional»(i)} ⊆ T ⇒ T ∈ U",
						By(a.Unfolded(system, probe_limit.ProbeLimitSystemDef), ultrafilter.UltraOnDef.At(U)))
					a.Do(SplitConj(
						Case(
							"Each placement is a limit context",
							Derive(func(a *Argument) {
								r := a.FixAs[Real]("r")
								a.Show(
									"Validity holds throughout the large set",
									Simp(Fwd(probe_limit.ProbeLimitContextDef)),
									BySets(
										large.At(a.TermAs[Set[D]]("{i:D | cone_context_on(K(i), ν(i), «base»(r, i))}")),
										prices.At(r)))
							})),
						Case(
							"The interpolated base attains its chord",
							Derive(func(arg *Argument) {
								u := arg.FixAs[Real]("u")
								v := arg.FixAs[Real]("v")
								arg.FixAs[Real]("a")
								arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
								arg.FixAs[Real]("e")
								positive := arg.Assume()
								middle := arg.TermAs[Real]("«mix»(u, v, a)")
								within := arg.Have(
									"Linearity makes the two prices agree within every positive tolerance",
									"∀i:D. «functional»(i) ⇒ «mix»(«price»(u, i), «price»(v, i), a) < «price»(«mix»(u, v, a), i) + e",
									Derive(func(b *Argument) {
										i := b.FixAs[D]("i")
										functional := b.Assume()
										b.Show(
											"All three values have the same slope",
											ByArith(positive, functional, prices.At(u, i), prices.At(v, i), prices.At(middle, i)))
									}))
								arg.Show(
									"Pass the comparison to the ultrafilter",
									BySets(
										large.At(arg.TermAs[Set[D]](
											"{i:D | «mix»(«price»(u, i), «price»(v, i), a) < «price»(«mix»(u, v, a), i) + e}")),
										within))
							}))))
				})

			boundedTap := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀G:group_ops(num). " +
					"∀J:prod(real, real). " +
					"∀b:real.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"abelian_group_on(G)",
					"finite(G.carrier)",
					"fst(J) < snd(J)",
				},
				Conclusion: "probe_limit_bounded(U, K, ν, p, λi:D. G, J, «tap»)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					G *Expr[GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					b *Expr[Real],
					data Fact,
				) {
					groups := a.Have(
						"The constant family consists everywhere of finite abelian groups",
						"{i:D | abelian_group_on(G) ∧ finite(G.carrier)} ∈ U",
						BySets(data, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), ultrafilter.UltraOnDef.At(U)))
					constant := a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. G")
					self := a.Have(
						"The tap lies below itself",
						"probe_limit_below(U, K, p, «tap», «tap»)",
						By(groups, data, term_circuit.ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, constant, J, b)))
					a.Show(
						"The given depth provides both bounds",
						By(
							groups,
							data,
							self,
							term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, constant, J, b),
							term_circuit.ProbeLimitBoundedDef.At(
								U, K, ν, p, constant, J, a.TermAs[Fun[D, ConeProbe[A]]]("«tap»"))))
				})

			tapList := ctx.Lemma(Statement{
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
					"∀X:(num → group_ops(num)). " +
					"∀J:prod(real, real). " +
					"∀b:(num → real). " +
					"∀k:num.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"fst(J) < snd(J)",
					"∀a:num. a ∈ N ⇒ probe_limit_tempered(U, K, ν, p, C, Z(a), S(a), l(a))",
					"∀j:num. " +
						"    j < k ⇒ " +
						"    abelian_group_on(X(j)) ∧ " +
						"    finite(X(j).carrier) ∧ " +
						"    term_formed(U, Z, S, N, t(j)) ∧ " +
						"    term_group(Z, t(j)) = (λi:D. X(j)) ∧ " +
						"    term_sector(S, t(j)) = J",
				},
				Conclusion: "term_list_on(U, K, ν, p, C, Z, S, l, N, t, «outputs»(b), k)",
			},
				func(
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
					X *Arrow[Nat, GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					b *Arrow[Nat, Real],
					k *Expr[Nat],
					system, sector, inputs, terms Fact,
				) {
					a.Do(Simp(Fwd(term_circuit.TermListOnDef)),
						SplitConjAll(
							Case(
								"The inputs are tempered",
								By(inputs)),
							Case(
								"All active terms are formed",
								By(terms)),
							Case(
								"Each output tap is bounded on its term's group and sector",
								Derive(func(a *Argument) {
									j := a.FixAs[Nat]("j")
									active := a.Assume()
									a.Show(
										"Use the assigned depth at this output",
										By(system, sector, terms.At(j), active, At(boundedTap, U, K, ν, p, X.Apply(j), J, b.Apply(j))))
								}))))
				})

			mixSites := ctx.Lemma("∀x u v a:real. "+
				"    (λq:num. «mix»(depth_site(-x * u, q), depth_site(-x * v, q), a)) = "+
				"    depth_site(-x * «mix»(u, v, a))",
				func(arg *Argument, x, u, v, a *Expr[Real]) {
					arg.Show(
						"Depth sites interpolate coordinate by coordinate",
						Funext(),
						StripQuant(),
						Simp(Fwd(plane_sector.DepthSiteDef)),
						ByArith())
				})

			shiftTap := ctx.Lemma("∀K:field_ops(A). ∀G:group_ops(num). ∀J:prod(real, real). ∀h x r:real. "+
				"    probe_translate(probe_tap(K, G, J, depth_site(h)), depth_site(-x * r)) = "+
				"    probe_tap(K, G, J, depth_site(h - x * r))",
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					G *Expr[GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					h, x, r *Expr[Real],
				) {
					a.Show(
						"A depth translation adds its signed displacement to the initial height",
						Simp(Fwd(term_circuit.ProbeDepthTapTranslate)),
						ByArith())
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					m *Expr[Nat],
					B *Arrow2[Nat, Nat, Bool],
					I *Arrow[Nat, Prod[Real, Real]],
					f *Arrow[Nat, Real],
					Z *Arrow2[Nat, D, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					N *Expr[Set[Nat]],
					t *Arrow[Nat, GateTerm[D]],
					X *Arrow[Nat, GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					g *Arrow[Nat, Real],
					h *Expr[Real],
					k *Expr[Nat],
					system, letters, sector, inputs, terms Fact,
				) {
					base := a.Conjuncts(
						GroupPremises(system, letters, At(baseChord, U, K, ν, p, m, B, I, f)),
						"Every placement gives a limit context",
						"The base dominates its chord")
					lists := a.Have(
						"The output list is admissible at every parameter",
						"∀z:real. «on»(z)",
						Derive(func(a *Argument) {
							z := a.FixAs[Real]("z")
							a.Show(
								"Use the tempered inputs and the shifted depths",
								By(
									terms,
									inputs.At(z),
									sector,
									system,
									At(
										tapList,
										U,
										K,
										ν,
										p,
										a.TermAs[Fun[D, ConeContext[A]]]("«base»(z)"),
										Z,
										S,
										l,
										N,
										t,
										X,
										J,
										a.TermAs[Fun[Nat, Real]]("«depth»(z)"),
										k)))
						}))
					a.Do(SplitConjAll(
						Case(
							"At zero the sites of the fresh context are unchanged",
							Simp(
								Fwd(cone_context.ConePlaceDef),
								Fwd(convolution_window.FreshContextDef),
								Fwd(plane_sector.DepthSiteDef)),
							ByArith()),
						Case(
							"Attachment has nonnegative cost at every parameter",
							Derive(func(a *Argument) {
								z := a.FixAs[Real]("z")
								a.Show(
									"Apply the attachment rule to the valid list",
									By(
										system,
										base[0].At(z),
										lists.At(z),
										term_circuit.TermAttachmentRule.At(
											U,
											K,
											ν,
											p,
											a.TermAs[Fun[D, ConeContext[A]]]("«base»(z)"),
											Z,
											S,
											l,
											N,
											t,
											a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»(z)"),
											k)))
							})),
						Case(
							"Interpolate the input sites and output translations together",
							Derive(func(arg *Argument) {
								u := arg.FixAs[Real]("u")
								v := arg.FixAs[Real]("v")
								a := arg.FixAs[Real]("a")
								weight := arg.Assume()
								middle := arg.TermAs[Real]("«mix»(u, v, a)")
								chord := arg.Simplified(
									term_circuit.TermCostConvex.At(
										U, K, ν, p, arg.TermAs[Fun[D, ConeContext[A]]]("«fresh»"), Z, S, l, N, t,
										arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«origin»"), k,
										arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. «d»(u)"),
										arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. «d»(v)"),
										arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. «shift»(u)"),
										arg.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. «shift»(v)"), a),
									Fwd(mixSites),
									Fwd(shiftTap))
								arg.Show(
									"The base chord bound leaves the convexity inequality for the additional cost",
									By(
										system,
										weight,
										base[0].At(u),
										lists.At(u),
										base[0].At(v),
										lists.At(v),
										base[0].At(middle),
										lists.At(middle),
										base[1].At(u, v, a),
										chord))
							}))))
				})
		}),
})}
