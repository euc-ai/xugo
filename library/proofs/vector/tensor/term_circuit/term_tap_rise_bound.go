package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeDepthTapTranslate adds the translation depth to a tap's depth.
// Only the site of the single leg changes.
var ProbeDepthTapTranslate = probeDepthTapTranslateThm{family.Add(registry.ProofEntry{
	Name: "ProbeDepthTapTranslate",
	Key:  "prop_73ec94b25c9f00a9",
	Build: family.Theorem("∀K:field_ops(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀a h:real. "+
		"    probe_translate(probe_tap(K, X, I, depth_site(a)), depth_site(h)) = "+
		"    probe_tap(K, X, I, depth_site(a + h))",
		func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a, h *Expr[Real],
		) {
			sum := arg.Have(
				"The vertical coordinates add and all other coordinates stay zero",
				"(λk:num. depth_site(a, k) + depth_site(h, k)) = depth_site(a + h)",
				Funext(),
				StripQuant(),
				ByArith(plane_sector.DepthSiteDef))
			arg.Show(
				"Translation places the tap at the sum of the two sites",
				Simp(
					Fwd(cone_probe.ProbeTranslateDef),
					Fwd(cone_probe.ProbeTapDef),
					Fwd(cone_translation.ConeTranslateDef),
					Fwd(cone_context.ConePlaceDef),
					Fwd(cone_translation.ConeLabelDef)),
				By(sum))
		}),
})}

// TermTapRiseBound bounds the joint cost of raising supplied taps by a
// common nonnegative depth. The deficit is nonnegative in the limit.
// Each capacity scales with the logarithm of the group order.
var TermTapRiseBound = termTapRiseBoundThm{family.Add(registry.ProofEntry{
	Name: "TermTapRiseBound",
	Key:  "prop_c0e2d672612b0693",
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
			"∀k:num. " +
			"∀X:(num → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀a b:(num → real). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, «taps», k)",
			"fst(I) < snd(I)",
			"&0 ≤ h",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    abelian_group_on(X(j)) ∧ " +
				"    finite(X(j).carrier) ∧ " +
				"    term_group(Z, t(j)) = (λi:D. X(j)) ∧ " +
				"    term_sector(S, t(j)) = I ∧ " +
				"    b(j) - a(j) = h ∧ " +
				"    term_supplied(U, K, ν, p, C, Z, S, l, t(j), λi:D. probe_tap(K(i), X(j), I, depth_site(a(j))))",
		},
		Conclusion: "ultra_below(U, «cost», λi:D. «total»)",
		Abbrev: Abbrev{
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X, I, depth_site(a))"},
			{Name: "raised", Text: "λi:D. probe_tap(K(i), X, I, depth_site(b))"},
			{Name: "floors", Text: "λj:num. λi:D. " +
				"    probe_tap(K(i), term_group(Z, t(j), i), term_sector(S, t(j)), depth_site(a(j)))"},
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), X(j), I, depth_site(b(j)))"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «taps», k)"},
			{Name: "deficit", Text: "term_list_deficit(U, K, ν, p, C, Z, S, l, t, «taps», a, k)"},
			{Name: "rate", Text: "h * sector_width(I, {depth_site(&1)})"},
			{Name: "weights", Text: "λj:num. log(&card(X(j).carrier))"},
			{Name: "total", Text: "«rate» * (Σ_{j<k} «weights»(j))"},
			{Name: "caps", Text: "λi:D. λj:num. probe_capacity(K(i), p(i), «taps»(i, j), depth_site(a(j)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			depthOrder := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀a b h:real.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"abelian_group_on(X)",
					"finite(X.carrier)",
					"fst(I) < snd(I)",
					"&0 ≤ h",
					"b - a = h",
				},
				Conclusion: "probe_limit_below(U, K, p, «floor», «raised»)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					a, b, h *Expr[Real],
					system, abelian, finiteGroup, sector, nonnegative, rise Fact,
				) {
					data := arg.Unfolded(system, probe_limit.ProbeLimitSystemDef)
					pointwise := arg.Have(
						"At each functional index the floor tap lies below the raised tap",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ probe_below(K(i), p(i), «floor»(i), «raised»(i))",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							functional := c.Assume()
							valuation := c.TermAs[Fun[A, Real]]("ν(i)")
							price := c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
							valid := c.Have(
								"The floor tap is admissible since its site lies in the plane",
								"probe_on(K(i), ν(i), X, I, «floor»(i))",
								By(
									functional,
									abelian,
									finiteGroup,
									sector,
									plane_sector.DepthSiteInPlane,
									cone_probe.ProbeTapOn.At(
										K.Apply(i), valuation, price, X, I, c.TermAs[Fun[Nat, Real]]("depth_site(a)"))))
							c.Show(
								"The defect of the floor tap given its upward translate vanishes",
								Simp(Fwd(probe_lattice.ProbeBelowDef)),
								ByArith(
									rise,
									nonnegative,
									functional,
									valid,
									probe_limit.ProbeDepthDistance.At(
										K.Apply(i), valuation, price, X, I, c.TermAs[ConeProbe[A]]("«floor»(i)"), h),
									ProbeDepthTapTranslate.At(K.Apply(i), X, I, a, h)))
						}))
					inside := arg.Have(
						"The comparison set contains every functional index",
						"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ "+
							"{i:D | probe_below(K(i), p(i), «floor»(i), «raised»(i))}",
						BySets(pointwise))
					arg.Show(
						"The comparison on a large set gives the limit order",
						By(
							data,
							inside,
							ultrafilter.UltraOnDef.At(U),
							probe_limit.ProbeLimitBelowPointwise.At(
								U,
								K,
								p,
								arg.TermAs[Fun[D, ConeProbe[A]]]("«floor»"),
								arg.TermAs[Fun[D, ConeProbe[A]]]("«raised»"))))
				})
			return ctx.Theorem(headline,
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
					t *Arrow[Nat, GateTerm[D]],
					k *Expr[Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					a, b *Arrow[Nat, Real],
					h *Expr[Real],
					system, context, list, sector, nonnegative, terms Fact,
				) {
					supplied := arg.Have(
						"Each term supplies its own floor, below the requested reading",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < k"},
							Conclusion: "probe_limit_below(U, K, p, «floors»(j), λi:D. «taps»(i, j)) ∧ " +
								"term_supplied(U, K, ν, p, C, Z, S, l, t(j), «floors»(j))",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							active := c.Assume()
							c.Show(
								"Use the group and sector of this term in the depth comparison",
								By(
									system,
									sector,
									nonnegative,
									active,
									terms.At(j),
									At(depthOrder, U, K, ν, p, X.Apply(j), I, a.Apply(j), b.Apply(j), h)))
						}))
					nonnegativeDeficit := arg.Have(
						"The full list has nonnegative deficit in the limit",
						"ultra_below(U, λi:D. &0, «deficit»)",
						ByArith(
							system,
							context,
							list,
							supplied,
							TermListDeficit.At(
								U, K, ν, p, C, Z, S, l, N, t, arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»"), k, a, k)))
					balance := arg.Have(
						"At each functional index the deficit is the total capacity less the joint cost",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ «deficit»(i) = «total» - «cost»(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							functional := c.Assume()
							capacity := c.Have(
								"Each capacity is the common depth and width factor times its logarithmic weight",
								"∀j:num. j < k ⇒ «caps»(i, j) = «rate» * «weights»(j)",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									active := d.Assume()
									d.Show(
										"Insert the common rise in the depth capacity formula",
										ByArith(
											functional,
											sector,
											active,
											terms.At(j),
											probe_lattice.ProbeDepthCapacity.At(
												K.Apply(i),
												d.TermAs[Fun[A, Real]]("ν(i)"),
												d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
												X.Apply(j),
												I,
												a.Apply(j),
												b.Apply(j))))
								}))
							indices := c.TermAs[Set[Nat]]("{j:num | j < k}")
							c.Show(
								"Factor the common rate out of the sum of capacities",
								Simp(Fwd(TermListDeficitDef)),
								By(
									capacity,
									real_sum.Congruence.At(
										indices,
										c.TermAs[Fun[Nat, Real]]("«caps»(i)"),
										c.TermAs[Fun[Nat, Real]]("λj:num. «rate» * «weights»(j)")),
									real_sum.ScalarLeft.At(c.TermAs[Real]("«rate»"), c.TermAs[Fun[Nat, Real]]("«weights»"), indices)))
						}))
					data := arg.Unfolded(system, probe_limit.ProbeLimitSystemDef)
					arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
					e := arg.FixAs[Real]("e")
					positive := arg.Assume()
					large := arg.Have(
						"On a large set the deficit is greater than the negative tolerance",
						"{i:D | &0 < «deficit»(i) + e} ∈ U",
						By(positive, arg.Simplified(nonnegativeDeficit, Fwd(probe_limit.UltraBelowDef)).At(e)))
					cancel := arg.Have(
						"Moving the cost across preserves the tolerance",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ∧ &0 < «deficit»(i) + e ⇒ «cost»(i) < «total» + e",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							both := c.Assume()
							c.Show(
								"Substitute the deficit at this index",
								ByArith(both, balance.At(i)))
						}))
					within := arg.Have(
						"Intersect the deficit bound with the functional indices",
						"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ {i:D | &0 < «deficit»(i) + e} ⊆ "+
							"{i:D | «cost»(i) < «total» + e}",
						BySets(cancel))
					arg.Show(
						"The cost bound holds on a superset of a large intersection",
						By(data, large, within, ultrafilter.UltraOnDef.At(U)))
				})
		}),
})}
