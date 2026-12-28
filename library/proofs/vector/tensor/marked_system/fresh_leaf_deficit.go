package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshLeafDeficit — tapping an active fresh leaf at nonnegative depth
// spends its full capacity. Split off the last independent letter until
// the tapped coordinate is last, then evaluate the leaf with no gates.
var FreshLeafDeficit = freshLeafDeficitThm{family.Add(registry.ProofEntry{
	Name: "FreshLeafDeficit",
	Key:  "prop_f66f2c42ae81aa2e",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀X:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀j:num. " +
			"∀v:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀a:num. a < m ⇒ abelian_group_on(X(a)) ∧ finite(«Q»(a)) ∧ fst(S(a)) < snd(S(a))",
			"j < m",
			"&0 ≤ v",
		},
		Conclusion: "ultra_below(U, " +
			"    term_list_deficit(U, K, ν, p, «C», «groups», S, «reads», «terms», «taps», λa:num. &0, 1), " +
			"    λi:D. &0)",
		Abbrev: Abbrev{
			{Name: "attached", Text: "λB:cone_context(A). probe_attach(K, B, F, f)"},
			{Name: "Q", Text: "λa:num. X(a).carrier"},
			{Name: "ref", Text: "λk:num. cone_reference(K, «Q», S, k, depth_site(&0))"},
			{Name: "reading", Text: "λx:(num → num). x(j)"},
			{Name: "single", Text: "cone_label(K, X(n).carrier, S(n), 1, λu:num. depth_site(&0))"},
			{Name: "joined", Text: "cone_product(K, «ref»(n), «single»)"},
			{Name: "next", Text: "«ref»(suc(n))"},
			{Name: "tap", Text: "λh:real. probe_tap(K, X(j), S(j), depth_site(h))"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), m, «Q», S)"},
			{Name: "groups", Text: "λa:num. λi:D. X(a)"},
			{Name: "reads", Text: "λa:num. λi:D. λx:(num → num). x(a)"},
			{Name: "terms", Text: "λa:num. term_leaf⟨D:D⟩(j)"},
			{Name: "output", Text: "λi:D. probe_tap(K(i), X(j), S(j), depth_site(v))"},
			{Name: "taps", Text: "λi:D. λa:num. «output»(i)"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, «C», «groups», S, «reads», «terms», «taps», 1)"},
			{Name: "price", Text: "λi:D. probe_cost(K(i), p(i), «C»(i), «output»(i), «reading»)"},
			{Name: "cap", Text: "λi:D. probe_capacity(K(i), p(i), «output»(i), depth_site(&0))"},
			{Name: "carry", Text: "λa:num. probe_limit_carry(«C», λi:D. λb:num. b, «reads»(a))"},
			{Name: "steps", Text: "λi:D. λu:num. «reading»"},
			{Name: "values", Text: "λt:gate_term(D). «reads»(j)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sameCost := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C E:cone_context(A). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀F:cone_probe(A). " +
					"∀f:((num → num) → num).",
				Hypotheses: []string{
					"cone_same_variables(C, E)",
					"E.legs = C.legs",
					"E.site = C.site",
					"∀x:(num → num). x ∈ cone_assignments(C) ⇒ E.body(x) = C.body(x)",
					"probe_on(K, ν, X, I, F)",
					"probe_argument(C, X, I, f)",
				},
				Conclusion: "probe_cost(K, p, E, F, f) = probe_cost(K, p, C, F, f)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Expr[ConeContext[A]],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					F *Expr[ConeProbe[A]],
					f *Arrow[Fun[Nat, Nat], Nat],
					variables, legs, sites, bodies, probe, argument Fact,
				) {
					dimensions := a.Unfolded(variables, cone_context.ConeSameVariablesDef)
					base := a.Have(
						"The original cones have the same value",
						"cone_value(K, p, E) = cone_value(K, p, C)",
						By(bodies, sites, dimensions, cone_value.ConeValueCongruence.At(K, p, C, E)))
					attachedBodies := a.Have(
						"Each attached word uses the same old assignment",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(«attached»(C))"},
							Conclusion: "«attached»(E).body(x) = «attached»(C).body(x)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							word := b.Assume()
							b.Show(
								"The pullback is an assignment of the original cone",
								Simp(Fwd(cone_probe.ProbeAttachDef)),
								By(
									bodies,
									legs,
									word,
									dimensions,
									argument,
									probe,
									cone_probe.ProbeAttachParts.At(K, ν, X, I, C, F, f, x)))
						}))
					attachedSites := a.Have(
						"The new legs follow identical sites",
						"«attached»(E).site = «attached»(C).site",
						Simp(Fwd(cone_probe.ProbeAttachDef)),
						By(sites, legs))
					shared := a.Have(
						"Attaching the same probe preserves the common variables",
						"cone_same_variables(«attached»(C), «attached»(E))",
						By(variables, cone_probe.ProbeAttachSameVariables))
					attachedValue := a.Have(
						"The attached values therefore agree",
						"cone_value(K, p, «attached»(E)) = cone_value(K, p, «attached»(C))",
						By(
							attachedBodies,
							attachedSites,
							a.Unfolded(shared, cone_context.ConeSameVariablesDef),
							cone_value.ConeValueCongruence))
					a.Show(
						"The seed charge is common to both costs",
						Simp(Fwd(cone_probe.ProbeCostDef)),
						By(base, attachedValue))
				})
			prefixCost := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C D:cone_context(A). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀F:cone_probe(A). " +
					"∀j:num.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"cone_context_on(K, ν, D)",
					"cone_context_on(K, ν, cone_product(K, C, D))",
					"probe_on(K, ν, X, I, F)",
					"j < C.arity",
					"probe_argument(C, X, I, «reading»)",
					"probe_argument(cone_product(K, C, D), X, I, «reading»)",
				},
				Conclusion: "probe_cost(K, p, cone_product(K, C, D), F, «reading») = " +
					"probe_cost(K, p, C, F, «reading»)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C, D *Expr[ConeContext[A]],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					F *Expr[ConeProbe[A]],
					j *Expr[Nat],
					functional, left, right, product, probe, early, argument, lifted Fact,
				) {
					pull := a.Have(
						"Pulling back to the prefix keeps coordinate j",
						"∀x:(num → num). x(j) = cone_assignment_pull(C.arity, λv:num. v, x, j)",
						Simp(Fwd(cone_context.ConeAssignmentPullDef)),
						ByArith(early))
					joined := a.TermAs[ConeContext[A]]("cone_product(K, C, D)")
					reading := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«reading»")
					copies := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λu:num. «reading»")
					list := a.Have(
						"The singleton list has the same cost on the product and the prefix",
						"probe_list_cost(K, p, cone_product(K, C, D), λu:num. F, λu:num. «reading», 1) = "+
							"probe_list_cost(K, p, C, λu:num. F, λu:num. «reading», 1)",
						By(
							pull,
							left,
							right,
							functional,
							argument,
							probe,
							probe_lattice.ProbeListCostProductLeft.At(
								K,
								ν,
								p,
								C,
								D,
								joined,
								a.TermAs[Fun[Nat, ConeProbe[A]]]("λu:num. F"),
								copies,
								copies,
								a.TermAs[Fun[Nat, GroupOps[Nat]]]("λu:num. X"),
								a.TermAs[Fun[Nat, Prod[Real, Real]]]("λu:num. I"),
								ctx.Nat(1))))
					a.Show(
						"A singleton list costs its one probe",
						By(
							list,
							left,
							product,
							functional,
							argument,
							lifted,
							probe,
							probe_lattice.ProbeListCostOne.At(K, ν, p, X, I, C, F, reading),
							probe_lattice.ProbeListCostOne.At(K, ν, p, X, I, joined, F, reading)))
				})
			atCapacity := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀X:(num → group_ops(num)). " +
					"∀S:(num → prod(real, real)). " +
					"∀j:num. " +
					"∀F:cone_probe(A). " +
					"∀n:num.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"probe_on(K, ν, X(j), S(j), F)",
					"probe_above_floor(K, p, X(j), S(j), depth_site(&0), F)",
					"depth_site(&0) ∈ vec_plane",
					"∀a:num. a < n ⇒ finite(«Q»(a)) ∧ «Q»(a) ≠ ∅ ∧ fst(S(a)) < snd(S(a))",
					"j < n",
				},
				Conclusion: "probe_cost(K, p, «ref»(n), F, «reading») = probe_capacity(K, p, F, depth_site(&0))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					X *Arrow[Nat, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					j *Expr[Nat],
					F *Expr[ConeProbe[A]],
					n *Expr[Nat],
				) {
					a.Induct(n)
					a.Base(
						"No coordinate is active in the empty word",
						ByArith())
					a.Step(
						"Split the word into its prefix and its final letter",
						func(b *Argument, ih Fact) {
							facts := b.Conjuncts(
								b.Assume(),
								"The prices form a tensor functional",
								"The probe acts on coordinate j",
								"The probe lies above the floor",
								"The origin lies in the plane",
								"All active alphabets are inhabited and finite with proper sectors",
								"The chosen coordinate is active")
							functional, probe, floor, origin, inputs, active :=
								facts[0], facts[1], facts[2], facts[3], facts[4], facts[5]
							variables := b.Have(
								"The product retains all active alphabets and sectors",
								"cone_same_variables(«next», «joined»)",
								Derive(func(c *Argument) {
									slots := c.Have(
										"A slot belongs either to the prefix or to the last letter",
										"∀a:num. a < suc(n) ⇒ COND(a < n, «Q»(a), «Q»(n)) = «Q»(a) ∧ COND(a < n, S(a), S(n)) = S(a)",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("a")
											inRange := d.Assume()
											d.Cases(d.TermAs[Bool]("a < n"))
											d.When(
												"Prefix slots keep their data",
												func(e *Argument, early Fact) {
													e.Show(
														"Read the prefix",
														ByArith(early))
												})
											d.Otherwise(
												"The remaining slot is n",
												func(e *Argument, late Fact) {
													e.Show(
														"Read the last letter",
														ByArith(late, inRange))
												})
										}))
									c.Show(
										"The product has exactly these slots",
										Simp(
											Fwd(cone_context.ConeSameVariablesDef),
											Fwd(cone_product.ConeProductDef),
											Fwd(cone_translation.ConeReferenceDef),
											Fwd(cone_translation.ConeLabelDef)),
										ByArith(slots))
								}))
							sites := b.Have(
								"All legs remain at the origin",
								"«joined».legs = «next».legs ∧ «joined».site = «next».site",
								Simp(
									Fwd(cone_product.ConeProductDef),
									Fwd(cone_translation.ConeReferenceDef),
									Fwd(cone_translation.ConeLabelDef)),
								ByArith())
							valid := b.Have(
								"Each prefix containing j admits the coordinate reading",
								"∀k:num. j < k ⇒ probe_argument(«ref»(k), X(j), S(j), «reading»)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("k")
									inside := c.Assume()
									c.Do(Simp(
										Fwd(cone_probe.ProbeArgumentDef),
										Fwd(cone_context.ConeTypeDef),
										Fwd(cone_context.ConeAssignmentsDef),
										Fwd(cone_translation.ConeReferenceDef)), SplitConj(Case(
										"Agreement in the sector includes coordinate j",
										Derive(func(d *Argument) {
											self := d.Have(
												"The sector contains itself",
												"sector_within(S(j), S(j))",
												Simp(Fwd(plane_sector.SectorWithinDef)),
												ByArith())
											d.Show(
												"Read agreement at j",
												By(inside, self))
										})), Case(
										"A word takes its coordinate in the given alphabet",
										Derive(func(d *Argument) {
											d.FixAs[Fun[Nat, Nat]]("x")
											word := d.Assume()
											d.Show(
												"Project the indexed function",
												ByIndex(inside, word))
										}))))
								}))
							isField := ultrametric_log_abs.LogAbsField.Read(
								tensor_functional.TensorFunctionalValuation.Read(functional))
							Q := b.TermAs[Fun2[Nat, Nat, Bool]]("«Q»")
							zero := b.TermAs[Fun[Nat, Real]]("depth_site(&0)")
							next := b.TermAs[ConeContext[A]]("«next»")
							joined := b.TermAs[ConeContext[A]]("«joined»")
							reading := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«reading»")
							bodies := b.Have(
								"The reference successor reads the product along the identity",
								"∀x:(num → num). x ∈ cone_assignments(«next») ⇒ «joined».body(x) = «next».body(x)",
								By(
									cone_translation.ConeReferenceSuccessor.Read(isField).At(Q, S, zero, n),
									At(
										cone_context.ConeReadsAlongBodies,
										joined,
										next,
										b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x"))))
							successor := b.TermAs[Nat]("suc(n)")
							same := b.Have(
								"The product and the longer word charge the same probe cost",
								"probe_cost(K, p, «joined», F, «reading») = probe_cost(K, p, «next», F, «reading»)",
								By(
									bodies,
									valid.At(successor),
									active,
									variables,
									sites,
									probe,
									At(sameCost, K, ν, p, next, joined, X.Apply(j), S.Apply(j), F, reading)))
							prefix := b.Have(
								"The first n letters satisfy the alphabet hypotheses",
								"∀a:num. a < n ⇒ finite(«Q»(a)) ∧ «Q»(a) ≠ ∅ ∧ fst(S(a)) < snd(S(a))",
								ByArith(inputs))
							base := b.Have(
								"These letters form the prefix context",
								"cone_context_on(K, ν, «ref»(n))",
								By(prefix, origin, functional, cone_translation.ConeReferenceValue.At(K, ν, p, Q, S, zero, n)))
							arity := b.Have(
								"The prefix has n coordinates",
								"«ref»(n).arity = n",
								Simp(Fwd(cone_translation.ConeReferenceDef)),
								ByArith())
							short := b.TermAs[ConeContext[A]]("«ref»(n)")
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"An earlier coordinate is unaffected by the independent last letter",
								func(c *Argument, early Fact) {
									last := c.Have(
										"The final alphabet gives a single label at the origin",
										"cone_context_on(K, ν, «single»)",
										ByArith(
											inputs.At(n),
											origin,
											isField,
											cone_translation.ConeLabelContext.At(
												K,
												ν,
												c.TermAs[Set[Nat]]("«Q»(n)"),
												S.Apply(n),
												ctx.Nat(1),
												c.TermAs[Fun2[Nat, Nat, Real]]("λu:num. depth_site(&0)"))))
									argument := c.Have(
										"The same coordinate is readable on the product",
										"probe_argument(«joined», X(j), S(j), «reading»)",
										By(valid.At(successor), active, variables, cone_probe.ProbeArgumentSameVariables))
									product := c.Have(
										"The two factors form a context",
										"cone_context_on(K, ν, «joined»)",
										By(last, base, functional, cone_product.ConeValueProduct))
									paid := c.Have(
										"The prefix already pays the full capacity",
										"probe_cost(K, p, «ref»(n), F, «reading») = probe_capacity(K, p, F, depth_site(&0))",
										By(prefix, early, origin, ih, functional, probe, floor))
									c.Show(
										"Pass the prefix cost through the product",
										By(
											valid.At(n),
											early,
											arity,
											same,
											paid,
											product,
											last,
											base,
											functional,
											argument,
											probe,
											At(prefixCost, K, ν, p, short, c.TermAs[ConeContext[A]]("«single»"), X.Apply(j), S.Apply(j), F, j)))
								})
							b.Otherwise(
								"The newly adjoined letter pays capacity by freshness",
								func(c *Argument, late Fact) {
									last := c.Have(
										"The selected coordinate is the last one",
										"j = n",
										ByArith(late, active))
									c.Show(
										"Read the new label at the arity of the prefix",
										By(
											last,
											arity,
											same,
											base,
											functional,
											probe,
											floor,
											probe_lattice.ProbeCapacityFresh.At(K, ν, p, X.Apply(j), S.Apply(j), short, F, zero)))
								})
						})
				})
			tapCost := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀X:(num → group_ops(num)). " +
					"∀S:(num → prod(real, real)). " +
					"∀m j:num. " +
					"∀v:real.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"∀a:num. a < m ⇒ abelian_group_on(X(a)) ∧ finite(«Q»(a)) ∧ «Q»(a) ≠ ∅ ∧ fst(S(a)) < snd(S(a))",
					"j < m",
					"&0 ≤ v",
				},
				Conclusion: "probe_cost(K, p, fresh_context(K, m, «Q», S), «tap»(v), «reading») = " +
					"probe_capacity(K, p, «tap»(v), depth_site(&0))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					X *Arrow[Nat, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					m, j *Expr[Nat],
					v *Expr[Real],
					functional, inputs, active, positive Fact,
				) {
					valid := a.Have(
						"Every depth defines a probe at the selected coordinate",
						"∀h:real. probe_on(K, ν, X(j), S(j), «tap»(h))",
						Derive(func(b *Argument) {
							h := b.FixAs[Real]("h")
							b.Show(
								"Depth sites lie in the plane",
								By(
									functional,
									inputs.At(j),
									active,
									plane_sector.DepthSiteInPlane.At(h),
									cone_probe.ProbeTapOn.At(
										K, ν, p, X.Apply(j), S.Apply(j), b.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
						}))
					translated := a.Have(
						"Translation by v carries the origin tap to depth v",
						"probe_translate(«tap»(&0), depth_site(v)) = «tap»(v)",
						Simp(Fwd(term_circuit.ProbeDepthTapTranslate)),
						ByArith())
					zero := a.TermAs[Real]("&0")
					floor := a.Have(
						"Nonnegative translation leaves no defect below the floor",
						"probe_above_floor(K, p, X(j), S(j), depth_site(&0), «tap»(v))",
						Simp(Fwd(probe_lattice.ProbeAboveFloorDef), Fwd(probe_lattice.ProbeBelowDef)),
						By(
							translated,
							positive,
							functional,
							valid.At(zero),
							plane_sector.DepthSiteInPlane.At(zero),
							probe_limit.ProbeDepthDistance.At(
								K, ν, p, X.Apply(j), S.Apply(j), a.TermAs[ConeProbe[A]]("«tap»(&0)"), v)))
					reference := a.Have(
						"The fresh word is the reference word at the origin",
						"fresh_context(K, m, «Q», S) = «ref»(m)",
						Simp(
							Fwd(convolution_window.FreshContextDef),
							Fwd(cone_translation.ConeReferenceDef),
							Fwd(plane_sector.DepthSiteDef)),
						ByArith())
					a.Show(
						"The tap therefore costs its capacity",
						By(
							inputs,
							valid.At(v),
							active,
							reference,
							functional,
							floor,
							plane_sector.DepthSiteInPlane.At(zero),
							At(atCapacity, K, ν, p, X, S, j, a.TermAs[ConeProbe[A]]("«tap»(v)"), m)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					m *Expr[Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					j *Expr[Nat],
					v *Expr[Real],
					system, inputs, active, positive Fact,
				) {
					data := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"The filter is an ultrafilter",
						"Some sequence tends to infinity",
						"The functionals hold on a large set")
					ultra, large := data[0], data[2]
					filter := a.Unfolded(ultra, ultrafilter.UltraOnDef)
					base := a.Have(
						"The fresh context admits the tempered coordinate reading",
						"probe_limit_context(U, K, ν, «C») ∧ "+
							"probe_limit_tempered(U, K, ν, p, «C», «groups»(j), S(j), «reads»(j))",
						By(inputs, active, system, FreshInputTaps.At(U, K, ν, p, m, X, S)))
					empty := a.Have(
						"The leaf needs no evaluation steps",
						"probe_limit_evaluation(U, K, ν, p, «C», «taps», «steps», 0)",
						Simp(Fwd(term_circuit.ProbeLimitEvaluationDef), Fwd(term_circuit.ProbeLimitChainDef)),
						ByArith())
					carried := a.Have(
						"The identity pullback preserves the active coordinate",
						"«carry»(j) = «reads»(j)",
						Simp(
							Fwd(probe_limit.ProbeLimitCarryDef),
							Fwd(cone_context.ConeAssignmentPullDef),
							Fwd(convolution_window.FreshContextDef)),
						ByArith())
					formed := a.Have(
						"The singleton input set forms the leaf",
						"term_formed(U, «groups», S, {j}, term_leaf⟨D:D⟩(j))",
						Simp(Fwd(term_circuit.TermFormedDef)),
						BySets(inputs.At(j), active, large, filter))
					realized := a.Have(
						"The coordinate itself realizes the leaf",
						"term_realized(U, K, ν, p, «C», «groups», S, «carry», «values», term_leaf⟨D:D⟩(j))",
						Simp(Fwd(term_circuit.TermRealizedDef)),
						carried.Rw(),
						BySets(large, filter, base))
					tempered := a.Have(
						"Every required input is tempered",
						"∀a:num. a ∈ {j} ⇒ probe_limit_tempered(U, K, ν, p, «C», «groups»(a), S(a), «reads»(a))",
						BySets(base))
					single := term_circuit.TermSingleTapCost.At(
						U,
						K,
						ν,
						p,
						a.TermAs[Fun[D, ConeContext[A]]]("«C»"),
						a.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«groups»"),
						S,
						a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«reads»"),
						a.TermAs[Set[Nat]]("{j}"),
						a.TermAs[GateTerm[D]]("term_leaf⟨D:D⟩(j)"),
						a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»"),
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«steps»"),
						ctx.Nat(0),
						a.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«values»"),
						v)
					evaluation := a.Simplified(
						GroupPremises(system, base, tempered, formed, empty, realized, single),
						Fwd(term_circuit.ProbeChainDef),
						Fwd(term_circuit.TermGroupDef),
						Fwd(term_circuit.TermSectorDef))
					cost := a.Have(
						"The empty evaluation prices the singleton as its coordinate tap",
						"ultra_equal(U, «cost», «price»)",
						By(tempered, evaluation, base, system, formed, empty, realized))
					letters := a.Have(
						"Each finite abelian alphabet contains its identity",
						"∀a:num. a < m ⇒ abelian_group_on(X(a)) ∧ finite(«Q»(a)) ∧ «Q»(a) ≠ ∅ ∧ fst(S(a)) < snd(S(a))",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("a")
							inside := b.Assume()
							inhabited := b.Have(
								"The identity witnesses nonemptiness",
								"«Q»(a) ≠ ∅",
								Simp(Rev(set_basic.MemberNotEmpty)),
								Witness(b.TermAs[Nat]("X(a).one")),
								By(inside, inputs.At(k), abelian_group.GroupOn.At(X.Apply(k)), group.OneIn.At(X.Apply(k))))
							b.Show(
								"Keep the group and sector data",
								By(inhabited, inside, inputs.At(k)))
						}))
					pointwise := a.Have(
						"Every tensor functional charges full capacity",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ «cap»(i) = «price»(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							functional := b.Assume()
							b.Show(
								"Apply the fresh coordinate formula",
								By(
									letters,
									active,
									positive,
									functional,
									At(
										tapCost,
										K.Apply(i),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										X,
										S,
										m,
										j,
										v)))
						}))
					agree := a.Have(
						"Capacity and tap price agree on the large set of functional indices",
						"{i:D | «cap»(i) = «price»(i)} ∈ U",
						By(large, pointwise, filter, set_basic.SubsetDef))
					t := a.TermAs[Fun[D, Real]]("«cost»")
					r := a.TermAs[Fun[D, Real]]("«price»")
					equal := a.Have(
						"The singleton spends its capacity in the limit",
						"ultra_equal(U, «cap», «cost»)",
						By(
							ultra,
							agree,
							cost,
							probe_limit.UltraEqualSym.At(U, t, r),
							probe_limit.UltraEqualTransfer.At(U, a.TermAs[Fun[D, Real]]("«cap»"), r, t)))
					a.Do(Simp(
						Fwd(term_circuit.TermListDeficitDef),
						Fwd(probe_limit.UltraBelowDef),
						Rev(real_sum.ConstBelow)))
					e := a.FixAs[Real]("e")
					tolerance := a.Assume()
					close := a.Unfolded(equal, probe_limit.UltraEqualDef)
					oneSided := a.Have(
						"Absolute error bounds the deficit",
						"∀i:D. |«cap»(i) - «cost»(i)| < e ⇒ &1 * «cap»(i) - «cost»(i) < &0 + e",
						ByArith())
					a.Show(
						"The deficit is below every positive tolerance on the large error set",
						By(close.At(e), tolerance, oneSided, filter, set_basic.SubsetDef))
				})
		}),
})}
