package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeListTranslateCostConvex — the joint cost of a list of readings is
// convex in their vertical displacements. The sites of the full attachment
// vary affinely with the heights, and so does the sum of seed values.
var ProbeListTranslateCostConvex = probeListTranslateCostConvexThm{family.Add(registry.ProofEntry{
	Name: "ProbeListTranslateCostConvex",
	Key:  "prop_cede5bb00facecea",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num. " +
			"∀y z:(num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"&0 ≤ a",
			"a ≤ &1",
		},
		Conclusion: "«cost»(«mix») ≤ (&1 - a) * «cost»(y) + a * «cost»(z)",
		Abbrev: Abbrev{
			{Name: "base", Text: "λm:num. probe_list_attach(K, C, F, f, m)"},
			{Name: "moved", Text: "λv:(num → real). λi:num. probe_translate(F(i), depth_site(v(i)))"},
			{Name: "attached", Text: "λm:num. λv:(num → real). probe_list_attach(K, C, «moved»(v), f, m)"},
			{Name: "mix", Text: "λi:num. (&1 - a) * y(i) + a * z(i)"},
			{Name: "cost", Text: "λv:(num → real). probe_list_cost(K, p, C, «moved»(v), f, k)"},
			{Name: "seed", Text: "λv:(num → real). λi:num. probe_seed_value(K, p, «moved»(v, i))"},
			{Name: "rate", Text: "λi:num. cone_width(probe_seeds(F(i)), {depth_site(&1)})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			placeList := ctx.Lemma("∀K:field_ops(A). "+
				"∀C:cone_context(A). "+
				"∀F:(num → cone_probe(A)). "+
				"∀f:(num → (num → num) → num). "+
				"∀y z:(num → real). "+
				"∀a:real. "+
				"∀n:num. "+
				"∃S:((num → real) → num → num → real). "+
				"    (∀v:(num → real). «attached»(n, v) = cone_place(«base»(n), S(v))) ∧ "+
				"    (λj:num. λd:num. (&1 - a) * S(y, j, d) + a * S(z, j, d)) = S(«mix»)",
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					C *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					y, z *Arrow[Nat, Real],
					a *Expr[Real],
					n *Expr[Nat],
				) {
					arg.Induct(n)
					arg.Base(
						"the empty list leaves every site of C fixed",
						func(b *Argument) {
							b.Take(b.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]]("λv:(num → real). C.site"))
							b.Show(
								"the placement is constant",
								SplitConj(
									Case(
										"placing C at its own sites recovers C",
										Simp(
											Fwd(ProbeListAttachDef),
											Fwd(cone_context.ConePlaceDef),
											Fwd(cone_context.ConeContextData.Ext),
											Fwd(cone_context.ConeArityDef),
											Fwd(cone_context.ConeAlphabetDef),
											Fwd(cone_context.ConeSectorDef),
											Fwd(cone_context.ConeLegsDef),
											Fwd(cone_context.ConeSiteDef),
											Fwd(cone_context.ConeBodyDef)),
										Basic()),
									Case(
										"each weighted coordinate is the original coordinate",
										Funext(),
										ByArith())))
						})
					arg.Step(
						"extend the placement by the legs of the next probe",
						func(b *Argument, before Fact) {
							_, prefix := b.UnpackAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](before, "S")
							sites := b.Conjuncts(
								prefix,
								"S places the first n readings at every height profile",
								"S takes the mixed profile to the mixed sites")
							b.Take(b.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](
								"λv:(num → real). λj:num. " +
									"    COND(j < «base»(n).legs, " +
									"        S(v, j), " +
									"        λd:num. F(n).context.site(j - «base»(n).legs, d) + depth_site(v(n), d))"))
							b.Show(
								"the new placement still respects the same affine combination",
								SplitConj(
									Case(
										"translation changes only the sites of the appended block",
										Derive(func(c *Argument) {
											c.FixAs[Fun[Nat, Real]]("v")
											c.Show(
												"the records agree after appending the last reading",
												Simp(Fwd(ProbeListAttachDef)),
												Simp(
													Fwd(sites[0]),
													Fwd(cone_probe.ProbeAttachDef),
													Fwd(cone_probe.ProbeTranslateDef),
													Fwd(cone_translation.ConeTranslateDef),
													Fwd(cone_context.ConePlaceDef),
													Fwd(cone_probe.ProbeContextDef),
													Fwd(cone_context.ConeArityDef),
													Fwd(cone_context.ConeAlphabetDef),
													Fwd(cone_context.ConeSectorDef),
													Fwd(cone_context.ConeLegsDef),
													Fwd(cone_context.ConeSiteDef),
													Fwd(cone_context.ConeBodyDef)),
												Refl())
										})),
									Case(
										"check the affine combination at each coordinate of each leg",
										Funext(),
										Derive(func(c *Argument) {
											c.FixAs[Nat]("j")
											c.FixAs[Nat]("d")
											c.Cases(c.TermAs[Bool]("j < «base»(n).legs"))
											c.When(
												"the prefix keeps its placement",
												func(d *Argument, earlier Fact) {
													d.Show(
														"use the affine identity for S",
														By(earlier, sites[1]))
												})
											c.Otherwise(
												"each new site moves by the height at n",
												func(d *Argument, later Fact) {
													d.Show(
														"the vertical shift is the weighted height",
														Unfold(plane_sector.DepthSiteDef),
														ByArith(later))
												})
										}))))
						})
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
					y, z *Arrow[Nat, Real],
					a *Expr[Real],
					functional, context, readings, nonneg, atMostOne Fact,
				) {
					seedSum := arg.Have(
						"the sum of seed values is affine in the heights",
						"(Σ_{i<k} «seed»(«mix», i)) = (&1 - a) * (Σ_{i<k} «seed»(y, i)) + a * (Σ_{i<k} «seed»(z, i))",
						Derive(func(b *Argument) {
							each := b.Have(
								"each seed value is affine in its own height",
								"∀i:num. i < k ⇒ «seed»(«mix», i) = (&1 - a) * «seed»(y, i) + a * «seed»(z, i)",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									inside := c.Assume()
									seeds := c.Have(
										"the seeds of the reading form a context",
										"cone_context_on(K, ν, probe_seeds(F(i)))",
										By(inside, readings.At(i), cone_probe.ProbeSeedsContext))
									affine := c.Have(
										"translation adds the height times the width at unit depth",
										"∀t:real. "+
											"    probe_seed_value(K, p, probe_translate(F(i), depth_site(t))) = "+
											"    probe_seed_value(K, p, F(i)) + t * «rate»(i)",
										Derive(func(d *Argument) {
											t := d.FixAs[Real]("t")
											scaled := d.Have(
												"the vertical displacement scales with its height",
												"(λj:num. t * depth_site(&1)(j)) = depth_site(t)",
												Funext(),
												Unfold(plane_sector.DepthSiteDef),
												ByArith())
											moved := d.Have(
												"translation commutes with taking seeds",
												"probe_seeds(probe_translate(F(i), depth_site(t))) = "+
													"cone_translate(probe_seeds(F(i)), depth_site(t))",
												Simp(
													Fwd(cone_probe.ProbeSeedsDef),
													Fwd(cone_probe.ProbeTranslateDef),
													Fwd(cone_translation.ConeTranslateDef),
													Fwd(cone_context.ConePlaceDef)),
												Refl())
											seedContext := d.TermAs[ConeContext[A]]("probe_seeds(F(i))")
											d.Show(
												"the change in cone value is the width of this displacement",
												ByArith(
													moved,
													scaled,
													plane_sector.DepthSiteInPlane.At(t),
													seeds,
													functional,
													cone_translation.ConeValueTranslation.At(
														K, ν, p, seedContext, d.TermAs[Fun[Nat, Real]]("depth_site(t)")),
													cone_translation.ConeWidthSumScale.At(
														K, ν, seedContext, t, d.TermAs[Fun[Nat, Real]]("depth_site(&1)")),
													cone_probe.ProbeSeedValueDef))
										}))
									c.Show(
										"the constant term and the rate agree at all three heights",
										ByArith(affine.At(y.Apply(i)), affine.At(z.Apply(i)), affine.At(c.TermAs[Real]("«mix»(i)"))))
								}))
							b.Show(
								"bring the weights inside the finite sums and compare summands",
								Simp(Fwd(real_sum.ScalarLeft), Fwd(real_sum.Add), Fwd(num_segment.FiniteBelowStrict)),
								By(each, real_sum.Congruence))
						}))

					attachedConvex := arg.Have(
						"the value with all readings attached is jointly convex",
						"cone_value(K, p, «attached»(k, «mix»)) ≤ "+
							"(&1 - a) * cone_value(K, p, «attached»(k, y)) + a * cone_value(K, p, «attached»(k, z))",
						Derive(func(b *Argument) {
							_, placement := b.UnpackAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](
								At(placeList, K, C, F, f, y, z, a, k), "S")
							sites := b.Conjuncts(
								placement,
								"all translated lists place the same context",
								"the sites at the mixed heights are the mixed sites")
							valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
							inPlane := b.Have(
								"every profile places the legs in the plane",
								"∀v:(num → real). ∀j:num. j < «base»(k).legs ⇒ S(v, j) ∈ vec_plane",
								Derive(func(c *Argument) {
									v := c.FixAs[Fun[Nat, Real]]("v")
									c.FixAs[Nat]("j")
									leg := c.Assume()
									translated := c.Have(
										"each translated probe still reads its original argument",
										"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), «moved»(v, i)) ∧ probe_argument(C, X(i), I(i), f(i))",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											inside := d.Assume()
											d.Show(
												"translation in the plane preserves the group and sector",
												By(inside, readings.At(i), plane_sector.DepthSiteInPlane, cone_probe.ProbeTranslateOn))
										}))
									placed := c.Have(
										"attaching the translated list gives a context",
										"cone_context_on(K, ν, cone_place(«base»(k), S(v)))",
										By(
											sites[0].At(v),
											translated,
											context,
											valuation,
											ProbeListExtension.At(K, ν, C, c.TermAs[Fun[Nat, ConeProbe[A]]]("«moved»(v)"), f, X, I, k)))
									c.Show(
										"read the site of this leg in the placed context",
										By(leg, cone_context.ConeLegsInPlane.Read(placed)))
								}))
							base := b.Have(
								"attaching the original list gives a context",
								"cone_context_on(K, ν, «base»(k))",
								By(readings, context, valuation, ProbeListExtension.At(K, ν, C, F, f, X, I, k)))
							b.Show(
								"apply convexity to both placements of the full attachment",
								Simp(Fwd(sites[0]), Rev(sites[1])),
								By(
									inPlane,
									atMostOne,
									nonneg,
									base,
									functional,
									cone_translation.ConeValueConvex.At(
										K,
										ν,
										p,
										b.TermAs[ConeContext[A]]("«base»(k)"),
										b.TermAs[Fun2[Nat, Nat, Real]]("S(y)"),
										b.TermAs[Fun2[Nat, Nat, Real]]("S(z)"),
										a)))
						}))
					arg.Show(
						"subtract the fixed value of C and the affine sum of seed values",
						Simp(Fwd(ProbeListCostDef)),
						ByArith(seedSum, attachedConvex))
				})
		}),
})}
