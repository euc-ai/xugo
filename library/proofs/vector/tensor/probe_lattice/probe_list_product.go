package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

func probeRestrictionArgument(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀C E:cone_context(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀f:((num → num) → num).",
		Hypotheses: []string{
			"∀x:(num → num). x ∈ cone_assignments(E) ⇒ («old»(x)) ∈ cone_assignments(C)",
			"∀i:num. i < C.arity ⇒ i < E.arity ∧ E.sector(i) = C.sector(i)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(E, X, I, λx:(num → num). f(«old»(x)))",
	},
		func(
			a *Argument,
			C, E *Expr[ConeContext[A]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			assignments, sectors, argument Fact,
		) {
			reads := a.Have(
				"the reading has type I and takes values in X",
				"cone_type(C, I, f) ∧ (∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ X.carrier)",
				By(argument, cone_probe.ProbeArgumentDef))
			typed := a.Have(
				"the reading on the old variables still has type I",
				"cone_type(E, I, λx:(num → num). f(«old»(x)))",
				Simp(Fwd(cone_context.ConeTypeDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					agree := b.Assume()
					same := b.Have(
						"agreement within I passes to the old variables",
						"∀j:num. j < C.arity ∧ sector_within(C.sector(j), I) ⇒ «old»(x, j) = «old»(y, j)",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							within := d.Assume()
							d.Show(
								"the same index in E lies within I",
								Simp(Fwd(cone_context.ConeAssignmentPullDef)),
								By(sectors.At(j), within, agree))
						}))
					b.Show(
						"so the two readings coincide",
						By(assignments.At(x), assignments.At(y), same, agree, reads, cone_context.ConeTypeDef.At(C, I, f)))
				}))
			a.Show(
				"the reading therefore remains an argument",
				By(assignments, reads, typed, cone_probe.ProbeArgumentDef))
		})
}

// Pull a reading back along a context extension that fixes the old variables.
func probePrefixArgument(ctx *Script, restrict *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C E:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"cone_extension(K, ν, C, E, λi:num. i) ∨ E = C",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(E, X, I, λx:(num → num). f(«old»(x)))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, E *Expr[ConeContext[A]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			extension, argument Fact,
		) {
			id := a.TermAs[Fun[Nat, Nat]]("λi:num. i")
			assignments := a.Have(
				"the old part of every assignment belongs to C",
				"∀x:(num → num). x ∈ cone_assignments(E) ⇒ «old»(x) ∈ cone_assignments(C)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inE := b.Assume()
					b.Show(
						"pull back along the extension or the identity",
						By(
							inE,
							extension,
							cone_context.ConeExtensionPull.At(K, ν, C, E, id, x),
							cone_context.ConeAssignmentPullIdentity.At(C, x)))
				}))
			sectors := a.Have(
				"the old variables keep their sectors",
				"∀i:num. i < C.arity ⇒ i < E.arity ∧ E.sector(i) = C.sector(i)",
				By(extension, At(cone_context.ConeExtensionVariables, K, ν, C, E, id)))
			a.Show(
				"the old variables and sectors suffice to read the original argument",
				By(assignments, sectors, argument, At(restrict, C, E, X, I, f)))
		})
}

// ProbeListExtension — each reading extends the context formed by the preceding readings.
// Its argument can still read the original variables because each extension fixes their indices.
var ProbeListExtension = probeListExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeListExtension",
	Key:  "prop_5ca9c6b038c7af4b",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
		},
		Conclusion: "cone_context_on(K, ν, «attached») ∧ " +
			"(cone_extension(K, ν, C, «attached», λi:num. i) ∨ «attached» = C)",
		Abbrev: Abbrev{
			{Name: "attached", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "next", Text: "probe_attach(K, «attached», F(k), λx:(num → num). f(k, «old»(x)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			argumentAlong := probePrefixArgument(ctx, probeRestrictionArgument(ctx))
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				C *Expr[ConeContext[A]],
				F *Arrow[Nat, ConeProbe[A]],
				f *Arrow2[Nat, Fun[Nat, Nat], Nat],
				X *Arrow[Nat, GroupOps[Nat]],
				I *Arrow[Nat, Prod[Real, Real]],
				k *Expr[Nat],
			) {
				a.Induct(k)
				a.Base(
					"no readings leave C unchanged",
					Simp(Fwd(ProbeListAttachDef)),
					Basic())
				a.Step(
					"attach the last reading to the preceding context",
					func(b *Argument, previous Fact) {
						given := b.Assume()
						earlier := b.Have(
							"the first k readings are valid",
							"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
							By(given, nat_order.LessThanSucClause))
						prefix := b.Have(
							"their context contains the original variables",
							"cone_context_on(K, ν, «attached») ∧ "+
								"(cone_extension(K, ν, C, «attached», λi:num. i) ∨ «attached» = C)",
							By(earlier, previous, given))
						last := b.Have(
							"the last reading is valid in C",
							"probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(C, X(k), I(k), f(k))",
							By(given, nat_order.LessThanSucClause))
						E := b.TermAs[ConeContext[A]]("«attached»")
						pulled := b.Have(
							"its argument still reads the original variables",
							"probe_argument(«attached», X(k), I(k), λx:(num → num). f(k, «old»(x)))",
							By(
								prefix,
								last,
								At(argumentAlong, K, ν, C, E, X.Apply(k), I.Apply(k), b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(k)"))))
						next := b.Have(
							"attaching it extends the preceding context",
							"cone_extension(K, ν, «attached», «next», λi:num. i)",
							By(
								given,
								prefix,
								last,
								pulled,
								cone_probe.ProbeAttachExtension.At(
									K,
									ν,
									X.Apply(k),
									I.Apply(k),
									E,
									F.Apply(k),
									b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). f(k, «old»(x))"))))
						id := b.TermAs[Fun[Nat, Nat]]("λi:num. i")
						field := b.Have(
							"the valuation is on a field",
							"field_on(K)",
							By(given, ultrametric_log_abs.LogAbsField))
						whole := b.Have(
							"the composite still fixes the original variables",
							"cone_extension(K, ν, C, «next», λi:num. i)",
							By(
								field,
								prefix,
								next,
								cone_context.ConeExtensionCompose.At(K, ν, C, E, b.TermAs[ConeContext[A]]("«next»"), id, id)))
						b.Show(
							"so the whole list gives an extension of C",
							Simp(Fwd(ProbeListAttachDef)),
							By(whole, cone_context.ConeExtensionContext.Read(whole)))
					})
			})
		}),
})}

func probeProductProjections(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀C D:cone_context(A). ∀x:(num → num). "+
		"    «old»(«both»(x)) = «old»(x) ∧ «right»(«both»(x)) = «part»(x) ∧ «both»(x) = «joined»(x)",
		func(a *Argument, C, D *Expr[ConeContext[A]], x *Arrow[Nat, Nat]) {
			indices := a.Have(
				"cutting to the original variables commutes with splitting into factors",
				"∀i:num. "+
					"    «old»(«both»(x), i) = «old»(x, i) ∧ "+
					"    «right»(«both»(x), i) = «part»(x, i) ∧ "+
					"    «both»(x, i) = «joined»(x, i)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"below the first cut",
						func(d *Argument, first Fact) {
							d.Show(
								"the joined assignment reads C",
								ByArith(first))
						})
					b.Otherwise(
						"from the first cut on",
						func(d *Argument, rest Fact) {
							d.Show(
								"the joined assignment reads D then zero",
								ByArith(rest))
						})
				}))
			a.Show(
				"the assignment identities follow pointwise",
				By(indices))
		})
}

// ProbeListProductRight — attaching readings on the right variables of a product gives the
// product with the readings attached to its right factor. The fields agree and the bodies
// agree on assignments. At each step both constructions append the same seeds and legs, and
// associativity of juxtaposition identifies the bodies.
var ProbeListProductRight = probeListProductRightThm{family.Add(registry.ProofEntry{
	Name: "ProbeListProductRight",
	Key:  "prop_4115207ec198ceb",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(D, X(i), I(i), f(i))",
			"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «right»(x))",
		},
		Conclusion: "«Ek».arity = «Pdk».arity ∧ " +
			"«Ek».alphabet = «Pdk».alphabet ∧ " +
			"«Ek».sector = «Pdk».sector ∧ " +
			"«Ek».legs = «Pdk».legs ∧ " +
			"«Ek».site = «Pdk».site ∧ " +
			"(∀x:(num → num). x ∈ cone_assignments(«Pdk») ⇒ «Ek».body(x) = «Pdk».body(x))",
		Abbrev: Abbrev{
			{Name: "onBoth", Text: "probe_attach(K, E, F, g)"},
			{Name: "onRight", Text: "cone_product(K, C, probe_attach(K, D, F, f))"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},
			{Name: "both", Text: "λx:(num → num). cone_assignment_pull(C.arity + D.arity, λi:num. i, x)"},
			{Name: "part", Text: "λx:(num → num). cone_assignment_pull(D.arity, λi:num. i, «right»(x))"},
			{Name: "joined", Text: "λx:(num → num). λi:num. " +
				"    COND(i < C.arity, «old»(x, i), «part»(x, i - C.arity))"},
			{Name: "port", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«part»(x)), x(C.arity + (D.arity + i - 1)))"},
			{Name: "Dk", Text: "probe_list_attach(K, D, F, f, k)"},
			{Name: "Ek", Text: "probe_list_attach(K, cone_product(K, C, D), F, g, k)"},
			{Name: "Pdk", Text: "cone_product(K, C, «Dk»)"},

			{Name: "readD", Text: "λx:(num → num). f(k, cone_assignment_pull(D.arity, λi:num. i, x))"},
			{Name: "readProduct", Text: "λx:(num → num). " +
				"    g(k, cone_assignment_pull(cone_product(K, C, D).arity, λi:num. i, x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			argumentAlong := probePrefixArgument(ctx, probeRestrictionArgument(ctx))
			shape := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). ∀C D E:cone_context(A). ∀F:cone_probe(A). ∀f g:((num → num) → num).",
				Hypotheses: []string{
					"E.arity = cone_product(K, C, D).arity",
					"E.alphabet = cone_product(K, C, D).alphabet",
					"E.sector = cone_product(K, C, D).sector",
					"E.legs = cone_product(K, C, D).legs",
					"E.site = cone_product(K, C, D).site",
				},
				Conclusion: "«onBoth».arity = «onRight».arity ∧ " +
					"«onBoth».alphabet = «onRight».alphabet ∧ " +
					"«onBoth».sector = «onRight».sector ∧ " +
					"«onBoth».legs = «onRight».legs ∧ " +
					"«onBoth».site = «onRight».site",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					C, D, E *Expr[ConeContext[A]],
					F *Expr[ConeProbe[A]],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					fields Fact,
				) {

					variables := a.Have(
						"a variable belongs to C, D or the new seeds in either grouping",
						"∀i:num. «onBoth».alphabet(i) = «onRight».alphabet(i) ∧ «onBoth».sector(i) = «onRight».sector(i)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < C.arity"))
							b.When(
								"the variables of C",
								func(d *Argument, first Fact) {
									d.Show(
										"both keep the original alphabet and sector",
										Simp(
											Fwd(fields),
											Fwd(cone_probe.ProbeAttachDef),
											Fwd(cone_product.ConeProductDef),
											Fwd(cone_context.ConeArityDef),
											Fwd(cone_context.ConeAlphabetDef),
											Fwd(cone_context.ConeSectorDef),
											Fwd(cone_context.ConeLegsDef),
											Fwd(cone_context.ConeSiteDef)),
										ByArith(first))
								})
							b.Otherwise(
								"the variables after C",
								func(d *Argument, rest Fact) {
									d.Show(
										"both subtract the same initial length",
										Simp(
											Fwd(fields),
											Fwd(cone_probe.ProbeAttachDef),
											Fwd(cone_product.ConeProductDef),
											Fwd(cone_context.ConeArityDef),
											Fwd(cone_context.ConeAlphabetDef),
											Fwd(cone_context.ConeSectorDef),
											Fwd(cone_context.ConeLegsDef),
											Fwd(cone_context.ConeSiteDef)),
										ByArith(rest))
								})
						}))
					sites := a.Have(
						"each leg keeps its site in either grouping",
						"∀j:num. «onBoth».site(j) = «onRight».site(j)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.Cases(b.TermAs[Bool]("j < C.legs"))
							b.When(
								"a leg of C",
								func(d *Argument, first Fact) {
									d.Show(
										"both keep the site of C",
										Simp(
											Fwd(fields),
											Fwd(cone_probe.ProbeAttachDef),
											Fwd(cone_product.ConeProductDef),
											Fwd(cone_context.ConeArityDef),
											Fwd(cone_context.ConeAlphabetDef),
											Fwd(cone_context.ConeSectorDef),
											Fwd(cone_context.ConeLegsDef),
											Fwd(cone_context.ConeSiteDef)),
										ByArith(first))
								})
							b.Otherwise(
								"a leg after C",
								func(d *Argument, rest Fact) {
									d.Show(
										"both locate the leg in D or in the probe",
										Simp(
											Fwd(fields),
											Fwd(cone_probe.ProbeAttachDef),
											Fwd(cone_product.ConeProductDef),
											Fwd(cone_context.ConeArityDef),
											Fwd(cone_context.ConeAlphabetDef),
											Fwd(cone_context.ConeSectorDef),
											Fwd(cone_context.ConeLegsDef),
											Fwd(cone_context.ConeSiteDef)),
										ByArith(rest))
								})
						}))
					counts := a.Have(
						"the total counts add in either grouping",
						"«onBoth».arity = «onRight».arity ∧ «onBoth».legs = «onRight».legs",
						Simp(
							Fwd(fields),
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(cone_product.ConeProductDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeSiteDef)),
						ByArith())
					a.Show(
						"so the fields agree",
						By(sites, variables, counts))
				})
			projections := probeProductProjections(ctx)
			body := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀C D E:cone_context(A). " +
					"∀F:cone_probe(A). " +
					"∀f g:((num → num) → num). " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"field_on(K)",
					"cone_context_on(K, ν, C)",
					"cone_context_on(K, ν, D)",
					"probe_on(K, ν, X, I, F)",
					"probe_argument(D, X, I, f)",
					"E.arity = C.arity + D.arity",
					"E.legs = C.legs + D.legs",
					"∀x:(num → num). " +
						"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ " +
						"    E.body(x) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«right»(x)))",
					"∀x:(num → num). g(x) = f(«right»(x))",
					"x ∈ cone_assignments(«onRight»)",
				},
				Conclusion: "«onBoth».body(x) = «onRight».body(x)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					C, D, E *Expr[ConeContext[A]],
					F *Expr[ConeProbe[A]],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					x *Arrow[Nat, Nat],
					isField, contextC, contextD, probe, argument, arity, legs, productBody, reading, assignment Fact,
				) {

					old := a.TermAs[Fun[Nat, Nat]]("«old»(x)")
					right := a.TermAs[Fun[Nat, Nat]]("«right»(x)")
					part := a.TermAs[Fun[Nat, Nat]]("«part»(x)")
					both := a.TermAs[Fun[Nat, Nat]]("«both»(x)")
					port := a.TermAs[Fun[Nat, Nat]]("«port»(x)")
					split := a.Have(
						"split the assignment into the left and enlarged right factors",
						"«old»(x) ∈ cone_assignments(C) ∧ «right»(x) ∈ cone_assignments(probe_attach(K, D, F, f))",
						Simp(Fwd(cone_context.ConeAssignmentPullDef)),
						By(
							assignment,
							cone_product.ConeProductAssignmentParts.At(
								K, C, a.TermAs[ConeContext[A]]("probe_attach(K, D, F, f)"), x)))
					valid := a.Have(
						"the right factor yields assignments of D and of the probe",
						"«part»(x) ∈ cone_assignments(D) ∧ «port»(x) ∈ cone_assignments(F.context)",
						By(probe, argument, split, cone_probe.ProbeAttachParts.At(K, ν, X, I, D, F, f, right)))
					cuts := At(projections, C, D, x)
					belongs := a.Have(
						"joining the original variables yields an assignment of the original product",
						"«both»(x) ∈ cone_assignments(cone_product(K, C, D))",
						By(split, valid, cuts, cone_product.ConeProductAssignmentJoin.At(K, C, D, old, part)))
					original := a.Have(
						"the original body is the juxtaposition of the two factors",
						"E.body(«both»(x)) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x)))",
						By(belongs, cuts, productBody.At(both)))
					portValue := a.Have(
						"the new reading takes the same value in either grouping",
						"g(«both»(x)) = f(«part»(x))",
						By(reading.At(both), cuts))
					seedAssignment := a.Have(
						"the probe also reads the same seeds",
						"(λi:num. COND(i = 0, f(«part»(x)), x(C.arity + D.arity + i - 1))) = «port»(x)",
						Derive(func(b *Argument) {
							index := b.Have(
								"the port comes first and the remaining coordinates start after both factors",
								"∀i:num. COND(i = 0, f(«part»(x)), x(C.arity + D.arity + i - 1)) = «port»(x, i)",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									d.Cases(d.TermAs[Bool]("i = 0"))
									d.When(
										"the port",
										func(e *Argument, zero Fact) {
											e.Show(
												"it reads f",
												ByArith(zero))
										})
									d.Otherwise(
										"a seed",
										func(e *Argument, positive Fact) {
											e.Show(
												"the two offsets coincide",
												ByArith(positive))
										})
								}))
							b.Show(
								"the assignments agree pointwise",
								By(index))
						}))
					first := a.Have(
						"attaching to E groups C and D first",
						"«onBoth».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs + D.legs, "+
							"    site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«part»(x))), "+
							"    F.context.body(«port»(x)))",
						Simp(
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(cone_context.ConeBodyDef),
							Fwd(arity),
							Fwd(legs),
							Fwd(portValue),
							Fwd(original),
							Fwd(seedAssignment)),
						Basic())
					second := a.Have(
						"attaching to D groups D and the probe first",
						"«onRight».body(x) = "+
							"site_juxtapose(field_ring(K), "+
							"    C.legs, "+
							"    C.body(«old»(x)), "+
							"    site_juxtapose(field_ring(K), D.legs, D.body(«part»(x)), F.context.body(«port»(x))))",
						Simp(
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(cone_context.ConeBodyDef),
							Fwd(cone_product.ConeProductDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeLegsDef),
							Fwd(cone_context.ConeAssignmentPullDef)),
						Basic())
					coefficients := a.Have(
						"each body has coefficients in the field",
						"∀y:(num → num → num). "+
							"    C.body(«old»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    D.body(«part»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    F.context.body(«port»(x)).coeff(y) ∈ K.carrier",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
							b.Show(
								"read the three bodies at their assignments",
								By(
									split,
									valid,
									isField,
									contextC,
									contextD,
									cone_probe.ProbeContextOn.Read(probe),
									cone_context.ConeCoeffInField.At(K, ν, C, old, y),
									cone_context.ConeCoeffInField.At(K, ν, D, part, y),
									cone_context.ConeCoeffInField.At(K, ν, b.TermAs[ConeContext[A]]("F.context"), port, y)))
						}))
					a.Show(
						"associativity identifies the two bodies",
						By(
							coefficients,
							second,
							first,
							isField,
							field.RingOn.At(K),
							field.FieldRingDef.At(K),
							tensor_family.SiteJuxtaposeAssoc.At(a.TermAs[tensor_family.RingOps[A]]("field_ring(K)"),
								a.TermAs[Nat]("C.legs"),
								a.TermAs[Nat]("D.legs"),
								a.TermAs[SiteTensor[A, Nat]]("C.body(«old»(x))"),
								a.TermAs[SiteTensor[A, Nat]]("D.body(«part»(x))"),
								a.TermAs[SiteTensor[A, Nat]]("F.context.body(«port»(x))"))))
				})
			attach := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀C D E:cone_context(A). " +
					"∀F:cone_probe(A). " +
					"∀f g:((num → num) → num).",
				Hypotheses: []string{
					"field_on(K)",
					"cone_context_on(K, ν, C)",
					"cone_context_on(K, ν, D)",
					"probe_on(K, ν, X, I, F)",
					"probe_argument(D, X, I, f)",
					"E.arity = cone_product(K, C, D).arity ∧ " +
						"E.alphabet = cone_product(K, C, D).alphabet ∧ " +
						"E.sector = cone_product(K, C, D).sector ∧ " +
						"E.legs = cone_product(K, C, D).legs ∧ " +
						"E.site = cone_product(K, C, D).site ∧ " +
						"(∀x:(num → num). " +
						"    x ∈ cone_assignments(cone_product(K, C, D)) ⇒ E.body(x) = cone_product(K, C, D).body(x))",
					"∀x:(num → num). g(x) = f(«right»(x))",
				},
				Conclusion: "«onBoth».arity = «onRight».arity ∧ " +
					"«onBoth».alphabet = «onRight».alphabet ∧ " +
					"«onBoth».sector = «onRight».sector ∧ " +
					"«onBoth».legs = «onRight».legs ∧ " +
					"«onBoth».site = «onRight».site ∧ " +
					"(∀x:(num → num). x ∈ cone_assignments(«onRight») ⇒ «onBoth».body(x) = «onRight».body(x))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					C, D, E *Expr[ConeContext[A]],
					F *Expr[ConeProbe[A]],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					isField, contextC, contextD, probe, argument, product, reading Fact,
				) {

					same := a.Have(
						"the same variables and legs are appended",
						"«onBoth».arity = «onRight».arity ∧ "+
							"«onBoth».alphabet = «onRight».alphabet ∧ "+
							"«onBoth».sector = «onRight».sector ∧ "+
							"«onBoth».legs = «onRight».legs ∧ "+
							"«onBoth».site = «onRight».site",
						By(product, At(shape, K, C, D, E, F, f, g)))
					fields := cone_product.ConeProductFields.At(K, C, D)
					original := a.Have(
						"the body of E is the original product body on assignments",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(cone_product(K, C, D))"},
							Conclusion: "E.body(x) = " +
								"site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), D.body(«right»(x)))",
						},
						Simp(Fwd(cone_context.ConeAssignmentPullDef)),
						By(product, fields))
					counts := a.Have(
						"the two counts are sums",
						"E.arity = C.arity + D.arity ∧ E.legs = C.legs + D.legs",
						By(product, fields))
					agree := a.Have(
						"the new bodies agree on assignments",
						"∀x:(num → num). x ∈ cone_assignments(«onRight») ⇒ «onBoth».body(x) = «onRight».body(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							assignment := b.Assume()
							b.Show(
								"both append the probe read on the right",
								By(
									original,
									assignment,
									counts,
									isField,
									contextC,
									contextD,
									probe,
									argument,
									reading,
									At(body, K, ν, X, I, C, D, E, F, f, g, x)))
						}))
					a.Show(
						"the attachment thus preserves agreement with the product",
						By(same, agree))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C, D *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
				) {

					a.Induct(k)
					a.Base(
						"the empty list leaves the product unchanged",
						Simp(Fwd(ProbeListAttachDef)),
						Basic())
					a.Step(
						"append one reading on the right variables",
						func(b *Argument, previous Fact) {
							given := b.Assume()
							prefix := b.Have(
								"the shorter list is valid in D",
								"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(D, X(i), I(i), f(i))",
								By(given, nat_order.LessThanSucClause))
							earlier := b.Have(
								"each earlier argument reads only the right factor",
								"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «right»(x))",
								By(given, nat_order.LessThanSucClause))
							product := b.Have(
								"the preceding attachments give the product with the enlarged right factor",
								"«Ek».arity = «Pdk».arity ∧ "+
									"«Ek».alphabet = «Pdk».alphabet ∧ "+
									"«Ek».sector = «Pdk».sector ∧ "+
									"«Ek».legs = «Pdk».legs ∧ "+
									"«Ek».site = «Pdk».site ∧ "+
									"(∀x:(num → num). x ∈ cone_assignments(«Pdk») ⇒ «Ek».body(x) = «Pdk».body(x))",
								By(earlier, prefix, previous, given))
							enlarged := b.Have(
								"the right factor retains the original variables of D",
								"cone_context_on(K, ν, «Dk») ∧ (cone_extension(K, ν, D, «Dk», λi:num. i) ∨ «Dk» = D)",
								By(prefix, given, At(ProbeListExtension, K, ν, D, F, f, X, I, k)))
							last := b.Have(
								"the last reading also factors through the right projection",
								"∀x:(num → num). g(k, x) = f(k, «right»(x))",
								By(given, nat_order.LessThanSucClause))
							along := b.Have(
								"on the old variables the right projection cuts to the original D",
								"∀x:(num → num). «readProduct»(x) = f(k, «part»(x))",
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Nat]]("x")
									d.Show(
										"project after cutting to the original product",
										Simp(Fwd(last), Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeArityDef)),
										By(At(projections, C, D, x)))
								}))
							valid := b.Have(
								"the last probe and its argument are valid on D",
								"probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(D, X(k), I(k), f(k))",
								By(given, nat_order.LessThanSucClause))
							right := b.TermAs[ConeContext[A]]("«Dk»")
							pulled := b.Have(
								"the last argument pulls back to the enlarged right factor",
								"probe_argument(«Dk», X(k), I(k), «readD»)",
								By(
									enlarged,
									valid,
									At(
										argumentAlong, K, ν, D, right, X.Apply(k), I.Apply(k), b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(k)"))))
							field := b.Have(
								"the valuation is on a field",
								"field_on(K)",
								By(given, ultrametric_log_abs.LogAbsField))
							leftStep := b.Have(
								"extend the full list by the reading on the product",
								"probe_list_attach(K, cone_product(K, C, D), F, g, suc(k)) = "+
									"probe_attach(K, «Ek», F(k), «readProduct»)",
								By(ProbeListAttachDef))
							rightStep := b.Have(
								"extend the right list by the corresponding reading on D",
								"probe_list_attach(K, D, F, f, suc(k)) = probe_attach(K, «Dk», F(k), «readD»)",
								By(ProbeListAttachDef))
							b.Show(
								"the two results agree by the single attachment identity",
								leftStep.Rw(),
								rightStep.Rw(),
								By(
									field,
									along,
									given,
									product,
									enlarged,
									valid,
									pulled,
									At(
										attach,
										K,
										ν,
										X.Apply(k),
										I.Apply(k),
										C,
										right,
										b.TermAs[ConeContext[A]]("«Ek»"),
										F.Apply(k),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«readD»"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«readProduct»"))))
						})
				})
		}),
})}

func probeListSameValue(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C E:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"E.arity = C.arity ∧ " +
				"E.alphabet = C.alphabet ∧ " +
				"E.sector = C.sector ∧ " +
				"E.legs = C.legs ∧ " +
				"E.site = C.site ∧ " +
				"(∀x:(num → num). x ∈ cone_assignments(C) ⇒ E.body(x) = C.body(x))",
		},
		Conclusion: "cone_context_on(K, ν, E) ∧ cone_value(K, p, E) = cone_value(K, p, C)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Expr[ConeContext[A]],
			functional, context, agree Fact,
		) {

			fields := a.Have(
				"all fields other than the body agree",
				"E.arity = C.arity ∧ "+
					"E.alphabet = C.alphabet ∧ "+
					"E.sector = C.sector ∧ "+
					"E.legs = C.legs ∧ "+
					"E.site = C.site",
				By(agree))
			assignments := a.Have(
				"the two contexts have the same assignments",
				"cone_assignments(E) = cone_assignments(C)",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(fields)),
				Basic())
			alphabets := a.Have(
				"the alphabets and sectors of E are those of a valid context",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < E.arity"},
					Conclusion: "finite(E.alphabet(i)) ∧ E.alphabet(i) ≠ ∅ ∧ fst(E.sector(i)) < snd(E.sector(i))",
				},
				By(fields, context, cone_context.ConeAlphabets))
			triangular := a.Have(
				"the identity preserves agreement on every sector and is onto",
				"cone_triangular(C, E, λx:(num → num). x)",
				Simp(Fwd(cone_reindex.ConeTriangularDef), Fwd(assignments), Fwd(fields)),
				Basic(),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					b.Take(x)
					b.Show(
						"each assignment is its own preimage",
						Basic())
				}))
			reads := a.Have(
				"the legs, sites and bodies agree under the identity",
				"cone_reads_along(C, E, λx:(num → num). x)",
				Simp(Fwd(cone_context.ConeReadsAlongDef), Fwd(assignments), Fwd(fields)),
				By(agree))
			a.Show(
				"reindexing by the identity preserves the value",
				By(
					alphabets,
					functional,
					context,
					reads,
					triangular,
					cone_reindex.ConeValueReindex.At(
						K, ν, p, C, E, a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x"))))
		})
}

// ProbeListCostProductRight — an independent factor on the left leaves the cost of readings
// on the right unchanged. Its cone value cancels between the original and attached contexts.
var ProbeListCostProductRight = probeListCostProductRightThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostProductRight",
	Key:  "prop_5254d7c0383f9268",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(D, X(i), I(i), f(i))",
			"∀i:num. i < k ⇒ ∀x:(num → num). g(i, x) = f(i, «right»(x))",
		},
		Conclusion: "probe_list_cost(K, p, cone_product(K, C, D), F, g, k) = " +
			"probe_list_cost(K, p, D, F, f, k)",
		Abbrev: Abbrev{
			{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},
			{Name: "Dk", Text: "probe_list_attach(K, D, F, f, k)"},
			{Name: "Ek", Text: "probe_list_attach(K, cone_product(K, C, D), F, g, k)"},
			{Name: "Pdk", Text: "cone_product(K, C, «Dk»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sameValue := probeListSameValue(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C, D *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
					functional, contextC, contextD, valid, along Fact,
				) {

					valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
					right := a.TermAs[ConeContext[A]]("«Dk»")
					product := a.TermAs[ConeContext[A]]("«Pdk»")
					attached := a.TermAs[ConeContext[A]]("«Ek»")
					agreement := a.Have(
						"attaching the list to the product only enlarges its right factor",
						"«Ek».arity = «Pdk».arity ∧ "+
							"«Ek».alphabet = «Pdk».alphabet ∧ "+
							"«Ek».sector = «Pdk».sector ∧ "+
							"«Ek».legs = «Pdk».legs ∧ "+
							"«Ek».site = «Pdk».site ∧ "+
							"(∀x:(num → num). x ∈ cone_assignments(«Pdk») ⇒ «Ek».body(x) = «Pdk».body(x))",
						By(
							valuation,
							contextC,
							contextD,
							valid,
							along,
							At(ProbeListProductRight, K, ν, C, D, F, f, g, X, I, k)))
					enlarged := a.Have(
						"the enlarged right factor is a context",
						"cone_context_on(K, ν, «Dk»)",
						By(valuation, contextD, valid, At(ProbeListExtension, K, ν, D, F, f, X, I, k)))
					sum := a.Have(
						"the value of its product with C is the sum of the values",
						"cone_context_on(K, ν, «Pdk») ∧ "+
							"cone_value(K, p, «Pdk») = cone_value(K, p, C) + cone_value(K, p, «Dk»)",
						By(functional, contextC, enlarged, cone_product.ConeValueProduct.At(K, ν, p, C, right)))
					value := a.Have(
						"the attached product has this same value",
						"cone_value(K, p, «Ek») = cone_value(K, p, «Pdk»)",
						By(agreement, functional, sum, At(sameValue, K, ν, p, product, attached)))
					original := a.Have(
						"before attachment the two values also add",
						"cone_value(K, p, cone_product(K, C, D)) = cone_value(K, p, C) + cone_value(K, p, D)",
						By(functional, contextC, contextD, cone_product.ConeValueProduct.At(K, ν, p, C, D)))
					a.Show(
						"the contribution of C cancels and the seed values are unchanged",
						Simp(Fwd(ProbeListCostDef)),
						ByArith(original, value, sum))
				})
		}),
})}

func probeListArity(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀K:field_ops(A). "+
		"∀C:cone_context(A). "+
		"∀F:(num → cone_probe(A)). "+
		"∀f:(num → (num → num) → num). "+
		"∀k:num. "+
		"    C.arity ≤ «attached».arity",
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			k *Expr[Nat],
		) {

			a.Induct(k)
			a.Base(
				"the empty list keeps the arity",
				Simp(Fwd(ProbeListAttachDef)),
				ByArith())
			a.Step(
				"each attachment adds the seed variables",
				func(b *Argument, previous Fact) {
					b.Show(
						"the arity can only grow",
						Simp(Fwd(ProbeListAttachDef)),
						ByArith(previous))
				})
		})
}

// ProbeListCostSplit — the cost of a list is the cost of its prefix plus the cost of the
// remaining readings in the extended context, evaluated on the original variables.
var ProbeListCostSplit = probeListCostSplitThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostSplit",
	Key:  "prop_225062119b2b5c1",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀k l:num.",
		Conclusion: "probe_list_cost(K, p, C, F, f, k + l) = " +
			"probe_list_cost(K, p, C, F, f, k) + probe_list_cost(K, p, «attached», «tail», «later», l)",
		Abbrev: Abbrev{
			{Name: "attached", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "tail", Text: "λi:num. F(k + i)"},
			{Name: "later", Text: "λi:num. λx:(num → num). f(k + i, «old»(x))"},
			{Name: "cut", Text: "λx:(num → num). cone_assignment_pull(«attached».arity, λi:num. i, x)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			arity := probeListArity(ctx)
			split := ctx.Lemma("∀K:field_ops(A). "+
				"∀C:cone_context(A). "+
				"∀F:(num → cone_probe(A)). "+
				"∀f:(num → (num → num) → num). "+
				"∀k l:num. "+
				"    probe_list_attach(K, C, F, f, k + l) = probe_list_attach(K, «attached», «tail», «later», l)",
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					C *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					k, l *Expr[Nat],
				) {

					a.Induct(l)
					a.Base(
						"no readings remain",
						Simp(Fwd(nat_arith.AddZero), Fwd(ProbeListAttachDef)),
						Basic())
					a.Step(
						"append the next reading in the second part",
						func(b *Argument, previous Fact) {
							original := b.Have(
								"cutting at the prefix and then at C is the same as cutting at C",
								"∀x:(num → num). «old»(«cut»(x)) = «old»(x)",
								Derive(func(d *Argument) {
									d.FixAs[Fun[Nat, Nat]]("x")
									coords := d.Have(
										"the two cuts agree at each variable",
										"∀i:num. «old»(«cut»(x), i) = «old»(x, i)",
										Simp(Fwd(cone_context.ConeAssignmentPullDef)),
										Derive(func(e *Argument) {
											e.FixAs[Nat]("i")
											e.Cases(e.TermAs[Bool]("i < C.arity"))
											e.When(
												"an original variable",
												func(g *Argument, inside Fact) {
													g.Show(
														"the prefix retains its value",
														ByArith(inside, At(arity, K, C, F, f, k)))
												})
											e.Otherwise(
												"a later variable",
												func(g *Argument, outside Fact) {
													g.Show(
														"both cuts return zero",
														By(outside))
												})
										}))
									d.Show(
										"the restrictions of the assignment coincide",
										By(coords))
								}))
							b.Show(
								"the argument therefore reads the same assignment in both lists",
								Simp(Fwd(nat_arith.AddSuc), Fwd(ProbeListAttachDef), Fwd(original), Fwd(previous)),
								Basic())
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					F *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					k, l *Expr[Nat],
				) {

					a.Show(
						"the intermediate cone value cancels and the seed sum splits at k",
						Simp(Fwd(ProbeListCostDef), Fwd(real_sum.BelowSplit)),
						ByArith(At(split, K, C, F, f, k, l)))
				})
		}),
})}
