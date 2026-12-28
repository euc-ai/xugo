package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitChainLast — a nonempty chain gives a shorter chain and
// an admissible reading in the contexts reached by that prefix.
var ProbeLimitChainLast = probeLimitChainLastThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitChainLast",
	Key:  "prop_40c60fa75bd45240",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_chain(U, K, ν, C, P, g, suc(n))",
		},
		Conclusion: "probe_limit_chain(U, K, ν, C, P, g, n) ∧ " +
			"(∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). " +
			"    probe_limit_on(U, K, ν, Y, J, λi:D. P(i, n)) ∧ " +
			"    probe_limit_argument(U, λi:D. probe_chain(K(i), C(i), P(i), g(i), n), Y, J, λi:D. g(i, n)))",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			C *Arrow[D, ConeContext[A]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			chain Fact,
		) {
			readings := a.Unfolded(chain, ProbeLimitChainDef)
			a.Show(
				"Separate the last reading from its predecessors",
				SplitConj(
					Case(
						"All earlier readings retain their witnesses",
						Simp(Fwd(ProbeLimitChainDef)),
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Show(
								"The earlier index is still in range",
								ByArith(b.Assume(), readings.At(j)))
						})),
					Case(
						"The final reading has a group and a sector",
						ByArith(readings.At(n)))))
		}),
})}

// ProbeLimitChainExtension — each attachment preserves the old variables.
// Compose the extensions on the indices where the last reading is valid.
var ProbeLimitChainExtension = probeLimitChainExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitChainExtension",
	Key:  "prop_cf9088785ba3ef8e",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +

			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_chain(U, K, ν, C, P, g, n)",
		},
		Conclusion: "probe_limit_extension(U, K, ν, C, «prefix», «identity»)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "prefix", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
			{Name: "good", Text: "(«valuations» ∩ " +
				"    {i:D | cone_extension(K(i), ν(i), C(i), E(i), λj:num. j)}) ∩ " +
				"({i:D | probe_on(K(i), ν(i), Y(i), J(i), F(i))} ∩ " +
				"    {i:D | probe_argument(E(i), Y(i), J(i), f(i))})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			compose := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +

					"∀C E:cone_context(A). " +
					"∀Y:group_ops(num). " +
					"∀J:prod(real, real). " +
					"∀F:cone_probe(A). " +
					"∀f:((num → num) → num).",
				Hypotheses: []string{
					"ultrametric_log_abs(K, ν)",
					"cone_extension(K, ν, C, E, λj:num. j)",
					"probe_on(K, ν, Y, J, F)",
					"probe_argument(E, Y, J, f)",
				},
				Conclusion: "cone_extension(K, ν, C, probe_attach(K, E, F, f), λj:num. j)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],

					C, E *Expr[ConeContext[A]],
					Y *Expr[GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					F *Expr[ConeProbe[A]],
					f *Arrow[Fun[Nat, Nat], Nat],
					valuation, previous, onProbe, argument Fact,
				) {
					id := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
					next := a.Have(
						"Attach the new reading without moving any variable of E",
						"cone_extension(K, ν, E, probe_attach(K, E, F, f), λj:num. j)",
						By(
							valuation,
							previous,
							onProbe,
							argument,
							cone_context.ConeExtensionDef.At(K, ν, C, E, id),
							cone_probe.ProbeAttachExtension.At(K, ν, Y, J, E, F, f)))
					a.Show(
						"The composite fixes the variables of C",
						By(
							valuation,
							previous,
							next,
							ultrametric_log_abs.LogAbsField,
							cone_context.ConeExtensionCompose.At(
								K, ν, C, E, a.TermAs[ConeContext[A]]("probe_attach(K, E, F, f)"), id, id)))
				})
			attach := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +

					"∀C E:(D → cone_context(A)). " +
					"∀Y:(D → group_ops(num)). " +
					"∀J:(D → prod(real, real)). " +
					"∀F:(D → cone_probe(A)). " +
					"∀f:(D → (num → num) → num).",
				Hypotheses: []string{
					"ultra_on(U)",
					"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
					"probe_limit_extension(U, K, ν, C, E, «identity»)",
					"probe_limit_on(U, K, ν, Y, J, F)",
					"probe_limit_argument(U, E, Y, J, f)",
				},
				Conclusion: "probe_limit_extension(U, " +
					"    K, " +
					"    ν, " +
					"    C, " +
					"    λi:D. probe_attach(K(i), E(i), F(i), f(i)), " +
					"    «identity»)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],

					C, E *Arrow[D, ConeContext[A]],
					Y *Arrow[D, GroupOps[Nat]],
					J *Arrow[D, Prod[Real, Real]],
					F *Arrow[D, ConeProbe[A]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					ultra, valuations, previous, onProbe, argument Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(ultra, ultrafilter.UltraOnDef),
						"The empty set is not large",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					upward, meet := laws[2], laws[1]
					joint := a.Have(
						"Intersect the indices for the valuation, extension, probe and argument",
						"«good» ∈ U",
						By(
							meet,
							valuations,
							previous,
							onProbe,
							argument,
							probe_limit.ProbeLimitExtensionDef.At(U, K, ν, C, E, a.TermAs[Fun2[D, Nat, Nat]]("«identity»")),
							probe_limit.ProbeLimitOnDef.At(U, K, ν, Y, J, F),
							probe_limit.ProbeLimitArgumentDef.At(U, E, Y, J, f)))
					extends := a.Have(
						"The two extensions compose on this intersection",
						"«good» ⊆ "+
							"{i:D | cone_extension(K(i), ν(i), C(i), probe_attach(K(i), E(i), F(i), f(i)), λj:num. j)}",
						BySets(compose))
					a.Show(
						"The attached contexts extend C in the limit",
						Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
						By(upward, joint, extends))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],

					C *Arrow[D, ConeContext[A]],
					P *Arrow2[D, Nat, ConeProbe[A]],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
				) {
					a.Induct(n)
					a.Base(
						"The empty chain is the identity extension",
						func(b *Argument) {
							data := b.Conjuncts(
								b.Assume(),
								"The limit is taken along an ultrafilter",
								"The valuations hold on a large set",
								"The original contexts",
								"The empty chain")
							laws := b.Conjuncts(
								b.Unfolded(data[0], ultrafilter.UltraOnDef),
								"The empty set is not large",
								"Large sets are closed under intersection",
								"Supersets of large sets are large",
								"The filter decides every set")
							identity := b.Have(
								"Each valid context over a field extends itself",
								"«valuations» ∩ {i:D | cone_context_on(K(i), ν(i), C(i))} ⊆ "+
									"{i:D | cone_extension(K(i), ν(i), C(i), C(i), λj:num. j)}",
								BySets(ultrametric_log_abs.LogAbsField, cone_context.ConeExtensionSelf))
							b.Show(
								"Both requirements hold on a large set",
								Simp(Fwd(ProbeChainDef), Fwd(probe_limit.ProbeLimitExtensionDef)),
								By(laws[2], laws[1], identity, data[1], data[2], probe_limit.ProbeLimitContextDef.At(U, K, ν, C)))
						})
					a.Step(
						"Extend the prefix by its last reading",
						func(b *Argument, ih Fact) {
							data := b.Conjuncts(
								b.Assume(),
								"The limit is taken along an ultrafilter",
								"The valuations hold on a large set",
								"The original contexts",
								"The longer chain")
							parts := b.Conjuncts(
								GroupPremises(data[3], ProbeLimitChainLast.At(U, K, ν, C, P, g, n)),
								"The prefix is a chain",
								"The last reading is admissible")
							Y, J, reading := b.Unpack2As[Fun[D, GroupOps[Nat]], Fun[D, Prod[Real, Real]]](parts[1])
							previous := b.Have(
								"The prefix extends C without renumbering",
								"probe_limit_extension(U, K, ν, C, «prefix», «identity»)",
								By(data[0], data[1], data[2], parts[0], ih))
							b.Show(
								"The final attachment still fixes the original variables",
								Simp(Fwd(ProbeChainDef)),
								By(
									data[0],
									data[1],
									previous,
									reading,
									At(
										attach,
										U,
										K,
										ν,

										C,
										b.TermAs[Fun[D, ConeContext[A]]]("«prefix»"),
										Y,
										J,
										b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. P(i, n)"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, n)"))))
						})
				})
		}),
})}

// ProbeLimitCarryPrefix composes a restriction to the original coordinates
// with any later pullback whose domain includes that prefix.
var ProbeLimitCarryPrefix = probeLimitCarryPrefixThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitCarryPrefix",
	Key:  "prop_3d8ff1cf8226411a",
	Build: family.Theorem(Statement{
		Binders: "∀C E:(D → cone_context(A)). ∀u:(D → num → num). ∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"∀i:D. C(i).arity ≤ E(i).arity",
		},
		Conclusion: "probe_limit_carry(E, u, probe_limit_carry(C, λi:D. λj:num. j, f)) = " +
			"probe_limit_carry(C, u, f)",
	},
		func(
			a *Argument,
			C, E *Arrow[D, ConeContext[A]],
			u *Arrow2[D, Nat, Nat],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			arity Fact,
		) {
			a.Do(Simp(Fwd(probe_limit.ProbeLimitCarryDef)), Funext())
			i := a.FixAs[D]("i")
			a.FixAs[Fun[Nat, Nat]]("x")
			same := a.Have(
				"Restricting first to E keeps every coordinate needed by C",
				"cone_assignment_pull(C(i).arity, λj:num. j, cone_assignment_pull(E(i).arity, u(i), x)) = "+
					"cone_assignment_pull(C(i).arity, u(i), x)",
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"The inner restriction is inactive below the original arity",
						ByArith(arity.At(i)))
				}))
			a.Show(
				"The original argument sees the same assignment",
				same.Rw(),
				Basic())
		}),
})}

// ProbeLimitEvaluationCut — supply of a reading on the original variables
// descends along a supplied evaluation. Cut its last attachment and repeat.
var ProbeLimitEvaluationCut = probeLimitEvaluationCutThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitEvaluationCut",
	Key:  "prop_41838fa76c68083f",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, «prefix», F, «carried»)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, F, f)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "prefix", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "carried", Text: "probe_limit_carry(C, «identity», f)"},
			{Name: "last probe", Text: "λi:D. P(i, n)"},
			{Name: "last argument", Text: "λi:D. g(i, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		removeIdentity := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀K:(D → field_ops(A)). " +
				"∀ν:(D → A → real). " +
				"∀p:(D → site_tensor(A, num → real) → real). " +
				"∀C:(D → cone_context(A)). " +
				"∀F:(D → cone_probe(A)). " +
				"∀f:(D → (num → num) → num).",
			Hypotheses: []string{
				"probe_limit_supplied(U, K, ν, p, C, F, «carried»)",
			},
			Conclusion: "probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				F *Arrow[D, ConeProbe[A]],
				f *Arrow2[D, Fun[Nat, Nat], Nat],
				supplied Fact,
			) {
				onExtensions := a.Unfolded(supplied, probe_limit.ProbeLimitSuppliedDef)
				a.Do(Simp(Fwd(probe_limit.ProbeLimitSuppliedDef)))
				E := a.FixAs[Fun[D, ConeContext[A]]]("E")
				u := a.FixAs[Fun2[D, Nat, Nat]]("u")
				extension := a.Assume()
				same := a.Have(
					"The pull along u already restricts to the variables of C",
					"probe_limit_carry(C, u, «carried») = probe_limit_carry(C, u, f)",
					By(nat_order.LessEqRefl, At(ProbeLimitCarryPrefix, C, C, u, f)))
				a.Show(
					"The cost vanishes on this extension",
					same.RwRev(),
					By(extension, onExtensions.At(E, u)))
			})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				P *Arrow2[D, Nat, ConeProbe[A]],
				g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				n *Expr[Nat],
				X *Arrow[D, GroupOps[Nat]],
				I *Arrow[D, Prod[Real, Real]],
				F *Arrow[D, ConeProbe[A]],
				f *Arrow2[D, Fun[Nat, Nat], Nat],
			) {
				a.Induct(n)
				a.Base(
					"With no attachments only the identity pull remains",
					Simp(Fwd(ProbeChainDef)),
					Derive(func(b *Argument) {
						b.Show(
							"Remove it under every further extension",
							By(b.Assume(), removeIdentity))
					}))
				a.Step(
					"Cut the last reading and descend to the prefix",
					func(b *Argument, ih Fact) {
						data := b.Conjuncts(
							b.Assume(),
							"The limit system",
							"The original contexts",
							"The supplied evaluation",
							"The probe to be read",
							"Its argument on the original variables",
							"Supply at the endpoint")
						system, context, evaluation := data[0], data[1], data[2]
						onProbe, argument, supplied := data[3], data[4], data[5]
						steps := b.Conjuncts(
							b.Unfolded(evaluation, ProbeLimitEvaluationDef),
							"The chain is admissible",
							"Each reading is supplied when attached")
						parts := b.Conjuncts(
							GroupPremises(steps[0], ProbeLimitChainLast.At(U, K, ν, C, P, g, n)),
							"The earlier steps form a chain",
							"The final reading is admissible")
						Y, J, reading := b.Unpack2As[Fun[D, GroupOps[Nat]], Fun[D, Prod[Real, Real]]](parts[1])
						shorter := b.Have(
							"The prefix is itself a supplied evaluation",
							"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
							Simp(Fwd(ProbeLimitEvaluationDef)),
							SplitConj(
								Case(
									"The prefix is admissible",
									By(parts[0])),
								Case(
									"Every earlier reading is supplied",
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										c.Show(
											"Use the original supply at this index",
											ByArith(c.Assume(), steps[1].At(j)))
									}))))
						filter := b.Have(
							"The system is based on an ultrafilter",
							"ultra_on(U)",
							By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
						laws := b.Unfolded(filter, ultrafilter.UltraOnDef)
						subset := b.Have(
							"Each tensor functional comes with an ultrametric valuation",
							"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
							BySets(tensor_functional.TensorFunctionalValuation))
						valuations := b.Have(
							"The valuations hold on a large set",
							"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
							By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p), laws, subset))
						previous := b.Have(
							"The prefix fixes the variables of C",
							"probe_limit_extension(U, K, ν, C, «prefix», «identity»)",
							By(filter, valuations, context, parts[0], ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
						E := b.TermAs[Fun[D, ConeContext[A]]]("«prefix»")
						id := b.TermAs[Fun2[D, Nat, Nat]]("«identity»")
						admissible := b.Have(
							"The original argument is admissible in the prefix contexts",
							"probe_limit_context(U, K, ν, «prefix») ∧ probe_limit_argument(U, «prefix», X, I, «carried»)",
							By(
								filter,
								previous,
								argument,
								probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, id),
								probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, E, id, X, I, f)))
						same := b.Have(
							"Carrying through the prefix gives the direct pull",
							"probe_limit_carry(«prefix», «identity», «carried») = «carried»",
							By(ProbeChainPrefix, At(ProbeLimitCarryPrefix, C, E, id, f)))
						after := b.Have(
							"Read the endpoint supply as supply after one attachment",
							"probe_limit_supplied(U, "+
								"    K, "+
								"    ν, "+
								"    p, "+
								"    λi:D. probe_attach(K(i), «prefix»(i), P(i, n), g(i, n)), "+
								"    F, "+
								"    probe_limit_carry(«prefix», «identity», «carried»))",
							Derive(func(c *Argument) {
								endpoint := c.Simplified(supplied, Fwd(ProbeChainDef))
								c.Show(
									"The pulled argument is unchanged",
									same.Rw(),
									By(endpoint))
							}))
						last := b.Have(
							"The prefix supplies the last reading",
							"probe_limit_supplied(U, K, ν, p, «prefix», «last probe», «last argument»)",
							ByArith(steps[1].At(n)))
						before := b.Have(
							"Cut the last reading to obtain supply on the prefix",
							"probe_limit_supplied(U, K, ν, p, «prefix», F, «carried»)",
							By(
								system,
								admissible,
								reading,
								onProbe,
								last,
								after,
								probe_limit.ProbeLimitCutRule.At(
									U,
									K,
									ν,
									p,
									Y,
									X,
									J,
									I,
									E,
									b.TermAs[Fun[D, ConeProbe[A]]]("«last probe»"),
									F,
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«last argument»"),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»"))))
						b.Show(
							"Remove the remaining attachments by induction",
							By(system, context, shorter, onProbe, argument, before, ih))
					})
			})
	}),
})}
