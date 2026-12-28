package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateMaskCost — the mask on the raw product costs at most the tap on
// the two-leaf gate. Attach a supplied probe to realize the fragment.
// Exchanging the two probes bounds the original mask cost by its cost
// there, where the fragment reads it as the gate tap.
var GateMaskCost = gateMaskCostThm{family.Add(registry.ProofEntry{
	Name: "GateMaskCost",
	Key:  "prop_c0c02ed6d2b4c7e8",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀b:(D → num → num → num). " +
			"∀Y:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀h:real. " +
			"∀M:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. m < 2 ⇒ probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m))",
			"term_formed(U, Z, S, {m:num | m < 2}, «gate»)",
			"probe_limit_tempered(U, K, ν, p, C, Y, «hull», «raw»)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Y(i), «hull», depth_site(&0)), «raw»)",
			"probe_limit_across(U, K, ν, p, Y, «hull», J, depth_site(&0), «tap», M)",
		},
		Conclusion: "ultra_below(U, «mask», «price»)",
		Abbrev: Abbrev{
			{Name: "restricted", Text: "λx:(num → num). f(cone_assignment_pull(C.arity, λj:num. j, x))"},
			{Name: "pair", Text: "λj:num. COND(j = 0, M, P)"},
			{Name: "swap", Text: "λj:num. 1 - j"},
			{Name: "same", Text: "λj:num. f"},
			{Name: "probes", Text: "λi:D. λj:num. P(i)"},
			{Name: "values", Text: "λi:D. λj:num. f(i)"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), C(i), P(i), f(i))"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "before", Text: "λi:D. probe_cost(K(i), p(i), C(i), M(i), f(i))"},
			{Name: "after", Text: "λi:D. " +
				"    probe_cost(K(i), p(i), «attached»(i), M(i), probe_limit_carry(C, «identity», f, i))"},
			{Name: "extra", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), «probes»(i), «values»(i), 1)"},
			{Name: "admissible", Text: "{i:D | " +
				"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
				"    probe_on(K(i), ν(i), X(i), I, P(i)) ∧ " +
				"    probe_argument(C(i), X(i), I, f(i))}"},
			{Name: "hull", Text: "sector_hull(S(0), S(1))"},
			{Name: "raw", Text: "λi:D. λx:(num → num). b(i, l(0, i, x), l(1, i, x))"},
			{Name: "gate", Text: "term_gate(b, Y, J, term_leaf(0), term_leaf(1))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), Y(i), J, depth_site(h))"},
			{Name: "mask", Text: "λi:D. probe_cost(K(i), p(i), C(i), M(i), «raw»(i))"},
			{Name: "price", Text: "term_list_cost(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    λj:num. «gate», " +
				"    λi:D. λj:num. «tap»(i), " +
				"    1)"},
			{Name: "carried", Text: "probe_limit_carry(C, «identity», «raw»)"},
			{Name: "inputs", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "argument", Text: "λi:D. λj:num. «raw»(i)"},

			{Name: "end", Text: "λi:D. probe_attach(K(i), C(i), P(i), «raw»(i))"},
			{Name: "later", Text: "λi:D. probe_cost(K(i), p(i), «end»(i), M(i), «carried»(i))"},
			{Name: "reading", Text: "λi:D. probe_cost(K(i), p(i), «end»(i), «tap»(i), y(i))"},
			{Name: "realization", Text: "λt:gate_term(D). " +
				"    COND(t = term_leaf(0), «inputs»(0), COND(t = term_leaf(1), «inputs»(1), y))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			exchange := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀P M:cone_probe(A). " +
					"∀f:((num → num) → num).",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"probe_on(K, ν, X, I, P)",
					"probe_on(K, ν, X, I, M)",
					"probe_argument(C, X, I, f)",
				},
				Conclusion: "probe_cost(K, p, C, M, f) ≤ " +
					"probe_cost(K, p, C, P, f) + probe_cost(K, p, probe_attach(K, C, P, f), M, «restricted»)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					P, M *Expr[ConeProbe[A]],
					f *Arrow[Fun[Nat, Nat], Nat],
					functional, context, firstProbe, maskProbe, argument Fact,
				) {
					valid := a.Have(
						"Both readings use the same argument in the same group and sector",
						"∀j:num. j < 2 ⇒ probe_on(K, ν, X, I, «pair»(j)) ∧ probe_argument(C, X, I, f)",
						By(argument, maskProbe, firstProbe))
					permutation := a.Have(
						"Reversal exchanges the two positions",
						"(∀i:num. i < 2 ⇒ «swap»(i) < 2) ∧ injective_on({i:num | i < 2}, «swap») ∧ 1 ≤ 2",
						Simp(Fwd(functions.InjectiveOnDef)),
						ByArith())
					order := a.Have(
						"The mask alone costs at most the pair read with P first",
						"probe_list_cost(K, p, C, «pair», «same», 1) ≤ "+
							"probe_list_cost(K, p, C, λj:num. «pair»(«swap»(j)), «same», 2)",
						By(
							valid,
							permutation,
							context,
							functional,
							probe_lattice.ProbeListCostOrder.At(K, ν, p, C,
								a.TermAs[Fun[Nat, ConeProbe[A]]]("«pair»"),
								a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«same»"),
								a.TermAs[Fun[Nat, GroupOps[Nat]]]("λi:num. X"),
								a.TermAs[Fun[Nat, Prod[Real, Real]]]("λi:num. I"),
								ctx.Nat(2), a.TermAs[Fun[Nat, Nat]]("«swap»"), ctx.Nat(1))))
					arity := a.TermAs[Nat]("C.arity")
					twice := a.Have(
						"Restriction to the original coordinates is idempotent",
						"∀x:(num → num). "+
							"    cone_assignment_pull(C.arity, λi:num. i, cone_assignment_pull(C.arity, λi:num. i, x)) = "+
							"    cone_assignment_pull(C.arity, λi:num. i, x)",
						ByArith(At(cone_context.ConeAssignmentPullTwice, arity, arity)))
					first := a.Have(
						"The first attachment already restricts the assignment to C",
						"∀F:cone_probe(A). probe_attach(K, C, F, «restricted») = probe_attach(K, C, F, f)",
						Simp(Fwd(cone_probe.ProbeAttachDef), Fwd(twice)),
						Basic())
					two := a.Have(
						"Expand the pair by two successive attachments",
						"2 = suc(suc(0))",
						ByArith())
					pair := a.Simplified(order, Fwd(two))
					positions := a.Have(
						"The reversed list reads P at zero and M at one",
						"1 = suc(0) ∧ suc(0) - 0 ≠ 0 ∧ suc(0) - suc(0) = 0",
						ByArith())
					costs := a.Simplified(
						pair,
						Fwd(positions),
						Fwd(probe_lattice.ProbeListCostDef),
						Fwd(probe_lattice.ProbeListAttachDef),
						Fwd(real_sum.BelowClauses),
						Fwd(first))
					a.Show(
						"The intermediate cone value cancels in the sum of the two costs",
						Simp(Fwd(cone_probe.ProbeCostDef)),
						ByArith(costs, positions))
				})
			attach := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀X:(D → group_ops(num)). " +
					"∀I:prod(real, real). " +
					"∀P M:(D → cone_probe(A)). " +
					"∀f:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"probe_limit_on(U, K, ν, X, λi:D. I, P)",
					"probe_limit_on(U, K, ν, X, λi:D. I, M)",
					"probe_limit_argument(U, C, X, λi:D. I, f)",
					"probe_limit_supplied(U, K, ν, p, C, P, f)",
				},
				Conclusion: "probe_limit_evaluation(U, K, ν, p, C, «probes», «values», suc(0)) ∧ " +
					"probe_limit_extension(U, K, ν, C, «attached», «identity») ∧ " +
					"ultra_below(U, «before», «after»)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X *Arrow[D, GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					P, M *Arrow[D, ConeProbe[A]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					system, contexts, probe, mask, argument, supplied Fact,
				) {
					start := a.Have(
						"The only reading takes place in the starting context",
						"∀j:num. j < suc(0) ⇒ (λi:D. probe_chain(K(i), C(i), «probes»(i), «values»(i), j)) = C",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							index := d.Assume()
							zero := d.Have(
								"There is only index zero",
								"j = 0",
								ByArith(index))
							d.Show(
								"The empty chain has endpoint C",
								zero.Rw(),
								Simp(Fwd(term_circuit.ProbeChainDef)),
								Basic())
						}))
					evaluation := a.Have(
						"The supplied probe gives a one-step evaluation",
						"probe_limit_evaluation(U, K, ν, p, C, «probes», «values», suc(0))",
						Simp(Fwd(term_circuit.ProbeLimitEvaluationDef), Fwd(term_circuit.ProbeLimitChainDef)),
						By(start, argument, probe, supplied))
					systemData := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
					functionals := a.TermAs[Set[D]]("{i:D | tensor_functional(K(i), ν(i), p(i))}")
					admissible := a.TermAs[Set[D]]("«admissible»")
					valid := a.Have(
						"The context, the first probe and its argument are valid together on a large set",
						"«admissible» ∈ U",
						By(
							systemData,
							a.Unfolded(contexts, probe_limit.ProbeLimitContextDef),
							a.Unfolded(probe, probe_limit.ProbeLimitOnDef),
							a.Unfolded(argument, probe_limit.ProbeLimitArgumentDef),
							ultrafilter.UltraLargeOfThree.At(
								U,
								a.TermAs[Set[D]]("{i:D | cone_context_on(K(i), ν(i), C(i))}"),
								a.TermAs[Set[D]]("{i:D | probe_on(K(i), ν(i), X(i), I, P(i))}"),
								a.TermAs[Set[D]]("{i:D | probe_argument(C(i), X(i), I, f(i))}"),
								admissible)))
					extension := a.Have(
						"The endpoint extends C along the identity wherever "+
							"the price is a functional and the data admissible",
						"probe_limit_extension(U, K, ν, C, «attached», «identity»)",
						Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
						By(
							systemData,
							valid,
							tensor_functional.TensorFunctionalValuation,
							cone_probe.ProbeAttachExtension,
							ultrafilter.UltraLargeOfTwo.At(
								U,
								functionals,
								admissible,
								a.TermAs[Set[D]]("{i:D | cone_extension(K(i), ν(i), C(i), «attached»(i), «identity»(i))}"))))
					bound := a.Have(
						"Exchange the two readings at an index where both are valid",
						Statement{
							Binders: "∀i:D.",
							Hypotheses: []string{
								"tensor_functional(K(i), ν(i), p(i))",
								"cone_context_on(K(i), ν(i), C(i))",
								"probe_on(K(i), ν(i), X(i), I, P(i))",
								"probe_argument(C(i), X(i), I, f(i))",
								"probe_on(K(i), ν(i), X(i), I, M(i))",
							},
							Conclusion: "«before»(i) ≤ «after»(i) + «extra»(i)",
						},
						Derive(func(e *Argument) {
							i := e.FixAs[D]("i")
							data := e.Assume()
							value := e.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)")
							price := e.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
							valuation := e.TermAs[Fun[A, Real]]("ν(i)")
							e.Show(
								"The single reading of P is its singleton list cost",
								Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
								ByArith(
									data,
									At(
										exchange,
										K.Apply(i),
										valuation,
										price,
										C.Apply(i),
										X.Apply(i),
										I,
										P.Apply(i),
										M.Apply(i),
										value),
									probe_lattice.ProbeListCostOne.At(
										K.Apply(i),
										valuation,
										price,
										X.Apply(i),
										I,
										C.Apply(i),
										P.Apply(i),
										value)))
						}))
					large := a.Have(
						"The bound holds along the ultrafilter, where both readings are valid",
						"{i:D | «before»(i) ≤ «after»(i) + «extra»(i)} ∈ U",
						By(
							systemData,
							valid,
							a.Unfolded(mask, probe_limit.ProbeLimitOnDef),
							bound,
							ultrafilter.UltraLargeOfThree.At(
								U,
								functionals,
								admissible,
								a.TermAs[Set[D]]("{i:D | probe_on(K(i), ν(i), X(i), I, M(i))}"),
								a.TermAs[Set[D]]("{i:D | «before»(i) ≤ «after»(i) + «extra»(i)}"))))
					a.Show(
						"The extra cost vanishes since P is supplied",
						By(
							large,
							contexts,
							system,
							argument,
							extension,
							probe,
							supplied,
							evaluation,
							probe_limit.ProbeLimitSuppliedBelow.At(
								U,
								K,
								ν,
								p,
								C,
								a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»"),
								a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«values»"),
								a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. X(i)"),
								a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I"),
								ctx.Nat(1),
								a.TermAs[Fun[D, Real]]("«before»"),
								a.TermAs[Fun[D, Real]]("«after»"))))
				})
			return ctx.Theorem(headline,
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
					b *Expr[Fun3[D, Nat, Nat, Nat]],
					Y *Arrow[D, GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					h *Expr[Real],
					M *Arrow[D, ConeProbe[A]],
					system, contexts, leaves, formed, rawTempered, floor, across Fact,
				) {
					width := a.Have(
						"The sector between the inputs has positive width",
						"fst(J) < snd(J)",
						Derive(func(d *Argument) {
							between := d.Simplified(formed, Fwd(term_circuit.TermFormedDef), Fwd(term_circuit.SectorBetweenDef))
							d.Show(
								"Read the width from the gate formation rule",
								By(between))
						}))
					placement := a.Unfolded(across, probe_limit.ProbeLimitAcrossDef)
					product := a.Unfolded(rawTempered, term_circuit.ProbeLimitTemperedDef)
					hull := a.TermAs[Prod[Real, Real]]("«hull»")
					raw := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«raw»")
					P, y, witness := a.Obtain2As[Fun[D, ConeProbe[A]], Fun2[D, Fun[Nat, Nat], Nat]](
						"Attach a supplied probe to obtain the fragment of the product in J",
						"∃P:(D → cone_probe(A)). ∃y:(D → (num → num) → num). "+
							"    probe_limit_on(U, K, ν, Y, λi:D. «hull», P) ∧ "+
							"    probe_limit_supplied(U, K, ν, p, C, P, «raw») ∧ "+
							"    probe_limit_fragment(U, "+
							"        K, "+
							"        ν, "+
							"        p, "+
							"        λi:D. probe_attach(K(i), C(i), P(i), «raw»(i)), "+
							"        Y, "+
							"        «hull», "+
							"        J, "+
							"        «carried», "+
							"        y)",
						By(
							width,
							placement,
							contexts,
							system,
							rawTempered,
							term_circuit.ProbeLimitFragmentExists.At(U, K, ν, p, C, Y, hull, J, raw)))
					part := a.Conjuncts(
						witness,
						"P reads the product sector",
						"The product supplies P",
						"The fragment is y")
					step := a.Have(
						"Attaching P realizes a single step and can only raise the limiting mask cost",
						"probe_limit_evaluation(U, K, ν, p, C, «probes», «argument», suc(0)) ∧ "+
							"probe_limit_extension(U, K, ν, C, «end», «identity») ∧ "+
							"ultra_below(U, «mask», «later»)",
						By(
							product,
							placement,
							contexts,
							system,
							part[0],
							part[1],
							At(attach, U, K, ν, p, C, Y, hull, P, M, raw)))
					data := a.Conjuncts(
						step,
						"The step is an evaluation",
						"It extends C",
						"It bounds the mask cost")
					bounded := a.Have(
						"The tap at depth h is bounded on both sides by itself",
						"probe_limit_bounded(U, K, ν, p, Y, J, «tap»)",
						Simp(Fwd(term_circuit.ProbeLimitBoundedDef)),
						By(
							width,
							product,
							system,
							term_circuit.ProbeLimitDepthTapOn.At(U, K, ν, p, Y, J, h),
							term_circuit.ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, Y, J, h)))
					filter := a.Have(
						"The index family is an ultrafilter",
						"ultra_on(U)",
						By(system, probe_limit.ProbeLimitSystemDef))
					end := a.TermAs[Fun[D, ConeContext[A]]]("«end»")
					identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
					extended := a.Have(
						"The extended contexts are valid",
						"probe_limit_context(U, K, ν, «end»)",
						By(filter, data[1], probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, end, identity)))
					carried := a.Have(
						"The carried product is still tempered",
						"probe_limit_tempered(U, K, ν, p, «end», Y, «hull», «carried»)",
						By(
							system,
							data[1],
							rawTempered,
							term_circuit.ProbeLimitTemperedCarry.At(U, K, ν, p, C, end, identity, Y, hull, raw)))
					supplied := a.Have(
						"The depth-zero tap remains supplied on the carried product",
						"probe_limit_supplied(U, "+
							"    K, "+
							"    ν, "+
							"    p, "+
							"    «end», "+
							"    λi:D. probe_tap(K(i), Y(i), «hull», depth_site(&0)), "+
							"    «carried»)",
						By(
							system,
							data[1],
							floor,
							probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, end, identity,
								a.TermAs[Fun[D, ConeProbe[A]]]("λi:D. probe_tap(K(i), Y(i), «hull», depth_site(&0))"), raw)))
					read := a.Have(
						"The mask on the carried product reads the tap on its fragment",
						"ultra_equal(U, «later», «reading»)",
						By(
							extended,
							system,
							bounded,
							supplied,
							carried,
							across,
							part[2],
							plane_sector.DepthSiteInPlane.At(a.TermAs[Real]("&0")),
							term_circuit.ProbeLimitFragmentReading.At(U, K, ν, p, end, Y, hull, J,
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»"), y, a.TermAs[Fun[Nat, Real]]("depth_site(&0)"),
								a.TermAs[Fun[D, ConeProbe[A]]]("«tap»"), M)))
					distinct := a.Have(
						"The two leaves and their parent are distinct",
						"term_leaf⟨D:D⟩(0) ≠ term_leaf(1) ∧ term_leaf(0) ≠ «gate» ∧ term_leaf(1) ≠ «gate»",
						Simp(Fwd(term_circuit.GateTermData.Inj), Fwd(term_circuit.GateTermData.Distinct)),
						ByArith())
					values := a.Have(
						"Use the carried inputs at the leaves and the fragment at the gate",
						"«realization»(term_leaf(0)) = «inputs»(0) ∧ "+
							"«realization»(term_leaf(1)) = «inputs»(1) ∧ "+
							"«realization»(«gate») = y",
						By(distinct))
					inputs := a.Have(
						"Each carried leaf remains tempered",
						"∀m:num. m < 2 ⇒ probe_limit_tempered(U, K, ν, p, «end», Z(m), S(m), «inputs»(m))",
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							below := d.Assume()
							d.Show(
								"Carry the original leaf along the extension",
								By(
									leaves.At(m),
									below,
									data[1],
									system,
									term_circuit.ProbeLimitTemperedCarry.At(
										U,
										K,
										ν,
										p,
										C,
										end,
										identity,
										d.TermAs[Fun[D, GroupOps[Nat]]]("Z(m)"),
										S.Apply(m),
										d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)"))))
						}))
					realized := a.Have(
						"These three values realize the gate in the extended contexts",
						"term_realized(U, K, ν, p, «end», Z, S, «inputs», «realization», «gate»)",
						Simp(Fwd(term_circuit.TermRealizedDef), Fwd(term_circuit.TermSectorDef), Fwd(values)),
						Simp(Fwd(distinct)),
						Derive(func(d *Argument) {
							commutes := d.Have(
								"The product of the two carried inputs is the carried product",
								"(λi:D. λx:(num → num). b(i, «inputs»(0, i, x), «inputs»(1, i, x))) = «carried»",
								Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
								Basic())
							d.Do(commutes.Rw())
							indices := d.Have(
								"Both leaf indices are in range",
								"0 < 2 ∧ 1 < 2",
								ByArith())
							d.Show(
								"It remains exactly the fragment supplied by P, the whole index set being large",
								By(
									filter,
									ultrafilter.UltraUniverse.At(U),
									inputs.At(ctx.Nat(0)),
									inputs.At(ctx.Nat(1)),
									indices,
									part[2]))
						}))
					cost := a.Have(
						"The singleton gate price is the tap cost on y",
						"ultra_equal(U, «price», «reading»)",
						Derive(func(d *Argument) {
							single := d.Simplified(
								term_circuit.TermSingleTapCost.At(
									U,
									K,
									ν,
									p,
									C,
									Z,
									S,
									l,
									d.TermAs[Set[Nat]]("{m:num | m < 2}"),
									d.TermAs[GateTerm[D]]("«gate»"),
									d.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»"),
									d.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«argument»"),
									d.TermAs[Nat]("suc(0)"),
									d.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«realization»"),
									h),
								Fwd(term_circuit.ProbeChainDef),
								Fwd(term_circuit.TermGroupDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(distinct))
							d.Show(
								"The output is tempered because it is a fragment",
								By(
									leaves,
									single,
									contexts,
									system,
									formed,
									data[0],
									realized,
									d.Unfolded(part[2], term_circuit.ProbeLimitFragmentDef)))
						}))
					later := a.TermAs[Fun[D, Real]]("«later»")
					reading := a.TermAs[Fun[D, Real]]("«reading»")
					price := a.TermAs[Fun[D, Real]]("«price»")
					a.Show(
						"Replace the extended mask cost by the equal gate price",
						By(
							filter,
							data[2],
							cost,
							read,
							probe_limit.UltraEqualSym.At(U, later, reading),
							probe_limit.UltraEqualTransitive.At(U, price, reading, later),
							probe_limit.UltraBelowRightOfEqual.At(U, a.TermAs[Fun[D, Real]]("«mask»"), later, price)))
				})
		}),
})}
