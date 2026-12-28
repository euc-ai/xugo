package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProjectionComparison compares the taps on mapped roots with readings
// of a reference list. Realize both lists together. When each map selects the
// corresponding root, the list of pullbacks costs at most the mapped list.
// When all maps select one root, its tap pays for the mapped list.
var TermProjectionComparison = termProjectionComparisonThm{family.Add(registry.ProofEntry{
	Name: "TermProjectionComparison",
	Key:  "prop_d7d4dfa61359c89e",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z₁:(num → D → group_ops(num)). " +
			"∀S₁:(num → prod(real, real)). " +
			"∀l₁:(num → D → (num → num) → num). " +
			"∀N₁:set(num). " +
			"∀t₁:(num → gate_term(D)). " +
			"∀k₁:num. " +
			"∀Z₂:(num → D → group_ops(num)). " +
			"∀S₂:(num → prod(real, real)). " +
			"∀l₂:(num → D → (num → num) → num). " +
			"∀N₂:set(num). " +
			"∀t₂:(num → gate_term(D)). " +
			"∀k₂:num. " +
			"∀I:prod(real, real). " +
			"∀h:real. " +
			"∀X Y:(num → group_ops(num)). " +
			"∀α ψ:(num → num → num). " +
			"∀s:(num → num). " +
			"∀F:(D → num → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"fst(I) < snd(I)",
			"term_list_on(U, K, ν, p, C, Z₁, S₁, l₁, N₁, «mapped», «taps», k₁)",
			"term_list_on(U, K, ν, p, C, Z₂, S₂, l₂, N₂, t₂, F, k₂)",
			"∀m:num. m ∈ N₂ ⇒ probe_limit_supplied(U, K, ν, p, C, «floor»(m), l₂(m))",
			"∀k:num. " +
				"    k < k₂ ⇒ " +
				"    abelian_group_on(X(k)) ∧ " +
				"    finite(X(k).carrier) ∧ " +
				"    term_group(Z₂, t₂(k)) = (λi:D. X(k)) ∧ " +
				"    term_sector(S₂, t₂(k)) = I",
			"∀j:num. " +
				"    j < k₁ ⇒ " +
				"    s(j) < k₂ ∧ " +
				"    abelian_group_on(Y(j)) ∧ " +
				"    finite(Y(j).carrier) ∧ " +
				"    group_homomorphism(«selected»(j), Y(j), α(j)) ∧ " +
				"    (∀E:(D → cone_context(A)). ∀r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
				"        probe_limit_extension(U, K, ν, C, E, «identity») ∧ " +
				"        term_realized(U, K, ν, p, E, Z₁, S₁, «inputs»(l₁), r₁, t₁(j)) ∧ " +
				"        term_realized(U, K, ν, p, E, Z₂, S₂, «inputs»(l₂), r₂, t₂(s(j))) ⇒ " +
				"        probe_limit_argument(U, " +
				"            E, " +
				"            λi:D. «selected»(j), " +
				"            λi:D. I, " +
				"            λi:D. λx:(num → num). ψ(j, r₁(t₁(j), i, x))) ∧ " +
				"        probe_limit_congruent(U, " +
				"            K, " +
				"            ν, " +
				"            p, " +
				"            E, " +
				"            λi:D. «selected»(j), " +
				"            I, " +
				"            λi:D. λx:(num → num). ψ(j, r₁(t₁(j), i, x)), " +
				"            r₂(t₂(s(j))), " +
				"            h))",
		},
		Conclusion: "(k₂ = k₁ ∧ s = (λj:num. j) ∧ F = «pull» ⇒ ultra_below(U, «cost₂», «cost₁»)) ∧ " +
			"(k₂ = 1 ∧ s = (λj:num. 0) ∧ t₂ = (λj:num. t₂(0)) ∧ F = «one» ⇒ ultra_below(U, «cost₁», «cost₂»))",
		Abbrev: Abbrev{
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), Y(j), I, depth_site(h))"},
			{Name: "identity", Text: "λi:D. λx:num. x"},
			{Name: "inputs", Text: "λl:(num → D → (num → num) → num). λm:num. " +
				"    probe_limit_carry(C, «identity», l(m))"},
			{Name: "mapped", Text: "λj:num. term_map(λi:D. λx:num. α(j, ψ(j, x)), λi:D. Y(j), I, t₁(j))"},
			{Name: "floor", Text: "λm:num. λi:D. probe_tap(K(i), Z₂(m, i), S₂(m), depth_site(&0))"},
			{Name: "pull", Text: "λi:D. λj:num. probe_pull(K(i), α(j), X(j), depth_site(&0), «taps»(i, j))"},
			{Name: "one", Text: "λi:D. λj:num. probe_tap(K(i), X(0), I, depth_site(h))"},
			{Name: "endpoint", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λn:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "values", Text: "λi:D. λj:num. r₁(«mapped»(j), i)"},
			{Name: "reference", Text: "λk:num. r₂(t₂(k))"},
			{Name: "selected", Text: "λj:num. X(s(j))"},
			{Name: "projected", Text: "λj:num. λi:D. λx:(num → num). ψ(j, r₁(t₁(j), i, x))"},
			{Name: "chosen", Text: "λj:num. «reference»(s(j))"},
			{Name: "images", Text: "λi:D. λj:num. λx:(num → num). α(j, «chosen»(j, i, x))"},
			{Name: "ordinary", Text: "λG:(D → num → cone_probe(A)). " +
				"λf:(D → num → (num → num) → num). " +
				"λb:num. " +
				"λi:D. " +
				"    probe_list_cost(K(i), p(i), «endpoint»(P, g, n, i), G(i), f(i), b)"},
			{Name: "single", Text: "λi:D. λj:num. «reference»(0, i)"},
			{Name: "cost₁", Text: "term_list_cost(U, K, ν, p, C, Z₁, S₁, l₁, «mapped», «taps», k₁)"},
			{Name: "cost₂", Text: "term_list_cost(U, K, ν, p, C, Z₂, S₂, l₂, t₂, F, k₂)"},
			{Name: "end", Text: "λi:D. «endpoint»(P, g, n, i)"},
			{Name: "mapped cost", Text: "«ordinary»(«taps», «values», k₁)"},
			{Name: "image cost", Text: "«ordinary»(«taps», «images», k₁)"},
			{Name: "single cost", Text: "«ordinary»(«one», «single», 1)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			pullData := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀E:(D → cone_context(A)). " +
					"∀X Y:(num → group_ops(num)). " +
					"∀I:prod(real, real). " +
					"∀h:real. " +
					"∀α:(num → num → num). " +
					"∀v:(num → D → (num → num) → num). " +
					"∀n:num.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"fst(I) < snd(I)",
					"∀j:num. " +
						"    j < n ⇒ " +
						"    abelian_group_on(X(j)) ∧ " +
						"    finite(X(j).carrier) ∧ " +
						"    abelian_group_on(Y(j)) ∧ " +
						"    finite(Y(j).carrier) ∧ " +
						"    group_homomorphism(X(j), Y(j), α(j)) ∧ " +
						"    probe_limit_argument(U, E, λi:D. X(j), λi:D. I, v(j))",
				},
				Conclusion: "{i:D | ∀j:num. j < n ⇒ «data»(i, j)} ∈ U",
				Abbrev: Abbrev{
					{Name: "image", Text: "λi:D. λj:num. λx:(num → num). α(j, v(j, i, x))"},
					{Name: "valid", Text: "λi:D. λj:num. probe_argument(E(i), X(j), I, v(j, i))"},
					{Name: "data", Text: "λi:D. λj:num. " +
						"    abelian_group_on(X(j)) ∧ " +
						"    finite(X(j).carrier) ∧ " +
						"    group_homomorphism(X(j), Y(j), α(j)) ∧ " +
						"    depth_site(&0) ∈ vec_plane ∧ " +
						"    probe_on(K(i), ν(i), Y(j), I, «taps»(i, j)) ∧ " +
						"    «valid»(i, j) ∧ " +
						"    probe_argument(E(i), Y(j), I, «image»(i, j))"},
				},
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					E *Arrow[D, ConeContext[A]],
					X, Y *Arrow[Nat, GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					h *Expr[Real],
					α *Arrow2[Nat, Nat, Nat],
					v *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					system, positive, readings Fact,
				) {
					base := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
					each := a.Have(
						"Every argument is valid on a large set",
						"∀j:num. j < n ⇒ {i:D | «valid»(i, j)} ∈ U",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							active := b.Assume()
							b.Show(
								"Read the validity set of this argument",
								By(
									active,
									readings.At(j),
									probe_limit.ProbeLimitArgumentDef.At(
										U,
										E,
										b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(j)"),
										b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("v(j)"))))
						}))
					together := a.Have(
						"Intersect the validity sets over the finite list",
						"{i:D | ∀j:num. j < n ⇒ «valid»(i, j)} ∈ U",
						BySets(
							base,
							each,
							num_segment.FiniteBelowStrict.At(n),
							ultrafilter.UltraFiniteMeet.At(
								U,
								a.TermAs[Set[Nat]]("{j:num | j < n}"),
								a.TermAs[Fun2[Nat, D, Bool]]("λj:num. {i:D | «valid»(i, j)}"))))
					mapped := a.Have(
						"At each such index the homomorphism gives a valid argument for the target tap",
						"∀i:D. ∀j:num. tensor_functional(K(i), ν(i), p(i)) ∧ j < n ∧ «valid»(i, j) ⇒ «data»(i, j)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							j := b.FixAs[Nat]("j")
							given := b.Assume()
							b.Show(
								"Both depth sites lie in the plane and the homomorphism carries this argument",
								By(
									given,
									positive,
									readings.At(j),
									plane_sector.DepthSiteInPlane,
									cone_probe.ProbeTapOn.At(
										K.Apply(i),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										Y.Apply(j),
										I,
										b.TermAs[Fun[Nat, Real]]("depth_site(h)")),
									probe_lattice.ProbeArgumentHomomorphism.At(
										E.Apply(i),
										X.Apply(j),
										Y.Apply(j),
										I,
										b.TermAs[Fun[Nat, Nat]]("α(j)"),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("v(j, i)"))))
						}))
					inside := a.Have(
						"The tensor functional and all the reference arguments suffice at once",
						"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ {i:D | ∀j:num. j < n ⇒ «valid»(i, j)} ⊆ "+
							"{i:D | ∀j:num. j < n ⇒ «data»(i, j)}",
						BySets(mapped))
					a.Show(
						"The conditions for pulling the taps hold on a large set",
						By(base, together, inside, ultrafilter.UltraOnDef.At(U)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					Z1 *Arrow2[Nat, D, GroupOps[Nat]],
					S1 *Arrow[Nat, Prod[Real, Real]],
					l1 *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					N1 *Expr[Set[Nat]],
					t1 *Arrow[Nat, GateTerm[D]],
					k1 *Expr[Nat],
					Z2 *Arrow2[Nat, D, GroupOps[Nat]],
					S2 *Arrow[Nat, Prod[Real, Real]],
					l2 *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					N2 *Expr[Set[Nat]],
					t2 *Arrow[Nat, GateTerm[D]],
					k2 *Expr[Nat],
					I *Expr[Prod[Real, Real]],
					h *Expr[Real],
					X, Y *Arrow[Nat, GroupOps[Nat]],
					α, ψ *Arrow2[Nat, Nat, Nat],
					s *Arrow[Nat, Nat],
					F *Arrow2[D, Nat, ConeProbe[A]],
					system, context, positive, mappedList, referenceList, leaves, groups, projection Fact,
				) {
					mapped := a.TermAs[Fun[Nat, GateTerm[D]]]("«mapped»")
					taps := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»")
					referenceOn := a.Unfolded(referenceList, TermListOnDef)
					mappedOn := a.Unfolded(mappedList, TermListOnDef)
					type probes = Fun2[D, Nat, ConeProbe[A]]
					type readings = Fun3[D, Nat, Fun[Nat, Nat], Nat]
					type realization = Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]
					P, g, n, _, r2, joint := a.Obtain5As[probes, readings, Nat, realization, realization](
						"Realize the mapped list and the reference list in one evaluation",
						"∃P:(D → num → cone_probe(A)). "+
							"∃g:(D → num → (num → num) → num). "+
							"∃n:num. "+
							"∃r₁ r₂:(gate_term(D) → D → (num → num) → num). "+
							"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ "+
							"    (∀j:num. "+
							"        j < k₁ ⇒ "+
							"        term_realized(U, "+
							"            K, "+
							"            ν, "+
							"            p, "+
							"            «endpoint»(P, g, n), "+
							"            Z₁, "+
							"            S₁, "+
							"            «inputs»(l₁), "+
							"            r₁, "+
							"            «mapped»(j))) ∧ "+
							"    (∀j:num. "+
							"        j < k₂ ⇒ term_realized(U, K, ν, p, «endpoint»(P, g, n), Z₂, S₂, «inputs»(l₂), r₂, t₂(j)))",
						By(
							system,
							context,
							mappedOn,
							referenceOn,
							TermJointEvaluation.At(U, K, ν, p, C, Z1, S1, l1, N1, mapped, k1, Z2, S2, l2, N2, t2, k2)))
					roots := a.Conjuncts(
						joint,
						"The common chain is supplied",
						"Its endpoint realizes every mapped root",
						"It also realizes every reference root")
					evaluation, mappedRoots, references := roots[0], roots[1], roots[2]
					base := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"The indices carry an ultrafilter",
						"A sequence tends to infinity along it",
						"Tensor functionals hold on a large set")
					filter := base[0]
					laws := a.Unfolded(filter, ultrafilter.UltraOnDef)
					inside := a.Have(
						"Tensor functionals carry ultrametric valuations",
						"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
						BySets(tensor_functional.TensorFunctionalValuation))
					valuations := a.Have(
						"The valuations hold on a large set",
						"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
						By(laws, base[2], inside))
					end := a.TermAs[Fun[D, ConeContext[A]]]("«end»")
					identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
					extension := a.Have(
						"The evaluation extends C along the identity",
						"probe_limit_extension(U, K, ν, C, «end», «identity»)",
						By(
							filter,
							valuations,
							context,
							evaluation,
							ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, n),
							ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
					target := a.Have(
						"The endpoint is a limit context",
						"probe_limit_context(U, K, ν, «end»)",
						By(filter, extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, end, identity)))

					carried := a.Have(
						"Every reference input keeps its tap at depth zero",
						"∀m:num. m ∈ N₂ ⇒ probe_limit_supplied(U, K, ν, p, «end», «floor»(m), «inputs»(l₂, m))",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							inN := b.Assume()
							tap := b.TermAs[Fun[D, ConeProbe[A]]]("«floor»(m)")
							input := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l₂(m)")
							b.Show(
								"Carry its supply along the extension",
								By(
									system,
									inN,
									leaves.At(m),
									extension,
									probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, end, identity, tap, input)))
						}))
					inputs := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»(l₂)")
					tapped := a.Have(
						"The reference roots are arguments in I with supplied taps at depth zero",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k < k₂"},
							Conclusion: "probe_limit_argument(U, «end», λi:D. X(k), λi:D. I, «reference»(k)) ∧ " +
								"probe_limit_supplied(U, " +
								"    K, " +
								"    ν, " +
								"    p, " +
								"    «end», " +
								"    λi:D. probe_tap(K(i), X(k), I, depth_site(&0)), " +
								"    «reference»(k))",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							active := b.Assume()
							b.Show(
								"Propagate the input taps through this realization and read its tempered argument",
								By(
									system,
									target,
									active,
									referenceOn,
									references.At(k),
									carried,
									groups.At(k),
									TermRealizationTapped.At(
										U, K, ν, p, end, Z2, S2, inputs, N2, t2.Apply(k), r2, b.TermAs[Real]("&0")),
									ProbeLimitTemperedDef.At(
										U,
										K,
										ν,
										p,
										end,
										b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(k)"),
										I,
										b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«reference»(k)"))))
						}))

					attached := a.Have(
						"Attachment reads the mapped cost at the common endpoint",
						"ultra_equal(U, «mapped cost», «cost₁»)",
						By(
							system,
							context,
							mappedList,
							evaluation,
							mappedRoots,
							TermAttachmentRule.At(U, K, ν, p, C, Z1, S1, l1, N1, mapped, taps, k1)))
					subterms := a.Simplified(mappedRoots, Fwd(TermRealizedDef))
					pairs := a.Have(
						"Each projected subterm is congruent to its selected reference and maps to the realized output",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < k₁"},
							Conclusion: "abelian_group_on(«selected»(j)) ∧ " +
								"finite(«selected»(j).carrier) ∧ " +
								"abelian_group_on(Y(j)) ∧ " +
								"finite(Y(j).carrier) ∧ " +
								"group_homomorphism(«selected»(j), Y(j), α(j)) ∧ " +
								"probe_limit_argument(U, «end», λi:D. «selected»(j), λi:D. I, «projected»(j)) ∧ " +
								"probe_limit_argument(U, «end», λi:D. «selected»(j), λi:D. I, «chosen»(j)) ∧ " +
								"probe_limit_congruent(U, " +
								"    K, " +
								"    ν, " +
								"    p, " +
								"    «end», " +
								"    λi:D. «selected»(j), " +
								"    I, " +
								"    «projected»(j), " +
								"    «chosen»(j), " +
								"    h) ∧ " +
								"{i:D | " +
								"    ∀a:(num → num). " +
								"        a ∈ cone_assignments(«end»(i)) ⇒ «values»(i, j, a) = α(j, «projected»(j, i, a))} ∈ " +
								"U",
						},
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							active := b.Assume()
							k := s.Apply(j)
							b.Show(
								"Apply the projection hypothesis to the two realizations on this extension",
								By(
									active,
									projection.At(j),
									groups.At(k),
									extension,
									subterms.At(j),
									references.At(k),
									tapped.At(k)))
						}))
					selected := a.TermAs[Fun[Nat, GroupOps[Nat]]]("«selected»")
					chosen := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«chosen»")
					projected := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«projected»")
					values := a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«values»")
					comparison := a.Conjuncts(
						GroupPremises(system, target, positive, pairs,
							TermProjectedTapCosts.At(U, K, ν, p, end, selected, Y, I, h, α, projected, chosen, values, k1)),
						"The images of the selected references cost at most the mapped taps",
						"A single common reference tap covers the mapped taps")
					data := a.Have(
						"All selected arguments and their images are valid together",
						"{i:D | "+
							"    ∀j:num. "+
							"        j < k₁ ⇒ "+
							"        abelian_group_on(«selected»(j)) ∧ "+
							"        finite(«selected»(j).carrier) ∧ "+
							"        group_homomorphism(«selected»(j), Y(j), α(j)) ∧ "+
							"        depth_site(&0) ∈ vec_plane ∧ "+
							"        probe_on(K(i), ν(i), Y(j), I, «taps»(i, j)) ∧ "+
							"        probe_argument(«end»(i), «selected»(j), I, «chosen»(j, i)) ∧ "+
							"        probe_argument(«end»(i), Y(j), I, «images»(i, j))} ∈ "+
							"U",
						By(system, positive, pairs, At(pullData, U, K, ν, p, end, selected, Y, I, h, α, chosen, k1)))
					cost1 := a.TermAs[Fun[D, Real]]("«cost₁»")
					cost2 := a.TermAs[Fun[D, Real]]("«cost₂»")
					mappedCost := a.TermAs[Fun[D, Real]]("«mapped cost»")
					reverse := probe_limit.UltraEqualSym.At(U, mappedCost, cost1)
					a.Do(SplitConj(
						Case(
							"For matching lists pull each tap back along its homomorphism",
							Derive(func(b *Argument) {
								same := b.Conjuncts(
									b.Assume(),
									"The lists have equal length",
									"Each index selects itself",
									"The reference probes are the pulls")
								lengths, aligned, pull := same[0], same[1], same[2]
								pulled := b.Have(
									"The pulled list charges exactly the images of the reference arguments",
									"ultra_equal(U, «cost₂», «image cost»)",
									Simp(Fwd(pull), Fwd(aligned), Rev(lengths)),
									Derive(func(c *Argument) {
										direct := c.Simplified(data, Fwd(aligned), Rev(lengths))
										list := c.Simplified(referenceList, Fwd(pull))
										c.Show(
											"Use the supplied taps at depth zero to move the maps to the arguments",
											By(
												system,
												context,
												list,
												evaluation,
												references,
												direct,
												tapped,
												TermListPullCost.At(U, K, ν, p, C, end, Z2, S2, l2, N2, t2, k2, P, g, n, r2,
													c.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. X"),
													c.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. Y"),
													c.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. λj:num. I"),
													c.TermAs[Fun3[D, Nat, Nat, Nat]]("λi:D. α"),
													c.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(&0)"), taps)))
									}))
								images := b.TermAs[Fun[D, Real]]("«image cost»")
								b.Show(
									"Transport the bound on the images to the two term lists",
									By(
										filter,
										pulled,
										comparison[0],
										attached,
										probe_limit.UltraEqualBelow.At(U, cost2, images, mappedCost),
										reverse,
										probe_limit.UltraBelowRightOfEqual.At(U, cost2, mappedCost, cost1)))
							})),
						Case(
							"When all indices select the same root its single tap suffices",
							Derive(func(b *Argument) {
								one := b.Conjuncts(
									b.Assume(),
									"The reference list has length one",
									"Every index selects zero",
									"The reference term is repeated",
									"The reference probe is its tap")
								paid := b.Have(
									"The tap of the common root at depth h supplies all mapped readings",
									"ultra_below(U, «mapped cost», «single cost»)",
									Derive(func(c *Argument) {
										active := c.Have(
											"Index zero belongs to the reference list",
											"0 < k₂",
											ByArith(one[0]))
										zero := c.TermAs[Nat]("0")
										c.Show(
											"Use the reference reading at index zero",
											By(
												active,
												one[1],
												groups.At(zero),
												tapped.At(zero),
												comparison[1].At(X.Apply(zero), c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«reference»(0)"))))
									}))
								single := b.Have(
									"Attachment on the reference side reads exactly this one tap",
									"ultra_equal(U, «single cost», «cost₂»)",
									Derive(func(c *Argument) {
										ordinary := c.Have(
											"Evaluate the reference list on the same chain",
											"ultra_equal(U, «ordinary»(F, λi:D. λj:num. «reference»(j, i), k₂), «cost₂»)",
											By(
												system,
												context,
												referenceList,
												evaluation,
												references,
												TermAttachmentRule.At(U, K, ν, p, C, Z2, S2, l2, N2, t2, F, k2)))
										c.Show(
											"The list reads only the repeated root with its tap",
											By(ordinary, one[0], one[3], one[2]))
									}))
								singleCost := b.TermAs[Fun[D, Real]]("«single cost»")
								b.Show(
									"Transport the common tap bound to the two term lists",
									By(
										filter,
										attached,
										paid,
										single,
										reverse,
										probe_limit.UltraEqualBelow.At(U, cost1, mappedCost, singleCost),
										probe_limit.UltraEqualSym.At(U, singleCost, cost2),
										probe_limit.UltraBelowRightOfEqual.At(U, cost1, singleCost, cost2)))
							}))))
				})
		}),
})}
