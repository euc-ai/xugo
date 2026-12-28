// list_supply.go — finite lists of readings in the limit: finitely many
// readings of a limit system hold together on a large set of indices, the
// joint cost of a list the contexts supply tends to zero, a list supplied
// below another, and the join of a list of probes of the limit as a probe
// of the limit, supplied exactly when the floor tap and each probe are.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitReadingsTogether — on a large set of indices the price is a tensor
// functional, the context is a context and each of finitely many readings is a
// probe on an admissible value of the context. Each reading is a probe on a
// large set and admissible on another, so on their meet; the finitely many
// readings hold together on the meet of their sets (UltraFiniteMeet); and that
// meets the large sets of the functional and of the context.
var ProbeLimitReadingsTogether = probeLimitReadingsTogetherThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitReadingsTogether",
	Key:  "prop_1219bae96418d297",
	Reading: "Finitely many readings of a limit system hold together on a large " +
		"set of indices: there the price is a tensor functional, the context is a " +
		"context, and every reading is a probe on an admissible value of the context.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. F(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. f(i, j))",
		},
		Conclusion: "{i:D | " +
			"    tensor_functional(K(i), ν(i), p(i)) ∧ " +
			"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
			"    (∀j:num. " +
			"        j < n ⇒ " +
			"        probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
			"        probe_argument(C(i), X(i, j), I(i, j), f(i, j)))} ∈ " +
			"U",
		Abbrev: Abbrev{
			{Name: "reading", Text: "λj:num. " +
				"    {i:D | " +
				"        probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j))}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		F *Arrow2[D, Nat, ConeProbe[A]],
		f *Arrow2[D, Nat, Fun[Fun[Nat, Nat], Nat]],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		I *Arrow2[D, Nat, Prod[Real, Real]],
		n *Expr[Nat],
		system, contexts, readings Fact,
	) {
		ultra := a.Have(
			"the indices carry an ultrafilter, and almost every index a tensor functional",
			"ultra_on(U) ∧ {i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			By(system, ProbeLimitSystemDef))
		probes := a.Have(
			"each reading is a probe on an admissible value at almost every index",
			"∀j:num. j < n ⇒ «reading»(j) ∈ U",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				meet := b.Have(
					"the probe and the argument each hold on a large set, and so on their meet",
					"{i:D | probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j))} ∩ "+
						"{i:D | probe_argument(C(i), X(i, j), I(i, j), f(i, j))} ∈ "+
						"U",
					By(ultra, readings.At(j), below, ProbeLimitOnDef, ProbeLimitArgumentDef, ultrafilter.UltraOnDef))
				inside := b.Have(
					"the meet is the set where both hold",
					"{i:D | probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j))} ∩ "+
						"{i:D | probe_argument(C(i), X(i, j), I(i, j), f(i, j))} ⊆ "+
						"«reading»(j)",
					BySets())
				b.Show(
					"which is large with it",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
			}))
		together := a.Have(
			"so the finitely many readings hold together at almost every index",
			"{i:D | ∀j:num. j ∈ {j:num | j < n} ⇒ i ∈ «reading»(j)} ∈ U",
			By(
				probes,
				ultra,
				num_segment.FiniteBelowStrict,
				ultrafilter.UltraFiniteMeet.At(
					U,
					a.TermAs[Set[Nat]]("{j:num | j < n}"),
					a.TermAs[Fun[Nat, Set[D]]]("«reading»"))))
		good := a.Have(
			"and with the functional and the context",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ "+
				"{i:D | ∀j:num. j ∈ {j:num | j < n} ⇒ i ∈ «reading»(j)} ∈ "+
				"U",
			By(ultra, together, contexts, ProbeLimitContextDef, ultrafilter.UltraOnDef))
		within := a.Have(
			"that meet is the set where all of them hold",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ "+
				"{i:D | ∀j:num. j ∈ {j:num | j < n} ⇒ i ∈ «reading»(j)} ⊆ "+
				"{i:D | "+
				"    tensor_functional(K(i), ν(i), p(i)) ∧ "+
				"    cone_context_on(K(i), ν(i), C(i)) ∧ "+
				"    (∀j:num. "+
				"        j < n ⇒ "+
				"        probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ "+
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j)))}",
			BySets())
		a.Show(
			"so that set is large",
			By(ultra, good, within, ultrafilter.UltraOnDef))
	}),
})}

// ProbeLimitListSupplied — contexts that supply in the limit each reading of
// a finite list have the joint cost of the list tending to zero. The joint
// cost of the first n + 1 readings is that of the first n plus the cost of
// the next reading in the contexts with the first n attached; on the large
// set where the functional, the context and the readings hold together
// (ProbeLimitReadingsTogether) those extend the contexts along the identity
// (ProbeListAttachExtension), so the next cost tends to zero by supply, and
// by induction on n so does every joint cost, half the tolerance going to
// each term.
var ProbeLimitListSupplied = probeLimitListSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListSupplied",
	Key:  "prop_fb1a6d7c9a3f9e69",
	Reading: "Finitely many supplies are used together: if contexts supply in the limit each " +
		"reading of a list of k, each a probe of the limit system on a value of the contexts, the joint " +
		"cost of the list tends to zero along the ultrafilter. The number k is the same at every index.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. F(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. f(i, j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. F(i, j), λi:D. f(i, j))",
		},
		Conclusion: "ultra_equal(U, λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), k), λi:D. &0)",
		Abbrev: Abbrev{
			{Name: "together", Text: "{i:D | " +
				"    tensor_functional(K(i), ν(i), p(i)) ∧ " +
				"    cone_context_on(K(i), ν(i), C(i)) ∧ " +
				"    (∀j:num. " +
				"        j < k ⇒ " +
				"        probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
				"        probe_argument(C(i), X(i, j), I(i, j), f(i, j)))}"},
			{Name: "extended", Text: "{i:D | " +
				"    ∀n:num. " +
				"        n ≤ k ⇒ " +
				"        cone_extension(K(i), " +
				"            ν(i), " +
				"            C(i), " +
				"            probe_list_attach(K(i), C(i), F(i), f(i), n), " +
				"            λv:num. v)}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		F *Arrow2[D, Nat, ConeProbe[A]],
		f *Arrow2[D, Nat, Fun[Fun[Nat, Nat], Nat]],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		I *Arrow2[D, Nat, Prod[Real, Real]],
		k *Expr[Nat],
		system, contexts, readings Fact,
	) {
		ultra := a.Have(
			"the indices carry an ultrafilter, and almost every index a tensor functional",
			"ultra_on(U) ∧ {i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			By(system, ProbeLimitSystemDef))
		together := a.Have(
			"almost every index carries the functional, the context and the readings together",
			"«together» ∈ U",
			By(system, contexts, readings, ProbeLimitReadingsTogether.At(U, K, ν, p, C, F, f, X, I, k)))
		extends := a.Have(
			"at such an index every initial part of the list attached extends the context",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"cone_context_on(K(i), ν(i), C(i))",
					"∀j:num. " +
						"    j < k ⇒ " +
						"    probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
						"    probe_argument(C(i), X(i, j), I(i, j), f(i, j))",
				},
				Conclusion: "∀n:num. " +
					"    n ≤ k ⇒ " +
					"    cone_extension(K(i), ν(i), C(i), probe_list_attach(K(i), C(i), F(i), f(i), n), λv:num. v)",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the functional",
					"the context",
					"the readings")
				functional, context, here := facts[0], facts[1], facts[2]
				valuation := b.Have(
					"the valuation of the index is an ultrametric logarithmic absolute value",
					"ultrametric_log_abs(K(i), ν(i))",
					By(tensor_functional.TensorFunctionalValuation.Read(functional)))
				n := b.FixAs[Nat]("n")
				within := b.Assume()
				earlier := b.Have(
					"the readings before n are probes on values of the context",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < n"},
						Conclusion: "probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
							"probe_argument(C(i), X(i, j), I(i, j), f(i, j))",
					},
					ByArith(within, here))
				b.Show(
					"so their attachment extends it",
					By(
						valuation,
						context,
						earlier,
						At(
							probe_lattice.ProbeListAttachExtension,
							b.TermAs[FieldOps[A]]("K(i)"),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[ConeContext[A]]("C(i)"),
							b.TermAs[Fun[Nat, ConeProbe[A]]]("F(i)"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
							b.TermAs[Fun[Nat, GroupOps[Nat]]]("λj:num. X(i, j)"),
							b.TermAs[Fun[Nat, Prod[Real, Real]]]("λj:num. I(i, j)"),
							n)))
			}))
		within := a.Have(
			"the indices that carry them all are among those",
			"«together» ⊆ «extended»",
			BySets(extends))
		extended := a.Have(
			"so almost every index has every initial part extending the context",
			"«extended» ∈ U",
			By(ultra, together, within, ultrafilter.UltraOnDef))
		costs := a.Have(
			"the joint cost of every initial part tends to zero",
			"∀n:num. n ≤ k ⇒ ultra_equal(U, λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), n), λi:D. &0)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"with no reading attached the joint cost is zero at every index",
					func(c *Argument) {
						everywhere := c.Have(
							"the cone value less itself and an empty sum is below every positive tolerance",
							Statement{
								Binders:    "∀e:real.",
								Hypotheses: []string{"&0 < e"},
								Conclusion: "{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ " +
									"{i:D | |cone_value(K(i), p(i), C(i)) - cone_value(K(i), p(i), C(i)) - &0 - &0| < e}",
							},
							Derive(func(d *Argument) {
								d.FixAs[Real]("e")
								positive := d.Assume()
								zero := d.Have(
									"the difference is zero",
									"∀i:D. |cone_value(K(i), p(i), C(i)) - cone_value(K(i), p(i), C(i)) - &0 - &0| < e",
									ByArith(positive))
								d.Show(
									"so its set holds every index",
									BySets(zero))
							}))
						c.Show(
							"so the set of each tolerance holds the large set of the functional",
							Simp(
								Fwd(probe_lattice.ProbeListCostDef),
								Fwd(probe_lattice.ProbeListAttachDef),
								Fwd(real_sum.BelowClauses),
								Fwd(UltraEqualDef)),
							By(everywhere, ultra, ultrafilter.UltraOnDef))
					})
				b.Step(
					"the next reading adds its cost in the part before, which tends to zero",
					func(c *Argument, before Fact) {
						inside := c.Assume()
						split := c.Have(
							"the joint cost of n + 1 readings is that of n plus the next cost",
							"∀i:D. "+
								"    probe_list_cost(K(i), p(i), C(i), F(i), f(i), suc(n)) = "+
								"    probe_list_cost(K(i), p(i), C(i), F(i), f(i), n) + "+
								"    probe_cost(K(i), "+
								"        p(i), "+
								"        probe_list_attach(K(i), C(i), F(i), f(i), n), "+
								"        F(i, n), "+
								"        λx:(num → num). f(i, n, cone_assignment_pull(C(i).arity, λv:num. v, x)))",
							Simp(
								Fwd(probe_lattice.ProbeListCostDef),
								Fwd(probe_lattice.ProbeListAttachDef),
								Fwd(cone_probe.ProbeCostDef),
								Fwd(real_sum.BelowClauses),
								Fwd(cone_context.ConeAssignmentPullDef)),
							ByArith())
						previous := c.Have(
							"the joint cost of n readings tends to zero",
							"ultra_equal(U, λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), n), λi:D. &0)",
							ByArith(inside, before))
						bound := c.Have(
							"n is within the list",
							"n ≤ k",
							ByArith(inside))
						narrowed := c.Have(
							"where every initial part extends the context, the first n readings do",
							"«extended» ⊆ "+
								"{i:D | cone_extension(K(i), ν(i), C(i), probe_list_attach(K(i), C(i), F(i), f(i), n), λv:num. v)}",
							BySets(bound))
						attachments := c.Have(
							"the first n readings attached extend the contexts in the limit",
							"probe_limit_extension(U, "+
								"    K, "+
								"    ν, "+
								"    C, "+
								"    λi:D. probe_list_attach(K(i), C(i), F(i), f(i), n), "+
								"    λi:D. λv:num. v)",
							By(ultra, extended, narrowed, ProbeLimitExtensionDef, ultrafilter.UltraOnDef))
						supplied := c.Have(
							"the next reading is supplied in the limit",
							"probe_limit_supplied(U, K, ν, p, C, λi:D. F(i, n), λi:D. f(i, n))",
							ByArith(readings, inside))
						carried := c.Have(
							"so its cost in the attachments, at the value read at the old part, tends to zero",
							"ultra_equal(U, "+
								"    λi:D. "+
								"        probe_cost(K(i), "+
								"            p(i), "+
								"            probe_list_attach(K(i), C(i), F(i), f(i), n), "+
								"            F(i, n), "+
								"            probe_limit_carry(C, λi:D. λv:num. v, λi:D. f(i, n), i)), "+
								"    λi:D. &0)",
							By(attachments, supplied, ProbeLimitSuppliedDef))
						next := c.Simplified(carried, Fwd(ProbeLimitCarryDef))
						c.Show(
							"half the tolerance to each term",
							Simp(Fwd(UltraEqualDef)),
							Derive(func(d *Argument) {
								d.FixAs[Real]("e")
								positive := d.Assume()
								halves := d.Have(
									"both terms lie within e / 2 of zero on one large set",
									"{i:D | |probe_list_cost(K(i), p(i), C(i), F(i), f(i), n) - &0| < e / &2} ∩ "+
										"{i:D | "+
										"    |probe_cost(K(i), "+
										"            p(i), "+
										"            probe_list_attach(K(i), C(i), F(i), f(i), n), "+
										"            F(i, n), "+
										"            λx:(num → num). f(i, n, cone_assignment_pull(C(i).arity, λv:num. v, x))) - "+
										"        &0| < "+
										"    e / &2} ∈ "+
										"U",
									ByArith(positive, ultra, next, previous, UltraEqualDef, ultrafilter.UltraOnDef))
								triangle := d.Have(
									"there the joint cost of n + 1 readings lies within e of zero",
									Statement{
										Binders: "∀i:D.",
										Hypotheses: []string{
											"|probe_list_cost(K(i), p(i), C(i), F(i), f(i), n) - &0| < e / &2",
											"|probe_cost(K(i), " +
												"        p(i), " +
												"        probe_list_attach(K(i), C(i), F(i), f(i), n), " +
												"        F(i, n), " +
												"        λx:(num → num). f(i, n, cone_assignment_pull(C(i).arity, λv:num. v, x))) - " +
												"    &0| < " +
												"e / &2",
										},
										Conclusion: "|probe_list_cost(K(i), p(i), C(i), F(i), f(i), suc(n)) - &0| < e",
									},
									Derive(func(g *Argument) {
										i := g.FixAs[D]("i")
										near := g.Assume()
										g.Show(
											"by the triangle inequality",
											ByArith(split.At(i), near))
									}))
								inner := d.Have(
									"the meet lies in the set of the tolerance e",
									"{i:D | |probe_list_cost(K(i), p(i), C(i), F(i), f(i), n) - &0| < e / &2} ∩ "+
										"{i:D | "+
										"    |probe_cost(K(i), "+
										"            p(i), "+
										"            probe_list_attach(K(i), C(i), F(i), f(i), n), "+
										"            F(i, n), "+
										"            λx:(num → num). f(i, n, cone_assignment_pull(C(i).arity, λv:num. v, x))) - "+
										"        &0| < "+
										"    e / &2} ⊆ "+
										"{i:D | |probe_list_cost(K(i), p(i), C(i), F(i), f(i), suc(n)) - &0| < e}",
									BySets(triangle))
								d.Show(
									"which is large with them",
									By(ultra, halves, inner, ultrafilter.UltraOnDef))
							}))
					})
			}))
		a.Show(
			"the whole list is an initial part of itself",
			ByArith(costs))
	}),
})}

// ProbeLimitSuppliedBelow — a sequence at most another plus the joint cost of
// a finite list of readings that the contexts supply in the limit is below the
// other along the ultrafilter: the joint cost tends to zero
// (ProbeLimitListSupplied), so for each tolerance it is below the tolerance on
// a large set, which meets the set of the bound inside the set of the
// tolerance.
var ProbeLimitSuppliedBelow = probeLimitSuppliedBelowThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSuppliedBelow",
	Key:  "prop_d54d37aa7479bcea",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀k:num. " +
			"∀s t:(D → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. F(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. f(i, j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. F(i, j), λi:D. f(i, j))",
			"{i:D | s(i) ≤ t(i) + «cost»(i)} ∈ U",
		},
		Conclusion: "ultra_below(U, s, t)",
		Abbrev: Abbrev{
			{Name: "cost", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), k)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		F *Arrow2[D, Nat, ConeProbe[A]],
		f *Arrow2[D, Nat, Fun[Fun[Nat, Nat], Nat]],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		I *Arrow2[D, Nat, Prod[Real, Real]],
		k *Expr[Nat],
		s, t *Arrow[D, Real],
		system, contexts, readings, bound Fact,
	) {
		vanishing := a.Have(
			"the joint cost tends to zero along the ultrafilter of the system",
			"ultra_equal(U, «cost», λi:D. &0) ∧ ultra_on(U)",
			By(system, contexts, readings, ProbeLimitListSupplied, ProbeLimitSystemDef))
		a.Show(
			"below every positive tolerance",
			Simp(Fwd(UltraBelowDef)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("e")
				positive := b.Assume()
				small := b.Have(
					"the cost is within e of zero on a large set, which meets the set of the bound in a large set",
					"{i:D | |«cost»(i) - &0| < e} ∩ {i:D | s(i) ≤ t(i) + «cost»(i)} ∈ U",
					By(positive, bound, vanishing, UltraEqualDef, ultrafilter.UltraOnDef))
				pointwise := b.Have(
					"where the cost is within e of zero, the bound gives a strict one by e",
					"∀i:D. |«cost»(i) - &0| < e ∧ s(i) ≤ t(i) + «cost»(i) ⇒ s(i) < t(i) + e",
					Derive(func(c *Argument) {
						c.FixAs[D]("i")
						c.Show(
							"by the triangle inequality",
							ByArith())
					}))
				inside := b.Have(
					"so the meet lies in the set of the tolerance",
					"{i:D | |«cost»(i) - &0| < e} ∩ {i:D | s(i) ≤ t(i) + «cost»(i)} ⊆ {i:D | s(i) < t(i) + e}",
					BySets(pointwise))
				b.Show(
					"which is large with it",
					By(small, inside, vanishing, ultrafilter.UltraOnDef))
			}))
	}),
})}

// ProbeLimitListJoin — the joins of a list of probes of a limit system,
// above the tap at a floor, are probes of the limit, and contexts supply the
// join of the first n on a value exactly when they supply the tap at the
// floor and each of the n probes. By induction on n: with no probe the join
// is the tap, and the join of n + 1 is the join of the first n with the
// next, a probe at every index where both are, supplied when both are.
var ProbeLimitListJoin = probeLimitListJoinThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListJoin",
	Key:  "prop_d3a200eb09c4dc79",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀a:(D → num → real). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀r:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | " +
				"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ fst(I(i)) < snd(I(i)) ∧ a(i) ∈ vec_plane} ∈ " +
				"U",
			"∀j:num. j < r ⇒ probe_limit_on(U, K, ν, X, I, λi:D. F(i, j))",
		},
		Conclusion: "«joined»(r)",
		Abbrev: Abbrev{
			{Name: "joins", Text: "λn:num. λi:D. probe_list_join(K(i), X(i), I(i), a(i), F(i), n)"},
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I(i), a(i))"},
			{Name: "joined", Text: "λn:num. " +
				"    probe_limit_on(U, K, ν, X, I, «joins»(n)) ∧ " +
				"    (∀C:(D → cone_context(A)). ∀f:(D → (num → num) → num). " +
				"        probe_limit_context(U, K, ν, C) ∧ probe_limit_argument(U, C, X, I, f) ⇒ " +
				"        (probe_limit_supplied(U, K, ν, p, C, «joins»(n), f) ⇔ " +
				"            probe_limit_supplied(U, K, ν, p, C, «floor», f) ∧ " +
				"            (∀j:num. j < n ⇒ probe_limit_supplied(U, K, ν, p, C, λi:D. F(i, j), f))))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		a *Arrow2[D, Nat, Real],
		F *Arrow2[D, Nat, ConeProbe[A]],
		r *Expr[Nat],
		system, groups, probes Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter, and almost every index a tensor functional",
			"ultra_on(U) ∧ {i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			By(system, ProbeLimitSystemDef))
		floorOn := arg.Have(
			"the tap at the floor is a probe of the limit",
			"probe_limit_on(U, K, ν, X, I, «floor»)",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"at an index with a tensor functional and a finite abelian group the tap is a probe",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"tensor_functional(K(i), ν(i), p(i))",
							"abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ fst(I(i)) < snd(I(i)) ∧ a(i) ∈ vec_plane",
						},
						Conclusion: "probe_on(K(i), ν(i), X(i), I(i), probe_tap(K(i), X(i), I(i), a(i)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[D]("i")
						here := c.Assume()
						c.Show(
							"the tap of a finite abelian group is a probe",
							By(
								here,
								At(
									cone_probe.ProbeTapOn,
									c.Term("K(i)"),
									c.Term("ν(i)"),
									c.Term("p(i)"),
									c.Term("X(i)"),
									c.Term("I(i)"),
									c.Term("a(i)"))))
					}))
				meet := b.Have(
					"both hold on a large set",
					"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
						"{i:D | "+
						"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ fst(I(i)) < snd(I(i)) ∧ a(i) ∈ vec_plane} ∈ "+
						"U",
					By(ultra, groups, ultrafilter.UltraOnDef))
				inside := b.Have(
					"where the tap is a probe",
					"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
						"{i:D | "+
						"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ fst(I(i)) < snd(I(i)) ∧ a(i) ∈ vec_plane} ⊆ "+
						"{i:D | probe_on(K(i), ν(i), X(i), I(i), probe_tap(K(i), X(i), I(i), a(i)))}",
					BySets(pointwise))
				b.Show(
					"so the tap is a probe at almost every index",
					By(ultra, meet, inside, ProbeLimitOnDef, ultrafilter.UltraOnDef))
			}))
		initial := arg.Have(
			"every initial part of the list joins to a probe supplied exactly with its terms",
			"∀n:num. n ≤ r ⇒ «joined»(n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"the join of no probe is the tap at the floor",
					func(c *Argument) {
						c.Assume()
						c.Show(
							"no probe adds nothing to the tap",
							Simp(Fwd(probe_lattice.ProbeListJoinDef)),
							By(floorOn, nat_order.LessThanZeroClause))
					})
				b.Step(
					"the join of n + 1 probes is the join of the first n with the next",
					func(c *Argument, before Fact) {
						within := c.Assume()
						below := c.Have(
							"n lies below r",
							"n < r",
							ByArith(within))
						atMost := c.Have(
							"so it is at most r",
							"n ≤ r",
							ByArith(within))
						earlier := c.Conjuncts(
							c.Have(
								"the first n join to a probe supplied with its terms",
								"«joined»(n)",
								By(before, atMost)),
							"their join is a probe of the limit",
							"supplied exactly with the tap and the first n probes")
						joinOn, joinSupplied := earlier[0], earlier[1]
						nextOn := c.Have(
							"the next probe is a probe of the limit",
							"probe_limit_on(U, K, ν, X, I, λi:D. F(i, n))",
							By(probes.At(n), below))
						joined := c.Have(
							"at almost every index the join of the two is a probe",
							"probe_limit_on(U, K, ν, X, I, λi:D. probe_join(K(i), «joins»(n, i), F(i, n)))",
							Derive(func(d *Argument) {
								pointwise := d.Have(
									"where both are probes and the functional is one, so is their join",
									Statement{
										Binders: "∀i:D.",
										Hypotheses: []string{
											"tensor_functional(K(i), ν(i), p(i))",
											"probe_on(K(i), ν(i), X(i), I(i), «joins»(n, i))",
											"probe_on(K(i), ν(i), X(i), I(i), F(i, n))",
										},
										Conclusion: "probe_on(K(i), ν(i), X(i), I(i), probe_join(K(i), «joins»(n, i), F(i, n)))",
									},
									Derive(func(e *Argument) {
										e.FixAs[D]("i")
										here := e.Assume()
										e.Show(
											"the join of two probes is a probe",
											By(
												here,
												At(
													probe_lattice.ProbeJoinOn,
													e.Term("K(i)"),
													e.Term("ν(i)"),
													e.Term("p(i)"),
													e.Term("X(i)"),
													e.Term("I(i)"),
													e.Term("«joins»(n, i)"),
													e.Term("F(i, n)"))))
									}))
								meet := d.Have(
									"the three hold on a large set",
									"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
										"{i:D | probe_on(K(i), ν(i), X(i), I(i), «joins»(n, i))} ∩ "+
										"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i, n))} ∈ "+
										"U",
									By(ultra, joinOn, nextOn, ProbeLimitOnDef, ultrafilter.UltraOnDef))
								inside := d.Have(
									"where the join is a probe",
									"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
										"{i:D | probe_on(K(i), ν(i), X(i), I(i), «joins»(n, i))} ∩ "+
										"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i, n))} ⊆ "+
										"{i:D | probe_on(K(i), ν(i), X(i), I(i), probe_join(K(i), «joins»(n, i), F(i, n)))}",
									BySets(pointwise))
								d.Show(
									"so the join is a probe at almost every index",
									By(ultra, meet, inside, ProbeLimitOnDef, ultrafilter.UltraOnDef))
							}))
						c.Show(
							"the join of n + 1 is supplied exactly when the join of the first n and the next are",
							Simp(Fwd(probe_lattice.ProbeListJoinDef)),
							SplitConj(
								Case(
									"it is a probe of the limit",
									By(joined)),
								Case(
									"supplied exactly with the tap and the n + 1 probes",
									Derive(func(d *Argument) {
										C := d.FixAs[Fun[D, ConeContext[A]]]("C")
										f := d.FixAs[Fun[D, Fun[Fun[Nat, Nat], Nat]]]("f")
										given := d.Assume()
										d.Show(
											"the join of two probes is supplied when both are",
											By(
												given,
												joinSupplied.At(C, f),
												nat_order.LessThanSucClause,
												At(
													ProbeLimitJoinSupply,
													U,
													K,
													ν,
													p,
													X,
													I,
													C,
													d.Term("«joins»(n)"),
													d.Term("λi:D. F(i, n)"),
													f),
												system,
												joinOn,
												nextOn))
									}))))
					})
			}))
		arg.Show(
			"in particular the whole list",
			By(initial.At(r), nat_order.LessEqRefl))
	}),
})}
