package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitSuppliedListEvaluation — readings supplied in the original contexts
// form an evaluation with the same result as attaching the whole list.
// Each prefix fixes the old variables, so the next argument can ignore all
// the seeds introduced by earlier attachments.
var ProbeLimitSuppliedListEvaluation = probeLimitSuppliedListEvaluationThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitSuppliedListEvaluation",
	Key:  "prop_fb35c0b0f5937347",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. " +
				"    j < b ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. P(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. g(i, j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. P(i, j), λi:D. g(i, j))",
		},
		Conclusion: "∃w:(D → num → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, w, b) ∧ " +
			"    (∀i:D. probe_chain(K(i), C(i), P(i), w(i), b) = probe_list_attach(K(i), C(i), P(i), g(i), b))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "carried", Text: "λk:num. probe_limit_carry(C, «identity», λd:D. g(d, k))"},
			{Name: "arguments", Text: "λi:D. λk:num. «carried»(k, i)"},
			{Name: "prefix", Text: "λk:num. λi:D. probe_chain(K(i), C(i), P(i), «arguments»(i), k)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			X *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow2[D, Nat, Prod[Real, Real]],
			system, context, readings Fact,
		) {

			id := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			w := a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«arguments»")
			filter := a.Have(
				"The system is based on an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			laws := a.Unfolded(filter, ultrafilter.UltraOnDef)
			subset := a.Have(
				"Every tensor functional has an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := a.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(system, laws, subset, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))

			steps := a.Have(
				"Each reading remains admissible and supplied after its predecessors",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < b"},
					Conclusion: "(∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). " +
						"    probe_limit_on(U, K, ν, Y, J, λi:D. P(i, j)) ∧ " +
						"    probe_limit_argument(U, «prefix»(j), Y, J, «carried»(j))) ∧ " +
						"probe_limit_supplied(U, K, ν, p, «prefix»(j), λi:D. P(i, j), «carried»(j))",
				},
				ByInduction(nat_order.StrongInduction,
					Case(
						"Carry the next reading along the prefix extension",
						Derive(func(c *Argument) {
							n := c.FixAs[Nat]("n")
							earlier := c.Assume()
							inRange := c.Assume()
							chain := c.Have(
								"All earlier arguments are admissible in turn",
								"probe_limit_chain(U, K, ν, C, P, «arguments», n)",
								Simp(Fwd(ProbeLimitChainDef)),
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									d.Show(
										"Every earlier index is still in range",
										ByArith(d.Assume(), inRange, earlier.At(j)))
								}))
							extension := c.Have(
								"The prefix fixes the original variables",
								"probe_limit_extension(U, K, ν, C, «prefix»(n), «identity»)",
								By(filter, valuations, context, chain, ProbeLimitChainExtension.At(U, K, ν, C, P, w, n)))
							E := c.TermAs[Fun[D, ConeContext[A]]]("«prefix»(n)")
							Y := c.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, n)")
							J := c.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I(i, n)")
							f := c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. g(i, n)")
							F := c.TermAs[Fun[D, ConeProbe[A]]]("λi:D. P(i, n)")
							c.Show(
								"Use the original reading at the new context",
								SplitConj(
									Case(
										"The carried argument uses the same group and sector",
										Witness(Y),
										Witness(J),
										By(
											filter,
											extension,
											inRange,
											readings.At(n),
											probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, E, id, Y, J, f))),
									Case(
										"Supply persists along the extension",
										By(
											system,
											extension,
											inRange,
											readings.At(n),
											probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, E, id, F, f)))))
						}))))
			a.Show(
				"Read only the original variables at every step",
				Witness(w),
				SplitConj(
					Case(
						"The supplied steps form an evaluation",
						Simp(Fwd(ProbeLimitEvaluationDef), Fwd(ProbeLimitChainDef)),
						By(steps)),
					Case(
						"The resulting contexts agree pointwise",
						Derive(func(c *Argument) {
							c.FixAs[D]("i")
							same := c.Have(
								"The two recursions agree at every length",
								"∀n:num. «prefix»(n, i) = probe_list_attach(K(i), C(i), P(i), g(i), n)",
								Derive(func(d *Argument) {
									n := d.FixAs[Nat]("n")
									d.Induct(n)
									d.Base(
										"Both start at the given context",
										func(e *Argument) {
											e.Show(
												"No readings are attached",
												Simp(Fwd(ProbeChainDef), Fwd(probe_lattice.ProbeListAttachDef)),
												Refl())
										})
									d.Step(
										"Both attach the next reading on the old variables",
										func(e *Argument, previous Fact) {
											e.Show(
												"The identity pullback is exactly the list argument",
												Simp(
													Fwd(ProbeChainDef),
													Fwd(probe_lattice.ProbeListAttachDef),
													Fwd(previous),
													Fwd(probe_limit.ProbeLimitCarryDef)),
												Refl())
										})
								}))
							c.Show(
								"Take the full list",
								By(same.At(b)))
						}))))
		}),
})}
