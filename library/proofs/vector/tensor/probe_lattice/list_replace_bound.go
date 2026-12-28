package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeListReplaceBound — replacing a list of probes at fixed arguments
// increases the joint cost by at most the sum of the directed defects.
// Attach F first. Each F reading still occurs when its replacement is
// due, so the single reading bound applies in the context reached then.
var ProbeListReplaceBound = probeListReplaceBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeListReplaceBound",
	Key:  "prop_bc71331d860912e4",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. " +
				"    i < k ⇒ " +
				"    probe_on(K, ν, X(i), I(i), F(i)) ∧ " +
				"    probe_on(K, ν, X(i), I(i), G(i)) ∧ " +
				"    probe_argument(C, X(i), I(i), f(i))",
		},
		Conclusion: "probe_list_cost(K, p, C, G, f, k) ≤ " +
			"probe_list_cost(K, p, C, F, f, k) + Σ_{i<k} probe_defect(K, p, G(i), F(i))",
		Abbrev: Abbrev{
			{Name: "stage", Text: "λn:num. probe_list_attach(K, C, G, f, n)"},
			{Name: "carried", Text: "λq:num. λx:(num → num). f(q, «old»(x))"},
			{Name: "first", Text: "probe_list_attach(K, C, F, f, k)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			costWithOccurrences := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀F G:(num → cone_probe(A)). " +
					"∀f:(num → (num → num) → num). " +
					"∀X:(num → group_ops(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀k:num.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"∀i:num. " +
						"    i < k ⇒ " +
						"    probe_on(K, ν, X(i), I(i), F(i)) ∧ " +
						"    probe_on(K, ν, X(i), I(i), G(i)) ∧ " +
						"    probe_argument(C, X(i), I(i), f(i)) ∧ " +
						"    probe_occurs(K, C, F(i), f(i))",
				},
				Conclusion: "probe_list_cost(K, p, C, G, f, k) ≤ Σ_{i<k} probe_defect(K, p, G(i), F(i))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					F, G *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
				) {
					a.Induct(k)
					a.Base(
						"the empty list has zero cost and no defects",
						Simp(Fwd(ProbeListCostDef), Fwd(ProbeListAttachDef), Fwd(real_sum.BelowClauses)),
						ByArith())
					a.Step(
						"after the first k replacements an occurrence of F(k) still supplies its reading",
						func(b *Argument, before Fact) {
							hypotheses := b.Assume()
							prefix := b.Have(
								"the first k readings cost at most their total defect",
								"probe_list_cost(K, p, C, G, f, k) ≤ Σ_{i<k} probe_defect(K, p, G(i), F(i))",
								ByArith(before, hypotheses))
							data := b.Conjuncts(
								hypotheses,
								"p is a tensor functional",
								"C is a context",
								"the readings of F occur in C at the arguments for G")
							functional, context, readings := data[0], data[1], data[2]
							valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
							extension := b.Have(
								"the first k readings of G extend C along the original variables",
								"cone_extension(K, ν, C, «stage»(k), λi:num. i)",
								ByArith(readings, context, valuation, ProbeListAttachExtension.At(K, ν, C, G, f, X, I, k)))
							stage := b.TermAs[ConeContext[A]]("«stage»(k)")
							carried := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«carried»(k)")
							occurs := b.Have(
								"the next reading of F occurs in this extension at the argument read on the old variables",
								"probe_occurs(K, «stage»(k), F(k), «carried»(k)) ∧ "+
									"probe_argument(«stage»(k), X(k), I(k), «carried»(k))",
								ByArith(
									readings.At(k),
									extension,
									ultrametric_log_abs.LogAbsField.Read(valuation),
									ProbeOccurrencePull.At(
										K,
										ν,
										X.Apply(k),
										I.Apply(k),
										C,
										F.Apply(k),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(k)"),
										stage,
										b.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
							next := b.Have(
								"the occurrence supplies F(k), so reading G(k) costs at most the defect from F(k)",
								"probe_cost(K, p, «stage»(k), G(k), «carried»(k)) ≤ probe_defect(K, p, G(k), F(k))",
								ByArith(
									readings.At(k),
									occurs,
									functional,
									cone_context.ConeExtensionContext.Read(extension),
									ProbeOccurrenceSupplied.At(K, ν, p, X.Apply(k), I.Apply(k), stage, F.Apply(k), carried),
									ProbeDefectBound.At(K, ν, p, X.Apply(k), I.Apply(k), stage, F.Apply(k), G.Apply(k), carried)))
							b.Show(
								"add the last cost and the last defect to their respective prefixes",
								Simp(Fwd(ProbeListCostDef), Fwd(ProbeListAttachDef), Fwd(real_sum.BelowClauses)),
								ByArith(
									next,
									prefix,
									cone_probe.ProbeCostDef.At(K, p, stage, G.Apply(k), carried),
									ProbeListCostDef.At(K, p, C, G, f, k)))
						})
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					F, G *Arrow[Nat, ConeProbe[A]],
					f *Arrow2[Nat, Fun[Nat, Nat], Nat],
					X *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					k *Expr[Nat],
					functional, context, readings Fact,
				) {
					valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
					attached := a.Have(
						"attaching all readings of F gives a context",
						"cone_context_on(K, ν, «first»)",
						By(readings, context, valuation, ProbeListExtension.At(K, ν, C, F, f, X, I, k)))
					occurrences := a.Have(
						"each reading of F occurs there at an argument also admissible for G",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < k"},
							Conclusion: "probe_on(K, ν, X(i), I(i), F(i)) ∧ " +
								"probe_on(K, ν, X(i), I(i), G(i)) ∧ " +
								"probe_argument(«first», X(i), I(i), «carried»(i)) ∧ " +
								"probe_occurs(K, «first», F(i), «carried»(i))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inside := b.Assume()
							b.Show(
								"read the occurrence on the original variables",
								By(readings, inside, context, valuation, ProbeListAttachOccurs.At(K, ν, C, F, f, X, I, k, i)))
						}))
					first := a.TermAs[ConeContext[A]]("«first»")
					values := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«carried»")
					extra := a.Have(
						"the total defect covers the extra cost of G after F",
						"probe_list_cost(K, p, «first», G, «carried», k) ≤ Σ_{i<k} probe_defect(K, p, G(i), F(i))",
						By(
							occurrences,
							attached,
							functional,
							At(costWithOccurrences, K, ν, p, first, F, G, values, X, I, k)))
					a.Show(
						"the two lists together cost at least as much as G alone",
						Simp(Fwd(ProbeListCostDef)),
						ByArith(
							readings,
							extra,
							context,
							functional,
							ProbeListCostDef.At(K, p, first, G, values, k),
							ProbeListAttachAfter.At(K, ν, p, C, F, G, f, f, X, X, I, I, k, k)))
				})
		}),
})}
