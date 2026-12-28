package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermJointEvaluation realizes two lists with separately specified leaf tables
// in one evaluation. Their leaf indices may overlap. Evaluate the second list
// at the endpoint of the first, then carry the first realization along the
// second chain. Both sets of inputs pull back to the original context.
var TermJointEvaluation = termJointEvaluationThm{family.Add(registry.ProofEntry{
	Name: "TermJointEvaluation",
	Key:  "prop_e8fe9f8998afd01",
	Build: family.Theorem(Statement{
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
			"∀k₂:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. m ∈ N₁ ⇒ probe_limit_tempered(U, K, ν, p, C, Z₁(m), S₁(m), l₁(m))",
			"∀j:num. j < k₁ ⇒ term_formed(U, Z₁, S₁, N₁, t₁(j))",
			"∀m:num. m ∈ N₂ ⇒ probe_limit_tempered(U, K, ν, p, C, Z₂(m), S₂(m), l₂(m))",
			"∀j:num. j < k₂ ⇒ term_formed(U, Z₂, S₂, N₂, t₂(j))",
		},
		Conclusion: "∃P:(D → num → cone_probe(A)). " +
			"∃g:(D → num → (num → num) → num). " +
			"∃n:num. " +
			"∃r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ " +
			"    (∀j:num. " +
			"        j < k₁ ⇒ " +
			"        term_realized(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            «endpoint»(C, P, g, n), " +
			"            Z₁, " +
			"            S₁, " +
			"            «inputs»(C, l₁), " +
			"            r₁, " +
			"            t₁(j))) ∧ " +
			"    (∀j:num. " +
			"        j < k₂ ⇒ " +
			"        term_realized(U, K, ν, p, «endpoint»(C, P, g, n), Z₂, S₂, «inputs»(C, l₂), r₂, t₂(j)))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "endpoint", Text: "λB:(D → cone_context(A)). " +
				"λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λn:num. " +
				"λi:D. " +
				"    probe_chain(K(i), B(i), P(i), g(i), n)"},
			{Name: "inputs", Text: "λB:(D → cone_context(A)). λl:(num → D → (num → num) → num). λm:num. " +
				"    probe_limit_carry(B, «identity», l(m))"},
			{Name: "middle", Text: "«endpoint»(C, P, g, b)"},
			{Name: "finish", Text: "«endpoint»(«middle», Q, w, d)"},
			{Name: "values", Text: "λq:gate_term(D). probe_limit_carry(«middle», «identity», r(q))"},
		},
	},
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
			system, context, tempered1, formed1, tempered2, formed2 Fact,
		) {
			P, g, b, r, first := a.Unpack4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				GroupPremises(
					system,
					context,
					tempered1,
					formed1,
					TermStandardEvaluation.At(U, K, ν, p, C, Z1, S1, l1, N1, t1, k1)),
				"P", "g", "b", "r")
			prefix := a.Conjuncts(
				first,
				"The first chain is supplied",
				"Its endpoint realizes the first list")

			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := a.Have(
				"Each tensor functional has an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := a.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, data[2], subset))
			extend := a.Have(
				"The first chain extends C without changing its variable indices",
				"probe_limit_extension(U, K, ν, C, «middle», «identity»)",
				By(
					data[0],
					valuations,
					context,
					a.Unfolded(prefix[0], ProbeLimitEvaluationDef),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, b)))
			middle := a.TermAs[Fun[D, ConeContext[A]]]("«middle»")
			id := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			atMiddle := a.Have(
				"The first endpoint is a valid starting context",
				"probe_limit_context(U, K, ν, «middle»)",
				By(data[0], extend, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, middle, id)))
			carried := a.Have(
				"The second list's inputs remain tempered there",
				"∀m:num. m ∈ N₂ ⇒ probe_limit_tempered(U, K, ν, p, «middle», Z₂(m), S₂(m), «inputs»(C, l₂, m))",
				Derive(func(arg *Argument) {
					m := arg.FixAs[Nat]("m")
					arg.Show(
						"Carry this input through the first chain",
						By(
							system,
							extend,
							arg.Assume(),
							tempered2.At(m),
							ProbeLimitTemperedCarry.At(
								U,
								K,
								ν,
								p,
								C,
								middle,
								id,
								arg.TermAs[Fun[D, GroupOps[Nat]]]("Z₂(m)"),
								S2.Apply(m),
								arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l₂(m)"))))
				}))
			inputs2 := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»(C, l₂)")
			Q, w, d, s, second := a.Unpack4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				GroupPremises(
					system,
					atMiddle,
					carried,
					formed2,
					TermStandardEvaluation.At(U, K, ν, p, middle, Z2, S2, inputs2, N2, t2, k2)),
				"Q", "w", "d", "s")
			suffix := a.Conjuncts(
				second,
				"The second chain is supplied",
				"Its endpoint realizes the second list")
			further := a.Have(
				"The second chain preserves the indices at the first endpoint",
				"probe_limit_extension(U, K, ν, «middle», «finish», «identity»)",
				By(
					data[0],
					valuations,
					atMiddle,
					a.Unfolded(suffix[0], ProbeLimitEvaluationDef),
					ProbeLimitChainExtension.At(U, K, ν, middle, Q, w, d)))
			finish := a.TermAs[Fun[D, ConeContext[A]]]("«finish»")
			inputs1 := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»(C, l₁)")
			lifted := a.Have(
				"The first realization carries through the second chain",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < k₁"},
					Conclusion: "term_realized(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    «finish», " +
						"    Z₁, " +
						"    S₁, " +
						"    «inputs»(«middle», «inputs»(C, l₁)), " +
						"    «values», " +
						"    t₁(j))",
				},
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					arg.Show(
						"Carry the values of the term and its subterms",
						By(
							system,
							further,
							arg.Assume(),
							prefix[1].At(j),
							TermRealizationCarry.At(U, K, ν, p, middle, finish, id, Z1, S1, inputs1, r, t1.Apply(j))))
				}))

			arity := a.Have(
				"The first endpoint contains every original coordinate",
				"∀i:D. C(i).arity ≤ «endpoint»(C, P, g, b, i).arity",
				Derive(func(arg *Argument) {
					i := arg.FixAs[D]("i")
					arg.Show(
						"Each attachment preserves the prefix",
						By(ProbeChainPrefix.At(
							K.Apply(i),
							C.Apply(i),
							arg.TermAs[Fun[Nat, ConeProbe[A]]]("P(i)"),
							arg.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(i)"),
							b)))
				}))
			direct := a.Have(
				"Pulling back through the intermediate context reads the original coordinates directly",
				"∀f:(D → (num → num) → num). "+
					"    probe_limit_carry(«middle», «identity», probe_limit_carry(C, «identity», f)) = "+
					"    probe_limit_carry(C, «identity», f)",
				a.ForEach(func(f *Expr[Fun2[D, Fun[Nat, Nat], Nat]]) Action {
					return By(arity, ProbeLimitCarryPrefix.At(C, middle, id, f))
				}))
			realized1 := a.Simplified(lifted, Fwd(direct))
			realized2 := a.Simplified(suffix[1], Fwd(direct))

			F, v, joined := a.Unpack2As[Fun2[D, Nat, ConeProbe[A]], Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				GroupPremises(prefix[0], suffix[0], ProbeLimitEvaluationAppend.At(U, K, ν, p, C, P, g, b, Q, w, d)),
				"F", "v")
			common := a.Conjuncts(
				joined,
				"The concatenated chain is supplied",
				"Its endpoint agrees with the second endpoint at every index")
			a.Take(F)
			a.Take(v)
			a.Take(a.TermAs[Nat]("b + d"))
			a.Take(a.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«values»"))
			a.Take(s)
			a.Show(
				"Both realizations now read their own inputs in one context",
				Simp(Fwd(common[1])),
				By(common[0], realized1, realized2))
		}),
})}
