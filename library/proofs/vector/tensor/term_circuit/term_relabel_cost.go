package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermRelabelCost — relabeling inputs with matching groups, sectors and values
// preserves a list of readings and its cost. Pull back a realization of the
// relabeled list so both lists use the same probes on the same arguments.
var TermRelabelCost = termRelabelCostThm{family.Add(registry.ProofEntry{
	Name: "TermRelabelCost",
	Key:  "prop_c3af86dd389d5bf6",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(num → num). " +
			"∀ρ:(gate_term(D) → gate_term(D)). " +
			"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z W:(num → D → group_ops(num)). " +
			"∀S J:(num → prod(real, real)). " +
			"∀N M:set(num). " +
			"∀l u:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. ρ(term_leaf(m)) = term_leaf(σ(m))",
			"∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). " +
				"    ρ(term_map(α, X, I, v)) = term_map(α, X, I, ρ(v))",
			"∀v w:gate_term(D). ρ(term_sum(v, w)) = term_sum(ρ(v), ρ(w))",
			"∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). " +
				"    ρ(term_gate(β, X, I, v, w)) = term_gate(β, X, I, ρ(v), ρ(w))",
			"∀m:num. m ∈ N ⇒ σ(m) ∈ M ∧ W(σ(m)) = Z(m) ∧ J(σ(m)) = S(m)",
			"∀m:num. m ∈ N ⇒ u(σ(m)) = l(m)",
			"∀m:num. m ∈ M ⇒ probe_limit_tempered(U, K, ν, p, C, W(m), J(m), u(m))",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
		},
		Conclusion: "term_list_on(U, K, ν, p, C, W, J, u, M, «renamed», F, n) ∧ " +
			"ultra_equal(U, «after», «before»)",
		Abbrev: Abbrev{
			{Name: "renamed", Text: "λj:num. ρ(t(j))"},
			{Name: "before", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n)"},
			{Name: "after", Text: "term_list_cost(U, K, ν, p, C, W, J, u, «renamed», F, n)"},
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "source", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "target", Text: "λm:num. probe_limit_carry(C, «identity», u(m))"},
			{Name: "chain", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λb:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), b)"},
			{Name: "ordinary", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), «chain»(P, g, b, i), F(i), λq:num. r(«renamed»(q), i), n)"},
		},
	},
		func(
			a *Argument,
			σ *Arrow[Nat, Nat],
			ρ *Arrow[GateTerm[D], GateTerm[D]],
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z, W *Arrow2[Nat, D, GroupOps[Nat]],
			S, J *Arrow[Nat, Prod[Real, Real]],
			N, M *Expr[Set[Nat]],
			l, u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],
			system, context, onLeaf, onMap, onSum, onGate, inputs, values, tempered, list Fact,
		) {
			requirements := a.Unfolded(list, TermListOnDef)
			readings := a.Have(
				"Each relabeled term is formed and admits its original probe",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < n"},
					Conclusion: "term_formed(U, W, J, M, «renamed»(j)) ∧ " +
						"probe_limit_bounded(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    term_group(W, «renamed»(j)), " +
						"    term_sector(J, «renamed»(j)), " +
						"    λi:D. F(i, j))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					inList := c.Assume()
					term := c.TermAs[GateTerm[D]]("t(j)")
					c.Show(
						"The output group and sector are unchanged, so the probe stays bounded",
						By(
							Normalized,
							onLeaf,
							onMap,
							onSum,
							onGate,
							inputs,
							inList,
							requirements,
							TermRelabelFormed.At(σ, ρ, U, Z, W, S, J, N, M, term)))
				}))
			relabeled := a.Have(
				"The new inputs are tempered on M and support every reading",
				"term_list_on(U, K, ν, p, C, W, J, u, M, «renamed», F, n)",
				Simp(Fwd(TermListOnDef)),
				By(tempered, readings))

			renamed := a.TermAs[Fun[Nat, GateTerm[D]]]("«renamed»")
			_, _, _, r, evaluation := a.Obtain4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				"Realize the relabeled terms together in one evaluation",
				"∃P:(D → num → cone_probe(A)). "+
					"∃g:(D → num → (num → num) → num). "+
					"∃b:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, g, b) ∧ "+
					"    (∀j:num. "+
					"        j < n ⇒ term_realized(U, K, ν, p, «chain»(P, g, b), W, J, «target», r, «renamed»(j)))",
				By(
					system,
					context,
					tempered,
					readings,
					TermStandardEvaluation.At(U, K, ν, p, C, W, J, u, M, renamed, n)))
			carried := a.Have(
				"Carrying both inputs along the same chain preserves their agreement",
				"∀m:num. m ∈ N ⇒ «target»(σ(m)) = «source»(m)",
				Derive(func(c *Argument) {
					m := c.FixAs[Nat]("m")
					inN := c.Assume()
					c.Show(
						"The carry uses the same input value at the two indices",
						By(Normalized, inN, values.At(m)))
				}))
			end := a.TermAs[Fun[D, ConeContext[A]]]("«chain»(P, g, b)")
			source := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«source»")
			target := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«target»")
			pullback := a.Have(
				"The original terms are realized by evaluating their relabelings",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < n"},
					Conclusion: "term_realized(U, " +
						"    K, " +
						"    ν, " +
						"    p, " +
						"    «chain»(P, g, b), " +
						"    Z, " +
						"    S, " +
						"    «source», " +
						"    λv:gate_term(D). r(ρ(v)), " +
						"    t(j))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					inList := c.Assume()
					term := c.TermAs[GateTerm[D]]("t(j)")
					c.Show(
						"Pull back the realization at the end of the chain",
						By(
							onLeaf,
							onMap,
							onSum,
							onGate,
							inputs,
							carried,
							inList,
							requirements,
							evaluation,
							TermRelabelRealization.At(σ, ρ, U, K, ν, p, end, Z, W, S, J, N, M, source, target, r, term)))
				}))

			newCost := a.Have(
				"Attachment computes the relabeled cost from the realized arguments",
				"ultra_equal(U, «ordinary», «after»)",
				By(
					system,
					context,
					relabeled,
					evaluation,
					TermAttachmentRule.At(U, K, ν, p, C, W, J, u, M, renamed, F, n)))
			oldCost := a.Have(
				"The pulled back realization gives exactly the same arguments to the probes",
				"ultra_equal(U, «ordinary», «before»)",
				By(
					system,
					context,
					list,
					evaluation,
					pullback,
					TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, t, F, n)))
			base := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			ordinary := a.TermAs[Fun[D, Real]]("«ordinary»")
			after := a.TermAs[Fun[D, Real]]("«after»")
			before := a.TermAs[Fun[D, Real]]("«before»")
			a.Show(
				"The relabeled list has the original cost through their common ordinary cost",
				By(
					relabeled,
					base,
					newCost,
					oldCost,
					probe_limit.UltraEqualSym.At(U, ordinary, after),
					probe_limit.UltraEqualTransitive.At(U, after, ordinary, before)))
		}),
})}
