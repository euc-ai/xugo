package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermJoinedListsOn — the readings of T followed by those of t form a list
// over the common extension. On the overlap of the two input sets the
// value carried from C₁ takes precedence. The list is admissible there
// even if this change alters the cost of reading T.
var TermJoinedListsOn = termJoinedListsOnThm{family.Add(registry.ProofEntry{
	Name: "TermJoinedListsOn",
	Key:  "prop_938504ffc86a66fe",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C₁ C₂:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N₁ N₂:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀T:(num → gate_term(D)). " +
			"∀G:(D → num → cone_probe(A)). " +
			"∀n:num. " +
			"∀E:(D → cone_context(A)). " +
			"∀u v:(D → num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C₁, E, u)",
			"probe_limit_extension(U, K, ν, C₂, E, v)",
			"term_list_on(U, K, ν, p, C₂, Z, I, l, N₂, T, G, n)",
			"term_list_on(U, K, ν, p, C₁, Z, I, l, N₁, t, F, k)",
		},
		Conclusion: "term_list_on(U, K, ν, p, E, Z, I, «carried», N₁ ∪ N₂, «terms», «probes», n + k)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "λj:num. COND(j < n, T(j), t(j - n))"},
			{Name: "probes", Text: "λi:D. λj:num. COND(j < n, G(i, j), F(i, j - n))"},
			{Name: "carried", Text: "λr:num. " +
				"    COND(r ∈ N₁, probe_limit_carry(C₁, u, l(r)), probe_limit_carry(C₂, v, l(r)))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C1, C2 *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N1, N2 *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			T *Arrow[Nat, GateTerm[D]],
			G *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],
			E *Arrow[D, ConeContext[A]],
			u, v *Arrow2[D, Nat, Nat],
			system, extend1, extend2, list2, list1 Fact,
		) {
			first := a.Conjuncts(
				a.Unfolded(list1, TermListOnDef),
				"the inputs in N₁ are tempered",
				"the terms of t are formed and the probes F are bounded")
			second := a.Conjuncts(
				a.Unfolded(list2, TermListOnDef),
				"the inputs in N₂ are tempered",
				"the terms of T are formed and the probes G are bounded")
			a.Show(
				"Check the inputs on the union and the readings in their list order",
				Unfold(TermListOnDef),
				SplitConj(
					Case(
						"Carry a tempered value at each input",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							inUnion := b.Assume()
							group := b.TermAs[Fun[D, GroupOps[Nat]]]("Z(m)")
							value := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
							b.Cases(b.TermAs[Bool]("m ∈ N₁"))
							b.When(
								"Use u throughout N₁, including the overlap",
								func(c *Argument, inside Fact) {
									c.Do(By(
										inside,
										system,
										extend1,
										first[0].At(m),
										ProbeLimitTemperedCarry.At(U, K, ν, p, C1, E, u, group, I.Apply(m), value)))
								})
							b.Otherwise(
								"The remaining indices belong to N₂, where v carries the value",
								func(c *Argument, outside Fact) {
									c.Do(BySets(
										outside,
										inUnion,
										system,
										extend2,
										second[0].At(m),
										ProbeLimitTemperedCarry.At(U, K, ν, p, C2, E, v, group, I.Apply(m), value)))
								})
						})),
					Case(
						"Identity relabeling enlarges the input set without changing the output group or sector",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							inRange := b.Assume()
							σ := b.TermAs[Fun[Nat, Nat]]("λm:num. m")
							ρ := b.TermAs[Fun[GateTerm[D], GateTerm[D]]]("λw:gate_term(D). w")
							union := b.TermAs[Set[Nat]]("N₁ ∪ N₂")
							b.Cases(b.TermAs[Bool]("j < n"))
							b.When(
								"The prefix uses T and G at j",
								func(c *Argument, early Fact) {
									c.Do(BySets(
										early,
										second[1].At(j),
										TermRelabelFormed.At(σ, ρ, U, Z, Z, I, I, N2, union, T.Apply(j))))
								})
							b.Otherwise(
								"The suffix uses t and F at j − n",
								func(c *Argument, late Fact) {
									offset := c.TermAs[Nat]("j - n")
									below := c.Have(
										"The shifted index lies in the list of length k",
										"j - n < k",
										ByArith(late, inRange))
									c.Show(
										"Keep the term and its bounded probe at the shifted index",
										BySets(
											late,
											below,
											first[1].At(offset),
											TermRelabelFormed.At(σ, ρ, U, Z, Z, I, I, N1, union, t.Apply(offset))))
								})
						})),
				))
		}),
})}

// TermJoinedInputs — any assignment agreeing with the carried inputs on
// the union supports the joined list at exactly the same joint cost.
var TermJoinedInputs = termJoinedInputsThm{family.Add(registry.ProofEntry{
	Name: "TermJoinedInputs",
	Key:  "prop_b23ef0972bfb09cd",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C₁ C₂:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N₁ N₂:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀T:(num → gate_term(D)). " +
			"∀G:(D → num → cone_probe(A)). " +
			"∀n:num. " +
			"∀E:(D → cone_context(A)). " +
			"∀u v:(D → num → num). " +
			"∀w:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C₁, E, u)",
			"probe_limit_extension(U, K, ν, C₂, E, v)",
			"term_list_on(U, K, ν, p, C₂, Z, I, l, N₂, T, G, n)",
			"term_list_on(U, K, ν, p, C₁, Z, I, l, N₁, t, F, k)",
			"∀m:num. m ∈ N₁ ∪ N₂ ⇒ w(m) = «carried»(m)",
		},
		Conclusion: "term_list_on(U, K, ν, p, E, Z, I, w, N₁ ∪ N₂, «terms», «probes», n + k) ∧ " +
			"term_list_cost(U, K, ν, p, E, Z, I, w, «terms», «probes», n + k) = " +
			"term_list_cost(U, K, ν, p, E, Z, I, «carried», «terms», «probes», n + k)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "λj:num. COND(j < n, T(j), t(j - n))"},
			{Name: "probes", Text: "λi:D. λj:num. COND(j < n, G(i, j), F(i, j - n))"},
			{Name: "carried", Text: "λr:num. " +
				"    COND(r ∈ N₁, probe_limit_carry(C₁, u, l(r)), probe_limit_carry(C₂, v, l(r)))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C1, C2 *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N1, N2 *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			T *Arrow[Nat, GateTerm[D]],
			G *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],
			E *Arrow[D, ConeContext[A]],
			u, v *Arrow2[D, Nat, Nat],
			w *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			system, extend1, extend2, list2, list1, agree Fact,
		) {
			joined := a.Have(
				"Join the lists in E using the carried inputs",
				"term_list_on(U, K, ν, p, E, Z, I, «carried», N₁ ∪ N₂, «terms», «probes», n + k)",
				By(
					system,
					extend1,
					extend2,
					list2,
					list1,
					TermJoinedListsOn.At(U, K, ν, p, C1, C2, Z, I, l, N1, N2, t, F, k, T, G, n, E, u, v)))
			carried := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«carried»")
			union := a.TermAs[Set[Nat]]("N₁ ∪ N₂")
			terms := a.TermAs[Fun[Nat, GateTerm[D]]]("«terms»")
			length := a.TermAs[Nat]("n + k")
			probes := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»")
			a.Show(
				"Agreement on the union lets w replace the carried inputs at unchanged cost",
				By(
					joined,
					agree,
					TermListOnInputs.At(U, K, ν, p, E, Z, I, carried, union, terms, length, probes, w)))
		}),
})}
