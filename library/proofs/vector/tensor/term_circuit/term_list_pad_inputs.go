package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermListPadInputs — enlarging the input set by M and filling only the
// new positions with group identities preserves the list and its joint cost.
// The original terms still use only inputs in N, even when N and M overlap.
var TermListPadInputs = termListPadInputsThm{family.Add(registry.ProofEntry{
	Name: "TermListPadInputs",
	Key:  "prop_a0c00a59cb57fbdc",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀N M:set(num). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
			"∀m:num. " +
				"    m ∈ M ⇒ " +
				"    fst(S(m)) < snd(S(m)) ∧ {i:D | abelian_group_on(Z(m, i)) ∧ finite(Z(m, i).carrier)} ∈ U",
		},
		Conclusion: "term_list_on(U, K, ν, p, C, Z, S, «pad», N ∪ M, t, F, n) ∧ " +
			"term_list_cost(U, K, ν, p, C, Z, S, «pad», t, F, n) = " +
			"term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n)",
		Abbrev: Abbrev{
			{Name: "pad", Text: "λm:num. COND(m ∈ N, l(m), λi:D. λx:(num → num). Z(m, i).one)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			N, M *Expr[Set[Nat]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],
			system, list, extra Fact,
		) {
			old := a.Conjuncts(
				a.Unfolded(list, TermListOnDef),
				"the original inputs are tempered",
				"the terms are formed and their probes bounded")
			pad := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«pad»")
			agree := a.Have(
				"Original inputs take precedence on the overlap",
				"∀m:num. m ∈ N ⇒ «pad»(m) = l(m)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					inside := b.Assume()
					b.Show(
						"The conditional selects the original value",
						By(inside))
				}))
			a.Show(
				"Enlarge the input set while preserving the joint cost",
				SplitConj(
					Case(
						"The same terms and probes give a list over the union",
						Unfold(TermListOnDef),
						SplitConj(
							Case(
								"Each input is tempered",
								Derive(func(b *Argument) {
									m := b.FixAs[Nat]("m")
									inUnion := b.Assume()
									outside := b.Unless(
										b.TermAs[Bool]("m ∈ N"),
										"Every original input retains its tempered value",
										Given(func(c *Argument, inside Fact) {
											c.Do(By(inside, old[0].At(m)))
										}))
									added := b.Have(
										"Every new index belongs to M",
										"m ∈ M",
										BySets(outside, inUnion))
									b.Show(
										"The identity is tempered in the sector at this index",
										By(
											outside,
											added,
											system,
											extra.At(m),
											TemperedIdentity.At(U, K, ν, p, C, b.TermAs[Fun[D, GroupOps[Nat]]]("Z(m)"), S.Apply(m))))
								})),
							Case(
								"Formation extends to the union and the probes remain bounded",
								Derive(func(b *Argument) {
									j := b.FixAs[Nat]("j")
									below := b.Assume()
									σ := b.TermAs[Fun[Nat, Nat]]("λm:num. m")
									ρ := b.TermAs[Fun[GateTerm[D], GateTerm[D]]]("λu:gate_term(D). u")
									union := b.TermAs[Set[Nat]]("N ∪ M")
									b.Show(
										"Relabel by the identity on indices and terms",
										BySets(below, old[1].At(j), TermRelabelFormed.At(σ, ρ, U, Z, Z, S, S, N, union, t.Apply(j))))
								})),
						)),
					Case(
						"The cost depends only on the original inputs",
						By(old[1], agree, TermListCostInputs.At(U, K, ν, p, C, Z, S, pad, N, t, n, F, l))),
				))
		}),
})}
