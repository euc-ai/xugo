package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermListCostInputs — the joint cost of a list formed over N depends only
// on the inputs in N. Every probe chain admits the same realizations for
// both input families, so the choice of a cost sequence is unchanged.
var TermListCostInputs = termListCostInputsThm{family.Add(registry.ProofEntry{
	Name: "TermListCostInputs",
	Key:  "prop_9af2c2cb4e824def",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀n:num. " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀u:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ term_formed(U, Z, S, N, t(j))",
			"∀m:num. m ∈ N ⇒ l(m) = u(m)",
		},
		Conclusion: "term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n) = " +
			"term_list_cost(U, K, ν, p, C, Z, S, u, t, F, n)",
		Abbrev: Abbrev{
			{Name: "id", Text: "λi:D. λv:num. v"},
			{Name: "Lc", Text: "λm:num. probe_limit_carry(C, «id», l(m))"},
			{Name: "Uc", Text: "λm:num. probe_limit_carry(C, «id», u(m))"},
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
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			n *Expr[Nat],
			F *Arrow2[D, Nat, ConeProbe[A]],
			u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			formed, agree Fact,
		) {
			carried := a.Have(
				"Carrying the inputs preserves their agreement on N",
				"∀m:num. m ∈ N ⇒ «Lc»(m) = «Uc»(m)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.Assume()
					b.Show(
						"Replace the input at this index",
						Simp(Fwd(agree)),
						Basic())
				}))
			same := a.Have(
				"At every endpoint E the same assignments realize the list",
				"∀E:(D → cone_context(A)). ∀r:(gate_term(D) → D → (num → num) → num). "+
					"    (∀j:num. j < n ⇒ term_realized(U, K, ν, p, E, Z, S, «Lc», r, t(j))) ⇔ "+
					"    (∀j:num. j < n ⇒ term_realized(U, K, ν, p, E, Z, S, «Uc», r, t(j)))",
				Derive(func(b *Argument) {
					E := b.FixAs[Fun[D, ConeContext[A]]]("E")
					r := b.FixAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("r")
					Lc := b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«Lc»")
					Uc := b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«Uc»")
					b.Iff()
					b.Forward(
						"Keep r when changing from l to u",
						func(c *Argument, realized Fact) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"Transfer the realization of the jth term",
								By(
									below,
									formed.At(j),
									realized.At(j),
									carried,
									TermRealizationInputs.At(U, K, ν, p, E, Z, S, Lc, Uc, N, r, t.Apply(j))))
						})
					b.Backward(
						"Keep r when changing from u to l",
						func(c *Argument, realized Fact) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"Use agreement on N in reverse",
								By(
									below,
									formed.At(j),
									realized.At(j),
									carried,
									TermRealizationInputs.At(U, K, ν, p, E, Z, S, Uc, Lc, N, r, t.Apply(j))))
						})
				}))
			a.Show(
				"Both choices range over precisely the same cost sequences",
				Simp(Fwd(TermListCostDef), Fwd(same)),
				Basic())
		}),
})}

// TermListOnInputs — changing inputs outside N preserves the list and its
// joint cost. Tempering only concerns indices in N, and every term is formed
// over that same set.
var TermListOnInputs = termListOnInputsThm{family.Add(registry.ProofEntry{
	Name: "TermListOnInputs",
	Key:  "prop_1adf97a71a6a9aa4",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀n:num. " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀u:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
			"∀m:num. m ∈ N ⇒ l(m) = u(m)",
		},
		Conclusion: "term_list_on(U, K, ν, p, C, Z, S, u, N, t, F, n) ∧ " +
			"term_list_cost(U, K, ν, p, C, Z, S, u, t, F, n) = term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n)",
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
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			n *Expr[Nat],
			F *Arrow2[D, Nat, ConeProbe[A]],
			u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			list, agree Fact,
		) {
			old := a.Conjuncts(
				a.Unfolded(list, TermListOnDef),
				"The inputs in N are tempered",
				"The terms are formed over N and their probes are bounded")
			a.Show(
				"Replace the inputs without changing the list or its cost",
				SplitConj(
					Case(
						"Agreement on N preserves tempering, and the terms and probes are unchanged",
						Unfold(TermListOnDef),
						By(Normalized, agree, old[0], old[1])),
					Case(
						"The joint cost depends only on inputs in N",
						By(old[1], agree, TermListCostInputs.At(U, K, ν, p, C, Z, S, u, N, t, n, F, l))),
				))
		}),
})}
