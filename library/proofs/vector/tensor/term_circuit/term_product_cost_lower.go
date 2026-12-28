package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermIndependentCost — for lists using disjoint inputs, the joint cost
// on the product dominates the sum of their separate costs. Padding the
// first factor with identities leaves its cost unchanged under decoupling.
var TermIndependentCost = termIndependentCostThm{family.Add(registry.ProofEntry{
	Name: "TermIndependentCost",
	Key:  "prop_ccd18d8d1259dd7b",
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
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C₁)",
			"probe_limit_context(U, K, ν, C₂)",
			"∀m:num. ¬(m ∈ N₁ ∧ m ∈ N₂)",
			"term_list_on(U, K, ν, p, C₂, Z, I, l, N₂, T, G, n)",
			"term_list_on(U, K, ν, p, C₁, Z, I, l, N₁, t, F, k)",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. " +
			"        term_list_cost(U, K, ν, p, C₂, Z, I, l, T, G, n, i) + " +
			"        term_list_cost(U, K, ν, p, C₁, Z, I, l, t, F, k, i), " +
			"    term_list_cost(U, K, ν, p, «product», Z, I, «inputs», «terms», «probes», n + k))",
		Abbrev: Abbrev{
			{Name: "product", Text: "λi:D. cone_product(K(i), C₁(i), C₂(i))"},
			{Name: "inputs", Text: "λm:num. " +
				"    COND(m ∈ N₁, " +
				"        probe_limit_carry(C₁, λi:D. λv:num. v, l(m)), " +
				"        probe_limit_carry(C₂, λi:D. λv:num. C₁(i).arity + v, l(m)))"},
			{Name: "terms", Text: "λj:num. COND(j < n, T(j), t(j - n))"},
			{Name: "probes", Text: "λi:D. λj:num. COND(j < n, G(i, j), F(i, j - n))"},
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
			system, context1, context2, disjoint, list2, list1 Fact,
		) {
			extra := a.Have(
				"The second list supplies nonempty sectors and almost everywhere finite abelian groups",
				Statement{
					Binders:    "∀m:num.",
					Hypotheses: []string{"m ∈ N₂"},
					Conclusion: "fst(I(m)) < snd(I(m)) ∧ " +
						"{i:D | abelian_group_on(Z(m, i)) ∧ finite(Z(m, i).carrier)} ∈ U",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					inSecond := b.Assume()
					group := b.TermAs[Fun[D, GroupOps[Nat]]]("Z(m)")
					input := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
					b.Show(
						"Read both conditions from temperedness of this input",
						By(
							inSecond,
							list2,
							TermListOnDef.At(U, K, ν, p, C2, Z, I, l, N2, T, G, n),
							ProbeLimitTemperedDef.At(U, K, ν, p, C2, group, I.Apply(m), input)))
				}))
			a.Show(
				"Pad the first list on N₂ without changing its cost and apply decoupling",
				By(
					system,
					context1,
					context2,
					disjoint,
					list2,
					list1,
					extra,
					TermListPadInputs.At(U, K, ν, p, C1, Z, I, N1, N2, l, t, F, k),
					TermDecoupling.At(U, K, ν, p, C1, C2, Z, I, l, N1, N2, t, F, k, T, G, n)))
		}),
})}
