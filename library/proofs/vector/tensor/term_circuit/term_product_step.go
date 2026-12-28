package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LimitProductExtensions — the pointwise product of two limit contexts extends
// both factors. On the common large set the first block keeps its variables
// and the second starts after the first block.
var LimitProductExtensions = limitProductExtensionsThm{family.Add(registry.ProofEntry{
	Name: "LimitProductExtensions",
	Key:  "prop_afe826d7a4ef749a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_context(U, K, ν, E)",
		},
		Conclusion: "probe_limit_context(U, K, ν, «product») ∧ " +
			"probe_limit_extension(U, K, ν, C, «product», λi:D. λv:num. v) ∧ " +
			"probe_limit_extension(U, K, ν, E, «product», λi:D. λv:num. C(i).arity + v)",
		Abbrev: Abbrev{
			{Name: "product", Text: "λi:D. cone_product(K(i), C(i), E(i))"},
			{Name: "common", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), E(i))}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			system, left, right Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"U is an ultrafilter",
				"The system admits an unbounded scale",
				"The functionals are valid on a large set")
			filter := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			common := a.Have(
				"The functional and both contexts are valid together on a large set",
				"«common» ∈ U",
				By(
					filter,
					data[2],
					a.Unfolded(left, probe_limit.ProbeLimitContextDef),
					a.Unfolded(right, probe_limit.ProbeLimitContextDef)))
			context := a.Have(
				"The product is a context at every common index",
				"«common» ⊆ {i:D | cone_context_on(K(i), ν(i), «product»(i))}",
				BySets(tensor_functional.TensorFunctionalValuation, cone_product.ConeProductContext))
			extensions := a.Have(
				"The two blocks embed by the identity and the shift by the first arity",
				"«common» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «product»(i), λv:num. v)} ∧ "+
					"«common» ⊆ {i:D | cone_extension(K(i), ν(i), E(i), «product»(i), λv:num. C(i).arity + v)}",
				BySets(tensor_functional.TensorFunctionalValuation, cone_product.ConeProductExtensions))
			a.Show(
				"All three sets are large by upward closure",
				Simp(Fwd(probe_limit.ProbeLimitContextDef), Fwd(probe_limit.ProbeLimitExtensionDef)),
				By(filter, common, context, extensions))
		}),
})}

// TermProductStep — adjoining a list on disjoint inputs gives a list on
// the product whose cost dominates the sum. Only the inputs on the two
// supports matter, both before and after carrying them into the product.
var TermProductStep = termProductStepThm{family.Add(registry.ProofEntry{
	Name: "TermProductStep",
	Key:  "prop_94e03ea895547200",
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
			"∀w a:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C₁)",
			"probe_limit_context(U, K, ν, C₂)",
			"∀m:num. ¬(m ∈ N₁ ∧ m ∈ N₂)",
			"term_list_on(U, K, ν, p, C₂, Z, I, a, N₂, T, G, n)",
			"term_list_on(U, K, ν, p, C₁, Z, I, l, N₁, t, F, k)",
			"∀m:num. m ∈ N₂ ⇒ l(m) = a(m)",
			"∀m:num. m ∈ N₁ ∪ N₂ ⇒ w(m) = «inputs»(m)",
		},
		Conclusion: "probe_limit_context(U, K, ν, «product») ∧ " +
			"term_list_on(U, K, ν, p, «product», Z, I, w, N₁ ∪ N₂, «terms», «probes», n + k) ∧ " +
			"ultra_below(U, " +
			"    λi:D. " +
			"        term_list_cost(U, K, ν, p, C₂, Z, I, a, T, G, n, i) + " +
			"        term_list_cost(U, K, ν, p, C₁, Z, I, l, t, F, k, i), " +
			"    term_list_cost(U, K, ν, p, «product», Z, I, w, «terms», «probes», n + k))",
		Abbrev: Abbrev{
			{Name: "product", Text: "λi:D. cone_product(K(i), C₁(i), C₂(i))"},
			{Name: "keep", Text: "λi:D. λv:num. v"},
			{Name: "shift", Text: "λi:D. λv:num. C₁(i).arity + v"},
			{Name: "inputs", Text: "λr:num. " +
				"    COND(r ∈ N₁, probe_limit_carry(C₁, «keep», l(r)), probe_limit_carry(C₂, «shift», l(r)))"},
			{Name: "terms", Text: "λj:num. COND(j < n, T(j), t(j - n))"},
			{Name: "probes", Text: "λi:D. λj:num. COND(j < n, G(i, j), F(i, j - n))"},
		},
	},
		func(
			arg *Argument,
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
			w, a *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			system, left, right, disjoint, list2, list1, agree2, agreeUnion Fact,
		) {
			common := arg.Have(
				"Replace a by l on the C₂ prefix without changing its cost",
				"term_list_on(U, K, ν, p, C₂, Z, I, l, N₂, T, G, n) ∧ "+
					"term_list_cost(U, K, ν, p, C₂, Z, I, l, T, G, n) = "+
					"term_list_cost(U, K, ν, p, C₂, Z, I, a, T, G, n)",
				By(list2, agree2, TermListOnInputs.At(U, K, ν, p, C2, Z, I, a, N2, T, n, G, l)))
			second := arg.Conjuncts(
				common,
				"The C₂ prefix also uses the common assignment l",
				"Agreement on N₂ preserves its cost")
			blocks := arg.Conjuncts(
				GroupPremises(system, left, right, LimitProductExtensions.At(U, K, ν, p, C1, C2)),
				"The product is a limit context",
				"The first block keeps its coordinates",
				"The second block starts after the first")
			product := arg.TermAs[Fun[D, ConeContext[A]]]("«product»")
			keep := arg.TermAs[Fun2[D, Nat, Nat]]("«keep»")
			shift := arg.TermAs[Fun2[D, Nat, Nat]]("«shift»")
			joined := arg.Conjuncts(
				GroupPremises(system, blocks[1], blocks[2], second[0], list1, agreeUnion,
					TermJoinedInputs.At(
						U, K, ν, p, C1, C2, Z, I, l, N1, N2, t, F, k, T, G, n, product, keep, shift, w)),
				"The joined list admits w on the union",
				"Its cost equals the cost at the carried inputs")
			arg.Show(
				"Prepend the list from C₂ and bound the joint cost from below",
				SplitConj(
					Case(
						"The product supports the joined list",
						By(blocks[0], joined[0])),
					Case(
						"Use independence after replacing both costs by their values for l and its carries",
						Simp(Rev(second[1]), Fwd(joined[1])),
						By(
							system,
							left,
							right,
							disjoint,
							second[0],
							list1,
							TermIndependentCost.At(U, K, ν, p, C1, C2, Z, I, l, N1, N2, t, F, k, T, G, n)))))
		}),
})}
