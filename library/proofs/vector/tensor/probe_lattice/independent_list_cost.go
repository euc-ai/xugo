package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeListCostCongruence restricts both the attachment and the seed sum to the same prefix.
var ProbeListCostCongruence = probeListCostCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostCongruence",
	Key:  "prop_e40ec8a60176134a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{"∀i:num. i < k ⇒ F(i) = G(i)", "∀i:num. i < k ⇒ f(i) = g(i)"},
		Conclusion: "probe_list_cost(K, p, C, F, f, k) = probe_list_cost(K, p, C, G, g, k)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		k *Expr[Nat],
		agree Fact,
	) {
		seeds := a.Have(
			"The seed values agree term by term",
			"Σ_{i < k} probe_seed_value(K, p, F(i)) = Σ_{i < k} probe_seed_value(K, p, G(i))",
			By(
				agree,
				real_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < k}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. probe_seed_value(K, p, F(i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. probe_seed_value(K, p, G(i))"))))
		a.Show(
			"Both the context value and the seed correction agree",
			Simp(Fwd(ProbeListCostDef)),
			By(seeds, agree, At(ProbeListAttachCongruence, K, C, G, F, g, f, k)))
	}),
})}

// ProbeListProductCost — a shuffled list of independent readings on two factors
// costs the sum of the separate lists. Read the right factor first so its added
// variables lie beyond the left factor's original variables.
var ProbeListProductCost = probeListProductCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeListProductCost",
	Key:  "prop_f3710d0bb8defb55",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D E:cone_context(A). " +
			"∀F G B:(num → cone_probe(A)). " +
			"∀f g b:(num → (num → num) → num). " +
			"∀X Y Z:(num → group_ops(num)). " +
			"∀I J H:(num → prod(real, real)). " +
			"∀k l n:num. " +
			"∀σ:(num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"E = cone_product(K, C, D)",
			"n = k + l",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"∀i:num. i < l ⇒ probe_on(K, ν, Y(i), J(i), G(i)) ∧ probe_argument(D, Y(i), J(i), g(i))",
			"∀i:num. i < n ⇒ probe_on(K, ν, Z(i), H(i), B(i)) ∧ probe_argument(E, Z(i), H(i), b(i))",
			"∀i:num. i < n ⇒ σ(i) < n",
			"injective_on({i:num | i < n}, σ)",
			"∀i:num. i < k ⇒ B(σ(i)) = F(i) ∧ (∀x:(num → num). b(σ(i), x) = f(i, «old»(x)))",
			"∀i:num. " +
				"    i < l ⇒ B(σ(k + i)) = G(i) ∧ (∀x:(num → num). b(σ(k + i), x) = g(i, λj:num. x(C.arity + j)))",
		},
		Conclusion: "probe_list_cost(K, p, E, B, b, n) = " +
			"probe_list_cost(K, p, C, F, f, k) + probe_list_cost(K, p, D, G, g, l)",
		Abbrev: Abbrev{
			{Name: "sorted", Text: "λi:num. B(τ(i))"},
			{Name: "read", Text: "λi:num. b(τ(i))"},
			{Name: "initial", Text: "probe_list_attach(K, E, «sorted», «read», l)"},
			{Name: "extended", Text: "probe_list_attach(K, D, G, g, l)"},
			{Name: "together", Text: "cone_product(K, C, «extended»)"},
			{Name: "rest", Text: "λi:num. B(τ(l + i))"},
			{Name: "after", Text: "λi:num. λx:(num → num). " +
				"    b(τ(l + i), cone_assignment_pull(E.arity, λj:num. j, x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		rotate := ctx.Lemma(Statement{
			Binders: "∀k l n:num. ∀σ τ:(num → num).",
			Hypotheses: []string{
				"n = k + l",
				"∀i:num. i < n ⇒ σ(i) < n",
				"injective_on({i:num | i < n}, σ)",
				"τ = (λi:num. σ(COND(i < l, k + i, i - l)))",
			},
			Conclusion: "(∀i:num. i < n ⇒ τ(i) < n) ∧ injective_on({i:num | i < n}, τ)",
		}, func(a *Argument, k, l, n *Expr[Nat], σ, τ *Arrow[Nat, Nat], total, bounds, inj, rule Fact) {
			a.Do(rule.Rw(), SplitConj(
				Case(
					"The two rotated blocks stay within the list",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						inside := b.Assume()
						b.Show(
							"Apply the bound on the original indices",
							ByArith(bounds.At(b.TermAs[Nat]("COND(i < l, k + i, i - l)")), inside, total))
					})),
				Case(
					"The rotated blocks are disjoint",
					Derive(func(b *Argument) {
						unique := b.Unfolded(inj, functions.InjectiveOnDef)
						b.Do(Unfold(functions.InjectiveOnDef))
						b.FixAs[Nat]("x")
						b.FixAs[Nat]("y")
						guard := b.Assume()
						b.Show(
							"Equal images force equal rotated indices and then equal indices",
							ByArith(
								unique.At(b.TermAs[Nat]("COND(x < l, k + x, x - l)"), b.TermAs[Nat]("COND(y < l, k + y, y - l)")),
								total,
								guard))
					})),
			))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D, E *Expr[ConeContext[A]],
			F, G, B *Arrow[Nat, ConeProbe[A]],
			f, g, b *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X, Y, Z *Arrow[Nat, GroupOps[Nat]],
			I, J, H *Arrow[Nat, Prod[Real, Real]],
			k, l, n *Expr[Nat],
			σ *Arrow[Nat, Nat],
			functional, left, right, product, total, validF, validG, validB, bounds, inj, fromF, fromG Fact,
		) {
			both := a.Have(
				"The product of the two contexts is a context",
				"cone_context_on(K, ν, E)",
				By(product, functional, left, right, cone_product.ConeValueProduct.At(K, ν, p, C, D)))
			τ, rule := a.LetAs[Fun[Nat, Nat]]("τ", "λi:num. σ(COND(i < l, k + i, i - l))")
			permutation := a.Have(
				"Rotate the two independent lists",
				"(∀i:num. i < n ⇒ τ(i) < n) ∧ injective_on({i:num | i < n}, τ)",
				By(total, bounds, inj, rule, At(rotate, k, l, n, σ, τ)))
			reordered := a.Have(
				"Read the right block first",
				"probe_list_cost(K, p, E, B, b, n) = probe_list_cost(K, p, E, «sorted», «read», n)",
				By(
					validB,
					permutation,
					both,
					functional,
					ProbeListCostOrder.At(K, ν, p, E, B, b, Z, H, n, τ, n),
					nat_order.LessEqRefl))
			prefix := a.Have(
				"The first block consists of the right probes",
				"∀i:num. i < l ⇒ B(τ(i)) = G(i)",
				rule.Rw(),
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					inside := d.Assume()
					d.Show(
						"Use the right index of the shuffle",
						By(inside, fromG.At(i)))
				}))
			rightReading := a.Have(
				"Each reads only the right variables",
				"∀i:num. i < l ⇒ ∀x:(num → num). b(τ(i), x) = g(i, λj:num. x(C.arity + j))",
				rule.Rw(),
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					inside := d.Assume()
					d.Show(
						"Use the right arguments of the shuffle",
						By(Normalized, inside, fromG.At(i)))
				}))
			later := a.Have(
				"The remaining indices are the left indices",
				"∀i:num. τ(l + i) = σ(i)",
				rule.Rw(),
				StripQuant(),
				ByArith())
			suffix := a.Have(
				"The remaining probes are the left probes",
				"∀i:num. i < k ⇒ B(τ(l + i)) = F(i)",
				Simp(Fwd(later)),
				By(fromF))
			leftReading := a.Have(
				"Trimming to the original product preserves the left variables",
				"∀i:num. i < k ⇒ ∀x:(num → num). «after»(i, x) = f(i, «old»(x))",
				Simp(Fwd(later)),
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					inside := d.Assume()
					d.FixAs[Fun[Nat, Nat]]("x")
					trim := d.Have(
						"The left variables precede every new variable",
						"«old»(cone_assignment_pull(E.arity, λj:num. j, x)) = «old»(x)",
						product.Rw(),
						Simp(Fwd(cone_product.ConeProductDef), Fwd(cone_context.ConeAssignmentPullDef)),
						Funext(),
						StripQuant(),
						ByArith())
					d.Show(
						"Apply the shuffled argument to the trimmed assignment",
						trim.RwRev(),
						By(inside, fromF.At(i)))
				}))
			sorted := a.TermAs[Fun[Nat, ConeProbe[A]]]("«sorted»")
			read := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»")
			initial := a.TermAs[ConeContext[A]]("«initial»")
			extended := a.TermAs[ConeContext[A]]("«extended»")
			rest := a.TermAs[Fun[Nat, ConeProbe[A]]]("«rest»")
			after := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«after»")
			attached := a.Have(
				"Only the right probes have been attached",
				"«initial» = probe_list_attach(K, cone_product(K, C, D), G, «read», l)",
				By(prefix, product, At(ProbeListAttachCongruence, K, E, G, sorted, read, read, l)))
			firstCost := a.Have(
				"Replace the prefix by the right probes",
				"probe_list_cost(K, p, E, «sorted», «read», l) = "+
					"probe_list_cost(K, p, cone_product(K, C, D), G, «read», l)",
				By(prefix, product, At(ProbeListCostCongruence, K, p, E, sorted, G, read, read, l)))
			lastCost := a.Have(
				"Replace the suffix by the left probes",
				"probe_list_cost(K, p, «initial», «rest», «after», k) = "+
					"probe_list_cost(K, p, «initial», F, «after», k)",
				By(suffix, At(ProbeListCostCongruence, K, p, initial, rest, F, after, after, k)))
			rightCost := a.Have(
				"The left factor does not affect the right readings",
				"probe_list_cost(K, p, cone_product(K, C, D), G, «read», l) = probe_list_cost(K, p, D, G, g, l)",
				By(
					functional,
					left,
					right,
					validG,
					rightReading,
					ProbeListCostProductRight.At(K, ν, p, C, D, G, g, read, Y, J, l)))
			valuation := a.Have(
				"The functional uses an ultrametric valuation",
				"ultrametric_log_abs(K, ν)",
				By(functional, tensor_functional.TensorFunctionalValuation.At(K, ν, p)))
			validExtended := a.Have(
				"The extended right context is valid",
				"cone_context_on(K, ν, «extended»)",
				By(valuation, right, validG, ProbeListExtension.At(K, ν, D, G, g, Y, J, l)))
			agreement := a.Have(
				"The prefix gives the product with the extended right context on all assignments",
				"«initial».arity = «together».arity ∧ "+
					"«initial».alphabet = «together».alphabet ∧ "+
					"«initial».sector = «together».sector ∧ "+
					"«initial».legs = «together».legs ∧ "+
					"«initial».site = «together».site ∧ "+
					"(∀x:(num → num). x ∈ cone_assignments(«together») ⇒ «initial».body(x) = «together».body(x))",
				attached.Rw(),
				By(
					valuation,
					left,
					right,
					validG,
					rightReading,
					ProbeListProductRight.At(K, ν, C, D, G, g, read, Y, J, l)))
			leftCost := a.Have(
				"The extended right factor does not affect the left readings",
				"probe_list_cost(K, p, «initial», F, «after», k) = probe_list_cost(K, p, C, F, f, k)",
				By(
					functional,
					left,
					validExtended,
					agreement,
					validF,
					leftReading,
					At(ProbeListCostProductLeft, K, ν, p, C, extended, initial, F, f, after, X, I, k)))
			length := a.Have(
				"The two blocks still exhaust the list",
				"n = l + k",
				ByArith(total))
			split := a.Have(
				"Split after the right readings",
				"probe_list_cost(K, p, E, «sorted», «read», l + k) = "+
					"probe_list_cost(K, p, E, «sorted», «read», l) + "+
					"probe_list_cost(K, p, «initial», «rest», «after», k)",
				By(ProbeListCostSplit.At(K, p, E, sorted, read, l, k)))
			a.Show(
				"Add the two independent costs",
				ByArith(length, reordered, firstCost, split, rightCost, leftCost, lastCost))
		})
	}),
})}
