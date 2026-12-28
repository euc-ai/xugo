package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProductExists — start with an empty list on H and adjoin the blocks
// in enumeration order. Disjointness keeps each block's inputs intact
// until its turn, so the product list costs at least the sum of their costs.
var TermProductExists = termProductExistsThm{family.Add(registry.ProofEntry{
	Name: "TermProductExists",
	Key:  "prop_f20856cb65982f89",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀C:(P → D → cone_context(A)). " +
			"∀M:(P → set(num)). " +
			"∀T:(P → num → gate_term(D)). " +
			"∀G:(P → D → num → cone_probe(A)). " +
			"∀n:(P → num). " +
			"∀H:(D → cone_context(A)). " +
			"∀u:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, H)",
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"∀b c:P. b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ ∀m:num. ¬(m ∈ M(b) ∧ m ∈ M(c))",
			"∀b:P. b ∈ B ⇒ «factor»(u, b)"},
		Conclusion: "∃E:(num → D → cone_context(A)). " +
			"∃l:(num → num → D → (num → num) → num). " +
			"∃N:(num → set(num)). " +
			"∃t:(num → num → gate_term(D)). " +
			"∃F:(num → D → num → cone_probe(A)). " +
			"∃k:(num → num). " +
			"    E(0) = H ∧ " +
			"    N(0) = ∅ ∧ " +
			"    k(0) = 0 ∧ " +
			"    l(0) = u ∧ " +
			"    «tables»(E, l, N, t, F, k) ∧ " +
			"    «result»(E, l, N, t, F, k, u)",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "factor", Text: "λa:(num → D → (num → num) → num). λb:P. " +
				"    probe_limit_context(U, K, ν, C(b)) ∧ " +
				"    term_list_on(U, K, ν, p, C(b), Z, I, a, M(b), T(b), G(b), n(b))"},
			{Name: "advance", Text: "λE:(num → D → cone_context(A)). " +
				"λN:(num → set(num)). " +
				"λt:(num → num → gate_term(D)). " +
				"λF:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"λs:num. " +
				"    E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), C(δ(s), i))) ∧ " +
				"    N(suc(s)) = N(s) ∪ M(δ(s)) ∧ " +
				"    k(suc(s)) = n(δ(s)) + k(s) ∧ " +
				"    t(suc(s)) = (λj:num. COND(j < n(δ(s)), T(δ(s), j), t(s, j - n(δ(s))))) ∧ " +
				"    F(suc(s)) = (λi:D. λj:num. COND(j < n(δ(s)), G(δ(s), i, j), F(s, i, j - n(δ(s)))))"},
			{Name: "joined", Text: "λE:(num → D → cone_context(A)). " +
				"λl:(num → num → D → (num → num) → num). " +
				"λN:(num → set(num)). " +
				"λs:num. " +
				"λm:num. " +
				"    COND(m ∈ N(s), " +
				"        probe_limit_carry(E(s), λi:D. λv:num. v, l(s, m)), " +
				"        probe_limit_carry(C(δ(s)), λi:D. λv:num. E(s, i).arity + v, l(s, m)))"},
			{Name: "tables", Text: "λE:(num → D → cone_context(A)). " +
				"λl:(num → num → D → (num → num) → num). " +
				"λN:(num → set(num)). " +
				"λt:(num → num → gate_term(D)). " +
				"λF:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"    (∀s:num. " +
				"        «advance»(E, N, t, F, k, s) ∧ " +
				"        l(suc(s)) = λm:num. COND(m ∈ N(suc(s)), «joined»(E, l, N, s, m), l(s, m)))"},
			{Name: "fresh", Text: "λl:(num → num → D → (num → num) → num). λN:(num → set(num)). λs:num. " +
				"    (∀m:num. ¬(m ∈ N(s) ∧ m ∈ M(δ(s)))) ∧ (∀m:num. m ∈ M(δ(s)) ⇒ l(s, m) = l(0, m))"},
			{Name: "result", Text: "λE:(num → D → cone_context(A)). " +
				"λl:(num → num → D → (num → num) → num). " +
				"λN:(num → set(num)). " +
				"λt:(num → num → gate_term(D)). " +
				"λF:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"λa:(num → D → (num → num) → num). " +
				"    probe_limit_context(U, K, ν, E(r)) ∧ " +
				"    term_list_on(U, K, ν, p, E(r), Z, I, l(r), N(r), t(r), F(r), k(r)) ∧ " +
				"    ultra_below(U, " +
				"        λi:D. Σ_{b∈B} term_list_cost(U, K, ν, p, C(b), Z, I, a, T(b), G(b), n(b), i), " +
				"        term_list_cost(U, K, ν, p, E(r), Z, I, l(r), t(r), F(r), k(r)))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			B *Expr[Set[P]],
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			C *Arrow2[P, D, ConeContext[A]],
			M *Arrow2[P, Nat, Bool],
			T *Arrow2[P, Nat, GateTerm[D]],
			G *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
			n *Arrow[P, Nat],
			H *Arrow[D, ConeContext[A]],
			u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			system, base, listing, injective, disjoint, factors Fact,
		) {
			type contexts = Fun2[Nat, D, ConeContext[A]]
			type carries = Fun[Nat, Fun3[Nat, D, Fun[Nat, Nat], Nat]]
			type supports = Fun[Nat, Set[Nat]]
			type terms = Fun2[Nat, Nat, GateTerm[D]]
			type probes = Fun3[Nat, D, Nat, ConeProbe[A]]
			E, l, N, t, F, start := a.Obtain5As[contexts, carries, supports, terms, probes](
				"Build the product tables starting at H",
				"∃E:(num → D → cone_context(A)). "+
					"∃l:(num → num → D → (num → num) → num). "+
					"∃N:(num → set(num)). "+
					"∃t:(num → num → gate_term(D)). "+
					"∃F:(num → D → num → cone_probe(A)). "+
					"    E(0) = H ∧ (∃k:(num → num). N(0) = ∅ ∧ k(0) = 0 ∧ l(0) = u ∧ «tables»(E, l, N, t, F, k))",
				By(TermProductTables.At(K, δ, C, M, T, G, n, H, u)))
			data := a.Conjuncts(
				start,
				"The initial context is H",
				"The list lengths satisfy the recurrences")
			k, tables := a.UnpackAs[Fun[Nat, Nat]](data[1])
			rows := a.Conjuncts(
				tables,
				"No inputs have been used",
				"The initial list has length zero",
				"All inputs start at u",
				"The tables adjoin the next block at every step")
			empty, zero, inputs, recursion := rows[0], rows[1], rows[2], rows[3]
			a.Take(E)
			a.Take(l)
			a.Take(N)
			a.Take(t)
			a.Take(F)
			a.Take(k)

			initial := a.Have(
				"The initial list has neither inputs nor terms to check",
				"term_list_on(U, K, ν, p, E(0), Z, I, l(0), N(0), t(0), F(0), k(0))",
				Simp(Fwd(TermListOnDef), Fwd(empty), Fwd(zero)),
				SplitConj(Case(
					"No input belongs to the empty set",
					BySets(Normalized)), Case(
					"No term index lies below zero",
					ByArith(Normalized))))
			untouched := a.Have(
				"Each step preserves inputs outside the enlarged set",
				"∀q:num. N(suc(q)) = N(q) ∪ M(δ(q)) ∧ (∀m:num. m ∉ N(suc(q)) ⇒ l(suc(q), m) = l(q, m))",
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					b.Show(
						"The support grows by one block and the carry leaves every other input unchanged",
						By(recursion.At(q)))
				}))
			step := a.Have(
				"The new block enters with its original inputs and the two supports carry into the product",
				Statement{
					Binders:    "∀s:num.",
					Hypotheses: []string{"s < r"},
					Conclusion: "«fresh»(l, N, s) ∧ " +
						"«advance»(E, N, t, F, k, s) ∧ " +
						"(∀m:num. m ∈ N(s) ∪ M(δ(s)) ⇒ l(suc(s), m) = «joined»(E, l, N, s, m))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Nat]("s")
					within := b.Assume()
					fresh := b.Have(
						"All inputs of this block are still unused",
						"«fresh»(l, N, s)",
						By(
							listing,
							injective,
							disjoint,
							empty,
							untouched,
							within,
							TermProductUnusedInputs.At(B, δ, r, M, N, l, s)))
					b.Show(
						"Restrict the recurrence to the combined support",
						SplitConj(Case(
							"Adjoin the fresh block with its terms and probes",
							By(fresh, recursion.At(s))), Case(
							"On the union the carry takes the branch for active inputs",
							By(recursion.At(s)))))
				}))
			context := a.Have(
				"The product starts in a limit context",
				"probe_limit_context(U, K, ν, E(0))",
				Simp(Fwd(data[0])),
				By(base))
			blocks := a.Have(
				"Every block is valid for the initial inputs",
				"∀b:P. b ∈ B ⇒ «factor»(l(0), b)",
				Simp(Fwd(inputs)),
				By(factors))
			product := a.Have(
				"Folding the blocks gives a valid list whose cost dominates their sum",
				"«result»(E, l, N, t, F, k, l(0))",
				By(
					system,
					listing,
					injective,
					context,
					initial,
					blocks,
					step,
					TermProductFold.At(U, K, ν, p, B, δ, r, Z, I, E, C, l, N, M, t, T, F, G, k, n)))
			a.Show(
				"Read the sum of block costs at the given inputs",
				product.Simp(Fwd(inputs)),
				By(data[0], tables, product))
		}),
})}
