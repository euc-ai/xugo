package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermFiniteProduct — any lower bound on the sum of the individual list
// costs holds for a single list on the product. Give the blocks disjoint
// inputs without changing their total cost, then adjoin them in order.
var TermFiniteProduct = termFiniteProductThm{family.Add(registry.ProofEntry{
	Name: "TermFiniteProduct",
	Key:  "prop_f2f7d83f159aed54",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀N:set(num). " +
			"∀Z:(P → num → D → group_ops(num)). " +
			"∀S:(P → num → prod(real, real)). " +
			"∀l:(P → num → D → (num → num) → num). " +
			"∀C:(P → D → cone_context(A)). " +
			"∀t:(P → num → gate_term(D)). " +
			"∀F:(P → D → num → cone_probe(A)). " +
			"∀n:(P → num). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀H:(D → cone_context(A)). " +
			"∀Y:(D → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, H)",
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"finite(N)",
			"∀b:P. " +
				"    b ∈ B ⇒ " +
				"    probe_limit_context(U, K, ν, C(b)) ∧ " +
				"    term_list_on(U, K, ν, p, C(b), Z(b), S(b), l(b), N, t(b), F(b), n(b))",
			"ultra_below(U, Y, «original»)",
		},
		Conclusion: "∃σ:(P → num → num). " +
			"∃W:(num → D → group_ops(num)). " +
			"∃J:(num → prod(real, real)). " +
			"∃u:(num → D → (num → num) → num). " +
			"∃ρ:(P → gate_term(D) → gate_term(D)). " +
			"    (∀b:P. ∀m:num. " +
			"        b ∈ B ∧ m ∈ N ⇒ W(σ(b, m)) = Z(b, m) ∧ J(σ(b, m)) = S(b, m) ∧ u(σ(b, m)) = l(b, m)) ∧ " +
			"    (∀b c:P. b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ ∀v:num. ¬(v ∈ image(σ(b), N) ∧ v ∈ image(σ(c), N))) ∧ " +
			"    (∀b:P. b ∈ B ⇒ «relabels»(σ(b), ρ(b)) ∧ «valid»(W, J, u, σ(b), ρ(b), b)) ∧ " +
			"    (∃E:(num → D → cone_context(A)). " +
			"    ∃a:(num → num → D → (num → num) → num). " +
			"    ∃R:(num → set(num)). " +
			"    ∃v:(num → num → gate_term(D)). " +
			"    ∃L:(num → D → num → cone_probe(A)). " +
			"    ∃k:(num → num). " +
			"        E(0) = H ∧ " +
			"        R(0) = ∅ ∧ " +
			"        k(0) = 0 ∧ " +
			"        a(0) = u ∧ " +
			"        «tables»(σ, ρ, E, a, R, v, L, k) ∧ " +
			"        probe_limit_context(U, K, ν, E(r)) ∧ " +
			"        term_list_on(U, K, ν, p, E(r), W, J, a(r), R(r), v(r), L(r), k(r)) ∧ " +
			"        ultra_below(U, Y, «cost»(W, J, E, a, v, L, k)))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "relabels", Text: "λh:(num → num). λg:(gate_term(D) → gate_term(D)). " +
				"    (∀m:num. g(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). " +
				"        g(term_map(α, X, I, v)) = term_map(α, X, I, g(v))) ∧ " +
				"    (∀v w:gate_term(D). g(term_sum(v, w)) = term_sum(g(v), g(w))) ∧ " +
				"    (∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). " +
				"        g(term_gate(β, X, I, v, w)) = term_gate(β, X, I, g(v), g(w)))"},
			{Name: "renamed", Text: "λg:(gate_term(D) → gate_term(D)). λb:P. λj:num. g(t(b, j))"},
			{Name: "before", Text: "λb:P. " +
				"    term_list_cost(U, K, ν, p, C(b), Z(b), S(b), l(b), t(b), F(b), n(b))"},
			{Name: "after", Text: "λW:(num → D → group_ops(num)). " +
				"λJ:(num → prod(real, real)). " +
				"λu:(num → D → (num → num) → num). " +
				"λρ:(P → gate_term(D) → gate_term(D)). " +
				"λb:P. " +
				"    term_list_cost(U, K, ν, p, C(b), W, J, u, «renamed»(ρ(b), b), F(b), n(b))"},
			{Name: "valid", Text: "λW:(num → D → group_ops(num)). " +
				"λJ:(num → prod(real, real)). " +
				"λu:(num → D → (num → num) → num). " +
				"λh:(num → num). " +
				"λg:(gate_term(D) → gate_term(D)). " +
				"λb:P. " +
				"    term_list_on(U, K, ν, p, C(b), W, J, u, image(h, N), «renamed»(g, b), F(b), n(b))"},
			{Name: "original", Text: "λi:D. Σ_{b∈B} «before»(b, i)"},
			{Name: "sum", Text: "λW:(num → D → group_ops(num)). " +
				"λJ:(num → prod(real, real)). " +
				"λu:(num → D → (num → num) → num). " +
				"λρ:(P → gate_term(D) → gate_term(D)). " +
				"λi:D. " +
				"    Σ_{b∈B} «after»(W, J, u, ρ, b, i)"},
			{Name: "advance", Text: "λσ:(P → num → num). " +
				"λρ:(P → gate_term(D) → gate_term(D)). " +
				"λE:(num → D → cone_context(A)). " +
				"λR:(num → set(num)). " +
				"λv:(num → num → gate_term(D)). " +
				"λL:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"λs:num. " +
				"    E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), C(δ(s), i))) ∧ " +
				"    R(suc(s)) = R(s) ∪ image(σ(δ(s)), N) ∧ " +
				"    k(suc(s)) = n(δ(s)) + k(s) ∧ " +
				"    v(suc(s)) = (λj:num. COND(j < n(δ(s)), ρ(δ(s), t(δ(s), j)), v(s, j - n(δ(s))))) ∧ " +
				"    L(suc(s)) = (λi:D. λj:num. COND(j < n(δ(s)), F(δ(s), i, j), L(s, i, j - n(δ(s)))))"},
			{Name: "joined", Text: "λE:(num → D → cone_context(A)). " +
				"λa:(num → num → D → (num → num) → num). " +
				"λR:(num → set(num)). " +
				"λs:num. " +
				"λm:num. " +
				"    COND(m ∈ R(s), " +
				"        probe_limit_carry(E(s), λi:D. λd:num. d, a(s, m)), " +
				"        probe_limit_carry(C(δ(s)), λi:D. λd:num. E(s, i).arity + d, a(s, m)))"},
			{Name: "tables", Text: "λσ:(P → num → num). " +
				"λρ:(P → gate_term(D) → gate_term(D)). " +
				"λE:(num → D → cone_context(A)). " +
				"λa:(num → num → D → (num → num) → num). " +
				"λR:(num → set(num)). " +
				"λv:(num → num → gate_term(D)). " +
				"λL:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"    (∀s:num. " +
				"        «advance»(σ, ρ, E, R, v, L, k, s) ∧ " +
				"        a(suc(s)) = λm:num. COND(m ∈ R(suc(s)), «joined»(E, a, R, s, m), a(s, m)))"},
			{Name: "cost", Text: "λW:(num → D → group_ops(num)). " +
				"λJ:(num → prod(real, real)). " +
				"λE:(num → D → cone_context(A)). " +
				"λa:(num → num → D → (num → num) → num). " +
				"λv:(num → num → gate_term(D)). " +
				"λL:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"    term_list_cost(U, K, ν, p, E(r), W, J, a(r), v(r), L(r), k(r))"},
		},
	},
		func(
			d *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			B *Expr[Set[P]],
			N *Expr[Set[Nat]],
			Z *Expr[Fun3[P, Nat, D, GroupOps[Nat]]],
			S *Arrow2[P, Nat, Prod[Real, Real]],
			l *Expr[Fun[P, Fun3[Nat, D, Fun[Nat, Nat], Nat]]],
			C *Arrow2[P, D, ConeContext[A]],
			t *Arrow2[P, Nat, GateTerm[D]],
			F *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
			n *Arrow[P, Nat],
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			H *Arrow[D, ConeContext[A]],
			Y *Arrow[D, Real],
			system, base, listing, injective, finiteN, lists, lower Fact,
		) {
			finiteB := d.Have(
				"The enumeration has finite image",
				"finite(B)",
				listing.Rw(),
				By(num_segment.FiniteBelowStrict, finite_set.FiniteImage))
			type groups = Fun2[Nat, D, GroupOps[Nat]]
			type sectors = Fun[Nat, Prod[Real, Real]]
			type reading = Fun3[Nat, D, Fun[Nat, Nat], Nat]
			type relabeling = Fun2[P, GateTerm[D], GateTerm[D]]
			σ, W, J, u, ρ, blocks := d.Unpack5As[Fun2[P, Nat, Nat], groups, sectors, reading, relabeling](
				GroupPremises(
					system, finiteB, finiteN, lists, TermDisjointCostSum.At(U, K, ν, p, B, N, Z, S, l, C, t, F, n)),
				"σ",
				"W",
				"J",
				"u",
				"ρ")
			d.Take(σ)
			d.Take(W)
			d.Take(J)
			d.Take(u)
			d.Take(ρ)
			data := d.Conjuncts(
				blocks,
				"Each input retains its group, sector and reading",
				"Distinct blocks use disjoint inputs",
				"Relabeling respects all constructors and preserves each list",
				"The total cost is unchanged along the ultrafilter")
			assignments, disjoint, relabeled, equal := data[0], data[1], data[2], data[3]
			factors := d.Have(
				"The relabeled lists are valid in their original contexts",
				"∀b:P. b ∈ B ⇒ probe_limit_context(U, K, ν, C(b)) ∧ «valid»(W, J, u, σ(b), ρ(b), b)",
				By(lists, relabeled))
			proper := d.Have(
				"The limit system uses an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			sum := d.TermAs[Fun[D, Real]]("«sum»(W, J, u, ρ)")
			bound := d.Have(
				"The sum over the relabeled lists still dominates Y",
				"ultra_below(U, Y, «sum»(W, J, u, ρ))",
				By(
					proper,
					lower,
					equal,
					probe_limit.UltraBelowRightOfEqual.At(U, Y, d.TermAs[Fun[D, Real]]("«original»"), sum)))

			type contexts = Fun2[Nat, D, ConeContext[A]]
			type carries = Fun[Nat, reading]
			type supports = Fun[Nat, Set[Nat]]
			type terms = Fun2[Nat, Nat, GateTerm[D]]
			type probes = Fun3[Nat, D, Nat, ConeProbe[A]]
			M := d.TermAs[Fun[P, Set[Nat]]]("λb:P. image(σ(b), N)")
			T := d.TermAs[Fun2[P, Nat, GateTerm[D]]]("λb:P. «renamed»(ρ(b), b)")
			E, a, R, v, L, start := d.Obtain5As[contexts, carries, supports, terms, probes](
				"Adjoin the disjoint blocks to the empty list on H",
				"∃E:(num → D → cone_context(A)). "+
					"∃a:(num → num → D → (num → num) → num). "+
					"∃R:(num → set(num)). "+
					"∃v:(num → num → gate_term(D)). "+
					"∃L:(num → D → num → cone_probe(A)). "+
					"    E(0) = H ∧ "+
					"    (∃k:(num → num). "+
					"        R(0) = ∅ ∧ "+
					"        k(0) = 0 ∧ "+
					"        a(0) = u ∧ "+
					"        «tables»(σ, ρ, E, a, R, v, L, k) ∧ "+
					"        probe_limit_context(U, K, ν, E(r)) ∧ "+
					"        term_list_on(U, K, ν, p, E(r), W, J, a(r), R(r), v(r), L(r), k(r)) ∧ "+
					"        ultra_below(U, «sum»(W, J, u, ρ), «cost»(W, J, E, a, v, L, k)))",
				By(
					system,
					base,
					listing,
					injective,
					disjoint,
					factors,
					TermProductExists.At(U, K, ν, p, B, δ, r, W, J, C, M, T, F, n, H, u)))
			initial := d.Conjuncts(
				start,
				"The product starts at H",
				"The lengths give a valid product list whose cost dominates the sum")
			k, product := d.UnpackAs[Fun[Nat, Nat]](initial[1], "k")
			d.Show(
				"Keep the input assignments and the product tables",
				SplitConj(
					Case(
						"The assignments and relabelings witness disjointness and validity",
						By(assignments, disjoint, relabeled)),
					Case(
						"Use the same product with the given lower bound",
						Derive(func(b *Argument) {
							b.Take(E)
							b.Take(a)
							b.Take(R)
							b.Take(v)
							b.Take(L)
							b.Take(k)
							cost := b.TermAs[Fun[D, Real]]("«cost»(W, J, E, a, v, L, k)")
							b.Show(
								"The product cost dominates the relabeled sum, which dominates Y",
								By(
									initial[0],
									product,
									proper,
									bound,
									probe_limit.UltraClassOrder.At(U, Y, sum, cost, b.TermAs[Real]("&0"))))
						}))))
		}),
})}
