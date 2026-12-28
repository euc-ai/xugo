// fresh_product.go — products of fresh contexts: the product of two fresh
// contexts over a field is the fresh context on the concatenated alphabets and
// sectors, the finite product of term lists on fresh contexts over a probe
// limit system, and the iterated product of fresh blocks identified as one
// fresh context on the concatenated coordinates.

package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshContextProduct — the product of two fresh contexts over a field is the
// fresh context whose coordinates are those of the first block followed by
// those of the second: the product's body juxtaposes the two site words, and
// since the first word is padded beyond its block, the juxtaposition law
// reads the combined word on the concatenated label sets and letters.
var FreshContextProduct = freshContextProductThm{family.Add(registry.ProofEntry{
	Name: "FreshContextProduct",
	Key:  "prop_85dcb2e72d783021",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m₁ m₂:num. " +
			"∀α₁ α₂:(num → set(num)). " +
			"∀S₁ S₂:(num → prod(real, real)).",
		Hypotheses: []string{
			"field_on(K)",
		},
		Conclusion: "cone_product(K, fresh_context(K, m₁, α₁, S₁), fresh_context(K, m₂, α₂, S₂)) = " +
			"fresh_context(K, " +
			"    m₁ + m₂, " +
			"    λi:num. COND(i < m₁, α₁(i), α₂(i - m₁)), " +
			"    λi:num. COND(i < m₁, S₁(i), S₂(i - m₁)))",
		Abbrev: Abbrev{
			{Name: "L₁", Text: "λj:num. " +
				"    COND(j < m₁, {number_label(a):num → num | a:num | a ∈ α₁(j)}, {λk:num. 0})"},
			{Name: "L₂", Text: "λj:num. " +
				"    COND(j < m₂, {number_label(a):num → num | a:num | a ∈ α₂(j)}, {λk:num. 0})"},
			{Name: "L", Text: "λj:num. " +
				"    COND(j < m₁ + m₂, " +
				"        {number_label(a):num → num | a:num | a ∈ COND(j < m₁, α₁(j), α₂(j - m₁))}, " +
				"        {λk:num. 0})"},
			{Name: "u₁", Text: "λx:(num → num). λj:num. " +
				"    COND(j < m₁, number_label(COND(j < m₁, x(j), 0)), λk:num. 0)"},
			{Name: "u₂", Text: "λx:(num → num). λj:num. COND(j < m₂, number_label(x(m₁ + j)), λk:num. 0)"},
			{Name: "u", Text: "λx:(num → num). λj:num. COND(j < m₁ + m₂, number_label(x(j)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		m1, m2 *Expr[Nat],
		α1, α2 *Arrow2[Nat, Nat, Bool],
		S1, S2 *Arrow[Nat, Prod[Real, Real]],
		isField field.FieldFact[on.K],
	) {
		a.Do(Simp(
			Fwd(convolution_window.FreshContextDef),
			Fwd(cone_product.ConeProductDef),
			Fwd(cone_context.ConeArityDef),
			Fwd(cone_context.ConeAlphabetDef),
			Fwd(cone_context.ConeSectorDef),
			Fwd(cone_context.ConeLegsDef),
			Fwd(cone_context.ConeSiteDef),
			Fwd(cone_context.ConeBodyDef)))
		labels := a.Have(
			"The label sets of the juxtaposed word are those of the combined alphabet",
			"(λj:num. COND(j < m₁, «L₁»(j), «L₂»(j - m₁))) = «L»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Fix()
				b.Cases(b.TermAs[Bool]("j < m₁"))
				b.When(
					"A coordinate of the first block reads the first alphabet on both sides",
					func(c *Argument, first Fact) {
						c.Show(
							"The coordinate lies below the combined arity",
							ByArith(first))
					})
				b.Otherwise(
					"A coordinate beyond the first block reads the second alphabet at the shifted index",
					func(c *Argument, second Fact) {
						c.Show(
							"Both sides shift the coordinate by the first arity",
							ByArith(second))
					})
			}))
		letters := a.Have(
			"The letters of the juxtaposed word are those of the combined assignment",
			"∀x:(num → num). (λj:num. COND(j < m₁, «u₁»(x, j), «u₂»(x, j - m₁))) = «u»(x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.Do(Funext())
				b.FixAs[Nat]("j")
				b.Fix()
				b.Cases(b.TermAs[Bool]("j < m₁"))
				b.When(
					"A coordinate of the first block reads the assignment there",
					func(c *Argument, first Fact) {
						c.Show(
							"The coordinate lies below the combined arity",
							ByArith(first))
					})
				b.Otherwise(
					"A coordinate beyond the first block reads the assignment shifted back and forth",
					func(c *Argument, second Fact) {
						c.Show(
							"Shifting by the first arity and back returns the coordinate",
							ByArith(second))
					})
			}))
		body := a.Have(
			"The body of the product is the body of the combined fresh context",
			"∀x:(num → num). "+
				"    site_juxtapose(field_ring(K), "+
				"        m₁, "+
				"        site_word(field_ring(K), «L₁», «u₁»(x)), "+
				"        site_word(field_ring(K), «L₂», «u₂»(x))) = "+
				"    site_word(field_ring(K), «L», «u»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				padded := b.Have(
					"The first word is padded beyond its block",
					"∀j:num. m₁ ≤ j ⇒ «u₁»(x, j) = λk:num. 0",
					ByArith())
				b.Show(
					"Juxtapose the two words and read the combined labels and letters",
					By(
						labels,
						letters.At(x),
						padded,
						tensor_family.SiteJuxtaposeWords.Read(field.RingOn.Read(isField)).At(
							m1,
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«L₁»"),
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«L₂»"),
							b.TermAs[Op[Nat]]("«u₁»(x)"),
							b.TermAs[Op[Nat]]("«u₂»(x)"))))
			}))
		a.Show(
			"The six components of the two records agree",
			By(body, cone_context.ConeContextData.Inj))
	}),
})}

// FreshBlocksProduct — the finite product of term lists on fresh contexts over
// one family of fields: each block's fresh context, like the empty fresh
// context the product starts from, is a probe limit context, which is all the
// general finite product asks beyond the block data; the product's labels,
// tables and cost bound are those of the general product.
var FreshBlocksProduct = freshBlocksProductThm{family.Add(registry.ProofEntry{
	Name: "FreshBlocksProduct",
	Key:  "prop_8285a80e11128d04",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀d:num. " +
			"∀Q:(P → num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀Z:(P → num → D → group_ops(num)). " +
			"∀S:(P → num → prod(real, real)). " +
			"∀l:(P → num → D → (num → num) → num). " +
			"∀t:(P → num → gate_term(D)). " +
			"∀F:(P → D → num → cone_probe(A)). " +
			"∀n:(P → num). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀Y:(D → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"∀j:num. j < d ⇒ fst(I(j)) < snd(I(j))",
			"∀b:P. " +
				"    b ∈ B ⇒ " +
				"    (∀j:num. j < d ⇒ finite(Q(b, j)) ∧ Q(b, j) ≠ ∅) ∧ " +
				"    term_list_on(U, K, ν, p, «fresh»(b), Z(b), S(b), l(b), «active», t(b), F(b), n(b))",
			"ultra_below(U, Y, «original»)",
		},
		Conclusion: "∃σ:(P → num → num). " +
			"∃W:(num → D → group_ops(num)). " +
			"∃J:(num → prod(real, real)). " +
			"∃u:(num → D → (num → num) → num). " +
			"∃ρ:(P → gate_term(D) → gate_term(D)). " +
			"    (∀b:P. ∀m:num. " +
			"        b ∈ B ∧ m ∈ «active» ⇒ " +
			"        W(σ(b, m)) = Z(b, m) ∧ J(σ(b, m)) = S(b, m) ∧ u(σ(b, m)) = l(b, m)) ∧ " +
			"    (∀b c:P. " +
			"        b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ " +
			"        ∀v:num. ¬(v ∈ image(σ(b), «active») ∧ v ∈ image(σ(c), «active»))) ∧ " +
			"    (∀b:P. b ∈ B ⇒ «relabels»(σ(b), ρ(b)) ∧ «valid»(W, J, u, σ(b), ρ(b), b)) ∧ " +
			"    (∃E:(num → D → cone_context(A)). " +
			"    ∃a:(num → num → D → (num → num) → num). " +
			"    ∃R:(num → set(num)). " +
			"    ∃v:(num → num → gate_term(D)). " +
			"    ∃L:(num → D → num → cone_probe(A)). " +
			"    ∃k:(num → num). " +
			"        E(0) = «empty» ∧ " +
			"        R(0) = ∅ ∧ " +
			"        k(0) = 0 ∧ " +
			"        a(0) = u ∧ " +
			"        «tables»(σ, ρ, E, a, R, v, L, k) ∧ " +
			"        probe_limit_context(U, K, ν, E(r)) ∧ " +
			"        term_list_on(U, K, ν, p, E(r), W, J, a(r), R(r), v(r), L(r), k(r)) ∧ " +
			"        ultra_below(U, Y, «cost»(W, J, E, a, v, L, k)))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "active", Text: "{j:num | j < d}"},
			{Name: "fresh", Text: "λb:P. λi:D. fresh_context(K(i), d, Q(b), I)"},
			{Name: "empty", Text: "λi:D. fresh_context(K(i), 0, λj:num. {0}, I)"},
			{Name: "relabels", Text: "λh:(num → num). λg:(gate_term(D) → gate_term(D)). " +
				"    (∀m:num. g(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I₀:prod(real, real). ∀v:gate_term(D). " +
				"        g(term_map(α, X, I₀, v)) = term_map(α, X, I₀, g(v))) ∧ " +
				"    (∀v w:gate_term(D). g(term_sum(v, w)) = term_sum(g(v), g(w))) ∧ " +
				"    (∀β:(D → num → num → num). " +
				"    ∀X:(D → group_ops(num)). " +
				"    ∀I₀:prod(real, real). " +
				"    ∀v w:gate_term(D). " +
				"        g(term_gate(β, X, I₀, v, w)) = term_gate(β, X, I₀, g(v), g(w)))"},
			{Name: "renamed", Text: "λg:(gate_term(D) → gate_term(D)). λb:P. λj:num. g(t(b, j))"},
			{Name: "before", Text: "λb:P. " +
				"    term_list_cost(U, K, ν, p, «fresh»(b), Z(b), S(b), l(b), t(b), F(b), n(b))"},
			{Name: "valid", Text: "λW:(num → D → group_ops(num)). " +
				"λJ:(num → prod(real, real)). " +
				"λu:(num → D → (num → num) → num). " +
				"λh:(num → num). " +
				"λg:(gate_term(D) → gate_term(D)). " +
				"λb:P. " +
				"    term_list_on(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh»(b), " +
				"        W, " +
				"        J, " +
				"        u, " +
				"        image(h, «active»), " +
				"        «renamed»(g, b), " +
				"        F(b), " +
				"        n(b))"},
			{Name: "original", Text: "λi:D. Σ_{b∈B} «before»(b, i)"},
			{Name: "advance", Text: "λσ:(P → num → num). " +
				"λρ:(P → gate_term(D) → gate_term(D)). " +
				"λE:(num → D → cone_context(A)). " +
				"λR:(num → set(num)). " +
				"λv:(num → num → gate_term(D)). " +
				"λL:(num → D → num → cone_probe(A)). " +
				"λk:(num → num). " +
				"λs:num. " +
				"    E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), «fresh»(δ(s), i))) ∧ " +
				"    R(suc(s)) = R(s) ∪ image(σ(δ(s)), «active») ∧ " +
				"    k(suc(s)) = n(δ(s)) + k(s) ∧ " +
				"    v(suc(s)) = (λj:num. COND(j < n(δ(s)), ρ(δ(s), t(δ(s), j)), v(s, j - n(δ(s))))) ∧ " +
				"    L(suc(s)) = (λi:D. λj:num. COND(j < n(δ(s)), F(δ(s), i, j), L(s, i, j - n(δ(s)))))"},
			{Name: "joined", Text: "λE:(num → D → cone_context(A)). " +
				"λa:(num → num → D → (num → num) → num). " +
				"λR:(num → set(num)). " +
				"λs:num. " +
				"λm:num. " +
				"    COND(m ∈ R(s), " +
				"        probe_limit_carry(E(s), λi:D. λz:num. z, a(s, m)), " +
				"        probe_limit_carry(«fresh»(δ(s)), λi:D. λz:num. E(s, i).arity + z, a(s, m)))"},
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
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		B *Expr[Set[P]],
		d *Expr[Nat],
		Q *Expr[Fun3[P, Nat, Nat, Bool]],
		I *Arrow[Nat, Prod[Real, Real]],
		Z *Expr[Fun3[P, Nat, D, GroupOps[Nat]]],
		S *Arrow2[P, Nat, Prod[Real, Real]],
		l Term,
		t *Arrow2[P, Nat, GateTerm[D]],
		F *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
		n *Arrow[P, Nat],
		δ *Arrow[Nat, P],
		r *Expr[Nat],
		Y *Arrow[D, Real],
		system, listed, injective, intervals, blocks, bound Fact,
	) {
		contexts := a.Have(
			"Each block's fresh context is a probe limit context",
			"∀b:P. b ∈ B ⇒ probe_limit_context(U, K, ν, «fresh»(b))",
			Derive(func(c *Argument) {
				block := c.FixAs[P]("b")
				inside := c.Assume()
				c.Show(
					"Its alphabets are finite and inhabited and its sectors have positive width",
					By(
						inside,
						blocks.At(block),
						intervals,
						system,
						FreshLimitContext.At(U, K, ν, p, d, c.TermAs[Fun2[Nat, Nat, Bool]]("Q(b)"), I)))
			}))
		empty := a.Have(
			"The fresh context with no coordinates is a probe limit context",
			"probe_limit_context(U, K, ν, «empty»)",
			ByArith(
				system,
				FreshLimitContext.At(
					U, K, ν, p, a.TermAs[Nat]("0"), a.TermAs[Fun2[Nat, Nat, Bool]]("λj:num. {0}"), I)))
		a.Show(
			"Form the finite product of the blocks from the empty context",
			By(
				system,
				empty,
				listed,
				injective,
				blocks,
				contexts,
				bound,
				num_segment.FiniteBelowStrict.At(d),
				At(
					term_circuit.TermFiniteProduct.Inst(
						TypeBinder.BindA[A](), TypeBinder.BindD[D](), TypeBinder.BindP[P]()),
					U,
					K,
					ν,
					p,
					B,
					a.TermAs[Set[Nat]]("«active»"),
					Z,
					S,
					l,
					a.TermAs[Fun2[P, D, ConeContext[A]]]("«fresh»"),
					t,
					F,
					n,
					δ,
					r,
					a.TermAs[Fun[D, ConeContext[A]]]("«empty»"),
					Y)))
	}),
})}

// FreshProductFold — the iterated product of r fresh blocks of d coordinates,
// each block over the field at its index and appended to the product of the
// blocks before it, is one fresh context on r·d coordinates wherever the
// index carries a field; the coordinate h of the product belongs to the
// block h div d at its position h rem d. Induction on r: the empty product is
// the fresh context with no coordinates, and appending a block multiplies two
// fresh contexts, which FreshContextProduct reads as one.
var FreshProductFold = freshProductFoldThm{family.Add(registry.ProofEntry{
	Name: "FreshProductFold",
	Key:  "prop_9a9e939630a1dc81",
	Build: family.Theorem(Statement{
		Binders: "∀K:(D → field_ops(A)). " +
			"∀d:num. " +
			"∀Q:(num → num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀E:(num → D → cone_context(A)). " +
			"∀r:num.",
		Hypotheses: []string{
			"E(0) = (λi:D. fresh_context(K(i), 0, λj:num. {0}, I))",
			"∀s:num. s < r ⇒ E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), fresh_context(K(i), d, Q(s), I)))",
		},
		Conclusion: "∃Q₁:(num → set(num)). ∃I₁:(num → prod(real, real)). " +
			"    (∀i:D. field_on(K(i)) ⇒ E(r, i) = fresh_context(K(i), r * d, Q₁, I₁)) ∧ " +
			"    (∀h:num. h < r * d ⇒ Q₁(h) = Q(div(h, d), rem(h, d)) ∧ I₁(h) = I(rem(h, d)))",
	}, func(
		a *Argument,
		K *Arrow[D, FieldOps[A]],
		d *Expr[Nat],
		Q *Expr[Fun3[Nat, Nat, Nat, Bool]],
		I *Arrow[Nat, Prod[Real, Real]],
		E *Arrow[Nat, Fun[D, ConeContext[A]]],
		start Fact,
	) {
		r := a.Binder("r")
		a.Induct(r)
		a.Base(
			"With no block the product is the fresh context with no coordinates",
			func(b *Argument) {
				b.Assume()
				b.Take(b.TermAs[Fun2[Nat, Nat, Bool]]("λj:num. {0}"))
				b.Take(I)
				b.Show(
					"Zero blocks have zero coordinates",
					ByArith(start))
			})
		a.Step(
			"Append the last block to the product of the first r",
			func(b *Argument, ih Fact) {
				recursion := b.Assume()
				earlier := b.Have(
					"The recursion below r is part of the recursion below suc(r)",
					"∀s:num. s < r ⇒ E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), fresh_context(K(i), d, Q(s), I)))",
					ByArith(recursion))
				Q1, I1, folded := b.Obtain2As[Fun2[Nat, Nat, Bool], Fun[Nat, Prod[Real, Real]]](
					"The first r blocks fold to a fresh context on r·d coordinates",
					"∃Q₁:(num → set(num)). ∃I₁:(num → prod(real, real)). "+
						"    (∀i:D. field_on(K(i)) ⇒ E(r, i) = fresh_context(K(i), r * d, Q₁, I₁)) ∧ "+
						"    (∀h:num. h < r * d ⇒ Q₁(h) = Q(div(h, d), rem(h, d)) ∧ I₁(h) = I(rem(h, d)))",
					By(earlier, ih))
				parts := b.Conjuncts(
					folded,
					"The product of the first r blocks is a fresh context at every field",
					"Its coordinates below r·d read their block and position")
				step := b.Have(
					"The last block is appended to the product of the first r",
					"E(suc(r)) = (λi:D. cone_product(K(i), E(r, i), fresh_context(K(i), d, Q(r), I)))",
					ByArith(recursion.At(r)))
				b.Take(b.TermAs[Fun2[Nat, Nat, Bool]]("λh:num. COND(h < r * d, Q₁(h), Q(r, h - r * d))"))
				b.Take(b.TermAs[Fun[Nat, Prod[Real, Real]]]("λh:num. COND(h < r * d, I₁(h), I(h - r * d))"))
				b.Do(SplitConj(
					Case(
						"At a field the appended block makes one fresh context on suc(r)·d coordinates",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							isField := c.Assume()
							pointwise := c.Have(
								"The last step read at this index",
								"E(suc(r), i) = cone_product(K(i), E(r, i), fresh_context(K(i), d, Q(r), I))",
								By(Normalized, step))
							c.Show(
								"Multiply the two fresh contexts and count their coordinates",
								ByArith(
									isField,
									pointwise,
									parts[0].At(i),
									At(
										FreshContextProduct,
										K.Apply(i),
										c.TermAs[Nat]("r * d"),
										d,
										Q1,
										c.TermAs[Fun2[Nat, Nat, Bool]]("Q(r)"),
										I1,
										I)))
						})),
					Case(
						"Each coordinate below suc(r)·d reads its block and position",
						Derive(func(c *Argument) {
							h := c.FixAs[Nat]("h")
							below := c.Assume()
							c.Cases(c.TermAs[Bool]("h < r * d"))
							c.When(
								"A coordinate of the first r blocks keeps its reading",
								func(e *Argument, old Fact) {
									e.Show(
										"Read the folded alphabet and sector there",
										By(Normalized, old, parts[1].At(h)))
								})
							c.Otherwise(
								"A coordinate of the last block lies in block r at its offset",
								func(e *Argument, last Fact) {
									e.Show(
										"Division by d with remainder is unique",
										ByArith(last, below, At(nat_div_mod.DivModUniq, h, d, r, e.TermAs[Nat]("h - r * d"))))
								})
						})),
				))
			})
	}),
})}

// FreshProductReadings — in the finite product of fresh blocks every label of
// the block appended at step s reads the coordinate s·d + m of the product,
// where m is its coordinate in the block, and the labels in use after r
// blocks are exactly those the blocks assign. A label enters once, with its
// block's coordinates shifted by the arity so far, and every later product
// carries its reading along the identity on the coordinates already present.
var FreshProductReadings = freshProductReadingsThm{family.Add(registry.ProofEntry{
	Name: "FreshProductReadings",
	Key:  "prop_c1b3c2332d972ccd",
	Build: family.Sections(Statement{
		Binders: "∀K:(D → field_ops(A)). " +
			"∀B:set(P). " +
			"∀d:num. " +
			"∀Q:(P → num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀σ:(P → num → num). " +
			"∀u:(num → D → (num → num) → num). " +
			"∀E:(num → D → cone_context(A)). " +
			"∀a:(num → num → D → (num → num) → num). " +
			"∀R:(num → set(num)).",
		Hypotheses: []string{
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"∀b c:P. b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ ∀v:num. ¬(v ∈ «labels»(b) ∧ v ∈ «labels»(c))",
			"∀b:P. ∀m:num. b ∈ B ∧ m < d ⇒ u(σ(b, m)) = «read»(m)",
			"E(0) = «empty»",
			"R(0) = ∅",
			"a(0) = u",
			"∀s:num. " +
				"    E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), «fresh»(δ(s), i))) ∧ " +
				"    R(suc(s)) = R(s) ∪ «labels»(δ(s)) ∧ " +
				"    a(suc(s)) = (λm:num. COND(m ∈ R(suc(s)), «joined»(s, m), a(s, m)))",
		},
		Conclusion: "(∀j:num. j ∈ R(r) ⇔ ∃b:P. ∃m:num. b ∈ B ∧ m < d ∧ j = σ(b, m)) ∧ " +
			"(∀s m:num. s < r ∧ m < d ⇒ a(r, σ(δ(s), m)) = «read»(s * d + m))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "active", Text: "{j:num | j < d}"},
			{Name: "labels", Text: "λb:P. image(σ(b), «active»)"},
			{Name: "read", Text: "λc:num. λi:D. λx:(num → num). x(c)"},
			{Name: "fresh", Text: "λb:P. λi:D. fresh_context(K(i), d, Q(b), I)"},
			{Name: "empty", Text: "λi:D. fresh_context(K(i), 0, λj:num. {0}, I)"},
			{Name: "joined", Text: "λs m:num. " +
				"    COND(m ∈ R(s), " +
				"        probe_limit_carry(E(s), λi:D. λz:num. z, a(s, m)), " +
				"        probe_limit_carry(«fresh»(δ(s)), λi:D. λz:num. E(s, i).arity + z, a(s, m)))"},
			{Name: "carried", Text: "λk:num. j ∈ R(k) ∧ w(s) + m < w(k) ∧ a(k, j) = «read»(w(s) + m)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		freshArity := ctx.Lemma(
			"∀L:field_ops(A). ∀m:num. ∀X:(num → set(num)). ∀S:(num → prod(real, real)). "+
				"    fresh_context(L, m, X, S).arity = m",
			func(
				a *Argument,
				L *Expr[FieldOps[A]],
				m *Expr[Nat],
				X *Arrow2[Nat, Nat, Bool],
				S *Arrow[Nat, Prod[Real, Real]],
			) {
				a.Show(
					"A fresh context on m coordinates has arity m",
					Simp(Fwd(convolution_window.FreshContextDef), Fwd(cone_context.ConeArityDef)),
					Refl())
			})

		coverage := ctx.Lemma(Statement{
			Binders: "∀δ:(num → P). ∀r:num. ∀M:(P → set(num)). ∀R:(num → set(num)). ∀m:num.",
			Hypotheses: []string{
				"R(0) = ∅",
				"∀s:num. s < r ⇒ R(suc(s)) = R(s) ∪ M(δ(s))",
			},
			Conclusion: "m ∈ R(r) ⇔ ∃p:P. p ∈ image(δ, {s:num | s < r}) ∧ m ∈ M(p)",
		},
			func(
				a *Argument,
				δ *Arrow[Nat, P],
				r *Expr[Nat],
				M *Arrow2[P, Nat, Bool],
				R *Arrow[Nat, Set[Nat]],
				m *Expr[Nat],
				empty, extend Fact,
			) {
				seen := a.Have(
					"After n blocks the used labels are exactly those seen before n",
					"∀n:num. n ≤ r ⇒ (m ∈ R(n) ⇔ ∃s:num. s < n ∧ m ∈ M(δ(s)))",
					Derive(func(b *Argument) {
						b.Induct("n")
						b.Base(
							"No label has been used initially",
							func(c *Argument) {
								c.Do(empty.Rw())
								none := c.Have(
									"There is no earlier index",
									"∀s:num. ¬(s < 0)",
									ByArith())
								c.Show(
									"The union over no indices is empty",
									BySets(none))
							})
						b.Step(
							"Include the labels of the next block",
							func(c *Argument, earlier Fact) {
								n := c.TermAs[Nat]("n")
								through := c.Assume()
								bounds := c.Have(
									"The next index lies in the enumeration",
									"n < r ∧ n ≤ r",
									ByArith(through))
								last := c.Have(
									"Exactly one index has been added",
									"∀s:num. s < suc(n) ⇔ s < n ∨ s = n",
									ByArith())
								c.Show(
									"Membership in the new union allows that last index",
									BySets(last, earlier, bounds, extend.At(n)))
							})
					}))
				end := a.Have(
					"The final prefix is included",
					"r ≤ r",
					ByArith())
				a.Show(
					"Replace the index by its image under the enumeration",
					BySets(end, seen.At(r)))
			})

		carry := ctx.Lemma(Statement{
			Binders: "∀C:(D → cone_context(A)). ∀u:(D → num → num). ∀f:(D → (num → num) → num). ∀m:num.",
			Hypotheses: []string{
				"∀i:D. m < C(i).arity",
				"f = «read»(m)",
			},
			Conclusion: "probe_limit_carry(C, u, f) = λi:D. λx:(num → num). x(u(i, m))",
		},
			func(
				a *Argument,
				C *Arrow[D, ConeContext[A]],
				u *Arrow2[D, Nat, Nat],
				f *Arrow2[D, Fun[Nat, Nat], Nat],
				m *Expr[Nat],
				inside, coordinate Fact,
			) {
				a.Show(
					"An active coordinate reads the pulled assignment before clipping",
					Simp(Fwd(probe_limit.ProbeLimitCarryDef), Fwd(cone_context.ConeAssignmentPullDef)),
					coordinate.Rw(),
					By(Normalized, inside))
			})

		carryStep := ctx.Lemma(Statement{
			Binders: "∀E C:(D → cone_context(A)). " +
				"∀R S:set(num). " +
				"∀f g:(num → D → (num → num) → num). " +
				"∀u d:num.",
			Hypotheses: []string{
				"∀i:D. E(i).arity = u",
				"∀i:D. C(i).arity = d",
				"R ⊆ S",
				"g = " +
					"λm:num. " +
					"    COND(m ∈ S, " +
					"        COND(m ∈ R, " +
					"            probe_limit_carry(E, λi:D. λj:num. j, f(m)), " +
					"            probe_limit_carry(C, λi:D. λj:num. E(i).arity + j, f(m))), " +
					"        f(m))",
			},
			Conclusion: "(∀j:num. j ∉ S ⇒ g(j) = f(j)) ∧ " +
				"(∀j m:num. j ∈ R ∧ m < u ∧ f(j) = «read»(m) ⇒ g(j) = «read»(m)) ∧ " +
				"(∀j m:num. j ∈ S ∧ j ∉ R ∧ m < d ∧ f(j) = «read»(m) ⇒ g(j) = «read»(u + m))",
		},
			func(
				a *Argument,
				E, C *Arrow[D, ConeContext[A]],
				R, S *Expr[Set[Nat]],
				f, g *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
				u, d *Expr[Nat],
				oldArity, newArity, extends, table Fact,
			) {
				unused := a.Have(
					"Unseen labels retain their input maps",
					"∀j:num. j ∉ S ⇒ g(j) = f(j)",
					Derive(func(b *Argument) {
						b.Do(table.Rw(), Basic())
						b.FixAs[Nat]()
						outside := b.Assume()
						b.Show(
							"Use the unchanged input",
							By(outside))
					}))
				old := a.Have(
					"A preceding label keeps its coordinate",
					"∀j m:num. j ∈ R ∧ m < u ∧ f(j) = «read»(m) ⇒ g(j) = «read»(m)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]()
						m := b.FixAs[Nat]()
						given := b.Assume()
						used := b.Have(
							"The label remains used",
							"j ∈ S",
							BySets(extends, given))
						inside := b.Have(
							"The coordinate survives clipping to the old arity",
							"∀i:D. m < E(i).arity",
							By(Normalized, oldArity, given))
						b.Show(
							"Carry the old reading along the identity",
							table.Rw(),
							By(
								Normalized,
								inside,
								used,
								given,
								At(
									carry,
									E,
									b.TermAs[Fun2[D, Nat, Nat]]("λi:D. λj:num. j"),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("f(j)"),
									m)))
					}))
				fresh := a.Have(
					"A newly used label reads after the preceding block",
					"∀j m:num. j ∈ S ∧ j ∉ R ∧ m < d ∧ f(j) = «read»(m) ⇒ g(j) = «read»(u + m)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]()
						m := b.FixAs[Nat]()
						given := b.Assume()
						inside := b.Have(
							"The local coordinate survives clipping to the new arity",
							"∀i:D. m < C(i).arity",
							By(Normalized, newArity, given))
						b.Show(
							"Carry the new reading along the shift by the old arity",
							table.Rw(),
							By(
								Normalized,
								inside,
								oldArity,
								given,
								At(
									carry,
									C,
									b.TermAs[Fun2[D, Nat, Nat]]("λi:D. λj:num. E(i).arity + j"),
									b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("f(j)"),
									m)))
					}))
				a.Show(
					"These three rules determine the updated coordinate readings",
					By(old, fresh, unused))
			})

		persist := ctx.Lemma(Statement{
			Binders: "∀s r:num. ∀Q:(num → bool).",
			Hypotheses: []string{
				"s < r",
				"Q(suc(s))",
				"∀k:num. s < k ∧ k < r ∧ Q(k) ⇒ Q(suc(k))",
			},
			Conclusion: "Q(r)",
		},
			func(a *Argument, s, r *Expr[Nat], Q *Expr[Set[Nat]], inRange, first, advance Fact) {
				tail := a.Have(
					"The property holds from the insertion through the final prefix",
					"∀n:num. s < n ∧ n ≤ r ⇒ Q(n)",
					Derive(func(b *Argument) {
						b.Induct("n")
						b.Base(
							"The empty prefix precedes insertion",
							ByArith())
						b.Step(
							"Use insertion at s and preservation thereafter",
							func(c *Argument, earlier Fact) {
								c.Show(
									"The next prefix is either the first or extends a preceding one",
									ByArith(first, earlier, advance.At(c.TermAs[Nat]("n"))))
							})
					}))
				a.Show(
					"Apply preservation up to the full prefix",
					ByArith(inRange, tail.At(r)))
			})

		inputs := ctx.Lemma(Statement{
			Binders: "∀B:set(P). " +
				"∀δ:(num → P). " +
				"∀r d:num. " +
				"∀M:(P → set(num)). " +
				"∀R:(num → set(num)). " +
				"∀a:(num → num → D → (num → num) → num). " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"B = image(δ, {s:num | s < r})",
				"injective_on({s:num | s < r}, δ)",
				"∀p q:P. p ∈ B ∧ q ∈ B ∧ p ≠ q ⇒ ∀m:num. ¬(m ∈ M(p) ∧ m ∈ M(q))",
				"R(0) = ∅",
				"∀k:num. " +
					"    k < r ⇒ " +
					"    w(suc(k)) = d + w(k) ∧ " +
					"    R(suc(k)) = R(k) ∪ M(δ(k)) ∧ " +
					"    (∀j:num. j ∉ R(suc(k)) ⇒ a(suc(k), j) = a(k, j)) ∧ " +
					"    (∀j m:num. j ∈ R(k) ∧ m < w(k) ∧ a(k, j) = «read»(m) ⇒ a(suc(k), j) = «read»(m)) ∧ " +
					"    (∀j m:num. " +
					"        j ∈ R(suc(k)) ∧ j ∉ R(k) ∧ m < d ∧ a(k, j) = «read»(m) ⇒ a(suc(k), j) = «read»(w(k) + m))",
			},
			Conclusion: "(∀j:num. j ∈ R(r) ⇔ ∃p:P. p ∈ B ∧ j ∈ M(p)) ∧ " +
				"(∀s j m:num. s < r ∧ j ∈ M(δ(s)) ∧ m < d ∧ a(0, j) = «read»(m) ⇒ a(r, j) = «read»(w(s) + m))",
		},
			func(
				arg *Argument,
				B *Expr[Set[P]],
				δ *Arrow[Nat, P],
				r, d *Expr[Nat],
				M *Arrow2[P, Nat, Bool],
				R *Arrow2[Nat, Nat, Bool],
				a *Expr[Fun2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]]],
				w *Arrow[Nat, Nat],
				listed, injective, separate, empty, step Fact,
			) {
				off := arg.Have(
					"Each step adds its block of labels and fixes all still unused inputs",
					"∀k:num. k < r ⇒ R(suc(k)) = R(k) ∪ M(δ(k)) ∧ (∀j:num. j ∉ R(suc(k)) ⇒ a(suc(k), j) = a(k, j))",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]()
						inside := b.Assume()
						b.Show(
							"Read the update away from the new union",
							By(inside, step.At(k)))
					}))
				extend := arg.Have(
					"The used sets accumulate the blocks",
					"∀k:num. k < r ⇒ R(suc(k)) = R(k) ∪ M(δ(k))",
					By(off))
				readings := Derive(func(b *Argument) {
					s := b.FixAs[Nat]()
					b.FixAs[Nat]()
					b.FixAs[Nat]()
					given := b.Assume()
					unused := b.Have(
						"Labels of this block are untouched up to its insertion",
						"(∀t:num. ¬(t ∈ R(s) ∧ t ∈ M(δ(s)))) ∧ (∀t:num. t ∈ M(δ(s)) ⇒ a(s, t) = a(0, t))",
						By(
							separate,
							off,
							listed,
							empty,
							injective,
							given,
							term_circuit.TermProductUnusedInputs.At(B, δ, r, M, R, a, s)))
					enters := b.Have(
						"This label first appears with its own block",
						"j ∈ R(suc(s)) ∧ j ∉ R(s)",
						BySets(unused, given, extend.At(s)))
					first := b.Have(
						"The new label reads the shifted coordinate inside the enlarged prefix",
						"«carried»(suc(s))",
						Derive(func(c *Argument) {
							fits := c.Have(
								"The shifted index fits in the appended block",
								"w(s) + m < w(suc(s))",
								ByArith(given, step.At(s)))
							c.Show(
								"Use the new reading on the original local coordinate",
								By(fits, unused, enters, given, step.At(s)))
						}))
					kept := b.Have(
						"Every later join keeps the reading active",
						"∀k:num. s < k ∧ k < r ∧ «carried»(k) ⇒ «carried»(suc(k))",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]()
							before := c.Assume()
							fits := c.Have(
								"The index remains below the enlarged arity",
								"w(s) + m < w(suc(k))",
								ByArith(before, step.At(k)))
							c.Show(
								"Keep the label in the union and apply the old reading rule",
								BySets(fits, before, step.At(k)))
						}))
					b.Show(
						"The reading persists through the final join",
						By(kept, first, given, At(persist, s, r, b.TermAs[Set[Nat]]("«carried»"))))
				})
				arg.Show(
					"Identify the used labels and their final readings",
					SplitConj(
						Case(
							"The used set is the union over the enumeration",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]()
								b.Show(
									"Take the union over B",
									listed.Rw(),
									By(extend, empty, At(coverage, δ, r, M, R, j)))
							})),
						Case(
							"Each active label reads its block at the proper offset",
							readings)))
			})

		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Arrow[D, FieldOps[A]],
			B *Expr[Set[P]],
			d *Expr[Nat],
			Q *Expr[Fun3[P, Nat, Nat, Bool]],
			I *Arrow[Nat, Prod[Real, Real]],
			δ *Arrow[Nat, P],
			r *Expr[Nat],
			σ *Arrow2[P, Nat, Nat],
			u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			E *Arrow[Nat, Fun[D, ConeContext[A]]],
			a *Expr[Fun2[Nat, Nat, Fun2[D, Fun[Nat, Nat], Nat]]],
			R *Arrow[Nat, Set[Nat]],
			listed, injective, separate, initial, start, empty, base, tables Fact,
		) {
			arity := arg.Have(
				"After s blocks the product has s·d coordinates",
				"∀s:num. ∀i:D. E(s, i).arity = s * d",
				Derive(func(b *Argument) {
					b.Induct("s")
					b.Base(
						"The empty product has no coordinates",
						func(c *Argument) {
							c.Do(start.Rw())
							c.Show(
								"The fresh context with no coordinates has arity zero",
								Simp(Fwd(convolution_window.FreshContextDef), Fwd(cone_context.ConeArityDef)),
								ByArith())
						})
					b.Step(
						"Appending a block adds its d coordinates",
						func(c *Argument, ih Fact) {
							s := c.TermAs[Nat]("s")
							parts := c.Conjuncts(
								tables.At(s),
								"The next prefix multiplies by the next block",
								"Its labels join the used ones",
								"Its readings are carried")
							c.Do(parts[0].Rw())
							i := c.FixAs[D]("i")
							c.Show(
								"The arity of a product adds the arities of its factors",
								ByArith(
									ih.At(i),
									cone_product.ConeProductFields.At(
										K.Apply(i),
										c.TermAs[ConeContext[A]]("E(s, i)"),
										c.TermAs[ConeContext[A]]("«fresh»(δ(s), i)")),
									At(freshArity, K.Apply(i), d, c.TermAs[Fun2[Nat, Nat, Bool]]("Q(δ(s))"), I)))
						})
				}))
			rules := arg.Have(
				"Each step shifts the readings of the new block by the arity "+
					"so far and carries every other reading along the identity",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < r"},
					Conclusion: "suc(k) * d = d + k * d ∧ " +
						"R(suc(k)) = R(k) ∪ «labels»(δ(k)) ∧ " +
						"(∀j:num. j ∉ R(suc(k)) ⇒ a(suc(k), j) = a(k, j)) ∧ " +
						"(∀j m:num. j ∈ R(k) ∧ m < k * d ∧ a(k, j) = «read»(m) ⇒ a(suc(k), j) = «read»(m)) ∧ " +
						"(∀j m:num. " +
						"    j ∈ R(suc(k)) ∧ j ∉ R(k) ∧ m < d ∧ a(k, j) = «read»(m) ⇒ a(suc(k), j) = «read»(k * d + m))",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Assume()
					parts := b.Conjuncts(
						tables.At(k),
						"The next prefix multiplies by the next block",
						"Its labels join the used ones",
						"Its readings are carried")
					advance := b.Have(
						"The arity advances by d",
						"suc(k) * d = d + k * d",
						ByArith())
					width := b.Have(
						"The new block has d coordinates",
						"∀i:D. «fresh»(δ(k), i).arity = d",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							c.Show(
								"Its context is fresh on d coordinates",
								By(At(freshArity, K.Apply(i), d, c.TermAs[Fun2[Nat, Nat, Bool]]("Q(δ(k))"), I)))
						}))
					retained := b.Have(
						"The union retains all earlier labels",
						"R(k) ⊆ R(suc(k))",
						BySets(parts[1]))
					b.Show(
						"Read both carry branches and the unchanged readings",
						By(
							advance,
							parts[1],
							arity.At(k),
							width,
							retained,
							parts[2],
							At(
								carryStep,
								E.Apply(k),
								b.TermAs[Fun[D, ConeContext[A]]]("«fresh»(δ(k))"),
								R.Apply(k),
								b.TermAs[Set[Nat]]("R(suc(k))"),
								b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("a(k)"),
								b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("a(suc(k))"),
								b.TermAs[Nat]("k * d"),
								d)))
				}))
			transport := arg.Conjuncts(
				GroupPremises(
					separate,
					rules,
					listed,
					empty,
					injective,
					At(
						inputs,
						B,
						δ,
						r,
						d,
						arg.TermAs[Fun2[P, Nat, Bool]]("«labels»"),
						R,
						a,
						arg.TermAs[Fun[Nat, Nat]]("λk:num. k * d"))),
				"The final label set is the union of the blocks",
				"Each used label reads its shifted coordinate")
			arg.Show(
				"Identify the used labels and the readings of each block",
				SplitConj(
					Case(
						"A label is in use exactly when some block of B assigns it",
						BySets(transport[0])),
					Case(
						"The label of block s at its coordinate m reads the coordinate s·d + m of the product",
						Derive(func(b *Argument) {
							s := b.FixAs[Nat]("s")
							m := b.FixAs[Nat]("m")
							inside := b.Assume()
							member := b.Have(
								"The label belongs to its block",
								"σ(δ(s), m) ∈ «labels»(δ(s))",
								BySets(inside))
							block := b.Have(
								"The block is one of B",
								"δ(s) ∈ B",
								BySets(inside, listed))
							first := b.Have(
								"Before any product the label reads its block coordinate",
								"a(0, σ(δ(s), m)) = «read»(m)",
								By(Normalized, base, block, inside, initial.At(δ.Apply(s), m)))
							b.Show(
								"Carry the reading through the blocks that follow",
								By(inside, member, first, transport[1].At(s, σ.Apply(δ.Apply(s), m), m)))
						}))))
		})
	}),
})}

// FreshProductCoordinates — the product of fresh blocks relabeled by its
// coordinates: the label of the block appended at step s at its coordinate m
// becomes the coordinate s·d + m of the product, every coordinate c takes the
// group and sector of the block c div d at its position c rem d, and every
// reading becomes the reading of its coordinate. The coordinate of a label is
// the one its reading reads, so the relabeling is a choice from the readings,
// and the list keeps its cost under TermRelabelCost.
var FreshProductCoordinates = freshProductCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "FreshProductCoordinates",
	Key:  "prop_28962f676cb7676c",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀d:num. " +
			"∀Z:(P → num → D → group_ops(num)). " +
			"∀S:(P → num → prod(real, real)). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀σ:(P → num → num). " +
			"∀W:(num → D → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀C:(D → cone_context(A)). " +
			"∀a:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀L:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"0 < d",
			"B = image(δ, «indices»)",
			"∀b:P. ∀m:num. b ∈ B ∧ m < d ⇒ W(σ(b, m)) = Z(b, m) ∧ J(σ(b, m)) = S(b, m)",
			"∀j:num. j ∈ N ⇔ ∃b:P. ∃m:num. b ∈ B ∧ m < d ∧ j = σ(b, m)",
			"∀s m:num. s < r ∧ m < d ⇒ a(σ(δ(s), m)) = «read»(s * d + m)",
			"term_list_on(U, K, ν, p, C, W, J, a, N, t, L, k)",
		},
		Conclusion: "∃σ₁:(num → num). ∃ρ:(gate_term(D) → gate_term(D)). " +
			"    (∀s m:num. s < r ∧ m < d ⇒ σ₁(σ(δ(s), m)) = s * d + m) ∧ " +
			"    «relabels»(σ₁, ρ) ∧ " +
			"    term_list_on(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        «groups», " +
			"        «sectors», " +
			"        «read», " +
			"        «coordinates», " +
			"        λj:num. ρ(t(j)), " +
			"        L, " +
			"        k) ∧ " +
			"    ultra_equal(U, " +
			"        term_list_cost(U, K, ν, p, C, «groups», «sectors», «read», λj:num. ρ(t(j)), L, k), " +
			"        term_list_cost(U, K, ν, p, C, W, J, a, t, L, k))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{j:num | j < r}"},
			{Name: "coordinates", Text: "{c:num | c < r * d}"},
			{Name: "read", Text: "λc:num. λi:D. λx:(num → num). x(c)"},
			{Name: "groups", Text: "λc:num. Z(δ(div(c, d)), rem(c, d))"},
			{Name: "sectors", Text: "λc:num. S(δ(div(c, d)), rem(c, d))"},
			{Name: "relabels", Text: "λh:(num → num). λg:(gate_term(D) → gate_term(D)). " +
				"    (∀m:num. g(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I₀:prod(real, real). ∀v:gate_term(D). " +
				"        g(term_map(α, X, I₀, v)) = term_map(α, X, I₀, g(v))) ∧ " +
				"    (∀v w:gate_term(D). g(term_sum(v, w)) = term_sum(g(v), g(w))) ∧ " +
				"    (∀β:(D → num → num → num). " +
				"    ∀X:(D → group_ops(num)). " +
				"    ∀I₀:prod(real, real). " +
				"    ∀v w:gate_term(D). " +
				"        g(term_gate(β, X, I₀, v, w)) = term_gate(β, X, I₀, g(v), g(w)))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		B *Expr[Set[P]],
		d *Expr[Nat],
		Z *Expr[Fun3[P, Nat, D, GroupOps[Nat]]],
		S *Arrow2[P, Nat, Prod[Real, Real]],
		δ *Arrow[Nat, P],
		r *Expr[Nat],
		σ *Arrow2[P, Nat, Nat],
		W *Arrow2[Nat, D, GroupOps[Nat]],
		J *Arrow[Nat, Prod[Real, Real]],
		C *Arrow[D, ConeContext[A]],
		a *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
		N *Expr[Set[Nat]],
		t *Arrow[Nat, GateTerm[D]],
		L *Arrow2[D, Nat, ConeProbe[A]],
		k *Expr[Nat],
		system, context, positive, listed, table, used, readings, list Fact,
	) {
		injective := arg.Have(
			"A coordinate reading determines its coordinate",
			"∀c c₁:num. «read»(c) = «read»(c₁) ⇒ c = c₁",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				b.FixAs[Nat]("c₁")
				same := b.Assume()
				b.Show(
					"Read both at the identity assignment",
					By(Normalized, same))
			}))
		σ1, coordinateMap := arg.ObtainAs[Fun[Nat, Nat]](
			"Each label of a block is sent to the coordinate its reading reads",
			"∃σ₁:(num → num). ∀s m:num. s < r ∧ m < d ⇒ σ₁(σ(δ(s), m)) = s * d + m",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. εc:num. a(j) = «read»(c)"))
				s := b.FixAs[Nat]("s")
				m := b.FixAs[Nat]("m")
				inside := b.Assume()
				b.Show(
					"The reading of the label is the reading of the coordinate s·d + m, and of no other",
					By(HilbertDenoted, inside, readings.At(s, m), injective))
			}))
		ρ, relabels := arg.ObtainAs[Fun[GateTerm[D], GateTerm[D]]](
			"Relabel the terms along the coordinate map",
			"∃ρ:(gate_term(D) → gate_term(D)). «relabels»(σ₁, ρ)",
			By(At(term_circuit.TermRelabelExists.Inst[D](), σ1)))
		carried := arg.Have(
			"A used label goes to a coordinate of the product that carries its group, sector and reading",
			Statement{
				Binders:    "∀m:num.",
				Hypotheses: []string{"m ∈ N"},
				Conclusion: "σ₁(m) ∈ «coordinates» ∧ " +
					"«groups»(σ₁(m)) = W(m) ∧ " +
					"«sectors»(σ₁(m)) = J(m) ∧ " +
					"«read»(σ₁(m)) = a(m)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				inUse := b.Assume()
				block, m1, located := b.Obtain2As[P, Nat](
					"The label is one of a block of B at a coordinate below d",
					"∃b:P. ∃m₁:num. b ∈ B ∧ m₁ < d ∧ m = σ(b, m₁)",
					By(inUse, used.At(m)))
				s, enumerated := b.ObtainAs[Nat](
					"The block is enumerated below r",
					"∃s:num. s < r ∧ b = δ(s)",
					BySets(located, listed))
				coordinate := b.Have(
					"The label goes to the coordinate of its block and position",
					"σ₁(m) = s * d + m₁",
					By(Normalized, enumerated, located, coordinateMap.At(s, m1)))
				division := b.Have(
					"That coordinate divides back into the block and the position",
					"div(s * d + m₁, d) = s ∧ rem(s * d + m₁, d) = m₁",
					By(located, nat_div_mod.DivModMultAdd.At(d, m1, s)))
				scaled := b.Have(
					"The next block starts no later than the product ends",
					"suc(s) * d ≤ r * d",
					ByArith(enumerated))
				bound := b.Have(
					"The coordinate lies below the arity of the product",
					"s * d + m₁ < r * d",
					ByArith(scaled, located))
				b.Show(
					"Read the group, sector and reading of the block at the position",
					By(
						Normalized,
						coordinate,
						division,
						bound,
						enumerated,
						located,
						table.At(block, m1),
						readings.At(s, m1)))
			}))
		tempered := arg.Have(
			"Every coordinate of the product is tempered at the group and sector of its block",
			Statement{
				Binders:    "∀c:num.",
				Hypotheses: []string{"c ∈ «coordinates»"},
				Conclusion: "probe_limit_tempered(U, K, ν, p, C, «groups»(c), «sectors»(c), «read»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Nat]("c")
				inside := b.Assume()
				division := b.Have(
					"The coordinate lies in the block c div d at the position c rem d",
					"div(c, d) < r ∧ rem(c, d) < d ∧ c = div(c, d) * d + rem(c, d)",
					ByArith(positive, inside, nat_div_mod.Division.At(c, d)))
				block := b.Have(
					"That block is one of B",
					"δ(div(c, d)) ∈ B",
					BySets(listed, division))
				label := b.Have(
					"Its label at that position is in use",
					"σ(δ(div(c, d)), rem(c, d)) ∈ N",
					By(block, division, used.At(b.TermAs[Nat]("σ(δ(div(c, d)), rem(c, d))"))))
				parts := b.Conjuncts(
					b.Unfolded(list, term_circuit.TermListOnDef),
					"Every used label is tempered at its group and sector",
					"Every term of the list is formed and its probe bounded")
				b.Show(
					"The tempered label reads the coordinate",
					By(
						Normalized,
						label,
						block,
						division,
						parts[0].At(b.TermAs[Nat]("σ(δ(div(c, d)), rem(c, d))")),
						table.At(δ.Apply(b.TermAs[Nat]("div(c, d)")), b.TermAs[Nat]("rem(c, d)")),
						readings.At(b.TermAs[Nat]("div(c, d)"), b.TermAs[Nat]("rem(c, d)"))))
			}))
		arg.Take(σ1)
		arg.Take(ρ)
		arg.Show(
			"Relabel the list along the coordinate map",
			By(
				system,
				context,
				coordinateMap,
				relabels,
				carried,
				tempered,
				list,
				term_circuit.TermRelabelCost.At(
					σ1,
					ρ,
					U,
					K,
					ν,
					p,
					C,
					W,
					arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«groups»"),
					J,
					arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»"),
					N,
					arg.TermAs[Set[Nat]]("«coordinates»"),
					a,
					arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«read»"),
					t,
					L,
					k)))
	}),
})}

// FreshLetterDigits — a term list on letters whose coordinates code vectors
// of field digits pulls back to a list on the digits: where the list's
// context is almost everywhere the fresh context on a letters, with letter c
// coding the vectors of M(c) digits of the field F(c) by ψ(c), and the list's
// sectors agree with the context's on the letters, the digits of all letters
// are numbered together, each packs with the others of its letter into
// exactly one letter, and the list reads the packed letters on the fresh
// context of the digits, sectored by the list's sectors, at the cost of the
// original list. The letter context
// is the body of a window of coordinate taps, which WindowLetterUnpack opens
// into its digits.
var FreshLetterDigits = freshLetterDigitsThm{family.Add(registry.ProofEntry{
	Name: "FreshLetterDigits",
	Key:  "prop_68e7572244412977",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀E:(D → cone_context(A)). " +
			"∀a:num. " +
			"∀Q:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀S:(num → prod(real, real)). " +
			"∀F:(num → field_ops(num)). " +
			"∀M:(num → num). " +
			"∀G:(num → group_ops(num)). " +
			"∀ψ:(num → num → num → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀L:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, E)",
			"{i:D | E(i) = «letters»(i)} ∈ U",
			"∀c:num. " +
				"    c < a ⇒ " +
				"    fst(I(c)) < snd(I(c)) ∧ " +
				"    Q(c) = G(c).carrier ∧ " +
				"    field_on(F(c)) ∧ " +
				"    finite(F(c).carrier) ∧ " +
				"    vector_coding(F(c), M(c), G(c), ψ(c))",
			"∀c:num. c < a ⇒ S(c) = I(c)",
			"term_list_on(U, K, ν, p, E, «groups», S, «read», «coordinates», t, L, k)",
		},
		Conclusion: "∃m:num. ∃c₁ z:(num → num). ∃ι:(num → num → num). ∃y:(num → D → (num → num) → num). " +
			"    (∀h:num. h < m ⇒ c₁(h) < a ∧ z(h) < M(c₁(h)) ∧ ι(c₁(h), z(h)) = h) ∧ " +
			"    (∀c z₀:num. c < a ∧ z₀ < M(c) ⇒ ι(c, z₀) < m ∧ c₁(ι(c, z₀)) = c ∧ z(ι(c, z₀)) = z₀) ∧ " +
			"    (∀c:num. " +
			"        c < a ⇒ " +
			"        ∀i:D. ∀x:(num → num). " +
			"            x ∈ «digits»(m, c₁) ⇒ " +
			"            y(c, i, x) ∈ G(c).carrier ∧ " +
			"            (∀z₀:num. z₀ < M(c) ⇒ ψ(c, y(c, i, x), z₀) = x(ι(c, z₀)))) ∧ " +
			"    term_list_on(U, K, ν, p, «fresh»(m, c₁), «groups», S, y, «coordinates», t, L, k) ∧ " +
			"    ultra_equal(U, " +
			"        term_list_cost(U, K, ν, p, «fresh»(m, c₁), «groups», S, y, t, L, k), " +
			"        term_list_cost(U, K, ν, p, E, «groups», S, «read», t, L, k))",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "{c:num | c < a}"},
			{Name: "read", Text: "λc:num. λi:D. λx:(num → num). x(c)"},
			{Name: "groups", Text: "λc:num. λi:D. G(c)"},
			{Name: "letters", Text: "λi:D. fresh_context(K(i), a, Q, I)"},
			{Name: "digits", Text: "λm:num. λo:(num → num). " +
				"    indexed_functions({h:num | h < m}, λh:num. 0, λh:num. F(o(h)).carrier)"},
			{Name: "fresh", Text: "λm:num. λo:(num → num). λi:D. " +
				"    fresh_context(K(i), m, λh:num. F(o(h)).carrier, λh:num. S(o(h)))"},
			{Name: "positions", Text: "{q:prod(num, num) | fst(q) < a ∧ snd(q) < M(fst(q))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		letter := ctx.Lemma(Statement{
			Binders: "∀F:field_ops(num). ∀N:num. ∀X:group_ops(num). ∀ψ:(num → num → num). ∀x:(num → num).",
			Hypotheses: []string{
				"field_on(F)",
				"finite(F.carrier)",
				"vector_coding(F, N, X, ψ)",
				"∀i:num. i < N ⇒ x(i) ∈ F.carrier",
			},
			Conclusion: "∃!b:num. b ∈ X.carrier ∧ (∀i:num. i < N ⇒ ψ(b, i) = x(i))",
		}, func(
			arg *Argument,
			F *Expr[FieldOps[Nat]],
			N *Expr[Nat],
			X *Expr[GroupOps[Nat]],
			ψ *Arrow2[Nat, Nat, Nat],
			x *Arrow[Nat, Nat],
			base, finite, coding, coordinates Fact,
		) {
			padded := arg.Have(
				"Extend the prescribed coordinates by zero",
				"(∀i:num. i < N ⇒ COND(i < N, x(i), F.zero) ∈ F.carrier) ∧ "+
					"(∀i:num. N ≤ i ⇒ COND(i < N, x(i), F.zero) = F.zero)",
				ByArith(coordinates))
			b, represents := arg.ObtainAs[Nat](
				"Surjectivity of the code gives a letter for the padded vector",
				"∃b:num. b ∈ X.carrier ∧ ψ(b) = (λi:num. COND(i < N, x(i), F.zero))",
				By(padded, coding, VectorCodingDef.At(F, N, X, ψ)))
			arg.Take(b)
			arg.Do(SplitConj(
				Case(
					"The letter codes the prescribed coordinates",
					By(represents)),
				Case(
					"Two letters with the same coordinates coincide",
					By(base, finite, represents, coding, At(VectorCodingProjections, F, N, X, ψ)))))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			E *Arrow[D, ConeContext[A]],
			a *Expr[Nat],
			Q *Arrow2[Nat, Nat, Bool],
			I *Arrow[Nat, Prod[Real, Real]],
			S *Arrow[Nat, Prod[Real, Real]],
			F *Arrow[Nat, FieldOps[Nat]],
			M *Arrow[Nat, Nat],
			G *Arrow[Nat, GroupOps[Nat]],
			ψ *Expr[Fun3[Nat, Nat, Nat, Nat]],
			t *Arrow[Nat, GateTerm[D]],
			L *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			system, context, agree, data, same, list Fact,
		) {
			ultra := arg.Have(
				"The filter of the system is an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			alphabets := arg.Have(
				"Each letter alphabet is the finite carrier of an abelian group, so it is inhabited",
				"∀c:num. c < a ⇒ abelian_group_on(G(c)) ∧ finite(Q(c)) ∧ Q(c) ≠ ∅",
				Derive(func(b *Argument) {
					c := b.FixAs[Nat]("c")
					inside := b.Assume()
					letterGroup := b.Have(
						"The letter group is a finite abelian group",
						"abelian_group_on(G(c)) ∧ finite(G(c).carrier)",
						By(
							inside,
							data.At(c),
							At(VectorCodingProjections, F.Apply(c), M.Apply(c), G.Apply(c), b.TermAs[Op[Nat]]("ψ(c)"))))
					parts := b.Conjuncts(
						letterGroup,
						"The group is abelian",
						"Its carrier is finite")
					b.Show(
						"The carrier holds the identity",
						BySets(
							parts[0],
							parts[1],
							inside,
							data.At(c),
							group.OneIn.Read(abelian_group.GroupOn.Read(parts[0]))))
				}))
			T, window := arg.ObtainAs[WindowTest](
				"The letter window: one coordinate tap per letter, its body the letter context over every field",
				"∃T:window_test. "+
					"    T.arity = a ∧ "+
					"    T.alphabet = Q ∧ "+
					"    T.sector = I ∧ "+
					"    T.legs = a ∧ "+
					"    T.tapped = (λj:num. λy:(num → num). y(j)) ∧ "+
					"    T.site = (λj:num. depth_site(&0)) ∧ "+
					"    T.masks = 0 ∧ "+
					"    T.windows = 0 ∧ "+
					"    (∀W:field_ops(A). window_test_body(W, T) = fresh_context(W, a, Q, I))",
				By(alphabets, FreshContextWindow.At[A](a, Q, I)))
			props := arg.Conjuncts(
				window,
				"The window has one variable per letter",
				"Its alphabets are the letter alphabets",
				"Its sectors are the letter sectors",
				"It has one leg per letter",
				"Each leg reads its own coordinate",
				"Every site is the origin",
				"It has no masks",
				"It has no windows",
				"Its body over each field is the letter context")
			arity, alphabet, sector, legs, tapped, site, bodies :=
				props[0], props[1], props[2], props[3], props[4], props[5], props[8]
			reflexive := arg.Have(
				"The identity reindexing of a context is triangular",
				"∀C:cone_context(A). cone_triangular(C, C, λx:(num → num). x)",
				Derive(func(b *Argument) {
					b.FixAs[ConeContext[A]]("C")
					b.Show(
						"Both assignment conditions are reflexive",
						Simp(Fwd(cone_reindex.ConeTriangularDef)),
						BySets())
				}))
			reindexes := arg.Have(
				"Where the product is the letter context, the identity reindexes it onto the letter context",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"E(i) = «letters»(i)"},
					Conclusion: "(∀v:num. " +
						"    v < «letters»(i).arity ⇒ " +
						"    finite(«letters»(i).alphabet(v)) ∧ " +
						"    «letters»(i).alphabet(v) ≠ ∅ ∧ " +
						"    fst(«letters»(i).sector(v)) < snd(«letters»(i).sector(v))) ∧ " +
						"cone_triangular(E(i), «letters»(i), λx:(num → num). x) ∧ " +
						"«letters»(i).legs = E(i).legs ∧ " +
						"(∀j:num. j < E(i).legs ⇒ «letters»(i).site(j) = E(i).site(j)) ∧ " +
						"(∀x:(num → num). x ∈ cone_assignments(«letters»(i)) ⇒ «letters»(i).body(x) = E(i).body(x))",
				},
				Derive(func(b *Argument) {
					b.FixAs[D]("i")
					same := b.Assume()
					b.Do(same.Rw())
					projections := b.Have(
						"The letter context has arity a, alphabets Q and sectors I",
						"«letters»(i).arity = a ∧ «letters»(i).alphabet = Q ∧ «letters»(i).sector = I",
						Simp(
							Fwd(convolution_window.FreshContextDef),
							Fwd(cone_context.ConeArityDef),
							Fwd(cone_context.ConeAlphabetDef),
							Fwd(cone_context.ConeSectorDef)),
						Basic())
					b.Show(
						"Read the letter data at each coordinate; the remaining conditions are reflexive",
						By(projections, alphabets, data, At(reflexive, b.TermAs[ConeContext[A]]("«letters»(i)"))))
				}))
			large := arg.Have(
				"The reindexing condition holds on a large set",
				"{i:D | "+
					"    (∀v:num. "+
					"        v < «letters»(i).arity ⇒ "+
					"        finite(«letters»(i).alphabet(v)) ∧ "+
					"        «letters»(i).alphabet(v) ≠ ∅ ∧ "+
					"        fst(«letters»(i).sector(v)) < snd(«letters»(i).sector(v))) ∧ "+
					"    cone_triangular(E(i), «letters»(i), λx:(num → num). x) ∧ "+
					"    «letters»(i).legs = E(i).legs ∧ "+
					"    (∀j:num. j < E(i).legs ⇒ «letters»(i).site(j) = E(i).site(j)) ∧ "+
					"    (∀x:(num → num). "+
					"        x ∈ cone_assignments(«letters»(i)) ⇒ «letters»(i).body(x) = E(i).body(x))} ∈ "+
					"U",
				Derive(func(b *Argument) {
					contained := b.Have(
						"It holds wherever the product is the letter context",
						"{i:D | E(i) = «letters»(i)} ⊆ "+
							"{i:D | "+
							"    (∀v:num. "+
							"        v < «letters»(i).arity ⇒ "+
							"        finite(«letters»(i).alphabet(v)) ∧ "+
							"        «letters»(i).alphabet(v) ≠ ∅ ∧ "+
							"        fst(«letters»(i).sector(v)) < snd(«letters»(i).sector(v))) ∧ "+
							"    cone_triangular(E(i), «letters»(i), λx:(num → num). x) ∧ "+
							"    «letters»(i).legs = E(i).legs ∧ "+
							"    (∀j:num. j < E(i).legs ⇒ «letters»(i).site(j) = E(i).site(j)) ∧ "+
							"    (∀x:(num → num). x ∈ cone_assignments(«letters»(i)) ⇒ «letters»(i).body(x) = E(i).body(x))}",
						BySets(Normalized, reindexes))
					b.Show(
						"Use upward closure of the ultrafilter",
						By(ultra, agree, contained, ultrafilter.UltraOnDef.At(U)))
				}))
			transported := arg.Conjuncts(
				arg.Have(
					"Reindexing by the identity carries the list and its cost to the letter context",
					"term_list_on(U, K, ν, p, «letters», «groups», S, «read», «coordinates», t, L, k) ∧ "+
						"ultra_equal(U, "+
						"    term_list_cost(U, K, ν, p, «letters», «groups», S, «read», t, L, k), "+
						"    term_list_cost(U, K, ν, p, E, «groups», S, «read», t, L, k))",
					By(
						context,
						large,
						list,
						term_circuit.TermReindex.Read(system).At(
							E,
							arg.TermAs[Fun[D, ConeContext[A]]]("«letters»"),
							arg.TermAs[Fun3[D, Fun[Nat, Nat], Nat, Nat]]("λi:D. λx:(num → num). x"),
							arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«groups»"),
							S,
							arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«read»"),
							arg.TermAs[Set[Nat]]("«coordinates»"),
							t,
							L,
							k))),
				"The list lives on the letter context",
				"Its cost is unchanged")
			_, _, listing := arg.Obtain2As[Fun[Nat, Prod[Nat, Nat]], Fun[Prod[Nat, Nat], Nat]](
				"Number the digit positions of all letters: the "+
					"pairs of a coordinate and an index below its length",
				"∃dp:(num → prod(num, num)). ∃wp:(prod(num, num) → num). "+
					"    (∀j:num. j < card(«positions») ⇒ dp(j) ∈ «positions» ∧ wp(dp(j)) = j) ∧ "+
					"    (∀q:prod(num, num). q ∈ «positions» ⇒ wp(q) < card(«positions») ∧ dp(wp(q)) = q)",
				By(num_segment.PositionListing.At(a, M)))
			enumerated := arg.Conjuncts(
				listing,
				"Each digit position is a pair the inverse listing recovers",
				"Each pair is a digit position the listing recovers")
			decode := arg.Have(
				"Each digit lies at a coordinate below a, at an index "+
					"below that coordinate's length, and encodes back to itself",
				Statement{
					Binders:    "∀h:num.",
					Hypotheses: []string{"h < card(«positions»)"},
					Conclusion: "fst(dp(h)) < a ∧ snd(dp(h)) < M(fst(dp(h))) ∧ wp((fst(dp(h)), snd(dp(h)))) = h",
				},
				BySets(enumerated[0], pairs.PairEta))
			encode := arg.Have(
				"Each coordinate with an index below its length is a digit that decodes to them",
				Statement{
					Binders:    "∀c z₀:num.",
					Hypotheses: []string{"c < a", "z₀ < M(c)"},
					Conclusion: "wp((c, z₀)) < card(«positions») ∧ " +
						"fst(dp(wp((c, z₀)))) = c ∧ " +
						"snd(dp(wp((c, z₀)))) = z₀",
				},
				BySets(enumerated[1], pairs.Fst, pairs.Snd))
			digitGroups := arg.Have(
				"Each digit's alphabet is the additive group of its "+
					"coordinate's field: finite, abelian, with the field as carrier",
				Statement{
					Binders:    "∀h:num.",
					Hypotheses: []string{"h < card(«positions»)"},
					Conclusion: "abelian_group_on(additive_group(field_ring(F(fst(dp(h)))))) ∧ " +
						"finite(additive_group(field_ring(F(fst(dp(h))))).carrier) ∧ " +
						"additive_group(field_ring(F(fst(dp(h))))).carrier = F(fst(dp(h))).carrier",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[Nat]("h")
					below := b.Assume()
					carrier := b.Have(
						"The additive group of the field has the field's carrier",
						"additive_group(field_ring(F(fst(dp(h))))).carrier = F(fst(dp(h))).carrier",
						Simp(Fwd(module_record.AdditiveGroupDef), Fwd(field.FieldRingDef)),
						Basic())
					b.Show(
						"Read the vector coding at the digit's coordinate",
						By(
							below,
							decode.At(h),
							data.At(b.TermAs[Nat]("fst(dp(h))")),
							carrier,
							At(
								VectorCodingProjections,
								b.TermAs[FieldOps[Nat]]("F(fst(dp(h)))"),
								b.TermAs[Nat]("M(fst(dp(h)))"),
								b.TermAs[GroupOps[Nat]]("G(fst(dp(h)))"),
								b.TermAs[Op[Nat]]("ψ(fst(dp(h)))"))))
				}))
			letterData := arg.Have(
				"Each letter keeps its sector, has a finite inhabited alphabet, and its sector has positive width",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < a"},
					Conclusion: "S(l) = T.sector(l) ∧ " +
						"finite(T.alphabet(l)) ∧ " +
						"T.alphabet(l) ≠ ∅ ∧ " +
						"fst(T.sector(l)) < snd(T.sector(l))",
				},
				By(Normalized, sector, same, alphabet, alphabets, data))
			groupData := arg.Have(
				"Each letter group is finite abelian and holds its alphabet",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < a"},
					Conclusion: "abelian_group_on(G(l)) ∧ " +
						"finite(G(l).carrier) ∧ " +
						"(∀b:num. b ∈ T.alphabet(l) ⇒ b ∈ G(l).carrier)",
				},
				By(Normalized, alphabet, alphabets, data))
			windowBodies := arg.Have(
				"The window's bodies over the fields are the letter contexts",
				"(λi:D. window_test_body(K(i), T)) = «letters»",
				Funext(),
				By(bodies))
			carriers := arg.Have(
				"The digit alphabets are the carriers of the digits' fields",
				"(λj:num. additive_group(field_ring(F(fst(dp(j))))).carrier) = (λh:num. F(fst(dp(h))).carrier)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"Open the additive group and the ring of the field",
						Simp(Fwd(module_record.AdditiveGroupDef), Fwd(field.FieldRingDef)),
						Basic())
				}))
			digits := arg.Have(
				"Each digit reads the letter of its coordinate, "+
					"decoded at its index, into its finite abelian alphabet",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < card(«positions»)"},
					Conclusion: "S(fst(dp(j))) = S(fst(dp(j))) ∧ " +
						"fst(dp(j)) < a ∧ " +
						"abelian_group_on(additive_group(field_ring(F(fst(dp(j)))))) ∧ " +
						"finite(additive_group(field_ring(F(fst(dp(j))))).carrier) ∧ " +
						"(∀b:num. " +
						"    b ∈ T.alphabet(fst(dp(j))) ⇒ " +
						"    ψ(fst(dp(j)), b, snd(dp(j))) ∈ additive_group(field_ring(F(fst(dp(j))))).carrier)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"A letter's coordinate at an index below the length lies in the field",
						By(
							below,
							decode.At(j),
							digitGroups.At(j),
							data.At(b.TermAs[Nat]("fst(dp(j))")),
							alphabet,
							VectorCodingDef.At(
								b.TermAs[FieldOps[Nat]]("F(fst(dp(j)))"),
								b.TermAs[Nat]("M(fst(dp(j)))"),
								b.TermAs[GroupOps[Nat]]("G(fst(dp(j)))"),
								b.TermAs[Op[Nat]]("ψ(fst(dp(j)))"))))
				}))
			coding := arg.Have(
				"Digits assigned to one coordinate determine exactly one letter",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l < a"},
					Conclusion: "∀x:(num → num). " +
						"    (∀j:num. " +
						"        j < card(«positions») ∧ fst(dp(j)) = l ⇒ " +
						"        x(j) ∈ additive_group(field_ring(F(fst(dp(j))))).carrier) ⇒ " +
						"    ∃!b:num. " +
						"        b ∈ T.alphabet(l) ∧ " +
						"        (∀j:num. j < card(«positions») ∧ fst(dp(j)) = l ⇒ ψ(fst(dp(j)), b, snd(dp(j))) = x(j))",
				},
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					inside := b.Assume()
					b.FixAs[Fun[Nat, Nat]]("x")
					assigned := b.Assume()
					valid := b.Have(
						"The digits assigned to the coordinate lie in its field",
						"∀z₀:num. z₀ < M(l) ⇒ x(wp((l, z₀))) ∈ F(l).carrier",
						Derive(func(c *Argument) {
							z0 := c.FixAs[Nat]("z₀")
							below := c.Assume()
							c.Show(
								"Read the assignment at the encoded digit",
								By(below, inside, encode.At(l, z0), assigned.At(c.TermAs[Nat]("wp((l, z₀))")), carriers))
						}))
					unique := b.Have(
						"They are the coordinates of exactly one letter",
						"∃!b:num. b ∈ G(l).carrier ∧ (∀z₀:num. z₀ < M(l) ⇒ ψ(l, b, z₀) = x(wp((l, z₀))))",
						By(
							inside,
							data.At(l),
							valid,
							At(
								letter,
								F.Apply(l),
								M.Apply(l),
								G.Apply(l),
								b.TermAs[Op[Nat]]("ψ(l)"),
								b.TermAs[Fun[Nat, Nat]]("λz₀:num. x(wp((l, z₀)))"))))
					fibre := b.Have(
						"Every digit of the coordinate is one of its encoded positions",
						"∀j:num. j < card(«positions») ∧ fst(dp(j)) = l ⇒ snd(dp(j)) < M(l) ∧ wp((l, snd(dp(j)))) = j",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							here := c.Assume()
							c.Show(
								"Decode the digit",
								By(here, decode.At(j)))
						}))
					equivalent := b.Have(
						"The window's condition on a letter and the vector condition agree",
						"∀b:num. "+
							"    (b ∈ T.alphabet(l) ∧ "+
							"        (∀j:num. "+
							"            j < card(«positions») ∧ fst(dp(j)) = l ⇒ ψ(fst(dp(j)), b, snd(dp(j))) = x(j))) ⇔ "+
							"    (b ∈ G(l).carrier ∧ (∀z₀:num. z₀ < M(l) ⇒ ψ(l, b, z₀) = x(wp((l, z₀)))))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("b")
							c.Iff()
							c.Forward(
								"A letter satisfying the window's condition codes the vector",
								func(e *Argument, windowed Fact) {
									e.Do(SplitConj(
										Case(
											"The letter lies in the letter group",
											By(windowed, alphabet, inside, data.At(l))),
										Case(
											"Its coordinates are the assigned digits",
											Derive(func(f *Argument) {
												z0 := f.FixAs[Nat]("z₀")
												below := f.Assume()
												f.Show(
													"Read the digit at the encoded position",
													By(below, inside, windowed, encode.At(l, z0)))
											}))))
								})
							c.Backward(
								"A letter coding the vector satisfies the window's condition",
								func(e *Argument, coded Fact) {
									e.Show(
										"Every digit of the coordinate is an encoded position",
										By(coded, fibre, alphabet, inside, data.At(l)))
								})
						}))
					b.Show(
						"Transfer existence and uniqueness along the equivalence",
						By(unique, equivalent))
				}))
			windowList := arg.Have(
				"The list lives on the window's bodies",
				"term_list_on(U, "+
					"    K, "+
					"    ν, "+
					"    p, "+
					"    λi:D. window_test_body(K(i), T), "+
					"    «groups», "+
					"    S, "+
					"    «read», "+
					"    «coordinates», "+
					"    t, "+
					"    L, "+
					"    k)",
				By(transported[0], windowBodies))
			_, packing := arg.ObtainAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
				"Unpack the letters into their digits, packing every digit assignment back into letters",
				"∃σ:((num → num) → num → num). "+
					"    (∀x:(num → num). "+
					"        x ∈ "+
					"        indexed_functions({j:num | j < card(«positions»)}, "+
					"            λj:num. 0, "+
					"            λj:num. additive_group(field_ring(F(fst(dp(j))))).carrier) ⇒ "+
					"        σ(x) ∈ indexed_functions(«coordinates», λl:num. 0, T.alphabet) ∧ "+
					"        (∀j:num. j < card(«positions») ⇒ ψ(fst(dp(j)), σ(x, fst(dp(j))), snd(dp(j))) = x(j))) ∧ "+
					"    term_list_on(U, "+
					"        K, "+
					"        ν, "+
					"        p, "+
					"        λi:D. "+
					"            fresh_context(K(i), "+
					"                card(«positions»), "+
					"                λj:num. additive_group(field_ring(F(fst(dp(j))))).carrier, "+
					"                λj:num. S(fst(dp(j)))), "+
					"        «groups», "+
					"        S, "+
					"        λl:num. λi:D. λx:(num → num). σ(x, l), "+
					"        «coordinates», "+
					"        t, "+
					"        L, "+
					"        k) ∧ "+
					"    ultra_equal(U, "+
					"        term_list_cost(U, "+
					"            K, "+
					"            ν, "+
					"            p, "+
					"            λi:D. "+
					"                fresh_context(K(i), "+
					"                    card(«positions»), "+
					"                    λj:num. additive_group(field_ring(F(fst(dp(j))))).carrier, "+
					"                    λj:num. S(fst(dp(j)))), "+
					"            «groups», "+
					"            S, "+
					"            λl:num. λi:D. λx:(num → num). σ(x, l), "+
					"            t, "+
					"            L, "+
					"            k), "+
					"        term_list_cost(U, "+
					"            K, "+
					"            ν, "+
					"            p, "+
					"            λi:D. window_test_body(K(i), T), "+
					"            «groups», "+
					"            S, "+
					"            «read», "+
					"            t, "+
					"            L, "+
					"            k))",
				By(
					system,
					arity,
					legs,
					tapped,
					site,
					letterData,
					digits,
					coding,
					groupData,
					windowList,
					WindowLetterUnpack.At(
						U,
						K,
						ν,
						p,
						T,
						a,
						arg.TermAs[Nat]("card(«positions»)"),
						S,
						arg.TermAs[Fun[Nat, Prod[Real, Real]]]("λh:num. S(fst(dp(h)))"),
						arg.TermAs[Fun[Nat, Nat]]("λh:num. fst(dp(h))"),
						arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λh:num. additive_group(field_ring(F(fst(dp(h)))))"),
						arg.TermAs[Op[Nat]]("λh:num. λb:num. ψ(fst(dp(h)), b, snd(dp(h)))"),
						G,
						arg.TermAs[Op[Nat]]("λl:num. λb:num. b"),
						t,
						L,
						k)))
			parts := arg.Conjuncts(
				packing,
				"Packing an assignment of digits gives an assignment of letters that reads back every digit",
				"The list lives on the digit context with the packed readings",
				"Its cost is that of the list on the window's bodies")
			packs, unpacked, costs := parts[0], parts[1], parts[2]
			costEqual := arg.Have(
				"The cost on the window's bodies is the cost on the letter contexts",
				"term_list_cost(U, K, ν, p, λi:D. window_test_body(K(i), T), «groups», S, «read», t, L, k) = "+
					"term_list_cost(U, K, ν, p, «letters», «groups», S, «read», t, L, k)",
				By(Normalized, windowBodies))
			digitCost := arg.Have(
				"The digit list costs what the letter list costs",
				"ultra_equal(U, "+
					"    term_list_cost(U, "+
					"        K, "+
					"        ν, "+
					"        p, "+
					"        «fresh»(card(«positions»), λh:num. fst(dp(h))), "+
					"        «groups», "+
					"        S, "+
					"        λc:num. λi:D. λx:(num → num). σ(x, c), "+
					"        t, "+
					"        L, "+
					"        k), "+
					"    term_list_cost(U, K, ν, p, «letters», «groups», S, «read», t, L, k))",
				By(costs, costEqual, carriers))
			arg.Take(arg.TermAs[Nat]("card(«positions»)"))
			arg.Take(arg.TermAs[Fun[Nat, Nat]]("λh:num. fst(dp(h))"))
			arg.Take(arg.TermAs[Fun[Nat, Nat]]("λh:num. snd(dp(h))"))
			arg.Take(arg.TermAs[Op[Nat]]("λc:num. λz₀:num. wp((c, z₀))"))
			arg.Take(arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("λc:num. λi:D. λx:(num → num). σ(x, c)"))
			arg.Do(SplitConjAll(
				Case(
					"Every digit decodes to a coordinate and an index that encode back to it",
					By(decode)),
				Case(
					"Every coordinate and index encode to a digit that decodes back to them",
					By(encode)),
				Case(
					"The packed letter at a coordinate lies in its group and decodes to the assigned digits",
					Derive(func(b *Argument) {
						c := b.FixAs[Nat]("c")
						inside := b.Assume()
						b.FixAs[D]("i")
						x := b.FixAs[Fun[Nat, Nat]]("x")
						assigned := b.Assume()
						member := b.Have(
							"The assignment lies in the digit alphabets",
							"x ∈ "+
								"indexed_functions({j:num | j < card(«positions»)}, "+
								"    λj:num. 0, "+
								"    λj:num. additive_group(field_ring(F(fst(dp(j))))).carrier)",
							By(assigned, carriers))
						packed := b.Conjuncts(
							GroupPremises(member, packs.At(x)),
							"The packed letters are an assignment of the window",
							"Each digit is read back from its coordinate's letter")
						b.Do(SplitConj(
							Case(
								"The packed letter lies in the coordinate's group",
								BySets(
									packed[0],
									inside,
									alphabet,
									data.At(c),
									indexed_functions.IndexedFunctionsDef.At(
										b.TermAs[Set[Nat]]("«coordinates»"),
										b.TermAs[Fun[Nat, Nat]]("λl:num. 0"),
										b.TermAs[Fun2[Nat, Nat, Bool]]("T.alphabet")))),
							Case(
								"The letter's coordinates are the assigned digits",
								Derive(func(e *Argument) {
									z0 := e.FixAs[Nat]("z₀")
									below := e.Assume()
									e.Show(
										"Read the digit at the encoded position",
										By(below, inside, packed[1], encode.At(c, z0)))
								}))))
					})),
				Case(
					"The list lives on the digit context",
					By(unpacked, carriers)),
				Case(
					"Its cost is that of the original list",
					By(
						ultra,
						digitCost,
						transported[1],
						probe_limit.UltraEqualTransitive.At(
							U,
							arg.TermAs[Fun[D, Real]](
								"term_list_cost(U, "+
									"    K, "+
									"    ν, "+
									"    p, "+
									"    «fresh»(card(«positions»), λh:num. fst(dp(h))), "+
									"    «groups», "+
									"    S, "+
									"    λc:num. λi:D. λx:(num → num). σ(x, c), "+
									"    t, "+
									"    L, "+
									"    k)"),
							arg.TermAs[Fun[D, Real]]("term_list_cost(U, K, ν, p, «letters», «groups», S, «read», t, L, k)"),
							arg.TermAs[Fun[D, Real]]("term_list_cost(U, K, ν, p, E, «groups», S, «read», t, L, k)")))),
			))
		})
	}),
})}

// FreshProductDigits — a finite family of admissible term lists, each on the
// fresh context of d leaves whose alphabets are the carriers of groups coding
// vectors of field digits, is one admissible list on the fresh context of all
// their digits: the blocks are multiplied by FreshBlocksProduct, the product
// folds to one fresh context of arity r·d whose coordinate s·d + l is leaf l of
// block s, the output terms are renumbered by block and position, the labels
// are relabeled onto the coordinates, and FreshLetterDigits unpacks every
// letter into its digits. The list's cost is bounded by whatever bounds the
// sum of the blocks' costs.
var FreshProductDigits = freshProductDigitsThm{family.Add(registry.ProofEntry{
	Name: "FreshProductDigits",
	Key:  "prop_768f408a73ae2f52",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀B:set(P). " +
			"∀d:num. " +
			"∀G:(P → num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀A₁:(P → field_ops(num)). " +
			"∀M:(P → num → num). " +
			"∀ψ:(P → num → num → num → num). " +
			"∀t:(P → num → gate_term(D)). " +
			"∀F:(P → D → num → cone_probe(A)). " +
			"∀n:(P → num). " +
			"∀δ:(num → P). " +
			"∀r:num. " +
			"∀Y:(D → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"0 < d",
			"B = image(δ, «indices»)",
			"injective_on(«indices», δ)",
			"∀l:num. l < d ⇒ fst(I(l)) < snd(I(l))",
			"∀q:P. q ∈ B ⇒ «encoded»(q)",
			"∀b:P. " +
				"    b ∈ B ⇒ " +
				"    term_list_on(U, K, ν, p, «block»(b), «groups»(b), I, «read», «active», t(b), F(b), n(b))",
			"ultra_below(U, " +
				"    Y, " +
				"    λi:D. " +
				"        Σ_{b∈B} term_list_cost(U, K, ν, p, «block»(b), «groups»(b), I, «read», t(b), F(b), n(b), i))",
		},
		Conclusion: "∃m k:num. " +
			"∃p₁:(num → P). " +
			"∃b j:(num → num). " +
			"∃ι:(P → num → num → num). " +
			"∃σ:(P → num → num). " +
			"∃ρ:(P → gate_term(D) → gate_term(D)). " +
			"∃W:(num → D → group_ops(num)). " +
			"∃J:(num → prod(real, real)). " +
			"∃y:(num → D → (num → num) → num). " +
			"∃N:set(num). " +
			"∃g:(num → prod(P, num)). " +
			"    «decode»(m, p₁, b, j, ι) ∧ " +
			"    «encode»(m, p₁, b, j, ι) ∧ " +
			"    «letters»(m, p₁, ι, σ, y) ∧ " +
			"    (∀b:P. b ∈ B ⇒ «relabels»(σ(b), ρ(b))) ∧ " +
			"    (∀a:P. ∀l:num. " +
			"        a ∈ B ∧ l < d ⇒ " +
			"        σ(a, l) ∈ N ∧ " +
			"        W(σ(a, l)) = (λi:D. G(a, l)) ∧ " +
			"        J(σ(a, l)) = I(l) ∧ " +
			"        (∀q:P. ∀u:num. q ∈ B ∧ u < d ∧ σ(a, l) = σ(q, u) ⇒ a = q ∧ l = u)) ∧ " +
			"    (∀s:num. s ∈ N ⇒ ∃a:P. ∃l:num. a ∈ B ∧ l < d ∧ σ(a, l) = s) ∧ " +
			"    (∀i:num. i < k ⇒ fst(g(i)) ∈ B ∧ snd(g(i)) < n(fst(g(i)))) ∧ " +
			"    (∀w:(P → real). (Σ_{i<k} w(fst(g(i)))) = Σ_{a∈B} &n(a) * w(a)) ∧ " +
			"    term_list_on(U, K, ν, p, «fresh»(m, p₁, b), W, J, y, N, «terms»(ρ, g), «probes»(g), k) ∧ " +
			"    ultra_below(U, " +
			"        Y, " +
			"        term_list_cost(U, K, ν, p, «fresh»(m, p₁, b), W, J, y, «terms»(ρ, g), «probes»(g), k))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{s:num | s < r}"},
			{Name: "active", Text: "{l:num | l < d}"},
			{Name: "read", Text: "λm:num. λi:D. λx:(num → num). x(m)"},
			{Name: "block", Text: "λb:P. λi:D. fresh_context(K(i), d, λl:num. G(b, l).carrier, I)"},
			{Name: "groups", Text: "λb:P. λl:num. λi:D. G(b, l)"},
			{Name: "encoded", Text: "λq:P. " +
				"    field_on(A₁(q)) ∧ " +
				"    finite(A₁(q).carrier) ∧ " +
				"    (∀l:num. l < d ⇒ vector_coding(A₁(q), M(q, l), G(q, l), ψ(q, l)))"},
			{Name: "relabels", Text: "λh:(num → num). λg:(gate_term(D) → gate_term(D)). " +
				"    (∀m:num. g(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀O:prod(real, real). ∀v:gate_term(D). " +
				"        g(term_map(α, X, O, v)) = term_map(α, X, O, g(v))) ∧ " +
				"    (∀v w:gate_term(D). g(term_sum(v, w)) = term_sum(g(v), g(w))) ∧ " +
				"    (∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀O:prod(real, real). ∀v w:gate_term(D). " +
				"        g(term_gate(β, X, O, v, w)) = term_gate(β, X, O, g(v), g(w)))"},
			{Name: "terms", Text: "λρ:(P → gate_term(D) → gate_term(D)). λg:(num → prod(P, num)). λs:num. " +
				"    ρ(fst(g(s)), t(fst(g(s)), snd(g(s))))"},
			{Name: "probes", Text: "λg:(num → prod(P, num)). λi:D. λs:num. F(fst(g(s)), i, snd(g(s)))"},
			{Name: "digits", Text: "λm:num. λo:(num → P). " +
				"    indexed_functions({h:num | h < m}, λh:num. 0, λh:num. A₁(o(h)).carrier)"},
			{Name: "fresh", Text: "λm:num. λo:(num → P). λb:(num → num). λi:D. " +
				"    fresh_context(K(i), m, λh:num. A₁(o(h)).carrier, λh:num. I(b(h)))"},
			{Name: "decode", Text: "λm:num. " +
				"λo:(num → P). " +
				"λb j:(num → num). " +
				"λι:(P → num → num → num). " +
				"∀h:num. " +
				"    h < m ⇒ o(h) ∈ B ∧ b(h) < d ∧ j(h) < M(o(h), b(h)) ∧ ι(o(h), b(h), j(h)) = h"},
			{Name: "encode", Text: "λm:num. " +
				"λo:(num → P). " +
				"λb j:(num → num). " +
				"λι:(P → num → num → num). " +
				"∀q:P. " +
				"∀l z:num. " +
				"    q ∈ B ∧ l < d ∧ z < M(q, l) ⇒ " +
				"    ι(q, l, z) < m ∧ o(ι(q, l, z)) = q ∧ b(ι(q, l, z)) = l ∧ j(ι(q, l, z)) = z"},
			{Name: "letters", Text: "λm:num. " +
				"λo:(num → P). " +
				"λι:(P → num → num → num). " +
				"λσ:(P → num → num). " +
				"λy:(num → D → (num → num) → num). " +
				"∀q:P. " +
				"∀l:num. " +
				"    q ∈ B ∧ l < d ⇒ " +
				"    ∀i:D. ∀x:(num → num). " +
				"        x ∈ «digits»(m, o) ⇒ " +
				"        y(σ(q, l), i, x) ∈ G(q, l).carrier ∧ " +
				"        (∀z:num. z < M(q, l) ⇒ ψ(q, l, y(σ(q, l), i, x), z) = x(ι(q, l, z)))"},
			{Name: "functional", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "agree", Text: "{i:D | E(r, i) = fresh_context(K(i), r * d, Q₁, I₁)}"},
			{Name: "leafField", Text: "λc:num. A₁(δ(div(c, d)))"},
			{Name: "leafLength", Text: "λc:num. M(δ(div(c, d)), rem(c, d))"},
			{Name: "leafGroup", Text: "λc:num. G(δ(div(c, d)), rem(c, d))"},
			{Name: "leafCode", Text: "λc:num. ψ(δ(div(c, d)), rem(c, d))"},
			{Name: "coordinateGroups", Text: "λc:num. λi:D. G(δ(div(c, d)), rem(c, d))"},
			{Name: "coordinateSectors", Text: "λc:num. I(rem(c, d))"},
			{Name: "coordinates", Text: "{c:num | c < r * d}"},
			{Name: "relabeled", Text: "λj:num. ρ₁(«terms»(ρ, g, j))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		B *Expr[Set[P]],
		d *Expr[Nat],
		G *Arrow2[P, Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		A1 *Arrow[P, FieldOps[Nat]],
		M *Arrow2[P, Nat, Nat],
		ψ *Expr[Fun[P, Fun3[Nat, Nat, Nat, Nat]]],
		t *Arrow2[P, Nat, GateTerm[D]],
		F *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
		n *Arrow[P, Nat],
		δ *Arrow[Nat, P],
		r *Expr[Nat],
		Y *Arrow[D, Real],
		system, positive, listed, injective, intervals, codes, blocks, bound Fact,
	) {
		position := arg.Have(
			"Every coordinate below r·d splits into a block index below r and a leaf below d",
			"∀c:num. c < r * d ⇒ div(c, d) < r ∧ rem(c, d) < d ∧ div(c, d) * d + rem(c, d) = c",
			Derive(func(b *Argument) {
				c := b.FixAs[Nat]("c")
				below := b.Assume()
				b.Show(
					"Divide with remainder by the block arity",
					ByArith(positive, below, nat_div_mod.Division.At(c, d)))
			}))
		address := arg.Have(
			"The coordinate s·d + l of leaf l of block s has quotient s and remainder l",
			"∀s l:num. l < d ⇒ div(s * d + l, d) = s ∧ rem(s * d + l, d) = l",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				l := b.FixAs[Nat]("l")
				leaf := b.Assume()
				b.Show(
					"The leaf index is the remainder",
					By(leaf, nat_div_mod.DivModMultAdd.At(d, l, s)))
			}))
		enumerated := arg.Have(
			"Every block is enumerated by an index below r",
			"∀q:P. q ∈ B ⇒ ∃s:num. s < r ∧ q = δ(s)",
			BySets(listed))
		inBlocks := arg.Have(
			"Every index below r enumerates a block",
			"∀s:num. s < r ⇒ δ(s) ∈ B",
			BySets(listed))
		groups := arg.Have(
			"Each leaf group is a finite abelian group",
			"∀b:P. ∀j:num. b ∈ B ∧ j < d ⇒ abelian_group_on(G(b, j)) ∧ finite(G(b, j).carrier)",
			Derive(func(b *Argument) {
				q := b.FixAs[P]("b")
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Show(
					"Read the group of the vector coding at the leaf",
					By(
						inside,
						codes.At(q),
						At(
							VectorCodingProjections, A1.Apply(q), M.Apply(q, j), G.Apply(q, j), b.TermAs[Op[Nat]]("ψ(b, j)"))))
			}))
		alphabets := arg.Have(
			"Each leaf alphabet is finite and holds the group identity",
			"∀b:P. ∀j:num. b ∈ B ∧ j < d ⇒ finite(G(b, j).carrier) ∧ G(b, j).carrier ≠ ∅",
			Derive(func(b *Argument) {
				q := b.FixAs[P]("b")
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				parts := b.Conjuncts(
					GroupPremises(inside, groups.At(q, j)),
					"The leaf group is abelian",
					"Its carrier is finite")
				b.Show(
					"The identity lies in the carrier",
					BySets(parts[1], group.OneIn.Read(abelian_group.GroupOn.Read(parts[0]))))
			}))
		factors := arg.Have(
			"Each block has finite inhabited alphabets and an admissible list on its fresh context",
			Statement{
				Binders:    "∀b:P.",
				Hypotheses: []string{"b ∈ B"},
				Conclusion: "(∀j:num. j < d ⇒ finite(G(b, j).carrier) ∧ G(b, j).carrier ≠ ∅) ∧ " +
					"term_list_on(U, K, ν, p, «block»(b), «groups»(b), I, «read», «active», t(b), F(b), n(b))",
			},
			By(alphabets, blocks))
		σ, W, J, u, _, product := arg.Obtain5As[Fun2[P, Nat, Nat], Fun2[Nat, D, GroupOps[Nat]], Fun[Nat, Prod[Real, Real]], Fun3[Nat, D, Fun[Nat, Nat], Nat], Fun2[P, GateTerm[D], GateTerm[D]]](
			"Multiply the blocks' fresh contexts in the order of the enumeration",
			"∃σ:(P → num → num). "+
				"∃W:(num → D → group_ops(num)). "+
				"∃J:(num → prod(real, real)). "+
				"∃u:(num → D → (num → num) → num). "+
				"∃ρ:(P → gate_term(D) → gate_term(D)). "+
				"    (∀b:P. ∀m:num. "+
				"        b ∈ B ∧ m ∈ «active» ⇒ "+
				"        W(σ(b, m)) = (λi:D. G(b, m)) ∧ J(σ(b, m)) = I(m) ∧ u(σ(b, m)) = «read»(m)) ∧ "+
				"    (∀b c:P. "+
				"        b ∈ B ∧ c ∈ B ∧ b ≠ c ⇒ "+
				"        ∀v:num. ¬(v ∈ image(σ(b), «active») ∧ v ∈ image(σ(c), «active»))) ∧ "+
				"    (∀b:P. "+
				"        b ∈ B ⇒ "+
				"        «relabels»(σ(b), ρ(b)) ∧ "+
				"        term_list_on(U, "+
				"            K, "+
				"            ν, "+
				"            p, "+
				"            «block»(b), "+
				"            W, "+
				"            J, "+
				"            u, "+
				"            image(σ(b), «active»), "+
				"            λj:num. ρ(b, t(b, j)), "+
				"            F(b), "+
				"            n(b))) ∧ "+
				"    (∃E:(num → D → cone_context(A)). "+
				"    ∃a:(num → num → D → (num → num) → num). "+
				"    ∃R:(num → set(num)). "+
				"    ∃v:(num → num → gate_term(D)). "+
				"    ∃L:(num → D → num → cone_probe(A)). "+
				"    ∃k:(num → num). "+
				"        E(0) = (λi:D. fresh_context(K(i), 0, λj:num. {0}, I)) ∧ "+
				"        R(0) = ∅ ∧ "+
				"        k(0) = 0 ∧ "+
				"        a(0) = u ∧ "+
				"        (∀s:num. "+
				"            (E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), «block»(δ(s), i))) ∧ "+
				"                R(suc(s)) = R(s) ∪ image(σ(δ(s)), «active») ∧ "+
				"                k(suc(s)) = n(δ(s)) + k(s) ∧ "+
				"                v(suc(s)) = "+
				"                (λj:num. COND(j < n(δ(s)), ρ(δ(s), t(δ(s), j)), v(s, j - n(δ(s))))) ∧ "+
				"                L(suc(s)) = "+
				"                (λi:D. λj:num. COND(j < n(δ(s)), F(δ(s), i, j), L(s, i, j - n(δ(s)))))) ∧ "+
				"            a(suc(s)) = "+
				"            (λm:num. "+
				"                COND(m ∈ R(suc(s)), "+
				"                    COND(m ∈ R(s), "+
				"                        probe_limit_carry(E(s), λi:D. λz:num. z, a(s, m)), "+
				"                        probe_limit_carry(«block»(δ(s)), "+
				"                            λi:D. λz:num. E(s, i).arity + z, "+
				"                            a(s, m))), "+
				"                    a(s, m)))) ∧ "+
				"        probe_limit_context(U, K, ν, E(r)) ∧ "+
				"        term_list_on(U, K, ν, p, E(r), W, J, a(r), R(r), v(r), L(r), k(r)) ∧ "+
				"        ultra_below(U, Y, term_list_cost(U, K, ν, p, E(r), W, J, a(r), v(r), L(r), k(r))))",
			By(
				system,
				listed,
				injective,
				intervals,
				factors,
				bound,
				FreshBlocksProduct.At(
					U,
					K,
					ν,
					p,
					B,
					d,
					arg.TermAs[Fun3[P, Nat, Nat, Bool]]("λb:P. λl:num. G(b, l).carrier"),
					I,
					arg.TermAs[Fun3[P, Nat, D, GroupOps[Nat]]]("«groups»"),
					arg.TermAs[Fun2[P, Nat, Prod[Real, Real]]]("λb:P. I"),
					arg.TermAs[Fun[P, Fun3[Nat, D, Fun[Nat, Nat], Nat]]]("λb:P. «read»"),
					t,
					F,
					n,
					δ,
					r,
					Y)))
		factorData := arg.Conjuncts(
			product,
			"Each leaf's label carries its group, sector and coordinate projection",
			"Distinct blocks have disjoint labels",
			"Each block's relabeled list reads the product's tables",
			"The product is built in stages")
		table, disjoint, trees := factorData[0], factorData[1], factorData[2]
		E, a, R, v, L, lengths := arg.Unpack5As[Fun2[Nat, D, ConeContext[A]], Fun[Nat, Fun3[Nat, D, Fun[Nat, Nat], Nat]], Fun[Nat, Set[Nat]], Fun2[Nat, Nat, GateTerm[D]], Fun3[Nat, D, Nat, ConeProbe[A]]](
			factorData[3])
		k, construction := arg.UnpackAs[Fun[Nat, Nat]](lengths)
		stages := arg.Conjuncts(
			construction,
			"The product starts from the fresh context of arity zero",
			"No label is active at the start",
			"The initial list is empty",
			"The initial readings are the coordinate projections",
			"Each stage multiplies by a block and prepends its terms",
			"The final context is admissible",
			"The final list is admissible",
			"Its cost bounds Y")
		Q1, I1, folded := arg.Obtain2As[Fun2[Nat, Nat, Bool], Fun[Nat, Prod[Real, Real]]](
			"On the fields the product of the r blocks is one fresh context of arity r·d",
			"∃Q₁:(num → set(num)). ∃I₁:(num → prod(real, real)). "+
				"    (∀i:D. field_on(K(i)) ⇒ E(r, i) = fresh_context(K(i), r * d, Q₁, I₁)) ∧ "+
				"    (∀h:num. h < r * d ⇒ Q₁(h) = «leafGroup»(h).carrier ∧ I₁(h) = I(rem(h, d)))",
			By(
				stages[0],
				stages[4],
				FreshProductFold.At(
					K, d, arg.TermAs[Fun3[Nat, Nat, Nat, Bool]]("λs:num. λl:num. G(δ(s), l).carrier"), I, E, r)))
		fold := arg.Conjuncts(
			folded,
			"On a field the product is the fresh context of all leaves",
			"Coordinate s·d + l has the alphabet and sector of leaf l of block s")
		readings := arg.Conjuncts(
			arg.Have(
				"The active labels are the leaves' labels, and the final reading at a label is its coordinate",
				"(∀j:num. j ∈ R(r) ⇔ ∃b:P. ∃m:num. b ∈ B ∧ m < d ∧ j = σ(b, m)) ∧ "+
					"(∀s m:num. s < r ∧ m < d ⇒ a(r, σ(δ(s), m)) = «read»(s * d + m))",
				By(
					listed,
					injective,
					disjoint,
					table,
					stages[0],
					stages[1],
					stages[3],
					stages[4],
					FreshProductReadings.At(
						K,
						B,
						d,
						arg.TermAs[Fun3[P, Nat, Nat, Bool]]("λb:P. λl:num. G(b, l).carrier"),
						I,
						δ,
						r,
						σ,
						u,
						E,
						a,
						R))),
			"The active labels are the leaves' labels",
			"The final reading at a label is its coordinate")
		_, g, renumbered := arg.Obtain2As[Fun[P, Nat], Fun[Nat, Prod[P, Nat]]](
			"Number the output terms by block and position",
			"∃f:(P → num). ∃g:(num → prod(P, num)). "+
				"    (∀j:num. "+
				"        j < k(r) ⇒ fst(g(j)) ∈ B ∧ snd(g(j)) < n(fst(g(j))) ∧ f(fst(g(j))) + snd(g(j)) = j) ∧ "+
				"    (∀p:P. ∀l:num. p ∈ B ∧ l < n(p) ⇒ f(p) + l < k(r) ∧ g(f(p) + l) = (p, l)) ∧ "+
				"    (∀w:(P → real). Σ_{j<k(r)} w(fst(g(j))) = Σ_{b∈B} &n(b) * w(b)) ∧ "+
				"    (∀U:set(set(D)). "+
				"    ∀K:(D → field_ops(A)). "+
				"    ∀ν:(D → A → real). "+
				"    ∀p:(D → site_tensor(A, num → real) → real). "+
				"    ∀C:(D → cone_context(A)). "+
				"    ∀Z:(num → D → group_ops(num)). "+
				"    ∀S:(num → prod(real, real)). "+
				"    ∀l:(num → D → (num → num) → num). "+
				"    ∀N:set(num). "+
				"        term_list_on(U, K, ν, p, C, Z, S, l, N, v(r), L(r), k(r)) ⇒ "+
				"        term_list_on(U, K, ν, p, C, Z, S, l, N, «terms»(ρ, g), «probes»(g), k(r)) ∧ "+
				"        term_list_cost(U, K, ν, p, C, Z, S, l, «terms»(ρ, g), «probes»(g), k(r)) = "+
				"        term_list_cost(U, K, ν, p, C, Z, S, l, v(r), L(r), k(r)))",
			By(
				listed,
				injective,
				stages[2],
				stages[4],
				VectorDigitProductReadings.At(
					B,
					δ,
					r,
					n,
					k,
					arg.TermAs[Fun2[P, Nat, GateTerm[D]]]("λb:P. λj:num. ρ(b, t(b, j))"),
					F,
					v,
					L)))
		outputs := arg.Conjuncts(
			renumbered,
			"Each output names a block and a position below its length",
			"Each block position is an output",
			"Weights sum over the blocks with their lengths",
			"Renumbering keeps any list and its cost")
		reordered := arg.Conjuncts(
			arg.Have(
				"The product list, renumbered by block and position, at the same cost",
				"term_list_on(U, K, ν, p, E(r), W, J, a(r), R(r), «terms»(ρ, g), «probes»(g), k(r)) ∧ "+
					"term_list_cost(U, K, ν, p, E(r), W, J, a(r), «terms»(ρ, g), «probes»(g), k(r)) = "+
					"term_list_cost(U, K, ν, p, E(r), W, J, a(r), v(r), L(r), k(r))",
				By(
					stages[6],
					outputs[3].At(
						U,
						K,
						ν,
						p,
						arg.TermAs[Fun[D, ConeContext[A]]]("E(r)"),
						W,
						J,
						arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("a(r)"),
						arg.TermAs[Set[Nat]]("R(r)")))),
			"The renumbered list is admissible",
			"Its cost is the product's")
		_, _, relabeled := arg.Obtain2As[Fun[Nat, Nat], Fun[GateTerm[D], GateTerm[D]]](
			"Relabel the product's labels onto the coordinates s·d + l",
			"∃σ₁:(num → num). ∃ρ₁:(gate_term(D) → gate_term(D)). "+
				"    (∀s m:num. s < r ∧ m < d ⇒ σ₁(σ(δ(s), m)) = s * d + m) ∧ "+
				"    «relabels»(σ₁, ρ₁) ∧ "+
				"    term_list_on(U, "+
				"        K, "+
				"        ν, "+
				"        p, "+
				"        E(r), "+
				"        «coordinateGroups», "+
				"        «coordinateSectors», "+
				"        «read», "+
				"        «coordinates», "+
				"        λj:num. ρ₁(«terms»(ρ, g, j)), "+
				"        «probes»(g), "+
				"        k(r)) ∧ "+
				"    ultra_equal(U, "+
				"        term_list_cost(U, "+
				"            K, "+
				"            ν, "+
				"            p, "+
				"            E(r), "+
				"            «coordinateGroups», "+
				"            «coordinateSectors», "+
				"            «read», "+
				"            λj:num. ρ₁(«terms»(ρ, g, j)), "+
				"            «probes»(g), "+
				"            k(r)), "+
				"        term_list_cost(U, K, ν, p, E(r), W, J, a(r), «terms»(ρ, g), «probes»(g), k(r)))",
			By(
				system,
				stages[5],
				positive,
				listed,
				table,
				readings[0],
				readings[1],
				reordered[0],
				FreshProductCoordinates.At(
					U,
					K,
					ν,
					p,
					B,
					d,
					arg.TermAs[Fun3[P, Nat, D, GroupOps[Nat]]]("«groups»"),
					arg.TermAs[Fun2[P, Nat, Prod[Real, Real]]]("λb:P. I"),
					δ,
					r,
					σ,
					W,
					J,
					arg.TermAs[Fun[D, ConeContext[A]]]("E(r)"),
					arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("a(r)"),
					arg.TermAs[Set[Nat]]("R(r)"),
					arg.TermAs[Fun[Nat, GateTerm[D]]]("«terms»(ρ, g)"),
					arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»(g)"),
					arg.TermAs[Nat]("k(r)"))))
		coords := arg.Conjuncts(
			relabeled,
			"Leaf l of block s has the coordinate s·d + l",
			"The coordinate relabeling sends each leaf to its coordinate",
			"It passes through a map",
			"It passes through a sum",
			"It passes through a gate",
			"The relabeled list lives on the coordinates",
			"Its cost is the renumbered list's")
		large := arg.Have(
			"The system is an ultrafilter carrying tensor functionals on a large set",
			"ultra_on(U) ∧ «functional» ∈ U",
			By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
		contained := arg.Have(
			"Where the index carries a tensor functional its "+
				"field is a field, so the product is the fresh context",
			"«functional» ⊆ «agree»",
			BySets(fold[0], tensor_functional.TensorFunctionalValuation, ultrametric_log_abs.LogAbsField))
		agree := arg.Have(
			"The product is the fresh context almost everywhere",
			"«agree» ∈ U",
			By(large, contained, ultrafilter.UltraOnDef.At(U)))
		data := arg.Have(
			"Each coordinate's sector has positive width, its alphabet is its "+
				"leaf group's carrier, and its leaf's field codes the leaf group",
			Statement{
				Binders:    "∀c:num.",
				Hypotheses: []string{"c < r * d"},
				Conclusion: "fst(I₁(c)) < snd(I₁(c)) ∧ " +
					"Q₁(c) = «leafGroup»(c).carrier ∧ " +
					"field_on(«leafField»(c)) ∧ " +
					"finite(«leafField»(c).carrier) ∧ " +
					"vector_coding(«leafField»(c), «leafLength»(c), «leafGroup»(c), «leafCode»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Nat]("c")
				below := b.Assume()
				b.Show(
					"Read the leaf of the coordinate",
					By(
						Normalized,
						below,
						position.At(c),
						fold[1].At(c),
						intervals.At(b.TermAs[Nat]("rem(c, d)")),
						inBlocks.At(b.TermAs[Nat]("div(c, d)")),
						codes.At(b.TermAs[P]("δ(div(c, d))"))))
			}))
		same := arg.Have(
			"The leaves' sectors agree with the product's sectors on the coordinates",
			"∀c:num. c < r * d ⇒ «coordinateSectors»(c) = I₁(c)",
			By(fold[1]))
		m, _, z, _, y, unpacked := arg.Obtain5As[Nat, Fun[Nat, Nat], Fun[Nat, Nat], Fun2[Nat, Nat, Nat], Fun3[Nat, D, Fun[Nat, Nat], Nat]](
			"Unpack the letters of the product into their field digits",
			"∃m:num. ∃c₁ z:(num → num). ∃ι:(num → num → num). ∃y:(num → D → (num → num) → num). "+
				"    (∀h:num. h < m ⇒ c₁(h) < r * d ∧ z(h) < «leafLength»(c₁(h)) ∧ ι(c₁(h), z(h)) = h) ∧ "+
				"    (∀c z₀:num. "+
				"        c < r * d ∧ z₀ < «leafLength»(c) ⇒ "+
				"        ι(c, z₀) < m ∧ c₁(ι(c, z₀)) = c ∧ z(ι(c, z₀)) = z₀) ∧ "+
				"    (∀c:num. "+
				"        c < r * d ⇒ "+
				"        ∀i:D. ∀x:(num → num). "+
				"            x ∈ "+
				"            indexed_functions({h:num | h < m}, λh:num. 0, λh:num. «leafField»(c₁(h)).carrier) ⇒ "+
				"            y(c, i, x) ∈ «leafGroup»(c).carrier ∧ "+
				"            (∀z₀:num. z₀ < «leafLength»(c) ⇒ «leafCode»(c, y(c, i, x), z₀) = x(ι(c, z₀)))) ∧ "+
				"    term_list_on(U, "+
				"        K, "+
				"        ν, "+
				"        p, "+
				"        λi:D. "+
				"            fresh_context(K(i), "+
				"                m, "+
				"                λh:num. «leafField»(c₁(h)).carrier, "+
				"                λh:num. «coordinateSectors»(c₁(h))), "+
				"        «coordinateGroups», "+
				"        «coordinateSectors», "+
				"        y, "+
				"        «coordinates», "+
				"        «relabeled», "+
				"        «probes»(g), "+
				"        k(r)) ∧ "+
				"    ultra_equal(U, "+
				"        term_list_cost(U, "+
				"            K, "+
				"            ν, "+
				"            p, "+
				"            λi:D. "+
				"                fresh_context(K(i), "+
				"                    m, "+
				"                    λh:num. «leafField»(c₁(h)).carrier, "+
				"                    λh:num. «coordinateSectors»(c₁(h))), "+
				"            «coordinateGroups», "+
				"            «coordinateSectors», "+
				"            y, "+
				"            «relabeled», "+
				"            «probes»(g), "+
				"            k(r)), "+
				"        term_list_cost(U, "+
				"            K, "+
				"            ν, "+
				"            p, "+
				"            E(r), "+
				"            «coordinateGroups», "+
				"            «coordinateSectors», "+
				"            «read», "+
				"            «relabeled», "+
				"            «probes»(g), "+
				"            k(r)))",
			By(
				system,
				stages[5],
				agree,
				data,
				same,
				coords[5],
				FreshLetterDigits.At(
					U,
					K,
					ν,
					p,
					arg.TermAs[Fun[D, ConeContext[A]]]("E(r)"),
					arg.TermAs[Nat]("r * d"),
					Q1,
					I1,
					arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«coordinateSectors»"),
					arg.TermAs[Fun[Nat, FieldOps[Nat]]]("«leafField»"),
					arg.TermAs[Fun[Nat, Nat]]("«leafLength»"),
					arg.TermAs[Fun[Nat, GroupOps[Nat]]]("«leafGroup»"),
					arg.TermAs[Fun3[Nat, Nat, Nat, Nat]]("«leafCode»"),
					arg.TermAs[Fun[Nat, GateTerm[D]]]("«relabeled»"),
					arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«probes»(g)"),
					arg.TermAs[Nat]("k(r)"))))
		digits := arg.Conjuncts(
			unpacked,
			"Each digit decodes to a coordinate and an index below its leaf's length",
			"Each coordinate and index below its leaf's length encode to a digit",
			"The packed letter at a coordinate reads back the digits of its leaf",
			"The list lives on the digit context",
			"Its cost is the coordinate list's")
		leafBound := arg.Have(
			"The coordinate of a leaf lies below r·d",
			"∀s l:num. s < r ∧ l < d ⇒ suc(s) * d ≤ r * d ∧ s * d + l < r * d",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				b.FixAs[Nat]("l")
				inside := b.Assume()
				b.Show(
					"Scale the block bound by the arity",
					ByArith(inside))
			}))
		labelOf := arg.Have(
			"Every leaf of a block has the coordinate of its block index and leaf index",
			"∀q:P. ∀l:num. q ∈ B ∧ l < d ⇒ ∃s:num. s < r ∧ q = δ(s) ∧ σ₁(σ(q, l)) = s * d + l",
			Derive(func(b *Argument) {
				q := b.FixAs[P]("q")
				b.FixAs[Nat]("l")
				inside := b.Assume()
				b.Show(
					"Take the block's index in the enumeration",
					By(inside, enumerated.At(q), coords[0]))
			}))
		composed := arg.Have(
			"The block relabeling followed by the coordinate relabeling respects every term constructor",
			"∀b:P. b ∈ B ⇒ «relabels»(λl:num. σ₁(σ(b, l)), λv:gate_term(D). ρ₁(ρ(b, v)))",
			Derive(func(b *Argument) {
				q := b.FixAs[P]("b")
				inside := b.Assume()
				b.Show(
					"Compose the four clauses",
					By(inside, trees.At(q), coords[1], coords[2], coords[3], coords[4]))
			}))
		arg.Take(m)
		arg.Take(arg.TermAs[Nat]("k(r)"))
		arg.Take(arg.TermAs[Fun[Nat, P]]("λh:num. δ(div(c₁(h), d))"))
		arg.Take(arg.TermAs[Fun[Nat, Nat]]("λh:num. rem(c₁(h), d)"))
		arg.Take(z)
		arg.Take(arg.TermAs[Fun3[P, Nat, Nat, Nat]]("λq:P. λl z₀:num. ι(σ₁(σ(q, l)), z₀)"))
		arg.Take(arg.TermAs[Fun2[P, Nat, Nat]]("λq:P. λl:num. σ₁(σ(q, l))"))
		arg.Take(arg.TermAs[Fun2[P, GateTerm[D], GateTerm[D]]]("λq:P. λv:gate_term(D). ρ₁(ρ(q, v))"))
		arg.Take(arg.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«coordinateGroups»"))
		arg.Take(arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«coordinateSectors»"))
		arg.Take(y)
		arg.Take(arg.TermAs[Set[Nat]]("«coordinates»"))
		arg.Take(g)
		arg.Do(SplitConjAll(
			Case(
				"Every digit decodes to a block, a leaf and an index that encode back to it",
				Derive(func(b *Argument) {
					h := b.FixAs[Nat]("h")
					below := b.Assume()
					b.Show(
						"Read the digit's coordinate as leaf rem(c, d) of block div(c, d)",
						By(
							below,
							digits[0].At(h),
							position.At(b.TermAs[Nat]("c₁(h)")),
							inBlocks.At(b.TermAs[Nat]("div(c₁(h), d)")),
							coords[0].At(b.TermAs[Nat]("div(c₁(h), d)"), b.TermAs[Nat]("rem(c₁(h), d)"))))
				})),
			Case(
				"Every block, leaf and index encode to a digit that decodes back to them",
				Derive(func(b *Argument) {
					q := b.FixAs[P]("q")
					l := b.FixAs[Nat]("l")
					z0 := b.FixAs[Nat]("z₂")
					inside := b.Assume()
					parts := b.Conjuncts(
						inside,
						"The block is active",
						"The leaf lies below the arity",
						"The index lies below the leaf's length")
					s, located := b.ObtainAs[Nat](
						"The leaf's coordinate",
						"∃s:num. s < r ∧ q = δ(s) ∧ σ₁(σ(q, l)) = s * d + l",
						By(parts[0], parts[1], labelOf.At(q, l)))
					where := b.Conjuncts(
						located,
						"The block index lies below r",
						"The block is the enumerated one",
						"The leaf's coordinate is s·d + l")
					b.Show(
						"Encode at the leaf's coordinate",
						By(
							parts[1],
							parts[2],
							where[0],
							where[1],
							where[2],
							address.At(s, l),
							leafBound.At(s, l),
							digits[1].At(b.TermAs[Nat]("s * d + l"), z0)))
				})),
			Case(
				"The packed letter at a leaf's coordinate lies in its group and decodes to the assigned digits",
				Derive(func(b *Argument) {
					q := b.FixAs[P]("q")
					l := b.FixAs[Nat]("l")
					inside := b.Assume()
					parts := b.Conjuncts(
						inside,
						"The block is active",
						"The leaf lies below the arity")
					s, located := b.ObtainAs[Nat](
						"The leaf's coordinate",
						"∃s:num. s < r ∧ q = δ(s) ∧ σ₁(σ(q, l)) = s * d + l",
						By(parts[0], parts[1], labelOf.At(q, l)))
					where := b.Conjuncts(
						located,
						"The block index lies below r",
						"The block is the enumerated one",
						"The leaf's coordinate is s·d + l")
					i := b.FixAs[D]("i")
					x := b.FixAs[Fun[Nat, Nat]]("x")
					assigned := b.Assume()
					b.Show(
						"Read the packed letter at the leaf's coordinate",
						By(
							Normalized,
							assigned,
							parts[1],
							where[0],
							where[1],
							where[2],
							address.At(s, l),
							leafBound.At(s, l),
							digits[2].At(b.TermAs[Nat]("s * d + l"), i, x)))
				})),
			Case(
				"The composed relabeling respects every term constructor",
				By(composed)),
			Case(
				"Each leaf's coordinate is active, carries the leaf's group and sector, and is the leaf's alone",
				Derive(func(b *Argument) {
					q := b.FixAs[P]("a₁")
					l := b.FixAs[Nat]("l")
					inside := b.Assume()
					parts := b.Conjuncts(
						inside,
						"The block is active",
						"The leaf lies below the arity")
					s, located := b.ObtainAs[Nat](
						"The leaf's coordinate",
						"∃s:num. s < r ∧ a₁ = δ(s) ∧ σ₁(σ(a₁, l)) = s * d + l",
						By(parts[0], parts[1], labelOf.At(q, l)))
					where := b.Conjuncts(
						located,
						"The block index lies below r",
						"The block is the enumerated one",
						"The leaf's coordinate is s·d + l")
					coordinate := b.Have(
						"The coordinate's quotient and remainder are the block index and the leaf, and it lies below r·d",
						"div(σ₁(σ(a₁, l)), d) = s ∧ rem(σ₁(σ(a₁, l)), d) = l ∧ σ₁(σ(a₁, l)) < r * d",
						By(Normalized, parts[1], where[0], where[2], address.At(s, l), leafBound.At(s, l)))
					b.Do(SplitConj(
						Case(
							"The coordinate is active and carries the leaf's group and sector",
							By(Normalized, coordinate, where[1])),
						Case(
							"Two leaves with the same coordinate have the same block index and leaf",
							Derive(func(e *Argument) {
								o := e.FixAs[P]("q")
								w := e.FixAs[Nat]("u₁")
								other := e.Assume()
								oparts := e.Conjuncts(
									other,
									"The other block is active",
									"The other leaf lies below the arity",
									"The two coordinates coincide")
								s1, olocated := e.ObtainAs[Nat](
									"The other leaf's coordinate",
									"∃s:num. s < r ∧ q = δ(s) ∧ σ₁(σ(q, u₁)) = s * d + u₁",
									By(oparts[0], oparts[1], labelOf.At(o, w)))
								owhere := e.Conjuncts(
									olocated,
									"The other block index lies below r",
									"The other block is the enumerated one",
									"The other leaf's coordinate is s·d + u")
								e.Show(
									"Equal coordinates have equal quotients and remainders",
									By(
										Normalized,
										parts[1],
										oparts[1],
										where[1],
										where[2],
										owhere[1],
										owhere[2],
										oparts[2],
										address.At(s, l),
										address.At(s1, w)))
							}))))
				})),
			Case(
				"Every active coordinate is the coordinate of a leaf",
				Derive(func(b *Argument) {
					s := b.FixAs[Nat]("s")
					inside := b.Assume()
					b.Take(b.TermAs[P]("δ(div(s, d))"))
					b.Take(b.TermAs[Nat]("rem(s, d)"))
					b.Show(
						"Leaf rem(s, d) of block div(s, d) has coordinate s",
						BySets(
							inside,
							position.At(s),
							inBlocks.At(b.TermAs[Nat]("div(s, d)")),
							coords[0].At(b.TermAs[Nat]("div(s, d)"), b.TermAs[Nat]("rem(s, d)"))))
				})),
			Case(
				"Every output names a block and a position below its length",
				By(outputs[0])),
			Case(
				"Weights sum over the blocks with their lengths",
				By(outputs[2])),
			Case(
				"The list lives on the digit context",
				By(digits[3])),
			Case(
				"Its cost is bounded by Y",
				By(
					large,
					digits[4],
					coords[6],
					reordered[1],
					stages[7],
					At(probe_limit.UltraEqualTransitive, U),
					At(probe_limit.UltraBelowRightOfEqual, U, Y))),
		))
	}),
})}
