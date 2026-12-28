package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermDisjointCostSum — a finite family of term lists admits disjoint input
// numbers without changing the total cost along the ultrafilter. Extend
// each block's numbering through the term constructors, then sum the
// cost equalities over the blocks.
var TermDisjointCostSum = termDisjointCostSumThm{family.Add(registry.ProofEntry{
	Name: "TermDisjointCostSum",
	Key:  "prop_676666df7f42a537",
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
			"∀n:(P → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"finite(B)",
			"finite(N)",
			"∀b:P. " +
				"    b ∈ B ⇒ " +
				"    probe_limit_context(U, K, ν, C(b)) ∧ " +
				"    term_list_on(U, K, ν, p, C(b), Z(b), S(b), l(b), N, t(b), F(b), n(b))",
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
			"    ultra_equal(U, λi:D. Σ_{b∈B} «after»(W, J, u, ρ, b, i), λi:D. Σ_{b∈B} «before»(b, i))",
		Abbrev: Abbrev{
			{Name: "relabels", Text: "λh:(num → num). λr:(gate_term(D) → gate_term(D)). " +
				"    (∀m:num. r(term_leaf(m)) = term_leaf(h(m))) ∧ " +
				"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). " +
				"        r(term_map(α, X, I, v)) = term_map(α, X, I, r(v))) ∧ " +
				"    (∀v w:gate_term(D). r(term_sum(v, w)) = term_sum(r(v), r(w))) ∧ " +
				"    (∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). " +
				"        r(term_gate(β, X, I, v, w)) = term_gate(β, X, I, r(v), r(w)))"},
			{Name: "renamed", Text: "λr:(gate_term(D) → gate_term(D)). λb:P. λj:num. r(t(b, j))"},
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
				"λr:(gate_term(D) → gate_term(D)). " +
				"λb:P. " +
				"    term_list_on(U, K, ν, p, C(b), W, J, u, image(h, N), «renamed»(r, b), F(b), n(b))"},
		},
	},
		func(a *Argument,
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
			system, finiteB, finiteN, lists Fact,
		) {
			type reading = Fun3[Nat, D, Fun[Nat, Nat], Nat]
			type relabel = Fun[GateTerm[D], GateTerm[D]]
			σ, W, J, u, blocks := a.Unpack4As[Fun2[P, Nat, Nat], Fun2[Nat, D, GroupOps[Nat]], Fun[Nat, Prod[Real, Real]], reading](
				GroupPremises(finiteB, finiteN, TermInputBlocks.At(B, N, Z, S, l)), "σ", "W", "J", "u")
			data := a.Conjuncts(
				blocks,
				"Each address retains its group, sector and reading",
				"Distinct blocks use disjoint addresses")
			extensions := a.Have(
				"Each numbering extends to all gate terms",
				"∀b:P. ∃r:(gate_term(D) → gate_term(D)). «relabels»(σ(b), r)",
				Derive(func(d *Argument) {
					d.FixAs[P]("b")
					d.Show(
						"Extend the leaf assignment by recursion",
						By(TermRelabelExists.At[D](d.TermAs[Fun[Nat, Nat]]("σ(b)"))))
				}))
			ρ, rules := a.ObtainAs[Fun[P, relabel]](
				"Choose one extension for each block",
				"∃ρ:(P → gate_term(D) → gate_term(D)). ∀b:P. «relabels»(σ(b), ρ(b))",
				By(extensions),
				Named("ρ"))
			preserved := a.Have(
				"Relabeling preserves each list and its cost",
				Statement{
					Binders:    "∀b:P.",
					Hypotheses: []string{"b ∈ B"},
					Conclusion: "«valid»(W, J, u, σ(b), ρ(b), b) ∧ ultra_equal(U, «after»(W, J, u, ρ, b), «before»(b))",
				},
				Derive(func(d *Argument) {
					b := d.FixAs[P]("b")
					active := d.Assume()
					context := d.TermAs[Fun[D, ConeContext[A]]]("C(b)")
					groups := d.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("Z(b)")
					sectors := d.TermAs[Fun[Nat, Prod[Real, Real]]]("S(b)")
					values := d.TermAs[reading]("l(b)")
					terms := d.TermAs[Fun[Nat, GateTerm[D]]]("t(b)")
					probes := d.TermAs[Fun2[D, Nat, ConeProbe[A]]]("F(b)")
					tempered := d.Have(
						"Every address in this block carries a tempered input",
						"∀v:num. v ∈ image(σ(b), N) ⇒ probe_limit_tempered(U, K, ν, p, C(b), W(v), J(v), u(v))",
						Simp(Fwd(set_image.ForallInImage)),
						Derive(func(e *Argument) {
							m := e.FixAs[Nat]("m")
							local := e.Assume()
							e.Show(
								"Read the original list at the corresponding local input",
								By(
									active,
									local,
									data[0].At(b, m),
									lists.At(b),
									TermListOnDef.At(U, K, ν, p, context, groups, sectors, values, N, terms, probes, n.Apply(b))))
						}))
					matching := d.Have(
						"The local inputs land in this block with all assignments intact",
						"(∀m:num. m ∈ N ⇒ σ(b, m) ∈ image(σ(b), N) ∧ W(σ(b, m)) = Z(b, m) ∧ J(σ(b, m)) = S(b, m)) ∧ "+
							"(∀m:num. m ∈ N ⇒ u(σ(b, m)) = l(b, m))",
						By(active, data[0].At(b), set_image.FunInImage))
					d.Show(
						"Use the relabeling law on the image of this block",
						By(
							system,
							active,
							lists.At(b),
							rules.At(b),
							matching,
							tempered,
							TermRelabelCost.At(
								d.TermAs[Fun[Nat, Nat]]("σ(b)"),
								d.TermAs[relabel]("ρ(b)"),
								U,
								K,
								ν,
								p,
								context,
								groups,
								W,
								sectors,
								J,
								N,
								d.TermAs[Set[Nat]]("image(σ(b), N)"),
								values,
								u,
								terms,
								probes,
								n.Apply(b))))
				}))
			a.Take(σ)
			a.Take(W)
			a.Take(J)
			a.Take(u)
			a.Take(ρ)
			a.Show(
				"The disjoint lists have the original total cost",
				SplitConj(
					Case(
						"The extensions respect the constructors on the disjoint blocks",
						By(blocks, rules, preserved)),
					Case(
						"Finite sums preserve equality along the ultrafilter",
						By(
							system,
							finiteB,
							preserved,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							probe_limit.UltraEqualFiniteSum.At(
								U, B, a.TermAs[Fun2[P, D, Real]]("«after»(W, J, u, ρ)"), a.TermAs[Fun2[P, D, Real]]("«before»"))))))
		}),
})}
