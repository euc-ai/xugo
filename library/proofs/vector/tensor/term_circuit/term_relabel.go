package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermRelabelExists extends any renumbering of the inputs to gate terms.
// Recursion replaces each leaf and rebuilds each internal node from the
// relabelled children, retaining its maps, groups and sector.
var TermRelabelExists = termRelabelExistsThm{family.Add(registry.ProofEntry{
	Name: "TermRelabelExists",
	Key:  "prop_4029036db62a3c68",
	Build: family.Theorem("∀σ:(num → num). ∃ρ:(gate_term(D) → gate_term(D)). "+
		"    (∀m:num. ρ(term_leaf(m)) = term_leaf(σ(m))) ∧ "+
		"    (∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). "+
		"        ρ(term_map(α, X, I, v)) = term_map(α, X, I, ρ(v))) ∧ "+
		"    (∀v w:gate_term(D). ρ(term_sum(v, w)) = term_sum(ρ(v), ρ(w))) ∧ "+
		"    (∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). "+
		"        ρ(term_gate(β, X, I, v, w)) = term_gate(β, X, I, ρ(v), ρ(w)))",
		func(a *Argument, σ *Arrow[Nat, Nat]) {
			type T = GateTerm[D]
			type groups = Fun[D, GroupOps[Nat]]
			type sector = Prod[Real, Real]
			type unary = Fun2[T, T, T]
			type binary = Fun2[T, T, unary]
			leaf := a.TermAs[Fun[Nat, T]]("λm:num. term_leaf(σ(m))")
			image := a.TermAs[Fun3[Fun2[D, Nat, Nat], groups, sector, unary]](
				"λα:(D → num → num). λX:(D → group_ops(num)). λI:prod(real, real). λt x:gate_term(D). " +
					"    term_map(α, X, I, x)")
			sum := a.TermAs[binary]("λt u x y:gate_term(D). term_sum(x, y)")
			gate := a.TermAs[Fun3[Fun3[D, Nat, Nat, Nat], groups, sector, binary]](
				"λβ:(D → num → num → num). λX:(D → group_ops(num)). λI:prod(real, real). λt u x y:gate_term(D). " +
					"    term_gate(β, X, I, x, y)")
			recursion := gateTermRecursionThm{GateTermData.Recursion}
			a.Do(By(recursion.At(leaf, image, sum, gate)))
		}),
})}

// TermRelabelFormed — relabeling inputs with the same groups and sectors
// preserves formation and the output group and sector of every formed term.
var TermRelabelFormed = termRelabelFormedThm{family.Add(registry.ProofEntry{
	Name: "TermRelabelFormed",
	Key:  "prop_d7b4c0bae27854e8",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(num → num). " +
			"∀ρ:(gate_term(D) → gate_term(D)). " +
			"∀U:set(set(D)). " +
			"∀Z W:(num → D → group_ops(num)). " +
			"∀S J:(num → prod(real, real)). " +
			"∀N M:set(num). " +
			"∀t:gate_term(D).",
		Hypotheses: []string{
			"∀m:num. ρ(term_leaf(m)) = term_leaf(σ(m))",
			"∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). " +
				"    ρ(term_map(α, X, I, v)) = term_map(α, X, I, ρ(v))",
			"∀v w:gate_term(D). ρ(term_sum(v, w)) = term_sum(ρ(v), ρ(w))",
			"∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). " +
				"    ρ(term_gate(β, X, I, v, w)) = term_gate(β, X, I, ρ(v), ρ(w))",
			"∀m:num. m ∈ N ⇒ σ(m) ∈ M ∧ W(σ(m)) = Z(m) ∧ J(σ(m)) = S(m)",
			"term_formed(U, Z, S, N, t)",
		},
		Conclusion: "term_formed(U, W, J, M, ρ(t)) ∧ " +
			"term_group(W, ρ(t)) = term_group(Z, t) ∧ " +
			"term_sector(J, ρ(t)) = term_sector(S, t)",
	},
		func(
			a *Argument,
			σ *Arrow[Nat, Nat],
			ρ *Arrow[GateTerm[D], GateTerm[D]],
			U *Expr[Set[Set[D]]],
			Z, W *Arrow2[Nat, D, GroupOps[Nat]],
			S, J *Arrow[Nat, Prod[Real, Real]],
			N, M *Expr[Set[Nat]],
			t *Expr[GateTerm[D]],
			onLeaf, onMap, onSum, onGate, inputs, formed Fact,
		) {
			preserved := a.TermAs[Set[GateTerm[D]]](
				"λv:gate_term(D). " +
					"    term_formed(U, Z, S, N, v) ⇒ " +
					"    term_formed(U, W, J, M, ρ(v)) ∧ " +
					"    term_group(W, ρ(v)) = term_group(Z, v) ∧ " +
					"    term_sector(J, ρ(v)) = term_sector(S, v)")
			a.Show(
				"Carry the output group and sector through the induction so each parent sees the same inputs",
				ByInduction(At(GateTermData.Induct, preserved, t), formed,
					Case(
						"A leaf reads its group and sector at the new index",
						Simp(Fwd(onLeaf), Fwd(TermFormedDef), Fwd(TermGroupDef), Fwd(TermSectorDef)),
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							leaf := b.Assume()
							b.Show(
								"The new index belongs to M and carries the original leaf data",
								By(leaf, inputs.At(m)))
						})),
					Case(
						"A map keeps its target group and sector",
						StripQuant(),
						Simp(Fwd(onMap), Fwd(TermFormedDef), Fwd(TermGroupDef), Fwd(TermSectorDef)),
						Derive(func(b *Argument) {
							child := b.Assume()
							b.Show(
								"The child's group and sector preserve the homomorphism and containment conditions",
								By(child))
						})),
					Case(
						"A sum takes its output from the first summand",
						StripQuant(),
						Simp(Fwd(onSum), Fwd(TermFormedDef), Fwd(TermGroupDef), Fwd(TermSectorDef)),
						Derive(func(b *Argument) {
							left, right := b.Assume(), b.Assume()
							b.Show(
								"The summands still agree on the sector and almost everywhere on the group",
								By(left, right))
						})),
					Case(
						"A gate keeps its target group and intermediate sector",
						StripQuant(),
						Simp(Fwd(onGate), Fwd(TermFormedDef), Fwd(TermGroupDef), Fwd(TermSectorDef)),
						Derive(func(b *Argument) {
							left, right := b.Assume(), b.Assume()
							b.Show(
								"The two inputs preserve biadditivity and the ordering of sectors",
								By(left, right))
						}))))
		}),
})}

// TermRelabelRealization — a realization of a relabeled term pulls back
// along the relabeling when the leaf groups, sectors and values agree.
var TermRelabelRealization = termRelabelRealizationThm{family.Add(registry.ProofEntry{
	Name: "TermRelabelRealization",
	Key:  "prop_cae73a14f5323b7b",
	Build: family.Theorem(Statement{
		Binders: "∀σ:(num → num). " +
			"∀ρ:(gate_term(D) → gate_term(D)). " +
			"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z W:(num → D → group_ops(num)). " +
			"∀S J:(num → prod(real, real)). " +
			"∀N M:set(num). " +
			"∀l u:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀t:gate_term(D).",
		Hypotheses: []string{
			"∀m:num. ρ(term_leaf(m)) = term_leaf(σ(m))",
			"∀α:(D → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v:gate_term(D). " +
				"    ρ(term_map(α, X, I, v)) = term_map(α, X, I, ρ(v))",
			"∀v w:gate_term(D). ρ(term_sum(v, w)) = term_sum(ρ(v), ρ(w))",
			"∀β:(D → num → num → num). ∀X:(D → group_ops(num)). ∀I:prod(real, real). ∀v w:gate_term(D). " +
				"    ρ(term_gate(β, X, I, v, w)) = term_gate(β, X, I, ρ(v), ρ(w))",
			"∀m:num. m ∈ N ⇒ σ(m) ∈ M ∧ W(σ(m)) = Z(m) ∧ J(σ(m)) = S(m)",
			"∀m:num. m ∈ N ⇒ u(σ(m)) = l(m)",
			"term_formed(U, Z, S, N, t)",
			"term_realized(U, K, ν, p, C, W, J, u, r, ρ(t))",
		},
		Conclusion: "term_realized(U, K, ν, p, C, Z, S, l, λv:gate_term(D). r(ρ(v)), t)",
	},
		func(
			a *Argument,
			σ *Arrow[Nat, Nat],
			ρ *Arrow[GateTerm[D], GateTerm[D]],
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z, W *Arrow2[Nat, D, GroupOps[Nat]],
			S, J *Arrow[Nat, Prod[Real, Real]],
			N, M *Expr[Set[Nat]],
			l, u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			t *Expr[GateTerm[D]],
			onLeaf, onMap, onSum, onGate, inputs, values, formed, realized Fact,
		) {
			outputs := a.Have(
				"Relabeling preserves the output group and sector of each formed subterm",
				Statement{
					Binders:    "∀v:gate_term(D).",
					Hypotheses: []string{"term_formed(U, Z, S, N, v)"},
					Conclusion: "term_group(W, ρ(v)) = term_group(Z, v) ∧ term_sector(J, ρ(v)) = term_sector(S, v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[GateTerm[D]]("v")
					subterm := b.Assume()
					b.Show(
						"Apply formation preservation at the subterm",
						By(
							onLeaf,
							onMap,
							onSum,
							onGate,
							inputs,
							subterm,
							TermRelabelFormed.At(σ, ρ, U, Z, W, S, J, N, M, v)))
				}))
			pullback := a.TermAs[Set[GateTerm[D]]](
				"λv:gate_term(D). " +
					"    term_formed(U, Z, S, N, v) ∧ term_realized(U, K, ν, p, C, W, J, u, r, ρ(v)) ⇒ " +
					"    term_realized(U, K, ν, p, C, Z, S, l, λw:gate_term(D). r(ρ(w)), v)")
			a.Show(
				"Assign to each subterm the value of its relabeling",
				ByInduction(At(GateTermData.Induct, pullback, t), formed, realized,
					Case(
						"A leaf reads the input at its new index",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							b.Show(
								"The same group, sector and value give temperedness and agreement on assignments",
								Simp(Fwd(onLeaf), Fwd(TermFormedDef), Fwd(TermRealizedDef)),
								By(values.At(m), inputs.At(m)))
						})),
					Case(
						"The map acts on the same child value",
						StripQuant(),
						Derive(func(b *Argument) {
							child := b.Assume()
							b.Show(
								"Pull back the child realization and keep its image",
								Simp(Fwd(onMap), Fwd(TermFormedDef), Fwd(TermRealizedDef)),
								By(child))
						})),
					Case(
						"A sum multiplies in the group of the first summand",
						Derive(func(b *Argument) {
							v := b.FixAs[GateTerm[D]]("v")
							b.FixAs[GateTerm[D]]("w")
							left, right := b.Assume(), b.Assume()
							b.Show(
								"Both summands pull back and the multiplication is unchanged",
								Simp(Fwd(onSum), Fwd(TermFormedDef), Fwd(TermRealizedDef)),
								By(left, right, outputs.At(v)))
						})),
					Case(
						"A gate takes a fragment of the raw product over the hull of the two input sectors",
						Derive(func(b *Argument) {
							b.FixAs[Fun3[D, Nat, Nat, Nat]]("β")
							b.FixAs[Fun[D, GroupOps[Nat]]]("X")
							b.FixAs[Prod[Real, Real]]("I")
							v := b.FixAs[GateTerm[D]]("v")
							w := b.FixAs[GateTerm[D]]("w")
							left, right := b.Assume(), b.Assume()
							b.Show(
								"The child values and both sectors agree, so the same fragment works",
								Simp(Fwd(onGate), Fwd(TermFormedDef), Fwd(TermRealizedDef)),
								By(left, right, outputs.At(v), outputs.At(w)))
						}))))
		}),
})}
