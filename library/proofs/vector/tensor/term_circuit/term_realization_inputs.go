package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermRealizationInputs — changing the inputs outside N preserves a realization
// of a term formed over N. Only a leaf reads an input directly.
var TermRealizationInputs = termRealizationInputsThm{family.Add(registry.ProofEntry{
	Name: "TermRealizationInputs",
	Key:  "prop_9df364c76e82b20e",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l l':(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀t:gate_term(D).",
		Hypotheses: []string{
			"term_formed(U, Z, S, N, t)",
			"term_realized(U, K, ν, p, C, Z, S, l, r, t)",
			"∀m:num. m ∈ N ⇒ l(m) = l'(m)",
		},
		Conclusion: "term_realized(U, K, ν, p, C, Z, S, l', r, t)",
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
			l, lPrime *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			t *Expr[GateTerm[D]],
			formed, realized, agree Fact,
		) {
			preserved := a.TermAs[Set[GateTerm[D]]](
				"λv:gate_term(D). " +
					"    term_formed(U, Z, S, N, v) ∧ term_realized(U, K, ν, p, C, Z, S, l, r, v) ⇒ " +
					"    term_realized(U, K, ν, p, C, Z, S, l', r, v)")
			a.Show(
				"Keep the assignment r throughout the term",
				ByInduction(At(GateTermData.Induct, preserved, t), formed, realized,
					Case(
						"A formed leaf reads an input in N",
						Derive(func(b *Argument) {
							m := b.FixAs[Nat]("m")
							b.Do(Simp(Fwd(TermFormedDef), Fwd(TermRealizedDef)))
							leaf := b.Assume()
							same := b.Have(
								"The two inputs agree at this leaf",
								"l(m) = l'(m)",
								By(leaf, agree.At(m)))
							b.Show(
								"Both temperedness and agreement on assignments carry over",
								same.RwRev(),
								By(leaf))
						})),
					Case(
						"The map still sends its child's value to the same image",
						StripQuant(),
						Simp(Fwd(TermFormedDef), Fwd(TermRealizedDef)),
						Derive(func(b *Argument) {
							child := b.Assume()
							b.Show(
								"Transfer the realization of the child",
								By(child))
						})),
					Case(
						"The sum still multiplies the same two values",
						StripQuant(),
						Simp(Fwd(TermFormedDef), Fwd(TermRealizedDef)),
						Derive(func(b *Argument) {
							left, right := b.Assume(), b.Assume()
							b.Show(
								"Transfer the realizations of both summands",
								By(left, right))
						})),
					Case(
						"The gate retains its fragment of the same raw product",
						StripQuant(),
						Simp(Fwd(TermFormedDef), Fwd(TermRealizedDef)),
						Derive(func(b *Argument) {
							left, right := b.Assume(), b.Assume()
							b.Show(
								"Transfer the realizations of both gate inputs",
								By(left, right))
						}))))
		}),
})}
