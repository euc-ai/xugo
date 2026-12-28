package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermRealizationPrefix — a realization carries to an extension when the inputs
// are padded with zeros beyond C. All indices used by the term lie in L,
// so the nested pullbacks and the padded inputs read the same coordinates.
var TermRealizationPrefix = termRealizationPrefixThm{family.Add(registry.ProofEntry{
	Name: "TermRealizationPrefix",
	Key:  "prop_de86ba47388c783d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀L C B E:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → num → num). " +
			"∀N:set(num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀t:gate_term(D).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C, E, «id»)",
			"∀i:D. L(i).arity ≤ C(i).arity ∧ C(i).arity ≤ B(i).arity",
			"∀m:num. ∀i:D. m ∈ N ⇒ m < L(i).arity",
			"term_formed(U, Z, S, N, t)",
			"term_realized(U, K, ν, p, C, Z, S, «inputs», r, t)",
		},
		Conclusion: "term_realized(U, K, ν, p, E, Z, S, «padded», «values», t)",
		Abbrev: Abbrev{
			{Name: "id", Text: "λi:D. λj:num. j"},
			{Name: "inputs", Text: "λm:num. probe_limit_carry(L, «id», λi:D. λx:(num → num). l(m, i, x(m)))"},
			{Name: "carried", Text: "λm:num. probe_limit_carry(C, «id», «inputs»(m))"},
			{Name: "padded", Text: "λm:num. " +
				"    probe_limit_carry(B, «id», λi:D. λx:(num → num). l(m, i, COND(m < C(i).arity, x(m), 0)))"},
			{Name: "values", Text: "λq:gate_term(D). probe_limit_carry(C, «id», r(q))"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			L, C, B, E *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Nat, Nat]],
			N *Expr[Set[Nat]],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			t *Expr[GateTerm[D]],

			system, extension, arities, prefix, formed, realized Fact,
		) {
			agree := a.Have(
				"Both inputs read the original coordinate on N",
				"∀m:num. m ∈ N ⇒ «carried»(m) = «padded»(m)",
				Funext(),
				Simp(Fwd(probe_limit.ProbeLimitCarryDef), Fwd(cone_context.ConeAssignmentPullDef)),
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					inN := b.Assume()
					i := b.FixAs[D]("i")
					b.Show(
						"The index lies below all three arities",
						ByArith(arities.At(i), prefix.At(m, i), inN))
				}))
			id := a.TermAs[Fun2[D, Nat, Nat]]("«id»")
			inputs := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»")
			carried := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«carried»")
			padded := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«padded»")
			values := a.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]]("«values»")
			a.Show(
				"Carry the realization to E and replace its inputs using agreement on N",
				By(
					system,
					extension,
					realized,
					formed,
					agree,
					TermRealizationCarry.At(U, K, ν, p, C, E, id, Z, S, inputs, r, t),
					TermRealizationInputs.At(U, K, ν, p, E, Z, S, carried, padded, N, values, t)))
		}),
})}
