package first_order

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// QuantifierFreeFiniteOrCofinite — when each valid atom holds finitely or
// cofinitely often along a set of assignments, so does every valid
// quantifier-free formula: negation and conjunction keep a predicate
// finite or cofinite.
var QuantifierFreeFiniteOrCofinite = quantifierFreeFiniteOrCofiniteThm{family.Add(registry.ProofEntry{
	Name: "QuantifierFreeFiniteOrCofinite",
	Key:  "prop_bedab1b77a9fb0aa",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(C). " +
			"∀ok:(A → bool). " +
			"∀X:set(B). " +
			"∀e:(A → (num → B) → bool). " +
			"∀ρ:(C → num → B). " +
			"∀φ:fo_formula(A).",
		Hypotheses: []string{
			"fo_wf(ok,φ)",
			"fo_qf(φ)",
			"∀p:A. ok(p) ⇒ finite_or_cofinite_in(T, λt:C. e(p,ρ(t)))",
		},
		Conclusion: "finite_or_cofinite_in(T, λt:C. fo_eval(X,e,ρ(t),φ))",
	}, func(
		a *Argument,
		T *Expr[Set[C]],
		ok *Expr[Set[A]],
		X *Expr[Set[B]],
		e *Arrow2[A, Fun[Nat, B], Bool],
		ρ *Arrow[C, Fun[Nat, B]],
		φ *Expr[Formula[A]],
		wf, qf, atoms Fact,
	) {
		ind := a.TermAs[Set[Formula[A]]](
			"λψ:fo_formula(A). fo_wf(ok,ψ) ∧ fo_qf(ψ) ⇒ finite_or_cofinite_in(T, λt:C. fo_eval(X,e,ρ(t),ψ))")
		a.Show(
			"induct on the quantifier-free formula",
			ByInduction(FormulaInduction.At(ind, φ), wf, qf,
				Case(
					"a valid atom is finite or cofinite by hypothesis",
					Simp(Fwd(WellFormedDef), Fwd(EvalDef)),
					By(atoms)),
				Case(
					"negation keeps its body finite or cofinite",
					Simp(Fwd(WellFormedDef), Fwd(QuantifierFreeDef), Fwd(EvalDef)),
					Derive(func(b *Argument) {
						b.FixAs[Formula[A]]("ψ")
						ih := b.Assume()
						h := b.Assume()
						b.Show(
							"negate the body",
							By(ih, h, At(finite_set.FiniteOrCofiniteNot, T, b.TermAs[Set[C]]("λt:C. fo_eval(X,e,ρ(t),ψ)"))))
					})),
				Case(
					"conjunction keeps its two bodies finite or cofinite",
					Simp(Fwd(WellFormedDef), Fwd(QuantifierFreeDef), Fwd(EvalDef)),
					Derive(func(b *Argument) {
						b.FixAs[Formula[A]]("ψ")
						b.FixAs[Formula[A]]("χ")
						i := b.Assume()
						j := b.Assume()
						h := b.Assume()
						b.Show(
							"conjoin the two bodies",
							By(
								i,
								j,
								h,
								At(
									finite_set.FiniteOrCofiniteAnd,
									T,
									b.TermAs[Set[C]]("λt:C. fo_eval(X,e,ρ(t),ψ)"),
									b.TermAs[Set[C]]("λt:C. fo_eval(X,e,ρ(t),χ)"))))
					})),
				Case(
					"an existential fails the quantifier-free hypothesis",
					Simp(Fwd(WellFormedDef), Fwd(QuantifierFreeDef), Fwd(EvalDef)),
					Basic())))
	}),
})}
