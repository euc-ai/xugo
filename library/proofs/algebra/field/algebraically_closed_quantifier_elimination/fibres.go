package algebraically_closed_quantifier_elimination

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ring_formula"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// FormulaFiniteOrCofinite — on a set of assignments over a closed field where
// each polynomial vanishes finitely or cofinitely often, every ring formula
// holds finitely or cofinitely often: its quantifier-free equivalent does.
var FormulaFiniteOrCofinite = formulaFiniteOrCofiniteThm{family.Add(registry.ProofEntry{
	Name: "FormulaFiniteOrCofinite",
	Key:  "prop_85eeee3612400813",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀T:set(B). ∀ρ:(B → num → A). ∀φ:fo_formula((num → num) → int).",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"polynomial_formula_wf(φ)",
			"∀t:B. ∀n:num. t ∈ T ⇒ ρ(t,n) ∈ F.carrier",
			"∀p:((num → num) → int). " +
				"    integer_polynomial(p) ⇒ finite_or_cofinite_in(T, λt:B. ring_formula_atom(F,p,ρ(t)))",
		},
		Conclusion: "finite_or_cofinite_in(T, λt:B. ring_formula_eval(F,ρ(t),φ))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		T *Expr[Set[B]],
		ρ *Arrow[B, Fun[Nat, A]],
		φ *Expr[Formula[IntegerPolynomial]],
		closed, wf, legal, atoms Fact,
	) {
		psi, eq := a.UnpackAs[Formula[IntegerPolynomial]](
			GroupPremises(wf, QuantifierElimination.At[A](φ)), "ψ")
		generic := a.Have(
			"the quantifier-free equivalent is finite or cofinite on T",
			"finite_or_cofinite_in(T, λt:B. fo_eval(F.carrier,ring_formula_atom(F),ρ(t),ψ))",
			By(
				atoms,
				first_order.EquivalentWellFormed.Read(eq),
				first_order.EquivalentQuantifierFree.Read(eq),
				At(
					first_order.QuantifierFreeFiniteOrCofinite,
					T,
					a.TermAs[Set[IntegerPolynomial]]("integer_polynomial"),
					a.TermAs[Set[A]]("F.carrier"),
					a.TermAs[Fun2[IntegerPolynomial, Fun[Nat, A], Bool]]("ring_formula_atom(F)"),
					ρ,
					psi)))
		same := a.Have(
			"the eliminated formula agrees at each of the given assignments",
			"∀t:B. t ∈ T ⇒ (fo_eval(F.carrier,ring_formula_atom(F),ρ(t),ψ) ⇔ ring_formula_eval(F,ρ(t),φ))",
			Derive(func(b *Argument) {
				t := b.FixAs[B]("t")
				h := b.Assume()
				env := b.TermAs[Fun[Nat, A]]("ρ(t)")
				admissible := b.Have(
					"this assignment takes every free variable into the field",
					"fo_env_ok(F.carrier,fo_fv(integer_polynomial_vars,φ),ρ(t))",
					Simp(Fwd(first_order.EnvOKDef)),
					BySets(h, legal.At(t)))
				b.Show(
					"equivalent formulas have one truth value here",
					By(
						closed,
						admissible,
						first_order.EquivalentAgreement.Read(eq).AsFact().At(F, env),
						ring_formula.RingFormulaEvalDef.At(F, env, φ)))
			}))
		a.Show(
			"agreeing on T, the two formulas are finite or cofinite on T together",
			By(
				generic,
				same,
				finite_set.FiniteOrCofiniteCongruence.At(
					T,
					a.TermAs[Fun[B, Bool]]("λt:B. fo_eval(F.carrier,ring_formula_atom(F),ρ(t),ψ)"),
					a.TermAs[Fun[B, Bool]]("λt:B. ring_formula_eval(F,ρ(t),φ)"))))
	}),
})}
