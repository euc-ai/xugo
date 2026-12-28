// same_variables.go — two contexts with the same variables have the same
// assignments, and having the same variables is symmetric.

package cone_context

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAssignmentsSameVariables — two contexts with one arity and the same
// alphabets below it have the same assignments: the assignments are the
// indexed functions over the variables with the alphabets, which agree on
// every variable (IndexedFunctionsCongruence).
var ConeAssignmentsSameVariables = coneAssignmentsSameVariablesThm{family.Add(registry.ProofEntry{
	Name: "ConeAssignmentsSameVariables",
	Key:  "prop_e7a727d4569974e8",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A).",
		Hypotheses: []string{
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i)",
		},
		Conclusion: "cone_assignments(D) = cone_assignments(C)",
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		arity, alphabets Fact,
	) {
		a.Show(
			"the indexed functions over the variables agree, alphabet by alphabet",
			Simp(Fwd(ConeAssignmentsDef)),
			arity.Rw(),
			By(
				alphabets,
				At(
					indexed_functions.IndexedFunctionsCongruence.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"))))
	}),
})}

// ConeSameVariablesSym — having the same variables is symmetric: the arities are equal, so the
// variables of D are those of C, and at each of them the alphabets and the sectors are equal
// either way round.
var ConeSameVariablesSym = coneSameVariablesSymThm{family.Add(registry.ProofEntry{
	Name: "ConeSameVariablesSym",
	Key:  "prop_60d6bca74d33a58e",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀D:cone_context(B).",
		Hypotheses: []string{"cone_same_variables(C, D)"},
		Conclusion: "cone_same_variables(D, C)",
	}, func(a *Argument, C *Expr[ConeContext[A]], D *Expr[ConeContext[B]], same Fact) {
		shared := a.Conjuncts(
			a.Simplified(same, Fwd(ConeSameVariablesDef)),
			"D has the arity of C",
			"at each variable of C, D has the alphabet of C",
			"at each variable of C, D has the sector of C")
		a.Show(
			"the variables of D are those of C, where the alphabets and the sectors are equal either way round",
			Simp(Fwd(ConeSameVariablesDef)),
			shared[0].Rw(),
			By(shared[1], shared[2]))
	}),
})}
