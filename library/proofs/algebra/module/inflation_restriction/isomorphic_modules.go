// Vanishing of cohomology carried along an isomorphism of groups together
// with an isomorphism of their modules that intertwines the two actions.

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicModulesCohomologyVanishes — an isomorphism ρ of Q onto J and an
// isomorphism φ of a module N of J onto a module P of Q, with φ carrying the
// action of ρ(s) to the action of s, carry vanishing of the cohomology of J
// in N in a positive degree to vanishing for Q in P: Q acts on N through ρ
// with the cohomology of J, and φ and its inverse make the cochains of P a
// retract of those of N.
var IsomorphicModulesCohomologyVanishes = isomorphicModulesCohomologyVanishesThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicModulesCohomologyVanishes",
	Key:  "prop_e353aa40f91739df",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:group_ops(C). " +
			"∀P:module_ops(A, D). " +
			"∀act:(C → D → D). " +
			"∀J:group_ops(E). " +
			"∀N:module_ops(A, B). " +
			"∀actJ:(E → B → B). " +
			"∀ρ:(C → E). " +
			"∀φ:(B → D). " +
			"∀m:num.",
		Hypotheses: []string{
			"group_module(R, Q, P, act)",
			"group_module(R, J, N, actJ)",
			"group_isomorphism(Q, J, ρ)",
			"module_isomorphism(R, N, P, φ)",
			"∀s:C. ∀x:B. s ∈ Q.carrier ∧ x ∈ N.carrier ⇒ φ(actJ(ρ(s), x)) = act(s, φ(x))",
			"cocycles(«levelCochains», m + 1) = coboundaries(«levelCochains», m + 1)",
		},
		Conclusion: "cocycles(«cochains», m + 1) = coboundaries(«cochains», m + 1)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, Q, P, act)"},
			{Name: "levelCochains", Text: "group_cochain_complex(R, J, N, actJ)"},
			{Name: "pulledAction", Text: "λs:C. actJ(ρ(s))"},
			{Name: "pulledCochains", Text: "group_cochain_complex(R, Q, N, «pulledAction»)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[GroupOps[C]],
		P *Expr[ModuleOps[A, D]],
		act *Arrow2[C, D, D],
		J *Expr[GroupOps[E]],
		N *Expr[ModuleOps[A, B]],
		actJ *Arrow2[E, B, B],
		ρ *Arrow[C, E],
		φ *Arrow[B, D],
		m *Expr[Nat],
		acts, levelActs, groups, coefficients, intertwines, vanishing Fact,
	) {
		pulledAct := a.TermAs[Fun2[C, B, B]]("«pulledAction»")
		inverse := a.TermAs[Fun[D, B]]("inverse_on(N.carrier, φ)")
		pulled := a.Have(
			"Q acts on N through ρ",
			"group_module(R, Q, N, «pulledAction»)",
			By(
				levelActs,
				groups,
				group_homomorphism.IsomorphismHomomorphism.At(Q, J, ρ),
				group_module.GroupModuleAlongHom.At(R, Q, J, N, actJ, ρ)))
		pulledVanishes := a.Have(
			"Q acting on N through ρ has the cohomology of J",
			"cocycles(«pulledCochains», m + 1) = coboundaries(«pulledCochains», m + 1)",
			By(
				pulled,
				levelActs,
				groups,
				vanishing,
				IsomorphicCohomologyVanishes.At(R, Q, N, pulledAct, J, actJ, ρ, m)))
		forward := a.Have(
			"φ is a homomorphism of modules of Q",
			"group_module_homomorphism(R, Q, N, «pulledAction», P, act, φ)",
			Simp(Fwd(group_module.GroupModuleHomomorphismDef)),
			By(pulled, acts, coefficients, module_homomorphism.ModuleIsomorphismDef, intertwines))
		backward := a.Have(
			"and so is its inverse",
			"group_module_homomorphism(R, Q, P, act, N, «pulledAction», inverse_on(N.carrier, φ))",
			By(
				forward,
				coefficients,
				group_module.GroupModuleIsomorphismInverse.At(R, Q, N, pulledAct, P, act, φ)))
		section := a.Have(
			"φ undoes its inverse on P",
			"∀y:D. y ∈ P.carrier ⇒ φ(inverse_on(N.carrier, φ, y)) = y",
			Derive(func(b *Argument) {
				y := b.FixAs[D]("y")
				b.Show(
					"a point of P is in the image of φ",
					By(
						b.Assume(),
						coefficients,
						module_homomorphism.ModuleIsomorphismDef,
						functions.InverseOnRight.At(b.TermAs[Set[B]]("N.carrier"), φ, y)))
			}))
		a.Show(
			"the cochains of P are a retract of those of N",
			By(
				forward,
				backward,
				section,
				pulledVanishes,
				At(
					group_cohomology.SplitCoefficientAcyclicity,
					R,
					Q,
					N,
					P,
					pulledAct,
					act,
					φ,
					inverse,
					a.TermAs[Nat]("m + 1"))))
	}),
})}
