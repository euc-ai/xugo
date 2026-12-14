// coefficient_splitting.go — the vanishing cohomology a retract inherits:
// a retract, by homomorphisms of modules of the group, of a module with no
// cohomology in a degree has none there.

package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/registry"
)

// SplitCoefficientAcyclicity — a module of the group that is a retract of a
// module with no cohomology in degree n, by homomorphisms of modules of the
// group, has none there either: composing cochains with the two maps makes
// its cochains a retract of the other's (cochain_complex.RetractAcyclic).
var SplitCoefficientAcyclicity = splitCoefficientAcyclicityThm{family.Add(registry.ProofEntry{
	Name: "SplitCoefficientAcyclicity",
	Key:  "prop_e7742f747cd225a4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, D). " +
			"∀act:(C → B → B). " +
			"∀act':(C → D → D). " +
			"∀f:(B → D). " +
			"∀g:(D → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, act', f)",
			"group_module_homomorphism(R, G, N, act', M, act, g)",
			"∀y:D. y ∈ N.carrier ⇒ f(g(y)) = y",
			"cocycles(«sourceComplex», n) = coboundaries(«sourceComplex», n)",
		},
		Conclusion: "cocycles(«targetComplex», n) = coboundaries(«targetComplex», n)",
		Abbrev: Abbrev{
			{Name: "sourceComplex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "targetComplex", Text: "group_cochain_complex(R, G, N, act')"},
			{Name: "forwardCochains", Text: "λk:num. λc:((num → C) → B). λt:(num → C). f(c(t))"},
			{Name: "backwardCochains", Text: "λk:num. λc:((num → C) → D). λt:(num → C). g(c(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		act *Arrow2[C, B, B],
		actPrime *Arrow2[C, D, D],
		f *Arrow[B, D],
		g *Arrow[D, B],
		n *Expr[Nat],
		forwardHom, backwardHom, retraction, vanishing Fact,
	) {
		type Target = Fun[Fun[Nat, C], D]
		P := a.TermAs[chain_complex.ComplexOps[A, Target]]("«targetComplex»")
		fMap := a.TermAs[Fun2[Nat, Fun[Fun[Nat, C], B], Target]]("«forwardCochains»")
		gMap := a.TermAs[Fun2[Nat, Target, Fun[Fun[Nat, C], B]]]("«backwardCochains»")
		forward := a.Have(
			"composing with f is a cochain map",
			"cochain_map(R, «sourceComplex», «targetComplex», «forwardCochains»)",
			By(forwardHom, GroupCoefficientCochainMap.At(R, G, M, act, N, actPrime, f)))
		backward := a.Have(
			"and so is composing with g",
			"cochain_map(R, «targetComplex», «sourceComplex», «backwardCochains»)",
			By(backwardHom, GroupCoefficientCochainMap.At(R, G, N, actPrime, M, act, g)))
		source := a.Have(
			"the cochains of M form a complex",
			"cochain_complex(R, «sourceComplex»)",
			By(group_module.GroupModuleHomSource.Read(forwardHom), GroupCochainComplex.At(R, G, M, act)))
		target := a.Have(
			"and so do the cochains of N",
			"cochain_complex(R, «targetComplex»)",
			By(group_module.GroupModuleHomTarget.Read(forwardHom), GroupCochainComplex.At(R, G, N, actPrime)))
		section := a.Have(
			"composing with g and then with f fixes a cochain of N",
			Statement{
				Binders:    "∀c:((num → C) → D).",
				Hypotheses: []string{"c ∈ «targetComplex».terms(n)"},
				Conclusion: "«forwardCochains»(n)(«backwardCochains»(n)(c)) = c",
			},
			Derive(func(b *Argument) {
				b.FixAs[Target]("c")
				cochain := b.Assume()
				values := b.Have(
					"its values lie in N",
					"∀t:(num → C). c(t) ∈ N.carrier",
					BySets(
						b.Simplified(cochain, Fwd(GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
						function_module.FunModuleDef))
				b.Show(
					"f(g(c(t))) = c(t) at every tuple t",
					Funext(),
					b.ForEach(func(t *Expr[Fun[Nat, C]]) Action { return By(retraction, values) }))
			}))
		a.Show(
			"the cochains of N are a retract of those of M",
			By(
				target,
				forward,
				backward,
				section,
				vanishing,
				a.Unfolded(
					cochain_complex.RetractAcyclic.Read(source).At(P, fMap, gMap, n),
					cochain_complex.CochainExactAtDef)))
	}),
})}
