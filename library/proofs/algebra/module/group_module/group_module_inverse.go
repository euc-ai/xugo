// group_module_inverse.go — the inverse of a homomorphism of modules of a
// group: a linear two-sided inverse commutes with the actions as the map
// does.

package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupModuleHomInverse — a linear map g back from N to M that undoes a
// homomorphism f of modules of G on both sides is a homomorphism of
// modules of G: g(h·y) = g(h·f(g(y))) = g(f(h·g(y))) = h·g(y).
var GroupModuleHomInverse = groupModuleHomInverseThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleHomInverse",
	Key:  "prop_9c9d7a41e63e904a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀g:(D → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"module_homomorphism(R, N, M, g)",
			"∀x:B. x ∈ M.carrier ⇒ g(f(x)) = x",
			"∀y:D. y ∈ N.carrier ⇒ f(g(y)) = y",
		},
		Conclusion: "group_module_homomorphism(R, G, N, β, M, act, g)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		N *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		f *Arrow[B, D],
		g *Arrow[D, B],
		equivariant, linear, left, right Fact,
	) {
		source := GroupModuleHomSource.Read(equivariant)
		commutes := a.Have(
			"g commutes with the actions: g(h·y) = g(h·f(g(y))) = g(f(h·g(y))) = h·g(y)",
			"∀h:C. ∀y:D. h ∈ G.carrier ∧ y ∈ N.carrier ⇒ g(β(h, y)) = act(h, g(y))",
			Derive(func(b *Argument) {
				b.FixAs[C]("h")
				b.FixAs[D]("y")
				in := b.Assume()
				image := b.Have(
					"g(y) lies in M",
					"g(y) ∈ M.carrier",
					By(in, module_homomorphism.HomIn.Read(linear)))
				moved := b.Have(
					"so does h·g(y)",
					"act(h, g(y)) ∈ M.carrier",
					By(in, image, GroupModuleAction.Read(source), group_action.ActIn))
				b.Show(
					"carry h·y back through f ∘ g",
					By(in, image, moved, right, left, GroupModuleHomEquivariant.Read(equivariant)))
			}))
		a.Show(
			"so g is a homomorphism of modules of G",
			GroupModuleHomomorphismDef.Intro(By(
				GroupModuleHomTarget.Read(equivariant),
				source,
				linear,
				commutes)))
	}),
})}
