// along_homomorphism.go — a module of a group G read along a
// homomorphism f : H → G as a module of H, and the modules and the
// equivariant maps of G restricted to a subgroup.

package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupModuleAlongHom — a linear action of G pulls back along a group
// homomorphism f : H → G to a linear action of H on the same module.
var GroupModuleAlongHom = groupModuleAlongHomThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleAlongHom",
	Key:  "prop_c1a9415f2dbcec9c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:group_ops(D). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀f:(D → C).",
		Hypotheses: []string{
			"group_homomorphism(H, G, f)",
			"group_module(R, G, M, act)",
		},
		Conclusion: "group_module(R, H, M, λh:D. act(f(h)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		H *Expr[GroupOps[D]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		f *Arrow[D, C],
		hom, linearAction Fact,
	) {
		X := a.TermAs[Set[B]]("M.carrier")
		hGroup := group_homomorphism.Source.Read(hom)
		inG := group_homomorphism.MapIn.Read(hom)
		groupAction := GroupModuleAction.Read(linearAction)
		moduleOn := GroupModuleModule.Read(linearAction)
		linear := GroupModuleLinear.Read(linearAction)
		pulled := a.Have(
			"H acts through f",
			"group_action(H, M.carrier, λh:D. act(f(h)))",
			group_action.GroupAction.Intro(
				Case(
					"H is a group",
					By(hGroup)),
				Case(
					"the pullback action preserves the carrier",
					Derive(func(b *Argument) {
						h := b.FixAs[D]("h")
						x := b.FixAs[B]("x")
						member := b.Assume()
						b.Show(
							"f(h) acts on the coefficient carrier",
							By(member, inG, groupAction, group_action.ActIn.At(G, X, act, f.Apply(h), x)))
					})),
				Case(
					"the identity acts trivially",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						member := b.Assume()
						b.Show(
							"f preserves the group identity",
							By(
								Normalized,
								member,
								groupAction,
								group_homomorphism.MapOne.Read(hom),
								group_action.ActOne.At(G, X, act, x)))
					})),
				Case(
					"products act by the composite of the factors",
					Derive(func(b *Argument) {
						h := b.FixAs[D]("h")
						k := b.FixAs[D]("k")
						x := b.FixAs[B]("x")
						members := b.Assume()
						b.Show(
							"f preserves the group product",
							By(
								Normalized,
								members,
								hom,
								inG,
								groupAction,
								group_homomorphism.MapMul.At(H, G, f, h, k),
								group_action.ActMul.At(G, X, act, f.Apply(h), f.Apply(k), x)))
					})),
			))
		pulledLinear := a.Have(
			"each action by H is linear",
			"∀h:D. h ∈ H.carrier ⇒ module_homomorphism(R, M, M, act(f(h)))",
			Derive(func(b *Argument) {
				h := b.FixAs[D]("h")
				member := b.Assume()
				b.Show(
					"apply the linear action of f(h)",
					By(member, inG, At(linear, f.Apply(h))))
			}))
		a.Show(
			"the pullback satisfies the linear action laws",
			GroupModuleDef.Intro(By(moduleOn, pulled, pulledLinear)))
	}),
})}

// GroupModuleRestrict — A group module restricts to any subgroup.
var GroupModuleRestrict = groupModuleRestrictThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleRestrict",
	Key:  "prop_4373e6c9e9097d1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀H:set(C).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"subgroup(G, H)",
		},
		Conclusion: "group_module(R, restrict_group(G, H), M, act)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		acts, subgroup Fact,
	) {
		restriction := a.Have(
			"the action restricts to H",
			"group_action(restrict_group(G, H), M.carrier, act)",
			By(subgroup, group_action.RestrictAction.Read(GroupModuleAction.Read(acts)).At(H)))
		carrier := a.Have(
			"H lies in the ambient carrier",
			"H ⊆ G.carrier",
			By(subgroup, group.SubgroupSubset))
		linear := a.Have(
			"each restricted action is linear",
			"∀g:C. g ∈ restrict_group(G, H).carrier ⇒ module_homomorphism(R, M, M, act(g))",
			Simp(Fwd(group.RestrictGroupDef)),
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				inH := b.Assume()
				b.Show(
					"g acts linearly as a member of G",
					By(inH, carrier, At(GroupModuleLinear.Read(acts), g), set_basic.SubsetDef))
			}))
		a.Show(
			"these are the group module laws for H",
			GroupModuleDef.Intro(By(GroupModuleModule.Read(acts), restriction, linear)))
	}),
})}

// GroupModuleHomRestrict — an equivariant map of modules of G is an
// equivariant map of modules of any subgroup H.
var GroupModuleHomRestrict = groupModuleHomRestrictThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleHomRestrict",
	Key:  "prop_63da0bb2f399733b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀H:set(C).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, β, f)",
			"subgroup(G, H)",
		},
		Conclusion: "group_module_homomorphism(R, restrict_group(G, H), M, act, N, β, f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		N *Expr[ModuleOps[A, D]],
		β *Arrow2[C, D, D],
		f *Arrow[B, D],
		H *Expr[Set[C]],
		hom, subgroup Fact,
	) {
		subset := a.Have(
			"H lies in G",
			"H ⊆ G.carrier",
			By(subgroup, group.SubgroupSubset))
		a.Show(
			"the two modules restrict to H, and the equivariance holds at the members of H",
			GroupModuleHomomorphismDef.Intro(By(
				subgroup,
				subset,
				GroupModuleHomLinear.Read(hom),
				GroupModuleHomEquivariant.Read(hom),
				GroupModuleHomSource.Read(hom),
				GroupModuleHomTarget.Read(hom),
				GroupModuleRestrict.At(R, G, M, act, H),
				GroupModuleRestrict.At(R, G, N, β, H),
				set_basic.SubsetDef)))
	}),
})}
