// module_transport.go — a module carried along a map with a left
// inverse, with its group action, and the composite of two
// homomorphisms of modules of a group.

package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// moduleEmbeddingTransport — a module carried along a map f with a left
// inverse g, its operations read back through g, is a module, and f and g
// are linear.
var moduleEmbeddingTransport = moduleEmbeddingTransportThm{family.Add(registry.ProofEntry{
	Name: "moduleEmbeddingTransport",
	Key:  "prop_6b0e06a00b173147",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀f:(B → D). ∀g:(D → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"∀u:B. g(f(u)) = u",
		},
		Conclusion: "module_homomorphism(R, M, «transportedModule», f) ∧ " +
			"module_homomorphism(R, «transportedModule», M, g)",
		Abbrev: Abbrev{
			{Name: "transportedModule", Text: "mk_module(λx:D. λy:D. f(M.add(g(x), g(y))), " +
				"    f(M.zero), " +
				"    λx:D. f(M.neg(g(x))), " +
				"    λr:A. λx:D. f(M.smul(r, g(x))), " +
				"    λx:D. g(x) ∈ M.carrier ∧ f(g(x)) = x)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		f *Arrow[B, D],
		g *Arrow[D, B],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"M is a module",
			"g is a left inverse")
		moduleOn, gAfterF := parts[0], parts[1]
		additive := module.AddGroupOn.Read(moduleOn)
		oldGroup := a.Simplified(additive, Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef))
		newGroup := a.Have(
			"the transported additive operations form a group",
			"group_on(module_additive_group(«transportedModule»))",
			Simp(Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef), Fwd(gAfterF)),
			BySets(oldGroup, gAfterF))
		newModule := a.Have(
			"the transported module obeys the scalar laws",
			"module_on(R, «transportedModule»)",
			module.ModuleOn.Intro(
				Case(
					"the scalars form the same ring",
					By(module.RingOn.Read(moduleOn))),
				Case(
					"the additive group has been transported",
					By(newGroup)),
				Case(
					"addition is commutative",
					BySets(module.AddComm.Read(moduleOn))),
				Case(
					"scalar multiplication preserves the transported carrier",
					BySets(gAfterF, module.SmulIn.Read(moduleOn))),
				Case(
					"scalars distribute over addition of vectors",
					BySets(gAfterF, module.SmulAddLeft.Read(moduleOn))),
				Case(
					"addition of scalars distributes",
					BySets(gAfterF, module.SmulAddRight.Read(moduleOn))),
				Case(
					"successive scalings multiply the scalars",
					BySets(gAfterF, module.SmulMul.Read(moduleOn))),
				Case(
					"the scalar one acts as the identity",
					BySets(module.SmulOne.Read(moduleOn))),
			))
		forward := a.Have(
			"f is linear from M to the transported module",
			"module_homomorphism(R, M, «transportedModule», f)",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"M is a module",
					By(moduleOn)),
				Case(
					"the transported object is a module",
					By(newModule)),
				Case(
					"f sends members to members",
					BySets(gAfterF)),
				Case(
					"f preserves the sum by the transported formula",
					Simp(Fwd(gAfterF)),
					Basic()),
				Case(
					"f preserves scaling by the transported formula",
					Simp(Fwd(gAfterF)),
					Basic()),
			))
		backward := a.Have(
			"g is linear from the transported module to M",
			"module_homomorphism(R, «transportedModule», M, g)",
			module_homomorphism.ModuleHomomorphismDef.Intro(
				Case(
					"the transported object is a module",
					By(newModule)),
				Case(
					"M is a module",
					By(moduleOn)),
				Case(
					"g sends members to members",
					BySets()),
				Case(
					"g preserves sums by its left inverse law",
					Simp(Fwd(gAfterF)),
					Basic()),
				Case(
					"g preserves scaling by its left inverse law",
					Simp(Fwd(gAfterF)),
					Basic()),
			))
		a.Show(
			"the two inverse maps are linear",
			By(forward, backward))
	}),
})}

// GroupModuleEmbeddingTransport — the same for a module of a group, the
// action carried along too: f and g are homomorphisms of modules of the
// group.
var GroupModuleEmbeddingTransport = groupModuleEmbeddingTransportThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleEmbeddingTransport",
	Key:  "prop_bb37b90f6e76c94f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀f:(B → D). " +
			"∀g:(D → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"∀u:B. g(f(u)) = u",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    G, " +
			"    M, " +
			"    act, " +
			"    «transportedModule», " +
			"    «transportedAction», " +
			"    f) ∧ " +
			"group_module_homomorphism(R, G, «transportedModule», «transportedAction», M, act, g)",
		Abbrev: Abbrev{
			{Name: "transportedModule", Text: "mk_module(λx:D. λy:D. f(M.add(g(x), g(y))), " +
				"    f(M.zero), " +
				"    λx:D. f(M.neg(g(x))), " +
				"    λr:A. λx:D. f(M.smul(r, g(x))), " +
				"    λx:D. g(x) ∈ M.carrier ∧ f(g(x)) = x)"},
			{Name: "transportedAction", Text: "λh:C. λx:D. f(act(h, g(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		f *Arrow[B, D],
		g *Arrow[D, B],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"the original group module",
			"g is a left inverse")
		original, gAfterF := parts[0], parts[1]
		T := a.TermAs[ModuleOps[A, D]]("«transportedModule»")
		X := a.TermAs[Set[B]]("M.carrier")
		action := GroupModuleAction.Read(original)
		linear := GroupModuleLinear.Read(original)
		linearMaps := a.Conjuncts(
			GroupPremises(GroupModuleModule.Read(original), gAfterF, At(moduleEmbeddingTransport, R, M, f, g)),
			"f is linear",
			"g is linear")
		transportedAction := a.Have(
			"the transported action satisfies the group laws",
			"group_action(G, «transportedModule».carrier, «transportedAction»)",
			group_action.GroupAction.Intro(
				Case(
					"the acting group is still G",
					By(group_action.ActingGroup.Read(action))),
				Case(
					"the action keeps the transported carrier",
					Derive(func(b *Argument) {
						h := b.FixAs[C]("h")
						y := b.FixAs[D]("y")
						member := b.Assume()
						decoded := b.Have(
							"the decoded vector remains in M",
							"act(h, g(y)) ∈ M.carrier",
							BySets(action, member, group_action.ActIn.At(G, X, act, h, g.Apply(y))))
						b.Show(
							"the encoded result belongs to the transported carrier",
							BySets(decoded, gAfterF))
					})),
				Case(
					"the identity acts trivially",
					Derive(func(b *Argument) {
						y := b.FixAs[D]("y")
						member := b.Assume()
						b.Show(
							"use the original identity and the inverse equation",
							BySets(action, member, group_action.ActOne.At(G, X, act, g.Apply(y))))
					})),
				Case(
					"products act by composition",
					Simp(Fwd(gAfterF)),
					Derive(func(b *Argument) {
						h := b.FixAs[C]("h")
						k := b.FixAs[C]("k")
						y := b.FixAs[D]("y")
						members := b.Assume()
						b.Show(
							"transport the original multiplication law",
							BySets(action, members, group_action.ActMul.At(G, X, act, h, k, g.Apply(y))))
					})),
			))
		transportedLinear := a.Have(
			"each transported action is linear",
			Statement{
				Binders:    "∀h:C.",
				Hypotheses: []string{"h ∈ G.carrier"},
				Conclusion: "module_homomorphism(R, " +
					"    «transportedModule», " +
					"    «transportedModule», " +
					"    «transportedAction»(h))",
			},
			Derive(func(b *Argument) {
				h := b.FixAs[C]("h")
				inG := b.Assume()
				actH := b.TermAs[Fun[B, B]]("act(h)")
				inner := b.TermAs[Fun[D, B]]("λx:D. act(h, g(x))")
				innerEq := b.Have(
					"the inner action is the composition with g",
					"act(h) ∘ g = (λx:D. act(h, g(x)))",
					Funext(),
					b.ForEach(func(x *Expr[D]) Action { return Chain(Simp(Fwd(functions.ComposeApply)), Basic()) }))
				composed := b.Have(
					"g followed by the action of h is linear",
					"module_homomorphism(R, «transportedModule», M, λx:D. act(h, g(x)))",
					By(
						inG,
						At(linear, h),
						linearMaps[1],
						innerEq,
						module_homomorphism.HomCompose.At(R, T, M, M, g, actH)))
				outerEq := b.Have(
					"the transported action composes this with f",
					"f ∘ (λx:D. act(h, g(x))) = (λx:D. f(act(h, g(x))))",
					Funext(),
					b.ForEach(func(x *Expr[D]) Action { return Chain(Simp(Fwd(functions.ComposeApply)), Basic()) }))
				b.Show(
					"and composing with f is still linear",
					By(composed, linearMaps[0], outerEq, module_homomorphism.HomCompose.At(R, T, M, T, inner, f)))
			}))
		target := a.Have(
			"the transported module has the group action",
			"group_module(R, G, «transportedModule», «transportedAction»)",
			GroupModuleDef.Intro(
				Case(
					"the transported module is a module",
					By(module_homomorphism.HomTarget.Read(linearMaps[0]))),
				Case(
					"G acts on it",
					By(transportedAction)),
				Case(
					"linearly",
					By(transportedLinear)),
			))
		forward := a.Have(
			"f is a homomorphism of modules of G",
			"group_module_homomorphism(R, G, M, act, «transportedModule», «transportedAction», f)",
			GroupModuleHomomorphismDef.Intro(
				Case(
					"M is a module of G",
					By(original)),
				Case(
					"and so is the transported module",
					By(target)),
				Case(
					"f is linear",
					By(linearMaps[0])),
				Case(
					"and commutes with the actions, g undoing f",
					By(Normalized, gAfterF)),
			))
		backward := a.Have(
			"g is a homomorphism of modules of G",
			"group_module_homomorphism(R, G, «transportedModule», «transportedAction», M, act, g)",
			GroupModuleHomomorphismDef.Intro(
				Case(
					"the transported module is a module of G",
					By(target)),
				Case(
					"and so is M",
					By(original)),
				Case(
					"g is linear",
					By(linearMaps[1])),
				Case(
					"and commutes with the actions, g undoing f",
					By(gAfterF)),
			))
		a.Show(
			"the two maps",
			By(forward, backward))
	}),
})}

// GroupCoefficientHomCompose — the composite of two homomorphisms of
// modules of G is one.
var GroupCoefficientHomCompose = groupCoefficientHomComposeThm{family.Add(registry.ProofEntry{
	Name: "GroupCoefficientHomCompose",
	Key:  "prop_f4158d0c71ce89f5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀N:module_ops(A, D). " +
			"∀P:module_ops(A, E). " +
			"∀act:(C → B → B). " +
			"∀act':(C → D → D). " +
			"∀act'':(C → E → E). " +
			"∀f:(B → D). " +
			"∀g:(D → E).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, act', f)",
			"group_module_homomorphism(R, G, N, act', P, act'', g)",
		},
		Conclusion: "group_module_homomorphism(R, G, M, act, P, act'', λx:B. g(f(x)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		P *Expr[ModuleOps[A, E]],
		act *Arrow2[C, B, B],
		actPrime *Arrow2[C, D, D],
		actSecond *Arrow2[C, E, E],
		f *Arrow[B, D],
		g *Arrow[D, E],
		first, second Fact,
	) {
		fLinear := GroupModuleHomLinear.Read(first)
		commutes := a.Have(
			"the composite commutes with the actions",
			"∀h:C. ∀x:B. h ∈ G.carrier ∧ x ∈ M.carrier ⇒ g(f(act(h, x))) = act''(h, g(f(x)))",
			Derive(func(b *Argument) {
				h := b.FixAs[C]("h")
				x := b.FixAs[B]("x")
				members := b.Assume()
				value := b.Have(
					"f(x) lies in N",
					"f(x) ∈ N.carrier",
					By(members, At(module_homomorphism.HomIn.Read(fLinear), x)))
				b.Show(
					"each map commutes with the actions in turn",
					By(
						Normalized,
						members,
						value,
						At(GroupModuleHomEquivariant.Read(first), h, x),
						At(GroupModuleHomEquivariant.Read(second), h, f.Apply(x))))
			}))
		a.Show(
			"the composite is a homomorphism of modules of G",
			GroupModuleHomomorphismDef.Intro(
				Case(
					"M is a module of G",
					By(GroupModuleHomSource.Read(first))),
				Case(
					"and so is P",
					By(GroupModuleHomTarget.Read(second))),
				Case(
					"the composite is linear",
					By(
						fLinear,
						GroupModuleHomLinear.Read(second),
						module_homomorphism.HomCompose.At(R, M, N, P, f, g),
						functions.ComposeApply)),
				Case(
					"and commutes with the actions",
					By(commutes)),
			))
	}),
})}

// GroupModuleIsomorphismInverse — the inverse of an isomorphism of modules
// of a group is a homomorphism of modules of the group: it is linear and
// undoes f on both sides (GroupModuleHomInverse).
var GroupModuleIsomorphismInverse = groupModuleIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleIsomorphismInverse",
	Key:  "prop_23d7e2d0f565441b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀act':(C → D → D). " +
			"∀f:(B → D).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M, act, N, act', f)",
			"module_isomorphism(R, M, N, f)",
		},
		Conclusion: "group_module_homomorphism(R, G, N, act', M, act, inverse_on(M.carrier, f))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		N *Expr[ModuleOps[A, D]],
		actPrime *Arrow2[C, D, D],
		f *Arrow[B, D],
		hom, iso Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
			"f is linear",
			"f is one-to-one on M",
			"f maps M onto N")
		injective, onto := parts[1], parts[2]
		carrier := a.TermAs[Set[B]]("M.carrier")
		inverse := a.TermAs[Fun[D, B]]("inverse_on(M.carrier, f)")
		linear := a.Have(
			"the inverse of a linear isomorphism is linear",
			"module_homomorphism(R, N, M, inverse_on(M.carrier, f))",
			By(
				module_homomorphism.IsomorphismInverse.At(R, M, N, f),
				module_homomorphism.ModuleIsomorphismDef,
				iso))
		back := a.Have(
			"the inverse undoes f on M, f being one-to-one there",
			"∀x:B. x ∈ M.carrier ⇒ inverse_on(M.carrier, f, f(x)) = x",
			By(injective, At(functions.InverseOnLeft, carrier, f)))
		forth := a.Have(
			"f undoes the inverse on N, f mapping M onto N",
			"∀y:D. y ∈ N.carrier ⇒ f(inverse_on(M.carrier, f, y)) = y",
			By(Normalized, onto, At(functions.InverseOnRight, carrier, f)))
		a.Show(
			"a two-sided linear inverse of a homomorphism of modules of G is one",
			By(hom, linear, back, forth, GroupModuleHomInverse.At(R, G, M, act, N, actPrime, f, inverse)))
	}),
})}
