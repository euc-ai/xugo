// definitions.go — a module with a group acting on it, the homomorphisms
// between two of them, and the sets and maps the theorems on them are
// stated with: the members the group fixes, the coinduced action, the
// norm, and the action of a quotient on invariants through a
// representative.

package group_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupModuleDef — A module over a ring with a group acting on it by module automorphisms.
var GroupModuleDef = groupModuleDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "GroupModuleDef",
	Key:     "prop_79d631a67beb01e3",
	Const:   "group_module",
	Type:    "ring_ops(A) → group_ops(C) → module_ops(A, B) → (C → B → B) → bool",
	Subject: "M",
	Equations: []string{
		"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). " +
			"    group_module(R, G, M, act) ⇔ " +
			"    module_on(R, M) ∧ " +
			"    group_action(G, M.carrier, act) ∧ " +
			"    (∀g:C. g ∈ G.carrier ⇒ module_homomorphism(R, M, M, act(g)))",
	},
	Reading: "The action is a left action of the group on the carrier of the module, " +
		"each member acting linearly over the ring; group_action carries group_on(G). An " +
		"abelian group with an action is the case of the ring of integers, through " +
		"group_integer_module. R is the ring of scalars, not the group ring.",
})}

// GroupModuleModule — a module of a group is a module over its ring.
var GroupModuleModule = groupModuleModuleThm{family.Add(registry.ProofEntry{
	Name:  "GroupModuleModule",
	Key:   "prop_a36041908d043f25",
	Build: GroupModuleDef.Axiom("module_on(R, M)"),
})}

// GroupModuleAction — the group acts on the carrier of a module of it.
var GroupModuleAction = groupModuleActionThm{family.Add(registry.ProofEntry{
	Name:  "GroupModuleAction",
	Key:   "prop_c27366458bba108d",
	Build: GroupModuleDef.Axiom("group_action(G, M.carrier, act)"),
})}

// GroupModuleLinear — each member of the group acts on a module of it by
// a linear map.
var GroupModuleLinear = groupModuleLinearThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleLinear",
	Key:  "prop_3be483fc6f0c775d",
	Build: GroupModuleDef.Axiom(Statement{
		Binders: "∀g:C.",
		Hypotheses: []string{
			"g ∈ G.carrier",
		},
		Conclusion: "module_homomorphism(R, M, M, act(g))",
	}),
})}

// GroupModuleHomomorphismDef — A module homomorphism between two modules of one group that commutes with the actions.
var GroupModuleHomomorphismDef = groupModuleHomomorphismDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "GroupModuleHomomorphismDef",
	Key:     "prop_b8856d0de3b56a30",
	Const:   "group_module_homomorphism",
	Subject: "f",
	Type: "ring_ops(A) → " +
		"group_ops(C) → " +
		"module_ops(A, B) → " +
		"(C → B → B) → " +
		"module_ops(A, D) → " +
		"(C → D → D) → " +
		"(B → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀act':(C → D → D). " +
			"∀f:(B → D). " +
			"    group_module_homomorphism(R, G, M, act, N, act', f) ⇔ " +
			"    group_module(R, G, M, act) ∧ " +
			"    group_module(R, G, N, act') ∧ " +
			"    module_homomorphism(R, M, N, f) ∧ " +
			"    (∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ M.carrier ⇒ f(act(g, x)) = act'(g, f(x)))",
	},
	Deps: []registry.EntryLike{GroupModuleDef},
	Reading: "Both modules are modules of the group, as a module homomorphism carries module_on " +
		"of its two ends. The map is asked to commute with the actions on the carrier of the source only.",
})}

// GroupModuleHomSource — the source of a homomorphism of modules of a
// group is a module of the group.
var GroupModuleHomSource = groupModuleHomSourceThm{family.Add(registry.ProofEntry{
	Name:  "GroupModuleHomSource",
	Key:   "prop_40f753408932aedc",
	Build: GroupModuleHomomorphismDef.Axiom("group_module(R, G, M, act)"),
})}

// GroupModuleHomTarget — the target of a homomorphism of modules of a
// group is a module of the group.
var GroupModuleHomTarget = groupModuleHomTargetThm{family.Add(registry.ProofEntry{
	Name:  "GroupModuleHomTarget",
	Key:   "prop_4f8bdae6c8fd35a9",
	Build: GroupModuleHomomorphismDef.Axiom("group_module(R, G, N, act')"),
})}

// GroupModuleHomLinear — a homomorphism of modules of a group is a
// homomorphism of the modules.
var GroupModuleHomLinear = groupModuleHomLinearThm{family.Add(registry.ProofEntry{
	Name:  "GroupModuleHomLinear",
	Key:   "prop_a6be3c062e33a362",
	Build: GroupModuleHomomorphismDef.Axiom("module_homomorphism(R, M, N, f)"),
})}

// GroupModuleHomEquivariant — a homomorphism of modules of a group
// commutes with the actions.
var GroupModuleHomEquivariant = groupModuleHomEquivariantThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleHomEquivariant",
	Key:  "prop_da884d5d243d13f7",
	Build: GroupModuleHomomorphismDef.Axiom(Statement{
		Binders: "∀g:C. ∀x:B.",
		Hypotheses: []string{
			"g ∈ G.carrier",
			"x ∈ M.carrier",
		},
		Conclusion: "f(act(g, x)) = act'(g, f(x))",
	}),
})}

// GroupInvariantsDef — The members of a set that every member of the group fixes.
var GroupInvariantsDef = groupInvariantsDefThm{family.Define(registry.DefEntry{
	Name:  "GroupInvariantsDef",
	Key:   "prop_ceaa2c2785f11d0c",
	Const: "group_invariants",
	Type:  "group_ops(C) → set(B) → (C → B → B) → set(B)",
	Equations: []string{
		"∀G:group_ops(C). ∀X:set(B). ∀act:(C → B → B). " +
			"    group_invariants(G, X, act) = {x:B | x ∈ X ∧ (∀g:C. g ∈ G.carrier ⇒ act(g, x) = x)}",
	},
	Reading: "A subset of X; for a module of the group it is a submodule. For the " +
		"group of a subgroup H, written restrict_group(G, H), it is the set fixed by H.",
})}

// CoinducedActionDef — The action of a group on the functions from it to a module, by right translation of the argument.
var CoinducedActionDef = coinducedActionDefThm{family.Define(registry.DefEntry{
	Name:  "CoinducedActionDef",
	Key:   "prop_a27c520870ef7dc0",
	Const: "coinduced_action",
	Type:  "group_ops(C) → module_ops(A, B) → C → (C → B) → C → B",
	Equations: []string{
		"∀G:group_ops(C). ∀N:module_ops(A, B). ∀g:C. ∀φ:(C → B). ∀x:C. " +
			"    coinduced_action(G, N, g, φ, x) = COND(x ∈ G.carrier, φ(G.mul(x, g)), N.zero)",
	},
	Reading: "The coinduced module is function_module(N, G.carrier), all functions " +
		"on the group with values in N and the value zero off the group; g carries φ to " +
		"x ↦ φ(x·g), a left action. The condition keeps the translate zero off the group.",
})}

// GroupModuleNormDef — The sum of the translates of a member of a module under a finite group.
var GroupModuleNormDef = groupModuleNormDefThm{family.Define(registry.DefEntry{
	Name:  "GroupModuleNormDef",
	Key:   "prop_8fc12b984fa0a8fb",
	Const: "group_module_norm",
	Type:  "group_ops(C) → module_ops(A, B) → (C → B → B) → B → B",
	Equations: []string{
		"∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀x:B. " +
			"    group_module_norm(G, M, act, x) = module_sum(M.add, M.zero, G.carrier, λg:C. act(g, x))",
	},
	Reading: "The sum is over the whole carrier of the group and is meaningful only for a " +
		"finite group. For a module written multiplicatively it is the product of the conjugates.",
})}

// GroupModuleNormLinear — the norm m ↦ Σ_{g ∈ G} g·m of a module of a
// finite group is linear: it is the finite sum of the linear maps by which
// the members act (module_homomorphism.HomFiniteSum).
var GroupModuleNormLinear = groupModuleNormLinearThm{family.Add(registry.ProofEntry{
	Name: "GroupModuleNormLinear",
	Key:  "prop_36305e22737c84db",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
		},
		Conclusion: "module_homomorphism(R, M, M, group_module_norm(G, M, act))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		acted, finite Fact,
	) {
		a.Show(
			"the norm is the finite sum of the linear maps by which the members act",
			By(
				finite,
				GroupModuleModule.Read(acted),
				GroupModuleLinear.Read(acted),
				module_homomorphism.HomFiniteSum.At(R, M, M, a.TermAs[Set[C]]("G.carrier"), act),
				GroupModuleNormDef))
	}),
})}

// CosetActionDef — The action of a coset on a member of a module, through a representative.
var CosetActionDef = cosetActionDefThm{family.Define(registry.DefEntry{
	Name:  "CosetActionDef",
	Key:   "prop_d0c58e9e5911f560",
	Const: "coset_action",
	Type:  "(C → B → B) → set(C) → B → B",
	Equations: []string{
		"∀act:(C → B → B). ∀X:set(C). ∀x:B. coset_action(act, X, x) = act(εg:C. g ∈ X, x)",
	},
	Reading: "The representative is chosen; on a member fixed by a normal subgroup " +
		"N the value does not depend on it, so this is the action of quotient_group(G, " +
		"N) on the invariants of N. Off the invariants it is not an action.",
})}
