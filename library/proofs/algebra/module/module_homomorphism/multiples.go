package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// HomMultiple — a linear map carries the multiple k·u = u + ⋯ + u of a
// point of its source to the same multiple of the image, the multiple
// staying in the source: a linear map is a homomorphism of the additive
// groups.
var HomMultiple = homMultipleThm{family.Add(registry.ProofEntry{
	Name: "HomMultiple",
	Key:  "prop_bac051feceab8724",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, D). ∀f:(B → D). ∀u:B. ∀k:num.",
		Hypotheses: []string{
			"module_homomorphism(R, M, N, f)",
			"u ∈ M.carrier",
		},
		Conclusion: "monoid_pow(M.add, M.zero, u, k) ∈ M.carrier ∧ " +
			"f(monoid_pow(M.add, M.zero, u, k)) = monoid_pow(N.add, N.zero, f(u), k)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		f *Arrow[B, D],
		u *Expr[B],
		k *Expr[Nat],
		linear, inM Fact,
	) {
		additive := a.Have(
			"the source is an additive group",
			"group_on(module_additive_group(M))",
			By(linear, HomSource, module.AddGroupOn))
		groupHom := a.Have(
			"a linear map is a homomorphism of the additive groups",
			"group_homomorphism(module_additive_group(M), module_additive_group(N), f)",
			By(linear, HomGroup))
		a.Show(
			"the multiple lies in the source and the map preserves it",
			By(
				inM,
				At(group.PowIn.Read(additive), u, k),
				At(group_homomorphism.MapPow.Read(groupHom), u, k),
				module_record.ModuleAdditiveGroupDef))
	}),
})}
