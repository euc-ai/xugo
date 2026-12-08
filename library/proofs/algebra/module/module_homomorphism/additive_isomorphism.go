// additive_isomorphism.go — forgetting the scalars, an isomorphism of
// modules is an isomorphism of their additive groups.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphismAdditiveGroups — an isomorphism of modules is an isomorphism of
// their additive groups: it is a homomorphism of the additive groups
// (HomGroup), one-to-one and onto the target's carrier, which is the
// carrier of the target's additive group.
var IsomorphismAdditiveGroups = isomorphismAdditiveGroupsThm{family.Add(registry.ProofEntry{
	Name: "IsomorphismAdditiveGroups",
	Key:  "prop_b976b0337f4377f2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀f:(B → C).",
		Hypotheses: []string{
			"module_isomorphism(R, M, N, f)",
		},
		Conclusion: "group_isomorphism(module_additive_group(M), module_additive_group(N), f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		iso Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(iso, ModuleIsomorphismDef),
			"f is linear",
			"f is one-to-one on M",
			"f maps M onto N")
		a.Show(
			"a linear map is a homomorphism of the additive groups, whose carriers are the modules' carriers",
			Unfold(group_homomorphism.GroupIsomorphismDef),
			By(parts[1], parts[2], HomGroup.Read(parts[0]), module_record.ModuleAdditiveGroupFields))
	}),
})}
