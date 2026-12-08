// isomorphic_singleton.go — the zero module read along an isomorphism of
// modules.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicSingletonCarrier — of two isomorphic modules, one is the zero
// module exactly when the other is: an isomorphism is a bijection of the
// carriers, which makes one a singleton exactly when it makes the other
// one.
var IsomorphicSingletonCarrier = isomorphicSingletonCarrierThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicSingletonCarrier",
	Key:  "prop_6cf4424abacc5da0",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A,B). ∀N:module_ops(A,C).",
		Hypotheses: []string{"module_isomorphic(R,M,N)"},
		Conclusion: "(M.carrier = {M.zero}) ⇔ (N.carrier = {N.zero})",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		N *Expr[module_record.ModuleOps[A, C]],
		iso Fact,
	) {
		f, isomorphism := a.ObtainAs[Fun[B, C]](
			"choose an isomorphism of the modules",
			"∃f:(B → C). module_isomorphism(R,M,N,f)",
			By(iso, ModuleIsomorphicDef.At(R, M, N)))
		laws := a.Conjuncts(
			a.Unfolded(isomorphism, ModuleIsomorphismDef),
			"f is linear",
			"f is injective",
			"f is onto")
		linear, injective, onto := laws[0], laws[1], laws[2]
		zeros := a.Have(
			"each zero lies in its carrier",
			"M.zero ∈ M.carrier ∧ N.zero ∈ N.carrier",
			By(
				group.OneIn.Read(module.AddGroupOn.Read(HomSource.Read(linear))),
				group.OneIn.Read(module.AddGroupOn.Read(HomTarget.Read(linear)))))
		a.Show(
			"a bijection of the carriers makes one a singleton exactly when it makes the other one",
			By(
				injective,
				onto,
				zeros,
				At(
					functions.BijectiveOnSingleton,
					a.TermAs[Set[B]]("M.carrier"),
					a.TermAs[Set[C]]("N.carrier"),
					f,
					a.TermAs[B]("M.zero"),
					a.TermAs[C]("N.zero"))))
	}),
})}
