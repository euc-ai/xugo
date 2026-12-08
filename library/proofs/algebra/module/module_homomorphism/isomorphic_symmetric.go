// isomorphic_symmetric.go — isomorphism of modules is symmetric: the inverse
// of an isomorphism is one.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicSym — Isomorphism of modules is symmetric: the inverse of an isomorphism of M onto N is an isomorphism of N onto M.
var IsomorphicSym = isomorphicSymThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicSym",
	Key:  "prop_b5bd140825684bec",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C).",
		Hypotheses: []string{"module_isomorphic(R, M, N)"},
		Conclusion: "module_isomorphic(R, N, M)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		given Fact,
	) {
		f, fIso := a.UnpackAs[Fun[B, C]](a.Unfolded(given, ModuleIsomorphicDef), "f")
		a.Show(
			"the inverse of f is an isomorphism of N onto M",
			By(
				fIso,
				IsomorphismInverse.At(R, M, N, f),
				IsomorphicOfIsomorphism.At(R, N, M, a.TermAs[Fun[C, B]]("inverse_on(M.carrier, f)"))))
	}),
})}
