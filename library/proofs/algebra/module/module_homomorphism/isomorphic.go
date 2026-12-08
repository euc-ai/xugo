// isomorphic.go — isomorphism of modules as a relation: modules isomorphic
// to a common third are isomorphic, and the target of a map onto it is the
// cokernel of a map exact before it.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicTrans — modules isomorphic to a common third module are
// isomorphic to each other, by the composite of the two isomorphisms.
var IsomorphicTrans = isomorphicTransThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicTrans",
	Key:  "prop_c21fa9dd8ec6eeec",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀L:module_ops(A, D).",
		Hypotheses: []string{
			"module_isomorphic(R, M, N)",
			"module_isomorphic(R, N, L)",
		},
		Conclusion: "module_isomorphic(R, M, L)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, C]],
		L *Expr[ModuleOps[A, D]],
		first, second Fact,
	) {
		f, fIso := a.UnpackAs[Fun[B, C]](a.Unfolded(first, ModuleIsomorphicDef), "f")
		g, gIso := a.UnpackAs[Fun[C, D]](a.Unfolded(second, ModuleIsomorphicDef), "g")
		a.Show(
			"the composite g ∘ f is an isomorphism of M onto L",
			By(
				fIso,
				gIso,
				IsomorphismCompose.At(R, M, N, L, f, g),
				IsomorphicOfIsomorphism.At(R, M, L, a.TermAs[Fun[B, D]]("g ∘ f"))))
	}),
})}

// CokernelIsomorphic — when g maps Y onto Z and the image of f is the
// kernel of g, Z is the cokernel of f: Y/f(S) ≅ Z, by the first
// isomorphism theorem.
var CokernelIsomorphic = cokernelIsomorphicThm{family.Add(registry.ProofEntry{
	Name: "CokernelIsomorphic",
	Key:  "prop_a7277f880b57cbf9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Y:module_ops(A, C). " +
			"∀Z:module_ops(A, D). " +
			"∀S:set(B). " +
			"∀f:(B → C). " +
			"∀g:(C → D).",
		Hypotheses: []string{
			"module_homomorphism(R, Y, Z, g)",
			"exact_at(Z.zero, S, Y.carrier, f, g)",
			"image(g, Y.carrier) = Z.carrier",
		},
		Conclusion: "module_isomorphic(R, quotient_module(Y, image(f, S)), Z)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Y *Expr[ModuleOps[A, C]],
		Z *Expr[ModuleOps[A, D]],
		S *Expr[Set[B]],
		f *Arrow[B, C],
		g *Arrow[C, D],
		linear, exact, onto Fact,
	) {
		a.Show(
			"Y/ker g is isomorphic to g(Y) = Z, and ker g = f(S)",
			By(
				exact,
				onto,
				ExactAtDef,
				FirstIsomorphism.Read(linear),
				module_record.RestrictModuleCarrier.At(Z),
				IsomorphicOfIsomorphism))
	}),
})}
