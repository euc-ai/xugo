// Exactness read off the cohomology: two complexes whose cohomology modules
// in one degree are isomorphic are exact in that degree together.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IsomorphicCohomologyExact — two cochain complexes whose cohomology modules
// in degree n are isomorphic are exact in degree n together. Exactness is
// the cohomology being the zero class alone (CohomologyTrivialIffExact), and
// an isomorphism is a bijection of the classes that keeps the zero class.
var IsomorphicCohomologyExact = isomorphicCohomologyExactThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicCohomologyExact",
	Key:  "prop_108c06292e52fe5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀P:complex_ops(A, C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, P)",
			"module_isomorphic(R, cohomology_module(Q, n), cohomology_module(P, n))",
		},
		Conclusion: "cocycles(Q, n) = coboundaries(Q, n) ⇔ cocycles(P, n) = coboundaries(P, n)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		P *Expr[ComplexOps[A, C]],
		n *Expr[Nat],
		source, target, isomorphic Fact,
	) {
		classesQ := a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q, n)")
		classesP := a.TermAs[ModuleOps[A, Set[C]]]("cohomology_module(P, n)")
		f, isomorphism := a.ObtainAs[Fun[Set[B], Set[C]]](
			"choose an isomorphism of the cohomology modules",
			"∃f:(set(B) → set(C)). module_isomorphism(R, cohomology_module(Q, n), cohomology_module(P, n), f)",
			By(isomorphic, module_homomorphism.ModuleIsomorphicDef.At(R, classesQ, classesP)))
		laws := a.Conjuncts(
			a.Unfolded(isomorphism, module_homomorphism.ModuleIsomorphismDef),
			"f is linear",
			"f is one-to-one on the classes",
			"f is onto the classes")
		zeros := a.Have(
			"each zero class is a class",
			"cohomology_module(Q, n).zero ∈ cohomology_module(Q, n).carrier ∧ "+
				"cohomology_module(P, n).zero ∈ cohomology_module(P, n).carrier",
			By(
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(laws[0]))),
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(laws[0])))))
		classes := a.Have(
			"f, a bijection of the classes keeping the zero class, "+
				"leaves one class on one side exactly when on the other",
			"cohomology_module(Q, n).carrier = {cohomology_module(Q, n).zero} ⇔ "+
				"cohomology_module(P, n).carrier = {cohomology_module(P, n).zero}",
			By(
				laws[1],
				laws[2],
				zeros,
				At(
					functions.BijectiveOnSingleton,
					a.TermAs[Set[Set[B]]]("cohomology_module(Q, n).carrier"),
					a.TermAs[Set[Set[C]]]("cohomology_module(P, n).carrier"),
					f,
					a.TermAs[Set[B]]("cohomology_module(Q, n).zero"),
					a.TermAs[Set[C]]("cohomology_module(P, n).zero"))))
		a.Show(
			"on each side exactness is the cohomology being the zero class alone",
			By(
				classes,
				CohomologyClassCarrier.At(Q, n),
				CohomologyClassCarrier.At(P, n),
				CohomologyTrivialIffExact.Read(source).At(n),
				CohomologyTrivialIffExact.Read(target).At(n)))
	}),
})}
