// Exactness carried along a cochain map: a cochain map onto in a degree and
// one-to-one in the next carries the equality of cocycles and coboundaries
// in that degree from its source to its target.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainMapTransportsExactness — a cochain map f from Q to P that is onto
// P.terms(n) and one-to-one on Q.terms(n + 1) carries exactness in degree n
// from Q to P: a cocycle of P is the image of an element u of Q.terms(n),
// which is a cocycle since f has trivial kernel in degree n + 1
// (TrivialKernelReflectsCocycle), hence a coboundary of Q, whose image is a
// coboundary of P.
var CochainMapTransportsExactness = cochainMapTransportsExactnessThm{family.Add(registry.ProofEntry{
	Name: "CochainMapTransportsExactness",
	Key:  "prop_304029b749d5209a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀P:complex_ops(A, C). ∀f:(num → B → C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, P)",
			"cochain_map(R, Q, P, f)",
			"image(f(n), Q.terms(n)) = P.terms(n)",
			"injective_on(Q.terms(n + 1), f(n + 1))",
			"cochain_exact_at(Q, n)",
		},
		Conclusion: "cochain_exact_at(P, n)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		P *Expr[ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		n *Expr[Nat],
		source, target, mapFact, onto, injective, exact Fact,
	) {
		succ := a.TermAs[Nat]("n + 1")
		every := a.Unfolded(exact, CochainExactAtDef)
		hom := a.Have(
			"the cochain map is linear in the successor degree",
			"module_homomorphism(R, complex_module(Q, n + 1), complex_module(P, n + 1), f(n + 1))",
			By(At(CochainMapHom.Read(mapFact), succ)))
		zero := a.Have(
			"the linear map sends zero to zero",
			"f(n + 1, Q.zero) = P.zero",
			By(module_homomorphism.HomZero.Read(hom)))
		degree := a.Have(
			"the successor degree is a module",
			"module_on(R, complex_module(Q, n + 1))",
			By(At(CochainModules.Read(source), succ)))
		zeroIn := a.Have(
			"the zero lies in the successor degree",
			"Q.zero ∈ Q.terms(n + 1)",
			By(group.OneIn.Read(module.AddGroupOn.Read(degree)).AsFact()))
		kernel := a.Have(
			"only zero is sent to zero in the successor degree",
			"∀x:B. x ∈ Q.terms(n + 1) ∧ f(n + 1, x) = P.zero ⇒ x = Q.zero",
			injective.Simp(Fwd(functions.InjectiveOnDef)),
			By(zeroIn, zero, injective))
		inside := a.Have(
			"every target cocycle comes from a source coboundary",
			"cocycles(P, n) ⊆ coboundaries(P, n)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[C]("c")
				cycle := b.Assume()
				in := b.Have(
					"the cocycle lies in the image of the source degree",
					"c ∈ image(f(n), Q.terms(n))",
					onto.Rw(),
					BySets(b.Unfolded(cycle, CocyclesDef)))
				u, from := b.UnpackAs[B](b.Simplified(in, Fwd(set_basic.InImage)), "u")
				image := b.Have(
					"the image of u is the given cocycle",
					"f(n, u) ∈ cocycles(P, n)",
					By(from, cycle))
				pull := b.Have(
					"u is a source cocycle, the cochain map having trivial kernel in the successor degree",
					"u ∈ cocycles(Q, n)",
					By(mapFact, kernel, from, image, TrivialKernelReflectsCocycle.Read(source)))
				bound := b.Have(
					"u is a source coboundary by exactness",
					"u ∈ coboundaries(Q, n)",
					every.RwRev(),
					By(pull))
				push := b.Have(
					"the cochain map sends coboundaries to coboundaries",
					"∀v:B. v ∈ coboundaries(Q, n) ⇒ f(n, v) ∈ coboundaries(P, n)",
					By(source, target, mapFact, CochainMapCocycles.At(R, Q, P, f, n)))
				b.Show(
					"the image of the source coboundary is c",
					By(bound, from, push.At(u)))
			}))
		a.Show(
			"cocycles and coboundaries agree in the target degree",
			Unfold(CochainExactAtDef),
			By(inside, At(CoboundariesSubsetCocycles.Read(target), n), set_order.SubsetAntisym))
	}),
})}
