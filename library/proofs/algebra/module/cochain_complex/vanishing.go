// Vanishing of cohomology in one degree: a contracting homotopy there, a
// retract of a complex without it, and coboundaries lifted along a cochain
// map onto in each degree.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ContractingHomotopyAcyclic — maps h(n) from degree n + 1 down to degree n
// with d ∘ h + h ∘ d the identity on degree n + 1, h(n + 1) keeping zero,
// leave no cohomology in degree n + 1: a cocycle u is the coboundary of
// h(n)(u).
var ContractingHomotopyAcyclic = contractingHomotopyAcyclicThm{family.Add(registry.ProofEntry{
	Name: "ContractingHomotopyAcyclic",
	Key:  "prop_7c4ac8cdcb43de0f",
	Build: CochainComplex.Law(Statement{
		Binders: "∀h:(num → B → B). ∀n:num.",
		Hypotheses: []string{
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ h(n)(u) ∈ Q.terms(n)",
			"h(n + 1)(Q.zero) = Q.zero",
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ Q.add(Q.d(n)(h(n)(u)), h(n + 1)(Q.d(n + 1)(u))) = u",
		},
		Conclusion: "cochain_exact_at(Q, n + 1)",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		h *Arrow2[Nat, B, B],
		n *Expr[Nat],
		lowers, keepsZero, homotopy Fact,
	) {
		modules, coboundaryHoms := CochainModules.Read(complexQ), CochainCoboundaryHom.Read(complexQ)
		Q := a.TermAs[ComplexOps[A, B]]("Q")
		next := a.TermAs[Nat]("n + 1")
		contained := a.Have(
			"every cocycle of degree n + 1 is the coboundary of its image under h(n)",
			"cocycles(Q, n + 1) ⊆ coboundaries(Q, n + 1)",
			Simp(Fwd(set_basic.SubsetDef), Fwd(CoboundariesSucc.Read(complexQ))),
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				cocycle := b.Assume()
				parts := b.Conjuncts(
					b.Have(
						"u lies in Q.terms(n + 1) and Q.d(n + 1) kills it",
						"u ∈ Q.terms(n + 1) ∧ Q.d(n + 1)(u) = Q.zero",
						BySets(cocycle, CocyclesDef.At(Q, next))),
					"u lies in Q.terms(n + 1)",
					"Q.d(n + 1) kills u")
				inTerms, killed := parts[0], parts[1]
				reduced := b.Have(
					"the homotopy identity at u, with d(u) = 0 and h(0) = 0",
					"Q.add(Q.d(n)(h(n)(u)), Q.zero) = u",
					By(inTerms, killed, keepsZero, homotopy.At(u)))
				primitive := b.Have(
					"so u is the coboundary of h(n)(u)",
					"Q.d(n)(h(n)(u)) = u",
					ByChase(Depth(0), modules, coboundaryHoms, reduced, inTerms, lowers.At(u)))
				b.Show(
					"which places u in the image of Q.d(n)",
					By(inTerms, primitive, lowers.At(u), set_basic.InImage))
			}))
		a.Show(
			"and every coboundary is a cocycle",
			Unfold(CochainExactAtDef),
			BySets(contained, CoboundariesSubsetCocycles.Read(complexQ).At(next)))
	}),
})}

// RetractAcyclic — a retract of a cochain complex without cohomology in
// degree n has none there either: for cochain maps f: Q → Q' and
// g: Q' → Q with f ∘ g the identity on Q' in degree n, a cocycle x of Q'
// goes by g to a cocycle of Q, a coboundary there, and f carries it back
// to x as a coboundary.
var RetractAcyclic = retractAcyclicThm{family.Add(registry.ProofEntry{
	Name: "RetractAcyclic",
	Key:  "prop_c64431d7ffe4b50f",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"cochain_map(Q', Q, g)",
			"∀x:C. x ∈ Q'.terms(n) ⇒ f(n)(g(n)(x)) = x",
			"cochain_exact_at(Q, n)",
		},
		Conclusion: "cochain_exact_at(Q', n)",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		retract CochainComplexFact[on.R],
		f *Arrow2[Nat, B, C],
		g *Arrow2[Nat, C, B],
		n *Expr[Nat],
		forward, backward, section, vanishing Fact,
	) {
		Q := a.TermAs[ComplexOps[A, B]]("Q")
		retracted := a.TermAs[ComplexOps[A, C]]("Q'")
		exact := a.Unfolded(vanishing, CochainExactAtDef)
		contained := a.Have(
			"every cocycle of Q' in degree n is a coboundary",
			"cocycles(Q', n) ⊆ coboundaries(Q', n)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[C]("x")
				cocycle := b.Assume()
				pulled := b.Have(
					"g(n)(x) is a cocycle of Q, so a coboundary of Q",
					"g(n)(x) ∈ coboundaries(Q, n)",
					By(cocycle, exact, GroupPremises(complexQ, backward, CochainMapCocycles.Read(retract).At(Q, g, n))))
				pushed := b.Have(
					"f(n) carries it to a coboundary of Q'",
					"f(n)(g(n)(x)) ∈ coboundaries(Q', n)",
					By(pulled, GroupPremises(retract, forward, CochainMapCocycles.Read(complexQ).At(retracted, f, n))))
				inTerms := b.Have(
					"x lies in Q'.terms(n)",
					"x ∈ Q'.terms(n)",
					BySets(cocycle, CocyclesDef.At(retracted, n)))
				b.Show(
					"and f(n)(g(n)(x)) is x",
					By(Normalized, pushed, inTerms, section.At(x)))
			}))
		a.Show(
			"and every coboundary is a cocycle",
			Unfold(CochainExactAtDef),
			BySets(contained, CoboundariesSubsetCocycles.Read(retract).At(n)))
	}),
})}

// CoboundaryLift — along a cochain map p: V → W onto in each degree, a
// coboundary z of W lifts to a coboundary of V: z is W.d(m)(x), x is
// p(m)(u), and p carries V.d(m)(u) to W.d(m)(p(m)(u)) = z.
var CoboundaryLift = coboundaryLiftThm{family.Add(registry.ProofEntry{
	Name: "CoboundaryLift",
	Key:  "prop_d54288162e43cf43",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀V:complex_ops(A, B). " +
			"∀W:complex_ops(A, C). " +
			"∀p:(num → B → C). " +
			"∀n:num. " +
			"∀z:C.",
		Hypotheses: []string{
			"cochain_map(R, V, W, p)",
			"∀m:num. image(p(m), V.terms(m)) = W.terms(m)",
			"z ∈ coboundaries(W, n)",
		},
		Conclusion: "∃y:B. y ∈ coboundaries(V, n) ∧ p(n)(y) = z",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		V *Expr[ComplexOps[A, B]],
		W *Expr[ComplexOps[A, C]],
		p *Arrow2[Nat, B, C],
		n *Expr[Nat],
		z *Expr[C],
		cochainMap, onto, boundary Fact,
	) {
		a.Cases(a.Term("n = 0"))
		a.When(
			"in degree 0 the coboundaries are zero, and p(0) keeps zero",
			func(b *Argument, zero Fact) {
				vanishes := b.Have(
					"z is the zero of W",
					"z = W.zero",
					By(Normalized, zero, boundary, CoboundariesDef.At(W, n), set_basic.InSing.Inst[C]()))
				linear := b.Have(
					"p(n) is linear",
					"module_homomorphism(R, complex_module(V, n), complex_module(W, n), p(n))",
					By(CochainMapHom.Read(cochainMap).At(n)))
				keeps := b.Have(
					"so it carries the zero of V to the zero of W",
					"p(n)(V.zero) = W.zero",
					By(module_homomorphism.HomZero.Read(linear)))
				b.Take(b.TermAs[B]("V.zero"))
				b.Show(
					"the zero of V is the coboundary that lifts it",
					By(Normalized, zero, vanishes, keeps, CoboundariesDef.At(V, n), set_basic.InSing.Inst[B]()))
			})
		a.Otherwise(
			"in degree m + 1, lift a primitive of z and take its coboundary",
			func(b *Argument, positive Fact) {
				m, successor := b.ObtainAs[Nat](
					"the degree is m + 1",
					"∃m:num. n = m + 1",
					By(positive, nat_arith.NonzeroIsSucc.At(n)))
				inImage := b.Have(
					"so z lies in the image of W.d(m)",
					"z ∈ image(W.d(m), W.terms(m))",
					ByArith(successor, boundary, CoboundariesDef.At(W, n)))
				x, primitive := b.ObtainAs[C](
					"z is the coboundary of some x of degree m",
					"∃x:C. x ∈ W.terms(m) ∧ W.d(m)(x) = z",
					By(inImage, set_basic.InImage))
				u, lifted := b.ObtainAs[B](
					"x is p(m)(u) for some u of degree m",
					"∃u:B. u ∈ V.terms(m) ∧ p(m)(u) = x",
					By(primitive, onto.At(m), set_basic.InImage))
				image := b.Have(
					"V.d(m)(u) lies in the image of V.d(m)",
					"V.d(m)(u) ∈ image(V.d(m), V.terms(m))",
					By(lifted, set_basic.InImage))
				coboundary := b.Have(
					"so it is a coboundary of V in degree n",
					"V.d(m)(u) ∈ coboundaries(V, n)",
					ByArith(successor, image, CoboundariesDef.At(V, n)))
				b.Take(b.TermAs[B]("V.d(m)(u)"))
				b.Show(
					"and p carries it to W.d(m)(p(m)(u)) = W.d(m)(x) = z",
					By(
						Normalized,
						coboundary,
						successor,
						lifted,
						primitive,
						CochainMapSquare.Read(cochainMap).At(m, u)))
				_ = x
			})
	}),
})}
