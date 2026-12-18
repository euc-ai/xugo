// conjugate_primes.go — prime ideals under a finite group of ring
// automorphisms: the group permutes the maximal ideals over a common
// contraction transitively.

package decomposition_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConjugatePrimesTransitive — a finite group G of permutations of a ring,
// keeping the ring and a finite set S of its maximal ideals, all over one
// prime P of a subset B that holds the norm Π_{g∈G} g(x) of every x, permutes
// S transitively. Were some V in S outside the orbit of W, the separator e of
// W from the rest of S would make 1 − e a member of W and of no other member
// of S. Its norm lies in B ∩ W = P ⊆ V, so the prime V holds a conjugate
// g(1 − e), and g⁻¹(V), a member of S other than W, holds 1 − e.
var ConjugatePrimesTransitive = conjugatePrimesTransitiveThm{family.Add(registry.ProofEntry{
	Name: "ConjugatePrimesTransitive",
	Key:  "prop_91386cbe4f73c528",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀G:set(permutation(A)). ∀S:set(set(A)). ∀W B P:set(A).",
		Hypotheses: []string{
			"finite(G)",
			"finite(S)",
			"W ∈ S",
			"permutation_identity ∈ G",
			"∀g:permutation(A). g ∈ G ⇒ permutation_inverse(g) ∈ G",
			"∀V:set(A). V ∈ S ⇒ maximal_ideal(R, V) ∧ B ∩ V = P",
			"∀g:permutation(A). ∀V:set(A). g ∈ G ∧ V ∈ S ⇒ image(permutation_map(g), V) ∈ S",
			"∀g:permutation(A). ∀x:A. g ∈ G ∧ x ∈ R.carrier ⇒ permutation_map(g, x) ∈ R.carrier",
			"∀x:A. x ∈ R.carrier ⇒ module_sum(R.mul, R.one, G, λg:permutation(A). permutation_map(g, x)) ∈ B",
		},
		Conclusion: "image(λg:permutation(A). image(permutation_map(g), W), G) = S",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		G *Expr[Set[Permutation[A]]],
		S *Expr[Set[Set[A]]],
		W, B, P *Expr[Set[A]],
		finiteG, finiteS, chosen, identity, inverses, overP, kept, ringKept, norms Fact,
	) {
		r := a.TermAs[RingOps[A]]("R")
		orbit := a.TermAs[Set[Set[A]]]("image(λg:permutation(A). image(permutation_map(g), W), G)")
		maximals := a.Have(
			"every member of S is maximal",
			"∀I:set(A). I ∈ S ⇒ maximal_ideal(R, I)",
			By(overP))
		inside := a.Have(
			"the orbit of W lies in S",
			"image(λg:permutation(A). image(permutation_map(g), W), G) ⊆ S",
			BySets(kept, chosen, set_image.ImageSubsetIff))
		covers := a.Have(
			"every V in S lies in the orbit of W",
			"S ⊆ image(λg:permutation(A). image(permutation_map(g), W), G)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				inS := b.Assume()
				outside := b.SupposeNot()
				overW := b.Have(
					"W is maximal and lies over P",
					"maximal_ideal(R, W) ∧ B ∩ W = P",
					By(chosen, overP.At(W)))
				overV := b.Have(
					"V is maximal and lies over P",
					"maximal_ideal(R, V) ∧ B ∩ V = P",
					By(inS, overP.At(V)))
				e, eFacts := b.ObtainAs[A](
					"the separator e of W from the other members of S",
					"∃e:A. e ∈ R.carrier ∧ e - R.one ∈ W ∧ (∀U:set(A). U ∈ S ∧ U ≠ W ⇒ e ∈ U)",
					By(finiteS, chosen, maximals, ring_ideal.MaximalSeparator.Read(R).At(S, W)))
				eParts := b.Conjuncts(
					eFacts,
					"e lies in R",
					"e is one modulo W",
					"e lies in every other member of S")
				em := b.MemberOf[on.R](e, eParts[0])
				one := b.MemberOf[on.R](b.TermAs[A]("R.one"), comm_ring.OneIn.Read(R))
				d := comm_ring.SubIn.Read(R).At(one, em)
				idealW := b.Have(
					"W is an ideal",
					"ring_ideal(R, W)",
					By(overW, ring_ideal.MaximalIdealIdeal.At(r, W)))
				negation := b.Have(
					"1 − e is the negative of e − 1",
					"-(e - R.one) = R.one - e",
					ByArith(R, em, one))
				dInW := b.Have(
					"W holds e − 1, so its negative 1 − e",
					"R.one - e ∈ W",
					By(
						Normalized,
						idealW,
						eParts[1],
						negation,
						ring_ideal.IdealNeg.Read(R).At(W, b.TermAs[A]("e - R.one"))))
				dOutside := b.Have(
					"no other member U of S holds 1 − e: U holds e, and with it would hold 1",
					"∀U:set(A). U ∈ S ∧ U ≠ W ⇒ R.one - e ∉ U",
					Derive(func(c *Argument) {
						U := c.FixAs[Set[A]]("U")
						other := c.Assume()
						maximalU := c.Have(
							"U is maximal",
							"maximal_ideal(R, U)",
							By(other, maximals.At(U)))
						c.Show(
							"1 − e + e = 1, which the proper ideal U does not hold",
							By(
								other,
								maximalU,
								eParts[2].At(U),
								comm_ring.SubAddCancelOn.Read(R).At(one, em),
								ring_ideal.MaximalIdealIdeal.At(r, U),
								ring_ideal.MaximalIdealProper.At(r, U),
								ring_ideal.IdealAdd.At(r, U, d, e)))
					}))
				conjugate := b.TermAs[Fun[Permutation[A], A]]("λg:permutation(A). permutation_map(g, R.one - e)")
				conjugatesIn := b.Have(
					"every conjugate of 1 − e lies in R",
					"∀g:permutation(A). g ∈ G ⇒ permutation_map(g, R.one - e) ∈ R.carrier",
					By(ringKept, d))
				normInW := b.Have(
					"W holds the norm of 1 − e, holding its conjugate under the identity",
					"module_sum(R.mul, R.one, G, λg:permutation(A). permutation_map(g, R.one - e)) ∈ W",
					By(
						dInW,
						identity,
						finiteG,
						conjugatesIn,
						ring_ideal.MaximalIsPrime.Read(R).At(W),
						overW,
						symmetric_group.MapIdentity.At(d),
						ring_ideal.PrimeContainsProduct.Read(R).At(W, G, conjugate)))
				g, gFacts := b.ObtainAs[Permutation[A]](
					"the norm lies in B ∩ W = P ⊆ V, so the prime V holds some conjugate g(1 − e)",
					"∃g:permutation(A). g ∈ G ∧ permutation_map(g, R.one - e) ∈ V",
					BySets(
						normInW,
						norms.At(d),
						d,
						overW,
						overV,
						finiteG,
						conjugatesIn,
						ring_ideal.MaximalIsPrime.Read(R).At(V),
						ring_ideal.PrimeContainsProduct.Read(R).At(V, G, conjugate)))
				gParts := b.Conjuncts(
					gFacts,
					"g lies in G",
					"V holds g(1 − e)")
				inverse := b.TermAs[Permutation[A]]("permutation_inverse(g)")
				pulled := b.TermAs[Set[A]]("image(permutation_map(permutation_inverse(g)), V)")
				pulledInS := b.Have(
					"g⁻¹(V) lies in S",
					"image(permutation_map(permutation_inverse(g)), V) ∈ S",
					By(inS, gParts[0], inverses.At(g), kept.At(inverse, V)))
				pulledNotW := b.Have(
					"g⁻¹(V) is not W, for V = g(W) would lie in the orbit",
					"image(permutation_map(permutation_inverse(g)), V) ≠ W",
					BySets(outside, gParts[0], symmetric_group.PermutationImageInverse.At(g, V), set_image.FunInImage))
				b.Show(
					"g⁻¹(V) holds 1 − e, which no member of S other than W holds",
					By(
						gParts[1],
						pulledInS,
						pulledNotW,
						dOutside.At(pulled),
						symmetric_group.PermutationImageMember.At(inverse, V, d),
						symmetric_group.PermutationInverseInverse.At(g)))
			}))
		a.Show(
			"the orbit of W is S",
			By(inside, covers, set_order.SubsetAntisym.At(orbit, S)))
	}),
})}
