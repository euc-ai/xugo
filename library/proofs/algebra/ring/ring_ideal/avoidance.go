// avoidance.go — avoidance: finitely many ideals none inside a prime have a
// common member outside it, and an additive subgroup inside neither of two
// others has a member outside both.

package ring_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimeAvoidsFiniteIntersection — finitely many ideals, none of them inside
// the prime p, have a common member outside p. By induction on the set of
// ideals: with none, one serves; for one ideal I more, a common member c of
// the others times a member d of I outside p lies in I and in each of the
// others, and p, being prime, holds neither factor and so not the product.
var PrimeAvoidsFiniteIntersection = primeAvoidsFiniteIntersectionThm{family.Add(registry.ProofEntry{
	Name: "PrimeAvoidsFiniteIntersection",
	Key:  "prop_a3c2f1ea82233ad5",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀p:set(A). ∀T:set(set(A)).",
		Hypotheses: []string{
			"prime_ideal(R, p)",
			"finite(T)",
			"∀I:set(A). I ∈ T ⇒ ring_ideal(R, I) ∧ ¬(I ⊆ p)",
		},
		Conclusion: "∃x:A. x ∈ R.carrier ∧ x ∉ p ∧ (∀I:set(A). I ∈ T ⇒ x ∈ I)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		p *Expr[Set[A]],
		T *Expr[Set[Set[A]]],
		prime, finite, avoided Fact,
	) {
		r := a.TermAs[RingOps[A]]("R")
		a.Show(
			"by induction on the finite set T of ideals",
			ByInduction(finite_set.FiniteInductFreshOn, finite, avoided,
				Case(
					"with no ideal, one serves: it lies in R and outside p",
					Witness(a.TermAs[A]("R.one")),
					BySets(prime, comm_ring.OneIn.Read(R), PrimeIdealProper.At(r, p))),
				Case(
					"one ideal I more: a common member c of the others times a member d of I outside p",
					Derive(func(b *Argument) {
						I := b.FixAs[Set[A]]("I")
						b.FixAs[Set[Set[A]]]("t")
						carried := b.Conjuncts(
							b.Assume(),
							"some c in R outside p lies in every member of t",
							"I is not in t",
							"t is finite",
							"I is an ideal",
							"I does not lie inside p",
							"every member of t is an ideal not inside p")
						common, idealI, notInside, ideals := carried[0], carried[3], carried[4], carried[5]
						c, cFacts := b.UnpackAs[A](common, "c")
						d, dFacts := b.ObtainAs[A](
							"a member d of I outside p",
							"∃d:A. d ∈ I ∧ d ∉ p",
							BySets(notInside))
						dIn := b.Have(
							"d lies in R",
							"d ∈ R.carrier",
							BySets(dFacts, IdealSubset.Read(idealI)))
						cParts := b.Conjuncts(
							cFacts,
							"c lies in R",
							"c lies outside p",
							"c lies in every member of t")
						cm, dm := b.MemberOf[on.R](c, cParts[0]), b.MemberOf[on.R](d, dIn)
						inOthers := b.Have(
							"c·d lies in every member J of t: J holds c and absorbs d",
							"∀J:set(A). J ∈ t ⇒ c * d ∈ J",
							Derive(func(e *Argument) {
								J := e.FixAs[Set[A]]("J")
								inT := e.Assume()
								e.Show(
									"J absorbs d·c, which is c·d",
									By(
										Normalized,
										ideals.At(J),
										inT,
										cParts[2],
										IdealMul.At(r, J, d, c),
										comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(R)).At(cm, dm)))
							}))
						b.Take(b.TermAs[A]("c * d"))
						b.Show(
							"c·d lies in R, in I and in every member of t, and p holds neither factor",
							BySets(
								comm_ring.MulIn.Read(R).At(cm, dm),
								prime,
								cParts[1],
								dFacts,
								inOthers,
								idealI,
								PrimeIdealPrime.At(r, p, c, d),
								IdealMul.At(r, I, c, d)))
					}))))
	}),
})}

// AvoidsTwoSubgroups — an additive subgroup I of a ring lying inside neither
// of two additive subgroups J₁ and J₂ has a member outside both. Take a in I
// off J₁ and b in I off J₂: a serves unless it lies in J₂, and b unless it
// lies in J₁; then a + b lies in I and in neither, since (a + b) − b = a lies
// off J₁ and (a + b) − a = b lies off J₂. No primality enters, so the
// subgroups may be ideals of different subrings of the ring.
var AvoidsTwoSubgroups = avoidsTwoSubgroupsThm{family.Add(registry.ProofEntry{
	Name: "AvoidsTwoSubgroups",
	Key:  "prop_57fd0114b25c0bfa",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I J₁ J₂:set(A).",
		Hypotheses: []string{
			"subgroup(additive_group(R), I)",
			"subgroup(additive_group(R), J₁)",
			"subgroup(additive_group(R), J₂)",
			"¬(I ⊆ J₁)",
			"¬(I ⊆ J₂)",
		},
		Conclusion: "∃x:A. x ∈ I ∧ x ∉ J₁ ∧ x ∉ J₂",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		I, J1, J2 *Expr[Set[A]],
		subgroupI, subgroupJ1, subgroupJ2, notInside1, notInside2 Fact,
	) {
		G := arg.TermAs[group.GroupOps[A]]("additive_group(R)")
		a, aFacts := arg.ObtainAs[A](
			"a member a of I outside J₁",
			"∃a:A. a ∈ I ∧ a ∉ J₁",
			BySets(notInside1))
		b, bFacts := arg.ObtainAs[A](
			"a member b of I outside J₂",
			"∃b:A. b ∈ I ∧ b ∉ J₂",
			BySets(notInside2))
		inRing := arg.Have(
			"a and b lie in R",
			"a ∈ R.carrier ∧ b ∈ R.carrier",
			BySets(aFacts, bFacts, subgroupI, group.SubgroupSubset.At(G, I)))
		aInJ2 := arg.Unless(
			arg.Term("a ∉ J₂"),
			"a, outside J₂ as well, serves",
			Given(func(c *Argument, aOff Fact) {
				c.Take(a)
				c.Show(
					"a lies in I and outside both",
					By(aFacts, aOff))
			}))
		bInJ1 := arg.Unless(
			arg.Term("b ∉ J₁"),
			"b, outside J₁ as well, serves",
			Given(func(c *Argument, bOff Fact) {
				c.Take(b)
				c.Show(
					"b lies in I and outside both",
					By(bFacts, bOff))
			}))
		cancel := arg.Have(
			"taking b from a + b leaves a, and taking a leaves b",
			"a + b + -b = a ∧ a + b + -a = b",
			ByArith(R, inRing))
		sum := arg.TermAs[A]("a + b")
		arg.Take(sum)
		arg.Show(
			"a + b lies in I; in J₁ it would put a there, in J₂ it would put b there",
			By(
				Normalized,
				aFacts,
				bFacts,
				aInJ2,
				bInJ1,
				cancel,
				subgroupI,
				subgroupJ1,
				subgroupJ2,
				module_record.AdditiveGroupDef,
				group.SubgroupMul.At(G, I, a, b),
				group.SubgroupMulInv.At(G, J1, sum, b),
				group.SubgroupMulInv.At(G, J2, sum, a)))
	}),
})}
