package ideal_factorization

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ComaximalDecomposition — comaximal ideals write one as a member of each:
// the span of their union is the ring, which holds one, and that span is
// the set of element sums.
var ComaximalDecomposition = comaximalDecompositionThm{family.Add(registry.ProofEntry{
	Name: "ComaximalDecomposition",
	Key:  "prop_6bed5f9e42f04781",
	Build: family.Theorem(Statement{
		Binders: "∀c:comm_ring_on(A). ∀I J:set(A).",
		Hypotheses: []string{
			"ring_ideal(c, I)",
			"ring_ideal(c, J)",
			"ideal_span(c, I ∪ J) = c.carrier",
		},
		Conclusion: "∃u v:A. u ∈ I ∧ v ∈ J ∧ c.one = u + v",
	}, func(a *Argument, c comm_ring.CommRingFact[on.C], I, J *Expr[Set[A]], h Fact) {
		a.Show(
			"one lies in the span of the union, which is the set of element sums",
			BySets(comm_ring.OneIn.Read(c), h, ring_ideal.SpanUnionIdeals.Read(c).At(I, J)))
	}),
})}

// ComaximalIntersectionIsProduct — comaximal ideals meet in their product:
// write one as an element sum and multiply it by an element of the intersection.
var ComaximalIntersectionIsProduct = comaximalIntersectionIsProductThm{family.Add(registry.ProofEntry{
	Name: "ComaximalIntersectionIsProduct",
	Key:  "prop_6c9c1651e61c0395",
	Build: family.Theorem(Statement{
		Binders: "∀c:comm_ring_on(A). ∀I J:set(A).",
		Hypotheses: []string{
			"ring_ideal(c, I)",
			"ring_ideal(c, J)",
			"ideal_span(c, I ∪ J) = c.carrier",
		},
		Conclusion: "I ∩ J = ideal_mul(c, I, J)",
	}, func(a *Argument, c comm_ring.CommRingFact[on.C], I, J *Expr[Set[A]], h Fact) {
		parts := a.Conjuncts(
			h,
			"I is an ideal",
			"J is an ideal",
			"the union generates the ring")
		idealI, idealJ, comaximal := parts[0], parts[1], parts[2]
		ops := a.TermAs[RingOps[A]]("c")
		u, v, decomposition := a.Obtain2As[A, A](
			"decompose one into a member of each ideal",
			"∃u v:A. u ∈ I ∧ v ∈ J ∧ c.one = u + v",
			By(idealI, idealJ, comaximal, ComaximalDecomposition.Read(c).At(I, J)))
		pieces := a.Conjuncts(
			decomposition,
			"u belongs to I",
			"v belongs to J",
			"one is u plus v")
		inCarrier := a.Have(
			"both ideals lie in the carrier",
			"I ⊆ c.carrier ∧ J ⊆ c.carrier",
			By(idealI, idealJ, ring_ideal.IdealSubset))
		productIdeal := a.Have(
			"the product is an ideal",
			"ring_ideal(c, ideal_mul(c, I, J))",
			By(inCarrier, ring_ideal.IdealMulIdeal.Read(c).At(I, J)))
		productInside := a.Have(
			"product generators are absorbed by each factor",
			"ideal_mul(c, I, J) ⊆ I ∩ J",
			By(idealI, idealJ, ring_ideal.IdealMulSubsetInter.Read(c).At(I, J)))
		intersectionInside := a.Have(
			"an intersection element is a sum of two product generators",
			"∀z:A. z ∈ I ∧ z ∈ J ⇒ z ∈ ideal_mul(c, I, J)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				both := b.Assume()
				carriers := b.Have(
					"the decomposition and the intersection element lie in the ring",
					"u ∈ c.carrier ∧ v ∈ c.carrier ∧ z ∈ c.carrier",
					BySets(both, inCarrier, decomposition))
				carrierParts := b.Conjuncts(
					carriers,
					"u belongs to the ring",
					"v belongs to the ring",
					"z belongs to the ring")
				um := b.MemberOf[on.C](u, carrierParts[0])
				vm := b.MemberOf[on.C](v, carrierParts[1])
				zm := b.MemberOf[on.C](z, carrierParts[2])
				expansion := b.Have(
					"multiply the decomposition of one by z",
					"z = u * z + z * v",
					ByArith(c, um, vm, zm, Scaled(z, pieces[2])))
				b.Show(
					"the product ideal holds both generators and their sum",
					By(
						Normalized,
						expansion,
						productIdeal,
						both,
						decomposition,
						ring_ideal.IdealMulHolds.At(ops, I, J, u, z),
						ring_ideal.IdealMulHolds.At(ops, I, J, z, v),
						ring_ideal.IdealAdd.At(
							ops, b.TermAs[Set[A]]("ideal_mul(c, I, J)"), b.TermAs[A]("u * z"), b.TermAs[A]("z * v"))))
			}))
		a.Show(
			"the two inclusions identify the ideals",
			BySets(intersectionInside, productInside))
	}),
})}

// ChineseRemainder — the Chinese remainder theorem: finitely many pairwise
// comaximal ideals of a commutative ring take any residues at once. By
// induction on the index set. An ideal I(k) comaximal with each of finitely
// many others has a separator, an element t ≡ 1 modulo I(k) lying in all
// of them: multiply the separator for all but one by the part v of one in
// the last, one = u + v. Then a solution z for the other indices moves to
// z + (c(k) − z)·t, which is still right modulo every I(i), t lying there,
// and differs from c(k) by (c(k) − z)·(t − 1) ∈ I(k).
var ChineseRemainder = chineseRemainderThm{family.Add(registry.ProofEntry{
	Name: "ChineseRemainder",
	Key:  "prop_79890e0b186877ab",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀I:(B → set(A)). ∀c:(B → A).",
		Hypotheses: []string{
			"finite(S)",
			"∀i:B. i ∈ S ⇒ ring_ideal(R, I(i))",
			"∀i j:B. i ∈ S ∧ j ∈ S ∧ i ≠ j ⇒ ideal_span(R, I(i) ∪ I(j)) = R.carrier",
			"∀i:B. i ∈ S ⇒ c(i) ∈ R.carrier",
		},
		Conclusion: "∃x:A. x ∈ R.carrier ∧ (∀i:B. i ∈ S ⇒ x - c(i) ∈ I(i))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		separator := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀I:(B → set(A)). ∀k:B.",
			Hypotheses: []string{
				"finite(S)",
				"ring_ideal(R, I(k))",
				"∀j:B. j ∈ S ⇒ ring_ideal(R, I(j)) ∧ ideal_span(R, I(k) ∪ I(j)) = R.carrier",
			},
			Conclusion: "∃t:A. t ∈ R.carrier ∧ t - R.one ∈ I(k) ∧ (∀j:B. j ∈ S ⇒ t ∈ I(j))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[B]],
			I *Arrow[B, Set[A]],
			k *Expr[B],
			finite, idealK, comaximal Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			a.Show(
				"by induction on S, the comaximality carried along",
				ByInduction(finite_set.FiniteInductFresh, finite, Generalizing(comaximal),
					Case(
						"with no other ideal one separates, one − one being zero",
						Derive(func(b *Argument) {
							b.Assume() // no index lies in ∅
							b.Take(b.TermAs[A]("R.one"))
							b.Show(
								"one lies in R, and one − one = zero lies in the ideal I(k)",
								BySets(
									comm_ring.OneIn.Read(R),
									ring_ideal.IdealZero.At(ops, I.Apply(k)),
									idealK,
									b.Have(
										"one minus one is zero",
										"R.one - R.one = R.zero",
										ByArith(R, comm_ring.OneIn.Read(R)))))
						})),
					Case(
						"one more ideal I(m): the separator t for s times the part v of one in I(m)",
						Derive(func(b *Argument) {
							m := b.FixAs[B]("m")
							b.FixAs[Set[B]]("s")
							induction := b.Conjuncts(
								b.Assume(),
								"the separator exists for s once its ideals are comaximal with I(k)",
								"m does not lie in s",
								"s is finite")
							given := b.Assume() // the ideals indexed by insert(m, s) are comaximal with I(k)
							t, tSeparates := b.ObtainAs[A](
								"so some t separates I(k) from the ideals indexed by s",
								"∃t:A. t ∈ R.carrier ∧ t - R.one ∈ I(k) ∧ (∀j:B. j ∈ s ⇒ t ∈ I(j))",
								By(
									induction[0],
									b.Have(
										"the ideals indexed by s are comaximal with I(k)",
										"∀j:B. j ∈ s ⇒ ring_ideal(R, I(j)) ∧ ideal_span(R, I(k) ∪ I(j)) = R.carrier",
										BySets(given))))
							tParts := b.Conjuncts(
								tSeparates,
								"t lies in R",
								"t − one lies in I(k)",
								"t lies in each I(j), j ∈ s")
							newIdeal := b.Conjuncts(
								b.Have(
									"I(m) is an ideal comaximal with I(k)",
									"ring_ideal(R, I(m)) ∧ ideal_span(R, I(k) ∪ I(m)) = R.carrier",
									BySets(given)),
								"I(m) is an ideal",
								"I(m) is comaximal with I(k)")
							u, v, decomposition := b.Obtain2As[A, A](
								"write one as u + v with u in I(k) and v in I(m)",
								"∃u v:A. u ∈ I(k) ∧ v ∈ I(m) ∧ R.one = u + v",
								By(idealK, newIdeal[0], newIdeal[1], ComaximalDecomposition.Read(R).At(I.Apply(k), I.Apply(m))))
							pieces := b.Conjuncts(
								decomposition,
								"u lies in I(k)",
								"v lies in I(m)",
								"one is u + v")
							carriers := b.Conjuncts(
								b.Have(
									"u and v lie in R",
									"u ∈ R.carrier ∧ v ∈ R.carrier",
									BySets(
										pieces[0],
										pieces[1],
										ring_ideal.IdealSubset.At(ops, I.Apply(k)),
										ring_ideal.IdealSubset.At(ops, I.Apply(m)),
										idealK,
										newIdeal[0])),
								"u lies in R",
								"v lies in R")
							um := b.MemberOf[on.R](u, carriers[0])
							vm := b.MemberOf[on.R](v, carriers[1])
							tm := b.MemberOf[on.R](t, tParts[0])
							tMinusOne := b.TermAs[A]("t - R.one")
							inK := b.Have(
								"v·t − one = v·(t − one) − u lies in I(k)",
								"v * t - R.one ∈ I(k)",
								By(
									idealK,
									vm,
									tParts[1],
									pieces[0],
									b.Have(
										"v·t − one is v·(t − one) − u",
										"v * t - R.one = v * (t - R.one) + -u",
										ByArith(R, um, vm, tm, pieces[2])),
									ring_ideal.IdealMul.At(ops, I.Apply(k), v, tMinusOne),
									ring_ideal.IdealSub.Read(R).At(I.Apply(k), b.TermAs[A]("v * (t - R.one)"), u)))
							inAll := b.Have(
								"v·t lies in I(m) through v and in each I(j), j ∈ s, through t",
								"∀j:B. j ∈ insert(m, s) ⇒ v * t ∈ I(j)",
								Derive(func(c *Argument) {
									j := c.FixAs[B]("j")
									member := c.Assume()
									c.Show(
										"the ideal I(j) holds v at j = m and t at j ∈ s, and absorbs the other factor",
										BySets(
											given,
											member,
											tParts[2],
											pieces[1],
											ring_ideal.IdealMul.At(ops, I.Apply(j), v, t),
											ring_ideal.IdealMul.At(ops, I.Apply(j), t, v),
											comm_ring.MulCommOn.Read(R).At(vm, tm)))
								}))
							b.Take(b.TermAs[A]("v * t"))
							b.Show(
								"v·t lies in R, separates I(k), and lies in every ideal indexed by insert(m, s)",
								By(comm_ring.MulIn.Read(R).At(vm, tm), inK, inAll))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[Set[B]],
			I *Arrow[B, Set[A]],
			c *Arrow[B, A],
			finite, ideals, comaximal, residues Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			a.Show(
				"by induction on S, the hypotheses carried along",
				ByInduction(finite_set.FiniteInductFresh, finite, Generalizing(ideals, comaximal, residues),
					Case(
						"with no index, zero satisfies every congruence",
						Derive(func(b *Argument) {
							b.Assume() // no index lies in ∅
							b.Take(b.TermAs[A]("R.zero"))
							b.Show(
								"zero lies in R, and ∅ asks nothing",
								BySets(comm_ring.ZeroIn.Read(R)))
						})),
					Case(
						"one more index k: a solution z for s, moved by a separator of I(k) from the ideals of s",
						Derive(func(b *Argument) {
							k := b.FixAs[B]("k")
							s := b.FixAs[Set[B]]("s")
							induction := b.Conjuncts(
								b.Assume(),
								"the theorem holds for s",
								"k does not lie in s",
								"s is finite")
							given := b.Conjuncts(
								b.Assume(),
								"each I(i), i ∈ insert(k, s), is an ideal",
								"the ideals I(i), i ∈ insert(k, s), are pairwise comaximal",
								"each c(i), i ∈ insert(k, s), lies in R")
							z, zSolves := b.ObtainAs[A](
								"by the induction hypothesis some z solves the congruences indexed by s",
								"∃z:A. z ∈ R.carrier ∧ (∀i:B. i ∈ s ⇒ z - c(i) ∈ I(i))",
								BySets(induction[0], given[0], given[1], given[2]))
							zParts := b.Conjuncts(
								zSolves,
								"z lies in R",
								"z − c(i) lies in I(i) for i ∈ s")
							rest := b.Conjuncts(
								b.Have(
									"I(k) is an ideal comaximal with each ideal indexed by s, k not lying in s",
									"ring_ideal(R, I(k)) ∧ "+
										"(∀j:B. j ∈ s ⇒ ring_ideal(R, I(j)) ∧ ideal_span(R, I(k) ∪ I(j)) = R.carrier)",
									BySets(given[0], given[1], induction[1])),
								"I(k) is an ideal",
								"comaximal with each ideal indexed by s")
							t, tSeparates := b.ObtainAs[A](
								"some t ≡ 1 modulo I(k) lies in every ideal indexed by s",
								"∃t:A. t ∈ R.carrier ∧ t - R.one ∈ I(k) ∧ (∀j:B. j ∈ s ⇒ t ∈ I(j))",
								By(R, induction[2], rest[0], rest[1], At(separator, ops, s, I, k)))
							tParts := b.Conjuncts(
								tSeparates,
								"t lies in R",
								"t − one lies in I(k)",
								"t lies in each I(j), j ∈ s")
							ck := b.Have(
								"c(k) lies in R",
								"c(k) ∈ R.carrier",
								BySets(given[2]))
							zm := b.MemberOf[on.R](z, zParts[0])
							tm := b.MemberOf[on.R](t, tParts[0])
							ckm := b.MemberOf[on.R](c.Apply(k), ck)
							gapm := comm_ring.SubIn.Read(R).At(ckm, zm)
							gap := b.TermAs[A]("c(k) - z")
							b.Take(b.TermAs[A]("z + (c(k) - z) * t"))
							b.Show(
								"z + (c(k) − z)·t lies in R and solves every congruence of insert(k, s)",
								By(
									comm_ring.AddIn.Read(R).At(zm, comm_ring.MulIn.Read(R).At(gapm, tm)),
									b.Have(
										"each congruence of insert(k, s) holds",
										"∀i:B. i ∈ insert(k, s) ⇒ z + (c(k) - z) * t - c(i) ∈ I(i)",
										Derive(func(d *Argument) {
											i := d.FixAs[B]("i")
											member := d.Assume()
											d.Cases(d.TermAs[Bool]("i = k"))
											d.When(
												"at k the difference is (c(k) − z)·(t − one), and t − one lies in I(k)",
												func(e *Argument, atK Fact) {
													e.Do(atK.Rw())
													e.Show(
														"(c(k) − z)·(t − one) lies in I(k)",
														By(
															e.Have(
																"z + (c(k) − z)·t − c(k) is (c(k) − z)·(t − one)",
																"z + (c(k) - z) * t - c(k) = (c(k) - z) * (t - R.one)",
																ByArith(R, zm, tm, ckm)),
															gapm,
															tParts[1],
															rest[0],
															ring_ideal.IdealMul.At(ops, I.Apply(k), gap, e.TermAs[A]("t - R.one"))))
												})
											d.Otherwise(
												"at i ∈ s the difference is (z − c(i)) + (c(k) − z)·t, both in I(i)",
												func(e *Argument, notK Fact) {
													old := e.Conjuncts(
														e.Have(
															"i lies in s, I(i) is an ideal and c(i) lies in R",
															"i ∈ s ∧ ring_ideal(R, I(i)) ∧ c(i) ∈ R.carrier",
															BySets(notK, member, given[0], given[2])),
														"i lies in s",
														"I(i) is an ideal",
														"c(i) lies in R")
													cim := e.MemberOf[on.R](c.Apply(i), old[2])
													e.Show(
														"(z − c(i)) + (c(k) − z)·t lies in I(i)",
														By(
															e.Have(
																"z + (c(k) − z)·t − c(i) is (z − c(i)) + (c(k) − z)·t",
																"z + (c(k) - z) * t - c(i) = z - c(i) + (c(k) - z) * t",
																ByArith(R, zm, tm, ckm, cim)),
															gapm,
															old[0],
															old[1],
															zParts[1],
															tParts[2],
															ring_ideal.IdealMul.At(ops, I.Apply(i), gap, t),
															ring_ideal.IdealAdd.At(
																ops,
																I.Apply(i),
																e.TermAs[A]("z - c(i)"),
																e.TermAs[A]("(c(k) - z) * t"))))
												})
										}))))
						}))))
		})
	}),
})}
