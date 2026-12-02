// type_difference.go — CM types, their differences, the characters they separate, and Lemma C.

package group_cm_type

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// involutionInverse — an element c of a group with c·c = 1 is its own
// inverse, and translating by c twice is the identity: c·(c·t) = (c·c)·t = t.
var involutionInverse = involutionInverseThm{family.Add(registry.ProofEntry{
	Name: "involutionInverse",
	Key:  "prop_eaf4f673d66c8ee7",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A.",
		Hypotheses: []string{
			"group_on(G)",
			"c ∈ G.carrier",
			"c * c = G.one",
		},
		Conclusion: "G.inv(c) = c ∧ (∀t:A. t ∈ G.carrier ⇒ c * (c * t) = t)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			grp group.GroupFact[on.G],
			cIn, square Fact,
		) {
			cm := a.MemberOf[on.G](c, cIn)
			a.Do(SplitConj(
				Case(
					"c is its own inverse, c·c being 1",
					By(square, group.InvUniqueOn.Read(grp).At(cm, cm))),
				Case(
					"c undoes itself: c·(c·t) = (c·c)·t = 1·t = t",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						tm := b.MemberOf[on.G](t, b.Assume())
						b.Show(
							"regroup, then c·c is the identity",
							By(
								Normalized,
								group.AssocOn.Read(grp).At(cm, cm, tm),
								square,
								group.LeftIdentityOn.Read(grp).At(tm)))
					}))))
		}),
})}

// groupCmTypeExists — an element c ≠ 1 with c·c = 1 has a CM type: the pairs
// {t, c·t} partition the group, and the set of the points a choice function
// picks from their pairs holds exactly one point of each.
var groupCmTypeExists = groupCmTypeExistsThm{family.Add(registry.ProofEntry{
	Name: "groupCmTypeExists",
	Key:  "prop_3f5b683d3c299867",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A.",
		Hypotheses: []string{
			"group_on(G)",
			"c ∈ G.carrier",
			"c ≠ G.one",
			"c * c = G.one",
		},
		Conclusion: "∃S:set(A). group_cm_type(G, c, S)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			grp group.GroupFact[on.G],
			cIn, nontrivial, square Fact,
		) {
			cm := a.MemberOf[on.G](c, cIn)
			one := a.MemberOf[on.G](a.TermAs[A]("G.one"), group.OneIn.Read(grp))
			involution := a.Conjuncts(
				GroupPremises(grp, cIn, square, involutionInverse.At(G, c)),
				"c is its own inverse",
				"c·(c·t) = t")[1]
			moves := a.Have(
				"c moves every point: c·t = t = 1·t would cancel t to c = 1",
				"∀t:A. t ∈ G.carrier ⇒ c * t ≠ t",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tm := b.MemberOf[on.G](t, b.Assume())
					b.Show(
						"cancel t on the right",
						By(
							Normalized,
							nontrivial,
							group.RightCancelOn.Read(grp).At(tm, cm, one),
							group.LeftIdentityOn.Read(grp).At(tm)))
				}))
			_, pDef := a.LetAs[Fun[A, A]]("p", "λt:A. εs:A. s ∈ {t, c * t}")
			picks := a.Have(
				"p(t) is a point of the pair {t, c·t}",
				"∀t:A. p(t) ∈ {t, c * t}",
				Derive(func(b *Argument) {
					b.FixAs[A]("t")
					_, chosen := b.ObtainChosen(
						"the pair holds t, so the point chosen in it lies in it",
						"∃s:A. s ∈ {t, c * t}",
						set_basic.InInsert)
					b.Show(
						"p(t) is the point chosen in the pair",
						pDef.Rw(),
						By(chosen))
				}))
			same := a.Have(
				"the pair of c·t is the pair of t, so p picks one point from both",
				"∀t:A. t ∈ G.carrier ⇒ p(c * t) = p(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tIn := b.Assume()
					pair := b.Have(
						"{c·t, c·(c·t)} is {c·t, t}, the pair of t in the other order",
						"{c * t, c * (c * t)} = {t, c * t}",
						By(
							involution.At(t),
							tIn,
							set_algebra.InsertComm.At(b.TermAs[Set[A]]("∅"), b.TermAs[A]("c * t"), t)))
					b.Show(
						"p reads its point off the pair",
						pDef.Rw(),
						By(pair))
				}))
			a.Take(a.TermAs[Set[A]]("{t:A | t ∈ G.carrier ∧ p(t) = t}"))
			a.Show(
				"the points p picks hold exactly one of t and c·t, since c·t ≠ t",
				Unfold(GroupCmTypeDef),
				BySets(group.MulIn.Read(grp), picks, moves, same, cIn))
		}),
})}

// oddSignFunctionTypeDifference — on a group with an element c of order two,
// a real function with values in {0, 1, −1} that changes sign under
// translation by c is 1_S − 1_S′ for two CM types S and S′: S takes from each
// pair {t, c·t} the point where the function is 1, S′ the point where it is
// −1, and both take a fixed CM type's point on a pair where it vanishes.
var oddSignFunctionTypeDifference = oddSignFunctionTypeDifferenceThm{family.Add(registry.ProofEntry{
	Name: "oddSignFunctionTypeDifference",
	Key:  "prop_bc6ad8748ef61875",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀x:(A → real).",
		Hypotheses: []string{
			"group_on(G)",
			"c ∈ G.carrier",
			"c ≠ G.one",
			"c * c = G.one",
			"∀t:A. t ∈ G.carrier ⇒ x(t) = &0 ∨ x(t) = &1 ∨ x(t) = -&1",
			"∀t:A. t ∈ G.carrier ⇒ x(c * t) = -x(t)",
		},
		Conclusion: "∃S S':set(A). " +
			"    group_cm_type(G, c, S) ∧ " +
			"    group_cm_type(G, c, S') ∧ " +
			"    (∀t:A. t ∈ G.carrier ⇒ x(t) = COND(t ∈ S, &1, &0) - COND(t ∈ S', &1, &0))",
	},
		func(
			a *Argument, G *Expr[GroupOps[A]], c *Expr[A], x *Arrow[A, Real],
			grp group.GroupFact[on.G], cIn, nontrivial, square, values, odd Fact,
		) {
			cm := a.MemberOf[on.G](c, cIn)
			_, cmType := a.UnpackAs[Set[A]](
				GroupPremises(grp, cIn, nontrivial, square, groupCmTypeExists.At(G, c)),
				"S₀")
			oneOfEach := a.Conjuncts(
				a.Unfolded(cmType, GroupCmTypeDef),
				"S₀ lies in G",
				"S₀ holds exactly one of t and c·t")[1]
			S, sDef := a.LetAs[Set[A]]("S", "{t:A | t ∈ G.carrier ∧ (x(t) = &1 ∨ x(t) = &0 ∧ t ∈ S₀)}")
			SPrime, sPrimeDef := a.LetAs[Set[A]](
				"S'", "{t:A | t ∈ G.carrier ∧ (x(t) = -&1 ∨ x(t) = &0 ∧ t ∈ S₀)}")
			inS := a.Have(
				"S holds the points where x is 1, and the points of S₀ where x vanishes",
				"∀u:A. u ∈ S ⇔ u ∈ G.carrier ∧ (x(u) = &1 ∨ x(u) = &0 ∧ u ∈ S₀)",
				BySets(sDef))
			inSPrime := a.Have(
				"S′ holds the points where x is −1, and the points of S₀ where x vanishes",
				"∀u:A. u ∈ S' ⇔ u ∈ G.carrier ∧ (x(u) = -&1 ∨ x(u) = &0 ∧ u ∈ S₀)",
				BySets(sPrimeDef))
			perPoint := a.Have(
				"on each pair {t, c·t}, S and S′ hold one point each, and 1_S − 1_S′ is x",
				Statement{
					Binders:    "∀t:A.",
					Hypotheses: []string{"t ∈ G.carrier"},
					Conclusion: "(t ∈ S ⇔ c * t ∉ S) ∧ " +
						"(t ∈ S' ⇔ c * t ∉ S') ∧ " +
						"x(t) = COND(t ∈ S, &1, &0) - COND(t ∈ S', &1, &0)",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tm := b.MemberOf[on.G](t, b.Assume())
					ctm := group.MulIn.Read(grp).At(cm, tm)
					tInS, ctInS := inS.At(t), inS.At(ctm)
					tInSPrime, ctInSPrime := inSPrime.At(t), inSPrime.At(ctm)
					flip := odd.At(t)
					b.Do(GroupPremises(tm, values.At(t)).SplitDisj(
						LeftHolds(
							"x(t) is 0 or 1",
							Given(func(d *Argument, zeroOrOne Fact) {
								d.Do(zeroOrOne.SplitDisj(
									LeftHolds(
										"x vanishes at t and at c·t: S and S′ both take S₀'s point of the pair",
										Given(func(e *Argument, zero Fact) {
											e.Cases(e.Term("t ∈ S₀"))
											e.When(
												"S₀'s point is t: t lies in S and S′, c·t in neither",
												func(f *Argument, inS0 Fact) {
													f.Show(
														"both indicators are 1 at t",
														ByArith(tInS, ctInS, tInSPrime, ctInSPrime, oneOfEach.At(t), flip, zero, inS0, tm, ctm))
												})
											e.Otherwise(
												"S₀'s point is c·t: it lies in S and S′, t in neither",
												func(f *Argument, outS0 Fact) {
													f.Show(
														"both indicators are 0 at t",
														ByArith(tInS, ctInS, tInSPrime, ctInSPrime, oneOfEach.At(t), flip, zero, outS0, tm, ctm))
												})
										})),
									RightHolds(
										"x(t) = 1 and x(c·t) = −1: t lies in S alone, c·t in S′ alone",
										Given(func(e *Argument, plusOne Fact) {
											e.Show(
												"the indicators at t are 1 and 0",
												ByArith(tInS, ctInS, tInSPrime, ctInSPrime, flip, plusOne, tm, ctm))
										}))))
							})),
						RightHolds(
							"x(t) = −1 and x(c·t) = 1: t lies in S′ alone, c·t in S alone",
							Given(func(d *Argument, minusOne Fact) {
								d.Show(
									"the indicators at t are 0 and 1",
									ByArith(tInS, ctInS, tInSPrime, ctInSPrime, flip, minusOne, tm, ctm))
							}))))
				}))
			a.Take(S)
			a.Take(SPrime)
			a.Show(
				"S and S′ are CM types, and 1_S − 1_S′ is x on G",
				Unfold(GroupCmTypeDef),
				BySets(inS, inSPrime, perPoint))
		}),
})}

// kernelSeparation — for homomorphisms χ and ψ of a finite group into the
// nonzero complex numbers with χ(c) = −1 and ψ trivial on the kernel of χ: ψ
// has exactly the kernel of χ if and only if ψ(c) ≠ 1 and ψ(w) ≠ 1 for each
// odd prime q at which χ takes a value of order q, w the chosen element with
// χ(w) of order q. One way, χ ≠ 1 at c and at each chosen w. The other way, ψ
// is χʲ for some j > 0; ψ(c) = (−1)ʲ ≠ 1 makes j odd, and ψ(w) = χ(w)ʲ ≠ 1
// makes each such q prime to j. An element t with ψ(t) = 1 and χ(t) ≠ 1 would
// have a power tᵏ with χ(tᵏ) of order p for some prime p dividing j; p = 2
// contradicts j odd, and an odd p is one of the primes q, to which j is prime.
var kernelSeparation = kernelSeparationThm{family.Add(registry.ProofEntry{
	Name: "kernelSeparation",
	Key:  "prop_77a71de34801ea86",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀χ ψ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"group_homomorphism(G, field_units(complex_field_ops), ψ)",
			"χ(c) = -&1",
			"∀t:A. t ∈ G.carrier ∧ χ(t) = &1 ⇒ ψ(t) = &1",
		},
		Conclusion: "(∀t:A. t ∈ G.carrier ∧ ψ(t) = &1 ⇒ χ(t) = &1) ⇔ " +
			"ψ(c) ≠ &1 ∧ " +
			"(∀q:num. " +
			"    nat_prime(q) ∧ q ≠ 2 ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1) ⇒ " +
			"    ψ(«orderWitness»(q)) ≠ &1)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			c *Expr[A],
			χ, ψ *Arrow[A, complex_field.Complex],
			finite, cIn, homχ, homψ, sign, kernel Fact,
		) {
			units := a.TermAs[GroupOps[complex_field.Complex]]("field_units(complex_field_ops)")
			complexPowers := comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)
			one := a.TermAs[Real]("&1")
			square := a.Have(
				"χ(c) = −1 is a square root of 1 other than 1",
				"χ(c) ≠ &1 ∧ χ(c) ^ 2 = &1",
				sign.Rw(),
				ByArith(
					complex_field.OfRealNeg.At(one),
					complex_field.OfRealInjective.At(a.TermAs[Real]("-&1"), one),
					comm_monoid.PowTwo.Read(complex_field.MulMonoid).At(a.TermAs[complex_field.Complex]("-&1"))))
			a.Iff()
			a.Forward(
				"ψ has the kernel of χ, so ψ ≠ 1 wherever χ ≠ 1: at c, and at each chosen w",
				func(b *Argument, same Fact) {
					b.Do(SplitConj(
						Case(
							"ψ(c) ≠ 1, as χ(c) ≠ 1",
							By(square, cIn, same.At(c))),
						Case(
							"ψ ≠ 1 at the chosen w with χ(w) of order q, where χ ≠ 1",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("q")
								witnessed := d.Assume()
								w, chosen := d.ObtainChosen(
									"χ takes a value of order q, at the chosen w",
									"∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1",
									witnessed)
								d.Show(
									"ψ(w) = 1 would put w in the kernel of χ",
									By(chosen, same.At(w)))
							}))))
				})
			a.Backward(
				"ψ ≠ 1 at c and at each chosen w: ψ = χʲ, and ψ(t) = 1 forces χ(t) = 1",
				func(b *Argument, separated Fact) {
					separation := b.Conjuncts(
						separated,
						"ψ(c) ≠ 1",
						"ψ ≠ 1 at the chosen w for each odd prime q at which χ takes a value of order q")
					j, power := b.UnpackAs[Nat](
						GroupPremises(
							finite,
							homχ,
							homψ,
							kernel,
							group_character.CharacterKernelPower.At(G, χ, ψ)),
						"j")
					powerParts := b.Conjuncts(
						power,
						"j is positive",
						"ψ is χ to the power j on G")
					positive, powers := powerParts[0], powerParts[1]
					odd := b.Have(
						"j is odd: χ(c) has order 2 and χ(c)ʲ = ψ(c) ≠ 1",
						"¬(2 ∣ j)",
						By(
							separation[0],
							cIn,
							powers.At(c),
							square,
							nat_prime.PrimeTwo,
							set_basic.InUniv.At(χ.Apply(c)),
							roots_of_unity.PowIdentityIffPrimeDivides.Read(complexPowers).AsFact().At(
								χ.Apply(c),
								b.TermAs[Nat]("2"),
								j)))
					notDividing := b.Have(
						"j is prime to each odd prime q at which χ takes a value of order q",
						"∀q:num. nat_prime(q) ∧ q ≠ 2 ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1) ⇒ ¬(q ∣ j)",
						Derive(func(d *Argument) {
							q := d.FixAs[Nat]("q")
							witnessed := d.Assume()
							w, chosen := d.ObtainChosen(
								"χ takes a value of order q, at the chosen w",
								"∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1",
								witnessed)
							χw := χ.Apply(ext.As[A](w))
							d.Show(
								"χ(w) has prime order q and χ(w)ʲ = ψ(w) ≠ 1",
								By(
									witnessed,
									chosen,
									separation[1].At(q),
									powers.At(w),
									set_basic.InUniv.At(χw),
									roots_of_unity.PowIdentityIffPrimeDivides.Read(complexPowers).AsFact().At(χw, q, j)))
						}))
					t := b.FixAs[A]("t")
					trivial := b.Conjuncts(
						b.Assume(),
						"t lies in G",
						"ψ(t) = 1")
					tIn := trivial[0]
					outside := b.SupposeNot()
					p, k, primePower := b.Obtain2As[Nat, Nat](
						"χ(t) ≠ 1 and χ(t)ʲ = ψ(t) = 1, so a power χ(t)ᵏ has prime order p dividing j",
						"∃p k:num. nat_prime(p) ∧ p ∣ j ∧ (χ(t) ^ k) ^ p = &1 ∧ χ(t) ^ k ≠ &1",
						By(
							outside,
							positive,
							tIn,
							trivial[1],
							powers.At(t),
							homχ,
							group_homomorphism.MapIn.At(G, units, χ, t),
							abelian_group.GroupOn.Read(roots_of_unity.FieldUnitsAbelianGroupOn.Read(complex_field.FieldOn)),
							cyclic_group.PrimeOrderPower.At(units, χ.Apply(t), j)))
					orderP := b.Conjuncts(
						primePower,
						"p is prime",
						"p divides j",
						"(χ(t)ᵏ)ᵖ = 1",
						"χ(t)ᵏ ≠ 1")
					b.Cases(b.Term("p = 2"))
					b.When(
						"p = 2 divides j, which is odd",
						func(d *Argument, two Fact) {
							d.Show(
								"2 would divide the odd j",
								By(Normalized, two, odd, orderP[1]))
						})
					b.Otherwise(
						"p is odd, and χ(tᵏ) = χ(t)ᵏ has order p, so p is prime to j",
						func(d *Argument, oddPrime Fact) {
							d.Show(
								"p both divides j and is prime to it",
								By(
									orderP[0],
									oddPrime,
									orderP[1],
									orderP[2],
									orderP[3],
									tIn,
									homχ,
									group.PowIn.Read(group_homomorphism.Source.Read(homχ)).AsFact().At(t, k),
									group_homomorphism.MapPow.At(G, units, χ, t, k),
									notDividing.At(p)))
						})
				})
		}),
})}

// indicatorCoefficient — the coefficient at ψ of a difference of two indicators
// 1_S − 1_S′, summed over a finite s holding S and S′, is ψ summed over S less
// ψ summed over S′: each indicator silences ψ off its set, and ψ silenced off a
// part of s sums over s to its sum over the part.
var indicatorCoefficient = indicatorCoefficientThm{family.Add(registry.ProofEntry{
	Name: "indicatorCoefficient",
	Key:  "prop_29dbb4b2f5f0c3aa",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀ψ:(A → complex). ∀x:(A → real). ∀S S':set(A).",
		Hypotheses: []string{
			"finite(s)",
			"S ⊆ s",
			"S' ⊆ s",
			"∀t:A. t ∈ s ⇒ x(t) = COND(t ∈ S, &1, &0) - COND(t ∈ S', &1, &0)",
		},
		Conclusion: "Σ_{t∈s} &(x(t)) * ψ(t) = Σ_{t∈S} ψ(t) - Σ_{t∈S'} ψ(t)",
	},
		func(
			arg *Argument,
			s *Expr[Set[A]],
			ψ *Arrow[A, Complex],
			x *Arrow[A, Real],
			S, SPrime *Expr[Set[A]],
			finite, inS, inSPrime, indicators Fact,
		) {
			complexAdd := arg.TermAs[Op[Complex]]("complex_add")
			restricted := arg.Have(
				"a sum over a part T of s is the sum over s of ψ silenced off T",
				"∀T:set(A). T ⊆ s ⇒ Σ_{t∈T} ψ(t) = Σ_{t∈s} COND(t ∈ T, ψ(t), &0)",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("T")
					inside := b.Assume()
					part := b.Have(
						"the points of s in T are T",
						"{t:A | t ∈ s ∧ t ∈ T} = T",
						BySets(inside))
					b.Show(
						"restrict the sum over s to T",
						By(
							part,
							comm_ring.MonoidalAdd.Read(complex_field.CommRing),
							comm_ring.NeutralAdd.Read(complex_field.CommRing),
							monoidal.Restrict.At(complexAdd, s, b.TermAs[Fun[A, Bool]]("λt:A. t ∈ T"), ψ)))
				}))
			scale := arg.Have(
				"&[b]·z is z where b holds and 0 where it fails",
				"∀b:bool. ∀z:complex. &(COND(b, &1, &0)) * z = COND(b, z, &0)",
				Derive(func(d *Argument) {
					holds := d.FixAs[Bool]("b")
					d.FixAs[Complex]("z")
					d.Cases(holds)
					d.When(
						"b holds",
						func(e *Argument, yes Fact) {
							e.Show(
								"the indicator is 1",
								ByArith(yes))
						})
					d.Otherwise(
						"b fails",
						func(e *Argument, no Fact) {
							e.Show(
								"the indicator is 0",
								ByArith(no))
						})
				}))
			termwise := arg.Have(
				"at each point of s the summand &x(t)·ψ(t) is ψ(t) on S less ψ(t) on S′",
				"∀t:A. t ∈ s ⇒ &(x(t)) * ψ(t) + COND(t ∈ S', ψ(t), &0) = COND(t ∈ S, ψ(t), &0)",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					tIn := b.Assume()
					b.Show(
						"x(t) is the difference of the indicators, which the embedding of ℝ keeps",
						ByArith(
							tIn,
							indicators.At(t),
							scale.At(b.TermAs[Bool]("t ∈ S"), ψ.Apply(t)),
							scale.At(b.TermAs[Bool]("t ∈ S'"), ψ.Apply(t)),
							Scaled(
								ψ.Apply(t),
								complex_field.OfRealSub.At(
									b.TermAs[Real]("COND(t ∈ S, &1, &0)"),
									b.TermAs[Real]("COND(t ∈ S', &1, &0)")))))
				}))
			split := arg.Have(
				"so the sum of &x·ψ over s, plus ψ summed on S′, is ψ summed on S",
				"Σ_{t∈s} &(x(t)) * ψ(t) + Σ_{t∈s} COND(t ∈ S', ψ(t), &0) = Σ_{t∈s} COND(t ∈ S, ψ(t), &0)",
				By(
					finite,
					termwise,
					comm_ring.MonoidalAdd.Read(complex_field.CommRing),
					monoidal.Pointwise.At(
						complexAdd,
						arg.TermAs[Fun[A, Complex]]("λt:A. &(x(t)) * ψ(t)"),
						arg.TermAs[Fun[A, Complex]]("λt:A. COND(t ∈ S', ψ(t), &0)"),
						s),
					monoidal.Congruence.At(
						complexAdd,
						s,
						arg.TermAs[Fun[A, Complex]]("λt:A. &(x(t)) * ψ(t) + COND(t ∈ S', ψ(t), &0)"),
						arg.TermAs[Fun[A, Complex]]("λt:A. COND(t ∈ S, ψ(t), &0)"))))
			arg.Show(
				"read the two sums over s back on S and on S′",
				ByArith(split, inSPrime, inS, restricted.At(S), restricted.At(SPrime)))
		}),
})}

// GroupCmTypeKernelDifference — Lemma C: for a character χ of a finite
// abelian group with χ(c) = −1, where c·c = 1, there are two CM types S and
// S′ whose difference has a nonzero Fourier coefficient at a character ψ
// exactly when ψ has the kernel of χ. The ladder's function at k = |G| changes
// sign under c and takes the values 0 and ±1, so it is 1_S − 1_S′; its
// coefficient at ψ is (1 − ψ(c))·Π_q (1 − ψ(w_q))·Σ_{ker χ} ψ, the product
// over every odd prime q at which χ takes a value of order q, w_q the chosen
// element with χ(w_q) of order q, each such q dividing |G|. Where ψ is not 1
// on ker χ the kernel sum vanishes and ψ has another kernel; where it is, the
// coefficient is nonzero exactly when ψ(c) ≠ 1 and every ψ(w_q) ≠ 1,
// kernelSeparation's condition for ψ to have the kernel of χ.
var GroupCmTypeKernelDifference = groupCmTypeKernelDifferenceThm{family.Add(registry.ProofEntry{
	Name: "GroupCmTypeKernelDifference",
	Key:  "prop_b8120d065de3b3a2",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀c:A. ∀χ:(A → complex).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"c ∈ G.carrier",
			"c * c = G.one",
			"group_character(G, χ)",
			"χ(c) = -&1",
		},
		Conclusion: "∃S S':set(A). " +
			"    group_cm_type(G, c, S) ∧ " +
			"    group_cm_type(G, c, S') ∧ " +
			"    (∀ψ:(A → complex). " +
			"        group_character(G, ψ) ⇒ " +
			"        (Σ_{t∈S} ψ(t) ≠ Σ_{t∈S'} ψ(t) ⇔ (∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1))))",
		Abbrev: Abbrev{
			{Name: "primeOrders", Text: "{q:num | " +
				"    nat_prime(q) ∧ q ≠ 2 ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1)}"},
			{Name: "orderProduct", Text: "λψ:(A → complex). " +
				"    product(«oddPrimes»(card(G.carrier)), λq:num. &1 - ψ(«orderWitness»(q)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A product of factors 1 − z(i) over a finite set vanishes exactly
			// when some z(i) is 1: ℂ has no zero divisors.
			oneMinusProduct := ctx.Lemma(Statement{
				Binders:    "∀s:set(A). ∀z:(A → complex).",
				Hypotheses: []string{"finite(s)"},
				Conclusion: "product(s, λi:A. &1 - z(i)) ≠ &0 ⇔ (∀i:A. i ∈ s ⇒ z(i) ≠ &1)",
			},
				func(arg *Argument, s *Expr[Set[A]], z *Arrow[A, Complex], finite Fact) {
					mul := arg.TermAs[Op[Complex]]("complex_mul")
					one := arg.TermAs[Complex]("complex_of_real(&1)")
					factor := arg.TermAs[Fun[A, Complex]]("λi:A. &1 - z(i)")
					arg.Iff()
					arg.Forward(
						"a factor 1 − z(i) = 0 would make the product 0",
						func(b *Argument, nonzero Fact) {
							i := b.FixAs[A]("i")
							iIn := b.Assume()
							opened := b.Unfolded(nonzero, complex_field.ComplexProductDef)
							atI := b.Have(
								"the product is 1 − z(i) times the product over the rest of s, so 1 − z(i) ≠ 0",
								"&1 - z(i) ≠ &0",
								By(
									finite,
									opened,
									iIn,
									complex_field.MulMonoid,
									comm_monoid.Monoidal.At(mul, one),
									monoidal.Delete.At(mul, s, factor, i),
									comm_ring.MulLeftZero.Read(complex_field.CommRing)))
							b.Show(
								"so z(i) ≠ 1",
								ByArith(atI))
						})
					arg.Backward(
						"no factor vanishes, and a product of nonzero complex numbers is nonzero",
						func(b *Argument, avoided Fact) {
							factors := b.Have(
								"each factor 1 − z(i) is nonzero",
								"∀i:A. i ∈ s ⇒ &1 - z(i) ≠ &0",
								Derive(func(c *Argument) {
									i := c.FixAs[A]("i")
									iIn := c.Assume()
									c.Show(
										"z(i) ≠ 1",
										ByArith(iIn, avoided.At(i)))
								}))
							neutral := b.Have(
								"the empty product 1 is nonzero",
								"neutral_elem(complex_mul) ≠ &0",
								ByArith(complex_field.MulMonoid, comm_monoid.Neutral.At(mul, one)))
							closed := b.Have(
								"a product of two nonzero complex numbers is nonzero",
								"∀x y:complex. x ≠ &0 ∧ y ≠ &0 ⇒ x * y ≠ &0",
								ByArith())
							b.Show(
								"the nonzero numbers are closed under products",
								Simp(Fwd(complex_field.ComplexProductDef)),
								By(
									neutral,
									factors,
									closed,
									complex_field.MulMonoid,
									comm_monoid.Monoidal.At(mul, one),
									Where(monoidal.Closed, "P", b.TermAs[Fun[Complex, Bool]]("λw:complex. w ≠ &0"))))
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					G *Expr[GroupOps[A]],
					c *Expr[A],
					χ *Arrow[A, Complex],
					abelian abelian_group.AbelianGroupFact[on.G],
					finite, cIn, square, character, minusOne Fact,
				) {
					grp := abelian_group.GroupOn.Read(abelian)
					carrier := a.TermAs[Set[A]]("G.carrier")
					order := a.TermAs[Nat]("card(G.carrier)")
					units := a.TermAs[GroupOps[Complex]]("field_units(complex_field_ops)")
					kernel := a.TermAs[Set[A]]("group_kernel(&1, G.carrier, χ)")
					primeOrders := a.TermAs[Set[Nat]]("«primeOrders»")
					one := a.TermAs[Real]("&1")
					hom := a.Conjuncts(
						a.Unfolded(character, group_character.GroupCharacterDef),
						"χ is a homomorphism into the nonzero complex numbers",
						"and vanishes off the carrier")[0]
					nontrivial := a.Have(
						"c ≠ 1: χ(c) = −1, while χ(1) = 1",
						"c ≠ G.one",
						ByArith(
							minusOne,
							hom,
							group_homomorphism.MapOne.At(G, units, χ),
							complex_field.OfRealNeg.At(one),
							complex_field.OfRealInjective.At(a.TermAs[Real]("-&1"), one)))
					x, ladder := a.UnpackAs[Fun[A, Real]](
						GroupPremises(abelian, finite, cIn, square, character, minusOne, kernelLadder.At(G, c, χ, order)),
						"x")
					ladderParts := a.Conjuncts(
						ladder,
						"x takes the values 0 and ±1",
						"x changes sign under c",
						"x has the ladder's coefficients",
						"x vanishes off {t : χ(t)^(2·|G|!) = 1}")
					values, odd, coefficient := ladderParts[0], ladderParts[1], ladderParts[2]
					S, SPrime, types := a.Unpack2As[Set[A], Set[A]](
						GroupPremises(grp, cIn, nontrivial, square, values, odd, oddSignFunctionTypeDifference.At(G, c, x)),
						"S",
						"S'")
					typeParts := a.Conjuncts(
						types,
						"S is a CM type",
						"S′ is a CM type",
						"x is 1_S − 1_S′ on G")
					cmS, cmSPrime, indicators := typeParts[0], typeParts[1], typeParts[2]
					inG := a.Have(
						"both CM types lie in G",
						"S ⊆ G.carrier ∧ S' ⊆ G.carrier",
						By(cmS, cmSPrime, GroupCmTypeDef))
					kernelSumNonzero := a.Have(
						"a character ψ sums to a nonzero number over ker χ exactly when it is 1 there",
						Statement{
							Binders:    "∀ψ:(A → complex).",
							Hypotheses: []string{"group_character(G, ψ)"},
							Conclusion: "«kernelSum»(ψ) ≠ &0 ⇔ (∀t:A. t ∈ G.carrier ∧ χ(t) = &1 ⇒ ψ(t) = &1)",
						},
						Derive(func(b *Argument) {
							ψ := b.FixAs[Fun[A, Complex]]("ψ")
							characterψ := b.Assume()
							b.Show(
								"the character sum of the subgroup ker χ, its points those of G where χ is 1",
								By(
									finite,
									hom,
									group_homomorphism.KernelSubgroup.At(G, units, χ),
									characterψ,
									group_character.GroupCharacterDef.At(G, ψ),
									group_character.SubgroupCharacterSum.At(G, kernel, ψ),
									group_homomorphism.InKernel))
						}))
					bounded := a.Have(
						"a prime q at which χ takes a value χ(h) of order q divides |G|, as χ(h)^|G| = 1",
						"∀q:num. nat_prime(q) ∧ (∃h:A. h ∈ G.carrier ∧ χ(h) ^ q = &1 ∧ χ(h) ≠ &1) ⇒ q ≤ card(G.carrier)",
						Derive(func(b *Argument) {
							q := b.FixAs[Nat]("q")
							given := b.Conjuncts(
								b.Assume(),
								"q is prime",
								"χ takes a value of order q")
							h, element := b.UnpackAs[A](given[1], "h")
							elementParts := b.Conjuncts(
								element,
								"h lies in G",
								"χ(h)^q = 1",
								"χ(h) ≠ 1")
							χh := χ.Apply(h)
							b.Show(
								"q divides the positive |G|",
								ByArith(
									given[0],
									elementParts[2],
									elementParts[1],
									finite,
									elementParts[0],
									hom,
									group_character.CharacterUnitModulus.At(G, χ, h),
									set_basic.InUniv.At(χh),
									roots_of_unity.PowIdentityIffPrimeDivides.Read(
										comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)).AsFact().At(χh, q, order),
									nat_divides.DividesLessEq.At(q, order),
									finite_group.CarrierCardPositive.Read(grp)))
						}))
					below := a.Have(
						"so the odd primes q at which χ takes a value of order q lie in {0, …, |G|}",
						"«primeOrders» ⊆ {n:num | n ≤ card(G.carrier)}",
						BySets(bounded))
					allPrimes := a.Have(
						"and the odd primes up to |G| with such a value are all of them",
						"«oddPrimes»(card(G.carrier)) = «primeOrders»",
						BySets(below))
					finitePrimes := a.Have(
						"they are finitely many",
						"finite(«primeOrders»)",
						By(
							below,
							num_segment.FiniteBelow.At(order),
							finite_set.FiniteSubset.At(primeOrders, a.TermAs[Set[Nat]]("{n:num | n ≤ card(G.carrier)}"))))
					separates := a.Have(
						"S and S′ separate exactly the characters with the kernel of χ",
						Statement{
							Binders:    "∀ψ:(A → complex).",
							Hypotheses: []string{"group_character(G, ψ)"},
							Conclusion: "Σ_{t∈S} ψ(t) ≠ Σ_{t∈S'} ψ(t) ⇔ (∀t:A. t ∈ G.carrier ⇒ (ψ(t) = &1 ⇔ χ(t) = &1))",
						},
						Derive(func(b *Argument) {
							ψ := b.FixAs[Fun[A, Complex]]("ψ")
							characterψ := b.Assume()
							homψ := b.Conjuncts(
								b.Unfolded(characterψ, group_character.GroupCharacterDef),
								"ψ is a homomorphism into the nonzero complex numbers",
								"and vanishes off the carrier")[0]
							difference := b.Have(
								"Σ_S ψ − Σ_S′ ψ is the coefficient of x = 1_S − 1_S′ at ψ, the ladder's",
								"Σ_{t∈S} ψ(t) - Σ_{t∈S'} ψ(t) = (&1 - ψ(c)) * «orderProduct»(ψ) * «kernelSum»(ψ)",
								By(
									finite,
									inG,
									indicators,
									characterψ,
									coefficient.At(ψ),
									indicatorCoefficient.At(carrier, ψ, x, S, SPrime)))
							factors := b.Have(
								"the product is nonzero exactly when ψ(w_q) ≠ 1 for each such q",
								"«orderProduct»(ψ) ≠ &0 ⇔ (∀q:num. q ∈ «primeOrders» ⇒ ψ(«orderWitness»(q)) ≠ &1)",
								allPrimes.Rw(),
								By(
									finitePrimes,
									At(oneMinusProduct, primeOrders, b.TermAs[Fun[Nat, Complex]]("λq:num. ψ(«orderWitness»(q))"))))
							b.Cases(b.Term("∀t:A. t ∈ G.carrier ∧ χ(t) = &1 ⇒ ψ(t) = &1"))
							b.When(
								"ψ is 1 on ker χ: kernelSeparation reads its kernel off ψ(c) and the ψ(w_q)",
								func(d *Argument, trivial Fact) {
									separation := d.Have(
										"by kernelSeparation, ψ has the kernel of χ exactly when ψ(c) ≠ 1 and ψ(w_q) ≠ 1 for each such q",
										"(∀t:A. t ∈ G.carrier ∧ ψ(t) = &1 ⇒ χ(t) = &1) ⇔ "+
											"ψ(c) ≠ &1 ∧ (∀q:num. q ∈ «primeOrders» ⇒ ψ(«orderWitness»(q)) ≠ &1)",
										By(finite, cIn, hom, homψ, minusOne, trivial, kernelSeparation.At(G, c, χ, ψ)))
									nonzeroKernel := d.Have(
										"so ψ does not sum to 0 over ker χ",
										"«kernelSum»(ψ) ≠ &0",
										By(trivial, characterψ, kernelSumNonzero.At(ψ)))
									d.Iff()
									d.Forward(
										"a nonzero coefficient has ψ(c) ≠ 1 and a nonzero product, so ψ has the kernel of χ",
										func(e *Argument, differ Fact) {
											nonzero := e.Have(
												"ψ(c) ≠ 1, and the product does not vanish",
												"ψ(c) ≠ &1 ∧ «orderProduct»(ψ) ≠ &0",
												ByArith(differ, difference))
											e.Show(
												"ψ ≠ 1 at c and at each chosen w_q, which kernelSeparation asks",
												By(nonzero, factors, trivial, separation))
										})
									d.Backward(
										"ψ has the kernel of χ: every factor of the coefficient is nonzero",
										func(e *Argument, same Fact) {
											separated := e.Have(
												"by kernelSeparation, ψ(c) ≠ 1 and the product does not vanish",
												"ψ(c) ≠ &1 ∧ «orderProduct»(ψ) ≠ &0",
												By(same, factors, separation))
											e.Show(
												"ℂ has no zero divisors",
												ByArith(
													separated,
													nonzeroKernel,
													difference,
													field.MulEqZero.Read(complex_field.Field).At(
														e.TermAs[Complex]("(&1 - ψ(c)) * «orderProduct»(ψ)"),
														e.TermAs[Complex]("«kernelSum»(ψ)")),
													field.MulEqZero.Read(complex_field.Field).At(
														e.TermAs[Complex]("&1 - ψ(c)"),
														e.TermAs[Complex]("«orderProduct»(ψ)"))))
										})
								})
							b.Otherwise(
								"ψ is not 1 on ker χ: its kernel is another, and the coefficient vanishes",
								func(d *Argument, notTrivial Fact) {
									vanish := d.Have(
										"ψ sums to 0 over ker χ",
										"«kernelSum»(ψ) = &0",
										By(notTrivial, characterψ, kernelSumNonzero.At(ψ)))
									equal := d.Have(
										"so the sums over S and over S′ agree",
										"Σ_{t∈S} ψ(t) = Σ_{t∈S'} ψ(t)",
										ByArith(vanish, difference))
									d.Show(
										"and some t in ker χ has ψ(t) ≠ 1",
										By(equal, notTrivial))
								})
						}))
					a.Take(S)
					a.Take(SPrime)
					a.Show(
						"S and S′ are CM types, and they separate the characters with the kernel of χ",
						By(cmS, cmSPrime, separates))
				})
		}),
})}
