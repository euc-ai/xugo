// away_lying_over.go — inverting one element against the rest of the ring
// calculus: inverting b commutes with adjoining z, a ring map carries S[1/t]
// into T[1/f(t)] when it carries S into T, inverting leaves the fraction
// field as it is, and a maximal ideal of S missing d stays maximal in
// S[1/d] with S as its trace.

package ring_away

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialImageAway — inside a field, inverting a nonzero b ∈ S and then
// adjoining z gives the ring that adjoining z and then inverting b gives:
// S[1/b][z] = S[z][1/b]. Each is a subring holding S, z and the inverse of
// b, and each is the least ring holding what it is built from, so each lies
// in the other.
var PolynomialImageAway = polynomialImageAwayThm{family.Add(registry.ProofEntry{
	Name: "PolynomialImageAway",
	Key:  "prop_6db90ff11b172bb0",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀b z:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"b ∈ S",
			"b ≠ L.zero",
			"z ∈ L.carrier",
		},
		Conclusion: "«Sbz» = «Szb»",
		Abbrev: Abbrev{
			{Name: "Sb", Text: "ring_away(field_ring(L), S, b)"},
			{Name: "Sz", Text: "polynomial_image(field_ring(L), S, z)"},
			{Name: "Sbz", Text: "polynomial_image(field_ring(L), «Sb», z)"},
			{Name: "Szb", Text: "ring_away(field_ring(L), «Sz», b)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], b, z *Expr[A], h Fact) {
		parts := a.Conjuncts(
			h,
			"S is a subring of L",
			"b lies in S",
			"b is not zero",
			"z lies in L")
		subring, bIn, nonzero, zIn := parts[0], parts[1], parts[2], parts[3]
		ring := field.RingOn.Read(L)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		Sb, Sz := a.TermAs[Set[A]]("«Sb»"), a.TermAs[Set[A]]("«Sz»")
		Sbz, Szb := a.TermAs[Set[A]]("«Sbz»"), a.TermAs[Set[A]]("«Szb»")
		zm := a.MemberOf[on.L](z, zIn)
		bm := a.MemberOf[on.L](b, a.Have(
			"b lies in L",
			"b ∈ L.carrier",
			BySets(bIn, subring, comm_ring.SubringSubset.At(fieldRing, S))))
		inverse := a.Have(
			"b has an inverse in L",
			"L.inv(b) ∈ L.carrier ∧ b * L.inv(b) = L.one",
			By(nonzero, field.InvIn.Read(L).At(bm), field.MulRightInverseOn.Read(L).At(bm)))
		adjoined := a.Conjuncts(
			GroupPremises(subring, algebraic_element.PolynomialImageSubring.Read(L).At(S, zm)),
			"S[z] is a subring of L",
			"S lies in S[z]",
			"z lies in S[z]")
		inverted := a.Have(
			"S[1/b] is a subring of L holding S and the inverse of b",
			"subring(field_ring(L), «Sb») ∧ S ⊆ «Sb» ∧ L.inv(b) ∈ «Sb»",
			By(ring, subring, bIn, inverse, RingAwaySubring.At(fieldRing, S, b)))
		bInSz := a.Have(
			"b lies in S[z]",
			"b ∈ «Sz»",
			BySets(bIn, adjoined[1]))
		invertedAfter := a.Have(
			"S[z][1/b] is a subring of L holding S[z] and the inverse of b",
			"subring(field_ring(L), «Szb») ∧ «Sz» ⊆ «Szb» ∧ L.inv(b) ∈ «Szb»",
			By(ring, adjoined[0], bInSz, inverse, RingAwaySubring.At(fieldRing, Sz, b)))
		adjoinedAfter := a.Have(
			"S[1/b][z] is a subring of L holding S[1/b] and z",
			"subring(field_ring(L), «Sbz») ∧ «Sb» ⊆ «Sbz» ∧ z ∈ «Sbz»",
			By(inverted, algebraic_element.PolynomialImageSubring.Read(L).At(Sb, zm)))
		holdsS := a.Have(
			"S[z][1/b] holds S and z, and S[1/b][z] holds S and the inverse of b",
			"S ⊆ «Szb» ∧ z ∈ «Szb» ∧ S ⊆ «Sbz» ∧ L.inv(b) ∈ «Sbz»",
			BySets(adjoined[1], adjoined[2], invertedAfter, inverted, adjoinedAfter))
		forward := a.Have(
			"S[1/b][z] lies in S[z][1/b], a ring holding S[1/b] and z",
			"«Sbz» ⊆ «Szb»",
			By(
				nonzero,
				holdsS,
				invertedAfter,
				RingAwayLeast.Read(L).At(S, Szb, bm),
				comm_ring.SubringRingOn.Read(ring).At(Szb),
				algebraic_element.PolynomialImageLeast.Read(L).At(Sb, Szb, z)))
		backward := a.Have(
			"S[z][1/b] lies in S[1/b][z], a ring holding S[z] and the inverse of b",
			"«Szb» ⊆ «Sbz»",
			By(
				nonzero,
				holdsS,
				adjoinedAfter,
				comm_ring.SubringRingOn.Read(ring).At(Sbz),
				algebraic_element.PolynomialImageLeast.Read(L).At(S, Sbz, z),
				RingAwayLeast.Read(L).At(Sz, Sbz, bm)))
		a.Show(
			"so the two rings are equal",
			By(forward, backward, set_order.SubsetAntisym.At(Sbz, Szb)))
	}),
})}

// RingAwayImageSubset — a ring map f that carries U into V carries U with t
// inverted into V with f(t) inverted: for r with tⁿ·r in U, f(r) lies in the
// target and f(t)ⁿ·f(r) = f(tⁿ·r) lies in V.
var RingAwayImageSubset = ringAwayImageSubsetThm{family.Add(registry.ProofEntry{
	Name: "RingAwayImageSubset",
	Key:  "prop_4e636e710b051386",
	Build: family.Theorem(Statement{
		Binders: "∀f:ring_homomorphism(A, B). ∀U:set(A). ∀V:set(B). ∀t:A.",
		Hypotheses: []string{
			"t ∈ R.carrier",
			"image(f, U) ⊆ V",
		},
		Conclusion: "image(f, ring_away(R, U, t)) ⊆ ring_away(S, V, f(t))",
	}, func(
		a *Argument,
		f ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		U *Expr[Set[A]],
		V *Expr[Set[B]],
		t *Expr[A],
		tIn, into Fact,
	) {
		source := ring_homomorphism.Source.Read(f)
		tm := a.MemberOf[on.R](t, tIn)
		target := a.TermAs[RingOps[B]]("S")
		fMap := a.TermAs[Fun[A, B]]("f")
		ft := a.TermAs[B]("f(t)")
		a.Show(
			"f carries each r in U with t inverted into V with f(t) inverted",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				r := b.FixAs[A]("r")
				member := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(RingAwayMember)),
					"r lies in R",
					"a power of t brings r into U")
				n, power := b.UnpackAs[Nat](member[1], "n")
				rm := b.MemberOf[on.R](r, member[0])
				b.Show(
					"f(t)ⁿ·f(r) = f(tⁿ·r), and f carries tⁿ·r ∈ U into V",
					By(
						tIn,
						member[0],
						power,
						into,
						set_image.ImageSubsetIff.At(fMap, U, V),
						RingAwayMember.At(target, V, ft, b.TermAs[B]("f(r)")),
						ring_homomorphism.MapIn.Read(f).At(rm),
						ring_homomorphism.RingMapPower.Read(f).At(n, tm),
						ring_homomorphism.MapMul.Read(f).At(
							comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(source)).At(tm, n), rm)))
			}))
	}),
})}

// RingAwayFractionField — inside a field, inverting a nonzero d ∈ S leaves the
// fraction field of S as it is: the subfield S[1/d] generates is the one S
// generates. That subfield holds S and the inverse of d, so S[1/d]; and the
// subfield S[1/d] generates holds S.
var RingAwayFractionField = ringAwayFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "RingAwayFractionField",
	Key:  "prop_3747f933899dea4d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀d:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"d ∈ S",
			"d ≠ L.zero",
		},
		Conclusion: "field_adjoin(L, ring_away(field_ring(L), S, d), ∅) = field_adjoin(L, S, ∅)",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], d *Expr[A], h Fact) {
		parts := a.Conjuncts(
			h,
			"S is a subring of L",
			"d lies in S",
			"d is not zero")
		subring, dIn, nonzero := parts[0], parts[1], parts[2]
		ring := field.RingOn.Read(L)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		away := a.TermAs[Set[A]]("ring_away(field_ring(L), S, d)")
		none := a.TermAs[Set[A]]("∅")
		fractions := a.TermAs[Set[A]]("field_adjoin(L, S, ∅)")
		awayFractions := a.TermAs[Set[A]]("field_adjoin(L, ring_away(field_ring(L), S, d), ∅)")
		dm := a.MemberOf[on.L](d, a.Have(
			"d lies in L",
			"d ∈ L.carrier",
			BySets(dIn, subring, comm_ring.SubringSubset.At(fieldRing, S))))
		inverted := a.Have(
			"S[1/d] is a subring of L holding S and the inverse of d",
			"subring(field_ring(L), ring_away(field_ring(L), S, d)) ∧ "+
				"S ⊆ ring_away(field_ring(L), S, d) ∧ "+
				"L.inv(d) ∈ ring_away(field_ring(L), S, d)",
			By(
				ring,
				subring,
				dIn,
				nonzero,
				field.InvIn.Read(L).At(dm),
				field.MulRightInverseOn.Read(L).At(dm),
				RingAwaySubring.At(fieldRing, S, d)))
		generated := a.Conjuncts(
			GroupPremises(subring, integral_element.SubringFractionField.Read(L).At(S)),
			"S generates a subfield",
			"which holds S",
			"and is its fraction field")
		dInside := a.Have(
			"d lies in the subfield S generates",
			"d ∈ field_adjoin(L, S, ∅)",
			BySets(dIn, generated[1]))
		awayInside := a.Have(
			"that subfield holds S and the inverse of d, and so S[1/d]",
			"ring_away(field_ring(L), S, d) ⊆ field_adjoin(L, S, ∅)",
			By(
				nonzero,
				generated[0],
				generated[1],
				dInside,
				field.SubfieldSubring.Read(L).At(fractions),
				field.SubfieldInv.At(a.TermAs[FieldOps[A]]("L"), fractions, d),
				RingAwayLeast.Read(L).At(S, fractions, dm)))
		awayGenerated := a.Conjuncts(
			GroupPremises(inverted, integral_element.SubringFractionField.Read(L).At(away)),
			"S[1/d] generates a subfield",
			"which holds S[1/d]",
			"and is its fraction field")
		sInside := a.Have(
			"the subfield S[1/d] generates holds S",
			"S ⊆ field_adjoin(L, ring_away(field_ring(L), S, d), ∅)",
			BySets(inverted, awayGenerated[1]))
		a.Show(
			"each subfield lies in the other",
			By(
				generated[0],
				awayGenerated[0],
				awayInside,
				sInside,
				set_order.EmptySubset.At(fractions),
				set_order.EmptySubset.At(awayFractions),
				algebraic_element.AdjoinLeast.Read(L).At(away, none, fractions),
				algebraic_element.AdjoinLeast.Read(L).At(S, none, awayFractions),
				set_order.SubsetAntisym.At(awayFractions, fractions)))
	}),
})}

// MaximalIdealAway — a maximal ideal m of S missing d stays maximal once d is
// inverted: m with d inverted is a maximal ideal of S[1/d], and its trace on
// S is m. Its trace is m because m is prime and holds no power of d; it
// misses one because m does. An ideal J of S[1/d] above it and missing one
// meets S in an ideal above m missing one, which is m; and a member x of J
// has dⁿ·x in S and in J, so in m, which puts x in m with d inverted.
var MaximalIdealAway = maximalIdealAwayThm{family.Add(registry.ProofEntry{
	Name: "MaximalIdealAway",
	Key:  "prop_bf89f284c73aeef3",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S m:set(A). ∀d:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"d ∈ S",
			"maximal_ideal(restrict_ring(field_ring(L), S), m)",
			"d ∉ m",
		},
		Conclusion: "maximal_ideal(restrict_ring(field_ring(L), «away»), «extended») ∧ S ∩ «extended» = m",
		Abbrev: Abbrev{
			{Name: "away", Text: "ring_away(field_ring(L), S, d)"},
			{Name: "extended", Text: "ring_away(field_ring(L), m, d)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], S, m *Expr[Set[A]], d *Expr[A], h Fact) {
		parts := a.Conjuncts(
			h,
			"S is a subring of L",
			"d lies in S",
			"m is a maximal ideal of S",
			"d lies outside m")
		subring, dIn, maximal, dOut := parts[0], parts[1], parts[2], parts[3]
		ring := field.RingOn.Read(L)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		scalars := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
		localized := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), «away»)")
		away, extended := a.TermAs[Set[A]]("«away»"), a.TermAs[Set[A]]("«extended»")
		ringS := a.Have(
			"S is a ring under L's operations",
			"comm_ring_on(restrict_ring(field_ring(L), S))",
			By(subring, comm_ring.SubringRingOn.Read(ring).At(S)))
		dm := a.MemberOf[on.Any](d, dIn)
		powers := comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringS))
		prime := a.Have(
			"m is prime",
			"prime_ideal(restrict_ring(field_ring(L), S), m)",
			By(maximal, ring_ideal.MaximalIsPrime.Read(ringS).At(m)))
		mFacts := a.Have(
			"m is an ideal of S, missing one",
			"ring_ideal(restrict_ring(field_ring(L), S), m) ∧ m ⊆ S ∧ L.one ∉ m",
			By(
				maximal,
				ring_ideal.MaximalIdealIdeal.At(scalars, m),
				ring_ideal.IdealSubset.At(scalars, m),
				ring_ideal.MaximalIdealProper.At(scalars, m)))
		noPower := a.Have(
			"m holds no power of d, since it would then hold d",
			"∀n:num. monoid_pow(L.mul, L.one, d, n) ∉ m",
			a.ForEach(func(n *Expr[Nat]) Action {
				return By(dOut, prime, ring_ideal.PrimeIdealPow.Read(ringS).At(m, dm, n))
			}))
		inverted := a.Have(
			"S lies in S[1/d]",
			"S ⊆ «away»",
			By(ring, subring, dIn, RingAwaySubring.At(fieldRing, S, d)))
		extendedIdeal := a.Have(
			"m with d inverted is an ideal of S[1/d] holding m",
			"ring_ideal(restrict_ring(field_ring(L), «away»), «extended») ∧ m ⊆ «extended»",
			By(subring, dIn, mFacts, RingAwayIdeal.Read(L).At(S, m, d)))
		inside := a.Have(
			"a member x of S with dⁿ·x in m lies in m, as m is prime and holds no power of d",
			"∀x:A. x ∈ S ∧ x ∈ «extended» ⇒ x ∈ m",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in S",
					"x lies in m with d inverted")
				member := b.Conjuncts(
					b.Simplified(given[1], Fwd(RingAwayMember)),
					"x lies in L",
					"a power of d brings x into m")
				n, power := b.UnpackAs[Nat](member[1], "n")
				b.Show(
					"m holds dⁿ or x, and holds no power of d",
					By(
						prime,
						given[0],
						power,
						noPower.At(n),
						powers.At(dm, n),
						ring_ideal.PrimeIdealPrime.At(scalars, m, b.TermAs[A]("monoid_pow(L.mul, L.one, d, n)"), x)))
			}))
		contraction := a.Have(
			"so S meets m with d inverted in m",
			"S ∩ «extended» = m",
			BySets(inside, extendedIdeal, mFacts))
		proper := a.Have(
			"m with d inverted misses one, which lies in S and not in m",
			"L.one ∉ «extended»",
			BySets(contraction, mFacts, comm_ring.SubringOne.At(fieldRing, S), subring))
		above := a.Have(
			"an ideal J of S[1/d] above m with d inverted is it, or holds one",
			Statement{
				Binders: "∀J:set(A).",
				Hypotheses: []string{
					"ring_ideal(restrict_ring(field_ring(L), «away»), J)",
					"«extended» ⊆ J",
				},
				Conclusion: "J = «extended» ∨ L.one ∈ J",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[A]]("J")
				about := b.Conjuncts(
					b.Assume(),
					"J is an ideal of S[1/d]",
					"J holds m with d inverted")
				withoutOne := b.Unless(
					b.Term("L.one ∈ J"),
					"J holding one settles it",
					Given(func(c *Argument, oneIn Fact) {
						c.Show(
							"J holds one",
							By(oneIn))
					}))
				trace := b.TermAs[Set[A]]("S ∩ J")
				traceFacts := b.Have(
					"S ∩ J is an ideal of S holding m and missing one",
					"ring_ideal(restrict_ring(field_ring(L), S), S ∩ J) ∧ m ⊆ S ∩ J ∧ L.one ∉ S ∩ J",
					BySets(
						subring,
						inverted,
						about[0],
						about[1],
						extendedIdeal,
						mFacts,
						withoutOne,
						ring_ideal.IdealContraction.At(fieldRing, S, away, J)))
				traceIsM := b.Have(
					"so S ∩ J is m, by the maximality of m",
					"S ∩ J = m",
					By(Normalized, maximal, traceFacts, ring_ideal.MaximalIdealMaximal.At(scalars, m, trace)))
				below := b.Have(
					"J lies in m with d inverted: for x in J, dⁿ·x lies in S and in J, so in m",
					"J ⊆ «extended»",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						xIn := c.Assume()
						inAway := c.Have(
							"x lies in S[1/d]",
							"x ∈ «away»",
							BySets(xIn, about[0], ring_ideal.IdealSubset.At(localized, J)))
						member := c.Conjuncts(
							c.Simplified(inAway, Fwd(RingAwayMember)),
							"x lies in L",
							"a power of d brings x into S")
						n, power := c.UnpackAs[Nat](member[1], "n")
						dn := c.TermAs[A]("monoid_pow(L.mul, L.one, d, n)")
						dnIn := c.Have(
							"dⁿ lies in S, so in S[1/d]",
							"monoid_pow(L.mul, L.one, d, n) ∈ S ∧ monoid_pow(L.mul, L.one, d, n) ∈ «away»",
							BySets(powers.At(dm, n), inverted))
						inM := c.Have(
							"dⁿ·x lies in S and in J, so in m",
							"monoid_pow(L.mul, L.one, d, n) * x ∈ m",
							BySets(power, xIn, about[0], dnIn, traceIsM, ring_ideal.IdealMul.At(localized, J, dn, x)))
						c.Show(
							"so x lies in m with d inverted",
							By(Normalized, member[0], inM, RingAwayMember.At(fieldRing, m, d, x)))
					}))
				b.Show(
					"so J is m with d inverted",
					By(Normalized, below, about[1], set_order.SubsetAntisym.At(J, extended)))
			}))
		a.Show(
			"m with d inverted is a maximal ideal of S[1/d], and its trace on S is m",
			By(extendedIdeal, proper, above, contraction, ring_ideal.MaximalIdealDef.At(localized, extended)))
	}),
})}
