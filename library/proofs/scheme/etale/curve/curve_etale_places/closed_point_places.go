// closed_point_places.go — the place over a closed point: a closed point of
// an object of the étale site is the centre of a valuation ring of the
// ambient field, and the centre of a lift of that valuation ring along a
// morphism into the object is a closed point of the morphism's source over
// the given one.

package curve_etale_places

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PointValuationRing — a maximal ideal p of a ring B inside a field, glued to a second ring C along their common localization D at s and at u = 1/s, with an ideal q of C, the whole of C or maximal, that spans in D what p spans, is the centre of a valuation ring V of the field: V holds B with p its members that are non-units of V (ValuationRingDominates); when q is proper, s is a unit of V, else s would lie in p and one in the span of p, so V holds D and with it C; and when V holds C the non-units of V in C, an ideal holding the span of q, are q.
var PointValuationRing = pointValuationRingThm{family.Add(registry.ProofEntry{
	Name: "PointValuationRing",
	Key:  "prop_8bc483bc537b79a8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀B C D:set(A). ∀s u:A. ∀p q:set(A).",
		Hypotheses: []string{
			"subring(field_ring(F), B)",
			"subring(field_ring(F), C)",
			"s ∈ B ∧ u ∈ C ∧ s * u = F.one",
			"D = ring_away(field_ring(F), B, s) ∧ D = ring_away(field_ring(F), C, u)",
			"maximal_ideal(restrict_ring(field_ring(F), B), p)",
			"q = C ∨ maximal_ideal(restrict_ring(field_ring(F), C), q)",
			"ideal_span(«ringD», p) = ideal_span(«ringD», q)",
			"q ≠ C ⇒ F.one ∉ ideal_span(«ringD», p)",
		},
		Conclusion: "∃V:set(A). " +
			"    subring(field_ring(F), V) ∧ " +
			"    (∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V) ∧ " +
			"    B ⊆ V ∧ " +
			"    p = B ∩ «nonUnits»(V) ∧ " +
			"    (q ≠ C ⇒ C ⊆ V) ∧ " +
			"    (C ⊆ V ⇒ q = C ∩ «nonUnits»(V))",
		Abbrev: Abbrev{
			// The non-units of a subring V of the field.
			{Name: "nonUnits", Text: "λV:set(A). " +
				"    {x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), x)}"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		B, C, D *Expr[Set[A]],
		s, u *Expr[A],
		p, q *Expr[Set[A]],
		subB, subC, params, overlap, maximal, other, spans, proper Fact,
	) {
		ring := field.RingOn.Read(F)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		ringD := a.TermAs[RingOps[A]]("«ringD»")
		ringB := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), B)")
		ringC := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), C)")
		parts := a.Conjuncts(
			params,
			"s lies in B",
			"u lies in C",
			"s u is one")
		sides := a.Conjuncts(
			overlap,
			"D is B with s inverted",
			"and C with u inverted")
		members := a.Have(
			"s and u lie in the field",
			"s ∈ F.carrier ∧ u ∈ F.carrier",
			BySets(parts[0], parts[1], comm_ring.SubringSubset.Read(subB), comm_ring.SubringSubset.Read(subC)))
		inverse := a.Have(
			"s is not zero and u is its inverse",
			"s ≠ F.zero ∧ F.inv(s) = u",
			ByArith(F, members, parts[2], field.InvRightUniqueOn.Read(F).AsFact().At(s, u)))
		commuted := a.Have(
			"u s is one",
			"u * s = F.one",
			ByArith(F, members, parts[2]))
		inD := a.Have(
			"B and C lie in D, a subring of the field that holds u",
			"B ⊆ D ∧ C ⊆ D ∧ subring(field_ring(F), D) ∧ u ∈ D",
			By(
				Normalized,
				sides[0],
				sides[1],
				subB,
				subC,
				parts[0],
				parts[1],
				parts[2],
				members,
				ring,
				ring_away.RingAwaySubring.At(fieldRing, B, s),
				ring_away.RingAwaySubring.At(fieldRing, C, u)))
		ringOnD := a.Have(
			"D is a commutative ring",
			"comm_ring_on(«ringD»)",
			By(inD, comm_ring.SubringRingOn.Read(ring)))
		ideal := a.Conjuncts(
			a.Unfolded(maximal, ring_ideal.MaximalIdealDef),
			"p is an ideal of B",
			"not holding one",
			"with no proper ideal of B above it")
		V, dominating := a.UnpackAs[Set[A]](
			GroupPremises(subB, ideal[0], ideal[1], valuation_ring.ValuationRingDominates.Read(F).At(B, p)),
			"V")
		place := a.Conjuncts(
			dominating,
			"V is a subring of the field",
			"that holds B",
			"of a nonzero member of the field or its inverse one lies in V",
			"and no member of p is a unit of V")
		nonUnits := a.TermAs[Set[A]]("«nonUnits»(V)")
		nonUnitIdeal := a.Conjuncts(
			a.Unfolded(a.Have(
				"the non-units of V are a prime ideal of V",
				"prime_ideal(restrict_ring(field_ring(F), V), «nonUnits»(V))",
				By(
					place[0],
					place[2],
					Read(valuation_ring.ValuationNonUnitsPrime, F).At(V))), ring_ideal.PrimeIdealDef),
			"the non-units of V are an ideal of V",
			"not holding one",
			"holding a factor of each product they hold")
		pInside := a.Have(
			"p lies among the non-units of V in B",
			"p ⊆ B ∩ «nonUnits»(V)",
			BySets(ideal[0], place[1], place[3], ring_ideal.IdealSubset.At(ringB, p)))
		centredB := a.Have(
			"the non-units of V in B are an ideal of B without one, holding p, so they are p",
			"p = B ∩ «nonUnits»(V)",
			BySets(
				maximal,
				pInside,
				nonUnitIdeal[1],
				subB,
				place[1],
				nonUnitIdeal[0],
				ring_ideal.IdealContraction.At(fieldRing, B, V, nonUnits),
				ring_ideal.MaximalIdealMaximal.At(ringB, p, a.TermAs[Set[A]]("B ∩ «nonUnits»(V)"))))
		sIn := a.Have(
			"s lies in V",
			"s ∈ V",
			BySets(parts[0], place[1]))
		sUnit := a.Have(
			"s is a unit of V exactly when u lies in V",
			"ring_unit(restrict_ring(field_ring(F), V), s) ⇔ u ∈ V",
			By(Normalized, place[0], sIn, inverse, Read(valuation_ring.SubringUnitInverse, F).At(V, s)))
		holdsD := a.Have(
			"when u lies in V, V holds D, B with the inverse of s adjoined, and so C",
			"u ∈ V ⇒ D ⊆ V ∧ C ⊆ V",
			Derive(func(b *Argument) {
				uIn := b.Assume()
				inverseIn := b.Have(
					"the inverse of s, which is u, lies in V",
					"F.inv(s) ∈ V",
					By(Normalized, uIn, inverse))
				dIn := b.Have(
					"D is the least subring holding B and the inverse of s",
					"D ⊆ V",
					By(
						Normalized,
						inverseIn,
						inverse,
						members,
						place[0],
						place[1],
						sides[0],
						ring_away.RingAwayLeast.Read(F).AsFact().At(B, V, s)))
				b.Show(
					"and D holds C",
					BySets(dIn, inD))
			}))
		properQ := a.Have(
			"when q is proper u lies in V: else s, a non-unit of "+
				"V, lies in p, and one, which is u s, in the span of p",
			"q ≠ C ⇒ u ∈ V",
			Derive(func(b *Argument) {
				qProper := b.Assume()
				uOut := b.SupposeNot()
				spanIdeal := b.Have(
					"the span of p, which lies in B and so in D, is an ideal of D",
					"ring_ideal(«ringD», ideal_span(«ringD», p))",
					By(
						ringOnD,
						b.Have(
							"p lies in D",
							"p ⊆ D",
							BySets(ideal[0], inD, ring_ideal.IdealSubset.At(ringB, p))),
						ring_ideal.SpanIdeal.Read(ringOnD).At(p)))
				sInP := b.Have(
					"s is a non-unit of V in B, so it lies in p",
					"s ∈ p",
					BySets(centredB, parts[0], sIn, sUnit, uOut))
				sInSpan := b.Have(
					"and so in the span of p",
					"s ∈ ideal_span(«ringD», p)",
					BySets(sInP, ring_ideal.SpanContains.At(ringD, p)))
				b.Show(
					"then u s, which is one, lies in the span of p",
					By(
						Normalized,
						qProper,
						proper,
						commuted,
						inD,
						sInSpan,
						spanIdeal,
						ring_ideal.IdealMul.At(ringD, b.TermAs[Set[A]]("ideal_span(«ringD», p)"), u, s)))
			}))
		centredC := a.Have(
			"when V holds C its non-units in C are q: those in D hold the "+
				"span of p, which is that of q, so q, maximal, lies among them",
			"C ⊆ V ⇒ q = C ∩ «nonUnits»(V)",
			Derive(func(b *Argument) {
				cIn := b.Assume()
				dIn := b.Have(
					"V holds D, as u lies in C",
					"D ⊆ V",
					By(
						b.Have(
							"u lies in V",
							"u ∈ V",
							BySets(cIn, parts[1])),
						holdsD))
				contracted := b.Have(
					"the non-units of V in D are an ideal of D",
					"ring_ideal(«ringD», D ∩ «nonUnits»(V))",
					By(inD, dIn, nonUnitIdeal[0], ring_ideal.IdealContraction.At(fieldRing, D, V, nonUnits)))
				pInD := b.Have(
					"they hold p, the non-units of V in B",
					"p ⊆ D ∩ «nonUnits»(V)",
					BySets(centredB, inD))
				spanIn := b.Have(
					"so they hold the span of p, which is that of q",
					"ideal_span(«ringD», q) ⊆ D ∩ «nonUnits»(V)",
					By(
						spans,
						contracted,
						pInD,
						ring_ideal.SpanLeast.At(ringD, p, b.TermAs[Set[A]]("D ∩ «nonUnits»(V)"))))
				qMaximal := b.Have(
					"so q is not C, which holds one, and q is maximal",
					"maximal_ideal(restrict_ring(field_ring(F), C), q)",
					BySets(
						other,
						spanIn,
						nonUnitIdeal[1],
						subC,
						comm_ring.SubringOne.At(fieldRing, C),
						ring_ideal.SpanContains.At(ringD, q)))
				qIn := b.Have(
					"q lies among the non-units of V in C",
					"q ⊆ C ∩ «nonUnits»(V)",
					BySets(
						spanIn,
						ring_ideal.SpanContains.At(ringD, q),
						qMaximal,
						ring_ideal.MaximalIdealDef.At(ringC, q),
						ring_ideal.IdealSubset.At(ringC, q)))
				b.Show(
					"which are a proper ideal of C, so they are q",
					BySets(
						qMaximal,
						qIn,
						nonUnitIdeal[1],
						subC,
						cIn,
						nonUnitIdeal[0],
						ring_ideal.IdealContraction.At(fieldRing, C, V, nonUnits),
						ring_ideal.MaximalIdealMaximal.At(ringC, q, b.TermAs[Set[A]]("C ∩ «nonUnits»(V)"))))
			}))
		a.Take(V)
		a.Show(
			"V is a valuation ring holding B, centred at p, and at q when q is proper",
			By(place[0], place[2], place[1], centredB, properQ, holdsD, centredC))
	}),
})}

// ChartCentre — the centre of a ring homomorphism y into the field on a ring C, the members y sends to non-units of a valuation ring V when y carries C into V and the whole of C when it does not, pulls back along a map σ from B into C that y undoes to an ideal p of B centred at V: when y carries C into V, B lies in V, p is the non-units of V in B, and the centre, a prime ideal of C (ValuationCentrePrime), holds σ of a nonzero member of p; when it does not, p is B and so is the pullback of C.
var ChartCentre = chartCentreThm{family.Add(registry.ProofEntry{
	Name: "ChartCentre",
	Key:  "prop_42907d5490269d9",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V B C p:set(A). ∀σ y:(A → A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
			"subring(field_ring(F), B)",
			"ring_homomorphism(restrict_ring(field_ring(F), C), field_ring(F), y)",
			"∀x:A. x ∈ B ⇒ σ(x) ∈ C ∧ y(σ(x)) = x",
			"B ⊆ V ⇒ p = B ∩ «nonUnits»",
			"p ≠ B ⇒ image(y, C) ⊆ V",
			"p ≠ {F.zero}",
		},
		Conclusion: "{x:A | x ∈ B ∧ σ(x) ∈ «centre»(C)} = p ∧ " +
			"(image(y, C) ⊆ V ⇒ " +
			"    prime_ideal(restrict_ring(field_ring(F), C), «centre»(C)) ∧ «centre»(C) ≠ {F.zero})",
		Abbrev: Abbrev{
			// The non-units of V.
			{Name: "nonUnits", Text: "{x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), x)}"},
			// The centre of y on a ring S: the members sent to non-units of V when y carries S into V, else S.
			{Name: "centre", Text: "λS:set(A). {c:A | c ∈ S ∧ (image(y, S) ⊆ V ⇒ y(c) ∈ «nonUnits»)}"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		V, B, C, p *Expr[Set[A]],
		σ, y *Arrow[A, A],
		sub, valuation, subB, hom, undoes, centred, carries, nonzero Fact,
	) {
		a.Cases(a.Term("image(y, C) ⊆ V"))
		a.When(
			"y carries C into V: the centre on C is the preimage of the non-units, which pulls back to p",
			func(b *Argument, carried Fact) {
				bIn := b.Have(
					"B lies in V, each member of B being y of a member of C",
					"B ⊆ V",
					BySets(undoes, carried))
				pIs := b.Have(
					"so p is the non-units of V in B",
					"p = B ∩ «nonUnits»",
					By(centred, bIn))
				preimage := b.Have(
					"the centre on C is the preimage of the non-units of V",
					"«centre»(C) = preimage_on(C, y, «nonUnits»)",
					BySets(carried))
				prime := b.Have(
					"which is a prime ideal of C",
					"prime_ideal(restrict_ring(field_ring(F), C), «centre»(C))",
					By(
						preimage,
						Read(valuation_ring.ValuationCentrePrime, F).At(V, C, y),
						sub,
						valuation,
						hom,
						carried))
				ringV := b.TermAs[RingOps[A]]("restrict_ring(field_ring(F), V)")
				nonUnits := b.TermAs[Set[A]]("«nonUnits»")
				zeroNonUnit := b.Have(
					"zero is a non-unit of V, the non-units being an ideal",
					"F.zero ∈ «nonUnits»",
					By(
						Read(valuation_ring.ValuationNonUnitsPrime, F).At(V),
						sub,
						valuation,
						ring_ideal.PrimeIdealIdeal.At(ringV, nonUnits),
						ring_ideal.IdealZero.At(ringV, nonUnits)))
				zeroIn := b.Have(
					"zero lies in p, a member of B and a non-unit of V",
					"F.zero ∈ p",
					BySets(pIs, zeroNonUnit, subB, comm_ring.SubringZero.At(b.TermAs[RingOps[A]]("field_ring(F)"), B)))
				x, member := b.ObtainAs[A](
					"a nonzero member x of p",
					"∃x:A. x ∈ p ∧ x ≠ F.zero",
					BySets(nonzero, zeroIn))
				sent := b.Have(
					"σ(x) lies in the centre and is not zero, y sending it to x and zero to zero",
					"σ(x) ∈ «centre»(C) ∧ σ(x) ≠ F.zero",
					BySets(member, pIs, carried, undoes.At(x), ring_homomorphism.MapZero.Read(hom)))
				b.Show(
					"the pullback of the centre is p, and the centre is a nonzero prime ideal of C",
					BySets(pIs, undoes, carried, prime, sent))
			})
		a.Otherwise(
			"y does not carry C into V: the centre on C is C, which pulls back to B, and p is B",
			func(b *Argument, notCarried Fact) {
				pIs := b.Have(
					"p is B",
					"p = B",
					By(Normalized, carries, notCarried))
				b.Show(
					"the pullback of C is B",
					BySets(pIs, undoes, notCarried))
			})
	}),
})}

// overlapCentre — on a localization D of a ring C at an element s that a ring homomorphism y fixes, with the inverse u of s also fixed, the centre of y at a valuation ring V is the ideal its centre on C spans: y carries D into V when it carries C there and u lies in V, D being the least subring holding C and u; then the centre on D is a prime ideal, the span of its trace on C (RingAwaySpanOfContraction); otherwise the centre on D is D, and the span holds one, as u s with s a non-unit of V in C when y carries C into V, or as a member of C when it does not.
var overlapCentre = overlapCentreThm{family.Add(registry.ProofEntry{
	Name: "overlapCentre",
	Key:  "prop_92febda8c1c175e6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V C D:set(A). ∀s u:A. ∀y:(A → A).",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ x ∈ V ∨ F.inv(x) ∈ V",
			"subring(field_ring(F), C)",
			"s ∈ C ∧ u ∈ D ∧ s * u = F.one",
			"D = ring_away(field_ring(F), C, s)",
			"ring_homomorphism(«ringD», field_ring(F), y)",
			"y(s) = s ∧ y(u) = u",
		},
		Conclusion: "(image(y, C) ⊆ V ∧ u ∈ V ⇒ image(y, D) ⊆ V) ∧ " +
			"ideal_span(«ringD», «centre»(C)) = «centre»(D)",
		Abbrev: Abbrev{
			// The non-units of V.
			{Name: "nonUnits", Text: "{x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(F), V), x)}"},
			// The centre of y on a ring S: the members sent to non-units of V when y carries S into V, else S.
			{Name: "centre", Text: "λS:set(A). {c:A | c ∈ S ∧ (image(y, S) ⊆ V ⇒ y(c) ∈ «nonUnits»)}"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		V, C, D *Expr[Set[A]],
		s, u *Expr[A],
		y *Arrow[A, A],
		sub, valuation, subC, params, away, hom, fixes Fact,
	) {
		ring := field.RingOn.Read(F)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		ringD := a.TermAs[RingOps[A]]("«ringD»")
		parts := a.Conjuncts(
			params,
			"s lies in C",
			"u lies in D",
			"s u is one")
		fixed := a.Conjuncts(
			fixes,
			"y fixes s",
			"and u")
		ringOnD := ring_homomorphism.Source.Read(hom)
		inD := a.Have(
			"C lies in D, a subring of the field",
			"C ⊆ D ∧ subring(field_ring(F), D)",
			By(Normalized, away, subC, parts[0], ring, ring_away.RingAwaySubring.At(fieldRing, C, s)))
		members := a.Have(
			"s and u lie in the field",
			"s ∈ F.carrier ∧ u ∈ F.carrier",
			BySets(parts[0], parts[1], inD, comm_ring.SubringSubset.At(fieldRing, D)))
		inverse := a.Have(
			"s is not zero and u is its inverse",
			"s ≠ F.zero ∧ F.inv(s) = u",
			ByArith(F, members, parts[2], field.InvRightUniqueOn.Read(F).AsFact().At(s, u)))
		carriesD := a.Have(
			"when y carries C into V and u lies in V, it carries D into V: the "+
				"members of D it sends into V are a subring holding C and the inverse of s",
			"image(y, C) ⊆ V ∧ u ∈ V ⇒ image(y, D) ⊆ V",
			Derive(func(b *Argument) {
				given := b.Conjuncts(
					b.Assume(),
					"y carries C into V",
					"u lies in V")
				preimage := b.TermAs[Set[A]]("preimage_on(D, y, V)")
				subring := b.Have(
					"the members of D that y sends into V are a subring of the field",
					"subring(field_ring(F), preimage_on(D, y, V))",
					By(
						hom,
						sub,
						inD,
						comm_ring.SubringSubset.At(fieldRing, D),
						At(ring_homomorphism.RingMapPreimageSubring, ringD, fieldRing, y, V),
						comm_ring.SubringOfRestrict.At(fieldRing, D, preimage)))
				holds := b.Have(
					"they hold C and the inverse of s, which is u",
					"C ⊆ preimage_on(D, y, V) ∧ F.inv(s) ∈ preimage_on(D, y, V)",
					BySets(given[0], given[1], inD, inverse, parts[1], fixed[1]))
				least := b.Have(
					"so they hold D, C with s inverted",
					"D ⊆ preimage_on(D, y, V)",
					By(
						Normalized,
						subring,
						holds,
						members,
						inverse,
						away,
						ring_away.RingAwayLeast.Read(F).AsFact().At(C, preimage, s)))
				b.Show(
					"and y carries D into V",
					BySets(least))
			}))
		sInD := a.Have(
			"s lies in D",
			"s ∈ D",
			BySets(parts[0], inD))
		localization := a.Have(
			"D is C with s inverted inside D as well",
			"D = ring_away(«ringD», C, s)",
			By(
				Normalized,
				away,
				ring,
				inD,
				sInD,
				parts[1],
				parts[2],
				ring_away.RingAwayInSubring.At(fieldRing, D, C, s, u)))
		spanIdeal := a.Have(
			"the span of the centre on C is an ideal of D",
			"ring_ideal(«ringD», ideal_span(«ringD», «centre»(C)))",
			By(
				ringOnD,
				a.Have(
					"the centre on C lies in C, and so in D",
					"«centre»(C) ⊆ D",
					BySets(inD)),
				ring_ideal.SpanIdeal.Read(ringOnD).At(a.TermAs[Set[A]]("«centre»(C)"))))
		spanEq := a.Have(
			"the span of the centre on C is the centre on D",
			"ideal_span(«ringD», «centre»(C)) = «centre»(D)",
			Derive(func(e *Argument) {
				e.Cases(e.Term("image(y, D) ⊆ V"))
				e.When(
					"y carries D into V: its centre on D is a prime ideal, the span of its trace on C",
					func(b *Argument, carried Fact) {
						centreD := b.Have(
							"the centre on D is the preimage of the non-units of V",
							"«centre»(D) = preimage_on(D, y, «nonUnits»)",
							BySets(carried))
						prime := b.Have(
							"which is a prime ideal of D",
							"prime_ideal(«ringD», «centre»(D))",
							By(centreD, Read(valuation_ring.ValuationCentrePrime, F).At(V, D, y), sub, valuation, hom, carried))
						trace := b.Have(
							"y carries C into V as well, and the centre on C is the trace of that on D",
							"«centre»(C) = C ∩ «centre»(D)",
							BySets(carried, inD))
						ideal := b.Have(
							"so it is an ideal of D",
							"ring_ideal(«ringD», «centre»(D))",
							By(prime, ring_ideal.PrimeIdealIdeal.At(ringD, b.TermAs[Set[A]]("«centre»(D)"))))
						subring := b.Have(
							"C is a subring of D",
							"subring(«ringD», C)",
							By(subC, inD, comm_ring.SubringRestrict.At(fieldRing, C, D)))
						spanTrace := b.Have(
							"an ideal of D, the localization of C at s, is the span of its trace on C",
							"ideal_span(«ringD», C ∩ «centre»(D)) = «centre»(D)",
							By(
								ringOnD,
								subring,
								parts[0],
								parts[1],
								parts[2],
								localization,
								ideal,
								ring_away.RingAwaySpanOfContraction.At(ringD, C, s, u, b.TermAs[Set[A]]("«centre»(D)"))))
						b.Show(
							"which is the centre on C",
							Simp(Fwd(trace)),
							By(spanTrace))
					})
				e.Otherwise(
					"y does not carry D into V: its centre on D is D, and the span of the centre on C holds one",
					func(b *Argument, notCarried Fact) {
						whole := b.Have(
							"the centre on D is D",
							"«centre»(D) = D",
							BySets(notCarried))
						span := b.TermAs[Set[A]]("ideal_span(«ringD», «centre»(C))")
						oneIn := b.Have(
							"one lies in the span of the centre on C",
							"F.one ∈ ideal_span(«ringD», «centre»(C))",
							Derive(func(c *Argument) {
								c.Cases(c.Term("image(y, C) ⊆ V"))
								c.When(
									"y carries C into V: u is not in V, so s, which y fixes, is a "+
										"non-unit of V in the centre, and u s, which is one, lies in the span",
									func(d *Argument, carriedC Fact) {
										uOut := d.Have(
											"u does not lie in V",
											"u ∉ V",
											By(carriedC, notCarried, carriesD))
										sIn := d.Have(
											"s, which y fixes, lies in V",
											"s ∈ V",
											BySets(carriedC, parts[0], fixed[0]))
										sCentre := d.Have(
											"s is a non-unit of V, its inverse u not lying in V, so it lies in the centre on C",
											"s ∈ «centre»(C)",
											BySets(
												parts[0],
												fixed[0],
												sIn,
												uOut,
												inverse,
												Read(valuation_ring.SubringUnitInverse, F).At(V, s),
												sub))
										sSpan := d.Have(
											"and in its span",
											"s ∈ ideal_span(«ringD», «centre»(C))",
											BySets(sCentre, ring_ideal.SpanContains.At(ringD, d.TermAs[Set[A]]("«centre»(C)"))))
										commuted := d.Have(
											"u s is one",
											"u * s = F.one",
											ByArith(F, members, parts[2]))
										d.Show(
											"u s lies in the span, an ideal of D",
											By(spanIdeal, parts[1], commuted, sSpan, ring_ideal.IdealMul.At(ringD, span, u, s)))
									})
								c.Otherwise(
									"y does not carry C into V: the centre on C is C, which holds one",
									func(d *Argument, notCarriedC Fact) {
										oneCentre := d.Have(
											"one lies in C, which is the centre on C",
											"F.one ∈ «centre»(C)",
											BySets(notCarriedC, subC, comm_ring.SubringOne.At(fieldRing, C)))
										d.Show(
											"and so in its span",
											BySets(oneCentre, ring_ideal.SpanContains.At(ringD, d.TermAs[Set[A]]("«centre»(C)"))))
									})
							}))
						b.Show(
							"an ideal of D holding one is D",
							By(oneIn, spanIdeal, whole, ring_ideal.IdealOneIff.Read(ringOnD).At(span)))
					})
			}))
		a.Show(
			"y carries D into V when it carries C there and u lies in V, and the centres correspond",
			By(carriesD, spanEq))
	}),
})}

// LiftCentrePoint — the centre of a lift of a place centred at a closed point is a closed point over it: for a morphism f into U and a lift y of a place V to its source with y ∘ f.map the inclusion of the function field of U, the centres of y on the two chart rings of the source pull back to the ideals of P (ChartCentre); where y carries a chart ring into V its centre is a nonzero prime ideal, so maximal (ChartPrimeResidues); y carries one of them into V, where its centre is proper; and both centres span the centre of y on the overlap ring (overlapCentre), proper when both are, y then carrying the overlap ring into V.
var LiftCentrePoint = liftCentrePointThm{family.Add(registry.ProofEntry{
	Name: "LiftCentrePoint",
	Key:  "prop_a5c12fd91d418546",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)). " +
			"∀V:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀y:(A → A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"P ∈ etale_chart_points(«separableField», U)",
			"V ∈ «places»",
			"(fst(P) ≠ fst(U) ⇒ fst(U) ⊆ V) ∧ (fst(U) ⊆ V ⇒ fst(P) = fst(U) ∩ «nonUnits»)",
			"(snd(P) ≠ fst(snd(U)) ⇒ fst(snd(U)) ⊆ V) ∧ (fst(snd(U)) ⊆ V ⇒ snd(P) = fst(snd(U)) ∩ «nonUnits»)",
			"f ∈ «etaleSite».morphisms ∧ f.target = U ∧ y ∈ «placeLifts»(V, f.source) ∧ y ∘ f.map = «embed»",
		},
		Conclusion: "∃Q:prod(set(A), set(A)). " +
			"    Q ∈ etale_chart_points(«separableField», f.source) ∧ etale_point_image(f, Q) = P",
		Abbrev: Abbrev{
			// The non-units of V.
			{Name: "nonUnits", Text: "{x:A | " +
				"    x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), V), x)}"},
			// The inclusion of the function field of U in the ambient field, zero off it.
			{Name: "embed", Text: "normalize_on(etale_chart_field(«separableField», U), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
			// The centre of y on a ring S: the members sent to non-units of V when y carries S into V, else S.
			{Name: "centre", Text: "λS:set(A). {c:A | c ∈ S ∧ (image(y, S) ⊆ V ⇒ y(c) ∈ «nonUnits»)}"},
		},
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		P *Expr[etalePoint],
		V *Expr[Set[A]],
		f *Expr[etaleArrow],
		y *Arrow[A, A],
		isObject, isPoint, isPlace, firstChart, secondChart, lifted Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		F := a.TermAs[FieldOps[A]]("«separableField»")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		chart0 := a.TermAs[Set[A]]("«geometricChart0»")
		chart1 := a.TermAs[Set[A]]("«geometricChart1»")
		source := a.TermAs[etaleChart]("f.source")
		fMap := a.TermAs[Fun[A, A]]("f.map")
		inverse := a.TermAs[A]("X.ambient.inv(X.coordinate)")
		first := a.TermAs[Set[A]]("fst(f.source)")
		second := a.TermAs[Set[A]]("fst(snd(f.source))")
		overlap := a.TermAs[Set[A]]("snd(snd(f.source))")
		sourceField := a.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
		given := a.Conjuncts(
			lifted,
			"f is a morphism of the site",
			"into U",
			"y is a lift of V to the source of f",
			"y after the map of f is the inclusion of the function field of U")
		arrow := a.Conjuncts(
			a.Have(
				"the source of f is an object, and its map embeds the function field of U in that of the source",
				"f.source ∈ «etaleSite».objects ∧ "+
					"etale_chart_embedding(«separableField», «geometricChart0», «geometricChart1», f.source, U, f.map)",
				By(given[0], given[1], curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f))),
			"the source of f is an object",
			"its map is an embedding of function fields")
		embedding := a.Conjuncts(
			a.Unfolded(arrow[1], curve_etale_objects.EtaleChartEmbeddingDef),
			"the map is zero off the function field of U",
			"it is a ring homomorphism of the function fields",
			"it fixes the base's charts",
			"it carries the first chart ring of U into that of the source",
			"and the second into the second")
		ringsU := a.Conjuncts(
			GroupPremises(isObject, curve_etale_objects.PlaceChartRings.Read(x).At(U)),
			"the ambient field is a field",
			"the first chart ring of U is a subring",
			"the second chart ring of U is a subring",
			"the overlap ring of U is a subring",
			"the first chart ring of U holds the base's first chart",
			"the second chart ring of U holds the base's second chart",
			"the first chart ring of U lies in its overlap ring",
			"the second chart ring of U lies in its overlap ring",
			"t lies in the first chart ring of U",
			"its inverse lies in the second",
			"the two are inverse to one another",
			"the overlap ring of U is its first chart ring with t inverted",
			"and its second with the inverse of t inverted",
			"the function field of U is a subfield of the ambient field",
			"the function field of U holds its overlap ring")
		ringsW := a.Conjuncts(
			GroupPremises(arrow[0], curve_etale_objects.PlaceChartRings.Read(x).At(source)),
			"the ambient field is a field",
			"the first chart ring of the source is a subring",
			"the second chart ring of the source is a subring",
			"the overlap ring of the source is a subring",
			"the first chart ring of the source holds the base's first chart",
			"the second chart ring of the source holds the base's second chart",
			"the first chart ring of the source lies in its overlap ring",
			"the second chart ring of the source lies in its overlap ring",
			"t lies in the first chart ring of the source",
			"its inverse lies in the second",
			"the two are inverse to one another in the source",
			"the overlap ring of the source is its first chart ring with t inverted",
			"and its second with the inverse of t inverted",
			"the function field of the source is a subfield of the ambient field",
			"the function field of the source holds its overlap ring")
		lift := a.Conjuncts(
			a.Unfolded(given[2], curve_etale_objects.EtalePlaceLiftsDef),
			"y is zero off the function field of the source",
			"it is a ring homomorphism of the function field of the source",
			"it fixes the base's charts",
			"it carries one of the chart rings of the source into V")
		place := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"V is a place",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», V)",
					BySets(isPlace)),
				curve_etale_objects.EtalePlaceDef),
			"V is a subring of the ambient field",
			"of a nonzero member of the field or its inverse one lies in V",
			"and V holds one of the base's charts")
		centred := a.Conjuncts(
			GroupPremises(isPlace, arrow[0], given[2], PlaceLiftCentre.Read(x).At(V, source, y)),
			"V holds t or its inverse",
			"when V holds t, y carries the first chart ring of the source into V",
			"when V holds the inverse of t, y carries the second")
		base := a.Have(
			"t lies in the base's first chart and its inverse in the second",
			"X.coordinate ∈ «geometricChart0» ∧ X.ambient.inv(X.coordinate) ∈ «geometricChart1»",
			By(
				curveX.Closed,
				curveX.Subfield,
				curveX.Smooth,
				geometric_curve.GeometricCurveOverLine.Read(M).At(K, k, A0, A1, A01, t),
				At(
					lattice_pair.BiaffineDef.Inst[A](),
					a.TermAs[RingOps[A]]("restrict_ring(«geometricRing», «geometricOverlap»)"),
					chart0,
					chart1,
					t,
					a.TermAs[A]("«geometricFunctionField».inv(X.coordinate)"))))
		fixed := a.Have(
			"y fixes t and its inverse",
			"y(X.coordinate) = X.coordinate ∧ y(X.ambient.inv(X.coordinate)) = X.ambient.inv(X.coordinate)",
			BySets(base, lift[2]))
		undoes := a.Have(
			"y undoes the map of f on the function field of U, where the inclusion is the identity",
			"∀z:A. z ∈ etale_chart_field(«separableField», U) ⇒ y(f.map(z)) = z",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				member := b.Assume()
				b.Show(
					"y after the map of f is the inclusion",
					By(
						given[3],
						member,
						functions.NormalizeOnIn.At(
							b.TermAs[Set[A]]("etale_chart_field(«separableField», U)"),
							b.TermAs[A]("«separableField».zero"),
							b.TermAs[Fun[A, A]]("λa:A. a"),
							z),
						functions.ComposeApply))
			}))
		hom := a.Have(
			"y is a ring homomorphism on each subring of the function field of the source",
			Statement{
				Binders: "∀S:set(A).",
				Hypotheses: []string{
					"subring(field_ring(«separableField»), S)",
					"S ⊆ etale_chart_field(«separableField», f.source)",
				},
				Conclusion: "ring_homomorphism(restrict_ring(field_ring(«separableField»), S), " +
					"    field_ring(«separableField»), " +
					"    y)",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[A]]("S")
				inside := b.Conjuncts(
					b.Assume(),
					"S is a subring of the ambient field",
					"inside the function field of the source")
				b.Show(
					"the restriction of y to S",
					By(
						lift[1],
						inside[0],
						inside[1],
						comm_ring.SubringRestrict.At(fieldRing, S, sourceField),
						ring_homomorphism.RingHomRestrictSource.At(
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(«separableField»), etale_chart_field(«separableField», f.source))"),
							fieldRing,
							y,
							S),
						module_record.RestrictRingTwice.At(fieldRing, sourceField, S)))
			}))
		nonzero := a.Conjuncts(
			GroupPremises(isObject, isPoint, curve_etale_objects.PointIdealsNonzero.Read(x).At(U, P)),
			"the first ideal of P is not zero",
			"the second ideal of P is not zero")
		firstParts := a.Conjuncts(
			firstChart,
			"when P lies on the first chart V holds its ring",
			"and the non-units of V there are the first ideal of P")
		secondParts := a.Conjuncts(
			secondChart,
			"when P lies on the second chart V holds its ring",
			"and the non-units of V there are the second ideal of P")
		pullFirst := a.Conjuncts(
			GroupPremises(
				place[0],
				place[1],
				ringsU[1],
				a.Have(
					"y is a ring homomorphism on the first chart ring of the source",
					"ring_homomorphism(restrict_ring(field_ring(«separableField»), fst(f.source)), "+
						"    field_ring(«separableField»), "+
						"    y)",
					BySets(ringsW[1], ringsW[6], ringsW[14], hom.At(first))),
				a.Have(
					"y undoes the map of f on the first chart ring of U, which it carries into that of the source",
					"∀z:A. z ∈ fst(U) ⇒ f.map(z) ∈ fst(f.source) ∧ y(f.map(z)) = z",
					BySets(undoes, embedding[3], ringsU[6], ringsU[14])),
				firstParts[1],
				a.Have(
					"when P lies on the first chart, V holds t, and y "+
						"carries the first chart ring of the source into V",
					"fst(P) ≠ fst(U) ⇒ image(y, fst(f.source)) ⊆ V",
					BySets(firstParts[0], ringsU[8], centred[1])),
				nonzero[0],
				Read(ChartCentre, ringsU[0]).At(
					V, a.TermAs[Set[A]]("fst(U)"), first, a.TermAs[Set[A]]("fst(P)"), fMap, y)),
			"the centre on the first chart ring of the source pulls back to the first ideal of P",
			"where y carries that ring into V the centre is a nonzero prime ideal of it")
		pullSecond := a.Conjuncts(
			GroupPremises(
				place[0],
				place[1],
				ringsU[2],
				a.Have(
					"y is a ring homomorphism on the second chart ring of the source",
					"ring_homomorphism(restrict_ring(field_ring(«separableField»), fst(snd(f.source))), "+
						"    field_ring(«separableField»), "+
						"    y)",
					BySets(ringsW[2], ringsW[7], ringsW[14], hom.At(second))),
				a.Have(
					"y undoes the map of f on the second chart ring of U, which it carries into that of the source",
					"∀z:A. z ∈ fst(snd(U)) ⇒ f.map(z) ∈ fst(snd(f.source)) ∧ y(f.map(z)) = z",
					BySets(undoes, embedding[4], ringsU[7], ringsU[14])),
				secondParts[1],
				a.Have(
					"when P lies on the second chart, V holds the inverse of "+
						"t, and y carries the second chart ring of the source into V",
					"snd(P) ≠ fst(snd(U)) ⇒ image(y, fst(snd(f.source))) ⊆ V",
					BySets(secondParts[0], ringsU[9], centred[2])),
				nonzero[1],
				Read(ChartCentre, ringsU[0]).At(
					V,
					a.TermAs[Set[A]]("fst(snd(U))"),
					second,
					a.TermAs[Set[A]]("snd(P)"),
					fMap,
					y)),
			"the centre on the second chart ring of the source pulls back to the second ideal of P",
			"where y carries that ring into V the centre is a nonzero prime ideal of it")
		inAmbient := a.Have(
			"the function field of the source lies in the ambient field",
			"etale_chart_field(«separableField», f.source) ⊆ «separableField».carrier",
			By(ringsW[13], At(field.SubfieldDef.Inst[A](), F, sourceField)))
		members := a.Have(
			"t and its inverse lie in the ambient field",
			"X.coordinate ∈ «separableField».carrier ∧ X.ambient.inv(X.coordinate) ∈ «separableField».carrier",
			BySets(ringsW[8], ringsW[9], ringsW[6], ringsW[7], ringsW[14], inAmbient))
		commuted := a.Have(
			"the inverse of t times t is one",
			"X.ambient.inv(X.coordinate) * X.coordinate = «separableField».one",
			ByArith(ringsU[0], members, ringsW[10]))
		homD := a.Have(
			"y is a ring homomorphism on the overlap ring of the source",
			"ring_homomorphism(restrict_ring(field_ring(«separableField»), snd(snd(f.source))), "+
				"    field_ring(«separableField»), "+
				"    y)",
			By(ringsW[3], ringsW[14], hom.At(overlap)))
		spanFirst := a.Conjuncts(
			GroupPremises(
				place[0],
				place[1],
				ringsW[1],
				a.Have(
					"t lies in the first chart ring of the source, its "+
						"inverse in the overlap ring, and their product is one",
					"X.coordinate ∈ fst(f.source) ∧ "+
						"X.ambient.inv(X.coordinate) ∈ snd(snd(f.source)) ∧ "+
						"X.coordinate * X.ambient.inv(X.coordinate) = «separableField».one",
					BySets(ringsW[8], ringsW[9], ringsW[7], ringsW[10])),
				ringsW[11],
				homD,
				fixed,
				Read(overlapCentre, ringsU[0]).At(V, first, overlap, t, inverse, y)),
			"when y carries the first chart ring into V and V holds "+
				"the inverse of t, y carries the overlap ring into V",
			"the centre on the first chart ring spans the centre on the overlap ring")
		spanSecond := a.Conjuncts(
			GroupPremises(
				place[0],
				place[1],
				ringsW[2],
				a.Have(
					"the inverse of t lies in the second chart ring of the "+
						"source, t in the overlap ring, and their product is one",
					"X.ambient.inv(X.coordinate) ∈ fst(snd(f.source)) ∧ "+
						"X.coordinate ∈ snd(snd(f.source)) ∧ "+
						"X.ambient.inv(X.coordinate) * X.coordinate = «separableField».one",
					BySets(ringsW[9], ringsW[8], ringsW[6], commuted)),
				ringsW[12],
				homD,
				fixed,
				Read(overlapCentre, ringsU[0]).At(V, second, overlap, inverse, t, y)),
			"when y carries the second chart ring into V and V holds t, y carries the overlap ring into V",
			"the centre on the second chart ring spans the centre on the overlap ring")
		oneOut := a.Have(
			"one is a unit of V, and y sends one to one",
			"«separableField».one ∉ «nonUnits» ∧ y(«separableField».one) = «separableField».one",
			By(
				place[0],
				place[1],
				Read(valuation_ring.ValuationNonUnitsPrime, ringsU[0]).At(V),
				ring_ideal.PrimeIdealProper.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), V)"),
					a.TermAs[Set[A]]("«nonUnits»")),
				ring_homomorphism.MapOne.Read(lift[1])))
		closedFirst := a.Have(
			"the centre on the first chart ring is that ring or a maximal ideal of it",
			"«centre»(fst(f.source)) = fst(f.source) ∨ "+
				"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(f.source)), "+
				"    «centre»(fst(f.source)))",
			Derive(func(b *Argument) {
				b.Cases(b.Term("image(y, fst(f.source)) ⊆ V"))
				b.When(
					"y carries the ring into V: the centre is a nonzero prime ideal of a chart ring, so maximal",
					func(c *Argument, carried Fact) {
						c.Show(
							"a nonzero prime ideal of a chart ring of an object is maximal",
							By(
								carried,
								pullFirst[1],
								arrow[0],
								curve_etale_objects.ChartPrimeResidues.Read(x).At(
									source, c.TermAs[Set[A]]("«centre»(fst(f.source))"))))
					})
				b.Otherwise(
					"y does not carry the ring into V: the centre is the ring",
					func(c *Argument, notCarried Fact) {
						c.Show(
							"the centre is the whole ring, y not carrying it into V",
							BySets(notCarried))
					})
			}))
		closedSecond := a.Have(
			"the centre on the second chart ring is that ring or a maximal ideal of it",
			"«centre»(fst(snd(f.source))) = fst(snd(f.source)) ∨ "+
				"maximal_ideal(restrict_ring(field_ring(«separableField»), fst(snd(f.source))), "+
				"    «centre»(fst(snd(f.source))))",
			Derive(func(b *Argument) {
				b.Cases(b.Term("image(y, fst(snd(f.source))) ⊆ V"))
				b.When(
					"y carries the ring into V: the centre is a nonzero prime ideal of a chart ring, so maximal",
					func(c *Argument, carried Fact) {
						c.Show(
							"a nonzero prime ideal of a chart ring of an object is maximal",
							By(
								carried,
								pullSecond[1],
								arrow[0],
								curve_etale_objects.ChartPrimeResidues.Read(x).At(
									source, c.TermAs[Set[A]]("«centre»(fst(snd(f.source)))"))))
					})
				b.Otherwise(
					"y does not carry the ring into V: the centre is the ring",
					func(c *Argument, notCarried Fact) {
						c.Show(
							"the centre is the whole ring, y not carrying it into V",
							BySets(notCarried))
					})
			}))
		notWhole := a.Have(
			"y carries one of the chart rings into V, where its centre leaves out one",
			"¬(«centre»(fst(f.source)) = fst(f.source) ∧ «centre»(fst(snd(f.source))) = fst(snd(f.source)))",
			BySets(
				lift[3],
				oneOut,
				ringsW[1],
				ringsW[2],
				comm_ring.SubringOne.At(fieldRing, first),
				comm_ring.SubringOne.At(fieldRing, second)))
		properSpan := a.Have(
			"when both centres are proper, y carries both chart rings, so "+
				"the overlap ring, into V, and one is not in the centre there",
			Statement{
				Hypotheses: []string{
					"«centre»(fst(f.source)) ≠ fst(f.source)",
					"«centre»(fst(snd(f.source))) ≠ fst(snd(f.source))",
				},
				Conclusion: "«separableField».one ∉ " +
					"ideal_span(restrict_ring(field_ring(«separableField»), snd(snd(f.source))), " +
					"    «centre»(fst(f.source)))",
			},
			Derive(func(b *Argument) {
				both := b.Assume()
				carried := b.Have(
					"a centre that is proper is that of a ring y carries into V",
					"image(y, fst(f.source)) ⊆ V ∧ image(y, fst(snd(f.source))) ⊆ V",
					BySets(both))
				inverseIn := b.Have(
					"so V holds the inverse of t, which y fixes",
					"X.ambient.inv(X.coordinate) ∈ V",
					BySets(carried, ringsW[9], fixed))
				overlapCarried := b.Have(
					"and y carries the overlap ring into V",
					"image(y, snd(snd(f.source))) ⊆ V",
					By(carried, inverseIn, spanFirst[0]))
				oneOutside := b.Have(
					"the centre on the overlap ring leaves out one, which y sends to a unit of V",
					"«separableField».one ∉ «centre»(snd(snd(f.source)))",
					BySets(overlapCarried, oneOut))
				b.Show(
					"and it is the span of the centre on the first chart ring",
					By(spanFirst[1], oneOutside))
			}))
		closedPoint := a.Have(
			"the pair of centres is a closed point of the source",
			"curve_closed_point(field_ring(«separableField»), "+
				"    fst(f.source), "+
				"    fst(snd(f.source)), "+
				"    snd(snd(f.source)), "+
				"    («centre»(fst(f.source)), «centre»(fst(snd(f.source)))))",
			Unfold(smooth_curve.CurveClosedPointDef),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConjAll(
				Case(
					"on the first chart ring it is the ring or a maximal ideal",
					By(closedFirst)),
				Case(
					"on the second chart ring it is the ring or a maximal ideal",
					By(closedSecond)),
				Case(
					"it is not the whole ring on both",
					By(notWhole)),
				Case(
					"the two centres span one ideal of the overlap ring, the centre there",
					By(spanFirst[1], spanSecond[1])),
				Case(
					"which is proper when both centres are",
					By(properSpan))))
		over := a.Have(
			"its image under f is P, the centres pulling back to the ideals of P",
			"etale_point_image(f, («centre»(fst(f.source)), «centre»(fst(snd(f.source))))) = P",
			Unfold(curve_etale_objects.EtalePointImageDef),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(given[1], pullFirst[0], pullSecond[0], pairs.PairEta.At(P)))
		a.Take(a.TermAs[etalePoint]("(«centre»(fst(f.source)), «centre»(fst(snd(f.source))))"))
		a.Show(
			"the pair of centres is a closed point of the source over P",
			BySets(closedPoint, over, curve_etale_objects.EtaleChartPointsDef.At(F, source)))
	}),
})}
