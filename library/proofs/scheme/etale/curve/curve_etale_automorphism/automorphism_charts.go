// automorphism_charts.go — the image of an object of the étale site under
// a chart automorphism of a biaffine base is an object: the image triple
// is biaffine at the base's parameter, and its chart rings are towers over
// the base's charts, the base change of the towers along the automorphism.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartBiaffineImage — A chart automorphism of a base biaffine at t carries a triple biaffine at t whose chart rings hold the base's charts to a triple biaffine at t: the automorphism keeps t and its inverse inside the base's overlap ring, which each image chart inverts, so the image of each chart with t, or its inverse, inverted is the image chart with the same element inverted, and that is the image of the overlap ring.
var ChartBiaffineImage = chartBiaffineImageThm{family.Add(registry.ProofEntry{
	Name: "ChartBiaffineImage",
	Key:  "prop_52d7e5924be25d3f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁ B₀ B₁ B₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"B₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), B₀₁), B₀, B₁, t, F.inv(t))",
			"A₀ ⊆ B₀",
			"A₁ ⊆ B₁",
		},
		Conclusion: "biaffine(restrict_ring(field_ring(F), image(permutation_map(p), B₀₁)), " +
			"    image(permutation_map(p), B₀), " +
			"    image(permutation_map(p), B₁), " +
			"    t, " +
			"    F.inv(t))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01, B0, B1, B01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			baseIn, base, automorphism, tripleIn, triple, firstHeld, secondHeld Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			inverse := a.TermAs[A]("F.inv(t)")
			imageOverlap := a.TermAs[Set[A]]("image(permutation_map(p), B₀₁)")
			imageFirst := a.TermAs[Set[A]]("image(permutation_map(p), B₀)")
			imageSecond := a.TermAs[Set[A]]("image(permutation_map(p), B₁)")
			awayIn := ring_away.RingAwayInSubring.Inst[A]()
			kept := a.Have(
				"a chart automorphism is a ring automorphism that keeps the base's three rings",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁ ∧ "+
					"image(permutation_map(p), A₀₁) = A₀₁",
				By(
					automorphism,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						a.TermAs[FieldOps[A]]("F"),
						A0,
						A1,
						A01,
						sigma)))
			rings := a.Have(
				"in each triple the charts lie in the overlap ring, and the three rings are subrings of the field",
				"A₀ ⊆ A₀₁ ∧ "+
					"A₁ ⊆ A₀₁ ∧ "+
					"subring(field_ring(F), A₀₁) ∧ "+
					"subring(field_ring(F), A₀) ∧ "+
					"subring(field_ring(F), A₁) ∧ "+
					"B₀ ⊆ B₀₁ ∧ "+
					"B₁ ⊆ B₀₁ ∧ "+
					"subring(field_ring(F), B₀₁) ∧ "+
					"subring(field_ring(F), B₀) ∧ "+
					"subring(field_ring(F), B₁)",
				By(
					baseIn,
					base,
					tripleIn,
					triple,
					invertible_lattice_pair.ChartRingsInField.Read(F).At(A0, A1, A01, t),
					invertible_lattice_pair.ChartRingsInField.Read(F).At(B0, B1, B01, t)))
			parameters := a.Have(
				"t lies in the first charts and its inverse in the second",
				"t ∈ A₀ ∧ F.inv(t) ∈ A₁ ∧ t * F.inv(t) = F.one",
				By(
					base,
					At(
						lattice_pair.BiaffineDef.Inst[A](),
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₀₁)"),
						A0,
						A1,
						t,
						inverse)))
			glue := a.Have(
				"each overlap ring is each of its charts with t, or its inverse, inverted",
				"A₀₁ = ring_away(restrict_ring(field_ring(F), A₀₁), A₀, t) ∧ "+
					"A₀₁ = ring_away(restrict_ring(field_ring(F), A₀₁), A₁, F.inv(t)) ∧ "+
					"B₀₁ = ring_away(restrict_ring(field_ring(F), B₀₁), B₀, t) ∧ "+
					"B₀₁ = ring_away(restrict_ring(field_ring(F), B₀₁), B₁, F.inv(t))",
				By(
					base,
					triple,
					At(
						lattice_pair.BiaffineDef.Inst[A](),
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₀₁)"),
						A0,
						A1,
						t,
						inverse),
					At(
						lattice_pair.BiaffineDef.Inst[A](),
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), B₀₁)"),
						B0,
						B1,
						t,
						inverse)))
			members := a.Have(
				"t and its inverse lie in the field and in both overlap rings",
				"t ∈ F.carrier ∧ F.inv(t) ∈ F.carrier ∧ t ∈ A₀₁ ∧ F.inv(t) ∈ A₀₁ ∧ t ∈ B₀₁ ∧ F.inv(t) ∈ B₀₁",
				BySets(parameters, rings, baseIn, firstHeld, secondHeld))
			units := a.Have(
				"t and its inverse are nonzero, and each is the inverse of the other",
				"t ≠ F.zero ∧ F.inv(t) ≠ F.zero ∧ F.inv(t) * t = F.one ∧ F.inv(F.inv(t)) = t",
				ByArith(members, parameters, At(field.InvEqZeroOn.Read(F), t), At(field.InvInvOn.Read(F), t)))
			inField := a.Have(
				"inverting t or its inverse inside an overlap ring is inverting it inside the field",
				"A₀₁ = ring_away(field_ring(F), A₀, t) ∧ "+
					"A₀₁ = ring_away(field_ring(F), A₁, F.inv(t)) ∧ "+
					"B₀₁ = ring_away(field_ring(F), B₀, t) ∧ "+
					"B₀₁ = ring_away(field_ring(F), B₁, F.inv(t))",
				By(
					Normalized,
					field.RingOn.Read(F),
					members,
					parameters,
					glue,
					rings,
					units,
					At(awayIn, fieldRing, A01, A0, t, inverse),
					At(awayIn, fieldRing, A01, A1, inverse, t),
					At(awayIn, fieldRing, B01, B0, t, inverse),
					At(awayIn, fieldRing, B01, B1, inverse, t)))
			moved := a.Have(
				"the automorphism moves t and its inverse inside the base's overlap ring",
				"permutation_map(p, t) ∈ A₀₁ ∧ permutation_map(p, F.inv(t)) ∈ A₀₁",
				By(
					kept,
					members,
					symmetric_group.PermutationImageMember.At(p, A01, a.TermAs[A]("permutation_map(p, t)")),
					symmetric_group.PermutationImageMember.At(p, A01, a.TermAs[A]("permutation_map(p, F.inv(t))")),
					At(symmetric_group.MapInverse.Inst[A](), p, t),
					At(symmetric_group.MapInverse.Inst[A](), p, inverse)))
			images := a.Have(
				"the images of the triple's rings are subrings",
				"subring(field_ring(F), image(permutation_map(p), B₀₁)) ∧ "+
					"subring(field_ring(F), image(permutation_map(p), B₀)) ∧ "+
					"subring(field_ring(F), image(permutation_map(p), B₁))",
				By(
					kept,
					rings,
					ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma),
					ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, B01),
					ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, B0),
					ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, B1)))
			inclusions := a.Have(
				"the image of each chart lies in the image of the overlap ring",
				"image(permutation_map(p), B₀) ⊆ image(permutation_map(p), B₀₁) ∧ "+
					"image(permutation_map(p), B₁) ⊆ image(permutation_map(p), B₀₁)",
				By(rings, set_image.ImageSubset.At(sigma, B0, B01), set_image.ImageSubset.At(sigma, B1, B01)))
			held := a.Have(
				"t and its inverse lie in the images of the triple's charts: their "+
					"preimages lie in the base's charts, which the automorphism keeps",
				"t ∈ image(permutation_map(p), B₀) ∧ "+
					"F.inv(t) ∈ image(permutation_map(p), B₁) ∧ "+
					"t ∈ image(permutation_map(p), B₀₁) ∧ "+
					"F.inv(t) ∈ image(permutation_map(p), B₀₁)",
				BySets(
					kept,
					parameters,
					rings,
					firstHeld,
					secondHeld,
					symmetric_group.PermutationImageMember.At(p, A0, t),
					symmetric_group.PermutationImageMember.At(p, B0, t),
					symmetric_group.PermutationImageMember.At(p, B01, t),
					symmetric_group.PermutationImageMember.At(p, A1, inverse),
					symmetric_group.PermutationImageMember.At(p, B1, inverse),
					symmetric_group.PermutationImageMember.At(p, B01, inverse)))
			guards := a.Have(
				"so the moved elements lie in the base's charts with t, or its inverse, "+
					"inverted, and t and its inverse in the image of the overlap ring",
				"permutation_map(p, F.inv(t)) ∈ ring_away(field_ring(F), A₀, t) ∧ "+
					"F.inv(t) ∈ image(permutation_map(p), ring_away(field_ring(F), B₀, t)) ∧ "+
					"permutation_map(p, F.inv(F.inv(t))) ∈ ring_away(field_ring(F), A₁, F.inv(t)) ∧ "+
					"F.inv(F.inv(t)) ∈ image(permutation_map(p), ring_away(field_ring(F), B₁, F.inv(t)))",
				By(Normalized, moved, held, inField, units))
			natural := a.Have(
				"the automorphism carries each chart with t, or its inverse, inverted "+
					"to the image chart with the image of t, or of its inverse, inverted",
				"image(permutation_map(p), ring_away(field_ring(F), B₀, t)) = "+
					"ring_away(field_ring(F), image(permutation_map(p), B₀), permutation_map(p, t)) ∧ "+
					"image(permutation_map(p), ring_away(field_ring(F), B₁, F.inv(t))) = "+
					"ring_away(field_ring(F), image(permutation_map(p), B₁), permutation_map(p, F.inv(t)))",
				By(
					kept,
					rings,
					members,
					comm_ring.SubringSubset.At(fieldRing, B0),
					comm_ring.SubringSubset.At(fieldRing, B1),
					ring_away.RingAwayImage.At(fieldRing, fieldRing, sigma, B0, t),
					ring_away.RingAwayImage.At(fieldRing, fieldRing, sigma, B1, inverse)))
			ambient := a.TermAs[FieldOps[A]]("F")
			hom := a.Have(
				"the automorphism is a ring homomorphism of the field",
				"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p))",
				By(kept, ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma)))
			product := a.Have(
				"the images of t and of its inverse lie in the field and multiply to one",
				"permutation_map(p, t) ∈ F.carrier ∧ "+
					"permutation_map(p, F.inv(t)) ∈ F.carrier ∧ "+
					"permutation_map(p, t) * permutation_map(p, F.inv(t)) = F.one",
				By(
					members,
					parameters,
					ring_homomorphism.MapIn.Read(hom).AsFact().At(t),
					ring_homomorphism.MapIn.Read(hom).AsFact().At(inverse),
					ring_homomorphism.MapMul.Read(hom).AsFact().At(t, inverse),
					ring_homomorphism.MapOne.Read(hom)))
			nonzero := a.Have(
				"so they are nonzero",
				"permutation_map(p, t) ≠ F.zero ∧ permutation_map(p, F.inv(t)) ≠ F.zero",
				ByArith(F, product))
			imageMembers := a.Have(
				"and they lie in the image charts",
				"permutation_map(p, t) ∈ image(permutation_map(p), B₀) ∧ "+
					"permutation_map(p, F.inv(t)) ∈ image(permutation_map(p), B₁)",
				BySets(
					parameters,
					firstHeld,
					secondHeld,
					set_image.FunInImage.At(sigma, B0, t),
					set_image.FunInImage.At(sigma, B1, inverse)))
			inverses := a.Have(
				"the automorphism carries the inverse of t, and of its inverse, to the inverse of the image",
				"F.inv(permutation_map(p, t)) = permutation_map(p, F.inv(t)) ∧ "+
					"F.inv(permutation_map(p, F.inv(t))) = permutation_map(p, F.inv(F.inv(t)))",
				By(
					F,
					hom,
					members,
					ring_homomorphism.FieldHomomorphismMapInv.At(ambient, ambient, sigma, t),
					ring_homomorphism.FieldHomomorphismMapInv.At(ambient, ambient, sigma, inverse)))
			baseInImages := a.Have(
				"the base's charts, their own images, lie in the images of the triple's charts",
				"A₀ ⊆ image(permutation_map(p), B₀) ∧ A₁ ⊆ image(permutation_map(p), B₁)",
				BySets(kept, firstHeld, secondHeld))
			awayFirst := a.TermAs[Set[A]]("ring_away(field_ring(F), image(permutation_map(p), B₀), t)")
			awaySecond := a.TermAs[Set[A]]("ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))")
			awaySubrings := a.Have(
				"each image chart with t, or its inverse, inverted is a subring "+
					"holding the image chart and the inverse of the inverted element",
				"image(permutation_map(p), B₀) ⊆ ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"subring(field_ring(F), ring_away(field_ring(F), image(permutation_map(p), B₀), t)) ∧ "+
					"F.inv(t) ∈ ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"image(permutation_map(p), B₁) ⊆ "+
					"ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t)) ∧ "+
					"subring(field_ring(F), ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))) ∧ "+
					"F.inv(F.inv(t)) ∈ ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))",
				By(
					field.RingOn.Read(F),
					images,
					held,
					members,
					parameters,
					units,
					At(ring_away.RingAwaySubring.Inst[A](), fieldRing, imageFirst, t),
					At(ring_away.RingAwaySubring.Inst[A](), fieldRing, imageSecond, inverse)))
			baseInAway := a.Have(
				"so they hold the base's charts",
				"A₀ ⊆ ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"A₁ ⊆ ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))",
				BySets(awaySubrings, baseInImages))
			mono := a.Have(
				"and the base's charts with t, or its inverse, inverted, the least such subrings",
				"ring_away(field_ring(F), A₀, t) ⊆ ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"ring_away(field_ring(F), A₁, F.inv(t)) ⊆ "+
					"ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))",
				By(
					awaySubrings,
					baseInAway,
					members,
					units,
					At(ring_away.RingAwayLeast.Read(F), A0, awayFirst, t),
					At(ring_away.RingAwayLeast.Read(F), A1, awaySecond, inverse)))
			inverted := a.Have(
				"so the inverse of the image of t, or of its inverse, "+
					"lies in the image chart with t, or its inverse, inverted",
				"F.inv(permutation_map(p, t)) ∈ ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"F.inv(permutation_map(p, F.inv(t))) ∈ "+
					"ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))",
				BySets(inverses, guards, mono))
			sameAway := a.Have(
				"a subring with u inverted is the subring with v inverted when "+
					"the inverse of each lies in the subring with the other inverted",
				Statement{
					Binders: "∀C:set(A). ∀u v:A.",
					Hypotheses: []string{
						"subring(field_ring(F), C)",
						"u ∈ C",
						"v ∈ C",
						"u ≠ F.zero",
						"v ≠ F.zero",
						"F.inv(u) ∈ ring_away(field_ring(F), C, v)",
						"F.inv(v) ∈ ring_away(field_ring(F), C, u)",
					},
					Conclusion: "ring_away(field_ring(F), C, u) = ring_away(field_ring(F), C, v)",
				},
				Derive(func(b *Argument) {
					C := b.FixAs[Set[A]]("C")
					u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
					given := b.Assume()
					inField := b.Have(
						"u and v lie in the field",
						"u ∈ F.carrier ∧ v ∈ F.carrier",
						BySets(given, comm_ring.SubringSubset.At(fieldRing, C)))
					rings := b.Have(
						"each is a subring holding C",
						"C ⊆ ring_away(field_ring(F), C, u) ∧ "+
							"subring(field_ring(F), ring_away(field_ring(F), C, u)) ∧ "+
							"C ⊆ ring_away(field_ring(F), C, v) ∧ "+
							"subring(field_ring(F), ring_away(field_ring(F), C, v))",
						By(
							field.RingOn.Read(F),
							given,
							At(ring_away.RingAwaySubring.Inst[A](), fieldRing, C, u),
							At(ring_away.RingAwaySubring.Inst[A](), fieldRing, C, v)))
					into := b.Have(
						"the subring with u inverted lies in the one with v inverted",
						"ring_away(field_ring(F), C, u) ⊆ ring_away(field_ring(F), C, v)",
						By(
							given,
							inField,
							rings,
							At(ring_away.RingAwayLeast.Read(F), C, b.TermAs[Set[A]]("ring_away(field_ring(F), C, v)"), u)))
					back := b.Have(
						"and the other way round",
						"ring_away(field_ring(F), C, v) ⊆ ring_away(field_ring(F), C, u)",
						By(
							given,
							inField,
							rings,
							At(ring_away.RingAwayLeast.Read(F), C, b.TermAs[Set[A]]("ring_away(field_ring(F), C, u)"), v)))
					b.Show(
						"the two inclusions",
						BySets(into, back))
				}))
			awayImages := a.Have(
				"so the image of each chart with t, or its inverse, inverted is the image chart with it inverted",
				"image(permutation_map(p), ring_away(field_ring(F), B₀, t)) = "+
					"ring_away(field_ring(F), image(permutation_map(p), B₀), t) ∧ "+
					"image(permutation_map(p), ring_away(field_ring(F), B₁, F.inv(t))) = "+
					"ring_away(field_ring(F), image(permutation_map(p), B₁), F.inv(t))",
				By(
					natural,
					images,
					held,
					units,
					nonzero,
					imageMembers,
					guards,
					inverted,
					sameAway.At(imageFirst, t, a.TermAs[A]("permutation_map(p, t)")),
					sameAway.At(imageSecond, inverse, a.TermAs[A]("permutation_map(p, F.inv(t))"))))
			overlapAway := a.Have(
				"so the image of the overlap ring is each image chart with t, or its inverse, inverted inside it",
				"image(permutation_map(p), B₀₁) = "+
					"ring_away(restrict_ring(field_ring(F), image(permutation_map(p), B₀₁)), "+
					"    image(permutation_map(p), B₀), "+
					"    t) ∧ "+
					"image(permutation_map(p), B₀₁) = "+
					"ring_away(restrict_ring(field_ring(F), image(permutation_map(p), B₀₁)), "+
					"    image(permutation_map(p), B₁), "+
					"    F.inv(t))",
				By(
					field.RingOn.Read(F),
					inField,
					awayImages,
					images,
					inclusions,
					held,
					units,
					parameters,
					At(awayIn, fieldRing, imageOverlap, imageFirst, t, inverse),
					At(awayIn, fieldRing, imageOverlap, imageSecond, inverse, t)))
			a.Show(
				"the image triple is biaffine at t",
				By(
					overlapAway,
					images,
					inclusions,
					held,
					parameters,
					At(
						lattice_pair.BiaffineDef.Inst[A](),
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), image(permutation_map(p), B₀₁))"),
						imageFirst,
						imageSecond,
						t,
						inverse),
					At(comm_ring.SubringRingOn.Read(field.RingOn.Read(F)), imageOverlap),
					At(comm_ring.SubringRestrict.Inst[A](), fieldRing, imageFirst, imageOverlap),
					At(comm_ring.SubringRestrict.Inst[A](), fieldRing, imageSecond, imageOverlap)))
		}),
})}

// ChartPairImage — A chart automorphism of a biaffine base carries an object of the étale site to an object: the image triple lies in the field and is biaffine at t, and its chart rings are towers over the base's charts, the base change of the object's towers along the automorphism, which keeps the base's charts.
var ChartPairImage = chartPairImageThm{family.Add(registry.ProofEntry{
	Name: "ChartPairImage",
	Key:  "prop_8bb98705e7e76e18",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"etale_chart_pair(F, t, A₀, A₁, U)",
		},
		Conclusion: "etale_chart_pair(F, t, A₀, A₁, etale_chart_image(permutation_map(p), U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			baseIn, base, automorphism, pair Fact,
		) {
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			first := a.TermAs[Set[A]]("fst(U)")
			second := a.TermAs[Set[A]]("fst(snd(U))")
			overlap := a.TermAs[Set[A]]("snd(snd(U))")
			imageFirst := a.TermAs[Set[A]]("image(permutation_map(p), fst(U))")
			imageSecond := a.TermAs[Set[A]]("image(permutation_map(p), fst(snd(U)))")
			kept := a.Have(
				"a chart automorphism is a ring automorphism that keeps the base's three rings",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁ ∧ "+
					"image(permutation_map(p), A₀₁) = A₀₁",
				By(
					automorphism,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						a.TermAs[FieldOps[A]]("F"),
						A0,
						A1,
						A01,
						sigma)))
			clauses := a.Conjuncts(
				a.Unfolded(pair, curve_etale_objects.EtaleChartPairDef),
				"the overlap ring lies in the field",
				"the triple is biaffine at t",
				"the first ring is a tower over the base's first chart",
				"the second ring is a tower over the base's second chart")
			charts := a.Have(
				"the chart rings are subrings that hold the base's charts, which are subrings",
				"A₀ ⊆ fst(U) ∧ "+
					"subring(field_ring(F), fst(U)) ∧ "+
					"A₁ ⊆ fst(snd(U)) ∧ "+
					"subring(field_ring(F), fst(snd(U))) ∧ "+
					"subring(field_ring(F), A₀) ∧ "+
					"subring(field_ring(F), A₁)",
				By(
					clauses[2],
					clauses[3],
					etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, first),
					etale_algebra.StandardEtaleTowerSubring.Read(F).At(A1, second),
					At(etale_algebra.StandardEtaleTowerDef.Inst[A](), a.TermAs[FieldOps[A]]("F"), A0, first),
					At(etale_algebra.StandardEtaleTowerDef.Inst[A](), a.TermAs[FieldOps[A]]("F"), A1, second)))
			hom := a.Have(
				"the automorphism is a ring homomorphism of the field",
				"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p))",
				By(kept, ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma)))
			overlapImage := a.Have(
				"it maps the overlap ring into the field",
				"image(permutation_map(p), snd(snd(U))) ⊆ F.carrier",
				BySets(clauses[0], ring_homomorphism.MapIn.Read(hom)))
			images := a.Have(
				"the image chart rings are subrings that hold the base's "+
					"charts, and the image overlap ring lies in the field",
				"subring(field_ring(F), image(permutation_map(p), fst(U))) ∧ "+
					"subring(field_ring(F), image(permutation_map(p), fst(snd(U)))) ∧ "+
					"A₀ ⊆ image(permutation_map(p), fst(U)) ∧ "+
					"A₁ ⊆ image(permutation_map(p), fst(snd(U))) ∧ "+
					"image(permutation_map(p), snd(snd(U))) ⊆ F.carrier",
				By(
					Normalized,
					kept,
					hom,
					charts,
					overlapImage,
					ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, first),
					ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, second),
					set_image.ImageSubset.At(sigma, A0, first),
					set_image.ImageSubset.At(sigma, A1, second)))
			biaffine := a.Have(
				"the image triple is biaffine at t",
				"biaffine(restrict_ring(field_ring(F), image(permutation_map(p), snd(snd(U)))), "+
					"    image(permutation_map(p), fst(U)), "+
					"    image(permutation_map(p), fst(snd(U))), "+
					"    t, "+
					"    F.inv(t))",
				By(
					baseIn,
					base,
					automorphism,
					clauses[0],
					clauses[1],
					charts,
					ChartBiaffineImage.Read(F).At(t, A0, A1, A01, first, second, overlap, p)))
			homomorphism := a.Have(
				"the automorphism is a ring homomorphism that maps each base chart into itself",
				"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ "+
					"image(permutation_map(p), A₀) ⊆ A₀ ∧ "+
					"image(permutation_map(p), A₁) ⊆ A₁",
				By(kept, hom, set_order.SubsetRefl))
			changed := a.Have(
				"the base changes of the towers along the automorphism are towers over the base's charts",
				"standard_etale_tower(F, "+
					"    A₀, "+
					"    generated_subring(field_ring(F), A₀, image(permutation_map(p), fst(U)))) ∧ "+
					"standard_etale_tower(F, "+
					"    A₁, "+
					"    generated_subring(field_ring(F), A₁, image(permutation_map(p), fst(snd(U)))))",
				By(
					homomorphism,
					charts,
					clauses[2],
					clauses[3],
					At(etale_algebra.StandardEtaleBaseChange.Read(F), A0, A0, first, sigma),
					At(etale_algebra.StandardEtaleBaseChange.Read(F), A1, A1, second, sigma)))
			generated := a.Have(
				"each image chart ring holds the base's chart, so it is the ring the two generate",
				"generated_subring(field_ring(F), A₀, image(permutation_map(p), fst(U))) = "+
					"image(permutation_map(p), fst(U)) ∧ "+
					"generated_subring(field_ring(F), A₁, image(permutation_map(p), fst(snd(U)))) = "+
					"image(permutation_map(p), fst(snd(U)))",
				By(
					charts,
					images,
					algebraic_element.GeneratedSubringSelf.Read(F).At(A0, imageFirst),
					algebraic_element.GeneratedSubringSelf.Read(F).At(A1, imageSecond)))
			towers := a.Simplified(changed, Fwd(generated))
			a.Show(
				"the image triple is a chart pair over the base",
				Simp(Fwd(curve_etale_objects.EtaleChartPairDef), Fwd(ChartImageComponents)),
				By(images, biaffine, towers))
		}),
})}
