// overlap_image.go — a ring automorphism of the field that maps each of two
// biaffine charts onto itself maps their overlap ring onto itself.

package invertible_lattice_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// overlapInImage — For two biaffine charts in a field and a ring automorphism of the field that maps each chart onto itself, the overlap ring lies in its own image: the overlap ring is the first chart with t inverted, the least subring that holds the chart and the inverse of t, and the image of the overlap ring is a subring that holds both.
var overlapInImage = overlapInImageThm{family.Add(registry.ProofEntry{
	Name: "overlapInImage",
	Key:  "prop_e8a1f23c6484de5f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
			"image(permutation_map(p), A₀) = A₀",
			"image(permutation_map(p), A₁) = A₁",
		},
		Conclusion: "A₀₁ ⊆ image(permutation_map(p), A₀₁)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			overlapIn, biaffine, automorphism, firstKept, secondKept Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			inverse := a.TermAs[A]("F.inv(t)")
			rings := a.Have(
				"the charts lie in the overlap ring, and the three are subrings of the field",
				"A₀ ⊆ A₀₁ ∧ "+
					"A₁ ⊆ A₀₁ ∧ "+
					"subring(field_ring(F), A₀₁) ∧ "+
					"subring(field_ring(F), A₀) ∧ "+
					"subring(field_ring(F), A₁)",
				By(overlapIn, biaffine, At(Read(ChartRingsInField, F), A0, A1, A01, t)))
			datum := a.Have(
				"t lies in the first chart, its inverse in the second, "+
					"and the overlap ring is the first chart with t inverted",
				"t ∈ A₀ ∧ "+
					"F.inv(t) ∈ A₁ ∧ "+
					"t * F.inv(t) = F.one ∧ "+
					"A₀₁ = ring_away(restrict_ring(field_ring(F), A₀₁), A₀, t)",
				By(
					biaffine,
					At(
						lattice_pair.BiaffineDef.Inst[A](),
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), A₀₁)"),
						A0,
						A1,
						t,
						inverse)))
			ring := a.Have(
				"a field is a commutative ring",
				"comm_ring_on(field_ring(F))",
				By(Read(field.RingOn, F)))
			members := a.Have(
				"t and its inverse lie in the overlap ring, hence in the field",
				"t ∈ A₀₁ ∧ F.inv(t) ∈ A₀₁ ∧ t ∈ F.carrier ∧ F.inv(t) ∈ F.carrier",
				BySets(datum, rings, overlapIn))
			inAmbient := a.Have(
				"inverting t inside the overlap ring is inverting it inside the field",
				"ring_away(restrict_ring(field_ring(F), A₀₁), A₀, t) = ring_away(field_ring(F), A₀, t)",
				By(
					ring,
					rings,
					members,
					datum,
					At(ring_away.RingAwayInSubring.Inst[A](), fieldRing, A01, A0, t, inverse)))
			nonzero := a.Have(
				"t has an inverse, so it is not zero",
				"t ≠ F.zero",
				ByArith(F, members, datum))
			imageRing := a.Have(
				"the image of the overlap ring is a subring of the field",
				"subring(field_ring(F), image(permutation_map(p), A₀₁))",
				By(
					automorphism,
					rings,
					ring_homomorphism.RingIsomorphismDef.At(
						fieldRing, fieldRing, a.TermAs[Fun[A, A]]("permutation_map(p)")),
					At(
						ring_homomorphism.SubringImage,
						fieldRing,
						fieldRing,
						a.TermAs[Fun[A, A]]("permutation_map(p)"),
						A01)))
			imageHolds := a.Have(
				"it holds the first chart, its own image, and the inverse of t, a member of the second",
				"A₀ ⊆ image(permutation_map(p), A₀₁) ∧ F.inv(t) ∈ image(permutation_map(p), A₀₁)",
				BySets(datum, rings, firstKept, secondKept))
			least := a.Have(
				"so it holds the first chart with t inverted",
				"ring_away(field_ring(F), A₀, t) ⊆ image(permutation_map(p), A₀₁)",
				By(
					imageRing,
					imageHolds,
					members,
					nonzero,
					At(Read(ring_away.RingAwayLeast, F), A0, a.TermAs[Set[A]]("image(permutation_map(p), A₀₁)"), t)))
			a.Show(
				"which is the overlap ring",
				BySets(datum, inAmbient, least))
		}),
})}

// OverlapImage — A ring automorphism of a field that maps each of two biaffine charts onto itself maps their overlap ring onto itself: the overlap ring lies in its image under the automorphism and under its inverse.
var OverlapImage = overlapImageThm{family.Add(registry.ProofEntry{
	Name: "OverlapImage",
	Key:  "prop_99f3b364f8920a24",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
			"image(permutation_map(p), A₀) = A₀",
			"image(permutation_map(p), A₁) = A₁",
		},
		Conclusion: "image(permutation_map(p), A₀₁) = A₀₁",
		Abbrev: Abbrev{
			{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
		},
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			overlapIn, biaffine, automorphism, firstKept, secondKept Fact,
		) {
			forward := a.Have(
				"the overlap ring lies in its image under the automorphism",
				"A₀₁ ⊆ image(permutation_map(p), A₀₁)",
				By(
					overlapIn,
					biaffine,
					automorphism,
					firstKept,
					secondKept,
					At(Read(overlapInImage, F), t, A0, A1, A01, p)))
			inverseAutomorphism := a.Have(
				"the inverse permutation is an automorphism of the field",
				"ring_isomorphism(field_ring(F), field_ring(F), «τ»)",
				By(
					automorphism,
					At(ring_homomorphism.PermutationIsomorphismInverse, a.TermAs[RingOps[A]]("field_ring(F)"), p)))
			keptBack := a.Have(
				"the inverse maps each chart onto itself",
				"image(«τ», A₀) = A₀ ∧ image(«τ», A₁) = A₁",
				BySets(firstKept, secondKept, symmetric_group.MapInverse))
			backward := a.Have(
				"the overlap ring lies in its image under the inverse",
				"A₀₁ ⊆ image(«τ», A₀₁)",
				By(
					overlapIn,
					biaffine,
					inverseAutomorphism,
					keptBack,
					At(
						Read(overlapInImage, F),
						t,
						A0,
						A1,
						A01,
						a.TermAs[Permutation[A]]("permutation_inverse(p)"))))
			a.Show(
				"so the image of the overlap ring is the overlap ring",
				BySets(forward, backward, symmetric_group.MapInverseRight))
		}),
})}
