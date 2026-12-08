// generic_lying_over_embedding.go — generic lying over along a field
// embedding: σ(S)[G] lies over every maximal ideal of S outside one nonzero
// member of S, pulled back along σ.

package ring_away

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GenericLyingOverEmbedding — let σ be a ring map from a subfield K of L into
// a subfield M finite over σ(K), S a subring of L with fraction field K, and G
// a finite subset of M. Then some nonzero c ∈ S makes every maximal ideal p of
// S that misses c the pull-back along σ of a maximal ideal of σ(S)[G]. A ring
// map of fields is injective, so σ carries S isomorphically onto σ(S), whose
// fraction field is σ(K); generic lying over inside M gives d ∈ σ(S), and c is
// its preimage.
var GenericLyingOverEmbedding = genericLyingOverEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "GenericLyingOverEmbedding",
	Key:  "prop_cbd52946292229cf",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M S G:set(A). ∀σ:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"ring_homomorphism(restrict_ring(field_ring(L), K), restrict_ring(field_ring(L), M), σ)",
			"subring(field_ring(L), S)",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), S)",
			"finite_extension(L, image(σ, K), M)",
			"finite(G)",
			"G ⊆ M",
		},
		Conclusion: "∃c:A. " +
			"    c ∈ S ∧ " +
			"    c ≠ L.zero ∧ " +
			"    (∀p:set(A). " +
			"        maximal_ideal(restrict_ring(field_ring(L), S), p) ∧ c ∉ p ⇒ " +
			"        ∃n:set(A). " +
			"            maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ {x:A | x ∈ S ∧ σ(x) ∈ n} = p)",
		Abbrev: Abbrev{
			{Name: "SG", Text: "generated_subring(field_ring(L), image(σ, S), G)"},
			{Name: "SGinM", Text: "generated_subring(field_ring(restrict_field(L, M)), image(σ, S), G)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, M, S, G *Expr[Set[A]],
		σ *Arrow[A, A],
		subfieldK, subfieldM, hom, subringS, fractions, finite, finiteG, gInM Fact,
	) {
		lops := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		ringM := a.TermAs[RingOps[A]]("field_ring(restrict_field(L, M))")
		functionsK := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
		functionsM := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), M)")
		ringS := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), S)")
		ringImage := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), image(σ, S))")
		imageK, imageS := a.TermAs[Set[A]]("image(σ, K)"), a.TermAs[Set[A]]("image(σ, S)")
		generated, generatedM := a.TermAs[Set[A]]("«SG»"), a.TermAs[Set[A]]("«SGinM»")
		fieldM := a.Have(
			"K and M lie in L, M is a field under the operations of L, and σ is a ring map into L",
			"K ⊆ L.carrier ∧ "+
				"M ⊆ L.carrier ∧ "+
				"field_on(restrict_field(L, M)) ∧ "+
				"restrict_ring(field_ring(L), M) = field_ring(restrict_field(L, M)) ∧ "+
				"restrict_field(L, M).carrier = M ∧ "+
				"ring_homomorphism(restrict_ring(field_ring(L), K), field_ring(L), σ)",
			By(
				field.RingOn.Read(L),
				subfieldK,
				subfieldM,
				hom,
				field.SubfieldFieldOn.Read(L).At(K),
				field.SubfieldFieldOn.Read(L).At(M),
				field.RestrictFieldRing.At(lops, M),
				field.RestrictFieldDef.At(lops, M),
				ring_homomorphism.RingHomExtendTarget.At(functionsK, ring, σ, M)))
		facts := a.Conjuncts(
			fieldM,
			"K lies in L",
			"M lies in L",
			"M is a field under the operations of L",
			"whose ring is the ring of L restricted to M",
			"with carrier M",
			"σ is a ring map from K into L")
		inK := a.Have(
			"S lies in its field of fractions K",
			"S ⊆ K",
			By(fractions, field.FractionFieldCarrierDef.At(functionsK, S), module_record.RestrictRingDef))
		embedding := a.Have(
			"a ring map of fields is injective, so σ(K) is a subfield of L, inside M",
			"subfield(L, image(σ, K)) ∧ injective_on(K, σ) ∧ image(σ, K) ⊆ M",
			BySets(
				ring_homomorphism.MapIn.Read(hom),
				L,
				subfieldK,
				facts[5],
				ring_homomorphism.SubfieldHomomorphismEmbedding.At(lops, lops, K, σ)))
		embedded := a.Conjuncts(
			embedding,
			"σ(K) is a subfield of L",
			"σ is injective on K",
			"σ(K) lies in M")
		fractionsImage := a.Have(
			"σ keeps fractions: every element of σ(K) is a fraction of elements of σ(S)",
			"∀z:A. z ∈ image(σ, K) ⇒ ∃a b:A. a ∈ image(σ, S) ∧ b ∈ image(σ, S) ∧ b ≠ L.zero ∧ z * b = a",
			Derive(func(b *Argument) {
				b.FixAs[A]("z")
				zIn := b.Assume()
				x, preimage := b.ObtainAs[A](
					"z is σ(x) for some x in K",
					"∃x:A. x ∈ K ∧ z = σ(x)",
					BySets(zIn),
					Named("x"))
				num, den, fraction := b.Obtain2As[A, A](
					"x is a fraction a/b of S",
					"∃a b:A. a ∈ S ∧ b ∈ S ∧ b ≠ L.zero ∧ x * b = a",
					By(fractions, preimage, field.FractionFieldCarrierDef.At(functionsK, S)))
				b.Show(
					"so z is the fraction σ(a)/σ(b), σ keeping products and nonzero elements",
					Witness(σ.Apply(num)),
					Witness(σ.Apply(den)),
					BySets(
						inK,
						preimage,
						embedding,
						fraction,
						ring_homomorphism.ZeroIffImageZero.Read(hom).AsFact().At(den),
						ring_homomorphism.MapMul.Read(hom).AsFact().At(x, den)))
			}))
		subfieldImage := a.Have(
			"σ(K) is a subfield of the field M",
			"subfield(restrict_field(L, M), image(σ, K))",
			By(embedding, field.SubfieldRestrict.At(lops, M, imageK)))
		subringImage := a.Have(
			"σ(S) is a subring of M, the image of the subring S of K",
			"subring(field_ring(restrict_field(L, M)), image(σ, S))",
			By(
				Normalized,
				facts[3],
				subringS,
				inK,
				hom,
				comm_ring.SubringRestrict.At(ring, S, K),
				ring_homomorphism.SubringImage.At(functionsK, functionsM, σ, S)))
		inside := a.Have(
			"σ(S) lies in σ(K)",
			"image(σ, S) ⊆ image(σ, K)",
			BySets(inK))
		fractionImage := a.Have(
			"σ(K) is the field of fractions of σ(S) in M",
			"fraction_field_carrier(restrict_ring(field_ring(restrict_field(L, M)), image(σ, K)), image(σ, S))",
			By(
				fractionsImage,
				inside,
				field.FractionFieldCarrierDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), image(σ, K))"), imageS),
				field.RestrictFieldRecords.At(lops, M, imageK)))
		finiteM := a.Have(
			"M is finite over σ(K) as a field of its own",
			"finite_extension(restrict_field(L, M), image(σ, K), restrict_field(L, M).carrier)",
			By(facts[4], finite, field_extension.RestrictedFieldExtension.At(lops, M, imageK, M)))
		gIn := a.Have(
			"G lies in L and in the carrier of M",
			"G ⊆ L.carrier ∧ G ⊆ restrict_field(L, M).carrier",
			BySets(facts[1], gInM))
		gParts := a.Conjuncts(
			gIn,
			"G lies in L",
			"G lies in the field M")
		subringImageL := a.Have(
			"σ(S) is a subring of L",
			"subring(field_ring(L), image(σ, S))",
			By(facts[3], facts[1], subringImage, comm_ring.SubringOfRestrict.At(ring, M, imageS)))
		structureL := a.Have(
			"σ(S)[G] is a subring of L holding σ(S) and G",
			"subring(field_ring(L), «SG») ∧ image(σ, S) ∪ G ⊆ «SG»",
			By(subringImageL, gParts[0], algebraic_element.GeneratedSubringStructure.Read(L).At(imageS, G)))
		structureM := a.Have(
			"the ring σ(S) and G generate in M is a subring of M and of L, holding σ(S) and G",
			"subring(field_ring(restrict_field(L, M)), «SGinM») ∧ "+
				"image(σ, S) ∪ G ⊆ «SGinM» ∧ "+
				"subring(field_ring(L), «SGinM»)",
			By(
				facts[3],
				facts[1],
				subringImage,
				gParts[1],
				algebraic_element.GeneratedSubringStructure.Read(facts[2]).At(imageS, G),
				comm_ring.SubringOfRestrict.At(ring, M, generatedM)))
		insideM := a.Have(
			"σ(S) and G lie in M, so σ(S)[G] is a subring of M",
			"«SG» ⊆ M ∧ subring(field_ring(restrict_field(L, M)), «SG»)",
			Derive(func(b *Argument) {
				generators := b.Have(
					"σ(S) and G lie in M",
					"image(σ, S) ∪ G ⊆ M",
					BySets(inK, embedded[2], gInM))
				within := b.Have(
					"so σ(S)[G] lies in the subring M",
					"«SG» ⊆ M",
					By(
						generators,
						L,
						subfieldM,
						field.SubfieldSubring.At(lops, M),
						algebraic_element.GeneratedSubringLeast.At(ring, imageS, G, M)))
				b.Show(
					"a subring of M",
					By(Normalized, within, structureL, facts[3], comm_ring.SubringRestrict.At(ring, generated, M)))
			}))
		bothWays := a.Have(
			"each of the two generated rings lies in the other, holding σ(S) and G",
			"«SGinM» ⊆ «SG» ∧ «SG» ⊆ «SGinM»",
			By(
				structureL,
				structureM,
				insideM,
				algebraic_element.GeneratedSubringLeast.At(ringM, imageS, G, generated),
				algebraic_element.GeneratedSubringLeast.At(ring, imageS, G, generatedM)))
		same := a.Have(
			"σ(S) and G generate the same ring in M as in L",
			"«SGinM» = «SG»",
			By(bothWays, set_order.SubsetAntisym.At(generatedM, generated)))
		_, lyingOver := a.ObtainAs[A](
			"generic lying over inside M gives a nonzero d in σ(S)",
			"∃d:A. "+
				"    d ∈ image(σ, S) ∧ "+
				"    d ≠ L.zero ∧ "+
				"    (∀m:set(A). "+
				"        maximal_ideal(restrict_ring(field_ring(L), image(σ, S)), m) ∧ d ∉ m ⇒ "+
				"        ∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ image(σ, S) ∩ n = m)",
			By(
				subfieldImage,
				subringImage,
				fractionImage,
				finiteM,
				finiteG,
				gParts[1],
				same,
				GenericLyingOver.Read(facts[2]).At(imageK, imageS, G),
				field.RestrictFieldRecords.At(lops, M, imageS),
				field.RestrictFieldRecords.At(lops, M, generated)),
			Named("d"))
		lying := a.Conjuncts(
			lyingOver,
			"d lies in σ(S)",
			"d is not zero",
			"and every maximal ideal of σ(S) missing d is the trace of a maximal ideal of σ(S)[G]")
		c, preimage := a.ObtainAs[A](
			"d is σ(c) for some c in S",
			"∃c:A. c ∈ S ∧ σ(c) = d",
			BySets(lying[0]),
			Named("c"))
		cParts := a.Conjuncts(
			preimage,
			"c lies in S",
			"σ(c) = d")
		nonzero := a.Have(
			"c is not zero, as σ(c) = d is not",
			"c ≠ L.zero",
			By(
				ring_homomorphism.MapZero.Read(facts[5]),
				lying[1],
				cParts[1],
				cParts[0],
				module_record.RestrictRingDef))
		iso := a.Have(
			"σ carries S isomorphically onto σ(S)",
			"ring_isomorphism(restrict_ring(field_ring(L), S), restrict_ring(field_ring(L), image(σ, S)), σ)",
			Derive(func(b *Argument) {
				subringInK := b.Have(
					"S is a subring of K",
					"subring(restrict_ring(field_ring(L), K), S)",
					By(subringS, inK, comm_ring.SubringRestrict.At(ring, S, K)))
				fromS := b.Have(
					"σ restricts to a ring map from S into L",
					"ring_homomorphism(restrict_ring(field_ring(L), S), field_ring(L), σ)",
					By(
						Normalized,
						subringInK,
						facts[5],
						ring_homomorphism.RingHomRestrictSource.At(functionsK, ring, σ, S),
						module_record.RestrictRingTwice.At(ring, K, S)))
				intoImage := b.Have(
					"σ maps S into σ(S)",
					"∀x:A. x ∈ restrict_ring(field_ring(L), S).carrier ⇒ σ(x) ∈ image(σ, S)",
					Simp(Fwd(module_record.RestrictRingDef)),
					BySets())
				onto := b.Have(
					"so σ is a ring map from S onto σ(S)",
					"ring_homomorphism(restrict_ring(field_ring(L), S), restrict_ring(field_ring(L), image(σ, S)), σ)",
					By(intoImage, subringImageL, fromS, ring_homomorphism.RingHomCorestrict.At(ringS, ring, σ, imageS)))
				b.Show(
					"injective on S, as on K",
					By(
						inK,
						embedded[1],
						onto,
						ring_homomorphism.RingIsomorphismDef,
						module_record.RestrictRingDef,
						functions.InjectiveOnSubset.At(σ, S, K)))
			}))
		injective := a.Have(
			"σ is injective on S, as on K",
			"∀x y:A. x ∈ S ∧ y ∈ S ∧ σ(x) = σ(y) ⇒ x = y",
			BySets(inK, embedded[1], functions.InjectiveOnDef))
		lifts := a.Have(
			"every maximal ideal p of S missing c is the pull-back of a maximal ideal of σ(S)[G]",
			Statement{
				Binders:    "∀p:set(A).",
				Hypotheses: []string{"maximal_ideal(restrict_ring(field_ring(L), S), p)", "c ∉ p"},
				Conclusion: "∃n:set(A). " +
					"    maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ {x:A | x ∈ S ∧ σ(x) ∈ n} = p",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Set[A]]("p")
				given := b.Conjuncts(
					b.Assume(),
					"p is a maximal ideal of S",
					"missing c")
				image := b.Have(
					"σ(p) is a maximal ideal of σ(S), σ being an isomorphism, and p lies in S",
					"maximal_ideal(restrict_ring(field_ring(L), image(σ, S)), image(σ, p)) ∧ p ⊆ S",
					By(
						given[0],
						iso,
						ring_homomorphism.MaximalIdealImage.At(ringS, ringImage, σ, p),
						ring_ideal.MaximalIdealIdeal.At(ringS, p),
						ring_ideal.IdealSubset.At(ringS, p),
						module_record.RestrictRingDef))
				imageParts := b.Conjuncts(
					image,
					"σ(p) is a maximal ideal of σ(S)",
					"p lies in S")
				missing := b.Have(
					"d = σ(c) is not in σ(p), σ being injective on S",
					"d ∉ image(σ, p)",
					BySets(given[1], cParts[1], cParts[0], imageParts[1], injective))
				n, above := b.ObtainAs[Set[A]](
					"so a maximal ideal n of σ(S)[G] has trace σ(p) on σ(S)",
					"∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ image(σ, S) ∩ n = image(σ, p)",
					By(missing, image, lying[2].At(b.TermAs[Set[A]]("image(σ, p)"))),
					Named("n"))
				nParts := b.Conjuncts(
					above,
					"n is a maximal ideal of σ(S)[G]",
					"with trace σ(p) on σ(S)")
				b.Take(n)
				b.Show(
					"whose pull-back along σ is p, σ being injective on S",
					BySets(nParts[0], nParts[1], imageParts[1], injective))
			}))
		a.Take(c)
		a.Show(
			"c is the element sought",
			By(cParts[0], nonzero, lifts))
	}),
})}
