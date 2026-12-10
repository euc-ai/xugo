// normal_embeddings.go — embeddings into L of an extension M of K that is
// normal and algebraic over K: two that agree on K have one image, and they
// differ by an automorphism of M over K.

package galois_correspondence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// normalEmbeddingValueInImage — two embeddings into L of a normal extension
// M of K that agree on K: the value of one at a member of M algebraic over K
// is a value of the other. Normality makes the minimal polynomial of x split
// over M, and the first embedding, an isomorphism of M onto its image,
// carries it to a polynomial that splits over the image, so that every root
// of it in L lies there; the value of the second embedding at x is such a
// root, the two embeddings moving the coefficients alike.
var normalEmbeddingValueInImage = normalEmbeddingValueInImageThm{family.Add(registry.ProofEntry{
	Name: "normalEmbeddingValueInImage", Key: "prop_41666652f3c35326",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀e f:(A → A). ∀x:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"normal_over(L, K, M)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), e)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), f)",
			"∀c:A. c ∈ K ⇒ e(c) = f(c)",
			"x ∈ M",
			"algebraic_over(L, K, x)",
		},
		Conclusion: "f(x) ∈ image(e, M)",
		Abbrev: Abbrev{
			{Name: "mapped", Text: "λi:num. e(minimal_polynomial(L, K, x)(i))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		e, f *Arrow[A, A],
		x *Expr[A],
		Kfield, Mfield, KM, normal, eh, fh, agree, member, algebraic Fact,
	) {
		L := a.TermAs[FieldOps[A]]("L")
		er := a.TermAs[comm_ring.RingOps[A]]("restrict_ring(field_ring(L), M)")
		ir := a.TermAs[comm_ring.RingOps[A]]("restrict_ring(field_ring(L), image(e, M))")
		mr := a.TermAs[comm_ring.RingOps[A]]("field_ring(L)")
		p := a.TermAs[Fun[Nat, A]]("minimal_polynomial(L, K, x)")
		mapped := a.TermAs[Fun[Nat, A]]("«mapped»")
		I := a.TermAs[Set[A]]("image(e, M)")
		zero := a.TermAs[A]("L.zero")
		xIn := a.Have(
			"x belongs to the ambient field",
			"x ∈ L.carrier",
			BySets(Mfield, member, field.SubfieldSubset.At(L, M)))
		inAmbient := a.MemberOf[on.L](x, xIn)
		pData := a.Have(
			"the minimal polynomial is monic over K and vanishes at x",
			"polynomial_over(K, minimal_polynomial(L, K, x)) ∧ "+
				"polynomial_monic(minimal_polynomial(L, K, x)) ∧ "+
				"polynomial_eval(minimal_polynomial(L, K, x), x) = L.zero",
			By(Kfield, algebraic, algebraic_element.MinimalPolynomialSpec.Read(ambient).At(K, inAmbient)))
		pOver := a.Have(
			"the polynomial also has its coefficients in M",
			"polynomial_over(M, minimal_polynomial(L, K, x))",
			By(KM, pData, polynomial.PolynomialOverMono.At(zero, K, M, p)))
		splits := a.Have(
			"normality makes the minimal polynomial split over M",
			"polynomial_splits(restrict_ring(field_ring(L), M), minimal_polynomial(L, K, x))",
			By(
				Kfield,
				Mfield,
				KM,
				normal,
				algebraic,
				member,
				NormalIffMinimalPolynomial.Read(ambient).At(K, M)))
		qMaps := a.Have(
			"mapping the coefficients by e or f gives the same polynomial",
			"«mapped» = (λi:num. f(minimal_polynomial(L, K, x)(i)))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				coefficients := b.Unfolded(pData, polynomial.PolynomialOverDef)
				b.Show(
					"each coefficient belongs to K, where the embeddings agree",
					By(coefficients, agree))
			}))
		fRoot := a.Have(
			"f(x) is a root in L of the mapped polynomial: evaluation "+
				"commutes with f, and e and f move the coefficients alike",
			"f(x) ∈ polynomial_roots(L.carrier, «mapped»)",
			Simp(Fwd(polynomial_roots.PolynomialRootsDef)),
			By(
				member,
				pOver,
				fh,
				qMaps,
				pData,
				polynomial_evaluation.EvalAlongHomomorphism.At(er, mr, f, p, x),
				ring_homomorphism.MapZero.Read(fh),
				ring_homomorphism.MapIn.At(er, mr, f, x)))
		embedding := a.Have(
			"e is one-to-one on M, and its image is a subfield of L",
			"subfield(L, image(e, M)) ∧ injective_on(M, e)",
			By(ambient, Mfield, eh, ring_homomorphism.SubfieldHomomorphismEmbedding.At(L, L, M, e)))
		onto := a.Have(
			"e maps M into its image, a subring of L",
			"ring_homomorphism(restrict_ring(field_ring(L), M), restrict_ring(field_ring(L), image(e, M)), e)",
			BySets(
				embedding,
				eh,
				field.SubfieldSubring.Read(ambient).At(I),
				ring_homomorphism.RingHomCorestrict.At(er, mr, e, I)))
		isomorphism := a.Have(
			"one-to-one and onto its image, e is an isomorphism of M onto it",
			"ring_isomorphism(restrict_ring(field_ring(L), M), restrict_ring(field_ring(L), image(e, M)), e)",
			By(embedding, onto, ring_homomorphism.RingIsomorphismDef.At(er, ir, e)))
		mappedSplits := a.Have(
			"so the mapped polynomial splits over the image of M",
			"polynomial_splits(restrict_ring(field_ring(L), image(e, M)), «mapped»)",
			By(isomorphism, pOver, splits, separable_polynomial.SplitsIsomorphism.At(er, ir, e, p)))
		mappedData := a.Have(
			"the mapped polynomial is a polynomial over the image of M, "+
				"nonzero as the monic minimal polynomial is and e is one-to-one",
			"polynomial_over(image(e, M), «mapped») ∧ «mapped» ≠ vec_zero",
			By(
				Mfield,
				embedding,
				pOver,
				pData,
				ring_homomorphism.MapZero.Read(eh),
				field.SubfieldZero.At(L, M),
				polynomial.MonicNonzero.Read(field.FieldIntegralDomain.Read(ambient)).At(p),
				polynomial.PolynomialOverMap.At(e, zero, zero, M, I, p),
				set_image.FunInImage,
				polynomial.PolynomialMapNonzero.At(e, zero, zero, M, p)))
		roots := a.Have(
			"a polynomial that splits over the subfield image(e, M) has its roots in L there",
			"polynomial_roots(L.carrier, «mapped») ⊆ image(e, M)",
			By(
				embedding,
				mappedData,
				mappedSplits,
				separable_polynomial.SplitsExtension.Read(ambient).At(I, mapped)))
		a.Show(
			"so f(x) lies in the image of M under e",
			BySets(roots, fRoot))
	}),
})}

// NormalEmbeddingsSameImage — two embeddings into L of a normal extension M
// of K, algebraic over K, that agree on K have the same image.
var NormalEmbeddingsSameImage = normalEmbeddingsSameImageThm{family.Add(registry.ProofEntry{
	Name: "NormalEmbeddingsSameImage", Key: "prop_30bf24f958d302d7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀e f:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"normal_over(L, K, M)",
			"∀a:A. a ∈ M ⇒ algebraic_over(L, K, a)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), e)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), f)",
			"∀c:A. c ∈ K ⇒ e(c) = f(c)",
		},
		Conclusion: "image(e, M) = image(f, M)",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		e, f *Arrow[A, A],
		Kfield, Mfield, KM, normal, algebraic, eh, fh, agree Fact,
	) {
		L := a.TermAs[FieldOps[A]]("L")
		left := a.Have(
			"every value of e lies in the image of f",
			"∀x:A. x ∈ M ⇒ e(x) ∈ image(f, M)",
			By(
				ambient,
				Kfield,
				Mfield,
				KM,
				normal,
				algebraic,
				eh,
				fh,
				agree,
				At(normalEmbeddingValueInImage, L, K, M, f, e)))
		right := a.Have(
			"every value of f lies in the image of e",
			"∀x:A. x ∈ M ⇒ f(x) ∈ image(e, M)",
			By(
				ambient,
				Kfield,
				Mfield,
				KM,
				normal,
				algebraic,
				eh,
				fh,
				agree,
				At(normalEmbeddingValueInImage, L, K, M, e, f)))
		a.Show(
			"the two images have exactly the same elements",
			BySets(left, right))
	}),
})}

// NormalEmbeddingsDifferByAutomorphism — two embeddings into L of a normal
// extension M of K, algebraic over K, that agree on K differ by an
// automorphism of M over K: the one is the other after a member of the
// Galois group.
var NormalEmbeddingsDifferByAutomorphism = normalEmbeddingsDifferByAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "NormalEmbeddingsDifferByAutomorphism", Key: "prop_45353d0c334b0d64",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀e f:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"normal_over(L, K, M)",
			"∀a:A. a ∈ M ⇒ algebraic_over(L, K, a)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), e)",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), f)",
			"∀c:A. c ∈ K ⇒ e(c) = f(c)",
		},
		Conclusion: "∃g:permutation(A). " +
			"    g ∈ galois_group(L, K, M).carrier ∧ (∀x:A. x ∈ M ⇒ e(permutation_map(g, x)) = f(x))",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		e, f *Arrow[A, A],
		Kfield, Mfield, KM, normal, algebraic, eh, fh, agree Fact,
	) {
		L := a.TermAs[FieldOps[A]]("L")
		I := a.TermAs[Set[A]]("image(e, M)")
		er := a.TermAs[comm_ring.RingOps[A]]("restrict_ring(field_ring(L), M)")
		ir := a.TermAs[comm_ring.RingOps[A]]("restrict_ring(field_ring(L), image(e, M))")
		ambientRing := a.TermAs[comm_ring.RingOps[A]]("field_ring(L)")
		inverse := a.TermAs[Fun[A, A]]("inverse_on(M, e)")
		images := a.Have(
			"e and f have the same image",
			"image(f, M) = image(e, M)",
			By(
				ambient,
				Kfield,
				Mfield,
				KM,
				normal,
				algebraic,
				eh,
				fh,
				agree,
				At(NormalEmbeddingsSameImage, L, K, M, e, f)))
		embedding := a.Have(
			"e is injective with a subfield for its image",
			"injective_on(M, e) ∧ subfield(L, image(e, M))",
			By(ambient, Mfield, eh, ring_homomorphism.SubfieldHomomorphismEmbedding.At(L, L, M, e)))
		fInto := a.Have(
			"f maps every point of M into the common image",
			"∀x:A. x ∈ M ⇒ f(x) ∈ image(e, M)",
			BySets(images))
		fNarrowed := a.Have(
			"f is a homomorphism into that image",
			"ring_homomorphism(restrict_ring(field_ring(L), M), restrict_ring(field_ring(L), image(e, M)), f)",
			By(
				fh,
				fInto,
				embedding,
				field.SubfieldSubring.Read(ambient).At(I),
				ring_homomorphism.RingHomCorestrict.At(er, ambientRing, f, I)))
		eInverse := a.Have(
			"the inverse of e is a homomorphism back from the image to M",
			"ring_homomorphism(restrict_ring(field_ring(L), image(e, M)), "+
				"    restrict_ring(field_ring(L), M), "+
				"    inverse_on(M, e))",
			By(ambient, Mfield, eh, ring_homomorphism.FieldEmbeddingInverse.Read(ambient).At(L, M, e)))
		d, definition := a.LetAs[Fun[A, A]]("d", "λx:A. inverse_on(M, e, f(x))")
		dHom := a.Have(
			"composing the inverse with f defines a field map from M to M",
			"ring_homomorphism(restrict_ring(field_ring(L), M), restrict_ring(field_ring(L), M), d)",
			By(
				Normalized,
				definition,
				fNarrowed,
				eInverse,
				ring_homomorphism.RingHomCompose.At(er, ir, er, f, inverse)))
		dInto := a.Have(
			"the field map takes its values in M",
			"∀x:A. x ∈ M ⇒ d(x) ∈ M",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				b.Show(
					"use the carrier clause of the ring map",
					By(dHom, inside, ring_homomorphism.MapIn.At(er, er, d, x)))
			}))
		fixes := a.Have(
			"the comparison map fixes K",
			"∀x:A. x ∈ K ⇒ d(x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inL := b.Assume()
				inE := b.Have(
					"K lies in M",
					"x ∈ M",
					BySets(inL, KM))
				b.Show(
					"both maps give the same value on K, and the inverse of e recovers x",
					definition.Rw(),
					By(Normalized, inL, inE, agree.At(x), embedding, functions.InverseOnLeft.At(M, e, x)))
			}))
		onto := a.Have(
			"every member of M is a value of d",
			"image(d, M) = M",
			Derive(func(b *Argument) {
				covered := b.Have(
					"each z of M has a preimage for d in M",
					"∀z:A. z ∈ M ⇒ ∃y:A. y ∈ M ∧ d(y) = z",
					Derive(func(c *Argument) {
						z := c.FixAs[A]("z")
						inE := c.Assume()
						y, preimage := c.ObtainAs[A](
							"the value e(z) is also a value of f",
							"∃y:A. y ∈ M ∧ f(y) = e(z)",
							BySets(inE, images))
						c.Take(y)
						c.Show(
							"applying the inverse of e recovers z",
							definition.Rw(),
							By(Normalized, inE, preimage, embedding, functions.InverseOnLeft.At(M, e, z)))
					}))
				b.Show(
					"d maps M to M and reaches each point",
					BySets(dInto, covered))
			}))
		toAmbient := a.Have(
			"the field map also reads as an embedding into L",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), d)",
			By(
				dHom,
				Mfield,
				field.RingOn.Read(ambient),
				field.SubfieldSubset.At(L, M),
				ring_homomorphism.RingHomExtendTarget.At(er, ambientRing, d, M)))
		g, represented := a.ObtainAs[Permutation[A]](
			"represent the onto comparison map as an automorphism",
			"∃g:permutation(A). "+
				"    g ∈ field_automorphisms(L, K, M) ∧ (∀x:A. x ∈ M ⇒ permutation_map(g, x) = d(x))",
			By(
				Mfield,
				toAmbient,
				fixes,
				onto,
				field_automorphism.EmbeddingPermutation.Read(ambient).At(K, M, d)))
		values := a.Have(
			"e composed with the comparison recovers f",
			"∀x:A. x ∈ M ⇒ e(permutation_map(g, x)) = f(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				selected := b.Have(
					"g gives the comparison map at x",
					"permutation_map(g, x) = d(x)",
					By(inside, represented))
				b.Show(
					"apply the right inverse identity at the value f(x)",
					selected.Rw(),
					definition.Rw(),
					By(inside, fInto.At(x), functions.InverseOnRight.At(M, e, b.TermAs[A]("f(x)"))))
			}))
		a.Take(g)
		a.Show(
			"g is in the Galois group and gives the required factorization",
			By(values, represented, field_automorphism.GaloisGroupCarrier.At(L, K, M)))
	}),
})}
