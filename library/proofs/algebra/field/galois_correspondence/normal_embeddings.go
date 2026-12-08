// normal_embeddings.go — embeddings into L of an extension M of K that is
// normal and separable over K: two that agree on K have one image, and
// they differ by an automorphism of M over K.

package galois_correspondence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// normalEmbeddingValueInImage — two embeddings into L of a normal extension
// M of K that agree on K: the value of one at a member of M separable over K
// is a value of the other, being a root of the image of the minimal
// polynomial, whose roots the other embedding reaches.
var normalEmbeddingValueInImage = normalEmbeddingValueInImageThm{family.Add(registry.ProofEntry{
	Name: "normalEmbeddingValueInImage", Key: "prop_b4a388ee309814fb",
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
			"separable_over(L, K, x)",
		},
		Conclusion: "f(x) ∈ image(e, M)",
		Abbrev: Abbrev{
			{Name: "Y", Text: "polynomial_roots(M, minimal_polynomial(L, K, x))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.L],
		K, M *Expr[Set[A]],
		e, f *Arrow[A, A],
		x *Expr[A],
		Kfield, Mfield, KM, normal, eh, fh, agree, member, separableX Fact,
	) {
		L := a.TermAs[FieldOps[A]]("L")
		er := a.TermAs[comm_ring.RingOps[A]]("restrict_ring(field_ring(L), M)")
		mr := a.TermAs[comm_ring.RingOps[A]]("field_ring(L)")
		Mops := a.TermAs[FieldOps[A]]("restrict_field(L, M)")
		p := a.TermAs[Fun[Nat, A]]("minimal_polynomial(L, K, x)")
		Y := a.TermAs[Set[A]]("«Y»")
		xIn := a.Have(
			"x belongs to the ambient field",
			"x ∈ L.carrier",
			BySets(Mfield, member, field.SubfieldSubset.At(L, M)))
		inAmbient := a.MemberOf[on.L](x, xIn)
		separable := a.Have(
			"x is algebraic and its minimal polynomial is separable over K",
			"algebraic_over(L, K, x) ∧ "+
				"polynomial_separable(restrict_ring(field_ring(L), K), minimal_polynomial(L, K, x))",
			By(separableX, SeparableOverDef.At(L, K, x)))
		pData := a.Have(
			"the minimal polynomial is monic over K and vanishes at x",
			"polynomial_over(K, minimal_polynomial(L, K, x)) ∧ "+
				"polynomial_monic(minimal_polynomial(L, K, x)) ∧ "+
				"polynomial_eval(minimal_polynomial(L, K, x), x) = L.zero",
			By(Kfield, separable, algebraic_element.MinimalPolynomialSpec.Read(ambient).At(K, inAmbient)))
		pOver := a.Have(
			"the polynomial also has its coefficients in M",
			"polynomial_over(M, minimal_polynomial(L, K, x))",
			By(KM, pData, polynomial.PolynomialOverMono.At(a.TermAs[A]("L.zero"), K, M, p)))
		splits := a.Have(
			"normality makes the minimal polynomial split over M",
			"polynomial_splits(restrict_ring(field_ring(L), M), minimal_polynomial(L, K, x))",
			By(
				Kfield,
				Mfield,
				KM,
				normal,
				separable,
				member,
				NormalIffMinimalPolynomial.Read(ambient).At(K, M)))
		sepOverM := a.Have(
			"separability passes from K to M",
			"polynomial_separable(restrict_ring(field_ring(L), M), minimal_polynomial(L, K, x))",
			By(
				KM,
				separable,
				module_record.RestrictRingTwice.At(mr, M, K),
				separable_polynomial.SeparableMono.At(er, K, p)))
		fieldOps := a.Have(
			"the restricted field has carrier M and the ring structure of M",
			"field_on(restrict_field(L, M)) ∧ "+
				"restrict_field(L, M).carrier = M ∧ "+
				"field_ring(restrict_field(L, M)) = restrict_ring(field_ring(L), M)",
			By(
				Mfield,
				field.RestrictFieldDef.At(L, M),
				field.RestrictFieldRing.At(L, M),
				field.SubfieldFieldOn.Read(ambient).At(M)))
		rootCount := a.Have(
			"a separable polynomial split over M has one root per degree",
			"finite(«Y») ∧ polynomial_degree(minimal_polynomial(L, K, x)) = card(«Y»)",
			By(
				fieldOps,
				pOver,
				sepOverM,
				splits,
				separable_polynomial.SeparableSplitsRoots.At(Mops, p),
				cardinality.HasSizeDef.At(Y, a.TermAs[Nat]("polynomial_degree(minimal_polynomial(L, K, x))"))))
		roots := a.Have(
			"the roots are points of M at which the polynomial vanishes",
			"«Y» ⊆ M ∧ (∀y:A. y ∈ «Y» ⇒ polynomial_eval(minimal_polynomial(L, K, x), y) = L.zero)",
			Simp(Fwd(polynomial_roots.PolynomialRootsDef)),
			BySets())
		injectiveM := a.Have(
			"a field embedding is injective on M",
			"injective_on(M, e)",
			By(ambient, Mfield, eh, ring_homomorphism.SubfieldHomomorphismEmbedding.At(L, L, M, e)))
		injectiveY := a.Have(
			"the embedding remains injective on the root set",
			"injective_on(«Y», e)",
			By(roots, injectiveM, functions.InjectiveOnSubset.At(e, Y, M)))
		qMaps := a.Have(
			"mapping the coefficients by e or f gives the same polynomial",
			"(λi:num. e(minimal_polynomial(L, K, x)(i))) = (λi:num. f(minimal_polynomial(L, K, x)(i)))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				coefficients := b.Unfolded(pData, polynomial.PolynomialOverDef)
				b.Show(
					"each coefficient belongs to K, where the embeddings agree",
					By(coefficients, agree))
			}))
		fTarget := a.Have(
			"f(x) lies in the ambient field and is a root of the mapped polynomial",
			"f(x) ∈ L.carrier ∧ polynomial_eval(λi:num. e(minimal_polynomial(L, K, x)(i)), f(x)) = L.zero",
			Derive(func(b *Argument) {
				moved := b.Have(
					"evaluation commutes with the field map f",
					"f(polynomial_eval(minimal_polynomial(L, K, x), x)) = "+
						"polynomial_eval(λi:num. f(minimal_polynomial(L, K, x)(i)), f(x))",
					By(member, pOver, fh, polynomial_evaluation.EvalAlongHomomorphism.At(er, mr, f, p, x)))
				b.Show(
					"use that x is a root and the two embeddings give the same coefficients",
					By(
						member,
						fh,
						qMaps,
						moved,
						pData,
						ring_homomorphism.MapZero.Read(fh),
						ring_homomorphism.MapIn.At(er, mr, f, x)))
			}))
		_, preimage := a.ObtainAs[A](
			"a root of the mapped polynomial comes from a root in M",
			"∃y:A. y ∈ «Y» ∧ e(y) = f(x)",
			By(
				eh,
				pOver,
				pData,
				rootCount,
				roots,
				injectiveY,
				fTarget,
				integral_domain.FieldIntegralDomain.Read(ambient),
				integral_element.RootsOfImagePolynomial.At(mr, er, Y, e, p, a.TermAs[A]("f(x)"))))
		a.Show(
			"the preimage root lies in M and maps to f(x)",
			BySets(roots, preimage, set_basic.InImage.At(e, M, a.TermAs[A]("f(x)"))))
	}),
})}

// NormalEmbeddingsSameImage — two embeddings into L of a normal extension M
// of K, separable over K, that agree on K have the same image.
var NormalEmbeddingsSameImage = normalEmbeddingsSameImageThm{family.Add(registry.ProofEntry{
	Name: "NormalEmbeddingsSameImage", Key: "prop_58eb849dc64c4d24",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀e f:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"normal_over(L, K, M)",
			"∀a:A. a ∈ M ⇒ separable_over(L, K, a)",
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
		Kfield, Mfield, KM, normal, separable, eh, fh, agree Fact,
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
				separable,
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
				separable,
				eh,
				fh,
				agree,
				At(normalEmbeddingValueInImage, L, K, M, e, f)))
		a.Show(
			"the two images have exactly the same elements",
			BySets(left, right, set_basic.InImage))
	}),
})}

// NormalEmbeddingsDifferByAutomorphism — two embeddings into L of a normal
// extension M of K, separable over K, that agree on K differ by an
// automorphism of M over K: the one is the other after a member of the
// Galois group.
var NormalEmbeddingsDifferByAutomorphism = normalEmbeddingsDifferByAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "NormalEmbeddingsDifferByAutomorphism", Key: "prop_d5aa91bd22d1733",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀e f:(A → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"normal_over(L, K, M)",
			"∀a:A. a ∈ M ⇒ separable_over(L, K, a)",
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
		Kfield, Mfield, KM, normal, separable, eh, fh, agree Fact,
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
				separable,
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
