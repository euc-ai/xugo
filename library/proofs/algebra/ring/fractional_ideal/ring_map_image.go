// ring_map_image.go — fractional ideals carried by a ring endomorphism that
// keeps the subring: the image and the preimage of a submodule are
// submodules, the image of a product is the product of the images, a span
// is its product with the subring, the image of a span is the span of the
// image, and an invertible fractional ideal goes to an invertible one, its
// inverse to the inverse of the image.

package fractional_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SubmoduleImagePreimage — a ring endomorphism f of R that carries a
// subring S onto itself carries a submodule U of R over S to a submodule
// over S, and the points of R it sends into U form one too. f keeps zero,
// sums and products; a scalar of S is f(r) for a scalar r of S, so a
// multiple of an image f(x) is the image of a multiple of x, and f(r) is
// a scalar again, so the preimage is closed under the scalars.
var SubmoduleImagePreimage = submoduleImagePreimageThm{family.Add(registry.ProofEntry{
	Name: "SubmoduleImagePreimage",
	Key:  "prop_655092b3221ec75e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀f:(A → A). ∀S U:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(R, R, f)",
			"subring(R, S)",
			"image(f, S) = S",
			"submodule(restrict_ring(R, S), regular_module(R), U)",
		},
		Conclusion: "submodule(restrict_ring(R, S), regular_module(R), image(f, U)) ∧ " +
			"submodule(restrict_ring(R, S), regular_module(R), «preimage»)",
		Abbrev: Abbrev{
			{Name: "preimage", Text: "{x:A | x ∈ R.carrier ∧ f(x) ∈ U}"},
		},
	},
		func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			f *Arrow[A, A],
			S, U *Expr[Set[A]],
			hom, subring, stable, sub Fact,
		) {
			ambient := a.Have(
				"R is a module over its subring S",
				"module_on(restrict_ring(R, S), regular_module(R))",
				By(subring, module.RegularModuleOverSubring.Read(R).At(S)))
			source := a.Have(
				"U lies in R and is closed under zero, sums and the scalars of S",
				"U ⊆ R.carrier ∧ "+
					"R.zero ∈ U ∧ "+
					"(∀x y:A. x ∈ U ∧ y ∈ U ⇒ R.add(x, y) ∈ U) ∧ "+
					"(∀r x:A. r ∈ S ∧ x ∈ U ⇒ R.mul(r, x) ∈ U)",
				By(
					submodule.SubmoduleSubset.Read(sub),
					submodule.SubmoduleZero.Read(sub),
					submodule.SubmoduleAdd.Read(sub),
					submodule.SubmoduleSmul.Read(sub)))
			scalars := comm_ring.SubringSubset.Read(subring)
			imageBounds := a.Have(
				"the image lies in R and contains zero",
				"image(f, U) ⊆ R.carrier ∧ R.zero ∈ image(f, U)",
				BySets(source, ring_homomorphism.MapIn.Read(hom), ring_homomorphism.MapZero.Read(hom)))
			sums := a.Have(
				"the sum of the images of two points of U is the image of their sum",
				"∀x y:A. x ∈ U ∧ y ∈ U ⇒ R.add(f(x), f(y)) ∈ image(f, U)",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"f keeps the sum",
						BySets(
							source,
							given,
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, y),
							set_image.FunInImage.At(f, U, b.TermAs[A]("R.add(x, y)"))))
				}))
			products := a.Have(
				"the image of a scalar times the image of a point of U is the image of their product",
				"∀r x:A. r ∈ S ∧ x ∈ U ⇒ R.mul(f(r), f(x)) ∈ image(f, U)",
				Derive(func(b *Argument) {
					r, x := b.FixAs[A]("r"), b.FixAs[A]("x")
					given := b.Assume()
					b.Show(
						"f keeps the product",
						BySets(
							source,
							scalars,
							given,
							ring_homomorphism.MapMul.Read(hom).AsFact().At(r, x),
							set_image.FunInImage.At(f, U, b.TermAs[A]("R.mul(r, x)"))))
				}))
			imageAdd := a.Have(
				"so the image is closed under sums",
				"∀x y:A. x ∈ image(f, U) ∧ y ∈ image(f, U) ⇒ R.add(x, y) ∈ image(f, U)",
				By(sums, At(set_basic.InImage, f, U)))
			imageMul := a.Have(
				"and under the scalars of S",
				"∀r x:A. r ∈ S ∧ x ∈ image(f, U) ⇒ R.mul(r, x) ∈ image(f, U)",
				Derive(func(b *Argument) {
					r, x := b.FixAs[A]("r"), b.FixAs[A]("x")
					given := b.Assume()
					lift := b.Have(
						"the scalar is the image of a scalar of S, the point the image of a point of U",
						"∃r' x':A. r' ∈ S ∧ x' ∈ U ∧ r = f(r') ∧ x = f(x')",
						By(given, stable, set_basic.InImage.At(f, S, r), set_basic.InImage.At(f, U, x)))
					b.Show(
						"their product is the image of the product of the two",
						By(products, lift))
				}))
			image := a.Have(
				"the image is a submodule",
				"submodule(restrict_ring(R, S), regular_module(R), image(f, U))",
				By(
					imageBounds,
					imageAdd,
					imageMul,
					submodule.SubmoduleCriterion.Read(ambient).At(a.TermAs[Set[A]]("image(f, U)"))))
			bounds := a.Have(
				"the preimage lies in R and contains zero",
				"«preimage» ⊆ R.carrier ∧ R.zero ∈ «preimage»",
				BySets(source, comm_ring.ZeroIn.Read(R), ring_homomorphism.MapZero.Read(hom)))
			preAdd := a.Have(
				"the preimage is closed under sums",
				"∀x y:A. x ∈ «preimage» ∧ y ∈ «preimage» ⇒ R.add(x, y) ∈ «preimage»",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"their sum lies in R and goes to the sum of their images, in U",
						BySets(
							source,
							given,
							comm_ring.AddIn.Read(R).AsFact().At(x, y),
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, y)))
				}))
			preMul := a.Have(
				"and under the scalars of S",
				"∀r x:A. r ∈ S ∧ x ∈ «preimage» ⇒ R.mul(r, x) ∈ «preimage»",
				Derive(func(b *Argument) {
					r, x := b.FixAs[A]("r"), b.FixAs[A]("x")
					given := b.Assume()
					mapped := b.Have(
						"f takes the scalar to a scalar",
						"f(r) ∈ S",
						By(Normalized, given, stable, set_image.FunInImage.At(f, S, r)))
					b.Show(
						"so the product goes to a scalar times a point of U",
						BySets(
							source,
							scalars,
							given,
							mapped,
							comm_ring.MulIn.Read(R).AsFact().At(r, x),
							ring_homomorphism.MapMul.Read(hom).AsFact().At(r, x)))
				}))
			a.Show(
				"both the image and the preimage are submodules",
				By(
					image,
					bounds,
					preAdd,
					preMul,
					submodule.SubmoduleCriterion.Read(ambient).At(a.TermAs[Set[A]]("«preimage»"))))
		}),
})}

// FractionalMulImage — a ring endomorphism f of the field that carries
// the subring S onto itself carries the product of two subsets of the
// field to the product of their images. Both products and their image and
// preimage under f are fractional ideals (SubmoduleImagePreimage); the
// preimage of the second product holds the generators of the first, and
// the image of the first holds the generators of the second, so each
// product lies inside the other's transport, being the least fractional
// ideal holding its generators.
var FractionalMulImage = fractionalMulImageThm{family.Add(registry.ProofEntry{
	Name: "FractionalMulImage",
	Key:  "prop_8adc00eef8835430",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀S M N:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"subring(field_ring(L), S)",
			"image(f, S) = S",
			"M ⊆ L.carrier",
			"N ⊆ L.carrier",
		},
		Conclusion: "image(f, «wfMul»(M, N)) = «wfMul»(image(f, M), image(f, N))",
		Abbrev: Abbrev{
			{Name: "productPreimage", Text: "{x:A | x ∈ L.carrier ∧ f(x) ∈ «wfMul»(image(f, M), image(f, N))}"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			S, M, N *Expr[Set[A]],
			hom, subring, stable, left, right Fact,
		) {
			ring := field.RingOn.Read(L)
			source, target :=
				a.TermAs[Set[A]]("«wfMul»(M, N)"), a.TermAs[Set[A]]("«wfMul»(image(f, M), image(f, N))")
			imageM, imageN := a.TermAs[Set[A]]("image(f, M)"), a.TermAs[Set[A]]("image(f, N)")
			bounded := a.Have(
				"the images of both factors lie in the field",
				"image(f, M) ⊆ L.carrier ∧ image(f, N) ⊆ L.carrier",
				BySets(left, right, ring_homomorphism.MapIn.Read(hom)))
			spans := a.Have(
				"each product is a fractional ideal",
				"«wfFractional»(«wfMul»(M, N)) ∧ «wfFractional»(«wfMul»(image(f, M), image(f, N)))",
				By(
					subring,
					left,
					right,
					bounded,
					FractionalMulSubmodule.Read(L).At(S, M, N),
					FractionalMulSubmodule.Read(L).At(S, imageM, imageN)))
			modules := a.Have(
				"so are the image of the first and the preimage of the second",
				"«wfFractional»(image(f, «wfMul»(M, N))) ∧ «wfFractional»(«productPreimage»)",
				By(
					hom,
					subring,
					stable,
					spans,
					SubmoduleImagePreimage.Read(ring).At(f, S, source),
					SubmoduleImagePreimage.Read(ring).At(f, S, target)))
			products := a.Have(
				"the generators are products in the field, and f keeps them",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ f(L.mul(x, y)) = L.mul(f(x), f(y)) ∧ L.mul(x, y) ∈ L.carrier",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"f keeps the product of two points of the field",
						BySets(
							left,
							right,
							given,
							ring_homomorphism.MapMul.Read(hom).AsFact().At(x, y),
							comm_ring.MulIn.Read(ring).AsFact().At(x, y)))
				}))
			into := a.Have(
				"the preimage holds every generator of the first product",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ L.mul(x, y) ∈ «productPreimage»",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"it goes to the product of two images, a generator of the second product",
						BySets(
							products,
							given,
							set_image.FunInImage.At(f, M, x),
							set_image.FunInImage.At(f, N, y),
							FractionalMulHolds.Read(L).At(S, imageM, imageN, b.TermAs[A]("f(x)"), b.TermAs[A]("f(y)"))))
				}))
			forward := a.Have(
				"so the preimage holds the first product",
				"«wfMul»(M, N) ⊆ «productPreimage»",
				By(modules, into, FractionalMulLeast.Read(L).At(S, M, N, a.TermAs[Set[A]]("«productPreimage»"))))
			back := a.Have(
				"the product of two images is the image of their product",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ L.mul(f(x), f(y)) ∈ image(f, «wfMul»(M, N))",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"which lies in the first product",
						By(
							given,
							products,
							FractionalMulHolds.Read(L).At(S, M, N, x, y),
							set_image.FunInImage.At(f, source, b.TermAs[A]("L.mul(x, y)"))))
				}))
			generators := a.Have(
				"so the image of the first product holds every generator of the second",
				"∀x y:A. x ∈ image(f, M) ∧ y ∈ image(f, N) ⇒ L.mul(x, y) ∈ image(f, «wfMul»(M, N))",
				By(back, At(set_basic.InImage, f, M), At(set_basic.InImage, f, N)))
			reverse := a.Have(
				"and holds the second product",
				"«wfMul»(image(f, M), image(f, N)) ⊆ image(f, «wfMul»(M, N))",
				By(
					modules,
					generators,
					FractionalMulLeast.Read(L).At(S, imageM, imageN, a.TermAs[Set[A]]("image(f, «wfMul»(M, N))"))))
			a.Show(
				"the two inclusions",
				BySets(forward, reverse))
		}),
})}

// SpanAsProduct — the span of a subset U of the field over a subring S is
// the product of S with U: the span is a fractional ideal, so S times the
// span is the span (FractionalMulOne), and S times the span is S times U
// (FractionalMulSpanRight).
var SpanAsProduct = spanAsProductThm{family.Add(registry.ProofEntry{
	Name: "SpanAsProduct",
	Key:  "prop_6fa0b7f8cfa261d5",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S U:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"U ⊆ L.carrier",
		},
		Conclusion: "«wfSpan»(U) = «wfMul»(S, U)",
	},
		func(a *Argument, L field.FieldFact[on.L], S, U *Expr[Set[A]], subring, inField Fact) {
			span := a.TermAs[Set[A]]("«wfSpan»(U)")
			chartIn := a.Have(
				"the subring lies in the field",
				"S ⊆ L.carrier",
				By(subring, comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), S)))
			spanModule := a.Have(
				"the span of U is a fractional ideal",
				"«wfFractional»(«wfSpan»(U))",
				By(
					inField,
					FieldModuleOn.Read(L).At(S),
					subring,
					At(
						submodule.SpanSubmodule.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[RingOps[A]]("«wfScalars»"),
						a.Term("«wfField»"),
						U)))
			a.Show(
				"S times the span is the span, and S times U",
				By(
					subring,
					chartIn,
					inField,
					spanModule,
					FractionalMulOne.Read(L).At(S, span),
					FractionalMulSpanRight.Read(L).At(S, S, U)))
		}),
})}

// SpanImage — a ring endomorphism f of the field that carries the subring
// S onto itself carries the span over S of a subset U of the field to the
// span of the image of U: both spans are products with S (SpanAsProduct),
// and f carries the one product to the other (FractionalMulImage), S
// being its own image.
var SpanImage = spanImageThm{family.Add(registry.ProofEntry{
	Name: "SpanImage",
	Key:  "prop_d208a5c67d3108f0",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀S U:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"subring(field_ring(L), S)",
			"image(f, S) = S",
			"U ⊆ L.carrier",
		},
		Conclusion: "image(f, «wfSpan»(U)) = «wfSpan»(image(f, U))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			S, U *Expr[Set[A]],
			hom, subring, stable, inField Fact,
		) {
			chartIn := a.Have(
				"the subring lies in the field",
				"S ⊆ L.carrier",
				By(subring, comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), S)))
			imageIn := a.Have(
				"the image of U lies in the field",
				"image(f, U) ⊆ L.carrier",
				BySets(inField, ring_homomorphism.MapIn.Read(hom)))
			a.Show(
				"both spans are products with S, and f carries the one product to the other",
				By(
					hom,
					subring,
					stable,
					inField,
					imageIn,
					chartIn,
					SpanAsProduct.Read(L).At(S, U),
					SpanAsProduct.Read(L).At(S, a.TermAs[Set[A]]("image(f, U)")),
					FractionalMulImage.Read(L).At(f, S, S, U)))
		}),
})}

// InvertibleImage — a ring endomorphism f of the field that carries the
// subring S onto itself carries an invertible fractional ideal U to an
// invertible one, whose inverse is the image of the inverse of U: f carries U
// and its inverse to fractional ideals (SubmoduleImagePreimage) whose product
// is the image of S, which is S (FractionalMulImage), and an inverse is unique
// (FractionalInverseUnique).
var InvertibleImage = invertibleImageThm{family.Add(registry.ProofEntry{
	Name: "InvertibleImage",
	Key:  "prop_948b8438ddc6a6b6",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀S U:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"subring(field_ring(L), S)",
			"image(f, S) = S",
			"«wfInvertible»(U)",
		},
		Conclusion: "«wfInvertible»(image(f, U)) ∧ «wfInverse»(image(f, U)) = image(f, «wfInverse»(U))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			S, U *Expr[Set[A]],
			hom, subring, stable, invertible Fact,
		) {
			ring := field.RingOn.Read(L)
			inverse := a.TermAs[Set[A]]("«wfInverse»(U)")
			source := a.Have(
				"U is a fractional ideal in the field whose product with its inverse is S",
				"«wfFractional»(U) ∧ «wfMul»(U, «wfInverse»(U)) = S ∧ U ⊆ L.carrier",
				By(
					invertible,
					InvertibleFractionalDef.At(a.TermAs[RingOps[A]]("field_ring(L)"), S, U),
					At(
						submodule.SubmoduleSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[RingOps[A]]("«wfScalars»"),
						a.Term("«wfField»"),
						U)))
			images := a.Have(
				"f carries U and its inverse to fractional ideals whose product is S",
				"«wfFractional»(image(f, U)) ∧ "+
					"«wfFractional»(image(f, «wfInverse»(U))) ∧ "+
					"«wfMul»(image(f, U), image(f, «wfInverse»(U))) = S",
				By(
					hom,
					subring,
					stable,
					source,
					FractionalInverseSubmodule.Read(L).At(S, U),
					FractionalInverseSubset.Read(L).At(S, U),
					SubmoduleImagePreimage.Read(ring).At(f, S, U),
					SubmoduleImagePreimage.Read(ring).At(f, S, inverse),
					FractionalMulImage.Read(L).At(f, S, U, inverse)))
			a.Show(
				"so the image of the inverse is an inverse of the image, and an inverse is unique",
				By(
					subring,
					images,
					FractionalInverseUnique.Read(L).At(
						S,
						a.TermAs[Set[A]]("image(f, U)"),
						a.TermAs[Set[A]]("image(f, «wfInverse»(U))"))))
		}),
})}
