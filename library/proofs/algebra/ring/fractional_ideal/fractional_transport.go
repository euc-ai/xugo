// fractional_transport.go — fractional ideals carried along a ring
// homomorphism: a submodule of the source over a subring goes to a submodule
// of the target over the image of the subring, and between two fields the
// product of two subsets goes to the product of their images.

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

// fractionalIdealImage — a ring homomorphism f of R to T carries a submodule U
// of R over a subring S to a submodule of T over the image of S: f keeps zero
// and sums, and a scalar of the image of S times a point of the image of U is
// the image of a scalar of S times a point of U.
var fractionalIdealImage = fractionalIdealImageThm{family.Add(registry.ProofEntry{
	Name: "fractionalIdealImage",
	Key:  "prop_e477d3af7e2ee01e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀f:(A → B). ∀S U:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"subring(R, S)",
			"submodule(restrict_ring(R, S), regular_module(R), U)",
		},
		Conclusion: "submodule(restrict_ring(T, image(f, S)), regular_module(T), image(f, U))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[B]],
			f *Arrow[A, B],
			S, U *Expr[Set[A]],
			hom, subring, sub Fact,
		) {
			imageS := a.TermAs[Set[B]]("image(f, S)")
			imageRing := a.Have(
				"the image of the subring is a subring of T",
				"subring(T, image(f, S))",
				By(hom, subring, At(ring_homomorphism.SubringImage, R, T, f, S)))
			ambient := a.Have(
				"T is a module over the image of the subring",
				"module_on(restrict_ring(T, image(f, S)), regular_module(T))",
				By(imageRing, module.RegularModuleOverSubring.Read(ring_homomorphism.Target.Read(hom)).At(imageS)))
			source := a.Have(
				"U lies in R and holds zero, sums and multiples by S",
				"U ⊆ R.carrier ∧ "+
					"R.zero ∈ U ∧ "+
					"(∀x y:A. x ∈ U ∧ y ∈ U ⇒ x + y ∈ U) ∧ "+
					"(∀r x:A. r ∈ S ∧ x ∈ U ⇒ r * x ∈ U)",
				By(
					submodule.SubmoduleSubset.Read(sub),
					submodule.SubmoduleZero.Read(sub),
					submodule.SubmoduleAdd.Read(sub),
					submodule.SubmoduleSmul.Read(sub)))
			scalars := comm_ring.SubringSubset.Read(subring)
			bounds := a.Have(
				"the image of U lies in T and holds zero",
				"image(f, U) ⊆ T.carrier ∧ T.zero ∈ image(f, U)",
				BySets(source, ring_homomorphism.MapIn.Read(hom), ring_homomorphism.MapZero.Read(hom)))
			sums := a.Have(
				"the sum of the images of two points of U is the image of their sum",
				"∀x y:A. x ∈ U ∧ y ∈ U ⇒ f(x) + f(y) ∈ image(f, U)",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"f keeps the sum",
						BySets(
							source,
							given,
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, y),
							set_image.FunInImage.At(f, U, b.TermAs[A]("x + y"))))
				}))
			products := a.Have(
				"the image of a scalar times the image of a point of U is the image of their product",
				"∀r x:A. r ∈ S ∧ x ∈ U ⇒ f(r) * f(x) ∈ image(f, U)",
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
							set_image.FunInImage.At(f, U, b.TermAs[A]("r * x"))))
				}))
			imageAdd := a.Have(
				"so the image of U is closed under sums",
				"∀x y:B. x ∈ image(f, U) ∧ y ∈ image(f, U) ⇒ x + y ∈ image(f, U)",
				By(sums, At(set_basic.InImage, f, U)))
			imageMul := a.Have(
				"and under multiples by the image of S",
				"∀r x:B. r ∈ image(f, S) ∧ x ∈ image(f, U) ⇒ r * x ∈ image(f, U)",
				Derive(func(b *Argument) {
					r, x := b.FixAs[B]("r"), b.FixAs[B]("x")
					given := b.Assume()
					lift := b.Have(
						"the scalar is the image of a scalar of S, the point the image of a point of U",
						"∃s y:A. s ∈ S ∧ y ∈ U ∧ r = f(s) ∧ x = f(y)",
						By(given, set_basic.InImage.At(f, S, r), set_basic.InImage.At(f, U, x)))
					b.Show(
						"their product is the image of the product of the two",
						By(products, lift))
				}))
			a.Show(
				"a subset of T holding zero, sums and multiples by the image of S is a submodule",
				By(
					bounds,
					imageAdd,
					imageMul,
					submodule.SubmoduleCriterion.Read(ambient).At(a.TermAs[Set[B]]("image(f, U)"))))
		}),
})}

// FractionalMulTransport — a ring homomorphism f between two fields carries the
// product of two subsets of the first over a subring S to the product of their
// images over the image of S: the image of the one product and the points the
// other product's preimage holds are fractional ideals, each holding the
// generators of the other product, which is the least fractional ideal
// holding them.
var FractionalMulTransport = fractionalMulTransportThm{family.Add(registry.ProofEntry{
	Name: "FractionalMulTransport",
	Key:  "prop_8586d7049c9fc246",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:field_on(B). ∀f:(A → B). ∀S M N:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(K), f)",
			"subring(field_ring(L), S)",
			"M ⊆ L.carrier",
			"N ⊆ L.carrier",
		},
		Conclusion: "image(f, «wfMul»(M, N)) = «imageMul»",
		Abbrev: Abbrev{
			{Name: "imageMul", Text: "fractional_mul(field_ring(K), image(f, S), image(f, M), image(f, N))"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K field.FieldFact[on.K],
			f *Arrow[A, B],
			S, M, N *Expr[Set[A]],
			hom, subring, left, right Fact,
		) {
			ring := field.RingOn.Read(L)
			fieldL := a.TermAs[RingOps[A]]("field_ring(L)")
			fieldK := a.TermAs[RingOps[B]]("field_ring(K)")
			imageS := a.TermAs[Set[B]]("image(f, S)")
			imageM, imageN := a.TermAs[Set[B]]("image(f, M)"), a.TermAs[Set[B]]("image(f, N)")
			source := a.TermAs[Set[A]]("«wfMul»(M, N)")
			preimage := a.TermAs[Set[A]]("preimage_on(L.carrier, f, «imageMul»)")
			imageRing := a.Have(
				"the image of the subring is a subring of K, and the images of M and N lie in K",
				"subring(field_ring(K), image(f, S)) ∧ image(f, M) ⊆ K.carrier ∧ image(f, N) ⊆ K.carrier",
				BySets(
					hom,
					subring,
					left,
					right,
					At(ring_homomorphism.SubringImage, fieldL, fieldK, f, S),
					ring_homomorphism.MapIn.Read(hom)))
			spans := a.Conjuncts(
				a.Have(
					"each product is a fractional ideal over its subring",
					"«wfFractional»(«wfMul»(M, N)) ∧ "+
						"submodule(restrict_ring(field_ring(K), image(f, S)), regular_module(field_ring(K)), «imageMul»)",
					By(
						K,
						subring,
						left,
						right,
						imageRing,
						FractionalMulSubmodule.Read(L).At(S, M, N),
						FractionalMulSubmodule.Read(K).At(imageS, imageM, imageN))),
				"the first product is a fractional ideal over S",
				"the second over the image of S")
			image := a.Have(
				"the image of the first product is a fractional ideal over the image of the subring",
				"submodule(restrict_ring(field_ring(K), image(f, S)), "+
					"    regular_module(field_ring(K)), "+
					"    image(f, «wfMul»(M, N)))",
				By(hom, subring, spans[0], At(fractionalIdealImage, fieldL, fieldK, f, S, source)))
			module := a.Have(
				"the field L is a module over S",
				"module_on(«wfScalars», «wfField»)",
				By(subring, FieldModuleOn.Read(L).At(S)))
			targetParts := a.Have(
				"the second product holds zero, sums and multiples by the image of S",
				"K.zero ∈ «imageMul» ∧ "+
					"(∀x y:B. x ∈ «imageMul» ∧ y ∈ «imageMul» ⇒ x + y ∈ «imageMul») ∧ "+
					"(∀r x:B. r ∈ image(f, S) ∧ x ∈ «imageMul» ⇒ r * x ∈ «imageMul»)",
				By(
					submodule.SubmoduleZero.Read(spans[1]),
					submodule.SubmoduleAdd.Read(spans[1]),
					submodule.SubmoduleSmul.Read(spans[1])))
			pulled := a.Have(
				"the points of L that f carries into the second product form a fractional ideal over S",
				"«wfFractional»(preimage_on(L.carrier, f, «imageMul»))",
				Derive(func(b *Argument) {
					bounds := b.Have(
						"they lie in L and hold zero",
						"preimage_on(L.carrier, f, «imageMul») ⊆ L.carrier ∧ "+
							"L.zero ∈ preimage_on(L.carrier, f, «imageMul»)",
						BySets(targetParts, ring_homomorphism.MapZero.Read(hom), comm_ring.ZeroIn.Read(ring)))
					sums := b.Have(
						"they are closed under sums",
						Statement{
							Binders: "∀x y:A.",
							Hypotheses: []string{
								"x ∈ preimage_on(L.carrier, f, «imageMul»)",
								"y ∈ preimage_on(L.carrier, f, «imageMul»)",
							},
							Conclusion: "x + y ∈ preimage_on(L.carrier, f, «imageMul»)",
						},
						Derive(func(c *Argument) {
							x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
							given := c.Assume()
							c.Show(
								"the sum lies in L and goes to the sum of the images, a point of the second product",
								BySets(
									given,
									targetParts,
									comm_ring.AddIn.Read(ring).AsFact().At(x, y),
									ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, y)))
						}))
					multiples := b.Have(
						"and under multiples by S",
						Statement{
							Binders: "∀r x:A.",
							Hypotheses: []string{
								"r ∈ S",
								"x ∈ preimage_on(L.carrier, f, «imageMul»)",
							},
							Conclusion: "r * x ∈ preimage_on(L.carrier, f, «imageMul»)",
						},
						Derive(func(c *Argument) {
							r, x := c.FixAs[A]("r"), c.FixAs[A]("x")
							given := c.Assume()
							c.Show(
								"the product lies in L and goes to the image of r times the image of x",
								BySets(
									given,
									targetParts,
									comm_ring.SubringSubset.Read(subring),
									set_image.FunInImage.At(f, S, r),
									comm_ring.MulIn.Read(ring).AsFact().At(r, x),
									ring_homomorphism.MapMul.Read(hom).AsFact().At(r, x)))
						}))
					b.Show(
						"a subset of L holding zero, sums and multiples by S is a submodule",
						By(bounds, sums, multiples, submodule.SubmoduleCriterion.Read(module).At(preimage)))
				}))
			products := a.Have(
				"f keeps the products of points of M and N, which lie in L",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ f(x * y) = f(x) * f(y) ∧ x * y ∈ L.carrier",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"f keeps the product of two points of L",
						BySets(
							left,
							right,
							given,
							ring_homomorphism.MapMul.Read(hom).AsFact().At(x, y),
							comm_ring.MulIn.Read(ring).AsFact().At(x, y)))
				}))
			into := a.Have(
				"the preimage holds every generator of the first product",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ x * y ∈ preimage_on(L.carrier, f, «imageMul»)",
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
							FractionalMulHolds.Read(K).At(imageS, imageM, imageN, b.TermAs[B]("f(x)"), b.TermAs[B]("f(y)"))))
				}))
			forward := a.Have(
				"so the preimage holds the first product",
				"«wfMul»(M, N) ⊆ preimage_on(L.carrier, f, «imageMul»)",
				By(pulled, into, FractionalMulLeast.Read(L).At(S, M, N, preimage)))
			back := a.Have(
				"the product of the images of two generators is the image of their product",
				"∀x y:A. x ∈ M ∧ y ∈ N ⇒ f(x) * f(y) ∈ image(f, «wfMul»(M, N))",
				Derive(func(b *Argument) {
					x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
					given := b.Assume()
					b.Show(
						"which lies in the first product",
						By(
							given,
							products,
							FractionalMulHolds.Read(L).At(S, M, N, x, y),
							set_image.FunInImage.At(f, source, b.TermAs[A]("x * y"))))
				}))
			generators := a.Have(
				"so the image of the first product holds every generator of the second",
				"∀x y:B. x ∈ image(f, M) ∧ y ∈ image(f, N) ⇒ x * y ∈ image(f, «wfMul»(M, N))",
				By(back, At(set_basic.InImage, f, M), At(set_basic.InImage, f, N)))
			reverse := a.Have(
				"and holds the second product",
				"«imageMul» ⊆ image(f, «wfMul»(M, N))",
				By(
					image,
					generators,
					FractionalMulLeast.Read(K).At(imageS, imageM, imageN, a.TermAs[Set[B]]("image(f, «wfMul»(M, N))"))))
			a.Show(
				"the two inclusions",
				BySets(forward, reverse))
		}),
})}
