// signed_power_transport.go — a ring isomorphism between two fields carries
// the signed powers of a subset over a subring to the signed powers of its
// image over the image of the subring.

package signed_power

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SignedPowerTransport — a ring isomorphism f between two fields carries the
// signed powers of a subset J of the first over a subring S to the signed
// powers of the image of J over the image of S: f carries a product of
// subsets to the product of the images, and the inverse of a subset to the
// inverse of its image, so the natural powers of J and of its inverse go to
// those of the images by induction.
var SignedPowerTransport = signedPowerTransportThm{family.Add(registry.ProofEntry{
	Name: "SignedPowerTransport",
	Key:  "prop_42c3e1bed0f22124",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K:field_on(B). ∀f:(A → B). ∀S J:set(A). ∀n:int.",
		Hypotheses: []string{
			"ring_isomorphism(field_ring(L), field_ring(K), f)",
			"subring(field_ring(L), S)",
			"J ⊆ L.carrier",
		},
		Conclusion: "image(f, signed_ideal_power(field_ring(L), S, J, n)) = " +
			"signed_ideal_power(field_ring(K), image(f, S), image(f, J), n)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K field.FieldFact[on.K],
			f *Arrow[A, B],
			S, J *Expr[Set[A]],
			n *Expr[Int],
			iso, subring, bounded Fact,
		) {
			fieldL := a.TermAs[RingOps[A]]("field_ring(L)")
			fieldK := a.TermAs[RingOps[B]]("field_ring(K)")
			ringL := field.RingOn.Read(L)
			carrierL := a.TermAs[Set[A]]("L.carrier")
			imageS := a.TermAs[Set[B]]("image(f, S)")
			parts := a.Conjuncts(
				a.Unfolded(iso, ring_homomorphism.RingIsomorphismDef),
				"f is a ring homomorphism",
				"one to one on L",
				"onto K")
			hom, oneToOne, onto := parts[0], parts[1], parts[2]
			sInL := comm_ring.SubringSubset.Read(subring)
			inverses := a.Have(
				"f carries the inverse of a subset of L to the inverse of its image, and the inverse lies in L",
				Statement{
					Binders: "∀M:set(A).",
					Hypotheses: []string{
						"M ⊆ L.carrier",
					},
					Conclusion: "image(f, fractional_inverse(field_ring(L), S, M)) = " +
						"fractional_inverse(field_ring(K), image(f, S), image(f, M)) ∧ " +
						"fractional_inverse(field_ring(L), S, M) ⊆ L.carrier",
				},
				Derive(func(b *Argument) {
					M := b.FixAs[Set[A]]("M")
					within := b.Assume()
					imageM := b.TermAs[Set[B]]("image(f, M)")
					sourceDef := b.Have(
						"a member of the inverse is a member of L whose products with M lie in S",
						"∀x:A. x ∈ fractional_inverse(field_ring(L), S, M) ⇔ x ∈ L.carrier ∧ (∀m:A. m ∈ M ⇒ x * m ∈ S)",
						BySets(fractional_ideal.FractionalInverseDef.At(fieldL, S, M)))
					targetDef := b.Have(
						"and a member of the inverse of the images is a member of "+
							"K whose products with the image of M lie in the image of S",
						"∀y:B. "+
							"    y ∈ fractional_inverse(field_ring(K), image(f, S), image(f, M)) ⇔ "+
							"    y ∈ K.carrier ∧ (∀m:B. m ∈ image(f, M) ⇒ y * m ∈ image(f, S))",
						BySets(fractional_ideal.FractionalInverseDef.At(fieldK, imageS, imageM)))
					forward := b.Have(
						"f carries a member of the inverse into the inverse of the images",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ fractional_inverse(field_ring(L), S, M)",
							},
							Conclusion: "f(x) ∈ fractional_inverse(field_ring(K), image(f, S), image(f, M))",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							member := c.Assume()
							opened := c.Have(
								"x lies in L and carries M into S",
								"x ∈ L.carrier ∧ (∀m:A. m ∈ M ⇒ x * m ∈ S)",
								By(member, sourceDef))
							products := c.Have(
								"for a member of the image of M, the product with f(x) is the image of a member of S",
								"∀m:B. m ∈ image(f, M) ⇒ f(x) * m ∈ image(f, S)",
								Derive(func(d *Argument) {
									d.FixAs[B]("m")
									member := d.Assume()
									w, wData := d.ObtainAs[A](
										"m is the image of a member w of M",
										"∃w:A. w ∈ M ∧ m = f(w)",
										By(member, set_basic.InImage))
									inL := d.Have(
										"w lies in L",
										"w ∈ L.carrier",
										BySets(wData, within))
									d.Show(
										"f(x) times m is the image of x times w, a member of S",
										By(
											Normalized,
											wData,
											inL,
											opened,
											ring_homomorphism.MapMul.Read(hom).AsFact().At(x, w),
											set_image.FunInImage.At(f, S, d.TermAs[A]("x * w"))))
								}))
							c.Show(
								"so f(x) lies in the inverse of the images",
								By(opened, products, targetDef, ring_homomorphism.MapIn.Read(hom).AsFact().At(x)))
						}))
					backward := b.Have(
						"a member of the inverse of the images is the image of a member of the inverse",
						Statement{
							Binders: "∀y:B.",
							Hypotheses: []string{
								"y ∈ fractional_inverse(field_ring(K), image(f, S), image(f, M))",
							},
							Conclusion: "y ∈ image(f, fractional_inverse(field_ring(L), S, M))",
						},
						Derive(func(c *Argument) {
							c.FixAs[B]("y")
							member := c.Assume()
							opened := c.Have(
								"y lies in K and carries the image of M into the image of S",
								"y ∈ K.carrier ∧ (∀m:B. m ∈ image(f, M) ⇒ y * m ∈ image(f, S))",
								By(member, targetDef))
							x, xData := c.ObtainAs[A](
								"y is the image of a member x of L",
								"∃x:A. x ∈ L.carrier ∧ y = f(x)",
								By(opened, onto, set_basic.InImage))
							carried := c.Have(
								"x carries M into S",
								"∀m:A. m ∈ M ⇒ x * m ∈ S",
								Derive(func(d *Argument) {
									m := d.FixAs[A]("m")
									inM := d.Assume()
									_, sData := d.ObtainAs[A](
										"y times f(m) is the image of a member s of S",
										"∃s:A. s ∈ S ∧ y * f(m) = f(s)",
										By(inM, opened, set_image.FunInImage.At(f, M, m), set_basic.InImage))
									members := d.Have(
										"x m and s lie in L",
										"x * m ∈ L.carrier ∧ s ∈ L.carrier",
										BySets(xData, inM, within, sData, sInL, comm_ring.MulIn.Read(ringL).AsFact().At(x, m)))
									d.Show(
										"f carries x m and s to the same point, so x m is s, a member of S",
										By(
											xData,
											sData,
											members,
											inM,
											within,
											oneToOne,
											ring_homomorphism.MapMul.Read(hom).AsFact().At(x, m),
											functions.InjectiveOnDef.At(carrierL, f),
											set_basic.SubsetDef))
								}))
							inSource := c.Have(
								"so x lies in the inverse",
								"x ∈ fractional_inverse(field_ring(L), S, M)",
								By(xData, carried, sourceDef))
							c.Show(
								"and y is its image",
								By(
									Normalized,
									xData,
									inSource,
									set_image.FunInImage.At(f, b.TermAs[Set[A]]("fractional_inverse(field_ring(L), S, M)"), x)))
						}))
					inL := b.Have(
						"the inverse lies in L",
						"fractional_inverse(field_ring(L), S, M) ⊆ L.carrier",
						BySets(sourceDef))
					b.Show(
						"each side holds the other, and the inverse lies in L",
						BySets(forward, backward, inL))
				}))
			powers := a.Have(
				"the natural powers of a subset of L over S lie in L, and f "+
					"carries them to the powers of its image over the image of S",
				Statement{
					Binders: "∀W:set(A).",
					Hypotheses: []string{
						"W ⊆ L.carrier",
					},
					Conclusion: "∀k:num. " +
						"    monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k) ⊆ " +
						"    L.carrier ∧ " +
						"    image(f, " +
						"        monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k)) = " +
						"    monoid_pow(λX:set(B). λY:set(B). fractional_mul(field_ring(K), image(f, S), X, Y), " +
						"        image(f, S), " +
						"        image(f, W), " +
						"        k)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[A]]("W")
					within := b.Assume()
					b.Induct("k")
					b.Base(
						"the zeroth powers are the subring and its image",
						By(
							Normalized,
							sInL,
							comm_monoid.MonoidPowDef.Inst[Set[A]](),
							comm_monoid.MonoidPowDef.Inst[Set[B]]()))
					b.Step(
						"the next powers are the products with W and with its image, which f carries one to the other",
						func(c *Argument, ih Fact) {
							current := c.TermAs[Set[A]](
								"monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k)")
							product := c.Have(
								"the product of W with the k-th power is a fractional ideal, so it lies in L",
								"fractional_mul(field_ring(L), "+
									"    S, "+
									"    W, "+
									"    monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k)) ⊆ "+
									"L.carrier",
								By(submodule.SubmoduleSubset.Read(c.Have(
									"which is a fractional ideal over S",
									"submodule(restrict_ring(field_ring(L), S), "+
										"    regular_module(field_ring(L)), "+
										"    fractional_mul(field_ring(L), "+
										"        S, "+
										"        W, "+
										"        monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k)))",
									By(subring, within, ih, fractional_ideal.FractionalMulSubmodule.Read(L).At(S, W, current))))))
							moved := c.Have(
								"f carries the product to the product of the images",
								"image(f, "+
									"    fractional_mul(field_ring(L), "+
									"        S, "+
									"        W, "+
									"        monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k))) = "+
									"fractional_mul(field_ring(K), "+
									"    image(f, S), "+
									"    image(f, W), "+
									"    image(f, monoid_pow(λX:set(A). λY:set(A). fractional_mul(field_ring(L), S, X, Y), S, W, k)))",
								By(
									L,
									K,
									hom,
									subring,
									within,
									ih,
									At(
										fractional_ideal.FractionalMulTransport,
										a.TermAs[FieldOps[A]]("L"),
										a.TermAs[FieldOps[B]]("K"),
										f,
										S,
										W,
										current)))
							c.Show(
								"the next powers, each the product of W, or of its image, with the power before",
								By(
									product,
									moved,
									ih,
									comm_monoid.MonoidPowDef.Inst[Set[A]](),
									comm_monoid.MonoidPowDef.Inst[Set[B]]()))
						})
				}))
			inverseOfJ := a.TermAs[Set[A]]("fractional_inverse(field_ring(L), S, J)")
			inverted := inverses.At(J)
			a.Show(
				"each signed power is a natural power of J, or of its inverse, and f carries these",
				By(
					bounded,
					inverted,
					powers.At(J, a.TermAs[Nat]("num_of_int(n)")),
					powers.At(inverseOfJ, a.TermAs[Nat]("num_of_int(-n)")),
					SignedIdealPowerDef.At(fieldL, S, J, n),
					SignedIdealPowerDef.At(fieldK, imageS, a.TermAs[Set[B]]("image(f, J)"), n)))
		}),
})}
