// order_image.go — a ring automorphism of the field keeps orders at points: the
// order of the image of a function at the transported point of the image
// charts is the order of the function at the point.

package regular_point

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PointOrderImage — A ring automorphism of a field keeps orders at points: inside the image of a subfield K holding g and the chart of a point, the order of the image of g at the transported point of the image charts is the order of g at the point inside K. The automorphism carries the local ring at the point and its maximal ideal to those at the image point, the multiples of g to the multiples of its image and each signed power to the same power of the images; two sets are equal exactly when their images are, so both orders choose among the same integers.
var PointOrderImage = pointOrderImageThm{family.Add(registry.ProofEntry{
	Name: "PointOrderImage",
	Key:  "prop_501502036ff655eb",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀p:permutation(A). ∀K B₀ B₁:set(A). ∀P:prod(set(A), set(A)). ∀g:A.",
		Hypotheses: []string{
			"ring_isomorphism(field_ring(L), field_ring(L), permutation_map(p))",
			"subfield(L, K)",
			"subring(field_ring(L), point_chart(B₀, B₁, P))",
			"point_chart(B₀, B₁, P) ⊆ K",
			"prime_ideal(«R»(point_chart(B₀, B₁, P)), point_ideal(B₀, P))",
			"g ∈ K",
		},
		Conclusion: "regular_point_order(«R»(image(permutation_map(p), K)), " +
			"    image(permutation_map(p), B₀), " +
			"    image(permutation_map(p), B₁), " +
			"    lattice_pair_image(permutation_map(p), P), " +
			"    permutation_map(p, g)) = " +
			"regular_point_order(«R»(K), B₀, B₁, P, g)",
		Abbrev: Abbrev{
			{Name: "R", Text: "restrict_ring(field_ring(L))"},
			{Name: "localB", Text: "subring_localization(field_ring(L), " +
				"    point_chart(B₀, B₁, P), " +
				"    point_ideal(B₀, P))"},
			{Name: "maximalB", Text: "ideal_span(«R»(«localB»), point_ideal(B₀, P))"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			p *Expr[Permutation[A]],
			K, B0, B1 *Expr[Set[A]],
			P *Expr[Prod[Set[A], Set[A]]],
			g *Expr[A],
			automorphism, subfield, subringChart, chartInK, prime, gInK Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("L")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			restricted := a.TermAs[RingOps[A]]("«R»(K)")
			imageK := a.TermAs[Set[A]]("image(permutation_map(p), K)")
			chart := a.TermAs[Set[A]]("point_chart(B₀, B₁, P)")
			ideal := a.TermAs[Set[A]]("point_ideal(B₀, P)")
			local := a.TermAs[Set[A]]("«localB»")
			maximal := a.TermAs[Set[A]]("«maximalB»")
			kInField := a.Have(
				"the subfield lies in the field",
				"K ⊆ L.carrier",
				By(subfield, At(field.SubfieldDef.Inst[A](), ambient, K)))
			localRing := a.Conjuncts(
				a.Have(
					"the local ring at the point inside K is the local ring inside the field, and lies in K",
					"point_local_ring(«R»(K), B₀, B₁, P) = «localB» ∧ «localB» ⊆ K",
					By(
						subfield,
						subringChart,
						prime,
						chartInK,
						At(PointLocalRingDef.Inst[A](), restricted, B0, B1, P),
						At(Read(subring_localization.SubfieldLocalization, L), K, chart, ideal))),
				"the local ring at the point inside K is the local ring inside the field",
				"which lies in K")
			localEq, localInK := localRing[0], localRing[1]
			laws := a.Have(
				"the local ring is a subring holding its maximal ideal",
				"subring(field_ring(L), «localB») ∧ «maximalB» ⊆ «localB»",
				By(subringChart, prime, subring_localization.LocalExtensionLaws.Read(L).At(chart, ideal)))
			bounds := a.Have(
				"so the local ring lies in the field, and its maximal ideal in K",
				"«localB» ⊆ L.carrier ∧ «maximalB» ⊆ K",
				BySets(kInField, localInK, laws))
			hom := a.Have(
				"the automorphism is a ring homomorphism",
				"ring_homomorphism(field_ring(L), field_ring(L), permutation_map(p))",
				By(automorphism, ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma)))
			kRing := a.Have(
				"the subfield is a subring of the field",
				"subring(field_ring(L), K)",
				By(subfield, field.SubfieldSubring.Read(L).At(K)))
			idealIn := a.Have(
				"the point's ideal lies in its chart, inside K, and the chart in the local ring",
				"point_ideal(B₀, P) ⊆ point_chart(B₀, B₁, P) ∧ "+
					"point_ideal(B₀, P) ⊆ K ∧ "+
					"point_ideal(B₀, P) ⊆ «localB»",
				BySets(
					chartInK,
					ring_ideal.IdealSubset.Read(ring_ideal.PrimeIdealIdeal.Read(prime)),
					subring_localization.LocalRingSubring.Read(L).At(chart, ideal),
					subringChart,
					prime))
			bridged := a.Have(
				"restricted to K, and to the local ring, the automorphism is an isomorphism onto the image",
				"ring_isomorphism(«R»(K), «R»(image(permutation_map(p), K)), permutation_map(p)) ∧ "+
					"ring_isomorphism(«R»(«localB»), «R»(image(permutation_map(p), «localB»)), permutation_map(p))",
				By(
					automorphism,
					kRing,
					laws,
					At(ring_homomorphism.IsomorphismRestrict, fieldRing, fieldRing, sigma, K),
					At(ring_homomorphism.IsomorphismRestrict, fieldRing, fieldRing, sigma, local)))
			restrictedImage := a.TermAs[RingOps[A]]("«R»(image(permutation_map(p), K))")
			localized := a.Have(
				"so it carries the localization of the chart at the point inside K to that of the images",
				"image(permutation_map(p), "+
					"    subring_localization(«R»(K), point_chart(B₀, B₁, P), point_ideal(B₀, P))) = "+
					"subring_localization(«R»(image(permutation_map(p), K)), "+
					"    image(permutation_map(p), point_chart(B₀, B₁, P)), "+
					"    image(permutation_map(p), point_ideal(B₀, P)))",
				By(
					bridged,
					chartInK,
					idealIn,
					At(subring_localization.LocalizationImage, restricted, restrictedImage, sigma, chart, ideal)))
			spanned := a.Have(
				"and the ideal the point's ideal generates in the "+
					"local ring to the one its image generates in the image",
				"image(permutation_map(p), «maximalB») = "+
					"ideal_span(«R»(image(permutation_map(p), «localB»)), "+
					"    image(permutation_map(p), point_ideal(B₀, P)))",
				By(
					bridged,
					idealIn,
					At(
						ring_homomorphism.IdealSpanImage,
						a.TermAs[RingOps[A]]("«R»(«localB»)"),
						a.TermAs[RingOps[A]]("«R»(image(permutation_map(p), «localB»))"),
						sigma,
						ideal)))
			imageLocal := a.Have(
				"the local ring at the image point inside the image of K is the image of the local ring",
				"point_local_ring(«R»(image(permutation_map(p), K)), "+
					"    image(permutation_map(p), B₀), "+
					"    image(permutation_map(p), B₁), "+
					"    lattice_pair_image(permutation_map(p), P)) = "+
					"image(permutation_map(p), «localB»)",
				By(
					localized,
					localEq,
					At(PointLocalRingDef.Inst[A](), restricted, B0, B1, P),
					At(
						PointLocalRingDef.Inst[A](),
						a.TermAs[RingOps[A]]("«R»(image(permutation_map(p), K))"),
						a.TermAs[Set[A]]("image(permutation_map(p), B₀)"),
						a.TermAs[Set[A]]("image(permutation_map(p), B₁)"),
						a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(p), P)")),
					At(invertible_lattice_pair.PointChartImage, p, B0, B1, P)))
			maximalIdeal := a.Have(
				"the maximal ideal at the point is the ideal the point's ideal generates in the local ring",
				"ideal_span(restrict_ring(«R»(K), point_local_ring(«R»(K), B₀, B₁, P)), point_ideal(B₀, P)) = "+
					"«maximalB»",
				By(
					localEq,
					At(
						module_record.RestrictRingTwice.Inst[A](),
						fieldRing,
						K,
						a.TermAs[Set[A]]("point_local_ring(«R»(K), B₀, B₁, P)"))))
			imageMaximal := a.Have(
				"and the maximal ideal at the image point is its image",
				"ideal_span(restrict_ring(«R»(image(permutation_map(p), K)), "+
					"        point_local_ring(«R»(image(permutation_map(p), K)), "+
					"            image(permutation_map(p), B₀), "+
					"            image(permutation_map(p), B₁), "+
					"            lattice_pair_image(permutation_map(p), P))), "+
					"    point_ideal(image(permutation_map(p), B₀), lattice_pair_image(permutation_map(p), P))) = "+
					"image(permutation_map(p), «maximalB»)",
				By(
					spanned,
					imageLocal,
					At(
						module_record.RestrictRingTwice.Inst[A](),
						fieldRing,
						imageK,
						a.TermAs[Set[A]](
							"point_local_ring(«R»(image(permutation_map(p), K)), "+
								"    image(permutation_map(p), B₀), "+
								"    image(permutation_map(p), B₁), "+
								"    lattice_pair_image(permutation_map(p), P))")),
					At(invertible_lattice_pair.PointChartImage, p, B0, B1, P)))
			multiplicative := a.Have(
				"on the local ring the automorphism carries the product with g to the product with the image of g",
				"∀x:A. x ∈ «localB» ⇒ permutation_map(p, g * x) = permutation_map(p, g) * permutation_map(p, x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inLocal := b.Assume()
					members := b.Have(
						"g and x lie in the field",
						"g ∈ L.carrier ∧ x ∈ L.carrier",
						BySets(gInK, inLocal, bounds, kInField))
					b.Show(
						"a ring homomorphism is multiplicative",
						By(members, ring_homomorphism.MapMul.Read(hom).AsFact().At(g, x)))
				}))
			multiples := a.Have(
				"so the image of the multiples of g in the local "+
					"ring are the multiples of the image of g in its image",
				"image(permutation_map(p), image(L.mul(g), «localB»)) = "+
					"image(L.mul(permutation_map(p, g)), image(permutation_map(p), «localB»))",
				By(
					multiplicative,
					At(
						set_image.ImageSquare.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[A](), TypeBinder.BindC[A](), TypeBinder.BindD[A]()),
						a.TermAs[Fun[A, A]]("L.mul(g)"),
						sigma,
						sigma,
						a.TermAs[Fun[A, A]]("L.mul(permutation_map(p, g))"),
						local)))
			imageField := a.Have(
				"the image of the subfield is a subfield",
				"subfield(L, image(permutation_map(p), K))",
				By(
					L,
					subfield,
					hom,
					kRing,
					At(
						ring_homomorphism.RingHomRestrictSource.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						fieldRing,
						fieldRing,
						sigma,
						K),
					At(
						ring_homomorphism.SubfieldHomomorphismEmbedding.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						ambient,
						ambient,
						K,
						sigma)))
			fieldK := a.TermAs[FieldOps[A]]("restrict_field(L, K)")
			fieldImage := a.TermAs[FieldOps[A]]("restrict_field(L, image(permutation_map(p), K))")
			fields := a.Have(
				"K and its image are fields, and the field restricted to each is the ring of that field",
				"field_on(restrict_field(L, K)) ∧ "+
					"field_on(restrict_field(L, image(permutation_map(p), K))) ∧ "+
					"«R»(K) = field_ring(restrict_field(L, K)) ∧ "+
					"«R»(image(permutation_map(p), K)) = field_ring(restrict_field(L, image(permutation_map(p), K)))",
				By(
					subfield,
					imageField,
					field.SubfieldFieldOn.Read(L).At(K),
					field.SubfieldFieldOn.Read(L).At(imageK),
					At(module_record.RestrictRingDef.Inst[A](), fieldRing, K),
					At(module_record.RestrictRingDef.Inst[A](), fieldRing, imageK),
					At(field.FieldRingDef.Inst[A](), ambient),
					At(field.FieldRingDef.Inst[A](), fieldK),
					At(field.FieldRingDef.Inst[A](), fieldImage),
					At(field.RestrictFieldDef.Inst[A](), ambient, K),
					At(field.RestrictFieldDef.Inst[A](), ambient, imageK)))
			inK := a.Have(
				"the local ring is a subring of the field of K, which holds the maximal ideal",
				"subring(field_ring(restrict_field(L, K)), «localB») ∧ «maximalB» ⊆ restrict_field(L, K).carrier",
				By(
					laws,
					localInK,
					bounds,
					fields,
					comm_ring.SubringRestrict.At(fieldRing, local, K),
					At(field.RestrictFieldDef.Inst[A](), ambient, K)))
			powers := a.Have(
				"each signed power of the maximal ideal goes to the same power of its image",
				"∀n:int. "+
					"    image(permutation_map(p), signed_ideal_power(«R»(K), «localB», «maximalB», n)) = "+
					"    signed_ideal_power(«R»(image(permutation_map(p), K)), "+
					"        image(permutation_map(p), «localB»), "+
					"        image(permutation_map(p), «maximalB»), "+
					"        n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Int]("n")
					b.Show(
						"the automorphism is an isomorphism of the field of K onto the field of its image",
						By(
							bridged,
							fields,
							inK,
							At(signed_power.SignedPowerTransport, fieldK, fieldImage, sigma, local, maximal, n)))
				}))
			same := a.Have(
				"an integer is the order of the image of g at the image "+
					"point exactly when it is the order of g at the point",
				"∀n:int. "+
					"    image(L.mul(permutation_map(p, g)), image(permutation_map(p), «localB»)) = "+
					"    signed_ideal_power(«R»(image(permutation_map(p), K)), "+
					"        image(permutation_map(p), «localB»), "+
					"        image(permutation_map(p), «maximalB»), "+
					"        n) ⇔ "+
					"    image(L.mul(g), «localB») = signed_ideal_power(«R»(K), «localB», «maximalB», n)",
				Derive(func(b *Argument) {
					b.FixAs[Int]("n")
					b.Show(
						"two sets are equal exactly when their images are",
						By(
							multiples,
							powers,
							At(
								symmetric_group.PermutationImageEq,
								p,
								b.TermAs[Set[A]]("image(L.mul(g), «localB»)"),
								b.TermAs[Set[A]]("signed_ideal_power(«R»(K), «localB», «maximalB», n)"))))
				}))
			a.Show(
				"so the two orders choose among the same integers",
				Unfold(RegularPointOrderDef),
				By(same, localEq, imageLocal, maximalIdeal, imageMaximal))
		}),
})}
