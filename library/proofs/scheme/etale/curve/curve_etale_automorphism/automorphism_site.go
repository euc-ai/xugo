// automorphism_site.go — the étale site and the transport along a
// permutation read by their definitions: what an object and a morphism of
// the site are, its source, target, identity and composite, the value of
// the transport at an object and at a morphism, and the three rings of the
// image of a triple.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// TransportValues — The transport along a permutation sends an object to the triple of the images of its rings and a morphism to the conjugate of its map, normalized on the function field of the image of its target, between the images of its source and target.
var TransportValues = transportValuesThm{family.Add(registry.ProofEntry{
	Name: "TransportValues",
	Key:  "prop_e97f69979b6f9a9e",
	Build: family.Theorem(
		"∀F:field_ops(A). "+
			"∀p:permutation(A). "+
			"∀U:prod(set(A), prod(set(A), set(A))). "+
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
			"    curve_etale_automorphism(F, p).obj(U) = etale_chart_image(permutation_map(p), U) ∧ "+
			"    curve_etale_automorphism(F, p).map(f) = "+
			"    mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
			"        etale_chart_image(permutation_map(p), f.target), "+
			"        normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
			"            F.zero, "+
			"            permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p))))",
		func(a *Argument) {
			a.Show(
				"the transport is the functor record of these two maps, read at its two fields",
				By(CurveEtaleAutomorphismDef, category.FunctorObjDef, category.FunctorMapDef))
		}),
})}

// ChartImageComponents — The three rings of the image of a triple under a map are the images of its three rings.
var ChartImageComponents = chartImageComponentsThm{family.Add(registry.ProofEntry{
	Name: "ChartImageComponents",
	Key:  "prop_65c5d6d871866d56",
	Build: family.Theorem(
		"∀τ:(A → A). ∀U:prod(set(A), prod(set(A), set(A))). "+
			"    fst(etale_chart_image(τ, U)) = image(τ, fst(U)) ∧ "+
			"    fst(snd(etale_chart_image(τ, U))) = image(τ, fst(snd(U))) ∧ "+
			"    snd(snd(etale_chart_image(τ, U))) = image(τ, snd(snd(U)))",
		func(a *Argument, τ *Arrow[A, A], U *Expr[etaleChart]) {
			first := a.TermAs[Set[A]]("image(τ, fst(U))")
			second := a.TermAs[Set[A]]("image(τ, fst(snd(U)))")
			third := a.TermAs[Set[A]]("image(τ, snd(snd(U)))")
			rest := a.TermAs[Prod[Set[A], Set[A]]]("(image(τ, fst(snd(U))), image(τ, snd(snd(U))))")
			outerFst := pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Prod[Set[A], Set[A]]]())
			outerSnd := pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Prod[Set[A], Set[A]]]())
			innerFst := pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]())
			innerSnd := pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]())
			a.Show(
				"the image is the triple of the three images, read at its components",
				By(
					At(EtaleChartImageDef.Inst[A](), τ, U),
					At(outerFst, first, rest),
					At(outerSnd, first, rest),
					At(innerFst, second, third),
					At(innerSnd, second, third)))
		}),
})}

// EtaleSiteParts — The étale site over a base read by its definition: an object is a chart pair, a morphism has objects as source and target and an embedding as map, and the source, the target, the identity and the composite are those of triples of a source, a target and a map of functions.
var EtaleSiteParts = etaleSitePartsThm{family.Add(registry.ProofEntry{
	Name: "EtaleSiteParts",
	Key:  "prop_d98976597f2a611c",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Conclusion: "(U ∈ «site».objects ⇔ etale_chart_pair(F, t, A₀, A₁, U)) ∧ " +
			"(f ∈ «site».morphisms ⇔ " +
			"    etale_chart_pair(F, t, A₀, A₁, f.source) ∧ " +
			"    etale_chart_pair(F, t, A₀, A₁, f.target) ∧ " +
			"    etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)) ∧ " +
			"«site».source(f) = f.source ∧ " +
			"«site».target(f) = f.target ∧ " +
			"«site».identity(U) = " +
			"mk_morphism(U, U, normalize_on(etale_chart_field(F, U), F.zero, λx:A. x)) ∧ " +
			"«site».compose(g, f) = mk_morphism(f.source, g.target, f.map ∘ g.map)",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			t *Expr[A],
			A0, A1 *Expr[Set[A]],
			U *Expr[etaleChart],
			f, g *Expr[etaleArrow],
		) {
			definition := At(curve_etale_objects.CurveEtaleCategoryDef.Inst[A](), F, t, A0, A1)
			objects := a.Have(
				"the objects are the chart pairs",
				"U ∈ «site».objects ⇔ etale_chart_pair(F, t, A₀, A₁, U)",
				By(definition, category.CategoryFromHomDef, category.CategoryObjectsDef))
			morphisms := a.Have(
				"the morphisms are the triples of two objects and an embedding",
				"f ∈ «site».morphisms ⇔ "+
					"etale_chart_pair(F, t, A₀, A₁, f.source) ∧ "+
					"etale_chart_pair(F, t, A₀, A₁, f.target) ∧ "+
					"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
				By(definition, category.CategoryFromHomDef, category.CategoryMorphismsDef))
			ends := a.Have(
				"the source and the target are those of the triple",
				"«site».source(f) = f.source ∧ «site».target(f) = f.target",
				By(definition, category.CategoryFromHomDef, category.CategorySourceDef, category.CategoryTargetDef))
			identity := a.Have(
				"the identity is the identity map, zero off the function field",
				"«site».identity(U) = mk_morphism(U, U, normalize_on(etale_chart_field(F, U), F.zero, λx:A. x))",
				By(definition, category.CategoryFromHomDef, category.CategoryIdentityDef))
			composite := a.Have(
				"the composite composes the maps of functions in the opposite order",
				"«site».compose(g, f) = mk_morphism(f.source, g.target, f.map ∘ g.map)",
				By(definition, category.CategoryFromHomDef, category.CategoryComposeDef))
			a.Show(
				"the six readings together",
				By(objects, morphisms, ends, identity, composite))
		}),
})}

// ChartFieldImage — A ring automorphism of a field carries the function field of a triple whose overlap ring lies in the field to the function field of the image triple: the function field is the localization of the overlap ring at zero inside the field, and the automorphism keeps the field and zero.
var ChartFieldImage = chartFieldImageThm{family.Add(registry.ProofEntry{
	Name: "ChartFieldImage",
	Key:  "prop_e24ffd688dbdf3be",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀p:permutation(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
			"snd(snd(U)) ⊆ F.carrier",
		},
		Conclusion: "etale_chart_field(F, etale_chart_image(permutation_map(p), U)) = " +
			"image(permutation_map(p), etale_chart_field(F, U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			automorphism, overlapIn Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			hom := a.Have(
				"the automorphism is a ring homomorphism of the field",
				"ring_homomorphism(field_ring(F), field_ring(F), permutation_map(p))",
				By(automorphism, ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma)))
			zero := a.Have(
				"the automorphism keeps the zero ideal",
				"image(permutation_map(p), {F.zero}) = {F.zero}",
				BySets(ring_homomorphism.MapZero.Read(hom)))
			zeroIn := a.Have(
				"which lies in the field",
				"{F.zero} ⊆ F.carrier",
				BySets(comm_ring.ZeroIn.Read(field.RingOn.Read(F))))
			localized := a.Have(
				"the image of the localization of the overlap ring is the localization of the images",
				"image(permutation_map(p), subring_localization(field_ring(F), snd(snd(U)), {F.zero})) = "+
					"subring_localization(field_ring(F), "+
					"    image(permutation_map(p), snd(snd(U))), "+
					"    image(permutation_map(p), {F.zero}))",
				By(
					automorphism,
					overlapIn,
					zeroIn,
					subring_localization.LocalizationImage.At(
						fieldRing, fieldRing, sigma, a.TermAs[Set[A]]("snd(snd(U))"), a.TermAs[Set[A]]("{F.zero}"))))
			component := a.Have(
				"the overlap ring of the image triple is the image of the overlap ring",
				"snd(snd(etale_chart_image(permutation_map(p), U))) = image(permutation_map(p), snd(snd(U)))",
				By(ChartImageComponents.At(sigma, U)))
			a.Show(
				"read at zero and at the overlap ring of the image, this is the claim",
				zero.Rw(),
				Unfold(curve_etale_objects.EtaleChartFieldDef),
				component.Rw(),
				By(localized))
		}),
})}

// ChartPointsImage — A ring automorphism of a field carries the closed points of a triple of subrings of the field, the two charts inside the overlap, onto the closed points of the image triple: a closed point goes to a closed point, and a closed point of the image is the transport of its own transport along the inverse.
var ChartPointsImage = chartPointsImageThm{family.Add(registry.ProofEntry{
	Name: "ChartPointsImage",
	Key:  "prop_4e17a9a2b7939a3d",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀p:permutation(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
			"subring(field_ring(F), fst(U))",
			"subring(field_ring(F), fst(snd(U)))",
			"subring(field_ring(F), snd(snd(U)))",
			"fst(U) ⊆ snd(snd(U))",
			"fst(snd(U)) ⊆ snd(snd(U))",
		},
		Conclusion: "etale_chart_points(F, etale_chart_image(permutation_map(p), U)) = " +
			"image(lattice_pair_image(permutation_map(p)), etale_chart_points(F, U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			automorphism, firstRing, secondRing, overlapRing, firstInOverlap, secondInOverlap Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			first := a.TermAs[Set[A]]("fst(U)")
			second := a.TermAs[Set[A]]("fst(snd(U))")
			third := a.TermAs[Set[A]]("snd(snd(U))")
			components := a.Have(
				"the rings of the image triple are the images of the rings",
				"fst(etale_chart_image(permutation_map(p), U)) = image(permutation_map(p), fst(U)) ∧ "+
					"fst(snd(etale_chart_image(permutation_map(p), U))) = image(permutation_map(p), fst(snd(U))) ∧ "+
					"snd(snd(etale_chart_image(permutation_map(p), U))) = image(permutation_map(p), snd(snd(U)))",
				By(ChartImageComponents.At(sigma, U)))
			rings := a.Conjuncts(
				components,
				"the first ring of the image is the image of the first ring",
				"the second ring of the image is the image of the second ring",
				"the overlap ring of the image is the image of the overlap ring")
			forward := a.Have(
				"the transport of a closed point is a closed point of the image triple",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ etale_chart_points(F, U)",
					},
					Conclusion: "lattice_pair_image(permutation_map(p), P) ∈ " +
						"etale_chart_points(F, etale_chart_image(permutation_map(p), U))",
				},
				Derive(func(b *Argument) {
					P := b.FixAs[Prod[Set[A], Set[A]]]("P")
					point := b.Assume()
					b.Do(Unfold(curve_etale_objects.EtaleChartPointsDef), rings[0].Rw(), rings[1].Rw(), rings[2].Rw())
					b.Show(
						"a closed point of the three rings goes to a closed point of their images",
						By(
							point,
							firstRing,
							secondRing,
							overlapRing,
							firstInOverlap,
							secondInOverlap,
							automorphism,
							smooth_curve.ClosedPointImage.Read(F).At(p, first, second, third, P)))
				}))
			backward := a.Have(
				"the transport along the inverse of a closed point of the image triple is a closed point",
				Statement{
					Binders: "∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{
						"Q ∈ etale_chart_points(F, etale_chart_image(permutation_map(p), U))",
					},
					Conclusion: "lattice_pair_image(«τ», Q) ∈ etale_chart_points(F, U)",
				},
				Derive(func(b *Argument) {
					Q := b.FixAs[Prod[Set[A], Set[A]]]("Q")
					point := b.Assume()
					b.Do(Unfold(curve_etale_objects.EtaleChartPointsDef), rings[0].Rw(), rings[1].Rw(), rings[2].Rw())
					inverseAutomorphism := b.Have(
						"the inverse permutation is an automorphism of the field",
						"ring_isomorphism(field_ring(F), field_ring(F), «τ»)",
						By(automorphism, ring_homomorphism.PermutationIsomorphismInverse.At(fieldRing, p)))
					images := b.Have(
						"the images of the three rings are subrings of the field, "+
							"the images of the charts inside the image of the overlap",
						"subring(field_ring(F), image(permutation_map(p), fst(U))) ∧ "+
							"subring(field_ring(F), image(permutation_map(p), fst(snd(U)))) ∧ "+
							"subring(field_ring(F), image(permutation_map(p), snd(snd(U)))) ∧ "+
							"image(permutation_map(p), fst(U)) ⊆ image(permutation_map(p), snd(snd(U))) ∧ "+
							"image(permutation_map(p), fst(snd(U))) ⊆ image(permutation_map(p), snd(snd(U)))",
						By(
							automorphism,
							firstRing,
							secondRing,
							overlapRing,
							firstInOverlap,
							secondInOverlap,
							ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, sigma),
							ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, first),
							ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, second),
							ring_homomorphism.SubringImage.At(fieldRing, fieldRing, sigma, third),
							set_image.ImageSubset.At(sigma, first, third),
							set_image.ImageSubset.At(sigma, second, third)))
					carried := b.Have(
						"the inverse carries the point to a closed point of the images of the images",
						"curve_closed_point(field_ring(F), "+
							"    image(«τ», image(permutation_map(p), fst(U))), "+
							"    image(«τ», image(permutation_map(p), fst(snd(U)))), "+
							"    image(«τ», image(permutation_map(p), snd(snd(U)))), "+
							"    lattice_pair_image(«τ», Q))",
						By(
							inverseAutomorphism,
							images,
							point,
							smooth_curve.ClosedPointImage.Read(F).At(
								b.TermAs[Permutation[A]]("permutation_inverse(p)"),
								b.TermAs[Set[A]]("image(permutation_map(p), fst(U))"),
								b.TermAs[Set[A]]("image(permutation_map(p), fst(snd(U)))"),
								b.TermAs[Set[A]]("image(permutation_map(p), snd(snd(U)))"),
								Q)))
					back := b.Simplified(carried, Fwd(symmetric_group.PermutationImageInverse))
					b.Show(
						"the images of the images are the three rings",
						By(back))
				}))
			a.Show(
				"a closed point of the image triple is the transport of its transport along the inverse",
				BySets(forward, backward, At(invertible_lattice_pair.LatticePairImageInverse, p)))
		}),
})}
