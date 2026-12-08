// generic_fibre.go — taking function fields, from the étale site of the
// geometric curve to the étale site of its function field: a functor, and a
// faithful one.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleGenericFibreFunctor — Taking function fields is a functor from the étale site of the geometric curve to the étale site of its function field: the function field of an object is finite over the geometric function field and separable, lying in the separable closure; the map of functions of a morphism agrees with an automorphism of the separable closure over the geometric function field, so fixes it; identities go to identities, the inclusion of a function field fixing it, and composites to composites, the map of a morphism carrying the function field of its target into that of its source.
var EtaleGenericFibreFunctor = etaleGenericFibreFunctorThm{family.Add(registry.ProofEntry{
	Name: "EtaleGenericFibreFunctor",
	Key:  "prop_915cd65aeb28d378",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). functor(«etaleSite», «fieldSite», «generic»)",
		func(a *Argument, x Fact) {
			M := smooth_curve.GeometricCurveAmbientField.Read(x)
			ambient := a.TermAs[FieldOps[A]]("X.ambient")
			F := a.TermAs[FieldOps[A]]("«separableField»")
			t := a.TermAs[A]("X.coordinate")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			G := a.TermAs[Set[A]]("«geometricField»")
			closure := a.TermAs[Set[A]]("separable_closure(X.ambient, «geometricField»)")
			objects := a.Have(
				"the function field of an object is a finite separable extension of the geometric function field",
				Statement{
					Binders:    "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{"U ∈ «etaleSite».objects"},
					Conclusion: "etale_chart_field(«separableField», U) ∈ «fieldSite».objects",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					separable := b.Have(
						"it lies in the separable closure, the carrier of the site's field",
						"etale_chart_field(«separableField», U) ⊆ separable_closure(X.ambient, «geometricField»)",
						Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
						BySets())
					finite := b.Have(
						"it is a subfield of the ambient field, finite over the geometric function field",
						"subfield(X.ambient, etale_chart_field(«separableField», U)) ∧ "+
							"«geometricField» ⊆ etale_chart_field(«separableField», U) ∧ "+
							"finite_extension(X.ambient, «geometricField», etale_chart_field(«separableField», U))",
						By(M, object, curve_etale_objects.EtaleChartIsCurve.Read(x).At(U)))
					b.Show(
						"so it is an object of the field's site",
						BySets(separable, finite, separable_closure.SeparableClosureDef.At(ambient, G)))
				}))
			fixes := a.Have(
				"the map of functions of a morphism fixes the geometric function field",
				Statement{
					Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{"f ∈ «etaleSite».morphisms"},
					Conclusion: "∀c:A. c ∈ «geometricField» ⇒ f.map(c) = c",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					morphism := b.Assume()
					b.FixAs[A]("c")
					inField := b.Assume()
					target := b.TermAs[etaleChart]("f.target")
					arrow := curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f)
					ends := b.Have(
						"its target is an object whose function field holds the geometric function field",
						"f.target ∈ «etaleSite».objects ∧ «geometricField» ⊆ etale_chart_field(«separableField», f.target)",
						By(M, morphism, arrow, curve_etale_objects.EtaleChartIsCurve.Read(x).At(target)))
					_, agrees := b.ObtainAs[Permutation[A]](
						"as a lift of the generic point, the map agrees on the target's "+
							"function field with an automorphism q of the separable closure",
						"∃q:permutation(A). "+
							"    q ∈ "+
							"    field_automorphisms(X.ambient, "+
							"        «geometricField», "+
							"        separable_closure(X.ambient, «geometricField»)) ∧ "+
							"    (∀y:A. y ∈ etale_chart_field(«separableField», f.target) ⇒ permutation_map(q, y) = f.map(y))",
						By(
							curve_etale_objects.SeparableFieldOn.Read(x),
							morphism,
							arrow,
							curve_etale_objects.EtaleArrowLift.At(F, t, chart0, chart1, f),
							curve_etale_places.GenericLiftAutomorphism.Read(x).At(target, b.TermAs[Fun[A, A]]("f.map"))))
					b.Show(
						"q fixes the geometric function field",
						BySets(inField, agrees, ends, field_automorphism.FieldAutomorphismsDef.At(ambient, G, closure)))
				}))
			maps := a.Have(
				"a morphism goes to the morphism of the field's site that its "+
					"map of functions gives between the function fields of its ends",
				Statement{
					Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{"f ∈ «etaleSite».morphisms"},
					Conclusion: "«generic».map(f) ∈ «fieldSite».morphisms ∧ " +
						"«fieldSite».source(«generic».map(f)) = «generic».obj(«etaleSite».source(f)) ∧ " +
						"«fieldSite».target(«generic».map(f)) = «generic».obj(«etaleSite».target(f))",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					morphism := b.Assume()
					source, target := b.TermAs[etaleChart]("f.source"), b.TermAs[etaleChart]("f.target")
					fieldOfSource := b.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)")
					fieldOfTarget := b.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
					mapOfF := b.TermAs[Fun[A, A]]("f.map")
					// The two sites cut a map off outside a function field with different
					// defaults: the curve's with the zero of the separable field, the field's
					// with junk. The image of f carries its map cut off the field's way.
					junk := b.TermAs[A]("junk")
					embedding := b.Have(
						"its ends are objects and its map a ring homomorphism of their function fields",
						"f.source ∈ «etaleSite».objects ∧ "+
							"f.target ∈ «etaleSite».objects ∧ "+
							"ring_homomorphism(«functionRing»(f.target), «functionRing»(f.source), f.map)",
						By(
							morphism,
							curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, f),
							curve_etale_objects.EtaleChartEmbeddingDef.At(F, chart0, chart1, source, target, mapOfF)))
					ring := b.Have(
						"read in the ambient field and normalized off the target's "+
							"function field, the map is a ring homomorphism still",
						"ring_homomorphism( "+
							"    restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», f.target)), "+
							"    restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», f.source)), "+
							"    normalize_on(etale_chart_field(«separableField», f.target), junk, f.map))",
						By(
							embedding,
							field.RestrictFieldRecords.At(ambient, closure, fieldOfTarget),
							field.RestrictFieldRecords.At(ambient, closure, fieldOfSource),
							ring_homomorphism.RingHomNormalize.At(
								b.TermAs[RingOps[A]](
									"restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», f.target))"),
								b.TermAs[RingOps[A]](
									"restrict_ring(field_ring(X.ambient), etale_chart_field(«separableField», f.source))"),
								junk,
								mapOfF),
							module_record.RestrictRingCarrier))
					fields := b.Have(
						"the function fields of its ends are objects of the field's "+
							"site, the target's holding the geometric function field",
						"etale_chart_field(«separableField», f.source) ∈ «fieldSite».objects ∧ "+
							"etale_chart_field(«separableField», f.target) ∈ «fieldSite».objects ∧ "+
							"«geometricField» ⊆ etale_chart_field(«separableField», f.target)",
						By(
							embedding,
							objects.At(source),
							objects.At(target),
							field_etale_site.FieldEtaleObjectIff.At(ambient, G, fieldOfTarget)))
					fixed := b.Have(
						"normalized off the target's function field, the map still fixes the geometric function field",
						Statement{
							Binders:    "∀c:A.",
							Hypotheses: []string{"c ∈ «geometricField»"},
							Conclusion: "normalize_on(etale_chart_field(«separableField», f.target), junk, f.map, c) = c",
						},
						BySets(fixes.At(f), morphism, fields, functions.NormalizeOnIn))
					arrow := b.Have(
						"so the map is a morphism of the field's site between the two function fields",
						"field_etale_morphism(etale_chart_field(«separableField», f.source), "+
							"    etale_chart_field(«separableField», f.target), "+
							"    f.map) ∈ "+
							"«fieldSite».morphisms",
						By(
							fixed,
							fields,
							ring,
							field_etale_site.FieldEtaleArrowIff.At(
								ambient,
								G,
								b.TermAs[MorphismTriple[Set[A], Fun[A, A]]](
									"field_etale_morphism(etale_chart_field(«separableField», f.source), "+
										"    etale_chart_field(«separableField», f.target), "+
										"    f.map)")),
							field_etale_site.FieldEtaleMorphismDef,
							functions.NormalizeOnIdempotent))
					b.Show(
						"which is the image of f, between the images of its ends",
						BySets(
							arrow,
							EtaleGenericFibreDef,
							curve_etale_objects.EtaleCategoryOperations,
							field_etale_site.FieldEtaleSiteDef,
							category.CategoryFromHomOperations,
							field_etale_site.FieldEtaleMorphismDef))
				}))
			identities := a.Have(
				"the identity of an object, the inclusion of its "+
					"function field, goes to the identity of that field",
				"∀U:prod(set(A), prod(set(A), set(A))). "+
					"    field_etale_morphism(etale_chart_field(«separableField», U), "+
					"        etale_chart_field(«separableField», U), "+
					"        normalize_on(etale_chart_field(«separableField», U), «separableField».zero, λx:A. x)) = "+
					"    «fieldSite».identity(etale_chart_field(«separableField», U))",
				Derive(func(b *Argument) {
					b.FixAs[etaleChart]("U")
					fieldOfU := b.TermAs[Set[A]]("etale_chart_field(«separableField», U)")
					zero := b.TermAs[A]("«separableField».zero")
					identity := b.TermAs[Fun[A, A]]("λx:A. x")
					b.Show(
						"the inclusion fixes the function field pointwise, so it names the identity",
						By(
							field_etale_site.FieldEtaleMorphismIdentity.At(
								ambient,
								G,
								fieldOfU,
								b.TermAs[Fun[A, A]](
									"normalize_on(etale_chart_field(«separableField», U), «separableField».zero, λx:A. x)")),
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								fieldOfU,
								zero,
								identity)))
				}))
			composites := a.Have(
				"a composite of morphisms goes to the composite of their images",
				Statement{
					Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"g ∈ «etaleSite».morphisms",
						"«etaleSite».target(f) = «etaleSite».source(g)",
					},
					Conclusion: "«generic».map(«etaleSite».compose(g, f)) = " +
						"«fieldSite».compose(«generic».map(g), «generic».map(f))",
				},
				Derive(func(b *Argument) {
					b.FixAs[etaleArrow]("f")
					g := b.FixAs[etaleArrow]("g")
					given := b.Assume()
					ring := b.Have(
						"the map of g is a ring homomorphism from the function "+
							"field of its target to that of its source, the target of f",
						"ring_homomorphism(«functionRing»(g.target), «functionRing»(f.target), g.map)",
						By(
							given,
							curve_etale_objects.EtaleCategoryOperations,
							curve_etale_objects.EtaleCategoryMorphismIff.At(F, t, chart0, chart1, g),
							curve_etale_objects.EtaleChartEmbeddingDef.At(
								F,
								chart0,
								chart1,
								b.TermAs[etaleChart]("g.source"),
								b.TermAs[etaleChart]("g.target"),
								b.TermAs[Fun[A, A]]("g.map"))))
					b.Show(
						"the composite's map is that of f after that of g, which "+
							"carries the function field of its target into that of f",
						By(
							given,
							ring_homomorphism.MapIn.Read(ring),
							field_etale_site.FieldEtaleMorphismComposite.At(
								ambient,
								G,
								b.TermAs[Set[A]]("etale_chart_field(«separableField», f.source)"),
								b.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)"),
								b.TermAs[Set[A]]("etale_chart_field(«separableField», g.target)"),
								b.TermAs[Fun[A, A]]("f.map"),
								b.TermAs[Fun[A, A]]("g.map")),
							EtaleGenericFibreDef,
							curve_etale_objects.EtaleCategoryOperations))
				}))
			a.Show(
				"objects, morphisms, identities and composites are carried over",
				By(
					composites,
					maps,
					identities,
					objects,
					curve_etale_objects.EtaleSiteCategory.Read(x),
					M,
					field_etale_site.FieldEtaleCategory.At(ambient, G),
					category.FunctorDef,
					EtaleGenericFibreDef,
					curve_etale_objects.EtaleCategoryOperations))
		}),
})}

// etaleGenericFibreFaithful — taking function fields is faithful on the
// étale site of the geometric curve: two morphisms between the same
// objects with one image have maps that agree on the function field of
// the target, and both maps are normalized off it.
var etaleGenericFibreFaithful = etaleGenericFibreFaithfulThm{family.Add(registry.ProofEntry{
	Name: "etaleGenericFibreFaithful",
	Key:  "prop_17136f32d16d09fd",
	Build: family.Theorem(
		"∀X:geometric_curve_on(A). faithful_functor(«etaleSite», «fieldSite», «generic»)",
		func(a *Argument, x Fact) {
			F := a.TermAs[FieldOps[A]]("«separableField»")
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			// The images carry the maps cut off outside the target's function field to
			// junk, the field's site's default; the maps themselves are cut off to the
			// zero of the separable field, the curve's site's.
			junk := a.TermAs[A]("junk")
			a.Show(
				"two parallel morphisms with one image are one",
				Unfold(category.FaithfulFunctorDef),
				Derive(func(b *Argument) {
					b.FixAs[etaleArrow]("f")
					b.FixAs[etaleArrow]("g")
					given := b.Assume()
					fieldOfTarget := b.TermAs[Set[A]]("etale_chart_field(«separableField», f.target)")
					mapOfF, mapOfG := b.TermAs[Fun[A, A]]("f.map"), b.TermAs[Fun[A, A]]("g.map")
					normalized := b.Have(
						"their images are one triple, so their maps agree once normalized off the target's function field",
						"normalize_on(etale_chart_field(«separableField», f.target), junk, f.map) = "+
							"normalize_on(etale_chart_field(«separableField», f.target), junk, g.map)",
						Derive(func(c *Argument) {
							c.Show(
								"the third parts of two equal triples are equal",
								By(
									c.Simplified(given, Fwd(field_etale_site.FieldEtaleMorphismDef)),
									category.MorphismTripleData.Inj))
						}))
					maps := b.Have(
						"both maps are zero off the target's function field, so they are one",
						"f.map = g.map",
						By(
							given,
							normalized,
							curve_etale_objects.EtaleChartEmbeddingDef.At(
								F,
								chart0,
								chart1,
								b.TermAs[etaleChart]("f.source"),
								b.TermAs[etaleChart]("f.target"),
								mapOfF),
							curve_etale_objects.EtaleChartEmbeddingDef.At(
								F,
								chart0,
								chart1,
								b.TermAs[etaleChart]("g.source"),
								b.TermAs[etaleChart]("g.target"),
								mapOfG),
							functions.NormalizeOnEqIff.At(fieldOfTarget, junk, mapOfF, mapOfG),
							functions.NormalizedEqIff.At(fieldOfTarget, b.TermAs[A]("«separableField».zero"), mapOfF, mapOfG)))
					b.Show(
						"two triples with the same ends and the same map are one",
						By(maps, given, category.MorphismTripleData.Ext))
				}))
		}),
})}
