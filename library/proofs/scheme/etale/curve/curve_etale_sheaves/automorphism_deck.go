// automorphism_deck.go — an automorphism of the ambient field that fixes
// the base's charts pointwise is naturally isomorphic to the identity of
// the étale site: each object W maps to its transport by the morphism
// whose map of functions is the inverse automorphism, and these morphisms
// commute with every morphism of the site. Read at the geometric curve, an
// automorphism of the separable closure over the geometric function field
// is the identity on the curve itself and on its first Čech cohomology.

package curve_etale_sheaves

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// deckTransformation — An automorphism of the field that fixes the base's charts pointwise gives each object of the étale site a morphism to its transport whose map of functions is the inverse automorphism, and these morphisms commute with the morphisms of the site: the inverse carries the function field of the transport back onto that of the object, fixing the charts; and both composites around a morphism f are zero off the function field of the transport of its target, where each is f.map after the inverse.
var deckTransformation = deckTransformationThm{family.Add(registry.ProofEntry{
	Name: "deckTransformation",
	Key:  "prop_3b32c8990aebd6dd",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"∀x:A. x ∈ A₀ ∪ A₁ ⇒ permutation_map(p, x) = x",
			"category(«site»)",
		},
		Conclusion: "(∀W:prod(set(A), prod(set(A), set(A))). " +
			"    W ∈ «site».objects ⇒ " +
			"    «deck»(W) ∈ category_hom(«site», W, curve_etale_automorphism(F, p).obj(W))) ∧ " +
			"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ «site».morphisms ⇒ " +
			"    «site».compose(curve_etale_automorphism(F, p).map(f), «deck»(f.source)) = " +
			"    «site».compose(«deck»(f.target), f))",
		Abbrev: Abbrev{
			// The morphism from W to its transport whose map of functions is the inverse of p.
			{Name: "deck", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    mk_morphism(W, " +
				"        etale_chart_image(permutation_map(p), W), " +
				"        normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), " +
				"            F.zero, " +
				"            «τ»))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, A01 *Expr[Set[A]],
		p *Expr[Permutation[A]],
		baseIn, base, automorphism, fixed, isCategory Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
		inverse := a.TermAs[Fun[A, A]]("«τ»")
		zero := a.TermAs[A]("F.zero")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		etaleSite := a.TermAs[CategoryOps[etaleChart, etaleArrow]]("«site»")
		transport := a.TermAs[category.FunctorOps[etaleChart, etaleArrow, etaleChart, etaleArrow]](
			"curve_etale_automorphism(F, p)")
		iso := a.Have(
			"a chart automorphism is a ring automorphism of the field",
			"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
			By(
				automorphism,
				At(invertible_lattice_pair.ChartAutomorphismDef.Inst[A](), ambient, A0, A1, A01, sigma)))
		functorial := a.Have(
			"the transport is a functor of the site",
			"functor(«site», «site», curve_etale_automorphism(F, p))",
			By(
				baseIn,
				base,
				automorphism,
				isCategory,
				curve_etale_automorphism.AutomorphismTransportFunctor.Read(F).At(t, A0, A1, A01, p)))
		objects := a.Have(
			"each object maps to its transport by the morphism whose map is the inverse of p",
			Statement{
				Binders:    "∀W:prod(set(A), prod(set(A), set(A))).",
				Hypotheses: []string{"W ∈ «site».objects"},
				Conclusion: "«deck»(W) ∈ category_hom(«site», W, curve_etale_automorphism(F, p).obj(W))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[etaleChart]("W")
				object := b.Assume()
				image := b.TermAs[etaleChart]("etale_chart_image(permutation_map(p), W)")
				fieldOfW := b.TermAs[Set[A]]("etale_chart_field(F, W)")
				imageField := b.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), W))")
				deckMap := b.TermAs[Fun[A, A]](
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), F.zero, «τ»)")
				deckW := b.TermAs[etaleArrow](
					"mk_morphism(W, " +
						"    etale_chart_image(permutation_map(p), W), " +
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), F.zero, «τ»))")
				pairs := b.Have(
					"W and its transport are chart pairs",
					"etale_chart_pair(F, t, A₀, A₁, W) ∧ "+
						"etale_chart_pair(F, t, A₀, A₁, etale_chart_image(permutation_map(p), W))",
					By(
						object,
						baseIn,
						base,
						automorphism,
						curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, W),
						curve_etale_automorphism.ChartPairImage.Read(F).At(t, A0, A1, A01, p, W)))
				rings := b.Have(
					"the base's charts lie in the chart rings of the transport, which lie "+
						"in its function field, and the overlap ring of W lies in the field",
					"A₀ ⊆ fst(etale_chart_image(permutation_map(p), W)) ∧ "+
						"A₁ ⊆ fst(snd(etale_chart_image(permutation_map(p), W))) ∧ "+
						"fst(etale_chart_image(permutation_map(p), W)) ∪ "+
						"fst(snd(etale_chart_image(permutation_map(p), W))) ⊆ "+
						"etale_chart_field(F, etale_chart_image(permutation_map(p), W)) ∧ "+
						"snd(snd(W)) ⊆ F.carrier",
					By(
						pairs,
						curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, W),
						curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, image)))
				fieldImage := b.Have(
					"the function field of the transport is the image of that of W",
					"etale_chart_field(F, etale_chart_image(permutation_map(p), W)) = "+
						"image(permutation_map(p), etale_chart_field(F, W))",
					By(iso, rings, curve_etale_automorphism.ChartFieldImage.Read(F).At(p, W)))
				homomorphism := b.Have(
					"so the inverse of p restricts to a ring homomorphism "+
						"of it, a subfield of F, onto the function field of W",
					"ring_homomorphism(restrict_ring(field_ring(F), "+
						"        etale_chart_field(F, etale_chart_image(permutation_map(p), W))), "+
						"    restrict_ring(field_ring(F), etale_chart_field(F, W)), "+
						"    «τ»)",
					By(
						iso,
						fieldImage,
						pairs,
						curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, image),
						curve_etale_objects.ChartFieldSubfield.Read(F).At(image),
						field.SubfieldSubring.Read(F).At(imageField),
						ring_homomorphism.PermutationIsomorphismInverse.At(fieldRing, p),
						symmetric_group.PermutationImageInverse.At(p, fieldOfW),
						ring_homomorphism.IsomorphismRestrict.At(fieldRing, fieldRing, inverse, imageField),
						ring_homomorphism.RingIsomorphismDef))
				fixes := b.Have(
					"the map fixes the base's charts, which lie in the function field of the transport",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ A₀ ∪ A₁"},
						Conclusion: "normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), " +
							"    F.zero, " +
							"    «τ», " +
							"    x) = " +
							"x",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						member := c.Assume()
						inField := c.Have(
							"x lies in the function field of the transport",
							"x ∈ etale_chart_field(F, etale_chart_image(permutation_map(p), W))",
							BySets(member, rings))
						c.Show(
							"there the map is the inverse of p, which fixes x since p does",
							By(
								inField,
								member,
								fixed.At(x),
								At(
									functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
									imageField,
									zero,
									inverse,
									x),
								At(symmetric_group.MapInverse.Inst[A](), p, x)))
					}))
				carries := b.Have(
					"and carries the chart rings of the transport, the images of those of W, back into them",
					"image( "+
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), F.zero, «τ»), "+
						"    fst(etale_chart_image(permutation_map(p), W))) ⊆ "+
						"fst(W) ∧ "+
						"image( "+
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), F.zero, «τ»), "+
						"    fst(snd(etale_chart_image(permutation_map(p), W)))) ⊆ "+
						"fst(snd(W))",
					BySets(
						rings,
						At(
							functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							imageField,
							zero,
							inverse),
						curve_etale_automorphism.ChartImageComponents.At(sigma, W),
						symmetric_group.MapInverse))
				embedding := b.Have(
					"so the map embeds the function field of the transport in that of W",
					"etale_chart_embedding(F, "+
						"    A₀, "+
						"    A₁, "+
						"    W, "+
						"    etale_chart_image(permutation_map(p), W), "+
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), W)), F.zero, «τ»))",
					By(
						homomorphism,
						fixes,
						carries,
						ring_homomorphism.RingHomNormalize.At(
							b.TermAs[RingOps[A]](
								"restrict_ring(field_ring(F), etale_chart_field(F, etale_chart_image(permutation_map(p), W)))"),
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, W))"),
							zero,
							inverse),
						At(curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](), ambient, A0, A1, W, image, deckMap),
						At(
							functions.NormalizeOnIdempotent.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							imageField,
							zero,
							inverse)))
				morphism := b.Have(
					"it is the map of a morphism of the site from W to its transport",
					"«deck»(W) ∈ «site».morphisms",
					By(
						embedding,
						object,
						pairs,
						curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, image),
						curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, A0, A1, deckW),
						category.TripleSourceDef,
						category.TripleTargetDef,
						category.TripleMapDef))
				b.Show(
					"the transport of W is the image triple",
					By(
						morphism,
						category.MorphismInHom.At(etaleSite, deckW),
						curve_etale_automorphism.TransportValues.At(ambient, p, W, deckW),
						curve_etale_objects.EtaleCategoryOperations.At(ambient, t, A0, A1, deckW, deckW, W),
						category.TripleSourceDef,
						category.TripleTargetDef))
			}))
		squares := a.Have(
			"for a morphism f both composites are the morphism from its source to "+
				"the transport of its target whose map is f.map after the inverse of p",
			Statement{
				Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
				Hypotheses: []string{"f ∈ «site».morphisms"},
				Conclusion: "«site».compose(curve_etale_automorphism(F, p).map(f), «deck»(f.source)) = " +
					"«site».compose(«deck»(f.target), f)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[etaleArrow]("f")
				morphism := b.Assume()
				source := b.TermAs[etaleChart]("f.source")
				target := b.TermAs[etaleChart]("f.target")
				fmap := b.TermAs[Fun[A, A]]("f.map")
				transported := b.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)")
				sourceDeck := b.TermAs[etaleArrow](
					"mk_morphism(f.source, " +
						"    etale_chart_image(permutation_map(p), f.source), " +
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.source)), " +
						"        F.zero, " +
						"        «τ»))")
				targetDeck := b.TermAs[etaleArrow](
					"mk_morphism(f.target, " +
						"    etale_chart_image(permutation_map(p), f.target), " +
						"    normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), " +
						"        F.zero, " +
						"        «τ»))")
				sourceImage := b.TermAs[etaleChart]("curve_etale_automorphism(F, p).obj(f.source)")
				targetImage := b.TermAs[etaleChart]("curve_etale_automorphism(F, p).obj(f.target)")
				parts := b.Have(
					"f runs between objects, and its map embeds the function field of its target in that of its source",
					"f.source ∈ «site».objects ∧ "+
						"f.target ∈ «site».objects ∧ "+
						"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
					By(morphism, curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, A0, A1, f)))
				homs := b.Have(
					"f lies in its hom set, and its transport in the hom set of the transports",
					"f ∈ category_hom(«site», f.source, f.target) ∧ "+
						"curve_etale_automorphism(F, p).map(f) ∈ "+
						"category_hom(«site», "+
						"    curve_etale_automorphism(F, p).obj(f.source), "+
						"    curve_etale_automorphism(F, p).obj(f.target))",
					By(
						morphism,
						functorial,
						category.MorphismInHom.At(etaleSite, f),
						curve_etale_objects.EtaleCategoryOperations.At(ambient, t, A0, A1, f, f, source),
						category.FunctorMapHom.At(etaleSite, etaleSite, transport, source, target, f)))
				composites := b.Have(
					"both composites run from the source of f to the transport of its target",
					"«site».compose(curve_etale_automorphism(F, p).map(f), «deck»(f.source)) ∈ "+
						"category_hom(«site», f.source, curve_etale_automorphism(F, p).obj(f.target)) ∧ "+
						"«site».compose(«deck»(f.target), f) ∈ "+
						"category_hom(«site», f.source, curve_etale_automorphism(F, p).obj(f.target))",
					By(
						parts,
						homs,
						objects.At(source),
						objects.At(target),
						category.ComposeHom.Read(isCategory).At(source, sourceImage, targetImage, sourceDeck, transported),
						category.ComposeHom.Read(isCategory).At(source, target, targetImage, f, targetDeck)))
				// ψ is the map of the transport of f; δV and δU are the maps of the deck
				// morphisms at the source V and the target U of f.
				_, ψDef := b.LetAs[Fun[A, A]](
					"ψ",
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
						"    F.zero, "+
						"    permutation_map(p) ∘ f.map ∘ «τ»)")
				_, δVDef := b.LetAs[Fun[A, A]](
					"δV",
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.source)), F.zero, «τ»)")
				_, δUDef := b.LetAs[Fun[A, A]](
					"δU",
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), F.zero, «τ»)")
				values := b.Have(
					"the composites are the triples with the maps δV ∘ ψ and f.map ∘ δU",
					"«site».compose(curve_etale_automorphism(F, p).map(f), "+
						"    mk_morphism(f.source, etale_chart_image(permutation_map(p), f.source), δV)) = "+
						"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), δV ∘ ψ) ∧ "+
						"«site».compose(mk_morphism(f.target, etale_chart_image(permutation_map(p), f.target), δU), f) = "+
						"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), f.map ∘ δU)",
					By(
						Normalized,
						ψDef,
						curve_etale_automorphism.TransportValues.At(ambient, p, source, f),
						curve_etale_objects.EtaleCategoryOperations,
						category.TripleSourceDef,
						category.TripleTargetDef,
						category.TripleMapDef))
				triples := b.Have(
					"so both triples are morphisms of the site",
					"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), δV ∘ ψ) ∈ "+
						"«site».morphisms ∧ "+
						"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), f.map ∘ δU) ∈ "+
						"«site».morphisms",
					BySets(values, composites, category.CategoryHomDef))
				left := b.TermAs[etaleArrow](
					"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), δV ∘ ψ)")
				right := b.TermAs[etaleArrow](
					"mk_morphism(f.source, etale_chart_image(permutation_map(p), f.target), f.map ∘ δU)")
				lastField := b.TermAs[Set[A]](
					"etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))")
				normalized := b.Have(
					"so both maps are zero off the function field of the transport of the target",
					"δV ∘ ψ = "+
						"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
						"    F.zero, "+
						"    δV ∘ ψ) ∧ "+
						"f.map ∘ δU = "+
						"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
						"    F.zero, "+
						"    f.map ∘ δU)",
					By(
						triples,
						curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, A0, A1, left),
						curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, A0, A1, right),
						curve_etale_objects.EtaleChartEmbeddingDef,
						category.TripleSourceDef,
						category.TripleTargetDef,
						category.TripleMapDef))
				fields := b.Have(
					"the function fields of the transports of the source and target are the images of theirs",
					"etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)) = "+
						"image(permutation_map(p), etale_chart_field(F, f.target)) ∧ "+
						"etale_chart_field(F, etale_chart_image(permutation_map(p), f.source)) = "+
						"image(permutation_map(p), etale_chart_field(F, f.source))",
					By(
						iso,
						parts,
						curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, target),
						curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, source),
						curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, target),
						curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, source),
						curve_etale_automorphism.ChartFieldImage.Read(F).At(p, target),
						curve_etale_automorphism.ChartFieldImage.Read(F).At(p, source)))
				ringMap := b.Have(
					"f.map is a ring homomorphism of the function field of the target into that of the source",
					"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, f.target)), "+
						"    restrict_ring(field_ring(F), etale_chart_field(F, f.source)), "+
						"    f.map)",
					By(
						parts,
						At(curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](), ambient, A0, A1, source, target, fmap)))
				agree := b.Have(
					"on that function field the two maps agree",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))"},
						Conclusion: "δV(ψ(x)) = f.map(δU(x))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						member := c.Assume()
						carried := c.TermAs[A]("f.map(«τ»(x))")
						conjugated := c.TermAs[A]("permutation_map(p, f.map(«τ»(x)))")
						steps := c.Have(
							"the inverse of p takes x into the function field of the target, "+
								"f.map into that of the source, and p into that of its transport",
							"«τ»(x) ∈ etale_chart_field(F, f.target) ∧ "+
								"f.map(«τ»(x)) ∈ etale_chart_field(F, f.source) ∧ "+
								"permutation_map(p, f.map(«τ»(x))) ∈ "+
								"etale_chart_field(F, etale_chart_image(permutation_map(p), f.source))",
							By(
								member,
								fields,
								ring_homomorphism.MapIn.Read(ringMap),
								symmetric_group.PermutationImageMember.At(p, c.TermAs[Set[A]]("etale_chart_field(F, f.target)"), x),
								symmetric_group.PermutationImageMember.At(
									p,
									c.TermAs[Set[A]]("etale_chart_field(F, f.source)"),
									conjugated),
								At(symmetric_group.MapInverse.Inst[A](), p, carried)))
						atX := c.Have(
							"at x, ψ is the conjugate of f.map and δU the inverse of p",
							"ψ(x) = permutation_map(p, f.map(«τ»(x))) ∧ δU(x) = «τ»(x)",
							By(
								member,
								δUDef,
								ψDef,
								At(
									functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
									lastField,
									zero,
									c.TermAs[Fun[A, A]]("permutation_map(p) ∘ f.map ∘ «τ»"),
									x),
								At(
									functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
									lastField,
									zero,
									inverse,
									x),
								functions.ComposeApply))
						c.Show(
							"δV undoes p on the function field of the transport of the source",
							By(
								atX,
								δVDef,
								steps,
								At(
									functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
									c.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), f.source))"),
									zero,
									inverse,
									conjugated),
								At(symmetric_group.MapInverse.Inst[A](), p, carried)))
					}))
				b.Show(
					"two maps zero off one field that agree on it are equal, so the composites are one morphism",
					By(
						values,
						normalized,
						agree,
						At(
							functions.NormalizeOnEqIff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							lastField,
							zero,
							b.TermAs[Fun[A, A]]("δV ∘ ψ"),
							b.TermAs[Fun[A, A]]("f.map ∘ δU")),
						functions.ComposeApply))
			}))
		a.Show(
			"the deck morphisms and their naturality",
			By(objects, squares))
	}),
})}

// DeckAutomorphismTrivial — An automorphism of the ambient field that fixes the geometric function field is naturally isomorphic to the identity of the étale site, and acts as the identity on the first Čech cohomology of the curve: it fixes the base's charts, which lie in that field, so its deck morphisms are natural (deckTransformation); on the curve, its own transport, the inverse automorphism is the identity of the function field; and CechTransport turns this natural isomorphism into the identity on cohomology.
var DeckAutomorphismTrivial = deckAutomorphismTrivialThm{family.Add(registry.ProofEntry{
	Name: "DeckAutomorphismTrivial",
	Key:  "prop_f141c380a55bf322",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"p ∈ " +
				"field_automorphisms(X.ambient, «geometricField», separable_closure(X.ambient, «geometricField»))",
		},
		Conclusion: "(∀W:prod(set(A), prod(set(A), set(A))). " +
			"    W ∈ «etaleSite».objects ⇒ " +
			"    «deck»(W) ∈ category_hom(«etaleSite», W, «transport»(p).obj(W))) ∧ " +
			"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"    f ∈ «etaleSite».morphisms ⇒ " +
			"    «etaleSite».compose(«transport»(p).map(f), «deck»(f.source)) = " +
			"    «etaleSite».compose(«deck»(f.target), f)) ∧ " +
			"«deck»(«geometricBase») = «etaleSite».identity(«geometricBase») ∧ " +
			"(∀R:ring_ops(B). " +
			"∀F:(prod(set(A), prod(set(A), set(A))) → module_ops(B, D)). " +
			"∀res:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → D → D). " +
			"∀ψ:(prod(set(A), prod(set(A), set(A))) → D → D). " +
			"    module_site_presheaf(R, «etaleSite», F, res) ∧ " +
			"    site_transport(R, " +
			"        «etaleSite», " +
			"        «etaleCovers», " +
			"        F, " +
			"        res, " +
			"        «etaleSite», " +
			"        «etaleCovers», " +
			"        F, " +
			"        res, " +
			"        «transport»(p), " +
			"        ψ) ∧ " +
			"    (∀W:prod(set(A), prod(set(A), set(A))). ∀s:D. " +
			"        W ∈ «etaleSite».objects ∧ s ∈ F(W).carrier ⇒ res(«deck»(W), ψ(W, s)) = s) ⇒ " +
			"    (∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
			"                prod(num, " +
			"                    num → " +
			"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
			"                D)). " +
			"        γ ∈ " +
			"        site_first_cohomology(R, «etaleSite», «etaleCovers», F, res, «geometricBase»).carrier ⇒ " +
			"        site_first_cohomology_transport(R, " +
			"            «etaleSite», " +
			"            «etaleSite», " +
			"            «etaleCovers», " +
			"            F, " +
			"            res, " +
			"            «transport»(p), " +
			"            ψ, " +
			"            «geometricBase», " +
			"            γ) = " +
			"        γ))",
		Abbrev: Abbrev{
			// The morphism from an object to its transport whose map of functions is the inverse of p.
			{Name: "deck", Text: "λW:prod(set(A), prod(set(A), set(A))). " +
				"    mk_morphism(W, " +
				"        etale_chart_image(permutation_map(p), W), " +
				"        normalize_on( " +
				"            etale_chart_field(«separableField», etale_chart_image(permutation_map(p), W)), " +
				"            «separableField».zero, " +
				"            permutation_map(permutation_inverse(p))))"},
		},
	},
		func(a *Argument, x Fact, p *Expr[Permutation[A]], given Fact) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			t := curveX.Coordinate
			chart0 := a.TermAs[Set[A]]("«geometricChart0»")
			chart1 := a.TermAs[Set[A]]("«geometricChart1»")
			overlap := a.TermAs[Set[A]]("«geometricOverlap»")
			separableField := a.TermAs[FieldOps[A]]("«separableField»")
			etaleSite := a.TermAs[CategoryOps[etaleChart, etaleArrow]]("«etaleSite»")
			covers := a.TermAs[Fun2[etaleChart, Set[etaleArrow], Bool]]("«etaleCovers»")
			base := a.TermAs[etaleChart]("«geometricBase»")
			transport := a.TermAs[category.FunctorOps[etaleChart, etaleArrow, etaleChart, etaleArrow]](
				"«transport»(p)")
			inverse := a.TermAs[Fun[A, A]]("permutation_map(permutation_inverse(p))")
			automorphism := a.Unfolded(given, field_automorphism.FieldAutomorphismsDef)
			fixesField := a.Have(
				"p fixes the geometric function field pointwise",
				"∀y:A. y ∈ «geometricField» ⇒ permutation_map(p, y) = y",
				BySets(automorphism))
			automorphismOfClosure := a.Have(
				"so it is an automorphism of the separable closure",
				"p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»))",
				Unfold(field_automorphism.FieldAutomorphismsDef),
				BySets(automorphism))
			curveSite := a.Conjuncts(
				curve_etale_site.CurveEtaleSite.Read(x),
				"the étale site is a coverage whose overlaps decompose",
				"the geometric curve is an object",
				"and the terminal one",
				"its function field is the geometric function field",
				"and its closed points are the curve's")
			sites := a.Conjuncts(
				a.Have(
					"the étale site is a coverage, so a category",
					"coverage(«etaleSite», «etaleCovers») ∧ category(«etaleSite»)",
					By(
						curveSite[0],
						At(
							cech_complex.DecomposableCoverageDef.Inst(
								TypeBinder.BindA[etaleChart](),
								TypeBinder.BindM[etaleArrow]()),
							etaleSite,
							covers),
						At(
							site.CoverageDef.Inst(TypeBinder.BindA[etaleChart](), TypeBinder.BindM[etaleArrow]()),
							etaleSite,
							covers))),
				"a coverage",
				"a category")
			coverage, isCategory := sites[0], sites[1]
			separable := a.Conjuncts(
				curve_etale_objects.SeparableFieldOn.Read(x),
				"the separable closure is a field",
				"inside M")[0]
			charts := a.Have(
				"the base's charts lie in its function field, the geometric function field",
				"«geometricChart0» ∪ «geometricChart1» ⊆ «geometricField»",
				BySets(
					curveSite[1],
					curveSite[3],
					curve_etale_objects.EtaleChartPairRings.Read(separable).At(t, chart0, chart1, base)))
			fixesCharts := a.Have(
				"so p fixes the base's charts pointwise",
				"∀y:A. y ∈ «geometricChart0» ∪ «geometricChart1» ⇒ permutation_map(p, y) = y",
				BySets(fixesField, charts))
			keepsCharts := a.Have(
				"and maps each of them onto itself",
				"image(permutation_map(p), «geometricChart0») = «geometricChart0» ∧ "+
					"image(permutation_map(p), «geometricChart1») = «geometricChart1»",
				BySets(fixesCharts))
			data := a.Conjuncts(
				GroupPremises(
					automorphismOfClosure,
					keepsCharts,
					curve_etale_automorphism.SeparableClosureChartAutomorphism.Read(x).At(p)),
				"the separable closure is a field",
				"the overlap ring lies in the separable closure",
				"the geometric curve is biaffine in the separable closure",
				"p is a chart automorphism of the separable closure")
			closure, overlapIn, biaffine, chartAutomorphism := data[0], data[1], data[2], data[3]
			acts := a.Have(
				"the transport is a functor of the site that fixes the curve",
				"functor(«etaleSite», «etaleSite», «transport»(p)) ∧ "+
					"«transport»(p).obj(«geometricBase») = «geometricBase»",
				By(
					automorphismOfClosure,
					keepsCharts,
					curve_etale_automorphism.ChartAutomorphismActs.Read(x).At(p)))
			deckFacts := a.Conjuncts(
				GroupPremises(
					overlapIn,
					biaffine,
					chartAutomorphism,
					fixesCharts,
					isCategory,
					Read(deckTransformation, closure).At(t, chart0, chart1, overlap, p)),
				"each object maps to its transport by the inverse of p",
				"and these morphisms commute with the morphisms of the site")
			objects, squares := deckFacts[0], deckFacts[1]
			inverseFixes := a.Have(
				"the inverse of p fixes the geometric function field too",
				"∀y:A. y ∈ «geometricField» ⇒ permutation_map(permutation_inverse(p), y) = y",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					member := b.Assume()
					b.Show(
						"p fixes y, so its inverse does",
						By(member, fixesField.At(y), At(symmetric_group.MapInverse.Inst[A](), p, y)))
				}))
			identity := a.Have(
				"the curve is its own transport, and the inverse of p is the identity on its function field",
				"«deck»(«geometricBase») = «etaleSite».identity(«geometricBase»)",
				By(
					acts,
					curveSite[3],
					inverseFixes,
					At(curve_etale_automorphism.TransportValues.Inst[A](), separableField, p, base),
					At(curve_etale_objects.EtaleCategoryOperations.Inst[A](), separableField, t, chart0, chart1),
					At(
						functions.NormalizeOnEqIff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[Set[A]]("«geometricField»"),
						a.TermAs[A]("«separableField».zero"),
						inverse,
						a.TermAs[Fun[A, A]]("λy:A. y"))))
			components := a.Have(
				"the deck morphism at W runs from W to its transport",
				Statement{
					Binders:    "∀W:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{"W ∈ «etaleSite».objects"},
					Conclusion: "«deck»(W) ∈ «etaleSite».morphisms ∧ " +
						"«etaleSite».source(«deck»(W)) = identity_functor(«etaleSite»).obj(W) ∧ " +
						"«etaleSite».target(«deck»(W)) = «transport»(p).obj(W)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[etaleChart]("W")
					object := b.Assume()
					b.Show(
						"read off its hom set",
						BySets(
							object,
							objects.At(W),
							category.IdentityFunctorApply.At(etaleSite),
							category.CategoryHomDef.At(etaleSite, W, b.TermAs[etaleChart]("«transport»(p).obj(W)"))))
				}))
			naturality := a.Have(
				"and the squares of the deck morphisms commute",
				Statement{
					Binders:    "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{"f ∈ «etaleSite».morphisms"},
					Conclusion: "«etaleSite».compose(«transport»(p).map(f), «deck»(«etaleSite».source(f))) = " +
						"«etaleSite».compose(«deck»(«etaleSite».target(f)), identity_functor(«etaleSite»).map(f))",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					morphism := b.Assume()
					b.Show(
						"the square at f",
						By(
							morphism,
							squares.At(f),
							category.IdentityFunctorApply.At(etaleSite),
							At(curve_etale_objects.EtaleCategoryOperations.Inst[A](), separableField, t, chart0, chart1, f)))
				}))
			natural := a.Have(
				"so the deck morphisms are a natural transformation from the identity to the transport",
				"natural_transformation(«etaleSite», "+
					"    «etaleSite», "+
					"    identity_functor(«etaleSite»), "+
					"    «transport»(p), "+
					"    «deck»)",
				category.NaturalTransformationDef.Intro(By(
					category.IdentityFunctorFunctor.Read(isCategory),
					acts,
					components,
					naturality)))
			cohomology := a.Have(
				"a transport of a sheaf that restriction along the deck morphisms "+
					"undoes is the identity on the first Čech cohomology of the curve",
				Statement{
					Binders: "∀R:ring_ops(B). " +
						"∀F:(prod(set(A), prod(set(A), set(A))) → module_ops(B, D)). " +
						"∀res:(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A) → D → D). " +
						"∀ψ:(prod(set(A), prod(set(A), set(A))) → D → D).",
					Hypotheses: []string{
						"module_site_presheaf(R, «etaleSite», F, res)",
						"site_transport(R, " +
							"    «etaleSite», " +
							"    «etaleCovers», " +
							"    F, " +
							"    res, " +
							"    «etaleSite», " +
							"    «etaleCovers», " +
							"    F, " +
							"    res, " +
							"    «transport»(p), " +
							"    ψ)",
						"∀W:prod(set(A), prod(set(A), set(A))). ∀s:D. " +
							"    W ∈ «etaleSite».objects ∧ s ∈ F(W).carrier ⇒ res(«deck»(W), ψ(W, s)) = s",
					},
					Conclusion: "∀γ:set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
						"            prod(num, " +
						"                num → " +
						"                prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
						"                    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
						"            D)). " +
						"    γ ∈ site_first_cohomology(R, «etaleSite», «etaleCovers», F, res, «geometricBase»).carrier ⇒ " +
						"    site_first_cohomology_transport(R, " +
						"        «etaleSite», " +
						"        «etaleSite», " +
						"        «etaleCovers», " +
						"        F, " +
						"        res, " +
						"        «transport»(p), " +
						"        ψ, " +
						"        «geometricBase», " +
						"        γ) = " +
						"    γ",
				},
				Derive(func(b *Argument) {
					R := b.FixAs[RingOps[B]]("R")
					F := b.FixAs[Fun[etaleChart, ModuleOps[B, D]]]("F")
					res := b.FixAs[Fun2[etaleArrow, D, D]]("res")
					ψ := b.FixAs[Fun2[etaleChart, D, D]]("ψ")
					sheaf := b.Assume()
					b.Show(
						"the last clause of CechTransport at the curve, with the deck morphisms",
						By(
							coverage,
							curveSite[1],
							sheaf,
							natural,
							identity,
							At(
								cech_transport.CechTransport,
								R,
								etaleSite,
								covers,
								F,
								res,
								etaleSite,
								covers,
								F,
								res,
								transport,
								ψ,
								base)))
				}))
			a.Show(
				"the deck morphisms, the identity at the curve, and the identity on cohomology",
				By(objects, squares, identity, cohomology))
		}),
	Reading: "The hypothesis on ψ says that the transport of sections followed by " +
		"restriction along the natural isomorphism is the identity; for a sheaf whose sections " +
		"are functions and whose transport applies p it holds because restriction applies the " +
		"inverse of p. Two extensions of one automorphism of the geometric function field to " +
		"the ambient field differ by such a p, so their actions on the first cohomology of the " +
		"curve agree. The sheaf may have values in modules over any ring on any type.",
})}
