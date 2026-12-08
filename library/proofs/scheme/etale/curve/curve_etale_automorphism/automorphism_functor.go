// automorphism_functor.go — the transport along a chart automorphism of a
// biaffine base keeps the identities and the composites of the étale
// site: a conjugate of the inclusion of a function field is the inclusion
// of its image, and the conjugate of a composite map is the composite of
// the conjugates on the image of the function field they start from.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismTransportIdentity — The transport along a chart automorphism carries the identity of an object to the identity of its transport: on the image of the function field the conjugate of the inclusion is the inclusion.
var AutomorphismTransportIdentity = automorphismTransportIdentityThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportIdentity",
	Key:  "prop_7742d029cfa3251b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
		},
		Conclusion: "curve_etale_automorphism(F, p).map(«site».identity(U)) = " +
			"«site».identity(curve_etale_automorphism(F, p).obj(U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			automorphism, object Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			fieldOfU := a.TermAs[Set[A]]("etale_chart_field(F, U)")
			fieldOfImage := a.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), U))")
			inclusion := a.TermAs[Fun[A, A]]("λy:A. y")
			ring := a.Have(
				"a chart automorphism is a ring automorphism of the "+
					"field, and the overlap ring of an object lies in the field",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p)) ∧ snd(snd(U)) ⊆ F.carrier",
				By(
					automorphism,
					object,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						ambient,
						A0,
						A1,
						A01,
						a.TermAs[Fun[A, A]]("permutation_map(p)")),
					curve_etale_objects.EtaleCategoryObjectIff.At(ambient, t, A0, A1, U),
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, U)))
			fieldImage := a.Have(
				"the function field of the image of the object is the image of its function field",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), U)) = "+
					"image(permutation_map(p), etale_chart_field(F, U))",
				By(ring, ChartFieldImage.Read(F).At(p, U)))
			fixed := a.Have(
				"on the image of the function field the conjugate of the inclusion is the identity",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ etale_chart_field(F, etale_chart_image(permutation_map(p), U))",
					},
					Conclusion: "permutation_map(p, " +
						"    normalize_on(etale_chart_field(F, U), " +
						"        F.zero, " +
						"        λy:A. y, " +
						"        permutation_map(permutation_inverse(p))(x))) = " +
						"x",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					b.Show(
						"the preimage lies in the function field, where the inclusion fixes it",
						By(
							member,
							fieldImage,
							symmetric_group.PermutationImageMember.At(p, fieldOfU, x),
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								fieldOfU,
								b.TermAs[A]("F.zero"),
								inclusion,
								b.TermAs[A]("permutation_map(permutation_inverse(p))(x)")),
							At(symmetric_group.MapInverseRight.Inst[A](), p, x)))
				}))
			sameMap := a.Have(
				"so the conjugate of the inclusion, normalized on "+
					"the function field of the image, is the inclusion",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), U)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ "+
					"    normalize_on(etale_chart_field(F, U), F.zero, λy:A. y) ∘ "+
					"    permutation_map(permutation_inverse(p))) = "+
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), U)), F.zero, λy:A. y)",
				By(
					fixed,
					At(
						functions.NormalizeOnEqIff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						fieldOfImage,
						a.TermAs[A]("F.zero"),
						a.TermAs[Fun[A, A]](
							"permutation_map(p) ∘ "+
								"normalize_on(etale_chart_field(F, U), F.zero, λy:A. y) ∘ "+
								"permutation_map(permutation_inverse(p))"),
						inclusion),
					functions.ComposeApply))
			a.Show(
				"both are the morphism from the image to itself with that map",
				By(
					sameMap,
					At(EtaleSiteParts.Inst[A](), ambient, t, A0, A1, U),
					At(
						EtaleSiteParts.Inst[A](),
						ambient,
						t,
						A0,
						A1,
						a.TermAs[etaleChart]("etale_chart_image(permutation_map(p), U)")),
					At(
						TransportValues.Inst[A](),
						ambient,
						p,
						U,
						a.TermAs[etaleArrow](
							"mk_morphism(U, U, normalize_on(etale_chart_field(F, U), F.zero, λy:A. y))")),
					category.TripleSourceDef,
					category.TripleTargetDef,
					category.TripleMapDef))
		}),
})}

// AutomorphismTransportCompose — When the étale site is a category, the transport along a chart automorphism of a biaffine base keeps composites: the composite of the transports is a morphism, so its map is zero off the function field of the image of the last target, and there it agrees with the conjugate of the composite map, which the transport of the composite normalizes on the same field.
var AutomorphismTransportCompose = automorphismTransportComposeThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportCompose",
	Key:  "prop_9679ceb4f4d033f9",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"category(«site»)",
			"f ∈ «site».morphisms",
			"g ∈ «site».morphisms",
			"«site».target(f) = «site».source(g)",
		},
		Conclusion: "curve_etale_automorphism(F, p).map(«site».compose(g, f)) = " +
			"«site».compose(curve_etale_automorphism(F, p).map(g), curve_etale_automorphism(F, p).map(f))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			f, g *Expr[etaleArrow],
			baseIn, base, automorphism, isCategory, fIn, gIn, meet Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			source := a.TermAs[etaleChart]("f.source")
			middle := a.TermAs[etaleChart]("f.target")
			target := a.TermAs[etaleChart]("g.target")
			transportF := a.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)")
			transportG := a.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(g)")
			lastField := a.TermAs[Set[A]](
				"etale_chart_field(F, etale_chart_image(permutation_map(p), g.target))")
			iso := a.Have(
				"a chart automorphism is a ring automorphism of the field",
				"ring_isomorphism(field_ring(F), field_ring(F), permutation_map(p))",
				By(
					automorphism,
					At(
						invertible_lattice_pair.ChartAutomorphismDef.Inst[A](),
						ambient,
						A0,
						A1,
						A01,
						a.TermAs[Fun[A, A]]("permutation_map(p)"))))
			parts := a.Have(
				"f and g are embeddings between chart pairs, the target of f being the source of g",
				"etale_chart_pair(F, t, A₀, A₁, f.source) ∧ "+
					"etale_chart_pair(F, t, A₀, A₁, f.target) ∧ "+
					"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map) ∧ "+
					"etale_chart_pair(F, t, A₀, A₁, g.target) ∧ "+
					"etale_chart_embedding(F, A₀, A₁, g.source, g.target, g.map) ∧ "+
					"f.target = g.source",
				By(
					meet,
					fIn,
					gIn,
					EtaleSiteParts.At(ambient, t, A0, A1, source, f, g),
					EtaleSiteParts.At(ambient, t, A0, A1, source, g, f)))
			rings := a.Have(
				"the overlap rings of the two targets lie in the field",
				"snd(snd(f.target)) ⊆ F.carrier ∧ snd(snd(g.target)) ⊆ F.carrier",
				By(
					parts,
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, middle),
					curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, target)))
			fields := a.Have(
				"the function fields of the images of the two targets are the images of their function fields",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)) = "+
					"image(permutation_map(p), etale_chart_field(F, f.target)) ∧ "+
					"etale_chart_field(F, etale_chart_image(permutation_map(p), g.target)) = "+
					"image(permutation_map(p), etale_chart_field(F, g.target))",
				By(iso, rings, ChartFieldImage.Read(F).At(p, middle), ChartFieldImage.Read(F).At(p, target)))
			gHom := a.Have(
				"the map of g is a ring homomorphism of the function "+
					"field of its target into that of the target of f",
				"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, g.target)), "+
					"    restrict_ring(field_ring(F), etale_chart_field(F, f.target)), "+
					"    g.map)",
				By(
					parts,
					At(
						curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](),
						ambient,
						A0,
						A1,
						a.TermAs[etaleChart]("g.source"),
						target,
						a.TermAs[Fun[A, A]]("g.map"))))
			into := a.Have(
				"so it carries the one function field into the other",
				"∀x:A. x ∈ etale_chart_field(F, g.target) ⇒ g.map(x) ∈ etale_chart_field(F, f.target)",
				By(ring_homomorphism.MapIn.Read(gHom)))
			transported := a.Have(
				"the transports of f and g are morphisms",
				"curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms ∧ "+
					"curve_etale_automorphism(F, p).map(g) ∈ «site».morphisms",
				By(baseIn, base, automorphism, fIn, gIn, AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p)))
			_, ψfDef := a.LetAs[Fun[A, A]](
				"ψf",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p)))")
			_, ψgDef := a.LetAs[Fun[A, A]](
				"ψg",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), g.target)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ g.map ∘ permutation_map(permutation_inverse(p)))")
			values := a.Conjuncts(
				a.Have(
					"the transports go between the images, with the conjugates ψf and ψg as their maps",
					"curve_etale_automorphism(F, p).map(f) = "+
						"mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
						"    etale_chart_image(permutation_map(p), f.target), "+
						"    ψf) ∧ "+
						"curve_etale_automorphism(F, p).map(g) = "+
						"mk_morphism(etale_chart_image(permutation_map(p), f.target), "+
						"    etale_chart_image(permutation_map(p), g.target), "+
						"    ψg)",
					By(
						ψfDef,
						ψgDef,
						parts,
						TransportValues.At(ambient, p, source, f),
						TransportValues.At(ambient, p, source, g))),
				"the transport of f",
				"the transport of g")
			composable := a.Have(
				"the transport of f ends where that of g starts, and they "+
					"compose to the triple of the outer images with ψf ∘ ψg",
				"«site».target(curve_etale_automorphism(F, p).map(f)) = "+
					"«site».source(curve_etale_automorphism(F, p).map(g)) ∧ "+
					"«site».compose(curve_etale_automorphism(F, p).map(g), curve_etale_automorphism(F, p).map(f)) = "+
					"mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
					"    etale_chart_image(permutation_map(p), g.target), "+
					"    ψf ∘ ψg)",
				values[0].Rw(),
				values[1].Rw(),
				Simp(
					Fwd(curve_etale_objects.EtaleCategoryOperations),
					Fwd(category.TripleSourceDef),
					Fwd(category.TripleTargetDef),
					Fwd(category.TripleMapDef)),
				Basic())
			composed := a.Have(
				"the site being a category, the composite of the transports is a morphism",
				"«site».compose(curve_etale_automorphism(F, p).map(g), curve_etale_automorphism(F, p).map(f)) ∈ "+
					"«site».morphisms",
				By(
					transported,
					composable,
					At(category.CompositeMorphism.Read(isCategory), transportF, transportG)))
			member := a.Have(
				"that is the triple of the outer images with ψf ∘ ψg",
				"mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
					"    etale_chart_image(permutation_map(p), g.target), "+
					"    ψf ∘ ψg) ∈ "+
					"«site».morphisms",
				By(Normalized, composed, composable))
			embedding := a.Have(
				"so ψf ∘ ψg is an embedding between the outer images",
				"etale_chart_embedding(F, "+
					"    A₀, "+
					"    A₁, "+
					"    etale_chart_image(permutation_map(p), f.source), "+
					"    etale_chart_image(permutation_map(p), g.target), "+
					"    ψf ∘ ψg)",
				By(
					member,
					curve_etale_objects.EtaleCategoryMorphismIff.At(ambient, t, A0, A1, a.TermAs[etaleArrow](
						"mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
							"    etale_chart_image(permutation_map(p), g.target), "+
							"    ψf ∘ ψg)")),
					category.TripleSourceDef,
					category.TripleTargetDef,
					category.TripleMapDef))
			normalized := a.Have(
				"and it is zero off the function field of the image of the target of g",
				"ψf ∘ ψg = "+
					"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), g.target)), "+
					"    F.zero, "+
					"    ψf ∘ ψg)",
				By(
					embedding,
					At(
						curve_etale_objects.EtaleChartEmbeddingDef.Inst[A](),
						ambient,
						A0,
						A1,
						a.TermAs[etaleChart]("etale_chart_image(permutation_map(p), f.source)"),
						a.TermAs[etaleChart]("etale_chart_image(permutation_map(p), g.target)"),
						a.TermAs[Fun[A, A]]("ψf ∘ ψg"))))
			agree := a.Have(
				"on that field, ψf ∘ ψg is the conjugate of the composite map",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ etale_chart_field(F, etale_chart_image(permutation_map(p), g.target))",
					},
					Conclusion: "permutation_map(p, f.map(g.map(permutation_map(permutation_inverse(p), x)))) = " +
						"ψf(ψg(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					carried := b.TermAs[A]("g.map(permutation_map(permutation_inverse(p), x))")
					conjugated := b.TermAs[A]("permutation_map(p, g.map(permutation_map(permutation_inverse(p), x)))")
					steps := b.Have(
						"the preimage of x lies in the function field of the target of g, its "+
							"image under g in that of the target of f, the conjugate in its image",
						"permutation_map(permutation_inverse(p), x) ∈ etale_chart_field(F, g.target) ∧ "+
							"g.map(permutation_map(permutation_inverse(p), x)) ∈ etale_chart_field(F, f.target) ∧ "+
							"permutation_map(p, g.map(permutation_map(permutation_inverse(p), x))) ∈ "+
							"etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))",
						By(
							member,
							fields,
							into,
							symmetric_group.PermutationImageMember.At(p, b.TermAs[Set[A]]("etale_chart_field(F, g.target)"), x),
							symmetric_group.PermutationImageMember.At(
								p, b.TermAs[Set[A]]("etale_chart_field(F, f.target)"), conjugated),
							At(symmetric_group.MapInverse.Inst[A](), p, carried)))
					b.Show(
						"ψg conjugates the map of g there, and ψf that of f at its value",
						By(
							member,
							ψfDef,
							ψgDef,
							steps,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								lastField,
								b.TermAs[A]("F.zero"),
								b.TermAs[Fun[A, A]]("permutation_map(p) ∘ g.map ∘ permutation_map(permutation_inverse(p))"),
								x),
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								b.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))"),
								b.TermAs[A]("F.zero"),
								b.TermAs[Fun[A, A]]("permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p))"),
								conjugated),
							functions.ComposeApply,
							At(symmetric_group.MapInverse.Inst[A](), p, carried)))
				}))
			sameMap := a.Have(
				"so the conjugate of the composite map, normalized on that field, is ψf ∘ ψg",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), g.target)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ (f.map ∘ g.map) ∘ permutation_map(permutation_inverse(p))) = "+
					"ψf ∘ ψg",
				By(
					agree,
					normalized,
					At(
						functions.NormalizeOnEqIff.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						lastField,
						a.TermAs[A]("F.zero"),
						a.TermAs[Fun[A, A]](
							"permutation_map(p) ∘ (f.map ∘ g.map) ∘ permutation_map(permutation_inverse(p))"),
						a.TermAs[Fun[A, A]]("ψf ∘ ψg")),
					functions.ComposeApply))
			a.Show(
				"the transport of the composite goes between the outer images with that map",
				By(
					sameMap,
					composable,
					meet,
					curve_etale_objects.EtaleCategoryOperations.At(ambient, t, A0, A1, f, g, source),
					At(
						TransportValues.Inst[A](),
						ambient,
						p,
						source,
						a.TermAs[etaleArrow]("mk_morphism(f.source, g.target, f.map ∘ g.map)")),
					category.TripleSourceDef,
					category.TripleTargetDef,
					category.TripleMapDef))
		}),
})}
