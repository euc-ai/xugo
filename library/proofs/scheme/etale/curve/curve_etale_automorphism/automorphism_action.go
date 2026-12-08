// automorphism_action.go — the action of an automorphism of the ambient
// field on the étale site over a biaffine base it keeps: the transport of
// objects and morphisms is a functor, bijective on both, and it carries
// covering families, function fields, closed points, orders, images of
// points, geometric points and their lifts to those of the transported
// object.

package curve_etale_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismTransportFunctor — Over a biaffine base in a field, the transport along an automorphism of the field that keeps the base's rings is a functor of the étale site to itself: it carries objects and morphisms into the site, a morphism's ends to the ends of its transport, identities to identities and composites to composites.
var AutomorphismTransportFunctor = automorphismTransportFunctorThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportFunctor",
	Key:  "prop_60113851bc417f2e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"category(«site»)",
		},
		Conclusion: "functor(«site», «site», curve_etale_automorphism(F, p))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			baseIn, base, automorphism, isCategory Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			inSite := a.Have(
				"the transport carries objects to objects and morphisms to morphisms",
				"(∀U:prod(set(A), prod(set(A), set(A))). "+
					"    U ∈ «site».objects ⇒ curve_etale_automorphism(F, p).obj(U) ∈ «site».objects) ∧ "+
					"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    f ∈ «site».morphisms ⇒ curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms)",
				By(baseIn, base, automorphism, AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p)))
			ends := a.Have(
				"the transport of a morphism goes from the transport of its source to the transport of its target",
				"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    «site».source(curve_etale_automorphism(F, p).map(f)) = "+
					"    curve_etale_automorphism(F, p).obj(«site».source(f)) ∧ "+
					"    «site».target(curve_etale_automorphism(F, p).map(f)) = "+
					"    curve_etale_automorphism(F, p).obj(«site».target(f))",
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					source := b.TermAs[etaleChart]("f.source")
					b.Show(
						"the transport of a morphism is the triple of the images of its ends with the conjugate map",
						By(
							curve_etale_objects.EtaleCategoryOperations.At(
								ambient, t, A0, A1, b.TermAs[etaleArrow]("curve_etale_automorphism(F, p).map(f)"), f, source),
							curve_etale_objects.EtaleCategoryOperations.At(ambient, t, A0, A1, f, f, source),
							TransportValues.At(ambient, p, source, f),
							category.TripleSourceDef,
							category.TripleTargetDef))
				}))
			identities := a.Have(
				"the transport carries the identity of an object to the identity of its transport",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «site».objects",
					},
					Conclusion: "curve_etale_automorphism(F, p).map(«site».identity(U)) = " +
						"«site».identity(curve_etale_automorphism(F, p).obj(U))",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					b.Show(
						"the conjugate of the inclusion of a function field is the inclusion of its image",
						By(automorphism, object, AutomorphismTransportIdentity.Read(F).At(t, A0, A1, A01, p, U)))
				}))
			composites := a.Have(
				"the transport carries a composite to the composite of the transports",
				Statement{
					Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"f ∈ «site».morphisms",
						"g ∈ «site».morphisms",
						"«site».target(f) = «site».source(g)",
					},
					Conclusion: "curve_etale_automorphism(F, p).map(«site».compose(g, f)) = " +
						"«site».compose(curve_etale_automorphism(F, p).map(g), curve_etale_automorphism(F, p).map(f))",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					g := b.FixAs[etaleArrow]("g")
					composable := b.Assume()
					b.Show(
						"the conjugate of a composite map is the composite of the conjugates",
						By(
							baseIn,
							base,
							automorphism,
							isCategory,
							composable,
							AutomorphismTransportCompose.Read(F).At(t, A0, A1, A01, p, f, g)))
				}))
			a.Show(
				"the four clauses of a functor of the site to itself",
				By(isCategory, inSite, ends, identities, composites, category.FunctorDef))
		}),
	Reading: "That the site is a category is asked: it holds for every field and base, " +
		"and for the geometric curve it is part of CurveEtaleSite. The automorphism is a " +
		"permutation of the type that is a ring automorphism of the field; it need not fix t.",
})}

// AutomorphismTransportBijective — The transport along an automorphism that keeps a biaffine base is one-to-one on the objects and on the morphisms of the étale site and maps each onto itself: the inverse of the automorphism keeps the base too, and the transports along the two undo each other.
var AutomorphismTransportBijective = automorphismTransportBijectiveThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportBijective",
	Key:  "prop_5072a64c78fccb88",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
		},
		Conclusion: "injective_on(«site».objects, curve_etale_automorphism(F, p).obj) ∧ " +
			"image(curve_etale_automorphism(F, p).obj, «site».objects) = «site».objects ∧ " +
			"injective_on(«site».morphisms, curve_etale_automorphism(F, p).map) ∧ " +
			"image(curve_etale_automorphism(F, p).map, «site».morphisms) = «site».morphisms",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			baseIn, base, automorphism Fact,
		) {
			inverse := a.TermAs[Permutation[A]]("permutation_inverse(p)")
			objects := a.TermAs[Set[etaleChart]]("«site».objects")
			morphisms := a.TermAs[Set[etaleArrow]]("«site».morphisms")
			undo := a.Conjuncts(
				a.Have(
					"the inverse permutation is a chart automorphism, and the transport undoes its transport",
					"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(permutation_inverse(p))) ∧ "+
						"(∀U:prod(set(A), prod(set(A), set(A))). "+
						"    curve_etale_automorphism(F, p).obj( "+
						"        curve_etale_automorphism(F, permutation_inverse(p)).obj(U)) = "+
						"    U) ∧ "+
						"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ «site».morphisms ⇒ "+
						"    curve_etale_automorphism(F, p).map( "+
						"        curve_etale_automorphism(F, permutation_inverse(p)).map(f)) = "+
						"    f)",
					By(automorphism, AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, p))),
				"the inverse permutation is a chart automorphism",
				"the transport undoes the transport along the inverse on objects",
				"and on morphisms")
			back := a.Conjuncts(
				a.Have(
					"read at the inverse, whose inverse is the permutation, "+
						"the transport along the inverse undoes the transport",
					"(∀U:prod(set(A), prod(set(A), set(A))). "+
						"    curve_etale_automorphism(F, permutation_inverse(p)).obj( "+
						"        curve_etale_automorphism(F, p).obj(U)) = "+
						"    U) ∧ "+
						"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ «site».morphisms ⇒ "+
						"    curve_etale_automorphism(F, permutation_inverse(p)).map( "+
						"        curve_etale_automorphism(F, p).map(f)) = "+
						"    f)",
					By(
						undo[0],
						AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, inverse),
						symmetric_group.PermutationInverseInverse.At(p))),
				"on objects",
				"on morphisms")
			stays := a.Have(
				"the transports along the automorphism and along its inverse stay in the site",
				"(∀U:prod(set(A), prod(set(A), set(A))). "+
					"    U ∈ «site».objects ⇒ curve_etale_automorphism(F, p).obj(U) ∈ «site».objects) ∧ "+
					"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    f ∈ «site».morphisms ⇒ curve_etale_automorphism(F, p).map(f) ∈ «site».morphisms) ∧ "+
					"(∀U:prod(set(A), prod(set(A), set(A))). "+
					"    U ∈ «site».objects ⇒ "+
					"    curve_etale_automorphism(F, permutation_inverse(p)).obj(U) ∈ «site».objects) ∧ "+
					"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
					"    f ∈ «site».morphisms ⇒ "+
					"    curve_etale_automorphism(F, permutation_inverse(p)).map(f) ∈ «site».morphisms)",
				By(
					baseIn,
					base,
					automorphism,
					undo[0],
					AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p),
					AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, inverse)))
			objectsSeparated := a.Have(
				"two objects with one transport are equal, the transport along the inverse undoing it",
				Statement{
					Binders: "∀U V:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «site».objects",
						"V ∈ «site».objects",
						"curve_etale_automorphism(F, p).obj(U) = curve_etale_automorphism(F, p).obj(V)",
					},
					Conclusion: "U = V",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					V := b.FixAs[etaleChart]("V")
					given := b.Conjuncts(
						b.Assume(),
						"U is an object",
						"V is an object",
						"their transports are equal")
					b.Show(
						"each is the transport along the inverse of its transport",
						CalcEq(
							Leg(
								b.TermAs[etaleChart](
									"curve_etale_automorphism(F, permutation_inverse(p)).obj(curve_etale_automorphism(F, p).obj(U))"),
								"U is the transport along the inverse of its transport",
								By(back[0].At(U))),
							Leg(
								b.TermAs[etaleChart](
									"curve_etale_automorphism(F, permutation_inverse(p)).obj(curve_etale_automorphism(F, p).obj(V))"),
								"the two transports are equal",
								given[2].Rw(),
								Basic()),
							FinalLeg(
								"and so is V",
								By(back[0].At(V)))))
				}))
			morphismsSeparated := a.Have(
				"two morphisms with one transport are equal, the transport along the inverse undoing it",
				Statement{
					Binders: "∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
					Hypotheses: []string{
						"f ∈ «site».morphisms",
						"g ∈ «site».morphisms",
						"curve_etale_automorphism(F, p).map(f) = curve_etale_automorphism(F, p).map(g)",
					},
					Conclusion: "f = g",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[etaleArrow]("f")
					g := b.FixAs[etaleArrow]("g")
					given := b.Conjuncts(
						b.Assume(),
						"f is a morphism",
						"g is a morphism",
						"their transports are equal")
					b.Show(
						"each is the transport along the inverse of its transport",
						CalcEq(
							Leg(
								b.TermAs[etaleArrow](
									"curve_etale_automorphism(F, permutation_inverse(p)).map(curve_etale_automorphism(F, p).map(f))"),
								"f is the transport along the inverse of its transport",
								By(given[0], back[1].At(f))),
							Leg(
								b.TermAs[etaleArrow](
									"curve_etale_automorphism(F, permutation_inverse(p)).map(curve_etale_automorphism(F, p).map(g))"),
								"the two transports are equal",
								given[2].Rw(),
								Basic()),
							FinalLeg(
								"and so is g",
								By(given[1], back[1].At(g)))))
				}))
			oneToOne := a.Have(
				"so the transport is one-to-one on objects and on morphisms",
				"injective_on(«site».objects, curve_etale_automorphism(F, p).obj) ∧ "+
					"injective_on(«site».morphisms, curve_etale_automorphism(F, p).map)",
				By(
					objectsSeparated,
					morphismsSeparated,
					At(
						functions.InjectiveOnDef.Inst(TypeBinder.BindA[etaleChart](), TypeBinder.BindB[etaleChart]()),
						objects,
						a.TermAs[Fun[etaleChart, etaleChart]]("curve_etale_automorphism(F, p).obj")),
					At(
						functions.InjectiveOnDef.Inst(TypeBinder.BindA[etaleArrow](), TypeBinder.BindB[etaleArrow]()),
						morphisms,
						a.TermAs[Fun[etaleArrow, etaleArrow]]("curve_etale_automorphism(F, p).map"))))
			onto := a.Have(
				"it maps each onto itself: everything is the transport of its transport along the inverse",
				"image(curve_etale_automorphism(F, p).obj, «site».objects) = «site».objects ∧ "+
					"image(curve_etale_automorphism(F, p).map, «site».morphisms) = «site».morphisms",
				BySets(stays, undo[1], undo[2]))
			a.Show(
				"one-to-one and onto, on objects and on morphisms",
				By(oneToOne, onto))
		}),
})}

// AutomorphismTransportCovers — The covering families of the transport of an object are the transports of its covering families: the transport carries covering families to covering families, the transport along the inverse carries them back, and the two transports undo each other.
var AutomorphismTransportCovers = automorphismTransportCoversThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportCovers",
	Key:  "prop_e9457a46ce1eb8a0",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
		},
		Conclusion: "«covers»(curve_etale_automorphism(F, p).obj(U)) = " +
			"{image(curve_etale_automorphism(F, p).map, S):set( " +
			"        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
			"    S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
			"    S ∈ «covers»(U)}",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			baseIn, base, automorphism, object Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			inverse := a.TermAs[Permutation[A]]("permutation_inverse(p)")
			transported := a.TermAs[etaleChart]("curve_etale_automorphism(F, p).obj(U)")
			undo := a.Conjuncts(
				a.Have(
					"the inverse permutation is a chart automorphism, and the transport undoes its transport",
					"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(permutation_inverse(p))) ∧ "+
						"(∀V:prod(set(A), prod(set(A), set(A))). "+
						"    curve_etale_automorphism(F, p).obj( "+
						"        curve_etale_automorphism(F, permutation_inverse(p)).obj(V)) = "+
						"    V) ∧ "+
						"(∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). "+
						"    f ∈ «site».morphisms ⇒ "+
						"    curve_etale_automorphism(F, p).map( "+
						"        curve_etale_automorphism(F, permutation_inverse(p)).map(f)) = "+
						"    f)",
					By(automorphism, AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, p))),
				"the inverse permutation is a chart automorphism",
				"the transport undoes the transport along the inverse on objects",
				"and on morphisms")
			back := a.Have(
				"the transport along the inverse carries the transport of the "+
					"object back to the object, which is the transport of an object",
				"curve_etale_automorphism(F, permutation_inverse(p)).obj( "+
					"    curve_etale_automorphism(F, p).obj(U)) = "+
					"U ∧ "+
					"curve_etale_automorphism(F, p).obj(U) ∈ «site».objects",
				By(
					baseIn,
					base,
					automorphism,
					object,
					undo[0],
					AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, inverse),
					symmetric_group.PermutationInverseInverse.At(p),
					AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p)))
			forward := a.Have(
				"the transport of a covering family of the object covers its transport",
				Statement{
					Binders: "∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
					Hypotheses: []string{
						"S ∈ «covers»(U)",
					},
					Conclusion: "image(curve_etale_automorphism(F, p).map, S) ∈ " +
						"«covers»(curve_etale_automorphism(F, p).obj(U))",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[etaleArrow]]("S")
					covering := b.Assume()
					b.Show(
						"the transport of this covering family",
						By(
							baseIn,
							base,
							automorphism,
							object,
							covering,
							AutomorphismTransportCoverImage.Read(F).At(t, A0, A1, A01, p, U, S)))
				}))
			backward := a.Have(
				"a covering family of the transport is the transport of its "+
					"transport along the inverse, a covering family of the object",
				Statement{
					Binders: "∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)).",
					Hypotheses: []string{
						"S ∈ «covers»(curve_etale_automorphism(F, p).obj(U))",
					},
					Conclusion: "image(curve_etale_automorphism(F, permutation_inverse(p)).map, S) ∈ «covers»(U) ∧ " +
						"image(curve_etale_automorphism(F, p).map, " +
						"    image(curve_etale_automorphism(F, permutation_inverse(p)).map, S)) = " +
						"S",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[etaleArrow]]("S")
					covering := b.Assume()
					members := b.Have(
						"the members of a covering family are morphisms",
						"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f ∈ S ⇒ f ∈ «site».morphisms",
						By(
							b.Unfolded(covering, curve_etale_objects.CurveEtaleCoverageDef),
							At(curve_etale_objects.EtaleCategoryMorphismIff.Inst[A](), ambient, t, A0, A1),
							At(curve_etale_objects.EtaleCategoryObjectIff.Inst[A](), ambient, t, A0, A1)))
					covers := b.Have(
						"the transport of the family along the inverse covers the object",
						"image(curve_etale_automorphism(F, permutation_inverse(p)).map, S) ∈ «covers»(U)",
						By(
							baseIn,
							base,
							undo[0],
							back,
							covering,
							AutomorphismTransportCoverImage.Read(F).At(t, A0, A1, A01, inverse, transported, S)))
					restored := b.Have(
						"and its transport is the family, each member being "+
							"the transport of its transport along the inverse",
						"image(curve_etale_automorphism(F, p).map, "+
							"    image(curve_etale_automorphism(F, permutation_inverse(p)).map, S)) = "+
							"S",
						BySets(members, undo[2]))
					b.Show(
						"both",
						By(covers, restored))
				}))
			families := a.Have(
				"a set of families is the image under φ of another when φ maps that "+
					"into it and each member is φ of its image under ψ, a member of that",
				Statement{
					Binders: "∀c d:set(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
						"∀φ ψ:(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) → " +
						"        set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))).",
					Hypotheses: []string{
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). S ∈ c ⇒ φ(S) ∈ d",
						"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
							"    S ∈ d ⇒ ψ(S) ∈ c ∧ φ(ψ(S)) = S",
					},
					Conclusion: "d = " +
						"{φ(S):set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
						"    S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)) | " +
						"    S ∈ c}",
				},
				Derive(func(b *Argument) {
					b.FixAs[Set[Set[etaleArrow]]]("c")
					b.FixAs[Set[Set[etaleArrow]]]("d")
					b.FixAs[Fun[Set[etaleArrow], Set[etaleArrow]]]("φ")
					b.FixAs[Fun[Set[etaleArrow], Set[etaleArrow]]]("ψ")
					given := b.Assume()
					b.Show(
						"a member of d is the image of its image under ψ, and the image of a member of c is in d",
						BySets(given))
				}))
			a.Show(
				"so the covering families of the transport are the transports of the covering families",
				By(
					forward,
					backward,
					At(
						families,
						a.TermAs[Set[Set[etaleArrow]]]("«covers»(U)"),
						a.TermAs[Set[Set[etaleArrow]]]("«covers»(curve_etale_automorphism(F, p).obj(U))"),
						a.TermAs[Fun[Set[etaleArrow], Set[etaleArrow]]](
							"λS:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
								"    image(curve_etale_automorphism(F, p).map, S)"),
						a.TermAs[Fun[Set[etaleArrow], Set[etaleArrow]]](
							"λS:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). "+
								"    image(curve_etale_automorphism(F, permutation_inverse(p)).map, S)"))))
		}),
})}

// AutomorphismTransportFixesBase — The transport along an automorphism that keeps the three rings of the base fixes the base's triple.
var AutomorphismTransportFixesBase = automorphismTransportFixesBaseThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportFixesBase",
	Key:  "prop_54d7a937635fb827",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
		},
		Conclusion: "curve_etale_automorphism(F, p).obj((A₀, A₁, A₀₁)) = (A₀, A₁, A₀₁)",
	},
		func(
			a *Argument,
			F *Expr[FieldOps[A]],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			automorphism Fact,
		) {
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			kept := a.Have(
				"the automorphism maps each of the three rings onto itself",
				"image(permutation_map(p), A₀) = A₀ ∧ "+
					"image(permutation_map(p), A₁) = A₁ ∧ "+
					"image(permutation_map(p), A₀₁) = A₀₁",
				By(automorphism, At(invertible_lattice_pair.ChartAutomorphismDef.Inst[A](), F, A0, A1, A01, sigma)))
			rings := a.Conjuncts(
				kept,
				"the first chart is mapped onto itself",
				"the second chart is mapped onto itself",
				"the overlap ring is mapped onto itself")
			outerFst := pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Prod[Set[A], Set[A]]]())
			outerSnd := pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Prod[Set[A], Set[A]]]())
			innerFst := pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]())
			innerSnd := pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]())
			charts := a.TermAs[Prod[Set[A], Set[A]]]("(A₁, A₀₁)")
			value := a.Have(
				"the transport of the base is the triple of the images of its rings",
				"curve_etale_automorphism(F, p).obj((A₀, A₁, A₀₁)) = "+
					"(image(permutation_map(p), A₀), image(permutation_map(p), A₁), image(permutation_map(p), A₀₁))",
				By(
					At(CurveEtaleAutomorphismDef.Inst[A](), F, p),
					category.FunctorObjDef,
					At(EtaleChartImageDef.Inst[A](), sigma, a.TermAs[etaleChart]("(A₀, A₁, A₀₁)")),
					At(outerFst, A0, charts),
					At(outerSnd, A0, charts),
					At(innerFst, A1, A01),
					At(innerSnd, A1, A01)))
			a.Show(
				"each image is the ring itself",
				value.Rw(),
				rings[0].Rw(),
				rings[1].Rw(),
				rings[2].Rw(),
				Basic())
		}),
})}

// AutomorphismTransportChartData — The function field and the closed points of the transport of an object are the images of its function field and of its closed points.
var AutomorphismTransportChartData = automorphismTransportChartDataThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportChartData",
	Key:  "prop_3f9b97faece0984a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
		},
		Conclusion: "etale_chart_field(F, curve_etale_automorphism(F, p).obj(U)) = " +
			"image(permutation_map(p), etale_chart_field(F, U)) ∧ " +
			"etale_chart_points(F, curve_etale_automorphism(F, p).obj(U)) = " +
			"image(lattice_pair_image(permutation_map(p)), etale_chart_points(F, U))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			_, _, automorphism, object Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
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
			pair := a.Have(
				"an object of the site is a chart pair",
				"etale_chart_pair(F, t, A₀, A₁, U)",
				By(object, At(EtaleSiteParts, ambient, t, A0, A1, U)))
			rings := a.Have(
				"the three rings of the object are subrings of the field, the charts inside the overlap",
				"snd(snd(U)) ⊆ F.carrier ∧ "+
					"subring(field_ring(F), fst(U)) ∧ "+
					"subring(field_ring(F), fst(snd(U))) ∧ "+
					"subring(field_ring(F), snd(snd(U))) ∧ "+
					"fst(U) ⊆ snd(snd(U)) ∧ "+
					"fst(snd(U)) ⊆ snd(snd(U))",
				By(pair, curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, U)))
			value := a.Have(
				"the transport of the object is the triple of the images of its rings",
				"curve_etale_automorphism(F, p).obj(U) = etale_chart_image(permutation_map(p), U)",
				By(At(TransportValues, ambient, p, U)))
			fieldImage := a.Have(
				"the function field of the image triple is the image of the function field",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), U)) = "+
					"image(permutation_map(p), etale_chart_field(F, U))",
				By(iso, rings, ChartFieldImage.Read(F).At(p, U)))
			pointsImage := a.Have(
				"the closed points of the image triple are the transports of the closed points",
				"etale_chart_points(F, etale_chart_image(permutation_map(p), U)) = "+
					"image(lattice_pair_image(permutation_map(p)), etale_chart_points(F, U))",
				By(iso, rings, ChartPointsImage.Read(F).At(p, U)))
			a.Show(
				"read at the transport of the object",
				value.Rw(),
				By(fieldImage, pointsImage))
		}),
})}

// AutomorphismTransportOrder — The order of the image of a function at the image of a closed point of the transport of an object is the order of the function at the point: the point's chart is a subring of the function field and its ideal a prime of the chart, so the automorphism keeps the order (PointOrderImage), the function field and the charts of the transport being the images of those of the object.
var AutomorphismTransportOrder = automorphismTransportOrderThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportOrder",
	Key:  "prop_37e54db622bd4a73",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀P:prod(set(A), set(A)). " +
			"∀g:A.",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"U ∈ «site».objects",
			"subfield(F, etale_chart_field(F, U))",
			"P ∈ etale_chart_points(F, U)",
			"g ∈ etale_chart_field(F, U)",
		},
		Conclusion: "regular_point_order( " +
			"    restrict_ring(field_ring(F), etale_chart_field(F, curve_etale_automorphism(F, p).obj(U))), " +
			"    fst(curve_etale_automorphism(F, p).obj(U)), " +
			"    fst(snd(curve_etale_automorphism(F, p).obj(U))), " +
			"    lattice_pair_image(permutation_map(p), P), " +
			"    permutation_map(p, g)) = " +
			"regular_point_order(restrict_ring(field_ring(F), etale_chart_field(F, U)), " +
			"    fst(U), " +
			"    fst(snd(U)), " +
			"    P, " +
			"    g)",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			U *Expr[etaleChart],
			P *Expr[Prod[Set[A], Set[A]]],
			g *Expr[A],
			carrier, base, automorphism, object, subfield, point, function Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
			first, second := a.TermAs[Set[A]]("fst(U)"), a.TermAs[Set[A]]("fst(snd(U))")
			chart := a.TermAs[Set[A]]("point_chart(fst(U), fst(snd(U)), P)")
			ideal := a.TermAs[Set[A]]("point_ideal(fst(U), P)")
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
			pair := a.Have(
				"an object of the site is a chart pair",
				"etale_chart_pair(F, t, A₀, A₁, U)",
				By(object, At(EtaleSiteParts, ambient, t, A0, A1, U)))
			charts := a.Have(
				"its two charts are subrings of the field inside its function field",
				"subring(field_ring(F), fst(U)) ∧ "+
					"subring(field_ring(F), fst(snd(U))) ∧ "+
					"fst(U) ⊆ etale_chart_field(F, U) ∧ "+
					"fst(snd(U)) ⊆ etale_chart_field(F, U)",
				BySets(pair, curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, U)))
			closed := a.Have(
				"P is a closed point of the curve of the object",
				"curve_closed_point(field_ring(F), fst(U), fst(snd(U)), snd(snd(U)), P)",
				BySets(point, At(curve_etale_objects.EtaleChartPointsDef.Inst[A](), ambient, U)))
			pointChart := a.Have(
				"the chart of P is one of the two charts",
				"subring(field_ring(F), point_chart(fst(U), fst(snd(U)), P)) ∧ "+
					"point_chart(fst(U), fst(snd(U)), P) ⊆ etale_chart_field(F, U)",
				Derive(func(b *Argument) {
					definition := At(biaffine_rational_point.PointChartDef.Inst[A](), first, second, P)
					b.Cases(b.TermAs[Bool]("fst(P) = fst(U)"))
					b.When(
						"where the first ideal of P is the first chart, its chart is the second",
						func(c *Argument, onFirst Fact) {
							c.Show(
								"a subring inside the function field",
								By(Normalized, charts, onFirst, definition))
						})
					b.Otherwise(
						"where it is not, its chart is the first",
						func(c *Argument, offFirst Fact) {
							c.Show(
								"a subring inside the function field",
								By(Normalized, charts, offFirst, definition))
						})
				}))
			chartRing := a.Have(
				"so the chart of P is a ring",
				"comm_ring_on(restrict_ring(field_ring(F), point_chart(fst(U), fst(snd(U)), P)))",
				By(pointChart, comm_ring.SubringRingOn.Read(field.RingOn.Read(F)).At(chart)))
			maximal := a.Have(
				"the ideal of a closed point is maximal in its chart",
				"maximal_ideal(restrict_ring(field_ring(F), point_chart(fst(U), fst(snd(U)), P)), "+
					"    point_ideal(fst(U), P))",
				By(
					closed,
					At(
						smooth_curve.ClosedPointMaximal.Inst[A](),
						fieldRing,
						first,
						second,
						a.TermAs[Set[A]]("snd(snd(U))"),
						P)))
			prime := a.Have(
				"and so prime",
				"prime_ideal(restrict_ring(field_ring(F), point_chart(fst(U), fst(snd(U)), P)), "+
					"    point_ideal(fst(U), P))",
				By(maximal, ring_ideal.MaximalIsPrime.Read(chartRing).At(ideal)))
			functionField := a.Have(
				"the function field of the transport is the image of the function field",
				"etale_chart_field(F, curve_etale_automorphism(F, p).obj(U)) = "+
					"image(permutation_map(p), etale_chart_field(F, U))",
				By(
					carrier,
					base,
					automorphism,
					object,
					AutomorphismTransportChartData.Read(F).At(t, A0, A1, A01, p, U)))
			transportCharts := a.Have(
				"and its charts are the images of the charts",
				"fst(curve_etale_automorphism(F, p).obj(U)) = image(permutation_map(p), fst(U)) ∧ "+
					"fst(snd(curve_etale_automorphism(F, p).obj(U))) = image(permutation_map(p), fst(snd(U)))",
				By(
					At(TransportValues, ambient, p, U),
					ChartImageComponents.At(a.TermAs[Fun[A, A]]("permutation_map(p)"), U)))
			a.Show(
				"the automorphism keeps the order at the point",
				By(
					functionField,
					transportCharts,
					iso,
					subfield,
					pointChart,
					prime,
					function,
					regular_point.PointOrderImage.Read(F).At(
						p, a.TermAs[Set[A]]("etale_chart_field(F, U)"), first, second, P, g)))
		}),
	Reading: "The function field of the object is asked to be a subfield: it " +
		"is the field of fractions of the overlap ring, and for the geometric " +
		"curve EtaleChartIsCurve states it. It makes the local ring at a closed " +
		"point a ring, so that the signed powers stay inside the function field.",
})}

// AutomorphismTransportPointImage — The image of a transported pair of ideals under the transport of a morphism is the transport of its image under the morphism.
var AutomorphismTransportPointImage = automorphismTransportPointImageThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportPointImage",
	Key:  "prop_8f6f74b4d38e6fe0",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀A₀ A₁ A₀₁:set(A). " +
			"∀p:permutation(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀Q:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"f ∈ «site».morphisms",
		},
		Conclusion: "etale_point_image(curve_etale_automorphism(F, p).map(f), " +
			"    lattice_pair_image(permutation_map(p), Q)) = " +
			"lattice_pair_image(permutation_map(p), etale_point_image(f, Q))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			f *Expr[etaleArrow],
			Q *Expr[Prod[Set[A], Set[A]]],
			_, _, automorphism, morphism Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("F")
			target := a.TermAs[etaleChart]("f.target")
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
			pair := a.Have(
				"the target of a morphism is a chart pair",
				"etale_chart_pair(F, t, A₀, A₁, f.target)",
				By(morphism, EtaleSiteParts.At(ambient, t, A0, A1, target, f, f)))
			rings := a.Have(
				"the overlap ring of the target lies in the field and "+
					"in the function field, and holds the two chart rings",
				"snd(snd(f.target)) ⊆ F.carrier ∧ "+
					"fst(f.target) ⊆ snd(snd(f.target)) ∧ "+
					"fst(snd(f.target)) ⊆ snd(snd(f.target)) ∧ "+
					"snd(snd(f.target)) ⊆ etale_chart_field(F, f.target)",
				By(pair, curve_etale_objects.EtaleChartPairRings.Read(F).At(t, A0, A1, target)))
			fieldImage := a.Have(
				"the function field of the image of the target is the image of its function field",
				"etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)) = "+
					"image(permutation_map(p), etale_chart_field(F, f.target))",
				By(iso, rings, ChartFieldImage.Read(F).At(p, target)))
			_, conjugateDef := a.LetAs[Fun[A, A]](
				"ψ",
				"normalize_on(etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), "+
					"    F.zero, "+
					"    permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p)))")
			conjugate := a.Have(
				"on the image of the overlap ring the transported map is the conjugate of the map",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ image(permutation_map(p), snd(snd(f.target)))",
					},
					Conclusion: "ψ(x) = permutation_map(p, f.map(permutation_map(permutation_inverse(p), x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					inField := b.Have(
						"the image of the overlap ring lies in the function field of the image triple",
						"x ∈ etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))",
						BySets(member, rings, fieldImage))
					b.Show(
						"there the normalized map is the composite itself",
						By(
							conjugateDef,
							inField,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								b.TermAs[Set[A]]("etale_chart_field(F, etale_chart_image(permutation_map(p), f.target))"),
								b.TermAs[A]("F.zero"),
								b.TermAs[Fun[A, A]](
									"permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p))"),
								x),
							functions.ComposeApply))
				}))
			firstIdeal := a.Have(
				"on the first chart: a point of the image is carried into the image "+
					"of the ideal exactly when its preimage is carried into the ideal",
				"{x:A | "+
					"    x ∈ image(permutation_map(p), fst(f.target)) ∧ ψ(x) ∈ image(permutation_map(p), fst(Q))} = "+
					"image(permutation_map(p), {x:A | x ∈ fst(f.target) ∧ f.map(x) ∈ fst(Q)})",
				BySets(conjugate, rings, symmetric_group.MapInverse, symmetric_group.MapInverseRight))
			secondIdeal := a.Have(
				"on the second chart likewise",
				"{x:A | "+
					"    x ∈ image(permutation_map(p), fst(snd(f.target))) ∧ "+
					"    ψ(x) ∈ image(permutation_map(p), snd(Q))} = "+
					"image(permutation_map(p), {x:A | x ∈ fst(snd(f.target)) ∧ f.map(x) ∈ snd(Q)})",
				BySets(conjugate, rings, symmetric_group.MapInverse, symmetric_group.MapInverseRight))
			value := a.Have(
				"the transport of the morphism goes between the image triples, with the conjugate as its map",
				"curve_etale_automorphism(F, p).map(f) = "+
					"mk_morphism(etale_chart_image(permutation_map(p), f.source), "+
					"    etale_chart_image(permutation_map(p), f.target), "+
					"    ψ)",
				By(conjugateDef, TransportValues.At(ambient, p, target, f)))
			a.Show(
				"both sides are the pair of these two sets",
				value.Rw(),
				Simp(
					Fwd(curve_etale_objects.EtalePointImageDef),
					Fwd(category.TripleTargetDef),
					Fwd(category.TripleMapDef),
					Fwd(ChartImageComponents),
					Fwd(invertible_lattice_pair.LatticePairImageDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd)),
				firstIdeal.Rw(),
				secondIdeal.Rw(),
				Basic())
		}),
	Reading: "Q is any pair of sets, not only a closed point of the source.",
})}

// AutomorphismTransportPlaces — The image of a geometric point under an automorphism that keeps the base is a geometric point, and its lifts to the transport of an object are the conjugates of the lifts of the point to the object: the conjugate of a lift is a lift, and conjugating back by the inverse returns each lift of the image.
var AutomorphismTransportPlaces = automorphismTransportPlacesThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismTransportPlaces",
	Key:  "prop_f6b792516825d993",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ A₀₁:set(A). ∀p:permutation(A). ∀V:set(A).",
		Hypotheses: []string{
			"A₀₁ ⊆ F.carrier",
			"biaffine(restrict_ring(field_ring(F), A₀₁), A₀, A₁, t, F.inv(t))",
			"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(p))",
			"etale_place(F, A₀, A₁, V)",
		},
		Conclusion: "etale_place(F, A₀, A₁, image(permutation_map(p), V)) ∧ " +
			"(∀U:prod(set(A), prod(set(A), set(A))). " +
			"    U ∈ «site».objects ⇒ " +
			"    etale_place_lifts(F, " +
			"        A₀, " +
			"        A₁, " +
			"        image(permutation_map(p), V), " +
			"        curve_etale_automorphism(F, p).obj(U)) = " +
			"    {permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)):A → A | " +
			"        ι:A → A | " +
			"        ι ∈ etale_place_lifts(F, A₀, A₁, V, U)})",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			t *Expr[A],
			A0, A1, A01 *Expr[Set[A]],
			p *Expr[Permutation[A]],
			V *Expr[Set[A]],
			baseIn, base, automorphism, place Fact,
		) {
			inverse := a.TermAs[Permutation[A]]("permutation_inverse(p)")
			imageOfV := a.TermAs[Set[A]]("image(permutation_map(p), V)")
			placed := a.Have(
				"the image of the geometric point is a geometric point",
				"etale_place(F, A₀, A₁, image(permutation_map(p), V))",
				By(automorphism, place, PlaceImage.Read(F).At(A0, A1, A01, V, p)))
			undo := a.Have(
				"the inverse permutation is a chart automorphism",
				"chart_automorphism(F, A₀, A₁, A₀₁, permutation_map(permutation_inverse(p)))",
				By(automorphism, AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, p)))
			families := a.Have(
				"a set of maps is the image under φ of another when φ maps that "+
					"into it and each member is φ of its image under ψ, a member of that",
				Statement{
					Binders: "∀c d:set(A → A). ∀φ ψ:((A → A) → (A → A)).",
					Hypotheses: []string{
						"∀ι:(A → A). ι ∈ c ⇒ φ(ι) ∈ d",
						"∀κ:(A → A). κ ∈ d ⇒ ψ(κ) ∈ c ∧ φ(ψ(κ)) = κ",
					},
					Conclusion: "d = {φ(ι):A → A | ι:A → A | ι ∈ c}",
				},
				Derive(func(b *Argument) {
					b.FixAs[Set[Fun[A, A]]]("c")
					b.FixAs[Set[Fun[A, A]]]("d")
					b.FixAs[Fun[Fun[A, A], Fun[A, A]]]("φ")
					b.FixAs[Fun[Fun[A, A], Fun[A, A]]]("ψ")
					given := b.Assume()
					b.Show(
						"a member of d is the image of its image under ψ, and the image of a member of c is in d",
						BySets(given))
				}))
			lifts := a.Have(
				"the lifts of the image to the transport of an object are the conjugates of the lifts of the point",
				Statement{
					Binders: "∀U:prod(set(A), prod(set(A), set(A))).",
					Hypotheses: []string{
						"U ∈ «site».objects",
					},
					Conclusion: "etale_place_lifts(F, " +
						"    A₀, " +
						"    A₁, " +
						"    image(permutation_map(p), V), " +
						"    curve_etale_automorphism(F, p).obj(U)) = " +
						"{permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)):A → A | " +
						"    ι:A → A | " +
						"    ι ∈ etale_place_lifts(F, A₀, A₁, V, U)}",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[etaleChart]("U")
					object := b.Assume()
					transported := b.TermAs[etaleChart]("curve_etale_automorphism(F, p).obj(U)")
					back := b.Have(
						"the transport along the inverse carries the transport of the "+
							"object back to it, and the transport of the object is an object",
						"curve_etale_automorphism(F, permutation_inverse(p)).obj( "+
							"    curve_etale_automorphism(F, p).obj(U)) = "+
							"U ∧ "+
							"curve_etale_automorphism(F, p).obj(U) ∈ «site».objects",
						By(
							baseIn,
							base,
							automorphism,
							object,
							undo,
							AutomorphismTransportInverse.Read(F).At(t, A0, A1, A01, inverse),
							symmetric_group.PermutationInverseInverse.At(p),
							AutomorphismTransportInSite.Read(F).At(t, A0, A1, A01, p)))
					forward := b.Have(
						"the conjugate of a lift of the point is a lift of its image to the transport",
						Statement{
							Binders: "∀ι:(A → A).",
							Hypotheses: []string{
								"ι ∈ etale_place_lifts(F, A₀, A₁, V, U)",
							},
							Conclusion: "permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)) ∈ " +
								"etale_place_lifts(F, A₀, A₁, image(permutation_map(p), V), curve_etale_automorphism(F, p).obj(U))",
						},
						Derive(func(c *Argument) {
							ι := c.FixAs[Fun[A, A]]("ι")
							isLift := c.Assume()
							c.Show(
								"the conjugate of this lift",
								By(automorphism, object, isLift, PlaceLiftImage.Read(F).At(t, A0, A1, A01, V, p, U, ι)))
						}))
					backward := b.Have(
						"a lift of the image to the transport is the conjugate "+
							"of its conjugate by the inverse, a lift of the point",
						Statement{
							Binders: "∀κ:(A → A).",
							Hypotheses: []string{
								"κ ∈ " +
									"etale_place_lifts(F, A₀, A₁, image(permutation_map(p), V), curve_etale_automorphism(F, p).obj(U))",
							},
							Conclusion: "permutation_map(permutation_inverse(p)) ∘ κ ∘ permutation_map(p) ∈ " +
								"etale_place_lifts(F, A₀, A₁, V, U) ∧ " +
								"permutation_map(p) ∘ " +
								"(permutation_map(permutation_inverse(p)) ∘ κ ∘ permutation_map(p)) ∘ " +
								"permutation_map(permutation_inverse(p)) = " +
								"κ",
						},
						Derive(func(c *Argument) {
							κ := c.FixAs[Fun[A, A]]("κ")
							isLift := c.Assume()
							lifted := c.Have(
								"read at the inverse, whose inverse is the permutation, the "+
									"conjugate of the lift is a lift of the point to the object",
								"permutation_map(permutation_inverse(p)) ∘ κ ∘ permutation_map(p) ∈ "+
									"etale_place_lifts(F, A₀, A₁, V, U)",
								By(
									undo,
									back,
									isLift,
									PlaceLiftImage.Read(F).At(t, A0, A1, A01, imageOfV, inverse, transported, κ),
									symmetric_group.PermutationInverseInverse.At(p),
									symmetric_group.PermutationImageInverse.At(p, V)))
							restored := c.Have(
								"and the conjugate of that is the lift, the inverse undoing the permutation",
								"permutation_map(p) ∘ "+
									"(permutation_map(permutation_inverse(p)) ∘ κ ∘ permutation_map(p)) ∘ "+
									"permutation_map(permutation_inverse(p)) = "+
									"κ",
								Funext(),
								By(functions.ComposeApply, symmetric_group.MapInverseRight))
							c.Show(
								"both",
								By(lifted, restored))
						}))
					b.Show(
						"so the lifts to the transport are the conjugates of the lifts",
						By(
							forward,
							backward,
							At(
								families,
								b.TermAs[Set[Fun[A, A]]]("etale_place_lifts(F, A₀, A₁, V, U)"),
								b.TermAs[Set[Fun[A, A]]](
									"etale_place_lifts(F, "+
										"    A₀, "+
										"    A₁, "+
										"    image(permutation_map(p), V), "+
										"    curve_etale_automorphism(F, p).obj(U))"),
								b.TermAs[Fun[Fun[A, A], Fun[A, A]]](
									"λι:(A → A). permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p))"),
								b.TermAs[Fun[Fun[A, A], Fun[A, A]]](
									"λκ:(A → A). permutation_map(permutation_inverse(p)) ∘ κ ∘ permutation_map(p)"))))
				}))
			a.Show(
				"the image is a geometric point, and the lifts are carried by conjugation",
				By(placed, lifts))
		}),
})}
