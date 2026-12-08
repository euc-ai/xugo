// points_transport.go — bijections of families of points along an
// isomorphism of sites.
//
// A family of points is indexed by a set X, the point i given by its lifts
// P(i, W) to each object W and the push-forward a(i) of lifts along the
// morphisms: the fibre functor W ↦ P(i, W). Along an isomorphism of sites
// Θ, a transport of one family onto another is a bijection β of the indices
// and, for each index, a natural isomorphism of fibre functors P(i) ≅
// P'(β(i)) ∘ Θ: its component μ(i, W) carries the lifts of the point i to W
// bijectively onto the lifts of β(i) to the image of W, compatibly with
// pushing lifts forward. Along the inverse isomorphism the inverse
// components are a transport back, two transports compose, and a transport
// followed by its inverse is the identity on indices and lifts.

package site_isomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SitePointsTransportDef — `site_points_transport(C, X, P, a, X', P', a',
// Θ, β, μ)`: β carries the indices X one-to-one onto X', and μ(i, W)
// carries the lifts of the point i to an object W bijectively onto the
// lifts of the point β(i) to Θ.obj(W), natural in the morphisms.
var SitePointsTransportDef = sitePointsTransportDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SitePointsTransportDef",
	Key:     "prop_cb4ef3c1c8037e7e",
	Const:   "site_points_transport",
	Subject: "μ",
	Type: "category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"functor_ops(A, M, A, M) → " +
		"(I → I) → " +
		"(I → A → Z → Z) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"    site_points_transport(C, X, P, a, X', P', a', Θ, β, μ) ⇔ " +
			"    injective_on(X, β) ∧ " +
			"    image(β, X) = X' ∧ " +
			"    (∀i:I. ∀W:A. " +
			"        i ∈ X ∧ W ∈ C.objects ⇒ " +
			"        injective_on(P(i, W), μ(i, W)) ∧ image(μ(i, W), P(i, W)) = P'(β(i), Θ.obj(W))) ∧ " +
			"    (∀i:I. ∀f:M. ∀x:Z. " +
			"        i ∈ X ∧ f ∈ C.morphisms ∧ x ∈ P(i, C.source(f)) ⇒ " +
			"        μ(i, C.target(f), a(i, f, x)) = a'(β(i), Θ.map(f), μ(i, C.source(f), x)))",
	},
	Reading: "The two families share their types of indices and of lifts. A " +
		"point is the fibre functor W ↦ P(i, W), and μ(i) is a natural isomorphism of " +
		"P(i) with P'(β(i)) ∘ Θ, so its components are per object: the fibres over two " +
		"objects are subsets of one type and may meet. For the empty families it holds.",
})}

// SitePointsTransportIndices — β is one-to-one on the indices.
var SitePointsTransportIndices = sitePointsTransportIndicesThm{family.Add(registry.ProofEntry{
	Name:  "SitePointsTransportIndices",
	Key:   "prop_d832a9c81c660fed",
	Build: SitePointsTransportDef.Axiom("injective_on(X, β)"),
})}

// SitePointsTransportIndicesOnto — β carries the indices X onto X'.
var SitePointsTransportIndicesOnto = sitePointsTransportIndicesOntoThm{family.Add(registry.ProofEntry{
	Name:  "SitePointsTransportIndicesOnto",
	Key:   "prop_9b8592ccf15b4251",
	Build: SitePointsTransportDef.Axiom("image(β, X) = X'"),
})}

// SitePointsTransportLifts — the component μ(i, W) carries the lifts of the
// point i to an object W bijectively onto the lifts of the point β(i) to
// its image.
var SitePointsTransportLifts = sitePointsTransportLiftsThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportLifts",
	Key:  "prop_884d0d0f4797125",
	Build: SitePointsTransportDef.Axiom(Statement{
		Binders: "∀i:I. ∀W:A.",
		Hypotheses: []string{
			"i ∈ X",
			"W ∈ C.objects",
		},
		Conclusion: "injective_on(P(i, W), μ(i, W)) ∧ image(μ(i, W), P(i, W)) = P'(β(i), Θ.obj(W))",
	}),
})}

// SitePointsTransportNatural — the components commute with pushing lifts
// forward.
var SitePointsTransportNatural = sitePointsTransportNaturalThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportNatural",
	Key:  "prop_d435793531a829da",
	Build: SitePointsTransportDef.Axiom(Statement{
		Binders: "∀i:I. ∀f:M. ∀x:Z.",
		Hypotheses: []string{
			"i ∈ X",
			"f ∈ C.morphisms",
			"x ∈ P(i, C.source(f))",
		},
		Conclusion: "μ(i, C.target(f), a(i, f, x)) = a'(β(i), Θ.map(f), μ(i, C.source(f), x))",
	}),
})}

// SitePointsTransportInverse — along the inverse of an isomorphism of
// categories, the inverse bijection of the indices and the inverses of the
// components, taken at the preimage of each object, are a transport of the
// points back. Naturality of the inverse reads that each a(i) carries lifts
// to lifts.
var SitePointsTransportInverse = sitePointsTransportInverseThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportInverse",
	Key:  "prop_f50098d16a6b3792",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"∀i:I. i ∈ X ⇒ site_copresheaf(C, P(i), a(i))",
			"site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)",
		},
		Conclusion: "site_points_transport(C', " +
			"    X', " +
			"    P', " +
			"    a', " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    «inverse», " +
			"    inverse_on(X, β), " +
			"    «inverse lifts»)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse lifts", Text: "λj:I. λV:A. " +
				"    inverse_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), " +
				"        μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)))"},
		},
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		iso, copresheaves, transport Fact,
	) {
		indices := Read(SitePointsTransportIndices, transport)
		onto := Read(SitePointsTransportIndicesOnto, transport)
		lifts := Read(SitePointsTransportLifts, transport)
		pushes := Read(SitePointsTransportNatural, transport)
		inverseFunctor := category.IsomorphismOfCategoriesFunctor.Read(
			category.IsomorphismOfCategoriesInverse.Read(iso))
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		bijection := b.Have(
			"the inverse of β carries X' one-to-one onto X",
			"injective_on(X', inverse_on(X, β)) ∧ image(inverse_on(X, β), X') = X",
			By(
				Normalized,
				indices,
				onto,
				functions.InverseOnInjective.At(X, β),
				functions.InverseOnImage.At(X, β)))
		index := b.Have(
			"the inverse of β takes X' into X, and β carries it back",
			"∀j:I. j ∈ X' ⇒ inverse_on(X, β, j) ∈ X ∧ β(inverse_on(X, β, j)) = j",
			Derive(func(c *Argument) {
				j := c.FixAs[I]("j")
				in := c.Assume()
				c.Show(
					"j is in the image of β",
					By(Normalized, in, onto, functions.InverseOnIn.At(X, β, j), functions.InverseOnRight.At(X, β, j)))
			}))
		fibres := b.Have(
			"the inverse components are bijections of the fibres back",
			Statement{
				Binders: "∀j:I. ∀V:A.",
				Hypotheses: []string{
					"j ∈ X'",
					"V ∈ C'.objects",
				},
				Conclusion: "injective_on(P'(j, V), «inverse lifts»(j, V)) ∧ " +
					"image(«inverse lifts»(j, V), P'(j, V)) = P(inverse_on(X, β, j), «inverse».obj(V))",
			},
			Simp(Fwd(category.FunctorObjDef)),
			Derive(func(c *Argument) {
				j, V := c.FixAs[I]("j"), c.FixAs[A]("V")
				in := c.Conjuncts(
					c.Assume(),
					"j is an index of X'",
					"V is an object of C'")
				i := c.TermAs[I]("inverse_on(X, β, j)")
				W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
				ends := c.Have(
					"the preimages of j and of V are an index and an object whose images are j and V",
					"inverse_on(X, β, j) ∈ X ∧ "+
						"β(inverse_on(X, β, j)) = j ∧ "+
						"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ "+
						"Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
					By(in[0], in[1], index.At(j), objectBack.At(V)))
				component := c.Have(
					"the component at the preimages is a bijection onto the fibre of j over V",
					"injective_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), "+
						"    μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))) ∧ "+
						"image(μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), "+
						"    P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))) = "+
						"P'(j, V)",
					By(ends, lifts.At(i, W)))
				fibre := c.TermAs[Set[Z]]("P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))")
				map_ := c.TermAs[Fun[Z, Z]]("μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))")
				c.Show(
					"the inverse of a bijection is a bijection back",
					By(
						component,
						functions.InverseOnInjective.At(fibre, map_),
						functions.InverseOnImage.At(fibre, map_)))
			}))
		natural := b.Have(
			"the inverse components commute with pushing lifts forward",
			Statement{
				Binders: "∀j:I. ∀g:M. ∀y:Z.",
				Hypotheses: []string{
					"j ∈ X'",
					"g ∈ C'.morphisms",
					"y ∈ P'(j, C'.source(g))",
				},
				Conclusion: "«inverse lifts»(j, C'.target(g), a'(j, g, y)) = " +
					"a(inverse_on(X, β, j), «inverse».map(g), «inverse lifts»(j, C'.source(g), y))",
			},
			Simp(Fwd(category.FunctorMapDef)),
			Derive(func(c *Argument) {
				j, g, y := c.FixAs[I]("j"), c.FixAs[M]("g"), c.FixAs[Z]("y")
				in := c.Conjuncts(
					c.Assume(),
					"j is an index of X'",
					"g is a morphism of C'",
					"y is a lift of j to the source of g")
				i := c.TermAs[I]("inverse_on(X, β, j)")
				f := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
				x := c.TermAs[Z]("«inverse lifts»(j, C'.source(g), y)")
				arrow := c.Have(
					"the preimage of g is a morphism of C between the "+
						"preimages of the ends of g, and Θ carries it to g",
					"inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ "+
						"C.source(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.source(g)) ∧ "+
						"C.target(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.target(g)) ∧ "+
						"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g",
					By(
						in[1],
						GroupPremises(in[1], category.FunctorMapEnds.Read(inverseFunctor).AsFact().At(g)),
						Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(g)))
				ends := c.Have(
					"the ends of g are the images of their preimages",
					"inverse_on(C.objects, Θ.obj, C'.source(g)) ∈ C.objects ∧ "+
						"Θ.obj(inverse_on(C.objects, Θ.obj, C'.source(g))) = C'.source(g) ∧ "+
						"inverse_on(C.objects, Θ.obj, C'.target(g)) ∈ C.objects ∧ "+
						"Θ.obj(inverse_on(C.objects, Θ.obj, C'.target(g))) = C'.target(g)",
					By(
						in[1],
						category.MorphismEnds.Read(category.FunctorTargetCategory.Read(
							category.IsomorphismOfCategoriesFunctor.Read(iso))).AsFact().At(g),
						objectBack.At(c.TermAs[A]("C'.source(g)")),
						objectBack.At(c.TermAs[A]("C'.target(g)"))))
				point := c.Have(
					"the preimage of j is an index of X carried to j",
					"inverse_on(X, β, j) ∈ X ∧ β(inverse_on(X, β, j)) = j",
					By(in[0], index.At(j)))
				sourceFibre := c.TermAs[Set[Z]](
					"P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g)))")
				sourceMap := c.TermAs[Fun[Z, Z]](
					"μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g)))")
				sourceComponent := c.Have(
					"the component over the preimage of the source of g is a bijection onto the fibre of j over it",
					"injective_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g))), "+
						"    μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g)))) ∧ "+
						"image(μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g))), "+
						"    P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.source(g)))) = "+
						"P'(j, C'.source(g))",
					By(ends, point, lifts.At(i, c.TermAs[A]("inverse_on(C.objects, Θ.obj, C'.source(g))"))))
				lift := c.Have(
					"the inverse component takes y to a lift of the preimage of j to the "+
						"source of the preimage of g, which the component carries back to y",
					"«inverse lifts»(j, C'.source(g), y) ∈ "+
						"P(inverse_on(X, β, j), C.source(inverse_on(C.morphisms, Θ.map, g))) ∧ "+
						"μ(inverse_on(X, β, j), "+
						"    C.source(inverse_on(C.morphisms, Θ.map, g)), "+
						"    «inverse lifts»(j, C'.source(g), y)) = "+
						"y",
					By(
						in[2],
						arrow,
						sourceComponent,
						functions.InverseOnIn.At(sourceFibre, sourceMap, y),
						functions.InverseOnRight.At(sourceFibre, sourceMap, y)))
				pushed := c.Have(
					"its push-forward along the preimage of g is a lift to the target of the preimage of g",
					"a(inverse_on(X, β, j), "+
						"    inverse_on(C.morphisms, Θ.map, g), "+
						"    «inverse lifts»(j, C'.source(g), y)) ∈ "+
						"P(inverse_on(X, β, j), C.target(inverse_on(C.morphisms, Θ.map, g)))",
					By(
						arrow,
						lift,
						c.Conjuncts(
							c.Unfolded(GroupPremises(point, copresheaves.At(i)), site_points.SiteCopresheafDef),
							"C is a category",
							"a(i) carries lifts to lifts",
							"a(i) of an identity is the identity",
							"a(i) respects composition")[1].At(f, x)))
				value := c.Have(
					"the component carries that push-forward to the push-forward of y along g",
					"μ(inverse_on(X, β, j), "+
						"    C.target(inverse_on(C.morphisms, Θ.map, g)), "+
						"    a(inverse_on(X, β, j), "+
						"        inverse_on(C.morphisms, Θ.map, g), "+
						"        «inverse lifts»(j, C'.source(g), y))) = "+
						"a'(j, g, y)",
					By(point, arrow, lift, pushes.At(i, f, x)))
				targetFibre := c.TermAs[Set[Z]](
					"P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.target(g)))")
				targetMap := c.TermAs[Fun[Z, Z]](
					"μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.target(g)))")
				targetComponent := c.Have(
					"the component over the preimage of the target of g is one-to-one",
					"injective_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.target(g))), "+
						"    μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, C'.target(g))))",
					By(ends, point, lifts.At(i, c.TermAs[A]("inverse_on(C.objects, Θ.obj, C'.target(g))"))))
				c.Show(
					"the inverse component over the target undoes the component",
					By(
						arrow,
						pushed,
						value,
						targetComponent,
						functions.InverseOnLeft.At(
							targetFibre,
							targetMap,
							c.TermAs[Z]("a(inverse_on(X, β, j), "+
								"    inverse_on(C.morphisms, Θ.map, g), "+
								"    «inverse lifts»(j, C'.source(g), y))"))))
			}))
		b.Show(
			"the inverse data are a transport of the points back",
			SitePointsTransportDef.Intro(By(bijection, fibres, natural)))
	}),
})}

// SitePointsTransportRoundTrip — a transport of points followed by its
// inverse, in either order, is the identity on the indices and on the
// lifts.
var SitePointsTransportRoundTrip = sitePointsTransportRoundTripThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportRoundTrip",
	Key:  "prop_16572b2cae345ed6",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)",
		},
		Conclusion: "(∀i:I. i ∈ X ⇒ inverse_on(X, β, β(i)) = i) ∧ " +
			"(∀i:I. ∀W:A. ∀z:Z. " +
			"    i ∈ X ∧ W ∈ C.objects ∧ z ∈ P(i, W) ⇒ «inverse lifts»(β(i), Θ.obj(W), μ(i, W, z)) = z) ∧ " +
			"(∀j:I. j ∈ X' ⇒ β(inverse_on(X, β, j)) = j) ∧ " +
			"(∀j:I. ∀V:A. ∀y:Z. " +
			"    j ∈ X' ∧ V ∈ C'.objects ∧ y ∈ P'(j, V) ⇒ " +
			"    μ(inverse_on(X, β, j), «inverse».obj(V), «inverse lifts»(j, V, y)) = y)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse lifts", Text: "λj:I. λV:A. " +
				"    inverse_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), " +
				"        μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)))"},
		},
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		iso, transport Fact,
	) {
		indices := Read(SitePointsTransportIndices, transport)
		onto := Read(SitePointsTransportIndicesOnto, transport)
		lifts := Read(SitePointsTransportLifts, transport)
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		objects := b.TermAs[Set[A]]("C.objects")
		obj := b.TermAs[Fun[A, A]]("Θ.obj")
		b.Show(
			"each round trip is the identity",
			SplitConjAll(
				Case(
					"the inverse of β undoes β",
					Derive(func(c *Argument) {
						i := c.FixAs[I]("i")
						c.Show(
							"β is one-to-one on X",
							By(c.Assume(), indices, functions.InverseOnLeft.At(X, β, i)))
					})),
				Case(
					"the inverse components undo the components",
					Derive(func(c *Argument) {
						i, W, z := c.FixAs[I]("i"), c.FixAs[A]("W"), c.FixAs[Z]("z")
						in := c.Conjuncts(
							c.Assume(),
							"i is an index of X",
							"W is an object of C",
							"z is a lift of i to W")
						returns := c.Have(
							"the preimages of β(i) and of the image of W are i and W",
							"inverse_on(X, β, β(i)) = i ∧ inverse_on(C.objects, Θ.obj, Θ.obj(W)) = W",
							By(
								in[0],
								in[1],
								indices,
								category.IsomorphismOfCategoriesObjects.Read(iso),
								functions.InverseOnLeft.At(X, β, i),
								functions.InverseOnLeft.At(objects, obj, W)))
						fibre := c.TermAs[Set[Z]]("P(i, W)")
						component := c.TermAs[Fun[Z, Z]]("μ(i, W)")
						c.Show(
							"the component over W is one-to-one",
							Simp(Fwd(returns)),
							By(in[0], in[1], in[2], lifts.At(i, W), functions.InverseOnLeft.At(fibre, component, z)))
					})),
				Case(
					"β undoes its inverse",
					Derive(func(c *Argument) {
						j := c.FixAs[I]("j")
						c.Show(
							"j is in the image of β",
							By(c.Assume(), onto, functions.InverseOnRight.At(X, β, j)))
					})),
				Case(
					"the components undo the inverse components",
					Derive(func(c *Argument) {
						j, V, y := c.FixAs[I]("j"), c.FixAs[A]("V"), c.FixAs[Z]("y")
						in := c.Conjuncts(
							c.Assume(),
							"j is an index of X'",
							"V is an object of C'",
							"y is a lift of j to V")
						i := c.TermAs[I]("inverse_on(X, β, j)")
						W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
						ends := c.Have(
							"the preimages of j and of V are an index and an object whose images are j and V",
							"inverse_on(X, β, j) ∈ X ∧ "+
								"β(inverse_on(X, β, j)) = j ∧ "+
								"inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ "+
								"Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
							By(
								in[0],
								in[1],
								onto,
								functions.InverseOnIn.At(X, β, j),
								functions.InverseOnRight.At(X, β, j),
								objectBack.At(V)))
						fibre := c.TermAs[Set[Z]]("P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))")
						component := c.TermAs[Fun[Z, Z]]("μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V))")
						image := c.Have(
							"y is in the image of the component at the preimages",
							"y ∈ "+
								"image(μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), "+
								"    P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)))",
							By(Normalized, in[2], ends, lifts.At(i, W)))
						c.Show(
							"the component carries the inverse image of y back to y",
							Simp(Fwd(category.FunctorObjDef)),
							By(image, functions.InverseOnRight.At(fibre, component, y)))
					}))))
	}),
})}

// SitePointsTransportCompose — two transports of points compose along the
// composite functor: the indices by the composite bijection, the lifts by
// the composite components μ'(β(i), Θ.obj(W)) ∘ μ(i, W).
var SitePointsTransportCompose = sitePointsTransportComposeThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportCompose",
	Key:  "prop_ec991bf37ff91bd9",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀X X' X'':set(I). " +
			"∀P P' P'':(I → A → set(Z)). " +
			"∀a a' a'':(I → M → Z → Z). " +
			"∀Θ Θ':functor_ops(A, M, A, M). " +
			"∀β β':(I → I). " +
			"∀μ μ':(I → A → Z → Z).",
		Hypotheses: []string{
			"functor(C, C', Θ)",
			"site_points_transport(C, X, P, a, X', P', a', Θ, β, μ)",
			"site_points_transport(C', X', P', a', X'', P'', a'', Θ', β', μ')",
		},
		Conclusion: "site_points_transport(C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    X'', " +
			"    P'', " +
			"    a'', " +
			"    functor_compose(C, Θ', Θ), " +
			"    λi:I. β'(β(i)), " +
			"    λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)))",
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		X, X2, X3 *Expr[Set[I]],
		P, P2, P3 *Expr[Fun3[I, A, Z, Bool]],
		a, a2, a3 *Expr[Fun3[I, M, Z, Z]],
		Θ, Θ2 *Expr[category.FunctorOps[A, M, A, M]],
		β, β2 *Arrow[I, I],
		μ, μ2 *Expr[Fun3[I, A, Z, Z]],
		functor, first, second Fact,
	) {
		fIndices := Read(SitePointsTransportIndices, first)
		fOnto := Read(SitePointsTransportIndicesOnto, first)
		fLifts := Read(SitePointsTransportLifts, first)
		fNatural := Read(SitePointsTransportNatural, first)
		gIndices := Read(SitePointsTransportIndices, second)
		gOnto := Read(SitePointsTransportIndicesOnto, second)
		gLifts := Read(SitePointsTransportLifts, second)
		gNatural := Read(SitePointsTransportNatural, second)
		apply := b.Conjuncts(
			category.FunctorComposeApply.At(C, Θ2, Θ),
			"the composite on objects",
			"the composite on morphisms")
		point := b.Have(
			"β takes X into X'",
			"∀i:I. i ∈ X ⇒ β(i) ∈ X'",
			Derive(func(c *Argument) {
				i := c.FixAs[I]("i")
				c.Show(
					"i is in X, so β(i) is in its image",
					By(Normalized, c.Assume(), fOnto, set_image.FunInImage.At(β, X, i)))
			}))
		indices := b.Have(
			"the composite of β and β' carries X one-to-one onto X''",
			"injective_on(X, λi:I. β'(β(i))) ∧ image(λi:I. β'(β(i)), X) = X''",
			By(
				fIndices,
				fOnto,
				gIndices,
				gOnto,
				functions.BijectiveOnCompose.At(X, X2, X3, β, β2, b.TermAs[Fun[I, I]]("λi:I. β'(β(i))"))))
		fibres := b.Have(
			"the composite components are bijections of the fibres",
			Statement{
				Binders: "∀i:I. ∀W:A.",
				Hypotheses: []string{
					"i ∈ X",
					"W ∈ C.objects",
				},
				Conclusion: "injective_on(P(i, W), λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x))) ∧ " +
					"image(λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x)), P(i, W)) = " +
					"P''(β'(β(i)), functor_compose(C, Θ', Θ).obj(W))",
			},
			Derive(func(c *Argument) {
				i, W := c.FixAs[I]("i"), c.FixAs[A]("W")
				in := c.Conjuncts(
					c.Assume(),
					"i is an index of X",
					"W is an object of C")
				j, V := c.TermAs[I]("β(i)"), c.TermAs[A]("Θ.obj(W)")
				mid := c.Have(
					"β(i) is an index of X' and the image of W an object of C'",
					"β(i) ∈ X' ∧ Θ.obj(W) ∈ C'.objects",
					By(in[0], in[1], point.At(i), category.FunctorObjectImage.Read(functor).AsFact().At(W)))
				firstFibre := c.Have(
					"the first component is a bijection",
					"injective_on(P(i, W), μ(i, W)) ∧ image(μ(i, W), P(i, W)) = P'(β(i), Θ.obj(W))",
					By(in[0], in[1], fLifts.At(i, W)))
				secondFibre := c.Have(
					"the second component is a bijection",
					"injective_on(P'(β(i), Θ.obj(W)), μ'(β(i), Θ.obj(W))) ∧ "+
						"image(μ'(β(i), Θ.obj(W)), P'(β(i), Θ.obj(W))) = P''(β'(β(i)), Θ'.obj(Θ.obj(W)))",
					By(mid, gLifts.At(j, V)))
				c.Show(
					"compose the two bijections",
					By(
						Normalized,
						in[1],
						firstFibre,
						secondFibre,
						apply[0].At(W),
						functions.BijectiveOnCompose.At(
							c.TermAs[Set[Z]]("P(i, W)"),
							c.TermAs[Set[Z]]("P'(β(i), Θ.obj(W))"),
							c.TermAs[Set[Z]]("P''(β'(β(i)), Θ'.obj(Θ.obj(W)))"),
							c.TermAs[Fun[Z, Z]]("μ(i, W)"),
							c.TermAs[Fun[Z, Z]]("μ'(β(i), Θ.obj(W))"),
							c.TermAs[Fun[Z, Z]]("λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x))"))))
			}))
		natural := b.Have(
			"the composite components commute with pushing lifts forward",
			Statement{
				Binders: "∀i:I. ∀f:M. ∀x:Z.",
				Hypotheses: []string{
					"i ∈ X",
					"f ∈ C.morphisms",
					"x ∈ P(i, C.source(f))",
				},
				Conclusion: "μ'(β(i), Θ.obj(C.target(f)), μ(i, C.target(f), a(i, f, x))) = " +
					"a''(β'(β(i)), " +
					"    functor_compose(C, Θ', Θ).map(f), " +
					"    μ'(β(i), Θ.obj(C.source(f)), μ(i, C.source(f), x)))",
			},
			Derive(func(c *Argument) {
				i, f, x := c.FixAs[I]("i"), c.FixAs[M]("f"), c.FixAs[Z]("x")
				in := c.Conjuncts(
					c.Assume(),
					"i is an index of X",
					"f is a morphism of C",
					"x is a lift of i to the source of f")
				j := c.TermAs[I]("β(i)")
				g := c.TermAs[M]("Θ.map(f)")
				y := c.TermAs[Z]("μ(i, C.source(f), x)")
				ends := c.Have(
					"Θ carries f to a morphism of C' between the images of its ends",
					"Θ.map(f) ∈ C'.morphisms ∧ "+
						"C'.source(Θ.map(f)) = Θ.obj(C.source(f)) ∧ "+
						"C'.target(Θ.map(f)) = Θ.obj(C.target(f))",
					By(in[1], category.FunctorMapEnds.Read(functor).AsFact().At(f)))
				source := c.Have(
					"the source of f is an object of C",
					"C.source(f) ∈ C.objects",
					By(in[1], category.MorphismEnds.Read(category.FunctorSourceCategory.Read(functor)).AsFact().At(f)))
				lift := c.Have(
					"the component carries x to a lift of β(i) to the source of the image of f",
					"μ(i, C.source(f), x) ∈ P'(β(i), C'.source(Θ.map(f)))",
					By(
						Normalized,
						in[0],
						in[2],
						source,
						ends,
						fLifts.At(i, c.TermAs[A]("C.source(f)")),
						set_image.FunInImage.At(
							c.TermAs[Fun[Z, Z]]("μ(i, C.source(f))"), c.TermAs[Set[Z]]("P(i, C.source(f))"), x)))
				left := c.Have(
					"the first component commutes with pushing x forward along f",
					"μ(i, C.target(f), a(i, f, x)) = a'(β(i), Θ.map(f), μ(i, C.source(f), x))",
					By(in[0], in[1], in[2], fNatural.At(i, f, x)))
				c.Show(
					"the second component commutes with pushing the image forward along the image of f",
					By(in[0], in[1], ends, lift, left, point.At(i), apply[1].At(f), gNatural.At(j, g, y)))
			}))
		b.Show(
			"the composite data are a transport of the points",
			SitePointsTransportDef.Intro(By(indices, fibres, natural)))
	}),
})}
