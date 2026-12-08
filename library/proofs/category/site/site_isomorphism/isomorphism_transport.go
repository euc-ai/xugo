// isomorphism_transport.go — what an isomorphism of sites carries: points.
//
// A point of a site carried along an isomorphism of sites by bijections of
// its lifts natural in the morphisms is a point of the target site; so a
// family of points transported to a second family makes the second a family
// of points, conservative when the first is.

package site_isomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// sitePointAlongIsomorphismCoordinates — along an isomorphism of categories Θ with
// bijections μ(W) of the lifts of a point to each object W onto the lifts
// of a second point to its image, natural in the morphisms: an object or a
// morphism of the target is the image of its preimage, an image lift is a
// lift, every lift to an object of the target is the image of a lift to the
// preimage, and the components commute with pushing forward along the
// preimage of a morphism.
var sitePointAlongIsomorphismCoordinates = sitePointAlongIsomorphismCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "sitePointAlongIsomorphismCoordinates",
	Key:  "prop_d71806e518744d4a",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀P P':(A → set(Z)). " +
			"∀a a':(M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀μ:(A → Z → Z).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"∀W:A. W ∈ C.objects ⇒ injective_on(P(W), μ(W)) ∧ image(μ(W), P(W)) = P'(Θ.obj(W))",
			"∀f:M. ∀x:Z. " +
				"    f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ " +
				"    μ(C.target(f), a(f, x)) = a'(Θ.map(f), μ(C.source(f), x))",
		},
		Conclusion: "(∀V:A. " +
			"    V ∈ C'.objects ⇒ " +
			"    inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V) ∧ " +
			"(∀g:M. " +
			"    g ∈ C'.morphisms ⇒ " +
			"    inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ " +
			"    Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ " +
			"    C.source(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.source(g)) ∧ " +
			"    C.target(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.target(g))) ∧ " +
			"(∀W:A. ∀x:Z. W ∈ C.objects ∧ x ∈ P(W) ⇒ μ(W, x) ∈ P'(Θ.obj(W))) ∧ " +
			"(∀V:A. ∀y:Z. " +
			"    V ∈ C'.objects ∧ y ∈ P'(V) ⇒ " +
			"    ∃x:Z. x ∈ P(inverse_on(C.objects, Θ.obj, V)) ∧ μ(inverse_on(C.objects, Θ.obj, V), x) = y) ∧ " +
			"(∀g:M. ∀x:Z. " +
			"    g ∈ C'.morphisms ∧ x ∈ P(inverse_on(C.objects, Θ.obj, C'.source(g))) ⇒ " +
			"    μ(inverse_on(C.objects, Θ.obj, C'.target(g)), a(inverse_on(C.morphisms, Θ.map, g), x)) = " +
			"    a'(g, μ(inverse_on(C.objects, Θ.obj, C'.source(g)), x)))",
	}, func(
		b *Argument,
		_, _ *Expr[CategoryOps[A, M]],
		_, _ *Arrow[A, Set[Z]],
		_, _ *Arrow2[M, Z, Z],
		_ *Expr[category.FunctorOps[A, M, A, M]],
		_ *Arrow2[A, Z, Z],
		iso, lifts, pushes Fact,
	) {
		back := category.IsomorphismOfCategoriesFunctor.Read(
			category.IsomorphismOfCategoriesInverse.Read(iso))
		objectBack := Read(category.IsomorphismOfCategoriesObjectPreimage, iso)
		objects := b.Have(
			"an object of C' is the image of its preimage",
			Statement{
				Binders: "∀V:A.",
				Hypotheses: []string{
					"V ∈ C'.objects",
				},
				Conclusion: "inverse_on(C.objects, Θ.obj, V) ∈ C.objects ∧ " +
					"Θ.obj(inverse_on(C.objects, Θ.obj, V)) = V",
			},
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				c.Show(
					"the preimage of an object",
					By(c.Assume(), objectBack.At(V)))
			}))
		morphisms := b.Have(
			"a morphism of C' is the image of its preimage, which runs between the preimages of its ends",
			Statement{
				Binders: "∀g:M.",
				Hypotheses: []string{
					"g ∈ C'.morphisms",
				},
				Conclusion: "inverse_on(C.morphisms, Θ.map, g) ∈ C.morphisms ∧ " +
					"Θ.map(inverse_on(C.morphisms, Θ.map, g)) = g ∧ " +
					"C.source(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.source(g)) ∧ " +
					"C.target(inverse_on(C.morphisms, Θ.map, g)) = inverse_on(C.objects, Θ.obj, C'.target(g))",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[M]("g")
				in := c.Assume()
				c.Show(
					"the inverse functor carries g to its preimage",
					By(
						in,
						GroupPremises(in, category.FunctorMapEnds.Read(back).AsFact().At(g)),
						Read(category.IsomorphismOfCategoriesMorphismPreimage, iso).At(g)))
			}))
		b.Show(
			"the coordinates of the transport",
			SplitConjAll(
				Case(
					"an object of C' is the image of its preimage",
					By(objects)),
				Case(
					"a morphism of C' is the image of its preimage",
					By(morphisms)),
				Case(
					"an image lift is a lift",
					Derive(func(c *Argument) {
						W := c.FixAs[A]("W")
						c.FixAs[Z]("x")
						in := c.Conjuncts(
							c.Assume(),
							"W is an object of C",
							"x is a lift to W")
						c.Show(
							"μ(W) carries the lifts to W onto the lifts to its image",
							By(
								in[0],
								in[1],
								lifts.At(W),
								set_basic.InImage.At(
									c.TermAs[Fun[Z, Z]]("μ(W)"), c.TermAs[Set[Z]]("P(W)"), c.TermAs[Z]("μ(W, x)"))))
					})),
				Case(
					"a lift to an object of C' is the image of a lift to its preimage",
					Derive(func(c *Argument) {
						V, y := c.FixAs[A]("V"), c.FixAs[Z]("y")
						in := c.Conjuncts(
							c.Assume(),
							"V is an object of C'",
							"y is a lift to V")
						W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
						preimage := c.Have(
							"y is in the image of the lifts to the preimage of V",
							"y ∈ image(μ(inverse_on(C.objects, Θ.obj, V)), P(inverse_on(C.objects, Θ.obj, V)))",
							By(in[0], in[1], objects.At(V), lifts.At(W)))
						c.Show(
							"a member of the image",
							By(
								preimage,
								set_basic.InImage.At(
									c.TermAs[Fun[Z, Z]]("μ(inverse_on(C.objects, Θ.obj, V))"),
									c.TermAs[Set[Z]]("P(inverse_on(C.objects, Θ.obj, V))"),
									y)))
					})),
				Case(
					"the components commute with pushing forward along the preimage of a morphism",
					Derive(func(c *Argument) {
						g, x := c.FixAs[M]("g"), c.FixAs[Z]("x")
						in := c.Conjuncts(
							c.Assume(),
							"g is a morphism of C'",
							"x is a lift to the preimage of its source")
						data := c.Conjuncts(
							GroupPremises(in[0], morphisms.At(g)),
							"the preimage is a morphism of C",
							"its image is g",
							"its source",
							"its target")
						c.Show(
							"naturality at the preimage of g",
							By(
								data[0],
								data[1],
								data[2],
								data[3],
								in[1],
								pushes.At(c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)"), x)))
					}))))
	}),
})}

// sitePointAlongIsomorphismCopresheaf — the lifts of a point carried along an
// isomorphism of categories by bijections natural in the morphisms are a
// copresheaf on the target: each law is read at the preimages of the
// objects and morphisms it names.
var sitePointAlongIsomorphismCopresheaf = sitePointAlongIsomorphismCopresheafThm{family.Add(registry.ProofEntry{
	Name: "sitePointAlongIsomorphismCopresheaf",
	Key:  "prop_49ca979f9f6796f",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀P P':(A → set(Z)). " +
			"∀a a':(M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀μ:(A → Z → Z).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"∀W:A. W ∈ C.objects ⇒ injective_on(P(W), μ(W)) ∧ image(μ(W), P(W)) = P'(Θ.obj(W))",
			"∀f:M. ∀x:Z. " +
				"    f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ " +
				"    μ(C.target(f), a(f, x)) = a'(Θ.map(f), μ(C.source(f), x))",
			"site_copresheaf(C, P, a)",
		},
		Conclusion: "site_copresheaf(C', P', a')",
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		P, P2 *Arrow[A, Set[Z]],
		a, a2 *Arrow2[M, Z, Z],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		μ *Arrow2[A, Z, Z],
		iso, lifts, pushes, copresheaf Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		data := b.Conjuncts(
			GroupPremises(
				iso, lifts, pushes, At(sitePointAlongIsomorphismCoordinates, C, C2, P, P2, a, a2, Θ, μ)),
			"objects of C' are images of their preimages",
			"morphisms of C' are images of their preimages",
			"image lifts are lifts",
			"lifts to C' are images of lifts to the preimages",
			"naturality along preimages")
		source := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"C is a category",
			"a carries lifts to lifts",
			"a of an identity is the identity",
			"a respects composition")
		target := b.Have(
			"C' is a category",
			"category(C')",
			By(category.FunctorTargetCategory.Read(functor)))
		b.Do(Simp(Fwd(site_points.SiteCopresheafDef)), SplitConjAll(
			Case(
				"C' is a category",
				By(target)),
			Case(
				"a' carries lifts to lifts",
				Derive(func(c *Argument) {
					g, x := c.FixAs[M]("g"), c.FixAs[Z]("x")
					guard := c.Conjuncts(
						c.Assume(),
						"g is a morphism of C'",
						"x is a lift to its source")
					ends := c.Conjuncts(
						GroupPremises(guard[0], category.MorphismEnds.Read(target).AsFact().At(g)),
						"its source is an object",
						"its target is an object")
					y, preimage := c.ObtainAs[Z](
						"x is the image of a lift y to the preimage of the source of g",
						"∃y:Z. "+
							"    y ∈ P(inverse_on(C.objects, Θ.obj, C'.source(g))) ∧ "+
							"    μ(inverse_on(C.objects, Θ.obj, C'.source(g)), y) = x",
						By(ends[0], guard[1], data[3].At(c.TermAs[A]("C'.source(g)"), x)))
					arrow := c.Conjuncts(
						GroupPremises(guard[0], data[1].At(g)),
						"the preimage of g is a morphism of C",
						"its image is g",
						"its source",
						"its target")
					f := c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
					pushed := c.Have(
						"y pushed along the preimage is a lift to its target",
						"a(inverse_on(C.morphisms, Θ.map, g), y) ∈ P(C.target(inverse_on(C.morphisms, Θ.map, g)))",
						By(preimage, arrow[0], arrow[2], source[1].At(f, y)))
					end := c.Have(
						"the target of the preimage is the preimage of the target of g, whose image is that target",
						"C.target(inverse_on(C.morphisms, Θ.map, g)) ∈ C.objects ∧ "+
							"Θ.obj(C.target(inverse_on(C.morphisms, Θ.map, g))) = C'.target(g)",
						By(ends[1], arrow[3], data[0].At(c.TermAs[A]("C'.target(g)"))))
					c.Show(
						"the image of the push-forward of y is the push-forward of x",
						By(
							guard[0],
							preimage,
							pushed,
							end,
							arrow[3],
							data[4].At(g, y),
							data[2].At(
								c.TermAs[A]("C.target(inverse_on(C.morphisms, Θ.map, g))"),
								c.TermAs[Z]("a(inverse_on(C.morphisms, Θ.map, g), y)"))))
				})),
			Case(
				"a' of an identity is the identity",
				Derive(func(c *Argument) {
					V, x := c.FixAs[A]("V"), c.FixAs[Z]("x")
					guard := c.Conjuncts(
						c.Assume(),
						"V is an object of C'",
						"x is a lift to V")
					y, preimage := c.ObtainAs[Z](
						"x is the image of a lift y to the preimage of V",
						"∃y:Z. y ∈ P(inverse_on(C.objects, Θ.obj, V)) ∧ μ(inverse_on(C.objects, Θ.obj, V), y) = x",
						By(guard[0], guard[1], data[3].At(V, x)))
					W := c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
					origin := c.Conjuncts(
						GroupPremises(guard[0], data[0].At(V)),
						"the preimage of V is an object of C",
						"its image is V")
					identity := c.TermAs[M]("C.identity(inverse_on(C.objects, Θ.obj, V))")
					id := c.Have(
						"the identity of the preimage is a morphism from it to itself, carried to the identity of V",
						"C.identity(inverse_on(C.objects, Θ.obj, V)) ∈ C.morphisms ∧ "+
							"C.source(C.identity(inverse_on(C.objects, Θ.obj, V))) = inverse_on(C.objects, Θ.obj, V) ∧ "+
							"C.target(C.identity(inverse_on(C.objects, Θ.obj, V))) = inverse_on(C.objects, Θ.obj, V) ∧ "+
							"Θ.map(C.identity(inverse_on(C.objects, Θ.obj, V))) = C'.identity(V)",
						By(
							origin[0],
							origin[1],
							category.IdentityMorphism.Read(source[0]).AsFact().At(W),
							category.FunctorPreservesIdentity.Read(functor).AsFact().At(W)))
					c.Show(
						"naturality at the identity",
						By(id, origin[0], preimage, source[2].At(W, y), pushes.At(identity, y)))
				})),
			Case(
				"a' respects composition",
				Derive(func(c *Argument) {
					f, g, x := c.FixAs[M]("f"), c.FixAs[M]("g"), c.FixAs[Z]("x")
					guard := c.Conjuncts(
						c.Assume(),
						"f is a morphism of C'",
						"g is a morphism of C'",
						"f and g compose",
						"x is a lift to the source of f")
					start := c.Have(
						"the source of f is an object of C'",
						"C'.source(f) ∈ C'.objects",
						By(guard[0], category.MorphismEnds.Read(target).AsFact().At(f)))
					y, preimage := c.ObtainAs[Z](
						"x is the image of a lift y to the preimage of the source of f",
						"∃y:Z. "+
							"    y ∈ P(inverse_on(C.objects, Θ.obj, C'.source(f))) ∧ "+
							"    μ(inverse_on(C.objects, Θ.obj, C'.source(f)), y) = x",
						By(start, guard[3], data[3].At(c.TermAs[A]("C'.source(f)"), x)))
					f0, g0 :=
						c.TermAs[M]("inverse_on(C.morphisms, Θ.map, f)"), c.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
					fs := c.Conjuncts(
						GroupPremises(guard[0], data[1].At(f)),
						"the preimage of f is a morphism",
						"its image is f",
						"its source",
						"its target")
					gs := c.Conjuncts(
						GroupPremises(guard[1], data[1].At(g)),
						"the preimage of g is a morphism",
						"its image is g",
						"its source",
						"its target")
					match := c.Have(
						"the preimages compose",
						"C.target(inverse_on(C.morphisms, Θ.map, f)) = C.source(inverse_on(C.morphisms, Θ.map, g))",
						By(guard[2], fs[3], gs[2]))
					old := c.Have(
						"y is a lift to the source of the preimage of f",
						"y ∈ P(C.source(inverse_on(C.morphisms, Θ.map, f)))",
						By(preimage, fs[2]))
					composite := c.Conjuncts(
						GroupPremises(fs[0], gs[0], match, category.CompositeMorphism.Read(source[0]).AsFact().At(f0, g0)),
						"the composite is a morphism",
						"its source",
						"its target")
					mapped := c.Have(
						"Θ carries the composite of the preimages to the composite",
						"Θ.map(C.compose(inverse_on(C.morphisms, Θ.map, g), inverse_on(C.morphisms, Θ.map, f))) = "+
							"C'.compose(g, f)",
						By(
							fs[0],
							gs[0],
							match,
							fs[1],
							gs[1],
							category.FunctorPreservesComposite.Read(functor).AsFact().At(f0, g0)))
					first := c.Have(
						"y pushed along the preimage of f is a lift to the source of the preimage of g",
						"a(inverse_on(C.morphisms, Θ.map, f), y) ∈ P(C.source(inverse_on(C.morphisms, Θ.map, g)))",
						By(fs[0], old, match, source[1].At(f0, y)))
					comp := c.TermAs[M](
						"C.compose(inverse_on(C.morphisms, Θ.map, g), inverse_on(C.morphisms, Θ.map, f))")
					left := c.Have(
						"a' along the composite carries x to the image of y pushed along the composite of the preimages",
						"a'(C'.compose(g, f), x) = "+
							"μ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
							"    a(C.compose(inverse_on(C.morphisms, Θ.map, g), inverse_on(C.morphisms, Θ.map, f)), y))",
						By(composite[0], composite[1], composite[2], old, preimage, fs[2], mapped, pushes.At(comp, y)))
					right := c.Have(
						"a' along f then g carries x to the image of y pushed along the preimages one after the other",
						"a'(g, a'(f, x)) = "+
							"μ(C.target(inverse_on(C.morphisms, Θ.map, g)), "+
							"    a(inverse_on(C.morphisms, Θ.map, g), a(inverse_on(C.morphisms, Θ.map, f), y)))",
						By(
							fs[0],
							gs[0],
							fs[1],
							gs[1],
							fs[2],
							match,
							old,
							first,
							preimage,
							pushes.At(f0, y),
							pushes.At(g0, c.TermAs[Z]("a(inverse_on(C.morphisms, Θ.map, f), y)"))))
					c.Show(
						"the composition law of a identifies the two",
						By(fs[0], gs[0], match, old, left, right, source[3].At(f0, g0, y)))
				}))))
	}),
})}

// sitePointAlongIsomorphismEqualization — the lifts of a point carried along an
// isomorphism of categories keep the equalization law of a filtering
// copresheaf: two morphisms f, g of the target pushing a lift y to one lift
// are equalized on a refinement of y, the image of a refinement equalizing
// their preimages.
var sitePointAlongIsomorphismEqualization = sitePointAlongIsomorphismEqualizationThm{family.Add(registry.ProofEntry{
	Name: "sitePointAlongIsomorphismEqualization",
	Key:  "prop_32944c2bd11fb28d",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀P P':(A → set(Z)). " +
			"∀a a':(M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀μ:(A → Z → Z). " +
			"∀f g:M. " +
			"∀y:Z.",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"∀W:A. W ∈ C.objects ⇒ injective_on(P(W), μ(W)) ∧ image(μ(W), P(W)) = P'(Θ.obj(W))",
			"∀d:M. ∀x:Z. " +
				"    d ∈ C.morphisms ∧ x ∈ P(C.source(d)) ⇒ " +
				"    μ(C.target(d), a(d, x)) = a'(Θ.map(d), μ(C.source(d), x))",
			"site_copresheaf(C, P, a)",
			"∀d e:M. ∀x:Z. " +
				"    d ∈ C.morphisms ∧ " +
				"    e ∈ C.morphisms ∧ " +
				"    C.source(d) = C.source(e) ∧ " +
				"    C.target(d) = C.target(e) ∧ " +
				"    x ∈ P(C.source(d)) ∧ " +
				"    a(d, x) = a(e, x) ⇒ " +
				"    ∃h:M. ∃z:Z. " +
				"        h ∈ C.morphisms ∧ " +
				"        C.target(h) = C.source(d) ∧ " +
				"        z ∈ P(C.source(h)) ∧ " +
				"        a(h, z) = x ∧ " +
				"        C.compose(d, h) = C.compose(e, h)",
			"f ∈ C'.morphisms",
			"g ∈ C'.morphisms",
			"C'.source(f) = C'.source(g)",
			"C'.target(f) = C'.target(g)",
			"y ∈ P'(C'.source(f))",
			"a'(f, y) = a'(g, y)",
		},
		Conclusion: "∃h:M. ∃z:Z. " +
			"    h ∈ C'.morphisms ∧ " +
			"    C'.target(h) = C'.source(f) ∧ " +
			"    z ∈ P'(C'.source(h)) ∧ " +
			"    a'(h, z) = y ∧ " +
			"    C'.compose(f, h) = C'.compose(g, h)",
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		P, P2 *Arrow[A, Set[Z]],
		a, a2 *Arrow2[M, Z, Z],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		μ *Arrow2[A, Z, Z],
		f, g *Expr[M],
		y *Expr[Z],
		iso, lifts, pushes, copresheaf, equalizes Fact,
		fArrow, gArrow, sources, targets, lift, agree Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		data := b.Conjuncts(
			GroupPremises(
				iso, lifts, pushes, At(sitePointAlongIsomorphismCoordinates, C, C2, P, P2, a, a2, Θ, μ)),
			"objects of C' are images of their preimages",
			"morphisms of C' are images of their preimages",
			"image lifts are lifts",
			"lifts to C' are images of lifts to the preimages",
			"naturality along preimages")
		source := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"C is a category",
			"a carries lifts to lifts",
			"a of an identity is the identity",
			"a respects composition")
		target := category.FunctorTargetCategory.Read(functor).AsFact()
		f0, g0 :=
			b.TermAs[M]("inverse_on(C.morphisms, Θ.map, f)"), b.TermAs[M]("inverse_on(C.morphisms, Θ.map, g)")
		fData := b.Conjuncts(
			GroupPremises(fArrow, data[1].At(f)),
			"the preimage of f is a morphism",
			"its image is f",
			"its source",
			"its target")
		gData := b.Conjuncts(
			GroupPremises(gArrow, data[1].At(g)),
			"the preimage of g is a morphism",
			"its image is g",
			"its source",
			"its target")
		start := b.Have(
			"the source of f is an object of C'",
			"C'.source(f) ∈ C'.objects",
			By(fArrow, category.MorphismEnds.Read(target).AsFact().At(f)))
		end := b.Have(
			"the target of f is an object of C'",
			"C'.target(f) ∈ C'.objects",
			By(fArrow, category.MorphismEnds.Read(target).AsFact().At(f)))
		x, preimage := b.ObtainAs[Z](
			"y is the image of a lift x to the preimage of the source of f",
			"∃x:Z. "+
				"    x ∈ P(inverse_on(C.objects, Θ.obj, C'.source(f))) ∧ "+
				"    μ(inverse_on(C.objects, Θ.obj, C'.source(f)), x) = y",
			By(start, lift, data[3].At(b.TermAs[A]("C'.source(f)"), y)))
		common := b.Have(
			"the preimages of f and g have one source and one target",
			"C.source(inverse_on(C.morphisms, Θ.map, f)) = C.source(inverse_on(C.morphisms, Θ.map, g)) ∧ "+
				"C.target(inverse_on(C.morphisms, Θ.map, f)) = C.target(inverse_on(C.morphisms, Θ.map, g))",
			By(sources, targets, fData[2], gData[2], fData[3], gData[3]))
		xIn := b.Have(
			"x is a lift to the source of the preimage of f",
			"x ∈ P(C.source(inverse_on(C.morphisms, Θ.map, f)))",
			By(preimage, fData[2]))
		fPushed := b.Have(
			"x pushed along the preimage of f is a lift to the preimage of the target of f",
			"a(inverse_on(C.morphisms, Θ.map, f), x) ∈ P(inverse_on(C.objects, Θ.obj, C'.target(f)))",
			By(fData[0], fData[3], xIn, source[1].At(f0, x)))
		gPushed := b.Have(
			"x pushed along the preimage of g is a lift to the same object",
			"a(inverse_on(C.morphisms, Θ.map, g), x) ∈ P(inverse_on(C.objects, Θ.obj, C'.target(f)))",
			By(gData[0], fData[3], xIn, common, source[1].At(g0, x)))
		W := b.TermAs[A]("inverse_on(C.objects, Θ.obj, C'.target(f))")
		one := b.Have(
			"the component at the preimage of the target of f is one-to-one",
			"injective_on(P(inverse_on(C.objects, Θ.obj, C'.target(f))), "+
				"    μ(inverse_on(C.objects, Θ.obj, C'.target(f))))",
			By(end, data[0].At(b.TermAs[A]("C'.target(f)")), lifts.At(W)))
		images := b.Have(
			"the two push-forwards of x have one image",
			"μ(inverse_on(C.objects, Θ.obj, C'.target(f)), a(inverse_on(C.morphisms, Θ.map, f), x)) = "+
				"μ(inverse_on(C.objects, Θ.obj, C'.target(f)), a(inverse_on(C.morphisms, Θ.map, g), x))",
			By(preimage, fArrow, gArrow, sources, targets, agree, data[4].At(f, x), data[4].At(g, x)))
		equal := b.Have(
			"so the two push-forwards of x are equal",
			"a(inverse_on(C.morphisms, Θ.map, f), x) = a(inverse_on(C.morphisms, Θ.map, g), x)",
			By(
				one,
				fPushed,
				gPushed,
				images,
				functions.InjectiveOnDef.At(
					b.TermAs[Set[Z]]("P(inverse_on(C.objects, Θ.obj, C'.target(f)))"),
					b.TermAs[Fun[Z, Z]]("μ(inverse_on(C.objects, Θ.obj, C'.target(f)))"))))
		w, z, found := b.Obtain2As[M, Z](
			"a refinement w of x equalizing the preimages of f and g",
			"∃w:M. ∃z:Z. "+
				"    w ∈ C.morphisms ∧ "+
				"    C.target(w) = C.source(inverse_on(C.morphisms, Θ.map, f)) ∧ "+
				"    z ∈ P(C.source(w)) ∧ "+
				"    a(w, z) = x ∧ "+
				"    C.compose(inverse_on(C.morphisms, Θ.map, f), w) = "+
				"    C.compose(inverse_on(C.morphisms, Θ.map, g), w)",
			By(fData[0], gData[0], common, xIn, equal, equalizes.At(f0, g0, x)))
		parts := b.Conjuncts(
			found,
			"w is a morphism of C",
			"its target",
			"z is a lift to its source",
			"w pushes z to x",
			"w equalizes the preimages")
		imageEnds := b.Conjuncts(
			GroupPremises(parts[0], category.FunctorMapEnds.Read(functor).AsFact().At(w)),
			"the image of w is a morphism of C'",
			"its source",
			"its target")
		wSource := b.Have(
			"the source of w is an object of C",
			"C.source(w) ∈ C.objects",
			By(parts[0], category.MorphismEnds.Read(source[0]).AsFact().At(w)))
		imageLift := b.Have(
			"the image of z is a lift to the source of the image of w",
			"μ(C.source(w), z) ∈ P'(C'.source(Θ.map(w)))",
			By(Normalized, wSource, parts[2], imageEnds[1], data[2].At(b.TermAs[A]("C.source(w)"), z)))
		push := b.Have(
			"the image of w pushes the image of z to y",
			"a'(Θ.map(w), μ(C.source(w), z)) = y",
			By(Normalized, parts[0], parts[1], parts[2], parts[3], fData[2], preimage, pushes.At(w, z)))
		imageEnd := b.Have(
			"the image of w ends at the source of f",
			"C'.target(Θ.map(w)) = C'.source(f)",
			By(imageEnds[2], parts[1], fData[2], start, data[0].At(b.TermAs[A]("C'.source(f)"))))
		compositeF := b.Have(
			"Θ carries the composite with the preimage of f to the composite with f",
			"Θ.map(C.compose(inverse_on(C.morphisms, Θ.map, f), w)) = C'.compose(f, Θ.map(w))",
			By(
				parts[0],
				parts[1],
				fData[0],
				fData[1],
				category.FunctorPreservesComposite.Read(functor).AsFact().At(w, f0)))
		compositeG := b.Have(
			"Θ carries the composite with the preimage of g to the composite with g",
			"Θ.map(C.compose(inverse_on(C.morphisms, Θ.map, g), w)) = C'.compose(g, Θ.map(w))",
			By(
				parts[0],
				parts[1],
				gData[0],
				gData[1],
				common,
				category.FunctorPreservesComposite.Read(functor).AsFact().At(w, g0)))
		equalized := b.Have(
			"the image of w equalizes f and g",
			"C'.compose(f, Θ.map(w)) = C'.compose(g, Θ.map(w))",
			By(parts[4], compositeF, compositeG))
		b.Take(b.TermAs[M]("Θ.map(w)"))
		b.Take(b.TermAs[Z]("μ(C.source(w), z)"))
		b.Show(
			"the image of w and the image of z",
			By(imageEnds[0], imageEnd, imageLift, push, equalized))
	}),
})}

// SitePointAlongIsomorphism — a point of a site carried along an isomorphism of sites
// by bijections of its lifts natural in the morphisms is a point of the
// target site: its lifts form a filtering copresheaf, and every lift is
// reached from each covering family, each law read at the preimages of the
// objects, morphisms and lifts it names.
var SitePointAlongIsomorphism = sitePointAlongIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SitePointAlongIsomorphism",
	Key:  "prop_360b2a1d09b4e3f9",
	Build: family.Theorem(Statement{
		Binders: "∀C C':category_ops(A, M). " +
			"∀P P':(A → set(Z)). " +
			"∀a a':(M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀μ:(A → Z → Z). " +
			"∀J J':(A → set(set(M))).",
		Hypotheses: []string{
			"isomorphism_of_categories(C, C', Θ)",
			"∀W:A. W ∈ C.objects ⇒ injective_on(P(W), μ(W)) ∧ image(μ(W), P(W)) = P'(Θ.obj(W))",
			"∀f:M. ∀x:Z. " +
				"    f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ " +
				"    μ(C.target(f), a(f, x)) = a'(Θ.map(f), μ(C.source(f), x))",
			"coverage(C, J)",
			"∀W:A. W ∈ C.objects ⇒ J'(Θ.obj(W)) = {image(Θ.map, S):set(M) | S:set(M) | S ∈ J(W)}",
			"site_point(C, J, P, a)",
		},
		Conclusion: "site_point(C', J', P', a')",
	}, func(
		b *Argument,
		C, C2 *Expr[CategoryOps[A, M]],
		P, P2 *Arrow[A, Set[Z]],
		a, a2 *Arrow2[M, Z, Z],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		μ *Arrow2[A, Z, Z],
		J, J2 *Arrow2[A, Set[M], Bool],
		iso, lifts, pushes, coverage, covers, point Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		data := b.Conjuncts(
			GroupPremises(
				iso, lifts, pushes, At(sitePointAlongIsomorphismCoordinates, C, C2, P, P2, a, a2, Θ, μ)),
			"objects of C' are images of their preimages",
			"morphisms of C' are images of their preimages",
			"image lifts are lifts",
			"lifts to C' are images of lifts to the preimages",
			"naturality along preimages")
		filtering := site_points.SitePointFiltering.Read(point)
		copresheaf := site_points.FilteringFunctor.Read(filtering).AsFact()
		nonempty := site_points.FilteringNonempty.Read(filtering).AsFact()
		spans := site_points.FilteringSpan.Read(filtering).AsFact()
		equalizes := b.Simplified(
			site_points.FilteringEqualize.Read(filtering),
			Fwd(site_points.SitePointArrowDef))
		reaches := site_points.SitePointCovers.Read(point).AsFact()
		laws := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"covering families are of morphisms into the object",
			"identities cover",
			"covers pull back",
			"covers compose")
		b.Do(Simp(
			Fwd(site_points.SitePointDef),
			Fwd(site_points.FilteringCopresheaf),
			Fwd(site_points.SitePointArrowDef)), SplitConjAll(
			Case(
				"the carried lifts form a copresheaf",
				By(
					iso,
					lifts,
					pushes,
					copresheaf,
					At(sitePointAlongIsomorphismCopresheaf, C, C2, P, P2, a, a2, Θ, μ))),
			Case(
				"some object of C' has a lift",
				Derive(func(c *Argument) {
					W, x, lift := c.Unpack2As[A, Z](nonempty, "W", "x")
					parts := c.Conjuncts(
						lift,
						"W is an object of C",
						"x is a lift to W")
					c.Take(c.TermAs[A]("Θ.obj(W)"))
					c.Take(c.TermAs[Z]("μ(W, x)"))
					c.Show(
						"the image of x is a lift to the image of W",
						By(parts[0], parts[1], category.FunctorObjectImage.Read(functor).AsFact().At(W), data[2].At(W, x)))
				})),
			Case(
				"two lifts have a pointed common refinement",
				Derive(func(c *Argument) {
					U, V, x, y := c.FixAs[A]("U"), c.FixAs[A]("V"), c.FixAs[Z]("x"), c.FixAs[Z]("y")
					guard := c.Conjuncts(
						c.Assume(),
						"U is an object of C'",
						"V is an object of C'",
						"x is a lift to U",
						"y is a lift to V")
					U0, V0 :=
						c.TermAs[A]("inverse_on(C.objects, Θ.obj, U)"), c.TermAs[A]("inverse_on(C.objects, Θ.obj, V)")
					s, sLift := c.ObtainAs[Z](
						"x is the image of a lift s to the preimage of U",
						"∃s:Z. s ∈ P(inverse_on(C.objects, Θ.obj, U)) ∧ μ(inverse_on(C.objects, Θ.obj, U), s) = x",
						By(guard[0], guard[2], data[3].At(U, x)))
					t, tLift := c.ObtainAs[Z](
						"y is the image of a lift t to the preimage of V",
						"∃t:Z. t ∈ P(inverse_on(C.objects, Θ.obj, V)) ∧ μ(inverse_on(C.objects, Θ.obj, V), t) = y",
						By(guard[1], guard[3], data[3].At(V, y)))
					us := c.Conjuncts(
						GroupPremises(guard[0], data[0].At(U)),
						"the preimage of U is an object of C",
						"its image is U")
					vs := c.Conjuncts(
						GroupPremises(guard[1], data[0].At(V)),
						"the preimage of V is an object of C",
						"its image is V")
					g, h, z, span := c.Obtain3As[M, M, Z](
						"a pointed common refinement of s and t",
						"∃g h:M. ∃z:Z. "+
							"    site_point_span(C, "+
							"        P, "+
							"        a, "+
							"        inverse_on(C.objects, Θ.obj, U), "+
							"        s, "+
							"        inverse_on(C.objects, Θ.obj, V), "+
							"        t, "+
							"        g, "+
							"        h, "+
							"        z)",
						By(us[0], vs[0], sLift, tLift, spans.At(U0, V0, s, t)))
					parts := c.Conjuncts(
						c.Unfolded(span, site_points.SitePointSpanDef),
						"g is a morphism",
						"h is a morphism",
						"g and h start together",
						"g ends at the preimage of U",
						"h ends at the preimage of V",
						"z is a lift to their source",
						"g pushes z to s",
						"h pushes z to t")
					gImage := c.Conjuncts(
						GroupPremises(parts[0], category.FunctorMapEnds.Read(functor).AsFact().At(g)),
						"the image of g is a morphism of C'",
						"its source",
						"its target")
					hImage := c.Conjuncts(
						GroupPremises(parts[1], category.FunctorMapEnds.Read(functor).AsFact().At(h)),
						"the image of h is a morphism of C'",
						"its source",
						"its target")
					start := c.Have(
						"the common source is an object of C",
						"C.source(g) ∈ C.objects",
						By(parts[0], category.MorphismEnds.Read(laws[0]).AsFact().At(g)))
					together := c.Have(
						"the images of g and h start together",
						"C'.source(Θ.map(g)) = C'.source(Θ.map(h))",
						By(gImage[1], hImage[1], parts[2]))
					gEnd := c.Have(
						"the image of g ends at U",
						"C'.target(Θ.map(g)) = U",
						By(Normalized, gImage[2], parts[3], us[1]))
					hEnd := c.Have(
						"the image of h ends at V",
						"C'.target(Θ.map(h)) = V",
						By(Normalized, hImage[2], parts[4], vs[1]))
					lift := c.Have(
						"the image of z is a lift to the common source of the images",
						"μ(C.source(g), z) ∈ P'(C'.source(Θ.map(g)))",
						By(Normalized, start, gImage[1], parts[5], data[2].At(c.TermAs[A]("C.source(g)"), z)))
					gPush := c.Have(
						"the image of g pushes it to x",
						"a'(Θ.map(g), μ(C.source(g), z)) = x",
						By(Normalized, parts[0], parts[3], parts[5], parts[6], sLift, pushes.At(g, z)))
					hPush := c.Have(
						"the image of h pushes it to y",
						"a'(Θ.map(h), μ(C.source(g), z)) = y",
						By(parts[1], parts[2], parts[4], parts[5], parts[7], tLift, pushes.At(h, z)))
					c.Take(c.TermAs[M]("Θ.map(g)"))
					c.Take(c.TermAs[M]("Θ.map(h)"))
					c.Take(c.TermAs[Z]("μ(C.source(g), z)"))
					c.Show(
						"the images of g, h and z are a pointed common refinement",
						Simp(Fwd(site_points.SitePointSpanDef)),
						By(gImage[0], hImage[0], together, gEnd, hEnd, lift, gPush, hPush))
				})),
			Case(
				"two morphisms agreeing at a lift are equalized on a refinement of it",
				By(
					iso,
					lifts,
					pushes,
					copresheaf,
					equalizes,
					At(sitePointAlongIsomorphismEqualization, C, C2, P, P2, a, a2, Θ, μ))),
			Case(
				"every covering family of C' reaches every lift",
				Derive(func(c *Argument) {
					U := c.FixAs[A]("U")
					c.FixAs[Set[M]]("S")
					x := c.FixAs[Z]("x")
					guard := c.Conjuncts(
						c.Assume(),
						"U is an object of C'",
						"S is a covering family of U",
						"x is a lift to U")
					U0 := c.TermAs[A]("inverse_on(C.objects, Θ.obj, U)")
					back := c.Conjuncts(
						GroupPremises(guard[0], data[0].At(U)),
						"the preimage of U is an object of C",
						"its image is U")
					imageCovers := c.Have(
						"the covering families of U are the images of those of its preimage",
						"J'(U) = {image(Θ.map, T):set(M) | T:set(M) | T ∈ J(inverse_on(C.objects, Θ.obj, U))}",
						By(back[0], back[1], covers.At(U0)))
					T, cover := c.ObtainAs[Set[M]](
						"S is the image of a covering family T of the preimage of U",
						"∃T:set(M). T ∈ J(inverse_on(C.objects, Θ.obj, U)) ∧ S = image(Θ.map, T)",
						BySets(c.Simplified(guard[1], Fwd(imageCovers))))
					tCover := c.Conjuncts(
						cover,
						"T covers the preimage",
						"S is its image")
					s, sLift := c.ObtainAs[Z](
						"x is the image of a lift s to the preimage of U",
						"∃s:Z. s ∈ P(inverse_on(C.objects, Θ.obj, U)) ∧ μ(inverse_on(C.objects, Θ.obj, U), s) = x",
						By(guard[0], guard[2], data[3].At(U, x)))
					f, z, hit := c.Obtain2As[M, Z](
						"T reaches s through a member f",
						"∃f:M. ∃z:Z. f ∈ T ∧ z ∈ P(C.source(f)) ∧ a(f, z) = s",
						By(back[0], tCover[0], sLift, reaches.At(U0, T, s)))
					parts := c.Conjuncts(
						hit,
						"f is in T",
						"z is a lift to its source",
						"f pushes z to s")
					arrow := c.Have(
						"f is a morphism of C into the preimage of U",
						"f ∈ C.morphisms ∧ C.target(f) = inverse_on(C.objects, Θ.obj, U)",
						By(back[0], tCover[0], parts[0], laws[1].At(U0, T, f)))
					ends := c.Conjuncts(
						GroupPremises(arrow, category.MorphismEnds.Read(laws[0]).AsFact().At(f)),
						"its source is an object",
						"its target is an object")
					image := c.Conjuncts(
						GroupPremises(arrow, category.FunctorMapEnds.Read(functor).AsFact().At(f)),
						"the image of f is a morphism of C'",
						"its source",
						"its target")
					member := c.Have(
						"the image of f is in S",
						"Θ.map(f) ∈ S",
						By(
							tCover[1],
							parts[0],
							set_basic.InImage.At(c.TermAs[Fun[M, M]]("Θ.map"), T, c.TermAs[M]("Θ.map(f)"))))
					lift := c.Have(
						"the image of z is a lift to the source of the image of f",
						"μ(C.source(f), z) ∈ P'(C'.source(Θ.map(f)))",
						By(Normalized, ends[0], parts[1], image[1], data[2].At(c.TermAs[A]("C.source(f)"), z)))
					push := c.Have(
						"the image of f pushes it to x",
						"a'(Θ.map(f), μ(C.source(f), z)) = x",
						By(Normalized, arrow, parts[1], parts[2], sLift, pushes.At(f, z)))
					c.Take(c.TermAs[M]("Θ.map(f)"))
					c.Take(c.TermAs[Z]("μ(C.source(f), z)"))
					c.Show(
						"the image of f and the image of z",
						By(member, lift, push))
				}))))
	}),
})}

// SitePointsTransportPoints — along an isomorphism of sites, a family of
// points transported to a second family makes each index of the second a
// point of the target site: the point β(i) is the point i carried along the
// components μ(i, W).
var SitePointsTransportPoints = sitePointsTransportPointsThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportPoints",
	Key:  "prop_e8809112011d3e61",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀j:I.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"isomorphism_of_sites(C, J, C', J', Θ)",
			"«pointTransport»",
			"j ∈ X'",
		},
		Conclusion: "site_point(C', J', P'(j), a'(j))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		j *Expr[I],
		coverage, points, sites, transport, index Fact,
	) {
		iso := IsomorphismOfSitesCategories.Read(sites)
		covers := IsomorphismOfSitesCovers.Read(sites)
		onto := Read(SitePointsTransportIndicesOnto, transport)
		lifts := Read(SitePointsTransportLifts, transport)
		pushes := Read(SitePointsTransportNatural, transport)
		i, preimage := b.ObtainAs[I](
			"j is β(i) for an index i of X",
			"∃i:I. j = β(i) ∧ i ∈ X",
			By(index, onto, set_basic.InImage.At(β, X, j)))
		parts := b.Conjuncts(
			preimage,
			"j is the image of i",
			"i is an index of X")
		point := b.Have(
			"i names a point of C",
			"site_point(C, J, P(i), a(i))",
			By(parts[1], points.At(i)))
		bijections := b.Have(
			"the components at i are bijections of the lifts of i onto those of β(i)",
			Statement{
				Binders: "∀W:A.",
				Hypotheses: []string{
					"W ∈ C.objects",
				},
				Conclusion: "injective_on(P(i, W), μ(i, W)) ∧ image(μ(i, W), P(i, W)) = P'(β(i), Θ.obj(W))",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"the component at i and W",
					By(parts[1], c.Assume(), lifts.At(i, W)))
			}))
		natural := b.Have(
			"the components at i commute with pushing lifts forward",
			Statement{
				Binders: "∀f:M. ∀x:Z.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"x ∈ P(i, C.source(f))",
				},
				Conclusion: "μ(i, C.target(f), a(i, f, x)) = a'(β(i), Θ.map(f), μ(i, C.source(f), x))",
			},
			Derive(func(c *Argument) {
				f, x := c.FixAs[M]("f"), c.FixAs[Z]("x")
				c.Show(
					"naturality at i",
					By(parts[1], c.Assume(), pushes.At(i, f, x)))
			}))
		image := b.Have(
			"so β(i) names a point of C'",
			"site_point(C', J', P'(β(i)), a'(β(i)))",
			By(
				iso,
				bijections,
				natural,
				coverage,
				covers,
				point,
				At(
					SitePointAlongIsomorphism,
					C,
					C2,
					b.Term("P(i)"),
					b.Term("P'(β(i))"),
					b.Term("a(i)"),
					b.Term("a'(β(i))"),
					Θ,
					b.Term("μ(i)"),
					J,
					J2)))
		b.Show(
			"and β(i) is j",
			By(Normalized, parts[0], image))
	}),
})}

// sitePointsTransportCoverDetection — along an isomorphism of sites carrying a
// conservative family of points to a second family, a family S of morphisms
// into an object V of the target that every point of the second family
// lifts through is refined by a covering family of V: the morphisms whose
// images are in S are lifted through by every point of the first family,
// so a covering family of the preimage of V refines them, and its image
// refines S.
var sitePointsTransportCoverDetection = sitePointsTransportCoverDetectionThm{family.Add(registry.ProofEntry{
	Name: "sitePointsTransportCoverDetection",
	Key:  "prop_e8d294b383c2e581",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀V:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"isomorphism_of_sites(C, J, C', J', Θ)",
			"«pointTransport»",
			"V ∈ C'.objects",
			"∀f:M. f ∈ S ⇒ f ∈ C'.morphisms ∧ C'.target(f) = V",
			"∀i:I. ∀x:Z. i ∈ X' ∧ x ∈ P'(i, V) ⇒ ∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P'(i, C'.source(f)) ∧ a'(i, f, y) = x",
		},
		Conclusion: "∃T:set(M). T ∈ J'(V) ∧ «refines»(C', S, T)",
		Abbrev: Abbrev{
			{Name: "refines", Text: "λD:category_ops(A, M). λS:set(M). λT:set(M). ∀h:M. " +
				"    h ∈ T ⇒ " +
				"    ∃f k:M. " +
				"        f ∈ S ∧ " +
				"        k ∈ D.morphisms ∧ " +
				"        D.source(k) = D.source(h) ∧ " +
				"        D.target(k) = D.source(f) ∧ " +
				"        D.compose(f, k) = h"},
			{Name: "preimages", Text: "{f:M | f ∈ C.morphisms ∧ Θ.map(f) ∈ S}"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_ *Expr[Set[M]],
		coverage, conservative, sites, transport, object, into, reached Fact,
	) {
		iso := IsomorphismOfSitesCategories.Read(sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		objectsOneToOne := category.IsomorphismOfCategoriesObjects.Read(iso)
		objectsOnto := category.IsomorphismOfCategoriesObjectsOnto.Read(iso)
		morphismsOnto := category.IsomorphismOfCategoriesMorphismsOnto.Read(iso)
		covers := IsomorphismOfSitesCovers.Read(sites)
		onto := Read(SitePointsTransportIndicesOnto, transport)
		lifts := Read(SitePointsTransportLifts, transport)
		natural := Read(SitePointsTransportNatural, transport)
		source := b.Conjuncts(
			b.Unfolded(conservative, site_points.ConservativePointsDef),
			"each index is a point",
			"the points detect covering families")
		laws := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"covering families are of morphisms into the object",
			"identities cover",
			"covers pull back",
			"covers compose")
		ends := category.FunctorMapEnds.Read(functor).AsFact()
		sourceEnds := category.MorphismEnds.Read(laws[0]).AsFact()
		composite := category.FunctorPreservesComposite.Read(functor).AsFact()
		U, preimage := b.ObtainAs[A](
			"V is the image of an object U of C",
			"∃U:A. U ∈ C.objects ∧ Θ.obj(U) = V",
			BySets(object, objectsOnto, set_basic.InImage))
		back := b.TermAs[Set[M]]("«preimages»")
		arrows := b.Have(
			"the morphisms whose images are in S are morphisms of C into U",
			"∀f:M. f ∈ «preimages» ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				member := c.Have(
					"f is a morphism of C whose image is in S",
					"f ∈ C.morphisms ∧ Θ.map(f) ∈ S",
					BySets(c.Assume()))
				c.Show(
					"Θ is one-to-one on objects, and the image of f ends at V",
					By(
						Normalized,
						member,
						preimage,
						objectsOneToOne,
						ends.At(f),
						sourceEnds.At(f),
						into.At(c.TermAs[M]("Θ.map(f)")),
						functions.InjectiveOnDef.At(c.TermAs[Set[A]]("C.objects"), c.TermAs[Fun[A, A]]("Θ.obj"))))
			}))
		reach := b.Have(
			"every point of the first family lifts through them",
			Statement{
				Binders: "∀i:I. ∀x:Z.",
				Hypotheses: []string{
					"i ∈ X",
					"x ∈ P(i, U)",
				},
				Conclusion: "∃f:M. ∃y:Z. f ∈ «preimages» ∧ y ∈ P(i, C.source(f)) ∧ a(i, f, y) = x",
			},
			Derive(func(c *Argument) {
				i, x := c.FixAs[I]("i"), c.FixAs[Z]("x")
				in := c.Assume()
				image := c.Have(
					"β(i) is an index of the second family and the image of x a lift of it to V",
					"β(i) ∈ X' ∧ μ(i, U, x) ∈ P'(β(i), V)",
					By(
						Normalized,
						in,
						preimage,
						onto,
						lifts.At(i, U),
						set_image.FunInImage.At(β, X, i),
						set_image.FunInImage.At(c.TermAs[Fun[Z, Z]]("μ(i, U)"), c.TermAs[Set[Z]]("P(i, U)"), x)))
				g, _, through := c.Obtain2As[M, Z](
					"β(i) lifts through a member g of S",
					"∃g:M. ∃z:Z. g ∈ S ∧ z ∈ P'(β(i), C'.source(g)) ∧ a'(β(i), g, z) = μ(i, U, x)",
					By(image, reached.At(c.TermAs[I]("β(i)"), c.TermAs[Z]("μ(i, U, x)"))))
				gArrow := c.Have(
					"g is a morphism of C'",
					"g ∈ C'.morphisms",
					By(through, into.At(g)))
				f, arrow := c.ObtainAs[M](
					"g is the image of a morphism f of C",
					"∃f:M. f ∈ C.morphisms ∧ Θ.map(f) = g",
					BySets(gArrow, morphismsOnto, set_basic.InImage))
				member := c.Have(
					"f is one of the morphisms whose images are in S",
					"f ∈ «preimages»",
					BySets(through, arrow))
				start := c.Have(
					"the source of f is an object of C",
					"C.source(f) ∈ C.objects",
					By(arrow, sourceEnds.At(f)))
				W := c.TermAs[A]("C.source(f)")
				fibre := c.Have(
					"z is the image of a lift of i to the source of f",
					"z ∈ image(μ(i, C.source(f)), P(i, C.source(f)))",
					By(in, start, arrow, through, ends.At(f), lifts.At(i, W)))
				y, lift := c.ObtainAs[Z](
					"a lift y of i to the source of f whose image is z",
					"∃y:Z. y ∈ P(i, C.source(f)) ∧ μ(i, C.source(f), y) = z",
					BySets(fibre, set_basic.InImage))
				end := c.Have(
					"f ends at U",
					"C.target(f) = U",
					By(member, arrows.At(f)))
				images := c.Have(
					"y pushed along f has the image of x",
					"μ(i, U, a(i, f, y)) = μ(i, U, x)",
					By(Normalized, in, arrow, lift, through, end, natural.At(i, f, y)))
				point := c.Have(
					"i names a point of C",
					"site_point(C, J, P(i), a(i))",
					By(in, source[0].At(i)))
				pushes := c.Conjuncts(
					c.Unfolded(
						site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point)).AsFact(),
						site_points.SiteCopresheafDef),
					"C is a category",
					"a(i) carries lifts to lifts",
					"a(i) of an identity is the identity",
					"a(i) respects composition")[1]
				inside := c.Have(
					"y pushed along f is a lift of i to U",
					"a(i, f, y) ∈ P(i, U)",
					By(Normalized, arrow, lift, end, pushes.At(f, y)))
				one := c.Have(
					"the component at U is one-to-one",
					"injective_on(P(i, U), μ(i, U))",
					By(in, preimage, lifts.At(i, U)))
				equal := c.Have(
					"so y pushed along f is x",
					"a(i, f, y) = x",
					By(
						in,
						inside,
						one,
						images,
						functions.InjectiveOnDef.At(c.TermAs[Set[Z]]("P(i, U)"), c.TermAs[Fun[Z, Z]]("μ(i, U)"))))
				c.Take(f)
				c.Take(y)
				c.Show(
					"f and y",
					By(member, lift, equal))
			}))
		T, refine := b.ObtainAs[Set[M]](
			"the points of the first family detect a covering family T of U refining them",
			"∃T:set(M). T ∈ J(U) ∧ «refines»(C, «preimages», T)",
			By(preimage, arrows, reach, source[1].At(U, back)))
		imageCovers := b.Have(
			"the covering families of V are the images of those of U",
			"J'(V) = {image(Θ.map, K):set(M) | K:set(M) | K ∈ J(U)}",
			By(preimage, covers.AsFact().At(U)))
		lands := b.Have(
			"the image of T covers V",
			"image(Θ.map, T) ∈ J'(V)",
			imageCovers.Rw(),
			BySets(refine))
		b.Take(b.TermAs[Set[M]]("image(Θ.map, T)"))
		b.Show(
			"the image of T refines S",
			SplitConj(
				Case(
					"it covers V",
					By(lands)),
				Case(
					"the image of a factorization through a preimage factors through S",
					Derive(func(c *Argument) {
						c.FixAs[M]("h'")
						member := c.Assume()
						h, matched := c.ObtainAs[M](
							"h' is the image of a member h of T",
							"∃h:M. h ∈ T ∧ Θ.map(h) = h'",
							BySets(member, set_basic.InImage))
						f, k, factor := c.Obtain2As[M, M](
							"h factors through one of the preimages",
							"∃f k:M. "+
								"    f ∈ «preimages» ∧ "+
								"    k ∈ C.morphisms ∧ "+
								"    C.source(k) = C.source(h) ∧ "+
								"    C.target(k) = C.source(f) ∧ "+
								"    C.compose(f, k) = h",
							By(matched, refine))
						arrow := c.Have(
							"h is a morphism of C",
							"h ∈ C.morphisms",
							By(preimage, matched, refine, laws[1].At(U, T, h)))
						leg := c.Have(
							"f is a morphism of C whose image is in S",
							"f ∈ C.morphisms ∧ Θ.map(f) ∈ S",
							BySets(factor))
						image := c.Have(
							"Θ carries the factorization to one of h'",
							"C'.compose(Θ.map(f), Θ.map(k)) = h'",
							By(matched, factor, leg, composite.At(k, f)))
						c.Take(c.TermAs[M]("Θ.map(f)"))
						c.Take(c.TermAs[M]("Θ.map(k)"))
						c.Show(
							"the images of f and k",
							By(Normalized, matched, factor, arrow, leg, image, ends.At(h), ends.At(f), ends.At(k)))
					})),
			))
	}),
})}

// SitePointsTransportConservative — along an isomorphism of sites, a
// conservative family of points transported to a second family makes the
// second conservative: its indices name points (SitePointsTransportPoints)
// and it detects covering families (sitePointsTransportCoverDetection).
var SitePointsTransportConservative = sitePointsTransportConservativeThm{family.Add(registry.ProofEntry{
	Name: "SitePointsTransportConservative",
	Key:  "prop_5c3aa1eb032d1a3b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"isomorphism_of_sites(C, J, C', J', Θ)",
			"«pointTransport»",
		},
		Conclusion: "conservative_points(C', J', X', P', a')",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		coverage, conservative, sites, transport Fact,
	) {
		b.Show(
			"the second family names points and detects covering families",
			Simp(Fwd(site_points.ConservativePointsDef)),
			SplitConj(
				Case(
					"each index of X' names a point of C'",
					By(
						coverage,
						site_points.ConservativePointsArePoints.Read(conservative),
						sites,
						transport,
						At(SitePointsTransportPoints, C, J, X, P, a, C2, J2, X2, P2, a2, Θ, β, μ))),
				Case(
					"the family detects covering families",
					By(
						coverage,
						conservative,
						sites,
						transport,
						At(sitePointsTransportCoverDetection, C, J, X, P, a, C2, J2, X2, P2, a2, Θ, β, μ)))))
	}),
})}

// SiteTransportTarget — the target of a transport of a sheaf of modules
// along an isomorphism of sites, with a transport of points, has what the
// source has: a coverage, since the isomorphism carries covering families;
// a family of points, each the point of the source it is transported from;
// and a presheaf of modules, the transported one.
var SiteTransportTarget = siteTransportTargetThm{family.Add(registry.ProofEntry{
	Name: "SiteTransportTarget",
	Key:  "prop_6660b5fd93e373c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z).",
		Hypotheses: []string{
			"«site transport»",
			"«pointTransport»",
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "coverage(C', J') ∧ " +
			"(∀i:I. i ∈ X' ⇒ site_point(C', J', P'(i), a'(i))) ∧ " +
			"module_site_presheaf(R, C', F', res')",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		Θ *Expr[category.FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		siteTransport, transport, coverage, points, presheaf Fact,
	) {
		sites := Read(SiteTransportSites, siteTransport)
		b.Show(
			"the coverage, the points and the presheaf are carried along",
			SplitConjAll(
				Case(
					"the isomorphism carries the covering families",
					By(coverage, sites, At(IsomorphismOfSitesCoverage, C, J, C2, J2, Θ))),
				Case(
					"each index of X' names the point it is transported from",
					Derive(func(c *Argument) {
						j := c.FixAs[I]("i")
						c.Show(
							"the points transport carries the points",
							By(
								coverage,
								points,
								sites,
								transport,
								c.Assume(),
								At(SitePointsTransportPoints, C, J, X, P, a, C2, J2, X2, P2, a2, Θ, β, μ, j)))
					})),
				Case(
					"the transported sheaf is a presheaf of modules",
					By(presheaf, siteTransport, At(TransportTargetPresheaf, R, C, J, F, res, C2, J2, F2, r2, Θ, θ)))))
	}),
})}
