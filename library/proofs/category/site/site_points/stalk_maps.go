// A map of presheaves of modules at the stalk of one point: a germ is zero
// exactly when the section restricts to zero near the point, a germ in the
// image lifts near the point, objectwise injectivity and middle exactness
// pass to the stalk, and an isomorphism of presheaves induces an isomorphism
// of stalks.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// stalkGermZeroIff — A section has zero germ precisely when a
// restriction to a pointed neighbourhood is zero.
var stalkGermZeroIff = stalkGermZeroIffThm{family.Add(registry.ProofEntry{
	Name: "stalkGermZeroIff",
	Key:  "prop_e24661462c1c092d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"x ∈ P(U)",
			"s ∈ F(U).carrier",
		},
		Conclusion: "«germ»(U, x, s) = «stalk».zero ⇔ " +
			"∃f:M. ∃z:Z. site_point_arrow(C, P, a, U, x, f, z) ∧ res(f, s) = F(C.source(f)).zero",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		x *Expr[Z],
		s *Expr[D],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"the point",
			"the presheaf of modules",
			"U is an object",
			"x lifts to U",
			"s is a section over U")
		point, presheaf := parts[0], parts[1]
		laws := readPoint(b, point)
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		restrictions := site.ModulePresheafLinear.Read(presheaf).AsFact()
		local := b.Have(
			"the sections at U form a module",
			"module_on(R, F(U))",
			By(given, site.ModulePresheafModule.Read(presheaf).AsFact().At(U)))
		zeros := At(siteStalkZeroAt, R, C, P, a, F, res, U, x)
		b.Iff()
		b.Forward(
			"equal germs have a pointed span of agreement",
			func(c *Argument, zero Fact) {
				f, g, z, span := c.Obtain3As[M, M, Z](
					"compare the section with zero along a pointed span",
					"∃f g:M. ∃z:Z. site_point_span(C, P, a, U, x, U, x, f, g, z) ∧ res(f, s) = res(g, F(U).zero)",
					By(
						given,
						zero,
						sections,
						zeros,
						group.OneIn.Read(module.AddGroupOn.Read(local)),
						SiteGermEqual.At(C, P, a, carriers, res, U, U, x, x, s, c.TermAs[D]("F(U).zero"))))
				spanParts := c.Conjuncts(
					span,
					"the two arrows form a pointed span",
					"s and zero agree after restriction")
				pointed, agree := spanParts[0], spanParts[1]
				legs := c.Unfolded(pointed, SitePointSpanDef)
				linear := c.Have(
					"the right restriction is linear",
					"module_homomorphism(R, F(U), F(C.source(f)), res(g))",
					By(Normalized, legs, restrictions.At(g)))
				c.Take(f)
				c.Take(z)
				c.Show(
					"the left arrow gives a pointed zero restriction",
					Simp(Fwd(SitePointArrowDef)),
					By(Normalized, legs, agree, module_homomorphism.HomZero.Read(linear)))
			})
		b.Backward(
			"restriction leaves the germ unchanged",
			func(c *Argument, witness Fact) {
				f, z, zeroOnArrow := c.Unpack2As[M, Z](witness, "f", "z")
				near := c.Conjuncts(
					zeroOnArrow,
					"f is a pointed arrow into (U, x)",
					"s restricts to zero along f")
				arrow := near[0]
				from := c.TermAs[A]("C.source(f)")
				guards := c.Have(
					"the two ends are objects and the section is over the target",
					"C.source(f) ∈ C.objects ∧ s ∈ F(C.target(f)).carrier",
					By(
						Normalized,
						given,
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						category.MorphismEnds.Read(laws.category).AsFact().At(f)))
				restricted := c.Have(
					"the germ is the germ of the zero section on the refinement",
					"«germ»(U, x, s) = «germ»(C.source(f), z, F(C.source(f)).zero)",
					By(
						Normalized,
						given,
						sections,
						near[1],
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						SitePointArrowLift.Read(arrow),
						SitePointArrowPush.Read(arrow),
						guards,
						SiteGermRestrict.At(C, P, a, carriers, res, f, z, s)))
				c.Show(
					"the germ of that zero section is the stalk's zero",
					By(
						given,
						SitePointArrowLift.Read(arrow),
						guards,
						restricted,
						At(siteStalkZeroAt, R, C, P, a, F, res, from, z)))
			})
	}),
})}

// stalkGermLocalImage — If the germ of a section is in the image of a
// stalk map, the section lifts after restriction to a pointed neighbourhood.
var stalkGermLocalImage = stalkGermLocalImageThm{family.Add(registry.ProofEntry{
	Name: "stalkGermLocalImage",
	Key:  "prop_1f7e297647caca97",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:E. " +
			"∀γ:set(prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"U ∈ C.objects",
			"x ∈ P(U)",
			"s ∈ G(U).carrier",
			"γ ∈ site_stalk(C, P, a, F, res).carrier",
			"site_stalk_map(C, P, a, λW:A. G(W).carrier, res', φ, γ) = «germ»(U, x, s)",
		},
		Conclusion: "∃f:M. ∃z:Z. ∃v:D. " +
			"    site_point_arrow(C, P, a, U, x, f, z) ∧ " +
			"    v ∈ F(C.source(f)).carrier ∧ " +
			"    φ(C.source(f), v) = res'(f, s)",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. G(W).carrier, res')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		x *Expr[Z],
		s *Expr[E],
		γ *Expr[Set[Prod[A, Prod[Z, D]]]],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the point",
			"the source module presheaf",
			"the target module presheaf",
			"the map of presheaves",
			"U is an object",
			"x lifts to U",
			"s is a section over U",
			"γ is a germ of the source",
			"γ maps to the germ of s")
		sourceModules, targetModules, sheafMap := facts[1], facts[2], facts[3]
		V, y, t, rep := b.Obtain3As[A, Z, D](
			"represent the germ in the source by a section",
			"∃V:A. ∃y:Z. ∃t:D. "+
				"    γ = site_germ(C, P, a, λW:A. F(W).carrier, res, V, y, t) ∧ "+
				"    V ∈ C.objects ∧ "+
				"    y ∈ P(V) ∧ "+
				"    t ∈ F(V).carrier",
			By(given, InSiteStalk.At(C, P, a, F, res, γ)))
		mapping := b.Have(
			"the stalk map takes the germ of t to the germ of φ(V, t)",
			Statement{
				Binders:    "∀W:A. ∀w:Z. ∀u:D.",
				Hypotheses: []string{"W ∈ C.objects", "w ∈ P(W)", "u ∈ F(W).carrier"},
				Conclusion: "site_stalk_map(C, " +
					"    P, " +
					"    a, " +
					"    λQ:A. G(Q).carrier, " +
					"    res', " +
					"    φ, " +
					"    site_germ(C, P, a, λQ:A. F(Q).carrier, res, W, w, u)) = " +
					"«germ»(W, w, φ(W, u))",
			},
			By(given, At(StalkMapLinear, R, C, P, a, F, res, G, resPrime, φ)))
		image := b.Have(
			"the two target germs coincide",
			"«germ»(U, x, s) = «germ»(V, y, φ(V, t))",
			By(given, rep, mapping.At(V, y, t)))
		linear := b.Have(
			"the map at V is linear",
			"module_homomorphism(R, F(V), G(V), φ(V))",
			By(rep, site.SheafMapLinear.Read(sheafMap).AsFact().At(V)))
		imageSection := b.Have(
			"the image of t is a section over V",
			"φ(V, t) ∈ G(V).carrier",
			By(rep, module_homomorphism.HomIn.Read(linear).AsFact().At(t)))
		targetPresheaf := site.ModulePresheafSets.Read(targetModules).AsFact()
		targetCarriers := b.TermAs[Fun2[A, E, Bool]]("λW:A. G(W).carrier")
		f, g, z, common := b.Obtain3As[M, M, Z](
			"choose a span identifying the two image germs",
			"∃f g:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, f, g, z) ∧ res'(f, s) = res'(g, φ(V, t))",
			By(
				given,
				rep,
				image,
				imageSection,
				targetPresheaf,
				SiteGermEqual.At(C, P, a, targetCarriers, resPrime, U, V, x, y, s, φ.Apply(V, t))))
		parts := b.Conjuncts(
			common,
			"pointed span",
			"agreement of sections")
		pointed, agree := parts[0], parts[1]
		span := b.Unfolded(pointed, SitePointSpanDef)
		gLinear := b.Have(
			"restriction along g is linear",
			"module_homomorphism(R, F(V), F(C.source(f)), res(g))",
			By(Normalized, span, site.ModulePresheafLinear.Read(sourceModules).AsFact().At(g)))
		vIn := b.Have(
			"the restriction of t is a section at the source",
			"res(g, t) ∈ F(C.source(f)).carrier",
			By(rep, module_homomorphism.HomIn.Read(gLinear).AsFact().At(t)))
		b.Take(f)
		b.Take(z)
		b.Take(res.Apply(g, t))
		b.Show(
			"the restriction of t gives a preimage after pulling s along f",
			Simp(Fwd(SitePointArrowDef)),
			By(Normalized, span, agree, rep, vIn, site.SheafMapNatural.Read(sheafMap).AsFact().At(g, t)))
	}),
})}

// stalkMapInjective — A presheaf map that is injective on sections
// induces injective maps of stalks.
var stalkMapInjective = stalkMapInjectiveThm{family.Add(registry.ProofEntry{
	Name: "stalkMapInjective",
	Key:  "prop_f2bc2d427cc0a0c7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"∀U:A. U ∈ C.objects ⇒ injective_on(F(U).carrier, φ(U))",
		},
		Conclusion: "injective_on(«source».carrier, «induced»)",
		Abbrev: Abbrev{
			{Name: "source", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "target", Text: "site_stalk(C, P, a, G, res')"},
			{Name: "induced", Text: "site_stalk_map(C, P, a, λW:A. G(W).carrier, res', φ)"},
			{Name: "source germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
			{Name: "target germ", Text: "site_germ(C, P, a, λW:A. G(W).carrier, res')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the point",
			"the source module presheaf",
			"the target module presheaf",
			"the map of presheaves",
			"each component is injective")
		point, sourceModules, sheafMap, injective := facts[0], facts[1], facts[3], facts[4]
		laws := readPoint(b, point)
		components := site.SheafMapLinear.Read(sheafMap).AsFact()
		natural := site.SheafMapNatural.Read(sheafMap).AsFact()
		sectionModules := site.ModulePresheafModule.Read(sourceModules).AsFact()
		restricts := site.ReadPresheaf(b, site.ModulePresheafSets.Read(sourceModules).AsFact())
		induced := b.Have(
			"the induced map is linear and acts on representatives",
			"module_homomorphism(R, «source», «target», «induced») ∧ "+
				"(∀U:A. ∀x:Z. ∀s:D. "+
				"    U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier ⇒ "+
				"    «induced»(«source germ»(U, x, s)) = «target germ»(U, x, φ(U, s)))",
			By(given, At(StalkMapLinear, R, C, P, a, F, res, G, resPrime, φ)))
		stalk := b.Conjuncts(
			induced,
			"the stalk homomorphism",
			"its value on representatives")
		hom, onGerms := stalk[0], stalk[1]
		zeroOnly := b.Have(
			"every germ sent to zero is already zero",
			Statement{
				Binders:    "∀γ:set(prod(A, prod(Z, D))).",
				Hypotheses: []string{"γ ∈ «source».carrier", "«induced»(γ) = «target».zero"},
				Conclusion: "γ = «source».zero",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
				zero := c.Assume()
				U, x, s, rep := c.Obtain3As[A, Z, D](
					"represent γ by a section with a lift",
					"∃U:A. ∃x:Z. ∃s:D. γ = «source germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
					By(zero, InSiteStalk.At(C, P, a, F, res, γ)))
				φU := c.Have(
					"the section map at U is linear",
					"module_homomorphism(R, F(U), G(U), φ(U))",
					By(rep, components.At(U)))
				vanishes := c.Have(
					"the image section has germ zero",
					"«target germ»(U, x, φ(U, s)) = «target».zero ∧ φ(U, s) ∈ G(U).carrier",
					By(rep, zero, onGerms.At(U, x, s), module_homomorphism.HomIn.Read(φU).AsFact().At(s)))
				f, y, vanishesNear := c.Obtain2As[M, Z](
					"use a neighbourhood on which the image section vanishes",
					"∃f:M. ∃y:Z. site_point_arrow(C, P, a, U, x, f, y) ∧ res'(f, φ(U, s)) = G(C.source(f)).zero",
					By(given, rep, vanishes, At(stalkGermZeroIff, R, C, P, a, G, resPrime, U, x, φ.Apply(U, s))))
				near := c.Conjuncts(
					vanishesNear,
					"f is a pointed arrow into (U, x)",
					"the image section restricts to zero along f")
				arrow := near[0]
				V := c.TermAs[A]("C.source(f)")
				atV := c.Have(
					"the source of the neighbourhood arrow is an object",
					"C.source(f) ∈ C.objects",
					By(SitePointArrowMorphism.Read(arrow), category.MorphismEnds.Read(laws.category).AsFact().At(f)))
				φV := c.Have(
					"the section map at the source of f is linear",
					"module_homomorphism(R, F(C.source(f)), G(C.source(f)), φ(C.source(f)))",
					By(atV, components.At(V)))
				sRestricted := c.TermAs[D]("res(f, s)")
				sourceModule := c.Have(
					"the sections at the source of f form a module",
					"module_on(R, F(C.source(f)))",
					By(atV, sectionModules.At(V)))
				values := c.Have(
					"both the restricted section and zero map to zero",
					"res(f, s) ∈ F(C.source(f)).carrier ∧ "+
						"F(C.source(f)).zero ∈ F(C.source(f)).carrier ∧ "+
						"φ(C.source(f), res(f, s)) = φ(C.source(f), F(C.source(f)).zero)",
					By(
						rep,
						near[1],
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						natural.At(f, s),
						restricts.Carry.At(f, s),
						group.OneIn.Read(module.AddGroupOn.Read(sourceModule)),
						module_homomorphism.HomZero.Read(φV)))
				inj := c.Have(
					"the component map at the source of f is injective",
					"injective_on(F(C.source(f)).carrier, φ(C.source(f)))",
					By(atV, injective.At(V)))
				zeroRestriction := c.Have(
					"the original section restricts to zero",
					"res(f, s) = F(C.source(f)).zero",
					By(
						values,
						c.Unfolded(inj, functions.InjectiveOnDef).At(sRestricted, c.TermAs[D]("F(C.source(f)).zero"))))
				witness := c.Have(
					"the original section vanishes on the same pointed neighbourhood",
					"∃f:M. ∃y:Z. site_point_arrow(C, P, a, U, x, f, y) ∧ res(f, s) = F(C.source(f)).zero",
					Witness(f),
					Witness(y),
					By(vanishesNear, zeroRestriction))
				c.Show(
					"the original germ is zero",
					By(given, rep, witness, At(stalkGermZeroIff, R, C, P, a, F, res, U, x, s)))
			}))
		b.Show(
			"a linear map sending only the zero germ to zero is one-to-one",
			By(
				hom,
				zeroOnly,
				module_homomorphism.ZeroKernelInjective.At(R,
					b.TermAs[ModuleOps[B, Set[Prod[A, Prod[Z, D]]]]]("«source»"),
					b.TermAs[ModuleOps[B, Set[Prod[A, Prod[Z, E]]]]]("«target»"),
					b.TermAs[Fun[Set[Prod[A, Prod[Z, D]]], Set[Prod[A, Prod[Z, E]]]]]("«induced»"))))
	}),
})}

// middleExactOnStalk passes exactness on objects to the stalk at a point.
var middleExactOnStalk = middleExactOnStalkThm{family.Add(registry.ProofEntry{
	Name: "middleExactOnStalk",
	Key:  "prop_21fcb55bfad0fe77",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F', res')",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀U:A. U ∈ C.objects ⇒ exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))",
		},
		Conclusion: "exact_at(«last».zero, «first».carrier, «middle».carrier, «inclusion», «projection»)",
		Abbrev: Abbrev{
			{Name: "first", Text: "site_stalk(C, P, a, F', res')"},
			{Name: "middle", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "last", Text: "site_stalk(C, P, a, F'', res'')"},
			{Name: "inclusion", Text: "site_stalk_map(C, P, a, λW:A. F(W).carrier, res, i)"},
			{Name: "projection", Text: "site_stalk_map(C, P, a, λW:A. F''(W).carrier, res'', p)"},
			{Name: "first germ", Text: "site_germ(C, P, a, λW:A. F'(W).carrier, res')"},
			{Name: "middle germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
			{Name: "last germ", Text: "site_germ(C, P, a, λW:A. F''(W).carrier, res'')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDouble *Arrow[A, ModuleOps[B, H]],
		resDouble *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the point",
			"the first presheaf",
			"the middle presheaf",
			"the last presheaf",
			"the first map",
			"the second map",
			"exactness on sections")
		point, middleModules, lastModules := facts[0], facts[2], facts[3]
		projectionMap, exactSections := facts[5], facts[6]
		laws := readPoint(b, point)
		pLinear := site.SheafMapLinear.Read(projectionMap).AsFact()
		pNatural := site.SheafMapNatural.Read(projectionMap).AsFact()
		middleSections := site.ModulePresheafSets.Read(middleModules).AsFact()
		middleCarriers := b.TermAs[Fun2[A, E, Bool]]("λW:A. F(W).carrier")
		inclusion := b.Have(
			"the induced inclusion acts on representatives",
			"module_homomorphism(R, «first», «middle», «inclusion») ∧ "+
				"(∀U:A. ∀x:Z. ∀s:D. "+
				"    U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F'(U).carrier ⇒ "+
				"    «inclusion»(«first germ»(U, x, s)) = «middle germ»(U, x, i(U, s)))",
			By(given, At(StalkMapLinear, R, C, P, a, FPrime, resPrime, F, res, i)))
		inc := b.Conjuncts(
			inclusion,
			"linearity of the induced inclusion",
			"the image of a source germ")
		inclusionLinear, inclusionOnGerms := inc[0], inc[1]
		projection := b.Have(
			"the induced projection acts on representatives",
			"module_homomorphism(R, «middle», «last», «projection») ∧ "+
				"(∀U:A. ∀x:Z. ∀t:E. "+
				"    U ∈ C.objects ∧ x ∈ P(U) ∧ t ∈ F(U).carrier ⇒ "+
				"    «projection»(«middle germ»(U, x, t)) = «last germ»(U, x, p(U, t)))",
			By(given, At(StalkMapLinear, R, C, P, a, F, res, FDouble, resDouble, p)))
		proj := b.Conjuncts(
			projection,
			"linearity of the induced projection",
			"the image of a middle germ")
		projectionOnGerms := proj[1]
		witnesses := b.Have(
			"section exactness in terms of preimages and zero composites",
			Statement{
				Binders:    "∀U:A.",
				Hypotheses: []string{"U ∈ C.objects"},
				Conclusion: "(∀s:D. s ∈ F'(U).carrier ⇒ i(U, s) ∈ F(U).carrier ∧ p(U, i(U, s)) = F''(U).zero) ∧ " +
					"(∀t:E. t ∈ F(U).carrier ∧ p(U, t) = F''(U).zero ⇒ (∃s:D. s ∈ F'(U).carrier ∧ i(U, s) = t))",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.Show(
					"read objectwise exactness",
					By(
						c.Assume(),
						exactSections.At(U),
						At(module_homomorphism.ExactAtElementwise, c.TermAs[H]("F''(U).zero"),
							c.TermAs[Set[D]]("F'(U).carrier"), c.TermAs[Set[E]]("F(U).carrier"),
							c.TermAs[Fun[D, E]]("i(U)"), c.TermAs[Fun[E, H]]("p(U)"))))
			}))
		kills := b.Have(
			"the stalk composite vanishes",
			Statement{
				Binders:    "∀γ:set(prod(A, prod(Z, D))).",
				Hypotheses: []string{"γ ∈ «first».carrier"},
				Conclusion: "«inclusion»(γ) ∈ «middle».carrier ∧ «projection»(«inclusion»(γ)) = «last».zero",
			},
			Derive(func(c *Argument) {
				γ := c.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
				in := c.Assume()
				U, x, s, rep := c.Obtain3As[A, Z, D](
					"represent the source germ",
					"∃U:A. ∃x:Z. ∃s:D. γ = «first germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F'(U).carrier",
					By(in, InSiteStalk.At(C, P, a, FPrime, resPrime, γ)))
				t := i.Apply(U, s)
				zero := c.Have(
					"the objectwise composite is zero",
					"i(U, s) ∈ F(U).carrier ∧ p(U, i(U, s)) = F''(U).zero",
					By(rep, witnesses.At(U)))
				c.Show(
					"take the germ of the zero section",
					By(
						rep,
						zero,
						module_homomorphism.HomIn.Read(inclusionLinear).AsFact().At(γ),
						inclusionOnGerms.At(U, x, s),
						projectionOnGerms.At(U, x, t),
						point,
						lastModules,
						At(siteStalkZeroAt, R, C, P, a, FDouble, resDouble, U, x)))
			}))
		preimages := b.Have(
			"each middle germ killed by the projection has a preimage",
			Statement{
				Binders:    "∀δ:set(prod(A, prod(Z, E))).",
				Hypotheses: []string{"δ ∈ «middle».carrier", "«projection»(δ) = «last».zero"},
				Conclusion: "∃γ:set(prod(A, prod(Z, D))). γ ∈ «first».carrier ∧ «inclusion»(γ) = δ",
			},
			Derive(func(c *Argument) {
				δ := c.FixAs[Set[Prod[A, Prod[Z, E]]]]("δ")
				in := c.Assume()
				U, x, t, rep := c.Obtain3As[A, Z, E](
					"represent the middle germ",
					"∃U:A. ∃x:Z. ∃t:E. δ = «middle germ»(U, x, t) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ t ∈ F(U).carrier",
					By(in, InSiteStalk.At(C, P, a, F, res, δ)))
				pU := c.Have(
					"the projection at U is linear",
					"module_homomorphism(R, F(U), F''(U), p(U))",
					By(rep, pLinear.At(U)))
				imageZero := c.Have(
					"the projected section has zero germ",
					"p(U, t) ∈ F''(U).carrier ∧ «last germ»(U, x, p(U, t)) = «last».zero",
					By(in, rep, projectionOnGerms.At(U, x, t), module_homomorphism.HomIn.Read(pU).AsFact().At(t)))
				f, y, vanishesNear := c.Obtain2As[M, Z](
					"restrict to a pointed neighbourhood where p(t) vanishes",
					"∃f:M. ∃y:Z. site_point_arrow(C, P, a, U, x, f, y) ∧ res''(f, p(U, t)) = F''(C.source(f)).zero",
					By(
						point,
						lastModules,
						rep,
						imageZero,
						At(stalkGermZeroIff, R, C, P, a, FDouble, resDouble, U, x, p.Apply(U, t))))
				near := c.Conjuncts(
					vanishesNear,
					"f is a pointed arrow into (U, x)",
					"the projected section restricts to zero along f")
				arrow := near[0]
				V := c.TermAs[A]("C.source(f)")
				rules := site.ReadPresheaf(c, middleSections)
				local := c.Have(
					"on the refinement the restricted section lies in the kernel",
					"C.source(f) ∈ C.objects ∧ "+
						"res(f, t) ∈ F(C.source(f)).carrier ∧ "+
						"p(C.source(f), res(f, t)) = F''(C.source(f)).zero",
					By(
						rep,
						near[1],
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						category.MorphismEnds.Read(laws.category).AsFact().At(f),
						rules.Carry.At(f, t),
						pNatural.At(f, t)))
				s, pre := c.ObtainAs[D](
					"lift the restricted section by exactness at its object",
					"∃s:D. s ∈ F'(C.source(f)).carrier ∧ i(C.source(f), s) = res(f, t)",
					By(local, witnesses.At(V)))
				γ := c.TermAs[Set[Prod[A, Prod[Z, D]]]]("«first germ»(C.source(f), y, s)")
				restricted := c.Have(
					"restriction represents the original middle germ",
					"δ = «middle germ»(C.source(f), y, res(f, t))",
					By(
						rep,
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						SitePointArrowLift.Read(arrow),
						SitePointArrowPush.Read(arrow),
						point,
						middleSections,
						SiteGermRestrict.At(C, P, a, middleCarriers, res, f, y, t)))
				c.Take(γ)
				c.Show(
					"the germ of the lift maps to the original germ",
					By(
						pre,
						local,
						SitePointArrowLift.Read(arrow),
						restricted,
						inclusionOnGerms.At(V, y, s),
						InSiteStalk.At(C, P, a, FPrime, resPrime, γ)))
			}))
		b.Show(
			"the two witness conditions give exactness on the stalk",
			By(
				kills,
				preimages,
				At(
					module_homomorphism.ExactAtElementwise,
					b.TermAs[Set[Prod[A, Prod[Z, H]]]]("«last».zero"),
					b.TermAs[Set[Set[Prod[A, Prod[Z, D]]]]]("«first».carrier"),
					b.TermAs[Set[Set[Prod[A, Prod[Z, E]]]]]("«middle».carrier"),
					b.TermAs[Fun[Set[Prod[A, Prod[Z, D]]], Set[Prod[A, Prod[Z, E]]]]]("«inclusion»"),
					b.TermAs[Fun[Set[Prod[A, Prod[Z, E]]], Set[Prod[A, Prod[Z, H]]]]]("«projection»"))))
	}),
})}

// siteStalkMapLeftInverse — a map of presheaves of modules ψ that undoes φ on
// sections induces a map of stalks at a filtering copresheaf of lifts that
// undoes the one φ induces: both act on a germ through a representative.
var siteStalkMapLeftInverse = siteStalkMapLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "siteStalkMapLeftInverse",
	Key:  "prop_4d35816de7848714",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀r:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀s:(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀ψ:(A → E → D). " +
			"∀γ:set(prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, r)",
			"module_site_presheaf(R, C, G, s)",
			"site_sheaf_map(R, C, F, r, G, s, φ)",
			"site_sheaf_map(R, C, G, s, F, r, ψ)",
			"∀U:A. ∀x:D. U ∈ C.objects ∧ x ∈ F(U).carrier ⇒ ψ(U, φ(U, x)) = x",
			"γ ∈ site_stalk(C, P, a, F, r).carrier",
		},
		Conclusion: "«back»(«forth»(γ)) = γ",
		Abbrev: Abbrev{
			{Name: "forth", Text: "site_stalk_map(C, P, a, λW:A. G(W).carrier, s, φ)"},
			{Name: "back", Text: "site_stalk_map(C, P, a, λW:A. F(W).carrier, r, ψ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		r *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		s *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		ψ *Arrow2[A, E, D],
		γ *Expr[Set[Prod[A, Prod[Z, D]]]],
		lifts, source, target, forward, backward, left, in Fact,
	) {
		forth := b.Conjuncts(
			GroupPremises(lifts, source, target, forward, StalkMapLinear.At(R, C, P, a, F, r, G, s, φ)),
			"the stalk map of φ is linear",
			"it takes the germ of a section to the germ of its image")
		back := b.Conjuncts(
			GroupPremises(lifts, target, source, backward, StalkMapLinear.At(R, C, P, a, G, s, F, r, ψ)),
			"the stalk map of ψ is linear",
			"it takes the germ of a section to the germ of its image")
		U, x, u, represent := b.Obtain3As[A, Z, D](
			"choose a representative of the germ",
			"∃U:A. ∃x:Z. ∃u:D. "+
				"    γ = site_germ(C, P, a, λW:A. F(W).carrier, r, U, x, u) ∧ "+
				"    U ∈ C.objects ∧ "+
				"    x ∈ P(U) ∧ "+
				"    u ∈ F(U).carrier",
			By(in, InSiteStalk.At(C, P, a, F, r, γ)))
		linearOverU := b.Have(
			"φ is linear over U",
			"module_homomorphism(R, F(U), G(U), φ(U))",
			By(represent, site.SheafMapLinear.Read(forward).AsFact().At(U)))
		b.Show(
			"the two stalk maps act on the representative, and ψ undoes φ on it",
			By(
				represent,
				module_homomorphism.HomIn.Read(linearOverU).AsFact().At(u),
				forth[1].At(U, x, u),
				back[1].At(U, x, φ.Apply(U, u)),
				left.At(U, u)))
	}),
})}

// SiteStalkMapIsomorphism — an isomorphism of presheaves of modules induces an
// isomorphism of stalks at a filtering copresheaf of lifts: the stalk maps of
// φ and of its inverse undo each other.
var SiteStalkMapIsomorphism = siteStalkMapIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SiteStalkMapIsomorphism",
	Key:  "prop_a155fdeb5abde67b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀r:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀s:(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, r)",
			"module_site_presheaf(R, C, G, s)",
			"site_sheaf_isomorphism(R, C, F, r, G, s, φ)",
		},
		Conclusion: "module_isomorphism(R, site_stalk(C, P, a, F, r), site_stalk(C, P, a, G, s), «forth»)",
		Abbrev: Abbrev{
			{Name: "ψ", Text: "λU:A. inverse_on(F(U).carrier, φ(U))"},
			{Name: "forth", Text: "site_stalk_map(C, P, a, λW:A. G(W).carrier, s, φ)"},
			{Name: "back", Text: "site_stalk_map(C, P, a, λW:A. F(W).carrier, r, «ψ»)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		r *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		s *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		lifts, source, target, iso Fact,
	) {
		ψ := b.TermAs[Fun2[A, E, D]]("«ψ»")
		inverse := b.Have(
			"the inverse components are an isomorphism of presheaves back",
			"site_sheaf_isomorphism(R, C, G, s, F, r, «ψ»)",
			By(source, iso, site.SiteSheafIsomorphismInverse.At(R, C, F, r, G, s, φ)))
		forward, backward := site.SheafIsomorphismMap.Read(iso), site.SheafIsomorphismMap.Read(inverse)
		components := site.SheafIsomorphismComponent.Read(iso).AsFact()
		left := b.Have(
			"ψ undoes φ over every object",
			"∀U:A. ∀x:D. U ∈ C.objects ∧ x ∈ F(U).carrier ⇒ «ψ»(U, φ(U, x)) = x",
			Derive(func(c *Argument) {
				U, x := c.FixAs[A]("U"), c.FixAs[D]("x")
				c.Show(
					"the inverse on the sections of F over U undoes the one-to-one φ(U)",
					By(
						c.Assume(),
						components.At(U),
						module_homomorphism.ModuleIsomorphismDef,
						functions.InverseOnLeft.At(c.TermAs[Set[D]]("F(U).carrier"), c.TermAs[Fun[D, E]]("φ(U)"), x)))
			}))
		right := b.Have(
			"φ undoes ψ over every object",
			"∀U:A. ∀y:E. U ∈ C.objects ∧ y ∈ G(U).carrier ⇒ φ(U, «ψ»(U, y)) = y",
			Derive(func(c *Argument) {
				U, y := c.FixAs[A]("U"), c.FixAs[E]("y")
				c.Show(
					"y lies in the image of φ(U), the sections of G over U",
					By(
						c.Assume(),
						components.At(U),
						module_homomorphism.ModuleIsomorphismDef,
						functions.InverseOnRight.At(c.TermAs[Set[D]]("F(U).carrier"), c.TermAs[Fun[D, E]]("φ(U)"), y)))
			}))
		forth := b.Conjuncts(
			GroupPremises(lifts, source, target, forward, StalkMapLinear.At(R, C, P, a, F, r, G, s, φ)),
			"the stalk map of φ is linear",
			"it takes the germ of a section to the germ of its image")[0]
		back := b.Conjuncts(
			GroupPremises(lifts, target, source, backward, StalkMapLinear.At(R, C, P, a, G, s, F, r, ψ)),
			"the stalk map of ψ is linear",
			"it takes the germ of a section to the germ of its image")[0]
		undoes := b.Have(
			"the stalk map of ψ undoes that of φ",
			"∀γ:set(prod(A, prod(Z, D))). γ ∈ site_stalk(C, P, a, F, r).carrier ⇒ «back»(«forth»(γ)) = γ",
			Derive(func(c *Argument) {
				γ := c.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
				in := c.Assume()
				c.Show(
					"the left inverse at γ",
					By(
						lifts,
						source,
						target,
						forward,
						backward,
						left,
						in,
						At(siteStalkMapLeftInverse, R, C, P, a, F, r, G, s, φ, ψ, γ)))
			}))
		undone := b.Have(
			"the stalk map of φ undoes that of ψ",
			"∀δ:set(prod(A, prod(Z, E))). δ ∈ site_stalk(C, P, a, G, s).carrier ⇒ «forth»(«back»(δ)) = δ",
			Derive(func(c *Argument) {
				δ := c.FixAs[Set[Prod[A, Prod[Z, E]]]]("δ")
				in := c.Assume()
				c.Show(
					"the left inverse of ψ at δ",
					By(
						lifts,
						target,
						source,
						backward,
						forward,
						right,
						in,
						At(siteStalkMapLeftInverse, R, C, P, a, G, s, F, r, ψ, φ, δ)))
			}))
		b.Show(
			"the stalk map of φ is linear, with the stalk map of ψ as a two-sided inverse",
			Simp(Fwd(module_homomorphism.ModuleIsomorphismDef)),
			By(
				forth,
				undoes,
				undone,
				module_homomorphism.HomIn.Read(forth),
				module_homomorphism.HomIn.Read(back),
				functions.TwoSidedInverseBijection.At(
					b.TermAs[Set[Set[Prod[A, Prod[Z, D]]]]]("site_stalk(C, P, a, F, r).carrier"),
					b.TermAs[Set[Set[Prod[A, Prod[Z, E]]]]]("site_stalk(C, P, a, G, s).carrier"),
					b.TermAs[Fun[Set[Prod[A, Prod[Z, D]]], Set[Prod[A, Prod[Z, E]]]]]("«forth»"),
					b.TermAs[Fun[Set[Prod[A, Prod[Z, E]]], Set[Prod[A, Prod[Z, D]]]]]("«back»"))))
	}),
})}
