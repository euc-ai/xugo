// From stalks to sections along a conservative family of points: a property
// reaching every lift of every point holds on a covering family, so a section
// with zero germs is zero, injectivity on stalks is injectivity on sections,
// a section whose germs lift lifts on a covering family, and exactness in
// the middle comes back from the stalks.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ConservativePointCover — at a conservative family of points, a family of
// morphisms into U that is closed under restriction and reaches every lift of
// every point to U contains a covering family of U.
var ConservativePointCover = conservativePointCoverThm{family.Add(registry.ProofEntry{
	Name: "ConservativePointCover",
	Key:  "prop_630e3509b3d13478",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀U:A. " +
			"∀Q:set(M).",
		Hypotheses: []string{
			"conservative_points(C, J, X, P, a)", "U ∈ C.objects",
			"∀f k:M. " +
				"    f ∈ Q ∧ f ∈ C.morphisms ∧ C.target(f) = U ∧ k ∈ C.morphisms ∧ C.target(k) = C.source(f) ⇒ " +
				"    C.compose(f, k) ∈ Q",
			"∀i:I. ∀x:Z. " +
				"    i ∈ X ∧ x ∈ P(i, U) ⇒ (∃f:M. ∃y:Z. f ∈ Q ∧ site_point_arrow(C, P(i), a(i), U, x, f, y))",
		},
		Conclusion: "∃S:set(M). S ∈ J(U) ∧ S ⊆ Q",
		Abbrev: Abbrev{
			{Name: "good arrows", Text: "{f:M | f ∈ Q ∧ f ∈ C.morphisms ∧ C.target(f) = U}"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Expr[A],
		Q *Expr[Set[M]],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"the points are conservative",
			"U is an object",
			"the property is stable under restriction",
			"every lift reaches the property")
		conservative, object, stable, reach := parts[0], parts[1], parts[2], parts[3]
		refines := ConservativePointsRefine.Read(conservative).AsFact()
		good := b.TermAs[Set[M]]("«good arrows»")
		arrows := b.Have(
			"the good arrows are all arrows into U",
			"∀f:M. f ∈ «good arrows» ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			BySets())
		lifts := b.Have(
			"the good arrows reach every lift",
			Statement{
				Binders:    "∀i:I. ∀x:Z.",
				Hypotheses: []string{"i ∈ X", "x ∈ P(i, U)"},
				Conclusion: "∃f:M. ∃y:Z. f ∈ «good arrows» ∧ y ∈ P(i, C.source(f)) ∧ a(i, f, y) = x",
			},
			Derive(func(c *Argument) {
				i, x := c.FixAs[I]("i"), c.FixAs[Z]("x")
				f, y, reached := c.Obtain2As[M, Z](
					"take the good arrow and lift",
					"∃f:M. ∃y:Z. f ∈ Q ∧ site_point_arrow(C, P(i), a(i), U, x, f, y)",
					By(c.Assume(), reach.At(i, x)))
				found := c.Conjuncts(
					reached,
					"f has the property",
					"f is a pointed arrow into (U, x)")
				arrow := found[1]
				c.Take(f)
				c.Take(y)
				c.Show(
					"the arrow lies in the good family, with its lift over its source",
					BySets(
						found[0],
						SitePointArrowMorphism.Read(arrow),
						SitePointArrowTarget.Read(arrow),
						SitePointArrowLift.Read(arrow),
						SitePointArrowPush.Read(arrow)))
			}))
		S, refinement := b.ObtainAs[Set[M]](
			"take a covering refinement of the good arrows",
			"∃S:set(M). "+
				"    S ∈ J(U) ∧ "+
				"    (∀h:M. "+
				"        h ∈ S ⇒ "+
				"        (∃f k:M. "+
				"            f ∈ «good arrows» ∧ "+
				"            k ∈ C.morphisms ∧ "+
				"            C.source(k) = C.source(h) ∧ "+
				"            C.target(k) = C.source(f) ∧ "+
				"            C.compose(f, k) = h))",
			By(object, arrows, lifts, refines.At(U, good)))
		cover := b.Conjuncts(
			refinement,
			"S covers U",
			"each covering arrow factors through a good one")
		covers, factors := cover[0], cover[1]
		subset := b.Have(
			"the covering arrows themselves are good",
			"S ⊆ Q",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				h := c.FixAs[M]("h")
				f, k, factor := c.Obtain2As[M, M](
					"factor the covering arrow through a good arrow",
					"∃f k:M. "+
						"    f ∈ «good arrows» ∧ "+
						"    k ∈ C.morphisms ∧ "+
						"    C.source(k) = C.source(h) ∧ "+
						"    C.target(k) = C.source(f) ∧ "+
						"    C.compose(f, k) = h",
					By(c.Assume(), factors.At(h)))
				goodArrow := c.Have(
					"the first member is a good arrow into U",
					"f ∈ Q ∧ f ∈ C.morphisms ∧ C.target(f) = U",
					BySets(factor))
				c.Show(
					"apply stability under composition",
					By(Normalized, goodArrow, factor, stable.At(f, k)))
			}))
		b.Take(S)
		b.Show(
			"the covering family consists of good arrows",
			By(covers, subset))
	}),
})}

// StalksDetectZero — A section whose germ is zero at every point and
// every lift is the zero section.
var StalksDetectZero = stalksDetectZeroThm{family.Add(registry.ProofEntry{
	Name: "StalksDetectZero",
	Key:  "prop_fa63d0b7c2e5e1c4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀s:D.",
		Hypotheses: []string{
			"conservative_points(C, J, X, P, a)", "module_site_sheaf(R, C, J, F, res)",
			"U ∈ C.objects", "s ∈ F(U).carrier",
			"∀i:I. ∀x:Z. " +
				"    i ∈ X ∧ x ∈ P(i, U) ⇒ " +
				"    site_germ(C, P(i), a(i), λW:A. F(W).carrier, res, U, x, s) = " +
				"    site_stalk(C, P(i), a(i), F, res).zero",
		},
		Conclusion: "s = F(U).zero",
		Abbrev: Abbrev{
			{Name: "zero restrictions", Text: "{f:M | " +
				"    f ∈ C.morphisms ∧ C.target(f) = U ∧ res(f, s) = F(C.source(f)).zero}"},
		},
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
		U *Expr[A],
		s *Expr[D],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"conservative points",
			"the module sheaf",
			"U is an object",
			"s is a section",
			"every germ of s is zero")
		conservative, sheaf := parts[0], parts[1]
		object, section, germsZero := parts[2], parts[3], parts[4]
		conditions := b.Conjuncts(
			b.Unfolded(sheaf, site.ModuleSiteSheafDef),
			"the module presheaf",
			"the carrier sheaf")
		presheaf, carrierSheaf := conditions[0], conditions[1]
		sectionModules := site.ModulePresheafModule.Read(presheaf).AsFact()
		linearRestrictions := site.ModulePresheafLinear.Read(presheaf).AsFact()
		sections := b.Conjuncts(
			b.Unfolded(site.ModulePresheafSets.Read(presheaf).AsFact(), site.SitePresheafDef),
			"the category",
			"restriction of sections",
			"identity restrictions",
			"composite restrictions")
		cat, twoSteps := sections[0], sections[3]
		points := ConservativePointsArePoints.Read(conservative).AsFact()
		zeroArrows := b.TermAs[Set[M]]("«zero restrictions»")
		zeros := b.Have(
			"a restriction preserves zero",
			"∀h:M. h ∈ C.morphisms ⇒ res(h, F(C.target(h)).zero) = F(C.source(h)).zero",
			Derive(func(c *Argument) {
				h := c.FixAs[M]("h")
				hom := c.Have(
					"restriction is a linear map",
					"module_homomorphism(R, F(C.target(h)), F(C.source(h)), res(h))",
					By(c.Assume(), linearRestrictions.At(h)))
				c.Show(
					"linear maps preserve zero",
					By(module_homomorphism.HomZero.Read(hom)))
			}))
		stable := b.Have(
			"restrictions of zero restrictions are zero",
			Statement{
				Binders: "∀f k:M.",
				Hypotheses: []string{
					"f ∈ «zero restrictions»",
					"f ∈ C.morphisms",
					"C.target(f) = U",
					"k ∈ C.morphisms",
					"C.target(k) = C.source(f)",
				},
				Conclusion: "C.compose(f, k) ∈ «zero restrictions»",
			},
			Derive(func(c *Argument) {
				f, k := c.FixAs[M]("f"), c.FixAs[M]("k")
				legal := c.Assume()
				c.Show(
					"the composite is a morphism into U along which s restricts to zero",
					BySets(
						legal,
						section,
						zeros.At(k),
						twoSteps.At(k, f, s),
						category.CompositeMorphism.Read(cat).AsFact().At(k, f)))
			}))
		lifts := b.Have(
			"every lift has a neighbourhood where s restricts to zero",
			Statement{
				Binders:    "∀i:I. ∀x:Z.",
				Hypotheses: []string{"i ∈ X", "x ∈ P(i, U)"},
				Conclusion: "∃f:M. ∃y:Z. f ∈ «zero restrictions» ∧ site_point_arrow(C, P(i), a(i), U, x, f, y)",
			},
			Derive(func(c *Argument) {
				i, x := c.FixAs[I]("i"), c.FixAs[Z]("x")
				local := c.Assume()
				point := c.Have(
					"i gives a point",
					"site_point(C, J, P(i), a(i))",
					By(local, points.At(i)))
				f, y, zero := c.Obtain2As[M, Z](
					"take the restriction supplied by the zero germ",
					"∃f:M. ∃y:Z. site_point_arrow(C, P(i), a(i), U, x, f, y) ∧ res(f, s) = F(C.source(f)).zero",
					By(
						local,
						presheaf,
						object,
						section,
						SitePointFiltering.Read(point),
						germsZero.At(i, x),
						At(
							stalkGermZeroIff,
							R,
							C,
							c.TermAs[Fun2[A, Z, Bool]]("P(i)"),
							c.TermAs[Fun2[M, Z, Z]]("a(i)"),
							F,
							res,
							U,
							x,
							s)))
				arrow := c.Conjuncts(
					zero,
					"f is a pointed arrow into (U, x)",
					"s restricts to zero along f")[0]
				c.Take(f)
				c.Take(y)
				c.Show(
					"the zero restriction is a morphism into U, an arrow of the good family",
					BySets(zero, SitePointArrowMorphism.Read(arrow), SitePointArrowTarget.Read(arrow)))
			}))
		_, cover := b.ObtainAs[Set[M]](
			"conservativity gives a covering family of zero restrictions",
			"∃T:set(M). T ∈ J(U) ∧ T ⊆ «zero restrictions»",
			By(conservative, object, stable, lifts, ConservativePointCover.At(C, J, X, P, a, U, zeroArrows)))
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		local := b.Have(
			"the sections over U form a module",
			"module_on(R, F(U))",
			By(object, sectionModules.At(U)))
		equal := b.Have(
			"s and zero have the same restriction on the cover",
			"∀f:M. f ∈ T ⇒ res(f, s) = res(f, F(U).zero)",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				member := c.Assume()
				c.Show(
					"both restrictions are zero",
					BySets(member, cover, zeros.At(f)))
			}))
		b.Show(
			"separatedness gives equality of the sections",
			By(
				carrierSheaf,
				object,
				section,
				cover,
				equal,
				group.OneIn.Read(module.AddGroupOn.Read(local)),
				site.SiteSheafDef.At(C, J, carriers, res)))
	}),
})}

// sectionMapInjectiveFromStalks — A map of sheaves whose stalk maps
// are injective at a conservative family of points is injective on sections.
var sectionMapInjectiveFromStalks = sectionMapInjectiveFromStalksThm{family.Add(registry.ProofEntry{
	Name: "sectionMapInjectiveFromStalks",
	Key:  "prop_58aac1b34297e686",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"∀i:I. i ∈ X ⇒ injective_on(«source»(i).carrier, «map»(i))",
			"U ∈ C.objects",
		},
		Conclusion: "injective_on(F(U).carrier, φ(U))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:I. site_stalk(C, P(i), a(i), F, res)"},
			{Name: "target", Text: "λi:I. site_stalk(C, P(i), a(i), G, res')"},
			{Name: "map", Text: "λi:I. site_stalk_map(C, P(i), a(i), λW:A. G(W).carrier, res', φ)"},
			{Name: "germ", Text: "λi:I. site_germ(C, P(i), a(i), λW:A. F(W).carrier, res)"},
			{Name: "image germ", Text: "λi:I. site_germ(C, P(i), a(i), λW:A. G(W).carrier, res')"},
		},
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
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the coverage",
			"the conservative points",
			"the source module sheaf",
			"the target presheaf",
			"the presheaf map",
			"injectivity on stalks",
			"U is an object")
		conservative, sourceSheaf, targetModules := facts[1], facts[2], facts[3]
		sheafMap, injectiveStalks, object := facts[4], facts[5], facts[6]
		eachPoint := ConservativePointsArePoints.Read(conservative).AsFact()
		components := site.SheafMapLinear.Read(sheafMap).AsFact()
		source := b.Have(
			"the source sheaf is a presheaf of modules",
			"module_site_presheaf(R, C, F, res)",
			By(sourceSheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		hom := b.Have(
			"the map on sections at U is linear",
			"module_homomorphism(R, F(U), G(U), φ(U))",
			By(object, components.At(U)))
		onlyZero := b.Have(
			"a section whose image is zero is itself zero",
			"∀s:D. s ∈ F(U).carrier ∧ φ(U, s) = G(U).zero ⇒ s = F(U).zero",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				vanishes := c.Assume()
				germs := c.Have(
					"the germ of s vanishes at every lift",
					"∀i:I. ∀x:Z. i ∈ X ∧ x ∈ P(i, U) ⇒ «germ»(i, U, x, s) = «source»(i).zero",
					Derive(func(d *Argument) {
						i, x := d.FixAs[I]("i"), d.FixAs[Z]("x")
						at := d.Assume()
						liftSet := d.TermAs[Fun2[A, Z, Bool]]("P(i)")
						push := d.TermAs[Fun2[M, Z, Z]]("a(i)")
						point := d.Have(
							"i gives a point",
							"site_point(C, J, P(i), a(i))",
							By(at, eachPoint.At(i)))
						linear := d.Have(
							"the map of stalks is linear and has the representative formula",
							"module_homomorphism(R, «source»(i), «target»(i), «map»(i)) ∧ "+
								"(∀W:A. ∀y:Z. ∀t:D. "+
								"    W ∈ C.objects ∧ y ∈ P(i, W) ∧ t ∈ F(W).carrier ⇒ "+
								"    «map»(i, «germ»(i, W, y, t)) = «image germ»(i, W, y, φ(W, t)))",
							By(
								at,
								source,
								targetModules,
								sheafMap,
								SitePointFiltering.Read(point),
								At(StalkMapLinear, R, C, liftSet, push, F, res, G, resPrime, φ)))
						stalk := d.Conjuncts(
							linear,
							"linearity",
							"representative formula")
						stalkHom, onGerms := stalk[0], stalk[1]
						zero := d.Have(
							"the image germ of s is zero",
							"«map»(i, «germ»(i, U, x, s)) = «target»(i).zero",
							By(
								object,
								at,
								vanishes,
								onGerms.At(U, x, s),
								targetModules,
								SitePointFiltering.Read(point),
								At(siteStalkZeroAt, R, C, liftSet, push, G, resPrime, U, x)))
						γ := d.TermAs[Set[Prod[A, Prod[Z, D]]]]("«germ»(i, U, x, s)")
						inStalk := d.Have(
							"s represents an element of the source stalk",
							"«germ»(i, U, x, s) ∈ «source»(i).carrier",
							By(object, at, vanishes, InSiteStalk.At(C, liftSet, push, F, res, γ)))
						injective := d.Have(
							"the map at i is injective",
							"injective_on(«source»(i).carrier, «map»(i))",
							By(at, injectiveStalks.At(i)))
						δ := d.TermAs[Set[Prod[A, Prod[Z, D]]]]("«source»(i).zero")
						d.Show(
							"injectivity identifies the source germ with zero",
							By(
								zero,
								inStalk,
								module_homomorphism.HomZero.Read(stalkHom),
								group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(stalkHom))),
								d.Unfolded(injective, functions.InjectiveOnDef).At(γ, δ)))
					}))
				c.Show(
					"conservativity and separatedness detect the zero section",
					By(given, object, vanishes, germs, At(StalksDetectZero, R, C, J, X, P, a, F, res, U, s)))
			}))
		b.Show(
			"a linear map sending only the zero section to zero is one-to-one",
			By(
				hom,
				onlyZero,
				module_homomorphism.ZeroKernelInjective.At(R, F.Apply(U), G.Apply(U), b.TermAs[Fun[D, E]]("φ(U)"))))
	}),
})}

// SectionLocallyInImage — If every germ of a section lifts under a
// presheaf map, the section lifts on a covering family.
var SectionLocallyInImage = sectionLocallyInImageThm{family.Add(registry.ProofEntry{
	Name: "SectionLocallyInImage",
	Key:  "prop_6cd87b065c2dab3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀s:E.",
		Hypotheses: []string{
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')",
			"site_sheaf_map(R, C, F, res, G, res', φ)",
			"U ∈ C.objects",
			"s ∈ G(U).carrier",
			"∀i:I. ∀x:Z. " +
				"    i ∈ X ∧ x ∈ P(i, U) ⇒ " +
				"    (∃γ:set(prod(A, prod(Z, D))). " +
				"        γ ∈ «source»(i).carrier ∧ «map»(i, γ) = «image germ»(i, U, x, s))",
		},
		Conclusion: "∃T:set(M). " +
			"    T ∈ J(U) ∧ " +
			"    (∀f:M. f ∈ T ⇒ (∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:I. site_stalk(C, P(i), a(i), F, res)"},
			{Name: "map", Text: "λi:I. site_stalk_map(C, P(i), a(i), λW:A. G(W).carrier, res', φ)"},
			{Name: "image germ", Text: "λi:I. site_germ(C, P(i), a(i), λW:A. G(W).carrier, res')"},
			{Name: "lifting arrows", Text: "{f:M | " +
				"    ∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)}"},
		},
	}, func(
		c *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		U *Expr[A],
		s *Expr[E],
		given Fact,
	) {
		assumptions := c.Conjuncts(
			given,
			"conservative points",
			"the source module presheaf",
			"the target module presheaf",
			"the presheaf map",
			"U is an object",
			"s is a section over U",
			"every germ of s lifts")
		conservative, sourceModules, targetModules, transfer :=
			assumptions[0], assumptions[1], assumptions[2], assumptions[3]
		object, section, germsLift := assumptions[4], assumptions[5], assumptions[6]
		eachPoint := ConservativePointsArePoints.Read(conservative).AsFact()
		natural := site.SheafMapNatural.Read(transfer).AsFact()
		sourceSections := c.Conjuncts(
			c.Unfolded(site.ModulePresheafSets.Read(sourceModules).AsFact(), site.SitePresheafDef),
			"C is a category",
			"restriction carries source sections to sections",
			"restriction along an identity changes nothing",
			"restriction along a composite is restriction in two steps")
		cat, carry := sourceSections[0], sourceSections[1]
		targetLaws := site.ReadPresheaf(c, site.ModulePresheafSets.Read(targetModules).AsFact())

		stable := c.Have(
			"a local lift restricts along any arrow",
			Statement{
				Binders: "∀f k:M.",
				Hypotheses: []string{
					"f ∈ C.morphisms",
					"C.target(f) = U",
					"k ∈ C.morphisms",
					"C.target(k) = C.source(f)",
					"∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)",
				},
				Conclusion: "∃v:D. " +
					"    v ∈ F(C.source(C.compose(f, k))).carrier ∧ " +
					"    φ(C.source(C.compose(f, k)), v) = res'(C.compose(f, k), s)",
			},
			Derive(func(d *Argument) {
				f, k := d.FixAs[M]("f"), d.FixAs[M]("k")
				morphisms := d.Assume()
				u, preimage := d.ObtainAs[D](
					"take a preimage of the first restriction",
					"∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)",
					By(morphisms))
				d.Take(res.Apply(k, u))
				d.Show(
					"the restriction of u lifts the double restriction of s",
					By(
						section,
						morphisms,
						preimage,
						carry.At(k, u),
						natural.At(k, u),
						targetLaws.TwoSteps.At(k, f, s),
						category.CompositeMorphism.Read(cat).AsFact().At(k, f)))
			}))
		pointLifts := c.Have(
			"the family of arrows with local lifts reaches every point lift",
			Statement{
				Binders:    "∀i:I. ∀x:Z.",
				Hypotheses: []string{"i ∈ X", "x ∈ P(i, U)"},
				Conclusion: "∃f:M. ∃y:Z. " +
					"    site_point_arrow(C, P(i), a(i), U, x, f, y) ∧ " +
					"    (∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s))",
			},
			Derive(func(d *Argument) {
				i, x := d.FixAs[I]("i"), d.FixAs[Z]("x")
				lift := d.Assume()
				Pi, ai := d.TermAs[Fun2[A, Z, Bool]]("P(i)"), d.TermAs[Fun2[M, Z, Z]]("a(i)")
				point := d.Have(
					"i gives a point",
					"site_point(C, J, P(i), a(i))",
					By(lift, eachPoint.At(i)))
				γ, preimage := d.ObtainAs[Set[Prod[A, Prod[Z, D]]]](
					"lift the target germ on the stalk",
					"∃γ:set(prod(A, prod(Z, D))). γ ∈ «source»(i).carrier ∧ «map»(i, γ) = «image germ»(i, U, x, s)",
					By(lift, germsLift.At(i, x)))
				f, y, v, found := d.Obtain3As[M, Z, D](
					"the preimage germ gives a lift on a pointed neighbourhood",
					"∃f:M. ∃y:Z. ∃v:D. "+
						"    site_point_arrow(C, P(i), a(i), U, x, f, y) ∧ "+
						"    v ∈ F(C.source(f)).carrier ∧ "+
						"    φ(C.source(f), v) = res'(f, s)",
					By(
						given,
						lift,
						SitePointFiltering.Read(point),
						preimage,
						At(stalkGermLocalImage, R, C, Pi, ai, F, res, G, resPrime, φ, U, x, s, γ)))
				exists := d.Have(
					"the restriction has a section lift",
					"∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)",
					Witness(v),
					By(found))
				d.Take(f)
				d.Take(y)
				d.Show(
					"this neighbourhood has a section lift",
					By(found, exists))
			}))
		coverStable := c.Have(
			"the lifting arrows are stable under restriction",
			Statement{
				Binders: "∀f k:M.",
				Hypotheses: []string{
					"f ∈ «lifting arrows»",
					"f ∈ C.morphisms",
					"C.target(f) = U",
					"k ∈ C.morphisms",
					"C.target(k) = C.source(f)",
				},
				Conclusion: "C.compose(f, k) ∈ «lifting arrows»",
			},
			BySets(stable))
		goodLifts := c.Have(
			"the lifting arrows reach every point lift",
			Statement{
				Binders:    "∀i:I. ∀x:Z.",
				Hypotheses: []string{"i ∈ X", "x ∈ P(i, U)"},
				Conclusion: "∃f:M. ∃y:Z. f ∈ «lifting arrows» ∧ site_point_arrow(C, P(i), a(i), U, x, f, y)",
			},
			BySets(pointLifts))
		c.Show(
			"conservativity gives a covering family on which s lifts",
			BySets(
				conservative,
				object,
				coverStable,
				goodLifts,
				At(ConservativePointCover, C, J, X, P, a, U, c.TermAs[Set[M]]("«lifting arrows»"))))
	}),
})}

// stalksSurjectiveIffLocal — For conservative points, local surjectivity
// of a presheaf map is equivalent to surjectivity of its stalk maps.
var stalksSurjectiveIffLocal = stalksSurjectiveIffLocalThm{family.Add(registry.ProofEntry{
	Name: "stalksSurjectiveIffLocal",
	Key:  "prop_21c15cd06f856251",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E).",
		Hypotheses: []string{
			"coverage(C, J)", "conservative_points(C, J, X, P, a)", "module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')", "site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "(∀U:A. ∀s:E. " +
			"    U ∈ C.objects ∧ s ∈ G(U).carrier ⇒ " +
			"    (∃T:set(M). " +
			"        T ∈ J(U) ∧ " +
			"        (∀f:M. f ∈ T ⇒ (∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s))))) ⇔ " +
			"(∀i:I. i ∈ X ⇒ image(«map»(i), «source»(i).carrier) = «target»(i).carrier)",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:I. site_stalk(C, P(i), a(i), F, res)"},
			{Name: "target", Text: "λi:I. site_stalk(C, P(i), a(i), G, res')"},
			{Name: "map", Text: "λi:I. site_stalk_map(C, P(i), a(i), λW:A. G(W).carrier, res', φ)"},
			{Name: "germ", Text: "λi:I. site_germ(C, P(i), a(i), λW:A. F(W).carrier, res)"},
			{Name: "image germ", Text: "λi:I. site_germ(C, P(i), a(i), λW:A. G(W).carrier, res')"},
		},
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
		G *Arrow[A, ModuleOps[B, E]],
		resPrime *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"coverage",
			"conservative points",
			"the source presheaf",
			"the target presheaf",
			"the presheaf map")
		coverage, conservative, targetModules := facts[0], facts[1], facts[3]
		covers := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the category",
			"covering arrows",
			"identities cover",
			"pullback of coverings",
			"composite coverings")
		cat, arrowsInto := covers[0], covers[1]
		eachPoint := ConservativePointsArePoints.Read(conservative).AsFact()
		targetCarriers := site.ModulePresheafSets.Read(targetModules).AsFact()
		b.Iff()
		b.Forward(
			"locally surjective maps are surjective on every stalk",
			func(c *Argument, local Fact) {
				i := c.FixAs[I]("i")
				inX := c.Assume()
				Pi := c.TermAs[Fun2[A, Z, Bool]]("P(i)")
				ai := c.TermAs[Fun2[M, Z, Z]]("a(i)")
				point := c.Have(
					"i determines a point",
					"site_point(C, J, P(i), a(i))",
					By(inX, eachPoint.At(i)))
				coversReach := SitePointCovers.Read(point).AsFact()
				out := c.Have(
					"the stalk map is linear and acts on representatives",
					"module_homomorphism(R, «source»(i), «target»(i), «map»(i)) ∧ "+
						"(∀U:A. ∀x:Z. ∀s:D. "+
						"    U ∈ C.objects ∧ x ∈ P(i, U) ∧ s ∈ F(U).carrier ⇒ "+
						"    «map»(i, «germ»(i, U, x, s)) = «image germ»(i, U, x, φ(U, s)))",
					By(given, SitePointFiltering.Read(point), At(StalkMapLinear, R, C, Pi, ai, F, res, G, resPrime, φ)))
				formula := c.Conjuncts(
					out,
					"the linear stalk map",
					"its formula")
				stalkHom, onGerms := formula[0], formula[1]
				on := c.Have(
					"every target germ has a source preimage",
					Statement{
						Binders:    "∀δ:set(prod(A, prod(Z, E))).",
						Hypotheses: []string{"δ ∈ «target»(i).carrier"},
						Conclusion: "∃γ:set(prod(A, prod(Z, D))). γ ∈ «source»(i).carrier ∧ «map»(i, γ) = δ",
					},
					Derive(func(d *Argument) {
						δ := d.FixAs[Set[Prod[A, Prod[Z, E]]]]("δ")
						U, x, s, rep := d.Obtain3As[A, Z, E](
							"represent the target germ",
							"∃U:A. ∃x:Z. ∃s:E. δ = «image germ»(i, U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(i, U) ∧ s ∈ G(U).carrier",
							By(d.Assume(), InSiteStalk.At(C, Pi, ai, G, resPrime, δ)))
						T, cover := d.ObtainAs[Set[M]](
							"choose a covering family over which s lifts",
							"∃T:set(M). "+
								"    T ∈ J(U) ∧ "+
								"    (∀f:M. f ∈ T ⇒ (∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)))",
							By(rep, local.At(U, s)))
						coverData := d.Conjuncts(
							cover,
							"T covers U",
							"s lifts over every member")
						covering, liftsOver := coverData[0], coverData[1]
						f, y, lift := d.Obtain2As[M, Z](
							"one covering member reaches the lift x",
							"∃f:M. ∃y:Z. f ∈ T ∧ y ∈ P(i, C.source(f)) ∧ a(i, f, y) = x",
							By(rep, covering, coversReach.At(U, T, x)))
						fData := d.Have(
							"the covering member is a morphism into U from an object",
							"f ∈ C.morphisms ∧ C.target(f) = U ∧ C.source(f) ∈ C.objects",
							By(rep, lift, covering, arrowsInto.At(U, T, f), category.MorphismEnds.Read(cat).AsFact().At(f)))
						u, section := d.ObtainAs[D](
							"take a section mapping to the restriction of s",
							"∃u:D. u ∈ F(C.source(f)).carrier ∧ φ(C.source(f), u) = res'(f, s)",
							By(lift, liftsOver.At(f)))
						V := d.TermAs[A]("C.source(f)")
						γ := d.TermAs[Set[Prod[A, Prod[Z, D]]]]("«germ»(i, C.source(f), y, u)")
						keeps := d.Have(
							"the target section has the same germ after restriction",
							"«image germ»(i, U, x, s) = «image germ»(i, C.source(f), y, res'(f, s))",
							By(
								rep,
								fData,
								lift,
								SitePointFiltering.Read(point),
								targetCarriers,
								SiteGermRestrict.At(C, Pi, ai,
									d.TermAs[Fun2[A, E, Bool]]("λW:A. G(W).carrier"), resPrime, f, y, s)))
						d.Take(γ)
						d.Show(
							"the germ of the lifted section maps to δ",
							By(rep, fData, lift, section, keeps, InSiteStalk.At(C, Pi, ai, F, res, γ), onGerms.At(V, y, u)))
					}))
				c.Do(Simp(Fwd(set_basic.Extension)))
				δ := c.FixAs[Set[Prod[A, Prod[Z, E]]]]("δ")
				inImage := set_basic.InImage.At(
					c.TermAs[Fun[Set[Prod[A, Prod[Z, D]]], Set[Prod[A, Prod[Z, E]]]]]("«map»(i)"),
					c.TermAs[Set[Set[Prod[A, Prod[Z, D]]]]]("«source»(i).carrier"),
					δ)
				c.Iff()
				c.Forward(
					"a source germ maps to the target carrier",
					func(d *Argument, member Fact) {
						γ, pre := d.ObtainAs[Set[Prod[A, Prod[Z, D]]]](
							"take a source preimage",
							"∃γ:set(prod(A, prod(Z, D))). γ ∈ «source»(i).carrier ∧ «map»(i, γ) = δ",
							By(member, inImage))
						d.Show(
							"the map takes source elements into the target",
							By(pre, module_homomorphism.HomIn.Read(stalkHom).AsFact().At(γ)))
					})
				c.Backward(
					"every target germ has a source preimage",
					func(d *Argument, member Fact) {
						d.Show(
							"the preimage witnesses membership in the image",
							By(member, on.At(δ), inImage))
					})
			})
		b.Backward(
			"surjectivity on stalks implies local surjectivity",
			func(c *Argument, stalks Fact) {
				U, s := c.FixAs[A]("U"), c.FixAs[E]("s")
				at := c.Assume()
				preimages := c.Have(
					"every germ of s lifts",
					Statement{
						Binders:    "∀i:I. ∀x:Z.",
						Hypotheses: []string{"i ∈ X", "x ∈ P(i, U)"},
						Conclusion: "∃γ:set(prod(A, prod(Z, D))). " +
							"    γ ∈ «source»(i).carrier ∧ «map»(i, γ) = «image germ»(i, U, x, s)",
					},
					Derive(func(d *Argument) {
						i := d.FixAs[I]("i")
						d.FixAs[Z]("x")
						lift := d.Assume()
						Pi, ai := d.TermAs[Fun2[A, Z, Bool]]("P(i)"), d.TermAs[Fun2[M, Z, Z]]("a(i)")
						δ := d.TermAs[Set[Prod[A, Prod[Z, E]]]]("«image germ»(i, U, x, s)")
						targetGerm := d.Have(
							"the section s defines a germ in the target carrier",
							"«image germ»(i, U, x, s) ∈ «target»(i).carrier",
							By(at, lift, InSiteStalk.At(C, Pi, ai, G, resPrime, δ)))
						equal := d.Have(
							"the image equals the target carrier",
							"image(«map»(i), «source»(i).carrier) = «target»(i).carrier",
							By(lift, stalks.At(i)))
						inside := d.Have(
							"the target germ belongs to the image of the stalk map",
							"«image germ»(i, U, x, s) ∈ image(«map»(i), «source»(i).carrier)",
							equal.Rw(),
							By(targetGerm))
						γ, pre := d.ObtainAs[Set[Prod[A, Prod[Z, D]]]](
							"membership in the image supplies a preimage",
							"∃γ:set(prod(A, prod(Z, D))). «image germ»(i, U, x, s) = «map»(i, γ) ∧ γ ∈ «source»(i).carrier",
							By(
								inside,
								set_basic.InImage.At(
									d.TermAs[Fun[Set[Prod[A, Prod[Z, D]]], Set[Prod[A, Prod[Z, E]]]]]("«map»(i)"),
									d.TermAs[Set[Set[Prod[A, Prod[Z, D]]]]]("«source»(i).carrier"), δ)))
						d.Take(γ)
						d.Show(
							"the chosen germ is a preimage",
							By(pre))
					}))
				c.Show(
					"the stalk preimages yield a covering family of local lifts",
					By(given, at, preimages, At(SectionLocallyInImage, R, C, J, X, P, a, F, res, G, resPrime, φ, U, s)))
			})
	}),
})}

// middleExactOnObjects uses conservative points and sheaf gluing to
// recover objectwise exactness from exactness on stalks.
var middleExactOnObjects = middleExactOnObjectsThm{family.Add(registry.ProofEntry{
	Name: "middleExactOnObjects",
	Key:  "prop_31f31625bbbeb08a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F', res')",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
			"∀V:A. V ∈ C.objects ⇒ injective_on(F'(V).carrier, i(V))",
			"∀k:I. " +
				"    k ∈ X ⇒ " +
				"    exact_at(«last»(k).zero, " +
				"        «first»(k).carrier, " +
				"        «middle»(k).carrier, " +
				"        «inclusion»(k), " +
				"        «projection»(k))",
			"U ∈ C.objects",
		},
		Conclusion: "exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))",
		Abbrev: Abbrev{
			{Name: "first", Text: "λk:I. site_stalk(C, P(k), a(k), F', res')"},
			{Name: "middle", Text: "λk:I. site_stalk(C, P(k), a(k), F, res)"},
			{Name: "last", Text: "λk:I. site_stalk(C, P(k), a(k), F'', res'')"},
			{Name: "inclusion", Text: "λk:I. site_stalk_map(C, P(k), a(k), λW:A. F(W).carrier, res, i)"},
			{Name: "projection", Text: "λk:I. site_stalk_map(C, P(k), a(k), λW:A. F''(W).carrier, res'', p)"},
			{Name: "first germ", Text: "λk:I. site_germ(C, P(k), a(k), λW:A. F'(W).carrier, res')"},
			{Name: "middle germ", Text: "λk:I. site_germ(C, P(k), a(k), λW:A. F(W).carrier, res)"},
			{Name: "last germ", Text: "λk:I. site_germ(C, P(k), a(k), λW:A. F''(W).carrier, res'')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDouble *Arrow[A, ModuleOps[B, H]],
		resDouble *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"coverage",
			"conservative points",
			"the source sheaf",
			"the middle sheaf",
			"the last sheaf",
			"the first map",
			"the second map",
			"objectwise injectivity",
			"exactness on stalks",
			"U is an object")
		coverage, conservative, firstSheaf, middleSheaf := facts[0], facts[1], facts[2], facts[3]
		lastSheaf, firstMap, secondMap := facts[4], facts[5], facts[6]
		injectiveSections, exactStalks, object := facts[7], facts[8], facts[9]
		eachPoint := ConservativePointsArePoints.Read(conservative).AsFact()
		first := b.Conjuncts(
			b.Unfolded(firstSheaf, site.ModuleSiteSheafDef),
			"the first presheaf",
			"the first carrier sheaf")
		middle := b.Conjuncts(
			b.Unfolded(middleSheaf, site.ModuleSiteSheafDef),
			"the middle presheaf",
			"the middle carrier sheaf")
		last := b.Conjuncts(
			b.Unfolded(lastSheaf, site.ModuleSiteSheafDef),
			"the last presheaf",
			"the last carrier sheaf")
		firstPresheaf, middlePresheaf, lastPresheaf := first[0], middle[0], last[0]
		iLinear := site.SheafMapLinear.Read(firstMap).AsFact()
		pLinear := site.SheafMapLinear.Read(secondMap).AsFact()
		iU := b.Have(
			"i at U is linear",
			"module_homomorphism(R, F'(U), F(U), i(U))",
			By(object, iLinear.At(U)))
		pU := b.Have(
			"p at U is linear",
			"module_homomorphism(R, F(U), F''(U), p(U))",
			By(object, pLinear.At(U)))
		iAt := b.Have(
			"the induced inclusions act on representatives",
			Statement{
				Binders:    "∀k:I. ∀x:Z. ∀s:D.",
				Hypotheses: []string{"k ∈ X", "x ∈ P(k, U)", "s ∈ F'(U).carrier"},
				Conclusion: "«inclusion»(k, «first germ»(k, U, x, s)) = «middle germ»(k, U, x, i(U, s))",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[I]("k")
				pIndex := c.TermAs[Fun2[A, Z, Bool]]("P(k)")
				aIndex := c.TermAs[Fun2[M, Z, Z]]("a(k)")
				c.FixAs[Z]("x")
				c.FixAs[D]("s")
				in := c.Assume()
				point := c.Have(
					"k gives a point",
					"site_point(C, J, P(k), a(k))",
					By(in, eachPoint.At(k)))
				c.Show(
					"compute the map on the germ",
					By(
						in,
						SitePointFiltering.Read(point),
						object,
						firstPresheaf,
						middlePresheaf,
						firstMap,
						At(StalkMapLinear, R, C, pIndex, aIndex, FPrime, resPrime, F, res, i)))
			}))
		pAt := b.Have(
			"the induced projections act on representatives",
			Statement{
				Binders:    "∀k:I. ∀x:Z. ∀t:E.",
				Hypotheses: []string{"k ∈ X", "x ∈ P(k, U)", "t ∈ F(U).carrier"},
				Conclusion: "«projection»(k, «middle germ»(k, U, x, t)) = «last germ»(k, U, x, p(U, t))",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[I]("k")
				pIndex := c.TermAs[Fun2[A, Z, Bool]]("P(k)")
				aIndex := c.TermAs[Fun2[M, Z, Z]]("a(k)")
				c.FixAs[Z]("x")
				c.FixAs[E]("t")
				in := c.Assume()
				point := c.Have(
					"k gives a point",
					"site_point(C, J, P(k), a(k))",
					By(in, eachPoint.At(k)))
				c.Show(
					"compute the map on the germ",
					By(
						in,
						SitePointFiltering.Read(point),
						object,
						middlePresheaf,
						lastPresheaf,
						secondMap,
						At(StalkMapLinear, R, C, pIndex, aIndex, F, res, FDouble, resDouble, p)))
			}))

		kills := b.Have(
			"the composite vanishes on sections of the first sheaf",
			"∀s:D. s ∈ F'(U).carrier ⇒ i(U, s) ∈ F(U).carrier ∧ p(U, i(U, s)) = F''(U).zero",
			Derive(func(c *Argument) {
				s := c.FixAs[D]("s")
				in := c.Assume()
				t := c.TermAs[E]("i(U, s)")
				v := c.TermAs[H]("p(U, i(U, s))")
				mapped := c.Have(
					"both maps take sections to sections",
					"i(U, s) ∈ F(U).carrier ∧ p(U, i(U, s)) ∈ F''(U).carrier",
					By(
						in,
						module_homomorphism.HomIn.Read(iU).AsFact().At(s),
						module_homomorphism.HomIn.Read(pU).AsFact().At(t)))
				allZero := c.Have(
					"all germs of the composite are zero",
					"∀k:I. ∀x:Z. k ∈ X ∧ x ∈ P(k, U) ⇒ «last germ»(k, U, x, p(U, i(U, s))) = «last»(k).zero",
					Derive(func(d *Argument) {
						k, x := d.FixAs[I]("k"), d.FixAs[Z]("x")
						lift := d.Assume()
						γ := d.TermAs[Set[Prod[A, Prod[Z, D]]]]("«first germ»(k, U, x, s)")
						member := d.Have(
							"the input germ is in the first stalk",
							"«first germ»(k, U, x, s) ∈ «first»(k).carrier",
							By(
								object,
								lift,
								in,
								InSiteStalk.At(C, d.TermAs[Fun2[A, Z, Bool]]("P(k)"),
									d.TermAs[Fun2[M, Z, Z]]("a(k)"), FPrime, resPrime, γ)))
						vanishes, _ := readExactStalkWitnesses(d, k, lift, exactStalks)
						composite := d.Have(
							"the stalk composite kills the first germ",
							"«projection»(k, «inclusion»(k, «first germ»(k, U, x, s))) = «last»(k).zero",
							By(member, vanishes.At(γ)))
						d.Show(
							"use vanishing of the stalk composite on that germ",
							By(in, mapped, lift, composite, iAt.At(k, x, s), pAt.At(k, x, t)))
					}))
				c.Show(
					"conservative points detect the zero section",
					By(
						object,
						mapped,
						allZero,
						coverage,
						conservative,
						lastSheaf,
						At(StalksDetectZero, R, C, J, X, P, a, FDouble, resDouble, U, v)))
			}))
		preimages := b.Have(
			"a kernel section has a preimage",
			"∀t:E. t ∈ F(U).carrier ∧ p(U, t) = F''(U).zero ⇒ (∃s:D. s ∈ F'(U).carrier ∧ i(U, s) = t)",
			Derive(func(c *Argument) {
				t := c.FixAs[E]("t")
				in := c.Assume()
				lifts := c.Have(
					"each germ of t is in the image of the first stalk",
					Statement{
						Binders:    "∀k:I. ∀x:Z.",
						Hypotheses: []string{"k ∈ X", "x ∈ P(k, U)"},
						Conclusion: "∃γ:set(prod(A, prod(Z, D))). " +
							"    γ ∈ «first»(k).carrier ∧ «inclusion»(k, γ) = «middle germ»(k, U, x, t)",
					},
					Derive(func(d *Argument) {
						k, x := d.FixAs[I]("k"), d.FixAs[Z]("x")
						lift := d.Assume()
						pIndex, aIndex := d.TermAs[Fun2[A, Z, Bool]]("P(k)"), d.TermAs[Fun2[M, Z, Z]]("a(k)")
						δ := d.TermAs[Set[Prod[A, Prod[Z, E]]]]("«middle germ»(k, U, x, t)")
						point := d.Have(
							"the lift lies in a point",
							"site_point(C, J, P(k), a(k))",
							By(lift, eachPoint.At(k)))
						member := d.Have(
							"the section defines an element of the kernel on the stalk",
							"«middle germ»(k, U, x, t) ∈ «middle»(k).carrier ∧ "+
								"«projection»(k, «middle germ»(k, U, x, t)) = «last»(k).zero",
							By(
								Normalized,
								object,
								in,
								lift,
								SitePointFiltering.Read(point),
								lastPresheaf,
								pAt.At(k, x, t),
								InSiteStalk.At(C, pIndex, aIndex, F, res, δ),
								At(siteStalkZeroAt, R, C, pIndex, aIndex, FDouble, resDouble, U, x)))
						_, preimage := readExactStalkWitnesses(d, k, lift, exactStalks)
						d.Show(
							"the kernel witness condition supplies a preimage",
							By(member, preimage.At(δ)))
					}))
				T, cover := c.ObtainAs[Set[M]](
					"take a covering family of local preimages",
					"∃T:set(M). "+
						"    T ∈ J(U) ∧ "+
						"    (∀f:M. f ∈ T ⇒ (∃s:D. s ∈ F'(C.source(f)).carrier ∧ i(C.source(f), s) = res(f, t)))",
					By(
						object,
						in,
						lifts,
						conservative,
						firstPresheaf,
						middlePresheaf,
						firstMap,
						At(SectionLocallyInImage, R, C, J, X, P, a, FPrime, resPrime, F, res, i, U, t)))
				c.Show(
					"glue the local preimages by injectivity",
					By(
						object,
						in,
						cover,
						coverage,
						firstSheaf,
						middleSheaf,
						firstMap,
						injectiveSections,
						At(site.GlueSectionPreimages, R, C, J, FPrime, resPrime, F, res, i, U, t, T)))
			}))
		b.Show(
			"the objectwise witness conditions are exactness",
			By(
				kills,
				preimages,
				At(
					module_homomorphism.ExactAtElementwise,
					b.TermAs[H]("F''(U).zero"),
					b.TermAs[Set[D]]("F'(U).carrier"),
					b.TermAs[Set[E]]("F(U).carrier"),
					b.TermAs[Fun[D, E]]("i(U)"),
					b.TermAs[Fun[E, H]]("p(U)"))))
	}),
})}

// readExactStalkWitnesses reads middle exactness on the stalk at k element by
// element: the composite of the stalk maps vanishes, and every germ the
// projection kills has a preimage.
func readExactStalkWitnesses(a *Argument, k *Expr[I], lift, exact Fact) (vanishes, preimage Fact) {
	at := a.Have(
		"the sequence at k is exact",
		"exact_at(«last»(k).zero, "+
			"    «first»(k).carrier, "+
			"    «middle»(k).carrier, "+
			"    «inclusion»(k), "+
			"    «projection»(k))",
		By(lift, exact.At(k)))
	parts := a.Conjuncts(
		a.Simplified(at, Fwd(module_homomorphism.ExactAtElementwise)),
		"the inclusion lands in the middle stalk",
		"the stalk composite vanishes",
		"each kernel member has a preimage")
	return parts[1], parts[2]
}
