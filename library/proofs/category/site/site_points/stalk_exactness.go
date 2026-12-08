// Exactness at a single point: the stalks of a short exact sequence of
// sheaves at any point of the site form a short exact sequence of modules.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ShortExactOnStalks — at a point of a site, the stalks of a short exact
// sequence of sheaves of modules form a short exact sequence: injectivity and
// exactness in the middle pass to the stalks on representatives, and a germ of
// the last sheaf lifts because the covering family over which its section
// lifts reaches the point.
var ShortExactOnStalks = shortExactOnStalksThm{family.Add(registry.ProofEntry{
	Name: "ShortExactOnStalks",
	Key:  "prop_bae97218e8b6df92",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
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
			"coverage(C, J)",
			"site_point(C, J, P, a)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
		},
		Conclusion: "short_exact_modules(R, «first», «middle», «last», «inclusion», «projection»)",
		Abbrev: Abbrev{
			{Name: "first", Text: "site_stalk(C, P, a, F', res')"},
			{Name: "middle", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "last", Text: "site_stalk(C, P, a, F'', res'')"},
			{Name: "inclusion", Text: "site_stalk_map(C, P, a, λW:A. F(W).carrier, res, i)"},
			{Name: "projection", Text: "site_stalk_map(C, P, a, λW:A. F''(W).carrier, res'', p)"},
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
			{Name: "lastGerm", Text: "site_germ(C, P, a, λW:A. F''(W).carrier, res'')"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		P *Arrow[A, Set[Z]],
		a *Arrow2[M, Z, Z],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDouble *Arrow[A, ModuleOps[B, H]],
		resDouble *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		coverage, point, exact Fact,
	) {
		covers := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the category",
			"covering arrows",
			"identities cover",
			"pullback of coverings",
			"composite coverings")
		cat, arrowsInto := covers[0], covers[1]
		laws := b.Conjuncts(
			b.Unfolded(exact, site.SiteShortExactDef),
			"the first sheaf",
			"the middle sheaf",
			"the last sheaf",
			"the first map",
			"the second map",
			"objectwise left exactness",
			"local surjectivity")
		firstMap, secondMap, leftExact, locallyOnto := laws[3], laws[4], laws[5], laws[6]
		firstPresheaf := b.Conjuncts(
			b.Unfolded(laws[0], site.ModuleSiteSheafDef),
			"the first presheaf",
			"the first carrier sheaf")[0]
		middlePresheaf := b.Conjuncts(
			b.Unfolded(laws[1], site.ModuleSiteSheafDef),
			"the middle presheaf",
			"the middle carrier sheaf")[0]
		lastPresheaf := b.Conjuncts(
			b.Unfolded(laws[2], site.ModuleSiteSheafDef),
			"the last presheaf",
			"the last carrier sheaf")[0]
		filtering := SitePointFiltering.Read(point)
		injective := b.Have(
			"the first map is injective over every object",
			"∀U:A. U ∈ C.objects ⇒ injective_on(F'(U).carrier, i(U))",
			By(leftExact))
		exactAt := b.Have(
			"the sequence is exact in the middle over every object",
			"∀U:A. U ∈ C.objects ⇒ exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))",
			By(leftExact))
		inj := b.Have(
			"the inclusion is injective on the stalk",
			"injective_on(«first».carrier, «inclusion»)",
			By(
				filtering,
				firstPresheaf,
				middlePresheaf,
				firstMap,
				injective,
				At(stalkMapInjective, R, C, P, a, FPrime, resPrime, F, res, i)))
		maps := b.Have(
			"the maps of stalks are linear, the projection acting on representatives",
			"module_homomorphism(R, «first», «middle», «inclusion») ∧ "+
				"module_homomorphism(R, «middle», «last», «projection») ∧ "+
				"(∀U:A. ∀x:Z. ∀s:E. "+
				"    U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier ⇒ "+
				"    «projection»(«germ»(U, x, s)) = «lastGerm»(U, x, p(U, s)))",
			By(
				filtering,
				firstPresheaf,
				middlePresheaf,
				lastPresheaf,
				firstMap,
				secondMap,
				At(StalkMapLinear, R, C, P, a, FPrime, resPrime, F, res, i),
				At(StalkMapLinear, R, C, P, a, F, res, FDouble, resDouble, p)))
		linear := b.Conjuncts(
			maps,
			"the inclusion is linear",
			"the projection is linear",
			"the projection on germs")
		mid := b.Have(
			"the sequence is exact in the middle at the stalk",
			"exact_at(«last».zero, «first».carrier, «middle».carrier, «inclusion», «projection»)",
			By(
				filtering,
				firstPresheaf,
				middlePresheaf,
				lastPresheaf,
				firstMap,
				secondMap,
				exactAt,
				At(middleExactOnStalk, R, C, P, a, FPrime, resPrime, F, res, FDouble, resDouble, i, p)))
		lastCarriers := site.ModulePresheafSets.Read(lastPresheaf).AsFact()
		preimage := b.Have(
			"every germ of the last sheaf has a preimage",
			Statement{
				Binders:    "∀δ:set(prod(A, prod(Z, H))).",
				Hypotheses: []string{"δ ∈ «last».carrier"},
				Conclusion: "∃γ:set(prod(A, prod(Z, E))). γ ∈ «middle».carrier ∧ «projection»(γ) = δ",
			},
			Derive(func(c *Argument) {
				δ := c.FixAs[Set[Prod[A, Prod[Z, H]]]]("δ")
				U, x, s, rep := c.Obtain3As[A, Z, H](
					"represent the germ by a section",
					"∃U:A. ∃x:Z. ∃s:H. δ = «lastGerm»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F''(U).carrier",
					By(c.Assume(), InSiteStalk.At(C, P, a, FDouble, resDouble, δ)))
				T, cover := c.ObtainAs[Set[M]](
					"choose a covering family over which s lifts",
					"∃T:set(M). "+
						"    T ∈ J(U) ∧ "+
						"    (∀f:M. f ∈ T ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s)))",
					By(rep, locallyOnto.At(U, s)))
				coverData := c.Conjuncts(
					cover,
					"T covers U",
					"s lifts over every member")
				covering, liftsOver := coverData[0], coverData[1]
				f, y, lift := c.Obtain2As[M, Z](
					"a member of the covering family reaches the lift x",
					"∃f:M. ∃y:Z. f ∈ T ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
					By(rep, covering, SitePointCovers.Read(point).AsFact().At(U, T, x)))
				fData := c.Have(
					"the covering member is a morphism into U from an object",
					"f ∈ C.morphisms ∧ C.target(f) = U ∧ C.source(f) ∈ C.objects",
					By(rep, lift, covering, arrowsInto.At(U, T, f), category.MorphismEnds.Read(cat).AsFact().At(f)))
				u, section := c.ObtainAs[E](
					"take a section mapping to the restriction of s",
					"∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s)",
					By(lift, liftsOver.At(f)))
				γ := c.TermAs[Set[Prod[A, Prod[Z, E]]]]("«germ»(C.source(f), y, u)")
				keeps := c.Have(
					"the section of the last sheaf keeps its germ under restriction",
					"«lastGerm»(U, x, s) = «lastGerm»(C.source(f), y, res''(f, s))",
					By(
						rep,
						fData,
						lift,
						filtering,
						lastCarriers,
						SiteGermRestrict.At(
							C, P, a, c.TermAs[Fun2[A, H, Bool]]("λW:A. F''(W).carrier"), resDouble, f, y, s)))
				c.Take(γ)
				c.Show(
					"the germ of the lifted section maps to δ",
					By(
						rep,
						fData,
						lift,
						section,
						keeps,
						InSiteStalk.At(C, P, a, F, res, γ),
						linear[2].At(c.TermAs[A]("C.source(f)"), y, u)))
			}))
		onto := b.Have(
			"the projection maps the middle stalk onto the last",
			"image(«projection», «middle».carrier) = «last».carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				δ := c.FixAs[Set[Prod[A, Prod[Z, H]]]]("δ")
				inImage := set_basic.InImage.At(
					c.TermAs[Fun[Set[Prod[A, Prod[Z, E]]], Set[Prod[A, Prod[Z, H]]]]]("«projection»"),
					c.TermAs[Set[Set[Prod[A, Prod[Z, E]]]]]("«middle».carrier"),
					δ)
				c.Iff()
				c.Forward(
					"the image of a middle germ is a germ of the last sheaf",
					func(d *Argument, member Fact) {
						γ, pre := d.ObtainAs[Set[Prod[A, Prod[Z, E]]]](
							"take a middle germ mapping to δ",
							"∃γ:set(prod(A, prod(Z, E))). γ ∈ «middle».carrier ∧ «projection»(γ) = δ",
							By(member, inImage))
						d.Show(
							"the linear projection lands in the last stalk",
							By(pre, module_homomorphism.HomIn.Read(linear[1]).AsFact().At(γ)))
					})
				c.Backward(
					"every germ of the last sheaf is in the image",
					func(d *Argument, member Fact) {
						d.Show(
							"the preimage witnesses membership in the image",
							By(member, preimage.At(δ), inImage))
					})
			}))
		b.Show(
			"the stalk sequence is short exact",
			Simp(Fwd(module_homomorphism.ShortExactModules)),
			By(linear[0], linear[1], inj, mid, onto))
	}),
})}
