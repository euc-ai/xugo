package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// ExactIffStalks — With a conservative family of points, a sequence of
// sheaves of modules is short exact exactly when it is short exact on the
// stalk at every point: left exactness and local surjectivity pass to the
// stalks on representatives, and come back because a section with zero germs
// is zero on a covering family, local preimages glue, and covering families
// reach every lift.
var ExactIffStalks = exactIffStalksThm{family.Add(registry.ProofEntry{
	Name: "ExactIffStalks",
	Key:  "prop_aea6fb8d97037f8f",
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
			"∀p:(A → E → H).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_sheaf(R, C, J, F', res')",
			"module_site_sheaf(R, C, J, F, res)",
			"module_site_sheaf(R, C, J, F'', res'')",
			"site_sheaf_map(R, C, F', res', F, res, i)",
			"site_sheaf_map(R, C, F, res, F'', res'', p)",
		},
		Conclusion: "site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p) ⇔ " +
			"(∀k:I. " +
			"    k ∈ X ⇒ " +
			"    short_exact_modules(R, «first»(k), «middle»(k), «last»(k), «inclusion»(k), «projection»(k)))",
		Abbrev: Abbrev{
			{Name: "first", Text: "λk:I. site_stalk(C, P(k), a(k), F', res')"},
			{Name: "middle", Text: "λk:I. site_stalk(C, P(k), a(k), F, res)"},
			{Name: "last", Text: "λk:I. site_stalk(C, P(k), a(k), F'', res'')"},
			{Name: "inclusion", Text: "λk:I. site_stalk_map(C, P(k), a(k), λW:A. F(W).carrier, res, i)"},
			{Name: "projection", Text: "λk:I. site_stalk_map(C, P(k), a(k), λW:A. F''(W).carrier, res'', p)"},
			{Name: "local surjectivity", Text: "∀U:A. ∀s:H. " +
				"    U ∈ C.objects ∧ s ∈ F''(U).carrier ⇒ " +
				"    (∃T:set(M). " +
				"        T ∈ J(U) ∧ " +
				"        (∀f:M. f ∈ T ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s))))"},
			{Name: "surjective stalks", Text: "∀k:I. " +
				"    k ∈ X ⇒ image(«projection»(k), «middle»(k).carrier) = «last»(k).carrier"},
			{Name: "injective stalks", Text: "∀k:I. k ∈ X ⇒ injective_on(«first»(k).carrier, «inclusion»(k))"},
			{Name: "exact stalks", Text: "∀k:I. " +
				"    k ∈ X ⇒ " +
				"    exact_at(«last»(k).zero, " +
				"        «first»(k).carrier, " +
				"        «middle»(k).carrier, " +
				"        «inclusion»(k), " +
				"        «projection»(k))"},
			{Name: "injective sections", Text: "∀U:A. U ∈ C.objects ⇒ injective_on(F'(U).carrier, i(U))"},
			{Name: "exact sections", Text: "∀U:A. " +
				"    U ∈ C.objects ⇒ exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))"},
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
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the coverage",
			"conservative points",
			"the first sheaf",
			"the middle sheaf",
			"the last sheaf",
			"the first map",
			"the second map")
		coverage, conservative, firstSheaf, middleSheaf := facts[0], facts[1], facts[2], facts[3]
		lastSheaf, firstMap, secondMap := facts[4], facts[5], facts[6]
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
		onto := b.Have(
			"surjectivity is local",
			"«local surjectivity» ⇔ «surjective stalks»",
			By(
				coverage,
				conservative,
				middlePresheaf,
				lastPresheaf,
				secondMap,
				At(stalksSurjectiveIffLocal, R, C, J, X, P, a, F, res, FDouble, resDouble, p)))
		b.Iff()
		b.Forward(
			"short exactness passes to stalks",
			func(c *Argument, exact Fact) {
				laws := c.Conjuncts(
					c.Unfolded(exact, site.SiteShortExactDef),
					"the first sheaf",
					"the middle sheaf",
					"the last sheaf",
					"the first map",
					"the second map",
					"objectwise left exactness",
					"local surjectivity")
				leftExact, locallyOnto := laws[5], laws[6]
				injective := c.Have(
					"the first map is objectwise injective",
					"«injective sections»",
					By(leftExact))
				exactAt := c.Have(
					"the sequence is objectwise exact in the middle",
					"«exact sections»",
					By(leftExact))
				surj := c.Have(
					"the projection is onto on every stalk",
					"«surjective stalks»",
					By(onto, locallyOnto))
				k := c.FixAs[I]("k")
				in := c.Assume()
				pIndex, aIndex := c.TermAs[Fun2[A, Z, Bool]]("P(k)"), c.TermAs[Fun2[M, Z, Z]]("a(k)")
				point := c.Have(
					"k determines a point",
					"site_point(C, J, P(k), a(k))",
					By(in, eachPoint.At(k)))
				inj := c.Have(
					"the inclusion is injective on the stalk",
					"injective_on(«first»(k).carrier, «inclusion»(k))",
					By(
						SitePointFiltering.Read(point),
						firstPresheaf,
						middlePresheaf,
						firstMap,
						injective,
						At(stalkMapInjective, R, C, pIndex, aIndex, FPrime, resPrime, F, res, i)))
				maps := c.Have(
					"the maps of stalks are linear",
					"module_homomorphism(R, «first»(k), «middle»(k), «inclusion»(k)) ∧ "+
						"module_homomorphism(R, «middle»(k), «last»(k), «projection»(k))",
					By(
						SitePointFiltering.Read(point),
						firstPresheaf,
						middlePresheaf,
						lastPresheaf,
						firstMap,
						secondMap,
						At(StalkMapLinear, R, C, pIndex, aIndex, FPrime, resPrime, F, res, i),
						At(StalkMapLinear, R, C, pIndex, aIndex, F, res, FDouble, resDouble, p)))
				mid := c.Have(
					"the sequence is exact in the middle at the stalk",
					"exact_at(«last»(k).zero, "+
						"    «first»(k).carrier, "+
						"    «middle»(k).carrier, "+
						"    «inclusion»(k), "+
						"    «projection»(k))",
					By(
						SitePointFiltering.Read(point),
						firstPresheaf,
						middlePresheaf,
						lastPresheaf,
						firstMap,
						secondMap,
						exactAt,
						At(
							middleExactOnStalk, R, C, pIndex, aIndex, FPrime, resPrime, F, res, FDouble, resDouble, i, p)))
				c.Show(
					"the stalk sequence is short exact",
					Simp(Fwd(module_homomorphism.ShortExactModules)),
					By(in, maps, inj, mid, surj.At(k)))
			})
		b.Backward(
			"the stalk sequences detect short exactness",
			func(c *Argument, exact Fact) {
				stalks := c.Simplified(exact, Fwd(module_homomorphism.ShortExactModules))
				injective := c.Have(
					"the inclusions are injective on stalks",
					"«injective stalks»",
					By(stalks))
				exactAt := c.Have(
					"the sequences are exact in the middle on stalks",
					"«exact stalks»",
					By(stalks))
				surj := c.Have(
					"the projections are onto on stalks",
					"«surjective stalks»",
					By(stalks))
				inj := c.Have(
					"the first map is injective on sections",
					"«injective sections»",
					By(
						coverage,
						conservative,
						firstSheaf,
						middlePresheaf,
						firstMap,
						injective,
						At(sectionMapInjectiveFromStalks, R, C, J, X, P, a, FPrime, resPrime, F, res, i)))
				mid := c.Have(
					"the sequence is exact in the middle on sections",
					"«exact sections»",
					By(
						given,
						inj,
						exactAt,
						At(middleExactOnObjects, R, C, J, X, P, a, FPrime, resPrime, F, res, FDouble, resDouble, i, p)))
				local := c.Have(
					"the second map is locally surjective",
					"«local surjectivity»",
					By(onto, surj))
				c.Show(
					"the exactness clauses give a short exact sequence",
					By(
						given,
						inj,
						mid,
						local,
						site.SiteShortExactDef.At(R, C, J, FPrime, resPrime, F, res, FDouble, resDouble, i, p)))
			})
	}),
	Reading: "The left side contains the sheaf and map hypotheses again, and the right " +
		"side asks the maps of stalks to be linear, which the maps of sheaves give at any " +
		"point (StalkModule); under the hypotheses the equivalence is between the exactness " +
		"clauses. The coverage is read for the members of a covering family being morphisms " +
		"into the object, which is what lets a lift over a member be compared with the section " +
		"at a lift of the point. For the empty family of points conservativity makes the empty " +
		"family cover every object, every sheaf is the zero sheaf, and both sides hold.",
})}
