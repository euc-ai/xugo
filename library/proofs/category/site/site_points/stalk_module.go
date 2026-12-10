// The stalk of a presheaf of modules at a point of a site: germs compared on
// a pointed common refinement, the operations computed on representatives
// over one pointed object, the module laws carried over from the sections,
// and the linear map of stalks a map of presheaves induces (StalkModule).

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// synchronizePointSpans — Two spans over the same pair of lifts admit
// a common refinement along which both pairs of legs agree.
var synchronizePointSpans = synchronizePointSpansThm{family.Add(registry.ProofEntry{
	Name: "synchronizePointSpans",
	Key:  "prop_ad3865486677fa7c",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀f g f' g':M. " +
			"∀z z':Z.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_point_span(C, P, a, U, x, V, y, f, g, z)",
			"site_point_span(C, P, a, U, x, V, y, f', g', z')",
		},
		Conclusion: "∃p q:M. ∃w:Z. " +
			"    site_point_span(C, P, a, C.source(f), z, C.source(f'), z', p, q, w) ∧ " +
			"    C.compose(f, p) = C.compose(f', q) ∧ " +
			"    C.compose(g, p) = C.compose(g', q)",
	}, func(
		arg *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		U, V *Expr[A],
		x, y *Expr[Z],
		f, g, fPrime, gPrime *Expr[M],
		z, zPrime *Expr[Z],
		given Fact,
	) {
		facts := arg.Conjuncts(
			given,
			"the point",
			"one pointed span",
			"the other pointed span")
		point, oneSpan, otherSpan := facts[0], facts[1], facts[2]
		laws := readPoint(arg, point)
		composite := category.CompositeMorphism.Read(laws.category).AsFact()
		assoc := category.Assoc.Read(laws.category).AsFact()
		left := arg.Unfolded(oneSpan, SitePointSpanDef)
		right := arg.Unfolded(otherSpan, SitePointSpanDef)
		r, k, b, first := arg.Obtain3As[M, M, Z](
			"refine both spans until the legs into U agree",
			"∃r k:M. ∃b:Z. "+
				"    site_point_span(C, P, a, C.source(f), z, C.source(f'), z', r, k, b) ∧ "+
				"    C.compose(f, r) = C.compose(f', k)",
			By(Normalized, point, left, right, PointSpanRefinement.At(C, P, a, f, fPrime, z, zPrime)))
		firstParts := arg.Conjuncts(
			first,
			"the refinement is pointed over both spans",
			"the U legs agree after refinement")
		pointed, uLegsAgree := firstParts[0], firstParts[1]
		legs := arg.Unfolded(pointed, SitePointSpanDef)
		gr := arg.TermAs[M]("C.compose(g, r)")
		gk := arg.TermAs[M]("C.compose(g', k)")
		parallel := arg.Have(
			"the V legs give parallel composites from the common source",
			"C.compose(g, r) ∈ C.morphisms ∧ "+
				"C.compose(g', k) ∈ C.morphisms ∧ "+
				"C.source(C.compose(g, r)) = C.source(r) ∧ "+
				"C.source(C.compose(g', k)) = C.source(r) ∧ "+
				"C.target(C.compose(g, r)) = C.target(C.compose(g', k))",
			By(legs, left, right, composite.At(r, g), composite.At(k, gPrime)))
		sameLift := arg.Have(
			"the V composites carry the common lift to y",
			"a(C.compose(g, r), b) = a(C.compose(g', k), b)",
			By(legs, left, right, laws.twoSteps.At(r, g, b), laws.twoSteps.At(k, gPrime, b)))
		l, w, pointed := arg.Obtain2As[M, Z](
			"equalize the two remaining composites along a pointed arrow l into b",
			"∃l:M. ∃w:Z. "+
				"    site_point_arrow(C, P, a, C.source(r), b, l, w) ∧ "+
				"    C.compose(C.compose(g, r), l) = C.compose(C.compose(g', k), l)",
			By(parallel, sameLift, legs, laws.equalize.At(gr, gk, b)))
		equalized := arg.Conjuncts(
			pointed,
			"l is a pointed arrow into (C.source(r), b)",
			"l equalizes the two V composites")
		arrow := equalized[0]
		lMorphism, lTarget := SitePointArrowMorphism.Read(arrow), SitePointArrowTarget.Read(arrow)
		refined := arg.Have(
			"the composed legs are a pointed refinement of both spans",
			"site_point_span(C, P, a, C.source(f), z, C.source(f'), z', C.compose(r, l), C.compose(k, l), w)",
			Simp(Fwd(SitePointSpanDef)),
			By(
				legs,
				lMorphism,
				lTarget,
				SitePointArrowLift.Read(arrow),
				SitePointArrowPush.Read(arrow),
				composite.At(l, r),
				composite.At(l, k),
				laws.twoSteps.At(l, r, w),
				laws.twoSteps.At(l, k, w)))
		commutes := arg.Have(
			"the two pairs of legs agree on the refinement",
			"C.compose(f, C.compose(r, l)) = C.compose(f', C.compose(k, l)) ∧ "+
				"C.compose(g, C.compose(r, l)) = C.compose(g', C.compose(k, l))",
			By(
				legs,
				left,
				right,
				lMorphism,
				lTarget,
				equalized[1],
				uLegsAgree,
				assoc.At(l, r, f),
				assoc.At(l, k, fPrime),
				assoc.At(l, r, g),
				assoc.At(l, k, gPrime)))
		arg.Take(arg.TermAs[M]("C.compose(r, l)"))
		arg.Take(arg.TermAs[M]("C.compose(k, l)"))
		arg.Take(w)
		arg.Show(
			"the pointed refinement has both equalities",
			By(refined, commutes))
	}),
})}

// siteStalkZeroAt — The zero of the stalk is represented by zero at
// every pointed object.
var siteStalkZeroAt = siteStalkZeroAtThm{family.Add(registry.ProofEntry{
	Name: "siteStalkZeroAt",
	Key:  "prop_cce73ea51e8904ab",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:Z.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"x ∈ P(U)",
		},
		Conclusion: "site_stalk(C, P, a, F, res).zero = «germ»(U, x, F(U).zero)",
		Abbrev: Abbrev{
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
		given Fact,
	) {
		facts := b.Conjuncts(
			given,
			"the point",
			"the presheaf of modules",
			"U is an object",
			"x lifts to U")
		point, presheaf, object, lift := facts[0], facts[1], facts[2], facts[3]
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		restricts := site.ModulePresheafLinear.Read(presheaf).AsFact()
		zeros := b.Have(
			"restrictions preserve the zero of every section space",
			"∀f:M. f ∈ C.morphisms ⇒ res(f, F(C.target(f)).zero) = F(C.source(f)).zero",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				inC := c.Assume()
				hom := c.Have(
					"the restriction along f is linear",
					"module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f))",
					By(inC, restricts.At(f)))
				c.Show(
					"a linear map preserves zero",
					By(module_homomorphism.HomZero.Read(hom)))
			}))
		zeroIn := b.Have(
			"each zero is a section",
			"∀V:A. V ∈ C.objects ⇒ F(V).zero ∈ F(V).carrier",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				inC := c.Assume()
				N := c.Have(
					"F(V) is a module",
					"module_on(R, F(V))",
					By(inC, modules.At(V)))
				c.Show(
					"the group identity is in the carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(N))))
			}))
		agree := b.Have(
			"all zero sections have the same germ",
			"∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ «germ»(V, y, F(V).zero) = «germ»(U, x, F(U).zero)",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				y := c.FixAs[Z]("y")
				atV := c.Assume()
				g, h, z, span := c.Obtain3As[M, M, Z](
					"choose a common pointed refinement",
					"∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z)",
					By(atV, object, lift, FilteringSpan.Read(point).AsFact().At(U, V, x, y)))
				parallel := c.Have(
					"the span arrows have the respective targets and a common source",
					"g ∈ C.morphisms ∧ h ∈ C.morphisms ∧ C.target(g) = U ∧ C.target(h) = V ∧ C.source(g) = C.source(h)",
					By(span, SitePointSpanDef.At(C, P, a, U, x, V, y, g, h, z)))
				equality := c.Have(
					"the zero sections agree after the two restrictions",
					"res(g, F(U).zero) = res(h, F(V).zero)",
					By(parallel, zeros.At(g), zeros.At(h)))
				common := c.Have(
					"the zero sections have a pointed span of agreement",
					"∃g h:M. ∃z:Z. "+
						"    site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, F(U).zero) = res(h, F(V).zero)",
					Witness(g),
					Witness(h),
					Witness(z),
					By(span, equality))
				c.Show(
					"the common agreement gives a single germ",
					By(
						given,
						atV,
						object,
						zeroIn.At(U),
						zeroIn.At(V),
						point,
						sections,
						common,
						SiteGermEqual.At(
							C,
							P,
							a,
							carriers,
							res,
							U,
							V,
							x,
							y,
							c.TermAs[D]("F(U).zero"),
							c.TermAs[D]("F(V).zero"))))
			}))
		b.Show(
			"the union of zero germs is that common germ",
			Simp(Fwd(SiteStalkDef)),
			BySets(given, agree))
	}),
})}

// germSumWellDefined — Germ addition is well defined: two sections over
// one pointed object whose germs equal those of two sections over another
// have sums with equal germs.
var germSumWellDefined = germSumWellDefinedThm{family.Add(registry.ProofEntry{
	Name: "germSumWellDefined",
	Key:  "prop_c8ff75161172a4e6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀s t s' t':D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"V ∈ C.objects",
			"x ∈ P(U)",
			"y ∈ P(V)",
			"s ∈ F(U).carrier",
			"t ∈ F(U).carrier",
			"s' ∈ F(V).carrier",
			"t' ∈ F(V).carrier",
			"«germ»(U, x, s) = «germ»(V, y, s')",
			"«germ»(U, x, t) = «germ»(V, y, t')",
		},
		Conclusion: "«germ»(U, x, F(U).add(s, t)) = «germ»(V, y, F(V).add(s', t'))",
		Abbrev: Abbrev{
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
		U, V *Expr[A],
		x, y *Expr[Z],
		s, t, sPrime, tPrime *Expr[D],
		given Fact,
	) {
		assumptions := b.Conjuncts(
			given,
			"the point",
			"the module presheaf",
			"U is an object",
			"V is an object",
			"x lies over U",
			"y lies over V",
			"s is a section",
			"t is a section",
			"s' is a section",
			"t' is a section",
			"the first pair has equal germs",
			"the second pair has equal germs")
		point, presheaf := assumptions[0], assumptions[1]
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		laws := readPoint(b, point)
		composite := category.CompositeMorphism.Read(laws.category).AsFact()
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		sectionLaws := site.ReadPresheaf(b, sections)
		f, g, z, first := b.Obtain3As[M, M, Z](
			"a pointed refinement comparing the first sections",
			"∃f g:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, f, g, z) ∧ res(f, s) = res(g, s')",
			By(given, sections, SiteGermEqual.At(C, P, a, carriers, res, U, V, x, y, s, sPrime)))
		fPrime, gPrime, zPrime, second := b.Obtain3As[M, M, Z](
			"a pointed refinement comparing the second sections",
			"∃f' g':M. ∃z':Z. site_point_span(C, P, a, U, x, V, y, f', g', z') ∧ res(f', t) = res(g', t')",
			By(given, sections, SiteGermEqual.At(C, P, a, carriers, res, U, V, x, y, t, tPrime)))
		firstParts := b.Conjuncts(
			first,
			"the first span",
			"the first sections agree")
		firstSpan, firstAgree := firstParts[0], firstParts[1]
		secondParts := b.Conjuncts(
			second,
			"the second span",
			"the second sections agree")
		secondSpan, secondAgree := secondParts[0], secondParts[1]
		left := b.Unfolded(firstSpan, SitePointSpanDef)
		right := b.Unfolded(secondSpan, SitePointSpanDef)
		p, q, w, synchronized := b.Obtain3As[M, M, Z](
			"refine both spans until both legs agree",
			"∃p q:M. ∃w:Z. "+
				"    site_point_span(C, P, a, C.source(f), z, C.source(f'), z', p, q, w) ∧ "+
				"    C.compose(f, p) = C.compose(f', q) ∧ "+
				"    C.compose(g, p) = C.compose(g', q)",
			By(
				point,
				firstSpan,
				secondSpan,
				At(synchronizePointSpans, C, P, a, U, V, x, y, f, g, fPrime, gPrime, z, zPrime)))
		syncParts := b.Conjuncts(
			synchronized,
			"the common refinement",
			"the left legs agree",
			"the right legs agree")
		common, leftLegs, rightLegs := syncParts[0], syncParts[1], syncParts[2]
		legs := b.Unfolded(common, SitePointSpanDef)
		k := b.TermAs[M]("C.compose(f, p)")
		l := b.TermAs[M]("C.compose(g, p)")
		finalSpan := b.Have(
			"the composites are a span of the original pointed objects",
			"site_point_span(C, P, a, U, x, V, y, C.compose(f, p), C.compose(g, p), w)",
			Simp(Fwd(SitePointSpanDef)),
			By(
				left,
				legs,
				composite.At(p, f),
				composite.At(p, g),
				laws.twoSteps.At(p, f, w),
				laws.twoSteps.At(p, g, w)))
		passedFirst := b.Have(
			"the first sections agree on the final span",
			"res(C.compose(f, p), s) = res(C.compose(g, p), s')",
			By(
				given,
				left,
				legs,
				firstAgree,
				sectionLaws.TwoSteps.At(p, f, s),
				sectionLaws.TwoSteps.At(p, g, sPrime)))
		passedSecond := b.Have(
			"the second sections agree on the same span",
			"res(C.compose(f, p), t) = res(C.compose(g, p), t')",
			By(
				given,
				right,
				legs,
				secondAgree,
				leftLegs,
				rightLegs,
				sectionLaws.TwoSteps.At(q, fPrime, t),
				sectionLaws.TwoSteps.At(q, gPrime, tPrime)))
		readSpan := b.Unfolded(finalSpan, SitePointSpanDef)
		linear := b.Have(
			"both restrictions on the final span are linear",
			"module_homomorphism(R, F(U), F(C.source(C.compose(f, p))), res(C.compose(f, p))) ∧ "+
				"module_homomorphism(R, F(V), F(C.source(C.compose(f, p))), res(C.compose(g, p)))",
			By(
				Normalized,
				readSpan,
				site.ModulePresheafLinear.Read(presheaf).AsFact().At(k),
				site.ModulePresheafLinear.Read(presheaf).AsFact().At(l)))
		linearParts := b.Conjuncts(
			linear,
			"the left restriction is linear",
			"the right restriction is linear")
		leftLinear, rightLinear := linearParts[0], linearParts[1]
		agreement := b.Have(
			"restriction preserves sums and the summands agree",
			"res(C.compose(f, p), F(U).add(s, t)) = res(C.compose(g, p), F(V).add(s', t'))",
			By(
				given,
				passedFirst,
				passedSecond,
				module_homomorphism.HomAdd.Read(leftLinear),
				module_homomorphism.HomAdd.Read(rightLinear)))
		witness := b.Have(
			"the sums have a common pointed span of agreement",
			"∃p q:M. ∃w:Z. "+
				"    site_point_span(C, P, a, U, x, V, y, p, q, w) ∧ "+
				"    res(p, F(U).add(s, t)) = res(q, F(V).add(s', t'))",
			Witness(k),
			Witness(l),
			Witness(w),
			By(finalSpan, agreement))
		uModule := b.Have(
			"the sections over U form a module",
			"module_on(R, F(U))",
			By(given, site.ModulePresheafModule.Read(presheaf).AsFact().At(U)))
		vModule := b.Have(
			"the sections over V form a module",
			"module_on(R, F(V))",
			By(given, site.ModulePresheafModule.Read(presheaf).AsFact().At(V)))
		sums := b.Have(
			"the two sums belong to their carriers",
			"F(U).add(s, t) ∈ F(U).carrier ∧ F(V).add(s', t') ∈ F(V).carrier",
			By(
				given,
				group.MulIn.Read(module.AddGroupOn.Read(uModule)),
				group.MulIn.Read(module.AddGroupOn.Read(vModule))))
		b.Show(
			"the two local sums represent the same germ",
			By(
				given,
				sections,
				sums,
				witness,
				SiteGermEqual.At(C, P, a, carriers, res, U, V, x, y,
					b.TermAs[D]("F(U).add(s, t)"), b.TermAs[D]("F(V).add(s', t')"))))
	}),
})}

// siteStalkAddAt — At a single pointed object the sum of the germs
// is represented by the sum of the sections.
var siteStalkAddAt = siteStalkAddAtThm{family.Add(registry.ProofEntry{
	Name: "siteStalkAddAt",
	Key:  "prop_990f10034d4388e9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s t:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"x ∈ P(U)",
			"s ∈ F(U).carrier",
			"t ∈ F(U).carrier",
		},
		Conclusion: "site_stalk(C, P, a, F, res).add(«germ»(U, x, s), «germ»(U, x, t)) = " +
			"«germ»(U, x, F(U).add(s, t))",
		Abbrev: Abbrev{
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
		s, t *Expr[D],
		given Fact,
	) {
		pieces := b.Conjuncts(
			given,
			"the point",
			"the module presheaf",
			"U is an object",
			"x is a lift",
			"s is a section",
			"t is a section")
		point, presheaf := pieces[0], pieces[1]
		laws := readPoint(b, point)
		cat := laws.category
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		sectionLaws := site.ReadPresheaf(b, sections)
		first := b.Have(
			"the first triple represents its own germ",
			"(U, x, s) ∈ «germ»(U, x, s)",
			By(
				given,
				sections,
				SiteGermEqual.At(C, P, a, carriers, res, U, U, x, x, s, s),
				InSiteGerm.At(C, P, a, carriers, res, U, U, x, x, s, s)))
		second := b.Have(
			"the second triple represents its own germ",
			"(U, x, t) ∈ «germ»(U, x, t)",
			By(
				given,
				sections,
				SiteGermEqual.At(C, P, a, carriers, res, U, U, x, x, t, t),
				InSiteGerm.At(C, P, a, carriers, res, U, U, x, x, t, t)))
		identitySpan := b.Have(
			"the identity gives a pointed span from U to itself",
			"site_point_span(C, P, a, U, x, U, x, C.identity(U), C.identity(U), x)",
			Simp(Fwd(SitePointSpanDef)),
			By(Normalized, given, category.IdentityMorphism.Read(cat).AsFact().At(U), laws.fix.At(U, x)))
		identityTerms := b.Have(
			"the identity preserves the two section values",
			"C.source(C.identity(U)) = U ∧ res(C.identity(U), s) = s ∧ res(C.identity(U), t) = t",
			By(
				given,
				category.IdentityMorphism.Read(cat).AsFact().At(U),
				sectionLaws.Fix.At(U, s),
				sectionLaws.Fix.At(U, t)))
		agree := b.Have(
			"every sum in the union has the prescribed germ",
			Statement{
				Binders: "∀V W:A. ∀y z:Z. ∀u v:D. ∀f g:M. ∀w:Z.",
				Hypotheses: []string{
					"(V, y, u) ∈ «germ»(U, x, s)",
					"(W, z, v) ∈ «germ»(U, x, t)",
					"site_point_span(C, P, a, V, y, W, z, f, g, w)",
				},
				Conclusion: "«germ»(C.source(f), w, F(C.source(f)).add(res(f, u), res(g, v))) = " +
					"«germ»(U, x, F(U).add(s, t))",
			},
			Derive(func(c *Argument) {
				V, W := c.FixAs[A]("V"), c.FixAs[A]("W")
				y, z := c.FixAs[Z]("y"), c.FixAs[Z]("z")
				u, v := c.FixAs[D]("u"), c.FixAs[D]("v")
				f, g := c.FixAs[M]("f"), c.FixAs[M]("g")
				w := c.FixAs[Z]("w")
				assumptions := c.Conjuncts(
					c.Assume(),
					"a representative of the first germ",
					"a representative of the second germ",
					"their common span")
				firstMember, secondMember, common := assumptions[0], assumptions[1], assumptions[2]
				left := readGerm(c, firstMember)
				right := readGerm(c, secondMember)
				span := c.Unfolded(common, SitePointSpanDef)
				end := c.TermAs[A]("C.source(f)")
				fu := c.TermAs[D]("res(f, u)")
				gv := c.TermAs[D]("res(g, v)")
				firstBase := c.Have(
					"the original and the representative have equal germs",
					"«germ»(U, x, s) = «germ»(V, y, u)",
					By(
						given,
						sections,
						left.object,
						left.lift,
						left.section,
						left.agreement,
						SiteGermEqual.At(C, P, a, carriers, res, U, V, x, y, s, u)))
				firstGuards := c.Have(
					"the section and lift lie over the ends of the span arrow",
					"f ∈ C.morphisms ∧ w ∈ P(C.source(f)) ∧ u ∈ F(C.target(f)).carrier",
					By(Normalized, span, left.section))
				firstPull := c.Have(
					"restriction leaves the germ of the representative unchanged",
					"«germ»(V, y, u) = «germ»(C.source(f), w, res(f, u))",
					By(span, firstGuards, point, sections, SiteGermRestrict.At(C, P, a, carriers, res, f, w, u)))
				firstEqual := c.Have(
					"the representative on the span still determines the original germ",
					"«germ»(U, x, s) = «germ»(C.source(f), w, res(f, u))",
					By(firstBase, firstPull, span))
				secondBase := c.Have(
					"the original and the representative have equal germs",
					"«germ»(U, x, t) = «germ»(W, z, v)",
					By(
						given,
						sections,
						right.object,
						right.lift,
						right.section,
						right.agreement,
						SiteGermEqual.At(C, P, a, carriers, res, U, W, x, z, t, v)))
				secondGuards := c.Have(
					"the section and lift lie over the ends of the span arrow",
					"g ∈ C.morphisms ∧ w ∈ P(C.source(g)) ∧ v ∈ F(C.target(g)).carrier",
					By(Normalized, span, right.section))
				secondPull := c.Have(
					"restriction leaves the germ of the representative unchanged",
					"«germ»(W, z, v) = «germ»(C.source(g), w, res(g, v))",
					By(span, secondGuards, point, sections, SiteGermRestrict.At(C, P, a, carriers, res, g, w, v)))
				secondEqual := c.Have(
					"the representative on the span still determines the original germ",
					"«germ»(U, x, t) = «germ»(C.source(f), w, res(g, v))",
					By(secondBase, secondPull, span))
				both := c.Have(
					"the restrictions are sections over the source of the span",
					"C.source(f) ∈ C.objects ∧ res(f, u) ∈ F(C.source(f)).carrier ∧ res(g, v) ∈ F(C.source(f)).carrier",
					By(
						Normalized,
						span,
						left.section,
						right.section,
						category.MorphismEnds.Read(cat).AsFact().At(f),
						sectionLaws.Carry.At(f, u),
						sectionLaws.Carry.At(g, v)))
				c.Show(
					"addition preserves the two germ equalities",
					By(
						given,
						span,
						both,
						firstEqual,
						secondEqual,
						At(germSumWellDefined, R, C, P, a, F, res, U, end, x, w, s, t, fu, gv)))
			}))
		b.Show(
			"the union has the same germ for every representative and contains the identity representative",
			Simp(Fwd(SiteStalkDef)),
			BySets(agree, first, second, identitySpan, identityTerms))
	}),
})}

// StalkUnaryAt — Negation and scalar multiplication of germs are
// represented by those operations on sections.
var StalkUnaryAt = stalkUnaryAtThm{family.Add(registry.ProofEntry{
	Name: "StalkUnaryAt",
	Key:  "prop_c436453913aca085",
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
		Conclusion: "site_stalk(C, P, a, F, res).neg(«germ»(U, x, s)) = «germ»(U, x, F(U).neg(s)) ∧ " +
			"(∀c:B. " +
			"    c ∈ R.carrier ⇒ " +
			"    site_stalk(C, P, a, F, res).smul(c, «germ»(U, x, s)) = «germ»(U, x, F(U).smul(c, s)))",
		Abbrev: Abbrev{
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
		presheaf := b.Conjuncts(
			given,
			"the point",
			"the presheaf of modules",
			"U is an object",
			"x lifts to U",
			"s is a section over U")[1]
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		restrictions := site.ModulePresheafLinear.Read(presheaf).AsFact()
		negClosed := b.Have(
			"negation keeps the section carrier",
			"∀W:A. ∀u:D. W ∈ C.objects ∧ u ∈ F(W).carrier ⇒ F(W).neg(u) ∈ F(W).carrier",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.FixAs[D]("u")
				conditions := c.Assume()
				mod := c.Have(
					"F(W) is a module",
					"module_on(R, F(W))",
					By(conditions, modules.At(W)))
				c.Show(
					"negation is the group inverse",
					By(conditions, group.InvIn.Read(module.AddGroupOn.Read(mod))))
			}))
		negNatural := b.Have(
			"restrictions commute with negation",
			Statement{
				Binders:    "∀f:M. ∀u:D.",
				Hypotheses: []string{"f ∈ C.morphisms", "u ∈ F(C.target(f)).carrier"},
				Conclusion: "F(C.source(f)).neg(res(f, u)) = res(f, F(C.target(f)).neg(u))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				u := c.FixAs[D]("u")
				condition := c.Assume()
				hom := c.Have(
					"restriction along f is linear",
					"module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f))",
					By(condition, restrictions.At(f)))
				c.Show(
					"the linear restriction preserves the inverse",
					By(condition, module_homomorphism.HomNeg.Read(hom).AsFact().At(u)))
			}))
		negation := b.TermAs[Fun2[A, D, D]]("λW:A. F(W).neg")
		neg := b.Have(
			"the stalk negation on the germ is the germ of the local inverse",
			"site_stalk(C, P, a, F, res).neg(«germ»(U, x, s)) = «germ»(U, x, F(U).neg(s))",
			Simp(Fwd(SiteStalkDef)),
			By(
				given,
				sections,
				negClosed,
				negNatural,
				SiteGermOperation.At(C, P, a, F, res, negation, U, x, s)))
		scaling := b.Have(
			"scalar multiplication on the germ is the germ of the local scaling",
			Statement{
				Binders:    "∀c:B.",
				Hypotheses: []string{"c ∈ R.carrier"},
				Conclusion: "site_stalk(C, P, a, F, res).smul(c, «germ»(U, x, s)) = «germ»(U, x, F(U).smul(c, s))",
			},
			Derive(func(c *Argument) {
				r := c.FixAs[B]("c")
				scalar := c.Assume()
				closed := c.Have(
					"scaling by c keeps each section carrier",
					"∀W:A. ∀u:D. W ∈ C.objects ∧ u ∈ F(W).carrier ⇒ F(W).smul(c, u) ∈ F(W).carrier",
					Derive(func(d *Argument) {
						W := d.FixAs[A]("W")
						u := d.FixAs[D]("u")
						conditions := d.Assume()
						d.Show(
							"the section module is closed under scaling",
							By(scalar, conditions, modules.At(W), module.SmulIn.At(R, F.Apply(W), r, u)))
					}))
				natural := c.Have(
					"restrictions commute with scaling by c",
					Statement{
						Binders:    "∀f:M. ∀u:D.",
						Hypotheses: []string{"f ∈ C.morphisms", "u ∈ F(C.target(f)).carrier"},
						Conclusion: "F(C.source(f)).smul(c, res(f, u)) = res(f, F(C.target(f)).smul(c, u))",
					},
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						u := d.FixAs[D]("u")
						condition := d.Assume()
						hom := d.Have(
							"the restriction along f is linear",
							"module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f))",
							By(condition, restrictions.At(f)))
						d.Show(
							"linearity preserves the scalar multiple",
							By(scalar, condition, module_homomorphism.HomSmul.Read(hom).AsFact().At(r, u)))
					}))
				op := c.TermAs[Fun2[A, D, D]]("λW:A. F(W).smul(c)")
				c.Show(
					"compute the germ of a scaled section",
					Simp(Fwd(SiteStalkDef)),
					By(given, sections, closed, natural, SiteGermOperation.At(C, P, a, F, res, op, U, x, s)))
			}))
		b.Show(
			"the two operations agree with their local representatives",
			By(neg, scaling))
	}),
})}

// StalkCommonRepresentatives — Three germs admit representatives at one
// pointed object. First refine two representatives, then refine with the third.
var StalkCommonRepresentatives = stalkCommonRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "StalkCommonRepresentatives",
	Key:  "prop_bea3b717b17222f1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀γ δ ε:set(prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"γ ∈ «stalk».carrier",
			"δ ∈ «stalk».carrier",
			"ε ∈ «stalk».carrier",
		},
		Conclusion: "∃U:A. ∃x:Z. ∃s t v:D. " +
			"    U ∈ C.objects ∧ " +
			"    x ∈ P(U) ∧ " +
			"    s ∈ F(U).carrier ∧ " +
			"    t ∈ F(U).carrier ∧ " +
			"    v ∈ F(U).carrier ∧ " +
			"    γ = «germ»(U, x, s) ∧ " +
			"    δ = «germ»(U, x, t) ∧ " +
			"    ε = «germ»(U, x, v)",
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
		γ, δ, ε *Expr[Set[Prod[A, Prod[Z, D]]]],
		given Fact,
	) {
		parts := b.Conjuncts(
			given,
			"the point",
			"the presheaf of modules",
			"γ is a germ",
			"δ is a germ",
			"ε is a germ")
		point, presheaf, γIn, δIn, εIn := parts[0], parts[1], parts[2], parts[3], parts[4]
		laws := readPoint(b, point)
		carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		sections := site.ModulePresheafSets.Read(presheaf).AsFact()
		sectionLaws := site.ReadPresheaf(b, sections)
		U, x, s, first := b.Obtain3As[A, Z, D](
			"choose a representative of the first germ",
			"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
			By(γIn, InSiteStalk.At(C, P, a, F, res, γ)))
		V, y, t, second := b.Obtain3As[A, Z, D](
			"choose a representative of the second germ",
			"∃V:A. ∃y:Z. ∃t:D. δ = «germ»(V, y, t) ∧ V ∈ C.objects ∧ y ∈ P(V) ∧ t ∈ F(V).carrier",
			By(δIn, InSiteStalk.At(C, P, a, F, res, δ)))
		W, z, v, third := b.Obtain3As[A, Z, D](
			"choose a representative of the third germ",
			"∃W:A. ∃z:Z. ∃v:D. ε = «germ»(W, z, v) ∧ W ∈ C.objects ∧ z ∈ P(W) ∧ v ∈ F(W).carrier",
			By(εIn, InSiteStalk.At(C, P, a, F, res, ε)))
		f, g, k, firstSpan := b.Obtain3As[M, M, Z](
			"refine the first two pointed objects",
			"∃f g:M. ∃k:Z. site_point_span(C, P, a, U, x, V, y, f, g, k)",
			By(first, second, laws.refine.At(U, V, x, y)))
		fl := b.Unfolded(firstSpan, SitePointSpanDef)
		end := b.TermAs[A]("C.source(f)")
		ends := category.MorphismEnds.Read(laws.category).AsFact()
		middle := b.Have(
			"the common source is a pointed object",
			"C.source(f) ∈ C.objects ∧ k ∈ P(C.source(f))",
			By(fl, ends.At(f)))
		p, q, w, secondSpan := b.Obtain3As[M, M, Z](
			"refine the common source with the third pointed object",
			"∃p q:M. ∃w:Z. site_point_span(C, P, a, C.source(f), k, W, z, p, q, w)",
			By(middle, third, laws.refine.At(end, W, k, z)))
		sl := b.Unfolded(secondSpan, SitePointSpanDef)
		dst := b.TermAs[A]("C.source(p)")
		prepared := b.Have(
			"the three sections can be restricted to the final pointed object",
			"f ∈ C.morphisms ∧ "+
				"g ∈ C.morphisms ∧ "+
				"p ∈ C.morphisms ∧ "+
				"q ∈ C.morphisms ∧ "+
				"C.source(p) ∈ C.objects ∧ "+
				"s ∈ F(C.target(f)).carrier ∧ "+
				"t ∈ F(C.target(g)).carrier ∧ "+
				"v ∈ F(C.target(q)).carrier ∧ "+
				"w ∈ P(C.source(p)) ∧ "+
				"w ∈ P(C.source(q)) ∧ "+
				"k ∈ P(C.source(f)) ∧ "+
				"k ∈ P(C.source(g))",
			By(Normalized, fl, sl, first, second, third, ends.At(p)))
		fs, gt := b.TermAs[D]("res(f, s)"), b.TermAs[D]("res(g, t)")
		midSections := b.Have(
			"the first two restricted sections lie over the target of p",
			"res(f, s) ∈ F(C.target(p)).carrier ∧ res(g, t) ∈ F(C.target(p)).carrier",
			By(Normalized, prepared, fl, sl, sectionLaws.Carry.At(f, s), sectionLaws.Carry.At(g, t)))
		finalSections := b.Have(
			"all three restricted sections lie over the final object",
			"res(p, res(f, s)) ∈ F(C.source(p)).carrier ∧ "+
				"res(p, res(g, t)) ∈ F(C.source(p)).carrier ∧ "+
				"res(q, v) ∈ F(C.source(p)).carrier",
			By(
				Normalized,
				prepared,
				midSections,
				sl,
				sectionLaws.Carry.At(p, fs),
				sectionLaws.Carry.At(p, gt),
				sectionLaws.Carry.At(q, v)))
		firstEq := b.Have(
			"the first germ is represented by its two successive restrictions",
			"γ = «germ»(C.source(p), w, res(p, res(f, s)))",
			By(
				first,
				point,
				sections,
				prepared,
				fl,
				sl,
				midSections,
				SiteGermRestrict.At(C, P, a, carriers, res, f, k, s),
				SiteGermRestrict.At(C, P, a, carriers, res, p, w, fs)))
		secondEq := b.Have(
			"the second germ is represented by its two successive restrictions",
			"δ = «germ»(C.source(p), w, res(p, res(g, t)))",
			By(
				second,
				point,
				sections,
				prepared,
				fl,
				sl,
				midSections,
				SiteGermRestrict.At(C, P, a, carriers, res, g, k, t),
				SiteGermRestrict.At(C, P, a, carriers, res, p, w, gt)))
		thirdEq := b.Have(
			"the third germ is represented by its restriction along q",
			"ε = «germ»(C.source(p), w, res(q, v))",
			By(
				Normalized,
				third,
				point,
				sections,
				prepared,
				sl,
				SiteGermRestrict.At(C, P, a, carriers, res, q, w, v)))
		b.Take(dst)
		b.Take(w)
		b.Take(res.Apply(p, fs))
		b.Take(res.Apply(p, gt))
		b.Take(res.Apply(q, v))
		b.Show(
			"these sections represent the three germs at the final pointed object",
			By(prepared, finalSections, firstEq, secondEq, thirdEq))
	}),
})}

// stalkModuleLaws — the stalk of a presheaf of modules at a point is a
// module: three germs have representatives over one pointed object, where
// the germ map carries the module operations of sections to those of germs.
var stalkModuleLaws = stalkModuleLawsThm{family.Add(registry.ProofEntry{
	Name: "stalkModuleLaws",
	Key:  "prop_df9e0ad77149c930",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{"filtering_copresheaf(C, P, a)", "module_site_presheaf(R, C, F, res)"},
		Conclusion: "module_on(R, «stalk»)",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
			{Name: "pointed", Text: "{q:prod(A, Z) | fst(q) ∈ C.objects ∧ snd(q) ∈ P(fst(q))}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		given Fact,
	) {
		type Pointed = Prod[A, Z]
		type Germ = Set[Prod[A, Prod[Z, D]]]
		parts := b.Conjuncts(
			given,
			"a point of the site",
			"a presheaf of modules")
		point, presheaf := parts[0], parts[1]
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		// at fixes a pointed object q and reads its object U and its lift x.
		at := func(c *Argument) (*Expr[A], *Expr[Z]) {
			c.FixAs[Pointed]("q")
			return c.TermAs[A]("fst(q)"), c.TermAs[Z]("snd(q)")
		}
		V, y, lift := b.Obtain2As[A, Z](
			"a point provides at least one lift",
			"∃V:A. ∃y:Z. V ∈ C.objects ∧ y ∈ P(V)",
			By(FilteringNonempty.Read(point)))
		some := b.Have(
			"some pointed object exists",
			"∃q:prod(A, Z). q ∈ «pointed»",
			Witness(b.TermAs[Pointed]("(V, y)")),
			By(Normalized, lift, pairs.Fst.At(V, y), pairs.Snd.At(V, y)))
		sections := b.Have(
			"the sections over a pointed object are a module",
			"∀q:prod(A, Z). q ∈ «pointed» ⇒ module_on(R, F(fst(q)))",
			Derive(func(c *Argument) {
				U, _ := at(c)
				c.Show(
					"read it off the presheaf",
					By(c.Assume(), modules.At(U)))
			}))
		germs := b.Have(
			"a section over a pointed object has a germ",
			Statement{
				Binders: "∀q:prod(A, Z). ∀s:D.",
				Hypotheses: []string{
					"q ∈ «pointed»",
					"s ∈ F(fst(q)).carrier",
				},
				Conclusion: "«germ»(fst(q), snd(q), s) ∈ «stalk».carrier",
			},
			Derive(func(c *Argument) {
				at(c)
				c.FixAs[D]("s")
				in := c.Assume()
				c.Show(
					"the germ is represented by s",
					By(in, InSiteStalk.At(C, P, a, F, res, c.TermAs[Germ]("«germ»(fst(q), snd(q), s)"))))
			}))
		zero := b.Have(
			"the germ of a zero section is the zero germ",
			"∀q:prod(A, Z). q ∈ «pointed» ⇒ «germ»(fst(q), snd(q), F(fst(q)).zero) = «stalk».zero",
			Derive(func(c *Argument) {
				U, x := at(c)
				c.Show(
					"read the zero germ",
					By(given, c.Assume(), At(siteStalkZeroAt, R, C, P, a, F, res, U, x)))
			}))
		sums := b.Have(
			"the germ of a sum is the sum of the germs",
			Statement{
				Binders: "∀q:prod(A, Z). ∀s t:D.",
				Hypotheses: []string{
					"q ∈ «pointed»",
					"s ∈ F(fst(q)).carrier",
					"t ∈ F(fst(q)).carrier",
				},
				Conclusion: "«germ»(fst(q), snd(q), F(fst(q)).add(s, t)) = " +
					"«stalk».add(«germ»(fst(q), snd(q), s), «germ»(fst(q), snd(q), t))",
			},
			Derive(func(c *Argument) {
				U, x := at(c)
				s, t := c.FixAs[D]("s"), c.FixAs[D]("t")
				c.Show(
					"read the sum germ",
					By(given, c.Assume(), At(siteStalkAddAt, R, C, P, a, F, res, U, x, s, t)))
			}))
		negatives := b.Have(
			"the germ of a negative is the negative of the germ",
			Statement{
				Binders: "∀q:prod(A, Z). ∀s:D.",
				Hypotheses: []string{
					"q ∈ «pointed»",
					"s ∈ F(fst(q)).carrier",
				},
				Conclusion: "«germ»(fst(q), snd(q), F(fst(q)).neg(s)) = «stalk».neg(«germ»(fst(q), snd(q), s))",
			},
			Derive(func(c *Argument) {
				U, x := at(c)
				s := c.FixAs[D]("s")
				c.Show(
					"read the negative germ",
					By(given, c.Assume(), At(StalkUnaryAt, R, C, P, a, F, res, U, x, s)))
			}))
		multiples := b.Have(
			"the germ of a scalar multiple is the scalar multiple of the germ",
			Statement{
				Binders: "∀q:prod(A, Z). ∀r:B. ∀s:D.",
				Hypotheses: []string{
					"q ∈ «pointed»",
					"r ∈ R.carrier",
					"s ∈ F(fst(q)).carrier",
				},
				Conclusion: "«germ»(fst(q), snd(q), F(fst(q)).smul(r, s)) = " +
					"«stalk».smul(r, «germ»(fst(q), snd(q), s))",
			},
			Derive(func(c *Argument) {
				U, x := at(c)
				r, s := c.FixAs[B]("r"), c.FixAs[D]("s")
				in := c.Assume()
				formula := c.Have(
					"all scalar multiples of the representative give the scaled germ",
					Statement{
						Binders: "∀k:B.",
						Hypotheses: []string{
							"k ∈ R.carrier",
						},
						Conclusion: "«stalk».smul(k, «germ»(fst(q), snd(q), s)) = " +
							"«germ»(fst(q), snd(q), F(fst(q)).smul(k, s))",
					},
					By(given, in, At(StalkUnaryAt, R, C, P, a, F, res, U, x, s)))
				c.Show(
					"take the scalar r",
					By(in, formula.At(r)))
			}))
		common := b.Have(
			"three germs have representatives over one pointed object",
			Statement{
				Binders: "∀γ δ ε:set(prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"γ ∈ «stalk».carrier",
					"δ ∈ «stalk».carrier",
					"ε ∈ «stalk».carrier",
				},
				Conclusion: "∃q:prod(A, Z). ∃s t v:D. " +
					"    q ∈ «pointed» ∧ " +
					"    s ∈ F(fst(q)).carrier ∧ " +
					"    t ∈ F(fst(q)).carrier ∧ " +
					"    v ∈ F(fst(q)).carrier ∧ " +
					"    «germ»(fst(q), snd(q), s) = γ ∧ " +
					"    «germ»(fst(q), snd(q), t) = δ ∧ " +
					"    «germ»(fst(q), snd(q), v) = ε",
			},
			Derive(func(c *Argument) {
				γ, δ, ε := c.FixAs[Germ]("γ"), c.FixAs[Germ]("δ"), c.FixAs[Germ]("ε")
				U, x, s, t, v, reps := c.Unpack5As[A, Z, D, D, D](
					GroupPremises(given, c.Assume(), At(StalkCommonRepresentatives, R, C, P, a, F, res, γ, δ, ε)),
					"U",
					"x",
					"s",
					"t",
					"v")
				c.Show(
					"take the pointed object (U, x)",
					Witness(c.TermAs[Pointed]("(U, x)")),
					Witness(s),
					Witness(t),
					Witness(v),
					By(Normalized, reps, pairs.Fst.At(U, x), pairs.Snd.At(U, x)))
			}))
		b.Show(
			"the module laws hold for germs because they hold for representatives",
			By(
				some,
				sections,
				germs,
				zero,
				sums,
				negatives,
				multiples,
				common,
				At(
					module.ModuleOnFromCommonImages,
					R,
					b.TermAs[ModuleOps[B, Germ]]("«stalk»"),
					b.TermAs[Set[Pointed]]("«pointed»"),
					b.TermAs[Fun[Pointed, ModuleOps[B, D]]]("λq:prod(A, Z). F(fst(q))"),
					b.TermAs[Fun2[Pointed, D, Germ]]("λq:prod(A, Z). λs:D. «germ»(fst(q), snd(q), s)"))))
	}),
})}

// germLinear — Passage from sections to germs is linear.
var germLinear = germLinearThm{family.Add(registry.ProofEntry{
	Name: "germLinear",
	Key:  "prop_d1c5334c74dd6a84",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:Z.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)", "module_site_presheaf(R, C, F, res)", "U ∈ C.objects", "x ∈ P(U)",
		},
		Conclusion: "module_homomorphism(R, F(U), «stalk», «germ»(U, x))",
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
		given Fact,
	) {
		b.Do(Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)), SplitConjAll(
			Case(
				"sections at U form a module",
				By(given, site.ModulePresheafModule)),
			Case(
				"the stalk is a module",
				By(given, At(stalkModuleLaws, R, C, P, a, F, res))),
			Case(
				"every section gives a germ in the stalk",
				Derive(func(c *Argument) {
					c.FixAs[D]("s")
					member := c.Assume()
					c.Show(
						"the section itself represents its germ",
						By(
							given,
							member,
							InSiteStalk.At(C, P, a, F, res,
								c.TermAs[Set[Prod[A, Prod[Z, D]]]]("«germ»(U, x, s)"))))
				})),
			Case(
				"the germ of a sum is the sum of the germs",
				Derive(func(c *Argument) {
					s, t := c.FixAs[D]("s"), c.FixAs[D]("t")
					c.Show(
						"compute the germ of the local sum",
						By(given, c.Assume(), At(siteStalkAddAt, R, C, P, a, F, res, U, x, s, t)))
				})),
			Case(
				"the germ of a scaled section is the scaled germ",
				Derive(func(c *Argument) {
					r, s := c.FixAs[B]("r"), c.FixAs[D]("s")
					member := c.Assume()
					law := c.Have(
						"scaling of the fixed germ is pointwise on sections",
						"∀q:B. q ∈ R.carrier ⇒ «stalk».smul(q, «germ»(U, x, s)) = «germ»(U, x, F(U).smul(q, s))",
						By(given, member, At(StalkUnaryAt, R, C, P, a, F, res, U, x, s)))
					c.Show(
						"take the given scalar",
						By(member, law.At(r)))
				})),
		))
	}),
})}

// StalkMapLinear — A presheaf map takes representatives to their
// images under the maps of sections and is linear on the stalks.
var StalkMapLinear = stalkMapLinearThm{family.Add(registry.ProofEntry{
	Name: "StalkMapLinear",
	Key:  "prop_24c06131ddbf2faa",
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
			"filtering_copresheaf(C, P, a)", "module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, G, res')", "site_sheaf_map(R, C, F, res, G, res', φ)",
		},
		Conclusion: "module_homomorphism(R, «stalk», «target», «map») ∧ " +
			"(∀U:A. ∀x:Z. ∀s:D. " +
			"    U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier ⇒ " +
			"    «map»(«germ»(U, x, s)) = «image germ»(U, x, φ(U, s)))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "target", Text: "site_stalk(C, P, a, G, res')"},
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
			{Name: "image germ", Text: "site_germ(C, P, a, λW:A. G(W).carrier, res')"},
			{Name: "map", Text: "site_stalk_map(C, P, a, λW:A. G(W).carrier, res', φ)"},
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
		assumptions := b.Conjuncts(
			given,
			"the point",
			"the source module presheaf",
			"the target module presheaf",
			"the presheaf map")
		point, targetModules, sheafMap := assumptions[0], assumptions[2], assumptions[3]
		components := site.SheafMapLinear.Read(sheafMap).AsFact()
		natural := site.SheafMapNatural.Read(sheafMap).AsFact()
		// component reads the map of sections over the representing object U.
		component := func(c *Argument, U *Expr[A], at Fact) Fact {
			return c.Have(
				"the component over the representative is linear",
				"module_homomorphism(R, F(U), G(U), φ(U))",
				By(at, components.At(U)))
		}
		carrier := b.Have(
			"the maps of sections preserve carriers",
			"∀U:A. ∀s:D. U ∈ C.objects ∧ s ∈ F(U).carrier ⇒ φ(U, s) ∈ G(U).carrier",
			Derive(func(c *Argument) {
				U, s := c.FixAs[A]("U"), c.FixAs[D]("s")
				members := c.Assume()
				c.Show(
					"the component is linear",
					By(members, module_homomorphism.HomIn.Read(component(c, U, members)).AsFact().At(s)))
			}))
		targetSections := site.ModulePresheafSets.Read(targetModules).AsFact()
		sourceCarriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
		targetCarriers := b.TermAs[Fun2[A, E, Bool]]("λW:A. G(W).carrier")
		images := b.Have(
			"the stalk map acts on germ representatives by the component map",
			Statement{
				Binders:    "∀U:A. ∀x:Z. ∀s:D.",
				Hypotheses: []string{"U ∈ C.objects", "x ∈ P(U)", "s ∈ F(U).carrier"},
				Conclusion: "«map»(«germ»(U, x, s)) = «image germ»(U, x, φ(U, s))",
			},
			Derive(func(c *Argument) {
				U, x, s := c.FixAs[A]("U"), c.FixAs[Z]("x"), c.FixAs[D]("s")
				c.Show(
					"use the action of the stalk map on a germ of a section",
					By(
						point,
						c.Assume(),
						targetSections,
						carrier,
						natural,
						SiteStalkMapGerm.At(C, P, a, sourceCarriers, res, targetCarriers, resPrime, φ, U, x, s)))
			}))
		linear := b.Have(
			"the map of stalks is linear",
			"module_homomorphism(R, «stalk», «target», «map»)",
			Derive(func(c *Argument) {
				c.Do(Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)), SplitConjAll(
					Case(
						"the source stalk is a module",
						By(given, At(stalkModuleLaws, R, C, P, a, F, res))),
					Case(
						"the target stalk is a module",
						By(given, At(stalkModuleLaws, R, C, P, a, G, resPrime))),
					Case(
						"image germs belong to the target stalk",
						Derive(func(d *Argument) {
							γ := d.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
							U, x, s, rep := d.Obtain3As[A, Z, D](
								"represent the germ by a section",
								"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
								By(d.Assume(), InSiteStalk.At(C, P, a, F, res, γ)))
							d.Show(
								"the image of the representative is a section in the target",
								By(
									rep,
									images.At(U, x, s),
									carrier.At(U, s),
									InSiteStalk.At(C, P, a, G, resPrime, d.TermAs[Set[Prod[A, Prod[Z, E]]]]("«map»(γ)"))))
						})),
					Case(
						"the stalk map preserves addition",
						Derive(func(d *Argument) {
							γ := d.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
							δ := d.FixAs[Set[Prod[A, Prod[Z, D]]]]("δ")
							// StalkCommonRepresentatives represents three germs at
							// once; read at γ, δ and δ again, it represents two.
							U, x, s, t, reps := d.Obtain4As[A, Z, D, D](
								"represent both germs at the same pointed object",
								"∃U:A. ∃x:Z. ∃s t:D. "+
									"    U ∈ C.objects ∧ "+
									"    x ∈ P(U) ∧ "+
									"    s ∈ F(U).carrier ∧ "+
									"    t ∈ F(U).carrier ∧ "+
									"    γ = «germ»(U, x, s) ∧ "+
									"    δ = «germ»(U, x, t)",
								By(given, d.Assume(), At(StalkCommonRepresentatives, R, C, P, a, F, res, γ, δ, δ)))
							hom := component(d, U, reps)
							st := d.TermAs[D]("F(U).add(s, t)")
							d.Show(
								"both sides are represented by the image of the local sum",
								By(
									given,
									reps,
									group.MulIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(hom))).AsFact().At(s, t),
									module_homomorphism.HomAdd.Read(hom).AsFact().At(s, t),
									carrier.At(U, s),
									carrier.At(U, t),
									images.At(U, x, s),
									images.At(U, x, t),
									images.At(U, x, st),
									At(siteStalkAddAt, R, C, P, a, F, res, U, x, s, t),
									At(siteStalkAddAt, R, C, P, a, G, resPrime, U, x, φ.Apply(U, s), φ.Apply(U, t))))
						})),
					Case(
						"the stalk map preserves scalar multiplication",
						Derive(func(d *Argument) {
							r := d.FixAs[B]("r")
							γ := d.FixAs[Set[Prod[A, Prod[Z, D]]]]("γ")
							conditions := d.Assume()
							U, x, s, rep := d.Obtain3As[A, Z, D](
								"represent the germ by a section",
								"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
								By(conditions, InSiteStalk.At(C, P, a, F, res, γ)))
							hom := component(d, U, rep)
							rs := d.TermAs[D]("F(U).smul(r, s)")
							d.Show(
								"both sides are represented by the image of the scaled section",
								By(
									given,
									conditions,
									rep,
									module.SmulIn.Read(module_homomorphism.HomSource.Read(hom)).AsFact().At(r, s),
									module_homomorphism.HomSmul.Read(hom).AsFact().At(r, s),
									carrier.At(U, s),
									images.At(U, x, s),
									images.At(U, x, rs),
									At(StalkUnaryAt, R, C, P, a, F, res, U, x, s),
									At(StalkUnaryAt, R, C, P, a, G, resPrime, U, x, φ.Apply(U, s))))
						})),
				))
			}))
		b.Show(
			"the linear map has the stated formula on representatives",
			By(linear, images))
	}),
})}

// StalkModule — Over a filtering copresheaf of lifts the germs of a presheaf
// of modules form a module, the stalk: taking the germ at a lift is linear,
// two sections have one germ exactly when they agree along a pointed common
// refinement, and a map of presheaves induces a linear map of stalks taking
// the germ of a section to the germ of its image; the module laws are those
// of the sections over one pointed object representing the germs.
var StalkModule = stalkModuleThm{family.Add(registry.ProofEntry{
	Name: "StalkModule",
	Key:  "prop_ba3926360e09bb9e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "module_on(R, «stalk») ∧ " +
			"(∀U:A. ∀x:Z. U ∈ C.objects ∧ x ∈ P(U) ⇒ module_homomorphism(R, F(U), «stalk», «germ»(U, x))) ∧ " +
			"(∀U V:A. ∀x y:Z. ∀s t:D. " +
			"    U ∈ C.objects ∧ V ∈ C.objects ∧ x ∈ P(U) ∧ y ∈ P(V) ∧ s ∈ F(U).carrier ∧ t ∈ F(V).carrier ⇒ " +
			"    («germ»(U, x, s) = «germ»(V, y, t) ⇔ " +
			"        (∃g h:M. ∃z:Z. " +
			"            site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, s) = res(h, t)))) ∧ " +
			"(∀G:(A → module_ops(B, E)). ∀res':(M → E → E). ∀φ:(A → D → E). " +
			"    module_site_presheaf(R, C, G, res') ∧ site_sheaf_map(R, C, F, res, G, res', φ) ⇒ " +
			"    module_homomorphism(R, " +
			"        «stalk», " +
			"        site_stalk(C, P, a, G, res'), " +
			"        site_stalk_map(C, P, a, λW:A. G(W).carrier, res', φ)) ∧ " +
			"    (∀U:A. ∀x:Z. ∀s:D. " +
			"        U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier ⇒ " +
			"        site_stalk_map(C, P, a, λW:A. G(W).carrier, res', φ, «germ»(U, x, s)) = " +
			"        site_germ(C, P, a, λW:A. G(W).carrier, res', U, x, φ(U, s))))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
		},
	},
		func(
			b *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			given Fact,
		) {
			carriers := b.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
			sections := b.Have(
				"the module carriers form a presheaf",
				"site_presheaf(C, λW:A. F(W).carrier, res)",
				By(given, site.ModulePresheafSets))
			b.Do(SplitConjAll(
				Case(
					"the stalk has its module laws",
					By(given, At(stalkModuleLaws, R, C, P, a, F, res))),
				Case(
					"passage to a germ is linear",
					Derive(func(c *Argument) {
						U, x := c.FixAs[A]("U"), c.FixAs[Z]("x")
						c.Show(
							"the local germ map is linear",
							By(given, c.Assume(), At(germLinear, R, C, P, a, F, res, U, x)))
					})),
				Case(
					"germ equality is equivalent to agreement on a pointed span",
					Derive(func(c *Argument) {
						U, V := c.FixAs[A]("U"), c.FixAs[A]("V")
						x, y := c.FixAs[Z]("x"), c.FixAs[Z]("y")
						s, t := c.FixAs[D]("s"), c.FixAs[D]("t")
						c.Show(
							"the two germs agree exactly on a common refinement",
							By(given, sections, c.Assume(), SiteGermEqual.At(C, P, a, carriers, res, U, V, x, y, s, t)))
					})),
				Case(
					"maps of presheaves induce linear stalk maps computed on representatives",
					Derive(func(c *Argument) {
						G := c.FixAs[Fun[A, ModuleOps[B, E]]]("G")
						resPrime := c.FixAs[Fun2[M, E, E]]("res'")
						φ := c.FixAs[Fun2[A, D, E]]("φ")
						c.Show(
							"compute the linear induced map",
							By(given, c.Assume(), At(StalkMapLinear, R, C, P, a, F, res, G, resPrime, φ)))
					})),
			))
		}),
	Reading: "No coverage and no sheaf condition is read: this is the filtered colimit " +
		"of the section modules over the neighbourhoods, and at a point of a site it applies " +
		"to the lifts by SitePointFiltering. The formula of the stalk map on germs gives " +
		"that the map of a composite of maps of presheaves is the composite of the stalk maps.",
})}
