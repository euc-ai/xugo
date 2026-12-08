package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// InSiteGerm — a triple lies in the germ of (U, x, s) exactly when it is an
// object, a lift to it and a section over it that agrees with s along a
// pointed common refinement: a triple lies in a set-builder of triples
// exactly when it meets the builder's condition.
var InSiteGerm = inSiteGermThm{family.Add(registry.ProofEntry{
	Name: "InSiteGerm",
	Key:  "prop_293bf3347f19dc36",
	Build: family.Sections("∀C:category_ops(A, M). "+
		"∀P:(A → set(Z)). "+
		"∀a:(M → Z → Z). "+
		"∀F:(A → set(D)). "+
		"∀res:(M → D → D). "+
		"∀U V:A. "+
		"∀x y:Z. "+
		"∀s t:D. "+
		"    (V, y, t) ∈ site_germ(C, P, a, F, res, U, x, s) ⇔ "+
		"    V ∈ C.objects ∧ "+
		"    y ∈ P(V) ∧ "+
		"    t ∈ F(V) ∧ "+
		"    (∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, s) = res(h, t))",
		func(ctx *Script, headline string) *GoalStackNode {
			tripleMembership := ctx.Lemma("∀H:(A → Z → D → bool). ∀U:A. ∀x:Z. ∀s:D. "+
				"    (U, x, s) ∈ {(V, y, t):prod(A, prod(Z, D)) | V:A, y:Z, t:D | H(V, y, t)} ⇔ H(U, x, s)",
				func(a *Argument, _ *Expr[Fun3[A, Z, D, Bool]], U *Expr[A], x *Expr[Z], s *Expr[D]) {
					a.Do(Simp(
						Fwd(set_basic.SetMemberDef.Inst[Prod[A, Prod[Z, D]]]()),
						Fwd(set_basic.SetComprehensionDef.Inst[Prod[A, Prod[Z, D]]]()),
						Fwd(set_basic.ComprehensionSpecDef.Inst[Prod[A, Prod[Z, D]]]()),
						Fwd(pairs.PairEq.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())),
						Fwd(pairs.PairEq.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]()))))
					a.Iff()
					a.Forward(
						"an admitted triple has the coordinates of the one it is equal to",
						func(b *Argument, admitted Fact) {
							b.Show(
								"so the condition holds at U, x and s",
								By(admitted))
						})
					a.Backward(
						"the triple is admitted as itself",
						func(b *Argument, satisfies Fact) {
							b.Take(U)
							b.Take(x)
							b.Take(s)
							b.Show(
								"its coordinates are its own and meet the condition",
								By(satisfies))
						})
				})
			return ctx.Theorem(
				headline, Opening(Unfold(SiteGermDef), Chain(Simp(Fwd(tripleMembership)), Basic())))
		}),
})}

// PointSpanRefinement — two morphisms into one object that carry lifts over
// their sources to one lift have a pointed common refinement of the two lifts
// along which they agree: the two lifts first have a pointed common
// refinement, along which f and g carry its lift to one lift, and a further
// refinement then equalizes the two composites.
var PointSpanRefinement = pointSpanRefinementThm{family.Add(registry.ProofEntry{
	Name: "PointSpanRefinement",
	Key:  "prop_c581fc940b1d9e74",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). ∀f g:M. ∀x y:Z.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"C.target(f) = C.target(g)",
			"x ∈ P(C.source(f))",
			"y ∈ P(C.source(g))",
			"a(f, x) = a(g, y)",
		},
		Conclusion: "∃r k:M. ∃z:Z. " +
			"    site_point_span(C, P, a, C.source(f), x, C.source(g), y, r, k, z) ∧ " +
			"    C.compose(f, r) = C.compose(g, k)",
	},
		func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			point Fact,
			f, g *Expr[M],
			x, y *Expr[Z],
			fMorphism, gMorphism, sameTarget, xOver, yOver, sameImage Fact,
		) {
			laws := readPoint(arg, point)
			cat, twoSteps, refine, equalize := laws.category, laws.twoSteps, laws.refine, laws.equalize
			ends := category.MorphismEnds.Read(cat).AsFact()
			composite := category.CompositeMorphism.Read(cat).AsFact()
			r, k, b, span := arg.Obtain3As[M, M, Z](
				"refine the lifts x and y to a single lift b",
				"∃r k:M. ∃b:Z. site_point_span(C, P, a, C.source(f), x, C.source(g), y, r, k, b)",
				By(
					refine.At(arg.TermAs[A]("C.source(f)"), arg.TermAs[A]("C.source(g)"), x, y),
					ends.At(f),
					ends.At(g),
					fMorphism,
					gMorphism,
					xOver,
					yOver))
			legs := arg.Unfolded(span, SitePointSpanDef)
			fr, gk := arg.TermAs[M]("C.compose(f, r)"), arg.TermAs[M]("C.compose(g, k)")
			parallel := arg.Have(
				"f ∘ r and g ∘ k are parallel morphisms out of the source of r",
				"C.compose(f, r) ∈ C.morphisms ∧ "+
					"C.compose(g, k) ∈ C.morphisms ∧ "+
					"C.source(C.compose(f, r)) = C.source(r) ∧ "+
					"C.source(C.compose(g, k)) = C.source(r) ∧ "+
					"C.target(C.compose(f, r)) = C.target(C.compose(g, k))",
				By(Normalized, legs, fMorphism, gMorphism, sameTarget, composite.At(r, f), composite.At(k, g)))
			sameLift := arg.Have(
				"both composites carry b to the element f and g carry x and y to",
				"a(C.compose(f, r), b) = a(C.compose(g, k), b)",
				By(legs, fMorphism, gMorphism, sameImage, twoSteps.At(r, f, b), twoSteps.At(k, g, b)))
			l, c, pointed := arg.Obtain2As[M, Z](
				"equalize the two composites along a pointed arrow l into b",
				"∃l:M. ∃c:Z. "+
					"    site_point_arrow(C, P, a, C.source(r), b, l, c) ∧ "+
					"    C.compose(C.compose(f, r), l) = C.compose(C.compose(g, k), l)",
				By(equalize.At(fr, gk, b), parallel, sameLift, legs))
			equalized := arg.Conjuncts(
				pointed,
				"l is a pointed arrow into (C.source(r), b)",
				"l equalizes f ∘ r and g ∘ k")
			arrow := equalized[0]
			lMorphism, lTarget := SitePointArrowMorphism.Read(arrow), SitePointArrowTarget.Read(arrow)
			refined := arg.Have(
				"r ∘ l and k ∘ l with the lift c are a pointed span over x and y",
				"site_point_span(C, P, a, C.source(f), x, C.source(g), y, C.compose(r, l), C.compose(k, l), c)",
				Simp(Fwd(SitePointSpanDef)),
				By(
					legs,
					lMorphism,
					lTarget,
					SitePointArrowLift.Read(arrow),
					SitePointArrowPush.Read(arrow),
					composite.At(l, r),
					composite.At(l, k),
					twoSteps.At(l, r, c),
					twoSteps.At(l, k, c)))
			commutes := arg.Have(
				"f and g agree after the refined legs",
				"C.compose(f, C.compose(r, l)) = C.compose(g, C.compose(k, l))",
				CalcEq(
					Leg(
						arg.TermAs[M]("C.compose(C.compose(f, r), l)"),
						"associate f ∘ (r ∘ l)",
						By(category.Assoc.Read(cat).AsFact().At(l, r, f), legs, lMorphism, lTarget, fMorphism)),
					Leg(
						arg.TermAs[M]("C.compose(C.compose(g, k), l)"),
						"l equalizes f ∘ r and g ∘ k",
						By(equalized[1])),
					FinalLeg(
						"associate back to g ∘ (k ∘ l)",
						By(category.Assoc.Read(cat).AsFact().At(l, k, g), legs, lMorphism, lTarget, gMorphism))))
			arg.Take(arg.TermAs[M]("C.compose(r, l)"))
			arg.Take(arg.TermAs[M]("C.compose(k, l)"))
			arg.Take(c)
			arg.Show(
				"the refined span is the common refinement",
				By(refined, commutes))
		}),
})}

// SiteGermEquivalence — over a filtering copresheaf of lifts, lying in the
// germ of a triple is an equivalence relation on the triples of an object, a
// lift to it and a section over it: the identity taken twice gives
// reflexivity, exchanging the legs of a span symmetry, and a pointed common
// refinement of the two legs into the middle object transitivity.
var SiteGermEquivalence = siteGermEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "SiteGermEquivalence",
	Key:  "prop_e3747468de4368d8",
	Build: family.Sections(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_presheaf(C, F, res)",
		},
		Conclusion: "equivalence_on(«lawful», «agree»)",
		Abbrev: Abbrev{
			{Name: "lawful", Text: "{p:prod(A, prod(Z, D)) | " +
				"    fst(p) ∈ C.objects ∧ fst(snd(p)) ∈ P(fst(p)) ∧ snd(snd(p)) ∈ F(fst(p))}"},
			{Name: "agree", Text: "λp:prod(A, prod(Z, D)). λq:prod(A, prod(Z, D)). " +
				"    q ∈ site_germ(C, P, a, F, res, fst(p), fst(snd(p)), snd(snd(p)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		projections := RuleSet(
			Fwd(pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())),
			Fwd(pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())),
			Fwd(pairs.Fst.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())),
			Fwd(pairs.Snd.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())))
		lawfulTriple := ctx.Lemma("∀C:category_ops(A, M). "+
			"∀P:(A → set(Z)). "+
			"∀F:(A → set(D)). "+
			"∀U:A. "+
			"∀x:Z. "+
			"∀s:D. "+
			"    (U, x, s) ∈ "+
			"    {p:prod(A, prod(Z, D)) | "+
			"        fst(p) ∈ C.objects ∧ fst(snd(p)) ∈ P(fst(p)) ∧ snd(snd(p)) ∈ F(fst(p))} ⇔ "+
			"    U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U)",
			BySets(
				pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]()),
				pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]()),
				pairs.Fst.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]()),
				pairs.Snd.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())))
		compose := ctx.Lemma(Statement{
			Binders: "∀C:category_ops(A, M). " +
				"∀P:(A → set(Z)). " +
				"∀a:(M → Z → Z). " +
				"∀F:(A → set(D)). " +
				"∀res:(M → D → D). " +
				"∀U V W:A. " +
				"∀x y v:Z. " +
				"∀s t w:D.",
			Hypotheses: []string{
				"filtering_copresheaf(C, P, a)",
				"site_presheaf(C, F, res)",
				"s ∈ F(U)",
				"(V, y, t) ∈ site_germ(C, P, a, F, res, U, x, s)",
				"(W, v, w) ∈ site_germ(C, P, a, F, res, V, y, t)",
			},
			Conclusion: "(W, v, w) ∈ site_germ(C, P, a, F, res, U, x, s)",
		},
			func(
				arg *Argument,
				C *Expr[CategoryOps[A, M]],
				P *Arrow2[A, Z, Bool],
				a *Arrow2[M, Z, Z],
				point Fact,
				F *Arrow2[A, D, Bool],
				res *Arrow2[M, D, D],
				presheaf Fact,
				U, V, W *Expr[A],
				x, y, v *Expr[Z],
				s, t, w *Expr[D],
				section, first, second Fact,
			) {
				lifts := readPoint(arg, point)
				restrictions := site.ReadPresheaf(arg, presheaf)
				composite := category.CompositeMorphism.Read(lifts.category).AsFact()
				middle := readGerm(arg, first)
				last := readGerm(arg, second)
				j, k, d, left := arg.Unpack3As[M, M, Z](middle.agreement, "j", "k", "d")
				m, h, b, right := arg.Unpack3As[M, M, Z](last.agreement, "m", "h", "b")
				leftLegs, rightLegs := arg.Unfolded(left, SitePointSpanDef), arg.Unfolded(right, SitePointSpanDef)
				r, q, e, square := arg.Obtain3As[M, M, Z](
					"the legs k and m into V refine to a commuting square",
					"∃r q:M. ∃e:Z. "+
						"    site_point_span(C, P, a, C.source(k), d, C.source(m), b, r, q, e) ∧ "+
						"    C.compose(k, r) = C.compose(m, q)",
					By(PointSpanRefinement.At(C, P, a, k, m, d, b), point, leftLegs, rightLegs))
				refinement := arg.Unfolded(square, SitePointSpanDef)
				composable := arg.Have(
					"r can be followed by j, and q by h",
					"C.target(r) = C.source(j) ∧ C.target(q) = C.source(h)",
					By(Normalized, refinement, leftLegs, rightLegs))
				outer := arg.Have(
					"j ∘ r and h ∘ q, with the lift e, are a pointed span over x and v",
					"site_point_span(C, P, a, U, x, W, v, C.compose(j, r), C.compose(h, q), e)",
					Simp(Fwd(SitePointSpanDef)),
					By(
						leftLegs,
						rightLegs,
						refinement,
						composable,
						composite.At(r, j),
						composite.At(q, h),
						lifts.twoSteps.At(r, j, e),
						lifts.twoSteps.At(q, h, e)))
				agree := arg.Have(
					"s and w have one restriction along the outer span",
					"res(C.compose(j, r), s) = res(C.compose(h, q), w)",
					CalcEq(
						Leg(
							arg.TermAs[D]("res(r, res(j, s))"),
							"restrict s along j, then along r",
							By(restrictions.TwoSteps.At(r, j, s), refinement, leftLegs, section)),
						Leg(
							arg.TermAs[D]("res(r, res(k, t))"),
							"s and t agree along j and k",
							By(Normalized, left)),
						Leg(
							arg.TermAs[D]("res(C.compose(k, r), t)"),
							"restricting t along k, then along r, is restricting it along k ∘ r",
							By(Normalized, restrictions.TwoSteps.At(r, k, t), refinement, leftLegs, middle.section)),
						Leg(
							arg.TermAs[D]("res(C.compose(m, q), t)"),
							"the square commutes",
							By(Normalized, square)),
						Leg(
							arg.TermAs[D]("res(q, res(m, t))"),
							"restrict t along m, then along q",
							By(restrictions.TwoSteps.At(q, m, t), refinement, rightLegs, middle.section)),
						Leg(
							arg.TermAs[D]("res(q, res(h, w))"),
							"t and w agree along m and h",
							By(Normalized, right)),
						FinalLeg(
							"restricting w along h, then along q, is restricting it along h ∘ q",
							By(restrictions.TwoSteps.At(q, h, w), refinement, rightLegs, last.section))))
				arg.Show(
					"the outer span witnesses that w agrees with s",
					By(
						InSiteGerm.At(C, P, a, F, res, U, W, x, v, s, w),
						outer,
						agree,
						last.object,
						last.lift,
						last.section))
			})
		return ctx.Theorem(headline, func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			point Fact,
			F *Arrow2[A, D, Bool],
			res *Arrow2[M, D, D],
			presheaf Fact,
		) {
			lifts := readPoint(arg, point)
			arg.Do(
				Simp(
					Fwd(equivalence.EquivalenceOn),
					Fwd(pairs.ForallPair.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())),
					Fwd(pairs.ForallPair.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())),
					projections,
					Fwd(lawfulTriple)),
				SplitConjAll(
					Case(
						"the identity of the object, taken twice, relates a lawful triple to itself",
						Derive(func(b *Argument) {
							U := b.FixAs[A]("U")
							x := b.FixAs[Z]("x")
							s := b.FixAs[D]("s")
							triple := b.Assume()
							span := b.Have(
								"the identity of U taken twice, with x, is a pointed span over x and x",
								"site_point_span(C, P, a, U, x, U, x, C.identity(U), C.identity(U), x)",
								Simp(Fwd(SitePointSpanDef)),
								By(
									Normalized,
									triple,
									lifts.fix.At(U, x),
									category.IdentityMorphism.Read(lifts.category).AsFact().At(U)))
							b.Show(
								"s has one restriction along the two legs",
								By(InSiteGerm.At(C, P, a, F, res, U, U, x, x, s, s), span, triple))
						})),
					Case(
						"exchanging the legs of a pointed span reverses an agreement",
						Derive(func(b *Argument) {
							U := b.FixAs[A]("U")
							x := b.FixAs[Z]("x")
							s := b.FixAs[D]("s")
							V := b.FixAs[A]("V")
							y := b.FixAs[Z]("y")
							t := b.FixAs[D]("t")
							triples := b.Assume()
							other := readGerm(b, b.Assume())
							_, _, _, agree := b.Unpack3As[M, M, Z](other.agreement, "g", "h", "z")
							reversed := b.Have(
								"h and g, with the lift z, are a pointed span over y and x",
								"site_point_span(C, P, a, V, y, U, x, h, g, z)",
								Simp(Fwd(SitePointSpanDef)),
								By(Normalized, b.Unfolded(agree, SitePointSpanDef)))
							b.Show(
								"t and s have one restriction along the exchanged legs",
								By(InSiteGerm.At(C, P, a, F, res, V, U, y, x, t, s), reversed, agree, triples))
						})),
					Case(
						"two agreements compose along a common refinement of the legs into the middle object",
						By(compose, point, presheaf))))
		})
	}),
})}

// SiteGermEqual — two sections over objects with lifts have one germ exactly
// when they agree along a pointed common refinement of the two lifts: the germ
// of a triple is its class under the germ equivalence, the germ of a lawful
// triple holds lawful triples only, so equal germs are the relation, which is
// agreement along a pointed span (InSiteGerm).
var SiteGermEqual = siteGermEqualThm{family.Add(registry.ProofEntry{
	Name: "SiteGermEqual",
	Key:  "prop_b016b3a6e79477ae",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀s t:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_presheaf(C, F, res)",
			"U ∈ C.objects",
			"V ∈ C.objects",
			"x ∈ P(U)",
			"y ∈ P(V)",
			"s ∈ F(U)",
			"t ∈ F(V)",
		},
		Conclusion: "site_germ(C, P, a, F, res, U, x, s) = site_germ(C, P, a, F, res, V, y, t) ⇔ " +
			"∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, s) = res(h, t)",
		Abbrev: Abbrev{
			{Name: "lawful", Text: "{p:prod(A, prod(Z, D)) | " +
				"    fst(p) ∈ C.objects ∧ fst(snd(p)) ∈ P(fst(p)) ∧ snd(snd(p)) ∈ F(fst(p))}"},
			{Name: "agree", Text: "λp:prod(A, prod(Z, D)). λq:prod(A, prod(Z, D)). " +
				"    q ∈ site_germ(C, P, a, F, res, fst(p), fst(snd(p)), snd(snd(p)))"},
		},
	},
		func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			point Fact,
			F *Arrow2[A, D, Bool],
			res *Arrow2[M, D, D],
			presheaf Fact,
			U, V *Expr[A],
			x, y *Expr[Z],
			s, t *Expr[D],
			uObject, vObject, xLift, yLift, sSection, tSection Fact,
		) {
			fstOuter := pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())
			sndOuter := pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())
			fstInner := pairs.Fst.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())
			sndInner := pairs.Snd.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())
			projections := RuleSet(Fwd(fstOuter), Fwd(sndOuter), Fwd(fstInner), Fwd(sndInner))
			equivalent := arg.Simplified(
				GroupPremises(point, presheaf, SiteGermEquivalence.At(C, P, a, F, res)))
			lawful := arg.Have(
				"both triples are lawful",
				"(U, x, s) ∈ «lawful» ∧ (V, y, t) ∈ «lawful»",
				BySets(uObject, vObject, xLift, yLift, sSection, tSection, fstOuter, sndOuter, fstInner, sndInner))
			closed := arg.Have(
				"the germ of a lawful triple holds lawful triples only",
				"∀u v:prod(A, prod(Z, D)). u ∈ «lawful» ∧ «agree»(u, v) ⇒ v ∈ «lawful»",
				Simp(
					Fwd(pairs.ForallPair.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Prod[Z, D]]())),
					Fwd(pairs.ForallPair.Inst(TypeBinder.BindA[Z](), TypeBinder.BindB[D]())),
					projections,
					Fwd(InSiteGerm)),
				BySets(fstOuter, sndOuter, fstInner, sndInner))
			classes := arg.Have(
				"the class of a triple under the germ equivalence is its germ",
				"∀p:prod(A, prod(Z, D)). "+
					"    equivalence_class(«agree», p) = site_germ(C, P, a, F, res, fst(p), fst(snd(p)), snd(snd(p)))",
				Simp(Fwd(set_basic.Extension.Inst[Prod[A, Prod[Z, D]]]()), Fwd(equivalence.InClass)),
				Basic())
			triple, other :=
				arg.TermAs[Prod[A, Prod[Z, D]]]("(U, x, s)"), arg.TermAs[Prod[A, Prod[Z, D]]]("(V, y, t)")
			sameClass := arg.Simplified(
				GroupPremises(
					lawful, closed, equivalence.ClassEqIffClosed.Read(equivalent).AsFact().At(triple, other)),
				Fwd(classes),
				projections)
			arg.Show(
				"so equal germs are equal classes, the relation, which is agreement along a pointed span",
				By(sameClass, vObject, yLift, tSection, InSiteGerm.At(C, P, a, F, res, U, V, x, y, s, t)))
		}),
})}

// pointLaws is a filtering copresheaf of lifts read through its laws: the
// category, the functor laws of the lifts, and the two clauses of
// cofilteredness the germs are built on.
type pointLaws struct {
	category, carry, fix, twoSteps, refine, equalize Fact
}

// readPoint reads a filtering copresheaf of lifts through its laws.
func readPoint(a *Argument, point Fact) pointLaws {
	laws := a.Conjuncts(
		a.Unfolded(FilteringFunctor.Read(point).AsFact(), SiteCopresheafDef),
		"C is a category",
		"morphisms carry lifts to lifts",
		"identities fix lifts",
		"a composite carries a lift in two steps")
	return pointLaws{
		category: laws[0],
		carry:    laws[1],
		fix:      laws[2],
		twoSteps: laws[3],
		refine:   FilteringSpan.Read(point).AsFact(),
		equalize: FilteringEqualize.Read(point).AsFact(),
	}
}

// germMember is a triple in a germ read by InSiteGerm: an object, a lift to
// it, a section over it, and its agreement with the germ's section along a
// pointed span.
type germMember struct {
	object, lift, section, agreement Fact
}

// readGerm opens a membership in a germ to its four parts.
func readGerm(a *Argument, member Fact) germMember {
	parts := a.Conjuncts(
		a.Simplified(member, Fwd(InSiteGerm)),
		"its object is an object of the category",
		"its lift lies over that object",
		"its section is a section over that object",
		"it agrees with the germ's section along a pointed span")
	return germMember{object: parts[0], lift: parts[1], section: parts[2], agreement: parts[3]}
}
