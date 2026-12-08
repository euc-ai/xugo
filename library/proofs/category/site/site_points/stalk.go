package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteGermRestrict — restricting a section along a morphism keeps its germ at
// a lift over the source: the morphism and the identity of its source, with
// the lift itself, are a pointed span along which the two sections agree.
var SiteGermRestrict = siteGermRestrictThm{family.Add(registry.ProofEntry{
	Name: "SiteGermRestrict",
	Key:  "prop_9ffdb3f8404ae39",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀f:M. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_presheaf(C, F, res)",
			"f ∈ C.morphisms",
			"x ∈ P(C.source(f))",
			"s ∈ F(C.target(f))",
		},
		Conclusion: "site_germ(C, P, a, F, res, C.target(f), a(f, x), s) = " +
			"site_germ(C, P, a, F, res, C.source(f), x, res(f, s))",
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
			f *Expr[M],
			x *Expr[Z],
			s *Expr[D],
			morphism, lift, section Fact,
		) {
			lifts := readPoint(arg, point)
			sections := site.ReadPresheaf(arg, presheaf)
			from, to := arg.TermAs[A]("C.source(f)"), arg.TermAs[A]("C.target(f)")
			restriction := arg.TermAs[D]("res(f, s)")
			ends := arg.Have(
				"both ends of f are objects",
				"C.source(f) ∈ C.objects ∧ C.target(f) ∈ C.objects",
				By(morphism, category.MorphismEnds.Read(lifts.category).AsFact().At(f)))
			restricted := arg.Have(
				"the restriction is a section over the source of f",
				"res(f, s) ∈ F(C.source(f))",
				By(sections.Carry.At(f, s), morphism, section))
			image := arg.Have(
				"f carries x to a lift over its target",
				"a(f, x) ∈ P(C.target(f))",
				By(lifts.carry.At(f, x), morphism, lift))
			span := arg.Have(
				"f and the identity of its source, with the lift x, are a pointed span over a(f, x) and x",
				"site_point_span(C, P, a, C.target(f), a(f, x), C.source(f), x, f, C.identity(C.source(f)), x)",
				Simp(Fwd(SitePointSpanDef)),
				By(
					morphism,
					lift,
					ends,
					lifts.fix.At(from, x),
					category.IdentityMorphism.Read(lifts.category).AsFact().At(from)))
			represents := arg.Have(
				"the restriction lies in the germ of s",
				"(C.source(f), x, res(f, s)) ∈ site_germ(C, P, a, F, res, C.target(f), a(f, x), s)",
				By(
					InSiteGerm.At(C, P, a, F, res, to, from, arg.TermAs[Z]("a(f, x)"), x, s, restriction),
					span,
					sections.Fix.At(from, restriction),
					ends,
					lift,
					restricted))
			arg.Show(
				"and a section in the germ of another has the same germ",
				By(
					SiteGermEqual.At(C, P, a, F, res, to, from, arg.TermAs[Z]("a(f, x)"), x, s, restriction),
					InSiteGerm.At(C, P, a, F, res, to, from, arg.TermAs[Z]("a(f, x)"), x, s, restriction),
					point,
					presheaf,
					ends,
					image,
					lift,
					section,
					restricted,
					represents))
		}),
})}

// InSiteStalk — the carrier consists of germs of sections at lifts over objects.
var InSiteStalk = inSiteStalkThm{family.Add(registry.ProofEntry{
	Name: "InSiteStalk",
	Key:  "prop_c22c0b7fb9b005a7",
	Build: family.Theorem("∀C:category_ops(A, M). "+
		"∀P:(A → set(Z)). "+
		"∀a:(M → Z → Z). "+
		"∀F:(A → module_ops(B, D)). "+
		"∀res:(M → D → D). "+
		"∀γ:set(prod(A, prod(Z, D))). "+
		"    γ ∈ site_stalk(C, P, a, F, res).carrier ⇔ "+
		"    ∃U:A. ∃x:Z. ∃s:D. "+
		"        γ = site_germ(C, P, a, λW:A. F(W).carrier, res, U, x, s) ∧ "+
		"        U ∈ C.objects ∧ "+
		"        x ∈ P(U) ∧ "+
		"        s ∈ F(U).carrier",
		func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			γ *Expr[Set[Prod[A, Prod[Z, D]]]],
		) {
			arg.Do(Simp(Fwd(SiteStalkDef), Fwd(module_record.ModCarrierDef)), Simp(
				Fwd(set_basic.SetMemberDef.Inst[Set[Prod[A, Prod[Z, D]]]]()),
				Fwd(set_basic.SetComprehensionDef.Inst[Set[Prod[A, Prod[Z, D]]]]()),
				Fwd(set_basic.ComprehensionSpecDef.Inst[Set[Prod[A, Prod[Z, D]]]]())))
			arg.Iff()
			arg.Forward(
				"read a representative from the carrier",
				func(b *Argument, witness Fact) {
					b.Show(
						"its germ is γ",
						By(Normalized, witness))
				})
			arg.Backward(
				"a lawful representative contributes its germ",
				func(b *Argument, witness Fact) {
					b.Show(
						"the triple satisfies the carrier condition",
						By(Normalized, witness))
				})
		}),
})}

// SiteStalkMapGerm — the stalk map of a family of maps of sections that
// commutes with restriction sends the germ of a section to the germ of its
// image: a representative of the germ agrees with the section along a pointed
// span, and the images agree along the same span, so every image germ the
// union takes is the germ of the image of the section.
var SiteStalkMapGerm = siteStalkMapGermThm{family.Add(registry.ProofEntry{
	Name: "SiteStalkMapGerm",
	Key:  "prop_b3342fe64570e0ab",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → set(E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_presheaf(C, G, res')",
			"∀U:A. ∀s:D. U ∈ C.objects ∧ s ∈ F(U) ⇒ φ(U, s) ∈ G(U)",
			"∀f:M. ∀s:D. " +
				"    f ∈ C.morphisms ∧ s ∈ F(C.target(f)) ⇒ φ(C.source(f), res(f, s)) = res'(f, φ(C.target(f), s))",
			"U ∈ C.objects",
			"x ∈ P(U)",
			"s ∈ F(U)",
		},
		Conclusion: "site_stalk_map(C, P, a, G, res', φ, site_germ(C, P, a, F, res, U, x, s)) = " +
			"site_germ(C, P, a, G, res', U, x, φ(U, s))",
	},
		func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			point Fact,
			F *Arrow2[A, D, Bool],
			res *Arrow2[M, D, D],
			G *Arrow2[A, E, Bool],
			resʹ *Arrow2[M, E, E],
			target Fact,
			φ *Arrow2[A, D, E],
			closed, natural Fact,
			U *Expr[A],
			x *Expr[Z],
			s *Expr[D],
			object, lift, section Fact,
		) {
			lifts := readPoint(arg, point)
			image := arg.TermAs[E]("φ(U, s)")
			identity := arg.Have(
				"the identity of U taken twice, with x, is a pointed span over x and x",
				"site_point_span(C, P, a, U, x, U, x, C.identity(U), C.identity(U), x)",
				Simp(Fwd(SitePointSpanDef)),
				By(
					Normalized,
					object,
					lift,
					lifts.fix.At(U, x),
					category.IdentityMorphism.Read(lifts.category).AsFact().At(U)))
			own := arg.Have(
				"s lies in its own germ",
				"(U, x, s) ∈ site_germ(C, P, a, F, res, U, x, s)",
				By(InSiteGerm.At(C, P, a, F, res, U, U, x, x, s, s), identity, object, lift, section))
			images := arg.Have(
				"every representative of the germ of s has the germ of φ(U, s) for the germ of its image",
				Statement{
					Binders: "∀V:A. ∀y:Z. ∀t:D.",
					Hypotheses: []string{
						"(V, y, t) ∈ site_germ(C, P, a, F, res, U, x, s)",
					},
					Conclusion: "site_germ(C, P, a, G, res', V, y, φ(V, t)) = " +
						"site_germ(C, P, a, G, res', U, x, φ(U, s))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[A]("V")
					y := b.FixAs[Z]("y")
					t := b.FixAs[D]("t")
					other := readGerm(b, b.Assume())
					g, h, _, agree := b.Unpack3As[M, M, Z](other.agreement, "g", "h", "z")
					legs := b.Unfolded(agree, SitePointSpanDef)
					otherImage := b.TermAs[E]("φ(V, t)")
					sectionsOfG := b.Have(
						"both images are sections of G",
						"φ(U, s) ∈ G(U) ∧ φ(V, t) ∈ G(V)",
						By(closed.At(U, s), closed.At(V, t), object, section, other.object, other.section))
					imagesAgree := b.Have(
						"the images agree along g and h, as s and t do",
						"res'(g, φ(U, s)) = res'(h, φ(V, t))",
						CalcEq(
							Leg(
								b.TermAs[E]("φ(C.source(g), res(g, s))"),
								"φ commutes with restriction along g",
								By(Normalized, natural.At(g, s), legs, section)),
							Leg(
								b.TermAs[E]("φ(C.source(h), res(h, t))"),
								"s and t agree along g and h, which share their source",
								By(legs)),
							FinalLeg(
								"φ commutes with restriction along h",
								By(Normalized, natural.At(h, t), legs, other.section))))
					represents := b.Have(
						"the image of t lies in the germ of the image of s",
						"(V, y, φ(V, t)) ∈ site_germ(C, P, a, G, res', U, x, φ(U, s))",
						By(
							InSiteGerm.At(C, P, a, G, resʹ, U, V, x, y, image, otherImage),
							agree,
							imagesAgree,
							other.object,
							other.lift,
							sectionsOfG))
					b.Show(
						"and a section in the germ of another has the same germ",
						By(
							SiteGermEqual.At(C, P, a, G, resʹ, U, V, x, y, image, otherImage),
							InSiteGerm.At(C, P, a, G, resʹ, U, V, x, y, image, otherImage),
							point,
							target,
							object,
							other.object,
							lift,
							other.lift,
							sectionsOfG,
							represents))
				}))
			arg.Show(
				"the union of the image germs is their common value",
				Unfold(SiteStalkMapDef),
				BySets(own, images))
		}),
})}

// SiteGermOperation — an operation on the sections of a presheaf of modules
// that keeps sections and commutes with restriction acts on germs: the germs
// of its values at the representatives of the germ of s are the one germ of
// its value at s. The union is the stalk map of the operation, which
// SiteStalkMapGerm computes; the stalk's negation and scalar multiplication
// are this union at F(W).neg and F(W).smul(c), with which the linear
// restrictions commute.
var SiteGermOperation = siteGermOperationThm{family.Add(registry.ProofEntry{
	Name: "SiteGermOperation",
	Key:  "prop_9cfdcc29d16cc52b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀op:(A → D → D). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"site_presheaf(C, λW:A. F(W).carrier, res)",
			"∀W:A. ∀u:D. W ∈ C.objects ∧ u ∈ F(W).carrier ⇒ op(W, u) ∈ F(W).carrier",
			"∀g:M. ∀u:D. " +
				"    g ∈ C.morphisms ∧ u ∈ F(C.target(g)).carrier ⇒ " +
				"    op(C.source(g), res(g, u)) = res(g, op(C.target(g), u))",
			"U ∈ C.objects",
			"x ∈ P(U)",
			"s ∈ F(U).carrier",
		},
		Conclusion: "⋃{«germ»(V, y, op(V, t)) | V:A, y:Z, t:D | (V, y, t) ∈ «germ»(U, x, s)} = " +
			"«germ»(U, x, op(U, s))",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
		},
	},
		func(
			arg *Argument,
			C *Expr[CategoryOps[A, M]],
			P *Arrow2[A, Z, Bool],
			a *Arrow2[M, Z, Z],
			point Fact,
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			sections Fact,
			op *Arrow2[A, D, D],
			closed, natural Fact,
			U *Expr[A],
			x *Expr[Z],
			s *Expr[D],
			object, lift, section Fact,
		) {
			carriers := arg.TermAs[Fun2[A, D, Bool]]("λW:A. F(W).carrier")
			induced := arg.Simplified(
				GroupPremises(
					point,
					sections,
					closed,
					natural,
					object,
					lift,
					section,
					SiteStalkMapGerm.At(C, P, a, carriers, res, carriers, res, op, U, x, s)),
				Fwd(SiteStalkMapDef))
			arg.Show(
				"the union is the stalk map of op at the germ of s",
				By(induced))
		}),
})}
