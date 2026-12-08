// The action on the stalk of an action on the lifts of a point: a natural
// automorphism of the lifts moves each germ by moving its representative
// lift (stalkGermLiftTransport, SiteStalkActionGerm), and a group acting
// on the lifts by such automorphisms acts on the stalk by linear maps
// (SiteStalkActionModule).

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// actingGroup is the type of the members of a group acting on the lifts, the
// statement letter C; the closures below name their category binder C.
type actingGroup = C

// SiteStalkActionDef — The action on the stalk of an action q on the lifts of a point: a member g moves each representative (U, x, s) of a germ to (U, q(g, U, x), s).
var SiteStalkActionDef = siteStalkActionDefThm{family.Define(registry.DefEntry{
	Name:  "SiteStalkActionDef",
	Key:   "prop_1a8e53bfbf851dda",
	Const: "site_stalk_action",
	Type:  "(C → A → Z → Z) → C → set(prod(A, prod(Z, D))) → set(prod(A, prod(Z, D)))",
	Equations: []string{
		"∀q:(C → A → Z → Z). ∀g:C. ∀γ:set(prod(A, prod(Z, D))). " +
			"    site_stalk_action(q, g, γ) = " +
			"    image(λw:prod(A, prod(Z, D)). (fst(w), q(g, fst(w), fst(snd(w))), snd(snd(w))), γ)",
	},
	Reading: "A germ is a set of representatives (U, x, s), a section s over U at a lift " +
		"x; g keeps the object and the section and moves the lift. When each q(g) is a natural " +
		"automorphism of the lifts the image of a germ is again a germ (SiteStalkActionGerm).",
})}

// pointedSpanLiftTransport — a natural endomorphism q of the lifts carries
// a pointed span of x and y to a pointed span of q(x) and q(y) with the
// same arrows, at the moved lift of its source.
var pointedSpanLiftTransport = pointedSpanLiftTransportThm{family.Add(registry.ProofEntry{
	Name: "pointedSpanLiftTransport",
	Key:  "prop_53e89d6b0ba3412b",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀q:(A → Z → Z). " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀g h:M. " +
			"∀z:Z.",
		Hypotheses: []string{
			"category(C)",
			"(∀W:A. ∀w:Z. W ∈ C.objects ∧ w ∈ P(W) ⇒ q(W, w) ∈ P(W)) ∧ " +
				"(∀f:M. ∀w:Z. " +
				"    f ∈ C.morphisms ∧ w ∈ P(C.source(f)) ⇒ a(f, q(C.source(f), w)) = q(C.target(f), a(f, w)))",
			"site_point_span(C, P, a, U, x, V, y, g, h, z)",
		},
		Conclusion: "site_point_span(C, P, a, U, q(U, x), V, q(V, y), g, h, q(C.source(g), z))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		q *Arrow2[A, Z, Z],
		U, V *Expr[A],
		x, y *Expr[Z],
		g, h *Expr[M],
		z *Expr[Z],
		cat, natural, span Fact,
	) {
		lift := b.Conjuncts(
			natural,
			"q keeps the lifts",
			"q commutes with the push")
		parts := b.Conjuncts(
			b.Unfolded(span, SitePointSpanDef),
			"first arrow",
			"second arrow",
			"common source",
			"first target",
			"second target",
			"common lift",
			"first push",
			"second push")
		source := b.TermAs[A]("C.source(g)")
		object := b.Have(
			"the common source is an object",
			"C.source(g) ∈ C.objects",
			By(parts[0], category.MorphismEnds.Read(cat).AsFact().At(g)))
		w := b.Have(
			"the moved lift lies over the common source",
			"q(C.source(g), z) ∈ P(C.source(g))",
			By(object, parts[5], lift[0].At(source, z)))
		left := b.Have(
			"the first arrow pushes the moved lift to the moved first lift",
			"a(g, q(C.source(g), z)) = q(U, x)",
			By(Normalized, parts[0], parts[3], parts[5], parts[6], lift[1].At(g, z)))
		right := b.Have(
			"the second arrow pushes the moved lift to the moved second lift",
			"a(h, q(C.source(g), z)) = q(V, y)",
			By(Normalized, parts[1], parts[2], parts[4], parts[5], parts[7], lift[1].At(h, z)))
		b.Show(
			"the moved lifts are joined by the same arrows",
			Simp(Fwd(SitePointSpanDef)),
			By(span, parts[0], parts[1], parts[2], parts[3], parts[4], w, left, right))
	}),
})}

// stalkGermLiftTransport — a natural automorphism q of the lifts, with
// inverse r, moves the germ of s at the lift x of U to the germ of s at
// q(x): moving the representatives of a germ moves their pointed spans.
var stalkGermLiftTransport = stalkGermLiftTransportThm{family.Add(registry.ProofEntry{
	Name: "stalkGermLiftTransport",
	Key:  "prop_579463ee8cdfb0b6",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀q r:(A → Z → Z). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"category(C)",
			"U ∈ C.objects",
			"(∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ q(V, y) ∈ P(V)) ∧ " +
				"(∀f:M. ∀y:Z. " +
				"    f ∈ C.morphisms ∧ y ∈ P(C.source(f)) ⇒ a(f, q(C.source(f), y)) = q(C.target(f), a(f, y)))",
			"(∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ r(V, y) ∈ P(V)) ∧ " +
				"(∀f:M. ∀y:Z. " +
				"    f ∈ C.morphisms ∧ y ∈ P(C.source(f)) ⇒ a(f, r(C.source(f), y)) = r(C.target(f), a(f, y)))",
			"∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ q(V, r(V, y)) = y ∧ r(V, q(V, y)) = y",
			"x ∈ P(U)",
		},
		Conclusion: "image(«move», «germ»(U, x, s)) = «germ»(U, q(U, x), s)",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ(C, P, a, F, res)"},
			{Name: "move", Text: "λw:prod(A, prod(Z, D)). (fst(w), q(fst(w), fst(snd(w))), snd(snd(w)))"},
			{Name: "back", Text: "λw:prod(A, prod(Z, D)). (fst(w), r(fst(w), fst(snd(w))), snd(snd(w)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow2[A, D, Bool],
		res *Arrow2[M, D, D],
		q, r *Arrow2[A, Z, Z],
		U *Expr[A],
		x *Expr[Z],
		s *Expr[D],
		cat, object, forward, backward, inverses, in Fact,
	) {
		type germTriple = Prod[A, Prod[Z, D]]
		move := b.TermAs[Fun[germTriple, germTriple]]("«move»")
		source := b.TermAs[Set[germTriple]]("«germ»(U, x, s)")
		shift := b.TermAs[Z]("q(U, x)")
		b.Do(Simp(Fwd(set_basic.Extension)), Derive(func(c *Argument) {
			w := c.FixAs[germTriple]("w")
			V := c.TermAs[A]("fst(w)")
			y := c.TermAs[Z]("fst(snd(w))")
			t := c.TermAs[D]("snd(snd(w))")
			eta := c.Have(
				"the triple is determined by its three coordinates",
				"(fst(w), fst(snd(w)), snd(snd(w))) = w",
				By(pairs.PairEta.At(w), pairs.PairEta.At(c.TermAs[Prod[Z, D]]("snd(w)"))))
			c.Iff()
			c.Forward(
				"moving a representative moves its pointed span",
				func(d *Argument, image Fact) {
					p, pre := d.ObtainAs[germTriple](
						"choose a representative it is the image of",
						"∃p:prod(A, prod(Z, D)). p ∈ «germ»(U, x, s) ∧ w = «move»(p)",
						By(image, set_basic.InImage.At(move, source, w)))
					V0 := d.TermAs[A]("fst(p)")
					y0 := d.TermAs[Z]("fst(snd(p))")
					t0 := d.TermAs[D]("snd(snd(p))")
					rep := d.Have(
						"the representative is a section at a lift, joined to (U, x, s) by a pointed span",
						"fst(p) ∈ C.objects ∧ "+
							"fst(snd(p)) ∈ P(fst(p)) ∧ "+
							"snd(snd(p)) ∈ F(fst(p)) ∧ "+
							"(∃g h:M. ∃z:Z. "+
							"    site_point_span(C, P, a, U, x, fst(p), fst(snd(p)), g, h, z) ∧ "+
							"    res(g, s) = res(h, snd(snd(p))))",
						By(
							Normalized,
							pre,
							pairs.PairEta.At(p),
							pairs.PairEta.At(d.TermAs[Prod[Z, D]]("snd(p)")),
							At(InSiteGerm, C, P, a, F, res, U, V0, x, y0, s, t0)))
					parts := d.Conjuncts(
						rep,
						"its object",
						"its lift",
						"its section",
						"the span joining it")
					_, _, _, span := d.Unpack3(parts[3], "g", "h", "z")
					g, h, z := d.TermAs[M]("g"), d.TermAs[M]("h"), d.TermAs[Z]("z")
					newLift := d.Have(
						"the moved lifts are joined by the same span",
						"site_point_span(C, P, a, U, q(U, x), fst(p), q(fst(p), fst(snd(p))), g, h, q(C.source(g), z))",
						By(cat, forward, span, At(pointedSpanLiftTransport, C, P, a, q, U, V0, x, y0, g, h, z)))
					keep := d.Have(
						"the moved lift lies over the same object",
						"q(fst(p), fst(snd(p))) ∈ P(fst(p))",
						By(
							parts[0],
							parts[1],
							d.Conjuncts(
								forward,
								"q keeps the lifts",
								"q commutes with the push")[0].At(V0, y0)))
					moved := d.Have(
						"the moved representative belongs to the germ at the moved lift",
						"«move»(p) ∈ «germ»(U, q(U, x), s)",
						By(
							Normalized,
							parts[0],
							parts[2],
							keep,
							newLift,
							span,
							At(InSiteGerm, C, P, a, F, res, U, V0, shift, d.TermAs[Z]("q(fst(p), fst(snd(p)))"), s, t0)))
					d.Show(
						"the given triple is the moved representative",
						By(pre, moved))
				})
			c.Backward(
				"the inverse moves a representative back",
				func(d *Argument, member Fact) {
					rep := d.Have(
						"the triple is a section at a lift, joined to (U, q(U, x), s) by a pointed span",
						"fst(w) ∈ C.objects ∧ "+
							"fst(snd(w)) ∈ P(fst(w)) ∧ "+
							"snd(snd(w)) ∈ F(fst(w)) ∧ "+
							"(∃g h:M. ∃z:Z. "+
							"    site_point_span(C, P, a, U, q(U, x), fst(w), fst(snd(w)), g, h, z) ∧ "+
							"    res(g, s) = res(h, snd(snd(w))))",
						By(Normalized, member, eta, At(InSiteGerm, C, P, a, F, res, U, V, shift, y, s, t)))
					parts := d.Conjuncts(
						rep,
						"its object",
						"its lift",
						"its section",
						"the span joining it")
					_, _, _, span := d.Unpack3(parts[3], "g", "h", "z")
					g, h, z := d.TermAs[M]("g"), d.TermAs[M]("h"), d.TermAs[Z]("z")
					prior := d.Have(
						"moving back gives a span at the original lift",
						"site_point_span(C, P, a, U, x, fst(w), r(fst(w), fst(snd(w))), g, h, r(C.source(g), z))",
						By(
							Normalized,
							cat,
							object,
							backward,
							span,
							in,
							inverses.At(U, x),
							At(pointedSpanLiftTransport, C, P, a, r, U, V, shift, y, g, h, z)))
					oldLift := d.Have(
						"the lift moved back lies over the same object",
						"r(fst(w), fst(snd(w))) ∈ P(fst(w))",
						By(
							parts[0],
							parts[1],
							d.Conjuncts(
								backward,
								"r keeps the lifts",
								"r commutes with the push")[0].At(V, y)))
					oldGerm := d.Have(
						"the triple moved back belongs to the original germ",
						"«back»(w) ∈ «germ»(U, x, s)",
						By(
							parts[0],
							parts[2],
							oldLift,
							prior,
							span,
							At(InSiteGerm, C, P, a, F, res, U, V, x, d.TermAs[Z]("r(fst(w), fst(snd(w)))"), s, t)))
					eq := d.Have(
						"moving the triple back and forth returns it",
						"«move»(«back»(w)) = w",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(Normalized, parts[0], parts[1], eta, inverses.At(V, y)))
					d.Show(
						"the triple moved back is a representative it is the image of",
						Simp(Fwd(set_basic.InImage)),
						Derive(func(e *Argument) {
							e.Take(e.TermAs[germTriple]("«back»(w)"))
							e.Show(
								"it lies in the germ and moves to the triple",
								By(oldGerm, eq))
						}))
				})
		}))
	}),
})}

// SiteStalkActionGerm — When q(g) and q(h) are mutually inverse natural automorphisms of the lifts of a point, g moves the germ of a section s at a lift x of U to the germ of s at q(g, U, x).
var SiteStalkActionGerm = siteStalkActionGermThm{family.Add(registry.ProofEntry{
	Name: "SiteStalkActionGerm",
	Key:  "prop_e3d79e1e739bb3f2",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀q:(C → A → Z → Z). " +
			"∀g h:C. " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D.",
		Hypotheses: []string{
			"category(C)",
			"«natural»(g)",
			"«natural»(h)",
			"∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ q(g, V, q(h, V, y)) = y ∧ q(h, V, q(g, V, y)) = y",
			"U ∈ C.objects",
			"x ∈ P(U)",
		},
		Conclusion: "site_stalk_action(q, g, site_germ(C, P, a, F, res, U, x, s)) = " +
			"site_germ(C, P, a, F, res, U, q(g, U, x), s)",
		Abbrev: Abbrev{
			{Name: "natural", Text: "λk:C. " +
				"    (∀V:A. ∀y:Z. V ∈ C.objects ∧ y ∈ P(V) ⇒ q(k, V, y) ∈ P(V)) ∧ " +
				"    (∀f:M. ∀y:Z. " +
				"        f ∈ C.morphisms ∧ y ∈ P(C.source(f)) ⇒ " +
				"        a(f, q(k, C.source(f), y)) = q(k, C.target(f), a(f, y)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow2[A, D, Bool],
		res *Arrow2[M, D, D],
		q *Expr[Fun3[actingGroup, A, Z, Z]],
		g, h *Expr[actingGroup],
		U *Expr[A],
		x *Expr[Z],
		s *Expr[D],
		cat, forward, backward, inverses, object, in Fact,
	) {
		b.Show(
			"the action of g is the germ map of the natural automorphism q(g)",
			Simp(Fwd(SiteStalkActionDef)),
			By(
				cat,
				object,
				forward,
				backward,
				inverses,
				in,
				At(stalkGermLiftTransport, C, P, a, F, res,
					b.TermAs[Fun2[A, Z, Z]]("q(g)"), b.TermAs[Fun2[A, Z, Z]]("q(h)"), U, x, s)))
	}),
})}

// SiteStalkActionModule — A group acting on the lifts of a point by natural automorphisms acts on the stalk of a presheaf of modules there by linear maps, each moving the lift of a germ's representatives.
var SiteStalkActionModule = siteStalkActionModuleThm{family.Add(registry.ProofEntry{
	Name: "SiteStalkActionModule",
	Key:  "prop_eff16fd722b98a70",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:group_ops(C). " +
			"∀q:(C → A → Z → Z).",
		Hypotheses: []string{
			"filtering_copresheaf(C, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"group_on(G)",
			"∀g:C. g ∈ G.carrier ⇒ «natural»(g)",
			"∀U:A. ∀x:Z. x ∈ P(U) ⇒ q(G.one, U, x) = x",
			"∀g h:C. ∀U:A. ∀x:Z. " +
				"    g ∈ G.carrier ∧ h ∈ G.carrier ∧ x ∈ P(U) ⇒ q(G.mul(g, h), U, x) = q(g, U, q(h, U, x))",
		},
		Conclusion: "group_module(R, G, «stalk», site_stalk_action(q))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(C, P, a, F, res)"},
			{Name: "germ", Text: "site_germ(C, P, a, λU:A. F(U).carrier, res)"},
			{Name: "natural", Text: "λk:C. " +
				"    (∀U:A. ∀x:Z. U ∈ C.objects ∧ x ∈ P(U) ⇒ q(k, U, x) ∈ P(U)) ∧ " +
				"    (∀f:M. ∀x:Z. " +
				"        f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ " +
				"        a(f, q(k, C.source(f), x)) = q(k, C.target(f), a(f, x)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Expr[group.GroupOps[actingGroup]],
		q *Expr[Fun3[actingGroup, A, Z, Z]],
		filtering, presheaf, groupOn, natural, unit, multiply Fact,
	) {
		type germSet = Set[Prod[A, Prod[Z, D]]]
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(FilteringFunctor.Read(filtering).AsFact(), SiteCopresheafDef))
		fibres := b.TermAs[Fun2[A, D, Bool]]("λU:A. F(U).carrier")
		stalk := b.Conjuncts(
			b.Have(
				"the stalk is a module and taking germs is linear on every lift",
				"module_on(R, «stalk») ∧ "+
					"(∀U:A. ∀x:Z. U ∈ C.objects ∧ x ∈ P(U) ⇒ module_homomorphism(R, F(U), «stalk», «germ»(U, x)))",
				By(filtering, presheaf, At(StalkModule, R, C, P, a, F, res))),
			"the stalk is a module",
			"taking germs is linear")
		actsOnGerms := b.Have(
			"a member of the group moves the lift of each germ",
			Statement{
				Binders: "∀g:C. ∀U:A. ∀x:Z. ∀s:D.",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"U ∈ C.objects",
					"x ∈ P(U)",
				},
				Conclusion: "site_stalk_action(q, g, «germ»(U, x, s)) = «germ»(U, q(g, U, x), s)",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[actingGroup]("g")
				U := c.FixAs[A]("U")
				x := c.FixAs[Z]("x")
				s := c.FixAs[D]("s")
				p := c.Conjuncts(
					c.Assume(),
					"g is in the group",
					"U is an object",
					"x is a lift over U")
				i := c.TermAs[actingGroup]("G.inv(g)")
				inv := c.Have(
					"the inverse is in the group",
					"G.inv(g) ∈ G.carrier",
					By(p[0], group.InvIn.Read(groupOn).AsFact().At(g)))
				inverses := c.Have(
					"q(g) and q(g⁻¹) are inverse on every set of lifts",
					Statement{
						Binders: "∀V:A. ∀y:Z.",
						Hypotheses: []string{
							"V ∈ C.objects",
							"y ∈ P(V)",
						},
						Conclusion: "q(g, V, q(G.inv(g), V, y)) = y ∧ q(G.inv(g), V, q(g, V, y)) = y",
					},
					Derive(func(d *Argument) {
						V := d.FixAs[A]("V")
						y := d.FixAs[Z]("y")
						l := d.Assume()
						d.Show(
							"g g⁻¹ and g⁻¹ g are the identity, which fixes every lift",
							By(
								p[0],
								inv,
								l,
								unit.At(V, y),
								multiply.At(g, i, V, y),
								multiply.At(i, g, V, y),
								group.LeftInverseOn.Read(groupOn).AsFact().At(g),
								group.RightInverseOn.Read(groupOn).AsFact().At(g)))
					}))
				c.Show(
					"the germ moves with its lift",
					By(
						cat,
						p[0],
						inv,
						natural.At(g),
						natural.At(i),
						inverses,
						p[1],
						p[2],
						At(SiteStalkActionGerm, C, P, a, fibres, res, q, g, i, U, x, s)))
			}))
		membership := b.Have(
			"every member of the group keeps the stalk",
			Statement{
				Binders: "∀g:C. ∀γ:set(prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"γ ∈ «stalk».carrier",
				},
				Conclusion: "site_stalk_action(q, g, γ) ∈ «stalk».carrier",
			},
			Derive(func(c *Argument) {
				g := c.FixAs[actingGroup]("g")
				γ := c.FixAs[germSet]("γ")
				data := c.Conjuncts(
					c.Assume(),
					"g is in the group",
					"γ is a germ")
				U, x, s, rep := c.Obtain3As[A, Z, D](
					"choose a representative of the germ",
					"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
					By(data[1], At(InSiteStalk, C, P, a, F, res, γ)))
				kept := c.Have(
					"the moved lift lies over U",
					"q(g, U, x) ∈ P(U)",
					By(data[0], rep, natural.At(g)))
				moved := c.Have(
					"g moves the germ to the germ at the moved lift",
					"site_stalk_action(q, g, γ) = «germ»(U, q(g, U, x), s)",
					By(data[0], rep, actsOnGerms.At(g, U, x, s)))
				c.Show(
					"the moved germ is a germ",
					By(
						rep,
						kept,
						moved,
						At(InSiteStalk, C, P, a, F, res, c.TermAs[germSet]("site_stalk_action(q, g, γ)"))))
			}))
		b.Show(
			"the group acts on the stalk by linear maps",
			Simp(Fwd(group_module.GroupModuleDef)),
			SplitConjAll(
				Case(
					"the stalk is a module",
					By(stalk[0])),
				Case(
					"the group acts on the stalk",
					Simp(Fwd(group_action.GroupAction)),
					SplitConjAll(
						Case(
							"the acting operations form a group",
							By(groupOn)),
						Case(
							"the action keeps the stalk",
							By(membership)),
						Case(
							"the identity fixes every germ",
							Derive(func(c *Argument) {
								γ := c.FixAs[germSet]("γ")
								member := c.Assume()
								U, x, s, rep := c.Obtain3As[A, Z, D](
									"choose a representative of the germ",
									"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
									By(member, At(InSiteStalk, C, P, a, F, res, γ)))
								one := c.TermAs[actingGroup]("G.one")
								c.Show(
									"the identity fixes the lift of the representative",
									By(rep, unit.At(U, x), actsOnGerms.At(one, U, x, s), group.OneIn.Read(groupOn)))
							})),
						Case(
							"a product acts as its two factors in turn",
							Derive(func(c *Argument) {
								g := c.FixAs[actingGroup]("g")
								h := c.FixAs[actingGroup]("h")
								γ := c.FixAs[germSet]("γ")
								args := c.Conjuncts(
									c.Assume(),
									"g is in the group",
									"h is in the group",
									"γ is a germ")
								U, x, s, rep := c.Obtain3As[A, Z, D](
									"choose a representative of the germ",
									"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
									By(args[2], At(InSiteStalk, C, P, a, F, res, γ)))
								kept := c.Have(
									"h moves the lift over U",
									"q(h, U, x) ∈ P(U)",
									By(args[1], rep, natural.At(h)))
								prod := c.TermAs[actingGroup]("G.mul(g, h)")
								in := c.Have(
									"the product is in the group",
									"G.mul(g, h) ∈ G.carrier",
									By(args[0], args[1], group.MulIn.Read(groupOn).AsFact().At(g, h)))
								c.Show(
									"the product moves the lift as h and then g do",
									By(
										args[0],
										args[1],
										rep,
										kept,
										in,
										multiply.At(g, h, U, x),
										actsOnGerms.At(prod, U, x, s),
										actsOnGerms.At(h, U, x, s),
										actsOnGerms.At(g, U, c.TermAs[Z]("q(h, U, x)"), s)))
							})))),
				Case(
					"each member of the group acts linearly",
					Derive(func(c *Argument) {
						g := c.FixAs[actingGroup]("g")
						groupMember := c.Assume()
						c.Show(
							"the module operations are computed on representatives at one lift",
							Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
							SplitConjAll(
								Case(
									"the source and target are the stalk",
									By(stalk[0])),
								Case(
									"the action keeps the stalk",
									By(groupMember, membership.At(g))),
								Case(
									"the action keeps sums",
									Derive(func(d *Argument) {
										γ := d.FixAs[germSet]("γ")
										δ := d.FixAs[germSet]("δ")
										both := d.Assume()
										U, x, s, t, _, reps := d.Obtain5As[A, Z, D, D, D](
											"represent both germs at one lift",
											"∃U:A. ∃x:Z. ∃s t v:D. "+
												"    U ∈ C.objects ∧ "+
												"    x ∈ P(U) ∧ "+
												"    s ∈ F(U).carrier ∧ "+
												"    t ∈ F(U).carrier ∧ "+
												"    v ∈ F(U).carrier ∧ "+
												"    γ = «germ»(U, x, s) ∧ "+
												"    δ = «germ»(U, x, t) ∧ "+
												"    γ = «germ»(U, x, v)",
											By(filtering, presheaf, both, At(StalkCommonRepresentatives, R, C, P, a, F, res, γ, δ, γ)))
										kept := d.Have(
											"g moves the lift over U",
											"q(g, U, x) ∈ P(U)",
											By(groupMember, reps, natural.At(g)))
										old := d.Have(
											"the sum is the germ of the sum at x",
											"«stalk».add(γ, δ) = «germ»(U, x, F(U).add(s, t))",
											By(
												reps,
												d.Unfolded(d.Have(
													"taking germs at x is linear",
													"module_homomorphism(R, F(U), «stalk», «germ»(U, x))",
													By(reps, stalk[1].At(U, x))), module_homomorphism.ModuleHomomorphismDef)))
										pushed := d.Have(
											"the sum of the moved germs is the germ of the sum at the moved lift",
											"«stalk».add(«germ»(U, q(g, U, x), s), «germ»(U, q(g, U, x), t)) = "+
												"«germ»(U, q(g, U, x), F(U).add(s, t))",
											By(
												reps,
												d.Unfolded(d.Have(
													"taking germs at the moved lift is linear",
													"module_homomorphism(R, F(U), «stalk», «germ»(U, q(g, U, x)))",
													By(
														reps,
														kept,
														stalk[1].At(U, d.TermAs[Z]("q(g, U, x)")))), module_homomorphism.ModuleHomomorphismDef)))
										d.Show(
											"moving a sum and summing the moved germs give one germ",
											By(
												groupMember,
												reps,
												old,
												pushed,
												actsOnGerms.At(g, U, x, s),
												actsOnGerms.At(g, U, x, t),
												actsOnGerms.At(g, U, x, d.TermAs[D]("F(U).add(s, t)"))))
									})),
								Case(
									"the action keeps scalar multiples",
									Derive(func(d *Argument) {
										d.FixAs[B]("r")
										γ := d.FixAs[germSet]("γ")
										args := d.Assume()
										U, x, s, rep := d.Obtain3As[A, Z, D](
											"choose a representative of the germ",
											"∃U:A. ∃x:Z. ∃s:D. γ = «germ»(U, x, s) ∧ U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier",
											By(args, At(InSiteStalk, C, P, a, F, res, γ)))
										kept := d.Have(
											"g moves the lift over U",
											"q(g, U, x) ∈ P(U)",
											By(groupMember, rep, natural.At(g)))
										old := d.Have(
											"the multiple is the germ of the multiple at x",
											"«stalk».smul(r, γ) = «germ»(U, x, F(U).smul(r, s))",
											By(filtering, presheaf, args, rep, At(StalkUnaryAt, R, C, P, a, F, res, U, x, s)))
										pushed := d.Have(
											"the multiple of the moved germ is the germ of the multiple at the moved lift",
											"«stalk».smul(r, «germ»(U, q(g, U, x), s)) = «germ»(U, q(g, U, x), F(U).smul(r, s))",
											By(
												filtering,
												presheaf,
												args,
												rep,
												kept,
												At(StalkUnaryAt, R, C, P, a, F, res, U, d.TermAs[Z]("q(g, U, x)"), s)))
										d.Show(
											"moving a multiple and scaling the moved germ give one germ",
											By(
												Normalized,
												groupMember,
												rep,
												old,
												pushed,
												actsOnGerms.At(g, U, x, s),
												actsOnGerms.At(g, U, x, d.TermAs[D]("F(U).smul(r, s)"))))
									}))))
					}))))
	}),
})}
