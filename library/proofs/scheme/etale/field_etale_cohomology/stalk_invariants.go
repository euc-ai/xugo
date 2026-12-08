package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// fieldEtaleStalkGermInjective — taking germs at a lift is one-to-one on the sections
// of a sheaf: two sections with one germ agree after a restriction, and
// restrictions of a sheaf on the field site are one-to-one.
var fieldEtaleStalkGermInjective = fieldEtaleStalkGermInjectiveThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkGermInjective", Key: "prop_f10ff4773b62fd3b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀U:set(A). " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"U ∈ field_etale_site(M, K).objects",
			"x ∈ field_etale_lifts(M, K, U)",
		},
		Conclusion: "injective_on(F(U).carrier, «germ»(U, x))",
		Abbrev: Abbrev{
			{Name: "descent", Text: "∀L E:set(A). " +
				"    L ∈ field_etale_site(M, K).objects ∧ " +
				"    E ∈ field_etale_site(M, K).objects ∧ " +
				"    L ⊆ E ∧ " +
				"    galois_over(M, L, E) ⇒ " +
				"    injective_on(F(L).carrier, res(field_etale_morphism(E, L, λx:A. x))) ∧ " +
				"    image(res(field_etale_morphism(E, L, λx:A. x)), F(L).carrier) = " +
				"    group_invariants(galois_group(M, L, E), " +
				"        F(E).carrier, " +
				"        λq:permutation(A). res(field_etale_morphism(E, E, permutation_map(q))))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λW:set(A). F(W).carrier, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		U *Expr[Set[A]],
		x *Arrow[A, A],
		closed, base, sheaf, object, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		carriers := a.TermAs[Fun2[Set[A], D, Bool]]("λW:set(A). F(W).carrier")
		point := a.Have(
			"the lifts form a point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		sheafParts := a.Unfolded(sheaf, site.ModuleSiteSheafDef)
		presheaf := a.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(sheafParts))
		carrier := a.Have(
			"the section carriers form a presheaf",
			"site_presheaf(field_etale_site(M, K), λW:set(A). F(W).carrier, res)",
			By(a.Unfolded(presheaf, site.ModuleSitePresheafDef)))
		descent := a.Have(
			"the sheaf satisfies singleton Galois descent",
			"«descent»",
			By(
				ambient,
				closed,
				base,
				carrier,
				sheafParts,
				At(field_etale_site.FieldSheafGaloisDescent, M, K, carriers, res)))
		a.Show(
			"two sections defining one germ agree",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				s := b.FixAs[D]("s")
				t := b.FixAs[D]("t")
				input := b.Conjuncts(
					b.Assume(),
					"first section",
					"second section",
					"same germ")
				g, h, z, span := b.Obtain3As[fieldEtaleArrow, fieldEtaleArrow, Fun[A, A]](
					"choose a common pointed restriction of the two sections",
					"∃g h:morphism_triple(set(A), A → A). ∃z:(A → A). "+
						"    site_point_span(field_etale_site(M, K), "+
						"        field_etale_lifts(M, K), "+
						"        field_etale_push, "+
						"        U, "+
						"        x, "+
						"        U, "+
						"        x, "+
						"        g, "+
						"        h, "+
						"        z) ∧ "+
						"    res(g, s) = res(h, t)",
					By(
						site_points.SitePointFiltering.Read(point),
						carrier,
						object,
						lift,
						input[0],
						input[1],
						input[2],
						At(site_points.SiteGermEqual, C, P, push, carriers, res, U, U, x, x, s, t)))
				spanParts := b.Conjuncts(
					span,
					"pointed span",
					"equal restrictions")
				ends := b.Conjuncts(
					b.Unfolded(spanParts[0], site_points.SitePointSpanDef),
					"first arrow",
					"second arrow",
					"common source",
					"first target",
					"second target",
					"shared lift",
					"first push",
					"second push")
				eq := b.Have(
					"the two arrows are equal since their pushed lifts agree",
					"g = h",
					By(
						Normalized,
						ends[0],
						ends[1],
						ends[2],
						ends[3],
						ends[4],
						ends[5],
						ends[6],
						ends[7],
						At(field_etale_site.FieldEtaleEndpoints, M, K, g),
						At(field_etale_site.FieldEtaleEndpoints, M, K, h),
						field_etale_site.FieldEtalePushFaithful.Read(ambient).At(K, g, h, z)))
				inj := b.Have(
					"restriction along the common arrow is injective",
					"injective_on(F(U).carrier, res(g))",
					By(
						ambient,
						closed,
						base,
						carrier,
						descent,
						ends[0],
						ends[3],
						At(field_etale_site.FieldGaloisRestrictionsInjective, M, K, carriers, res, g)))
				b.Show(
					"separatedness identifies the original sections",
					inj.Simp(Fwd(functions.InjectiveOnDef)),
					By(Normalized, input[0], input[1], spanParts[1], eq, inj))
			}))
	}),
})}

// fieldEtaleStalkGaloisRepresentative — every germ is the germ of a section over a finite
// Galois extension W of a given object, at the inclusion of W.
var fieldEtaleStalkGaloisRepresentative = fieldEtaleStalkGaloisRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkGaloisRepresentative", Key: "prop_ecab38ab6f9bea16",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀L:set(A). " +
			"∀γ:set(prod(set(A), prod(A → A, D))).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"L ∈ field_etale_site(M, K).objects",
			"γ ∈ «stalk».carrier",
		},
		Conclusion: "∃W:set(A). ∃t:D. " +
			"    W ∈ field_etale_site(M, K).objects ∧ " +
			"    galois_over(M, L, W) ∧ " +
			"    L ⊆ W ∧ " +
			"    t ∈ F(W).carrier ∧ " +
			"    γ = «germ»(W, «inclusion of»(W), t)",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λW:set(A). F(W).carrier, " +
				"    res)"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		L *Expr[Set[A]],
		γ *Expr[fieldStalkValue],
		closed, base, presheaf, lo, germ Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		carriers := a.TermAs[Fun2[Set[A], D, Bool]]("λW:set(A). F(W).carrier")
		point := a.Have(
			"the lifts form a point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		carrier := a.Have(
			"the section carriers form a presheaf",
			"site_presheaf(field_etale_site(M, K), λW:set(A). F(W).carrier, res)",
			By(a.Unfolded(presheaf, site.ModuleSitePresheafDef)))
		laws := a.Conjuncts(
			a.Unfolded(carrier, site.SitePresheafDef),
			"category",
			"restriction preserves carriers",
			"identity restriction",
			"composite restriction")
		U, x, s, rep := a.Obtain3As[Set[A], Fun[A, A], D](
			"choose a representative of the germ",
			"∃U:set(A). ∃x:(A → A). ∃s:D. "+
				"    γ = «germ»(U, x, s) ∧ "+
				"    U ∈ field_etale_site(M, K).objects ∧ "+
				"    x ∈ field_etale_lifts(M, K, U) ∧ "+
				"    s ∈ F(U).carrier",
			By(germ, At(site_points.InSiteStalk, C, P, push, F, res, γ)))
		image := a.Have(
			"the image of the representative lift is a site object",
			"image(x, U) ∈ field_etale_site(M, K).objects",
			By(base, rep, field_etale_site.FieldEtaleImageObject.Read(ambient).At(K, U, x)))
		W, over := a.ObtainAs[Set[A]](
			"choose a Galois object containing L and the image of the representative field",
			"∃W:set(A). W ∈ field_etale_site(M, K).objects ∧ galois_over(M, K, W) ∧ L ⊆ W ∧ image(x, U) ⊆ W",
			By(
				closed,
				base,
				lo,
				image,
				field_etale_site.FieldEtaleCommonOverfield.Read(ambient).At(K, L, a.TermAs[Set[A]]("image(x, U)"))))
		Winc := a.TermAs[Fun[A, A]]("«inclusion of»(W)")
		inclusion := a.Have(
			"the inclusion of W is a lift over W",
			"«inclusion of»(W) ∈ field_etale_lifts(M, K, W)",
			By(over, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, W)))
		arrow := a.TermAs[fieldEtaleArrow]("field_etale_morphism(W, U, x)")
		ar := a.Have(
			"the arrow into U pushes the inclusion of W to the original lift",
			"field_etale_morphism(W, U, x) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_morphism(W, U, x).source = W ∧ "+
				"field_etale_morphism(W, U, x).target = U ∧ "+
				"field_etale_push(field_etale_morphism(W, U, x), «inclusion of»(W)) = x",
			By(rep, over, field_etale_site.FieldEtaleLiftArrow.Read(ambient).At(K, U, W, x)))
		fields := a.Have(
			"L and W are subfields and L extends K",
			"subfield(M, L) ∧ K ⊆ L ∧ subfield(M, W)",
			By(
				lo,
				over,
				field_etale_site.FieldEtaleObjectIff.At(M, K, L),
				field_etale_site.FieldEtaleObjectIff.At(M, K, W)))
		normal := a.Have(
			"W is Galois over the intermediate field L",
			"galois_over(M, L, W)",
			By(base, fields, over, galois_correspondence.GaloisTower.Read(ambient).At(K, L, W)))
		target := a.Have(
			"restricting the representative gives a section over W",
			"res(field_etale_morphism(W, U, x), s) ∈ F(W).carrier",
			By(ar, rep, At(field_etale_site.FieldEtaleEndpoints, M, K, arrow), laws[1].At(arrow, s)))
		eq := a.Have(
			"restriction along the arrow preserves the germ",
			"γ = «germ»(W, «inclusion of»(W), res(field_etale_morphism(W, U, x), s))",
			By(
				site_points.SitePointFiltering.Read(point),
				carrier,
				rep,
				ar,
				inclusion,
				At(field_etale_site.FieldEtaleEndpoints, M, K, arrow),
				At(site_points.SiteGermRestrict, C, P, push, carriers, res, arrow, Winc, s)))
		a.Take(W)
		a.Take(res.Apply(arrow, s))
		a.Show(
			"the germ has a representative over a finite Galois object",
			By(over, normal, target, eq))
	}),
})}

// fieldEtaleAbsoluteExtends — an automorphism of a finite extension W over L, both
// above an object E, extends to an automorphism of the separable closure of E
// over L.
var fieldEtaleAbsoluteExtends = fieldEtaleAbsoluteExtendsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteExtends", Key: "prop_e37b6980ed05f4af",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E L W:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"W ∈ field_etale_site(M, K).objects",
			"E ⊆ L",
			"L ⊆ W",
			"p ∈ galois_group(M, L, W).carrier",
		},
		Conclusion: "∃q:permutation(A). " +
			"    q ∈ «overL».carrier ∧ " +
			"    q ∈ «abs».carrier ∧ " +
			"    (∀a:A. a ∈ W ⇒ permutation_map(q, a) = permutation_map(p, a))",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "overL", Text: "galois_group(M, L, separable_closure(M, E))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, E, L, W *Expr[Set[A]],
		p *Expr[Permutation[A]],
		closed, base, eo, wo, el, lw, member Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		wi := a.TermAs[Fun[A, A]]("«inclusion of»(W)")
		ef := a.Have(
			"E is a subfield of M",
			"subfield(M, E)",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		wf := a.Have(
			"W is a subfield of M",
			"subfield(M, W)",
			By(wo, field_etale_site.FieldEtaleObjectIff.At(M, K, W)))
		ew := a.Have(
			"W contains E",
			"E ⊆ W",
			BySets(el, lw))
		inc := a.Have(
			"the inclusion of W is a lawful lift",
			"«inclusion of»(W) ∈ field_etale_lifts(M, K, W)",
			By(wo, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, W)))
		rangeFact := a.Have(
			"the range of the inclusion is W itself",
			"image(«inclusion of»(W), W) = W",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
			BySets(functions.NormalizeOnIn))
		inside := a.Have(
			"W lies in the separable closure over E",
			"W ⊆ separable_closure(M, E)",
			By(
				Normalized,
				ambient,
				base,
				eo,
				wo,
				inc,
				rangeFact,
				At(fieldEtaleLiftSeparableRange, M, K, E, W, wi)))
		auto := a.Have(
			"p is an automorphism of W fixing L",
			"p ∈ field_automorphisms(M, L, W)",
			By(member, field_automorphism.GaloisGroupCarrier.At(M, L, W)))
		fixed := a.Have(
			"p fixes the elements of L",
			"∀x:A. x ∈ L ⇒ permutation_map(p, x) = x",
			BySets(a.Unfolded(auto, field_automorphism.FieldAutomorphismsDef)))
		pAny := a.Have(
			"p is an automorphism of W",
			"p ∈ field_automorphisms(M, ∅, W)",
			BySets(
				auto,
				field_automorphism.AutomorphismsAntitone.Read(ambient).At(a.TermAs[Set[A]]("∅"), L, W)))
		union := a.Have(
			"automorphisms of intermediate fields extend to the separable closure",
			Statement{
				Binders: "∀V:set(A). ∀r:permutation(A).",
				Hypotheses: []string{
					"subfield(M, V)",
					"E ⊆ V",
					"V ⊆ separable_closure(M, E)",
					"r ∈ field_automorphisms(M, ∅, V)",
				},
				Conclusion: "∃q:permutation(A). " +
					"    q ∈ field_automorphisms(M, ∅, separable_closure(M, E)) ∧ " +
					"    (∀x:A. x ∈ V ⇒ permutation_map(q, x) = permutation_map(r, x))",
			},
			By(ambient, closed, ef, separable_closure.SeparableClosureUnion.Read(ambient).At(E)))
		q, ext := a.ObtainAs[Permutation[A]](
			"extend p to the separable closure",
			"∃q:permutation(A). "+
				"    q ∈ field_automorphisms(M, ∅, separable_closure(M, E)) ∧ "+
				"    ∀x:A. x ∈ W ⇒ permutation_map(q, x) = permutation_map(p, x)",
			By(wf, ew, inside, pAny, union.At(W, p)))
		extParts := a.Conjuncts(
			ext,
			"q is an automorphism",
			"q agrees with p on W")
		qfix := a.Have(
			"the extension still fixes L",
			"∀x:A. x ∈ L ⇒ permutation_map(q, x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"on L, q agrees with p and p is the identity",
					BySets(b.Assume(), lw, fixed.At(x), extParts[1].At(x)))
			}))
		qLaws := a.Unfolded(extParts[0], field_automorphism.FieldAutomorphismsDef)
		qL := a.Have(
			"q is an automorphism of the separable closure fixing L",
			"q ∈ field_automorphisms(M, L, separable_closure(M, E))",
			Simp(Fwd(field_automorphism.FieldAutomorphismsDef)),
			BySets(qfix, qLaws))
		qE := a.Have(
			"q fixes E because E is a subfield of L",
			"q ∈ field_automorphisms(M, E, separable_closure(M, E))",
			BySets(el, qL, field_automorphism.AutomorphismsAntitone.Read(ambient).At(E, L, S)))
		a.Take(q)
		a.Show(
			"the extending automorphism belongs to both Galois groups",
			By(
				qL,
				qE,
				extParts[1],
				field_automorphism.GaloisGroupCarrier.At(M, L, S),
				field_automorphism.GaloisGroupCarrier.At(M, E, S)))
	}),
})}

// fieldEtaleGermAutomorphismRestriction — an automorphism of the separable closure
// that agrees on W with an automorphism p of W moves the germ of a section at the
// inclusion of W to the germ of its restriction along p.
var fieldEtaleGermAutomorphismRestriction = fieldEtaleGermAutomorphismRestrictionThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleGermAutomorphismRestriction", Key: "prop_59d3b78de111049d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E L W:set(A). " +
			"∀p q:permutation(A). " +
			"∀s:D.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
			"L ∈ field_etale_site(M, K).objects",
			"W ∈ field_etale_site(M, K).objects",
			"L ⊆ W",
			"p ∈ galois_group(M, L, W).carrier",
			"q ∈ «abs».carrier",
			"s ∈ F(W).carrier",
			"∀a:A. a ∈ W ⇒ permutation_map(q, a) = permutation_map(p, a)",
		},
		Conclusion: "site_stalk_action(field_etale_lift_action, q, «germ»(W, «inclusion of»(W), s)) = " +
			"«germ»(W, «inclusion of»(W), res(«auto»(p), s))",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "auto", Text: "λp:permutation(A). field_etale_morphism(W, W, permutation_map(p))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E, L, W *Expr[Set[A]],
		p, q *Expr[Permutation[A]],
		s *Expr[D],
		closed, base, presheaf, eo, lo, wo, lw, pm, qm, section, eq Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		carriers := a.TermAs[Fun2[Set[A], D, Bool]]("λV:set(A). F(V).carrier")
		inc := a.TermAs[Fun[A, A]]("«inclusion of»(W)")
		gi := a.TermAs[fieldEtaleArrow]("«auto»(p)")
		pi := a.TermAs[Fun[A, A]]("field_etale_lift_action(q, W, «inclusion of»(W))")
		point := a.Have(
			"the lifts form a point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		carrier := a.Have(
			"the section carriers form a presheaf",
			"site_presheaf(field_etale_site(M, K), λV:set(A). F(V).carrier, res)",
			By(a.Unfolded(presheaf, site.ModuleSitePresheafDef)))
		lift := a.Have(
			"the inclusion of W is a lawful lift",
			"«inclusion of»(W) ∈ field_etale_lifts(M, K, W)",
			By(wo, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, W)))
		arrow := a.Have(
			"p induces a site endomorphism of W with the given values",
			"«auto»(p) ∈ field_etale_site(M, K).morphisms ∧ "+
				"«auto»(p).source = W ∧ "+
				"«auto»(p).target = W ∧ "+
				"(∀x:A. x ∈ W ⇒ «auto»(p).map(x) = permutation_map(p, x))",
			By(
				ambient,
				lo,
				wo,
				lw,
				pm,
				At(field_etale_site.GaloisCoverAutomorphismArrow, M, K, L, W, p),
				At(field_etale_site.FieldEtaleEndpoints, M, K, gi)))
		mapsInto := a.Have(
			"the arrow carries every member of W into W",
			"∀x:A. x ∈ W ⇒ «auto»(p).map(x) ∈ W",
			BySets(ambient, arrow, At(field_etale_site.FieldEtaleArrowEmbedding, M, K, gi)))
		fibre := a.Have(
			"pushing the inclusion along p is postcomposition by q",
			"field_etale_push(«auto»(p), «inclusion of»(W)) = field_etale_lift_action(q, W, «inclusion of»(W))",
			Derive(func(b *Argument) {
				norm := b.Have(
					"the transported inclusion is normalized on the target",
					"normalize_on(«auto»(p).target, junk, field_etale_lift_action(q, W, «inclusion of»(W))) = "+
						"field_etale_lift_action(q, W, «inclusion of»(W))",
					Simp(Fwd(FieldEtaleLiftActionDef)),
					By(arrow, functions.NormalizeOnIdempotent))
				values := b.Have(
					"the two lifts have equal values on the target",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ «auto»(p).target",
						},
						Conclusion: "«inclusion of»(W, «auto»(p).map(x)) = " +
							"field_etale_lift_action(q, W, «inclusion of»(W), x)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						w := c.Have(
							"the point lies in W",
							"x ∈ W",
							By(c.Assume(), arrow))
						c.Show(
							"p and q agree on W",
							Simp(Fwd(FieldEtaleLiftActionDef), Fwd(functions.ComposeApply)),
							BySets(w, arrow, mapsInto.At(x), eq.At(x), functions.NormalizeOnIn))
					}))
				b.Show(
					"equal values on W give equal normalized lifts",
					By(norm, values, field_etale_site.FieldEtalePushEqIff.At(gi, pi, inc)))
			}))
		moved := a.Have(
			"the action replaces the representative lift by postcomposition",
			"site_stalk_action(field_etale_lift_action, q, «germ»(W, «inclusion of»(W), s)) = "+
				"«germ»(W, field_etale_lift_action(q, W, «inclusion of»(W)), s)",
			By(
				ambient,
				closed,
				base,
				eo,
				wo,
				qm,
				lift,
				At(fieldEtaleStalkGermAction, M, K, F, res, E, W, q, inc, s)))
		a.Show(
			"the restricted section on the inclusion represents the transported germ",
			By(
				Normalized,
				site_points.SitePointFiltering.Read(point),
				carrier,
				arrow,
				section,
				lift,
				fibre,
				moved,
				At(field_etale_site.FieldEtaleEndpoints, M, K, gi),
				At(site_points.SiteGermRestrict, C, P, push, carriers, res, gi, inc, s)))
	}),
})}

// fieldEtaleStalkInvariantSections — the germs of the sections of a sheaf over an
// object L are the germs fixed by the automorphisms of the separable closure
// that fix L: Galois descent along a finite Galois extension representing the
// germ.
var fieldEtaleStalkInvariantSections = fieldEtaleStalkInvariantSectionsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkInvariantSections", Key: "prop_859ef4e7a86c18e8",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E L:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
			"L ∈ field_etale_site(M, K).objects",
			"E ⊆ L",
		},
		Conclusion: "image(«germ»(L, «inclusion of»(L)), F(L).carrier) = «invariants»",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "auto", Text: "λp:permutation(A). field_etale_morphism(W, W, permutation_map(p))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "incArrow", Text: "field_etale_morphism(W, L, λa:A. a)"},
			{Name: "overL", Text: "galois_group(M, L, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "invariants", Text: "group_invariants(«overL», " +
				"    «stalk».carrier, " +
				"    site_stalk_action(field_etale_lift_action))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E, L *Expr[Set[A]],
		closed, base, sheaf, eo, lo, el Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		carriers := a.TermAs[Fun2[Set[A], D, Bool]]("λV:set(A). F(V).carrier")
		li := a.TermAs[Fun[A, A]]("«inclusion of»(L)")
		point := a.Have(
			"the lifts form the point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		sheafParts := a.Unfolded(sheaf, site.ModuleSiteSheafDef)
		presheaf := a.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(sheafParts))
		carrier := a.Have(
			"the section carriers form a presheaf",
			"site_presheaf(field_etale_site(M, K), λV:set(A). F(V).carrier, res)",
			By(a.Unfolded(presheaf, site.ModuleSitePresheafDef)))
		laws := a.Conjuncts(
			a.Unfolded(carrier, site.SitePresheafDef),
			"category",
			"restrictions preserve carriers",
			"identity restriction",
			"composite restriction")
		ll := a.Have(
			"the inclusion of L is a lawful lift",
			"«inclusion of»(L) ∈ field_etale_lifts(M, K, L)",
			By(lo, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, L)))
		a.Show(
			"sections over L correspond exactly to germs fixed by the automorphisms over L",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				γ := b.FixAs[fieldStalkValue]("γ")
				b.Iff()
				b.Forward(
					"a section over L defines an invariant germ",
					func(c *Argument, in Fact) {
						s, rep := c.ObtainAs[D](
							"represent the germ by a section over L",
							"∃s:D. s ∈ F(L).carrier ∧ γ = «germ»(L, «inclusion of»(L), s)",
							BySets(in))
						holds := c.Have(
							"the section gives a germ in the stalk carrier",
							"γ ∈ «stalk».carrier",
							By(rep, lo, ll, At(site_points.InSiteStalk, C, P, push, F, res, γ)))
						invariant := c.Have(
							"every automorphism over L fixes the germ",
							"∀q:permutation(A). q ∈ «overL».carrier ⇒ site_stalk_action(field_etale_lift_action, q, γ) = γ",
							Derive(func(d *Argument) {
								q := d.FixAs[Permutation[A]]("q")
								qm := d.Assume()
								qL := d.Have(
									"q is an automorphism over L",
									"q ∈ field_automorphisms(M, L, separable_closure(M, E))",
									By(qm, field_automorphism.GaloisGroupCarrier.At(M, L, S)))
								qE := d.Have(
									"q is also an automorphism over E",
									"q ∈ «abs».carrier",
									BySets(
										qL,
										el,
										field_automorphism.AutomorphismsAntitone.Read(ambient).At(E, L, S),
										field_automorphism.GaloisGroupCarrier.At(M, E, S)))
								fixed := d.Have(
									"q fixes each point of L",
									"∀x:A. x ∈ L ⇒ permutation_map(q, x) = x",
									BySets(d.Unfolded(qL, field_automorphism.FieldAutomorphismsDef)))
								lift := d.Have(
									"postcomposition by q preserves the inclusion of L",
									"field_etale_lift_action(q, L, «inclusion of»(L)) = «inclusion of»(L)",
									Simp(Fwd(FieldEtaleLiftActionDef), Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
									BySets(fixed, functions.NormalizeOnIn))
								d.Show(
									"the unchanged lift gives the same germ",
									By(
										ambient,
										closed,
										base,
										eo,
										lo,
										qE,
										ll,
										rep,
										lift,
										At(fieldEtaleStalkGermAction, M, K, F, res, E, L, q, li, s)))
							}))
						c.Show(
							"the germ belongs to the invariant carrier",
							Simp(Fwd(group_module.GroupInvariantsDef)),
							BySets(holds, invariant))
					})
				b.Backward(
					"an invariant germ descends to a section over L",
					func(c *Argument, fixed Fact) {
						fixedParts := c.Conjuncts(
							c.Have(
								"the germ lies in the stalk and is fixed over L",
								"γ ∈ «stalk».carrier ∧ "+
									"(∀q:permutation(A). q ∈ «overL».carrier ⇒ site_stalk_action(field_etale_lift_action, q, γ) = γ)",
								BySets(c.Unfolded(fixed, group_module.GroupInvariantsDef))),
							"stalk membership",
							"fixed over L")
						W, t, rep := c.Obtain2As[Set[A], D](
							"represent the germ over a finite Galois extension W of L",
							"∃W:set(A). ∃t:D. "+
								"    W ∈ field_etale_site(M, K).objects ∧ "+
								"    galois_over(M, L, W) ∧ "+
								"    L ⊆ W ∧ "+
								"    t ∈ F(W).carrier ∧ "+
								"    γ = «germ»(W, «inclusion of»(W), t)",
							By(
								ambient,
								closed,
								base,
								presheaf,
								lo,
								fixedParts[0],
								At(fieldEtaleStalkGaloisRepresentative, M, K, R, F, res, L, γ)))
						repParts := c.Conjuncts(
							rep,
							"W is an object",
							"W is Galois over L",
							"W contains L",
							"t is a section over W",
							"t represents the germ")
						wi := c.TermAs[Fun[A, A]]("«inclusion of»(W)")
						wl := c.Have(
							"the inclusion of W is a lawful lift",
							"«inclusion of»(W) ∈ field_etale_lifts(M, K, W)",
							By(repParts[0], field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, W)))
						inj := c.Have(
							"the germ map at the inclusion of W is injective",
							"injective_on(F(W).carrier, «germ»(W, «inclusion of»(W)))",
							By(
								ambient,
								closed,
								base,
								sheaf,
								repParts[0],
								wl,
								At(fieldEtaleStalkGermInjective, M, K, R, F, res, W, wi)))
						invariant := c.Have(
							"every finite automorphism of W over L fixes the representative section",
							"∀p:permutation(A). p ∈ galois_group(M, L, W).carrier ⇒ res(«auto»(p), t) = t",
							Derive(func(d *Argument) {
								p := d.FixAs[Permutation[A]]("p")
								pm := d.Assume()
								q, extends := d.ObtainAs[Permutation[A]](
									"extend p to an absolute automorphism fixing L",
									"∃q:permutation(A). "+
										"    q ∈ «overL».carrier ∧ "+
										"    q ∈ «abs».carrier ∧ "+
										"    (∀x:A. x ∈ W ⇒ permutation_map(q, x) = permutation_map(p, x))",
									By(
										ambient,
										closed,
										base,
										eo,
										repParts[0],
										el,
										repParts[2],
										pm,
										At(fieldEtaleAbsoluteExtends, M, K, E, L, W, p)))
								ar := d.TermAs[fieldEtaleArrow]("«auto»(p)")
								member := d.Have(
									"restriction along the automorphism stays in the carrier of F(W)",
									"res(«auto»(p), t) ∈ F(W).carrier",
									By(
										ambient,
										lo,
										repParts[0],
										repParts[2],
										repParts[3],
										pm,
										At(field_etale_site.GaloisCoverAutomorphismArrow, M, K, L, W, p),
										laws[1].At(ar, t)))
								equal := d.Have(
									"the restricted section defines the same germ",
									"«germ»(W, «inclusion of»(W), res(«auto»(p), t)) = «germ»(W, «inclusion of»(W), t)",
									By(
										ambient,
										closed,
										base,
										presheaf,
										eo,
										lo,
										rep,
										pm,
										extends,
										fixedParts[1].At(q),
										At(fieldEtaleGermAutomorphismRestriction, M, K, R, F, res, E, L, W, p, q, t)))
								d.Show(
									"injectivity of the germ map gives equality of sections",
									inj.Simp(Fwd(functions.InjectiveOnDef)),
									By(member, repParts[3], equal, inj))
							}))
						wFixed := c.Have(
							"the section belongs to the finite invariant carrier",
							"t ∈ group_invariants(galois_group(M, L, W), F(W).carrier, λp:permutation(A). res(«auto»(p)))",
							Simp(Fwd(group_module.GroupInvariantsDef)),
							BySets(repParts[3], invariant))
						descent := c.Have(
							"restrictions of sections over L are exactly the finite invariants",
							"image(res(«incArrow»), F(L).carrier) = "+
								"group_invariants(galois_group(M, L, W), F(W).carrier, λp:permutation(A). res(«auto»(p)))",
							By(
								ambient,
								lo,
								rep,
								sheafParts,
								At(field_etale_site.FieldGaloisDescentForward, M, K, L, W, carriers, res)))
						s, desc := c.ObtainAs[D](
							"choose the unique section over L restricting to t",
							"∃s:D. s ∈ F(L).carrier ∧ res(«incArrow», s) = t",
							BySets(wFixed, descent))
						inc := c.TermAs[fieldEtaleArrow]("«incArrow»")
						inclusion := c.Have(
							"the arrow from W to L pushes the inclusion of W to the inclusion of L",
							"«incArrow» ∈ field_etale_site(M, K).morphisms ∧ "+
								"field_etale_site(M, K).source(«incArrow») = W ∧ "+
								"field_etale_site(M, K).target(«incArrow») = L ∧ "+
								"field_etale_push(«incArrow», «inclusion of»(W)) = «inclusion of»(L)",
							Derive(func(d *Argument) {
								frame := d.Have(
									"the inclusion arrow is the identity on points of L",
									"«incArrow» ∈ field_etale_site(M, K).morphisms ∧ "+
										"field_etale_site(M, K).source(«incArrow») = W ∧ "+
										"field_etale_site(M, K).target(«incArrow») = L ∧ "+
										"(∀x:A. x ∈ L ⇒ «incArrow».map(x) = x)",
									By(
										ambient,
										lo,
										repParts[0],
										repParts[2],
										At(field_etale_site.FieldEtaleInclusionArrow, M, K, L, W)))
								norm := d.Have(
									"the lift of L is normalized on the target",
									"normalize_on(«incArrow».target, junk, «inclusion of»(L)) = «inclusion of»(L)",
									By(frame, At(field_etale_site.FieldEtaleEndpoints, M, K, inc), functions.NormalizeOnIdempotent))
								values := d.Have(
									"the pushed lift has the same values on the target",
									"∀x:A. x ∈ «incArrow».target ⇒ «inclusion of»(W, «incArrow».map(x)) = «inclusion of»(L, x)",
									BySets(
										frame,
										At(field_etale_site.FieldEtaleEndpoints, M, K, inc),
										repParts[2],
										functions.NormalizeOnIn))
								d.Show(
									"the two normalized lifts agree",
									By(frame, norm, values, field_etale_site.FieldEtalePushEqIff.At(inc, li, wi)))
							}))
						eq := c.Have(
							"the descended section over L represents the original germ",
							"γ = «germ»(L, «inclusion of»(L), s)",
							By(
								Normalized,
								site_points.SitePointFiltering.Read(point),
								carrier,
								inclusion,
								wl,
								desc,
								repParts[4],
								At(site_points.SiteGermRestrict, C, P, push, carriers, res, inc, wi, s)))
						c.Show(
							"the descended section witnesses image membership",
							Simp(Fwd(set_basic.InImage)),
							Derive(func(d *Argument) {
								d.Take(s)
								d.Show(
									"the section over L has the prescribed germ",
									By(desc, eq))
							}))
					})
			}))
	}),
})}

// fieldEtaleStalkInvariantModule — taking germs at the inclusion of an object L is an
// isomorphism of the sections over L onto the germs fixed above L.
var fieldEtaleStalkInvariantModule = fieldEtaleStalkInvariantModuleThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkInvariantModule", Key: "prop_8d139c917365c27c",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E L:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
			"L ∈ field_etale_site(M, K).objects",
			"E ⊆ L",
		},
		Conclusion: "module_isomorphism(R, " +
			"    F(L), " +
			"    restrict_module(«stalk», «invariants»), " +
			"    «germ»(L, «inclusion of»(L)))",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "overL", Text: "galois_group(M, L, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "invariants", Text: "group_invariants(«overL», " +
				"    «stalk».carrier, " +
				"    site_stalk_action(field_etale_lift_action))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E, L *Expr[Set[A]],
		closed, base, sheaf, eo, lo, el Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		x := a.TermAs[Fun[A, A]]("«inclusion of»(L)")
		source := a.TermAs[ModuleOps[B, D]]("F(L)")
		stalk := a.TermAs[ModuleOps[B, fieldStalkValue]]("«stalk»")
		invariants := a.TermAs[Set[fieldStalkValue]]("«invariants»")
		germ := a.TermAs[Fun[D, fieldStalkValue]]("«germ»(L, «inclusion of»(L))")
		point := a.Have(
			"the lifts form the point of the field site",
			"site_point(field_etale_site(M, K), "+
				"    field_etale_coverage(M, K), "+
				"    field_etale_lifts(M, K), "+
				"    field_etale_push)",
			By(ambient, closed, base, At(field_etale_site.FieldEtaleSitePointOn, M, K)))
		presheaf := a.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		lift := a.Have(
			"the inclusion of L is a lawful lift",
			"«inclusion of»(L) ∈ field_etale_lifts(M, K, L)",
			By(lo, field_etale_site.FieldEtaleInclusionLift.Read(ambient).At(K, L)))
		linear := a.Have(
			"taking germs at the inclusion of L is linear",
			"module_homomorphism(R, F(L), «stalk», «germ»(L, «inclusion of»(L)))",
			By(
				site_points.SitePointFiltering.Read(point),
				presheaf,
				lo,
				lift,
				At(site_points.StalkModule, R, C, P, push, F, res)))
		image := a.Have(
			"the image of the germ map is exactly the invariant carrier",
			"image(«germ»(L, «inclusion of»(L)), F(L).carrier) = «invariants»",
			By(
				ambient,
				closed,
				base,
				sheaf,
				eo,
				lo,
				el,
				At(fieldEtaleStalkInvariantSections, M, K, R, F, res, E, L)))
		invariantSubmodule := a.Have(
			"the invariant carrier is the image submodule",
			"submodule(R, «stalk», «invariants»)",
			By(
				image,
				linear,
				submodule.CarrierSubmodule.Read(module_homomorphism.HomSource.Read(linear)),
				module_homomorphism.HomImageSubmodule.At(R, source, stalk, germ, a.TermAs[Set[D]]("F(L).carrier"))))
		mapsInto := a.Have(
			"every section over L gives an invariant germ",
			"∀s:D. s ∈ F(L).carrier ⇒ «germ»(L, «inclusion of»(L), s) ∈ «invariants»",
			Derive(func(b *Argument) {
				s := b.FixAs[D]("s")
				in := b.Assume()
				b.Show(
					"the section witnesses membership in the image",
					image.RwRev(),
					Simp(Fwd(set_basic.InImage)),
					Derive(func(c *Argument) {
						c.Take(s)
						c.Show(
							"the section is in the source carrier",
							By(in))
					}))
			}))
		corestricted := a.Have(
			"the map into the invariant submodule is linear",
			"module_homomorphism(R, "+
				"    F(L), "+
				"    restrict_module(«stalk», «invariants»), "+
				"    «germ»(L, «inclusion of»(L)))",
			By(
				linear,
				invariantSubmodule,
				mapsInto,
				module_homomorphism.HomCorestrict.At(R, source, stalk, germ, invariants)))
		injective := a.Have(
			"the germ map is injective at the inclusion of L",
			"injective_on(F(L).carrier, «germ»(L, «inclusion of»(L)))",
			By(ambient, closed, base, sheaf, lo, lift, At(fieldEtaleStalkGermInjective, M, K, R, F, res, L, x)))
		targetCarrier := a.Have(
			"the invariant submodule has the invariant set as carrier",
			"restrict_module(«stalk», «invariants»).carrier = «invariants»",
			Simp(Fwd(module_record.RestrictModuleDef)),
			Basic())
		a.Show(
			"the linear germ map is one-to-one and onto the invariant submodule",
			Simp(Fwd(module_homomorphism.ModuleIsomorphismDef)),
			By(corestricted, injective, image, targetCarrier))
	}),
})}

// fieldEtaleStalkDiscrete — The Galois group of the separable closure of an object E over E acts discretely on the stalk of a sheaf of modules: a germ represented over a finite Galois extension L of E is fixed by the automorphisms that fix L.
var fieldEtaleStalkDiscrete = fieldEtaleStalkDiscreteThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkDiscrete",
	Key:  "prop_2878f50e5b1f306b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_sheaf(R, field_etale_site(M, K), field_etale_coverage(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "galois_discrete(M, E, «stalk», site_stalk_action(field_etale_lift_action))",
		Abbrev: Abbrev{
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E *Expr[Set[A]],
		closed, base, sheaf, eo Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		presheaf := a.Have(
			"the sheaf is a presheaf of modules",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			By(a.Unfolded(sheaf, site.ModuleSiteSheafDef)))
		a.Show(
			"each germ is fixed above a finite Galois extension of E",
			Simp(Fwd(galois_cohomology.GaloisDiscreteDef)),
			Derive(func(b *Argument) {
				γ := b.FixAs[fieldStalkValue]("γ")
				stalk := b.Assume()
				L, s, rep := b.Obtain2As[Set[A], D](
					"represent the germ by a section over a finite Galois extension of E",
					"∃L:set(A). ∃s:D. "+
						"    L ∈ field_etale_site(M, K).objects ∧ "+
						"    galois_over(M, E, L) ∧ "+
						"    E ⊆ L ∧ "+
						"    s ∈ F(L).carrier ∧ "+
						"    γ = «germ»(L, «inclusion of»(L), s)",
					By(
						ambient,
						closed,
						base,
						eo,
						presheaf,
						stalk,
						At(fieldEtaleStalkGaloisRepresentative, M, K, R, F, res, E, γ)))
				image := b.Have(
					"the germs of sections over L are the germs the automorphisms fixing L fix",
					"image(«germ»(L, «inclusion of»(L)), F(L).carrier) = "+
						"group_invariants(galois_group(M, L, separable_closure(M, E)), "+
						"    «stalk».carrier, "+
						"    site_stalk_action(field_etale_lift_action))",
					By(
						ambient,
						closed,
						base,
						sheaf,
						eo,
						rep,
						At(fieldEtaleStalkInvariantSections, M, K, R, F, res, E, L)))
				fixed := b.Have(
					"γ is such a germ",
					"γ ∈ "+
						"group_invariants(galois_group(M, L, separable_closure(M, E)), "+
						"    «stalk».carrier, "+
						"    site_stalk_action(field_etale_lift_action))",
					image.RwRev(),
					By(
						rep,
						set_image.FunInImage.At(b.TermAs[Fun[D, fieldStalkValue]]("«germ»(L, «inclusion of»(L))"),
							b.TermAs[Set[D]]("F(L).carrier"), s)))
				holds := b.Have(
					"the automorphisms fixing L fix γ",
					Statement{
						Binders: "∀p:permutation(A).",
						Hypotheses: []string{
							"p ∈ field_automorphisms(M, L, separable_closure(M, E))",
						},
						Conclusion: "site_stalk_action(field_etale_lift_action, p, γ) = γ",
					},
					BySets(
						b.Unfolded(fixed, group_module.GroupInvariantsDef),
						field_automorphism.GaloisGroupCarrier.At(M, L, S)))
				level := b.Have(
					"L is a subfield",
					"subfield(M, L)",
					By(rep, field_etale_site.FieldEtaleObjectIff.At(M, K, L)))
				b.Take(L)
				b.Show(
					"L is a finite Galois level fixing γ",
					By(rep, level, holds))
			}))
	}),
})}
