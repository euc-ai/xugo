// definitions.go — the points of a site: copresheaves, pointed spans and
// pointed arrows, filtering copresheaves, points, germs, stalks and the
// maps of stalks, and conservative families of points.

package site_points

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteCopresheafDef — A covariant functor from a category to sets: a set over each object, pushed forward along each morphism.
var SiteCopresheafDef = siteCopresheafDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteCopresheafDef",
	Key:     "prop_7a0ad12f51140ed0",
	Const:   "site_copresheaf",
	Subject: "P",
	Type:    "category_ops(A, M) → (A → set(Z)) → (M → Z → Z) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). " +
			"    site_copresheaf(C, P, a) ⇔ " +
			"    category(C) ∧ " +
			"    (∀f:M. ∀x:Z. f ∈ C.morphisms ∧ x ∈ P(C.source(f)) ⇒ a(f, x) ∈ P(C.target(f))) ∧ " +
			"    (∀U:A. ∀x:Z. U ∈ C.objects ∧ x ∈ P(U) ⇒ a(C.identity(U), x) = x) ∧ " +
			"    (∀f g:M. ∀x:Z. " +
			"        f ∈ C.morphisms ∧ g ∈ C.morphisms ∧ C.target(f) = C.source(g) ∧ x ∈ P(C.source(f)) ⇒ " +
			"        a(C.compose(g, f), x) = a(g, a(f, x)))",
	},
	Reading: "The mirror image of site_presheaf: a(f) carries the set over the " +
		"source of f to the set over its target. The lifts of a point to the objects, " +
		"and the closed points of the objects of a site of curves, are of this kind.",
})}

// CopresheafCategory — a copresheaf lives on a category.
var CopresheafCategory = copresheafCategoryThm{family.Add(registry.ProofEntry{
	Name:  "CopresheafCategory",
	Key:   "prop_a3908a6fd7f24b4d",
	Build: SiteCopresheafDef.Axiom("category(C)"),
})}

// CopresheafPushes — the action of a morphism carries the set over its source into the set over its target.
var CopresheafPushes = copresheafPushesThm{family.Add(registry.ProofEntry{
	Name: "CopresheafPushes",
	Key:  "prop_9b81bfee851511f9",
	Build: SiteCopresheafDef.Axiom(Statement{
		Binders:    "∀f:M. ∀x:Z.",
		Hypotheses: []string{"f ∈ C.morphisms", "x ∈ P(C.source(f))"},
		Conclusion: "a(f, x) ∈ P(C.target(f))",
	}),
})}

// CopresheafIdentity — the action of the identity of an object fixes each element over it.
var CopresheafIdentity = copresheafIdentityThm{family.Add(registry.ProofEntry{
	Name: "CopresheafIdentity",
	Key:  "prop_38030ab044539b31",
	Build: SiteCopresheafDef.Axiom(Statement{
		Binders:    "∀U:A. ∀x:Z.",
		Hypotheses: []string{"U ∈ C.objects", "x ∈ P(U)"},
		Conclusion: "a(C.identity(U), x) = x",
	}),
})}

// CopresheafCompose — the action of a composite is the action of its two factors in turn.
var CopresheafCompose = copresheafComposeThm{family.Add(registry.ProofEntry{
	Name: "CopresheafCompose",
	Key:  "prop_33b13750099121a6",
	Build: SiteCopresheafDef.Axiom(Statement{
		Binders: "∀f g:M. ∀x:Z.",
		Hypotheses: []string{
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"C.target(f) = C.source(g)",
			"x ∈ P(C.source(f))",
		},
		Conclusion: "a(C.compose(g, f), x) = a(g, a(f, x))",
	}),
})}

// SitePointSpanDef — A pointed common refinement of two lifts: two morphisms out of one object, into the objects of the lifts, and a lift to that object which they carry to the two.
var SitePointSpanDef = sitePointSpanDefThm{family.Define(registry.DefEntry{
	Name:  "SitePointSpanDef",
	Key:   "prop_8d14d3e14ef4f04d",
	Const: "site_point_span",
	Type:  "category_ops(A, M) → (A → set(Z)) → (M → Z → Z) → A → Z → A → Z → M → M → Z → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). ∀U:A. ∀x:Z. ∀V:A. ∀y:Z. ∀g h:M. ∀z:Z. " +
			"    site_point_span(C, P, a, U, x, V, y, g, h, z) ⇔ " +
			"    g ∈ C.morphisms ∧ " +
			"    h ∈ C.morphisms ∧ " +
			"    C.source(g) = C.source(h) ∧ " +
			"    C.target(g) = U ∧ " +
			"    C.target(h) = V ∧ " +
			"    z ∈ P(C.source(g)) ∧ " +
			"    a(g, z) = x ∧ " +
			"    a(h, z) = y",
	},
	Reading: "The neighbourhood (C.source(g), z) of the point refines both (U, x) and (V, y): the " +
		"span g, h is the overlap of two neighbourhoods that the category has no fibre product to name. " +
		"Two sections over U and V agree near the point when they have one restriction along such a span.",
})}

// SitePointArrowDef — A pointed arrow into (U, x): a morphism f into U and a lift y over its source that f carries to x.
var SitePointArrowDef = sitePointArrowDefThm{family.Define(registry.DefEntry{
	Name:  "SitePointArrowDef",
	Key:   "prop_3774cd0f39fa6eb1",
	Const: "site_point_arrow",
	Type:  "category_ops(A, M) → (A → set(Z)) → (M → Z → Z) → A → Z → M → Z → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). ∀U:A. ∀x:Z. ∀f:M. ∀y:Z. " +
			"    site_point_arrow(C, P, a, U, x, f, y) ⇔ " +
			"    f ∈ C.morphisms ∧ C.target(f) = U ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
	},
	Reading: "The neighbourhood (C.source(f), y) of the point refines (U, x) " +
		"along f, the one-legged form of site_point_span: a property of sections " +
		"near the lift x is one that holds after restriction along such an arrow.",
})}

// SitePointArrowMorphism — a pointed arrow is a morphism of the category.
var SitePointArrowMorphism = sitePointArrowMorphismThm{family.Add(registry.ProofEntry{
	Name:  "SitePointArrowMorphism",
	Key:   "prop_170386db4c399746",
	Build: SitePointArrowDef.Entry().Conjunct("f ∈ C.morphisms"),
})}

// SitePointArrowTarget — a pointed arrow into (U, x) is a morphism into U.
var SitePointArrowTarget = sitePointArrowTargetThm{family.Add(registry.ProofEntry{
	Name:  "SitePointArrowTarget",
	Key:   "prop_851a6c7f12710dc5",
	Build: SitePointArrowDef.Entry().Conjunct("C.target(f) = U"),
})}

// SitePointArrowLift — the lift of a pointed arrow lies over its source.
var SitePointArrowLift = sitePointArrowLiftThm{family.Add(registry.ProofEntry{
	Name:  "SitePointArrowLift",
	Key:   "prop_b9a22a00326898b",
	Build: SitePointArrowDef.Entry().Conjunct("y ∈ P(C.source(f))"),
})}

// SitePointArrowPush — a pointed arrow into (U, x) carries its lift to x.
var SitePointArrowPush = sitePointArrowPushThm{family.Add(registry.ProofEntry{
	Name:  "SitePointArrowPush",
	Key:   "prop_2c1d522172bce1b4",
	Build: SitePointArrowDef.Entry().Conjunct("a(f, y) = x"),
})}

// FilteringCopresheaf — A covariant functor to sets whose elements are cofiltered: some object has one, two have a pointed common refinement, and two morphisms that agree at one are equalized on a refinement of it.
var FilteringCopresheaf = filteringCopresheafThm{family.DefineStructure(registry.DefEntry{
	Name:    "FilteringCopresheaf",
	Key:     "prop_5136702da7b9951e",
	Const:   "filtering_copresheaf",
	Subject: "P",
	Type:    "category_ops(A, M) → (A → set(Z)) → (M → Z → Z) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀P:(A → set(Z)). ∀a:(M → Z → Z). " +
			"    filtering_copresheaf(C, P, a) ⇔ " +
			"    site_copresheaf(C, P, a) ∧ " +
			"    (∃U:A. ∃x:Z. U ∈ C.objects ∧ x ∈ P(U)) ∧ " +
			"    (∀U V:A. ∀x y:Z. " +
			"        U ∈ C.objects ∧ V ∈ C.objects ∧ x ∈ P(U) ∧ y ∈ P(V) ⇒ " +
			"        (∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z))) ∧ " +
			"    (∀f g:M. ∀y:Z. " +
			"        f ∈ C.morphisms ∧ " +
			"        g ∈ C.morphisms ∧ " +
			"        C.source(f) = C.source(g) ∧ " +
			"        C.target(f) = C.target(g) ∧ " +
			"        y ∈ P(C.source(f)) ∧ " +
			"        a(f, y) = a(g, y) ⇒ " +
			"        (∃h:M. ∃z:Z. " +
			"            site_point_arrow(C, P, a, C.source(f), y, h, z) ∧ C.compose(f, h) = C.compose(g, h)))",
	},
	Deps: []registry.EntryLike{SiteCopresheafDef, SitePointSpanDef, SitePointArrowDef},
	Reading: "P(U) is the set of lifts of a point to U, the neighbourhoods of the " +
		"point being the pairs of an object and a lift: the category of elements of the " +
		"functor is cofiltered, so the functor is filtering. No coverage is read; the stalk " +
		"of a presheaf at such a functor is the filtered colimit of its sections over the " +
		"neighbourhoods. That the lifts carry a decomposition of an overlap to the fibre " +
		"product of the sets of lifts is a consequence of cofilteredness and is not asked.",
})}

// FilteringFunctor — the lifts of a filtering copresheaf are a covariant functor to sets.
var FilteringFunctor = filteringFunctorThm{family.Add(registry.ProofEntry{
	Name:  "FilteringFunctor",
	Key:   "prop_267091093cb6573e",
	Build: FilteringCopresheaf.Axiom("site_copresheaf(C, P, a)"),
})}

// FilteringNonempty — some object has a lift.
var FilteringNonempty = filteringNonemptyThm{family.Add(registry.ProofEntry{
	Name:  "FilteringNonempty",
	Key:   "prop_450245477378ed2",
	Build: FilteringCopresheaf.Axiom("∃U:A. ∃x:Z. U ∈ C.objects ∧ x ∈ P(U)"),
})}

// FilteringSpan — two lifts have a pointed common refinement.
var FilteringSpan = filteringSpanThm{family.Add(registry.ProofEntry{
	Name: "FilteringSpan",
	Key:  "prop_f92f0a746d2f7dce",
	Build: FilteringCopresheaf.Axiom(Statement{
		Binders: "∀U V:A. ∀x y:Z.",
		Hypotheses: []string{
			"U ∈ C.objects",
			"V ∈ C.objects",
			"x ∈ P(U)",
			"y ∈ P(V)",
		},
		Conclusion: "∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z)",
	}),
})}

// FilteringEqualize — two morphisms that agree at a lift are equalized along a pointed arrow into it.
var FilteringEqualize = filteringEqualizeThm{family.Add(registry.ProofEntry{
	Name: "FilteringEqualize",
	Key:  "prop_6c1ed9e998b2d629",
	Build: FilteringCopresheaf.Axiom(Statement{
		Binders: "∀f g:M. ∀y:Z.",
		Hypotheses: []string{
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"C.source(f) = C.source(g)",
			"C.target(f) = C.target(g)",
			"y ∈ P(C.source(f))",
			"a(f, y) = a(g, y)",
		},
		Conclusion: "∃h:M. ∃z:Z. " +
			"    site_point_arrow(C, P, a, C.source(f), y, h, z) ∧ C.compose(f, h) = C.compose(g, h)",
	}),
})}

// SitePointDef — A point of a site: a filtering copresheaf of lifts which covering families cover.
var SitePointDef = sitePointDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SitePointDef",
	Key:     "prop_e0f215155f05e4bd",
	Const:   "site_point",
	Subject: "P",
	Type:    "category_ops(A, M) → (A → set(set(M))) → (A → set(Z)) → (M → Z → Z) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀J:(A → set(set(M))). ∀P:(A → set(Z)). ∀a:(M → Z → Z). " +
			"    site_point(C, J, P, a) ⇔ " +
			"    filtering_copresheaf(C, P, a) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀x:Z. " +
			"        U ∈ C.objects ∧ S ∈ J(U) ∧ x ∈ P(U) ⇒ " +
			"        (∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x))",
	},
	Deps: []registry.EntryLike{FilteringCopresheaf},
	Reading: "The lifts of the point are a filtering copresheaf, and every lift " +
		"to U comes from a lift to a member of each covering family of U. The coverage " +
		"enters only there: the stalks of presheaves read the filtering copresheaf alone.",
})}

// SitePointFiltering — the lifts of a point of a site are a filtering copresheaf.
var SitePointFiltering = sitePointFilteringThm{family.Add(registry.ProofEntry{
	Name:  "SitePointFiltering",
	Key:   "prop_3b7b0f4e5dfdc7df",
	Build: SitePointDef.Axiom("filtering_copresheaf(C, P, a)"),
})}

// SitePointCovers — every lift to an object comes from a lift to a member of each covering family of it.
var SitePointCovers = sitePointCoversThm{family.Add(registry.ProofEntry{
	Name: "SitePointCovers",
	Key:  "prop_af1462afb8b82fcb",
	Build: SitePointDef.Axiom(Statement{
		Binders: "∀U:A. ∀S:set(M). ∀x:Z.",
		Hypotheses: []string{
			"U ∈ C.objects",
			"S ∈ J(U)",
			"x ∈ P(U)",
		},
		Conclusion: "∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(C.source(f)) ∧ a(f, y) = x",
	}),
})}

// SiteGermDef — The germ of a section at a lift of a point: the sections that agree with it on a common refinement.
var SiteGermDef = siteGermDefThm{family.Define(registry.DefEntry{
	Name:  "SiteGermDef",
	Key:   "prop_341745804a133446",
	Const: "site_germ",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"(A → set(D)) → " +
		"(M → D → D) → " +
		"A → " +
		"Z → " +
		"D → " +
		"set(prod(A, prod(Z, D)))",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → set(D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀x:Z. " +
			"∀s:D. " +
			"    site_germ(C, P, a, F, res, U, x, s) = " +
			"    {(V, y, t):prod(A, prod(Z, D)) | " +
			"        V:A, " +
			"        y:Z, " +
			"        t:D | " +
			"        V ∈ C.objects ∧ " +
			"        y ∈ P(V) ∧ " +
			"        t ∈ F(V) ∧ " +
			"        (∃g h:M. ∃z:Z. site_point_span(C, P, a, U, x, V, y, g, h, z) ∧ res(g, s) = res(h, t))}",
	},
	Deps: []registry.EntryLike{SitePointSpanDef},
	Reading: "A germ is a set of triples of an object, a lift of the point to it and a " +
		"section over it. Two triples have one germ when the sections have one restriction to an " +
		"object with a lift over both lifts; at a point of the site that relation is an equivalence.",
})}

// SiteStalkDef — The stalk of a presheaf of modules at a point: the module of germs.
var SiteStalkDef = siteStalkDefThm{family.Define(registry.DefEntry{
	Name:  "SiteStalkDef",
	Key:   "prop_31b4ae93cbf33ec1",
	Const: "site_stalk",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"module_ops(B, set(prod(A, prod(Z, D))))",
	Abbrev: Abbrev{
		{Name: "germ", Text: "site_germ(C, P, a, λW:A. F(W).carrier, res)"},
	},
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"    site_stalk(C, P, a, F, res) = " +
			"    mk_module(λγ:set(prod(A, prod(Z, D))). λδ:set(prod(A, prod(Z, D))). " +
			"            ⋃{«germ»(C.source(g), z, F(C.source(g)).add(res(g, s), res(h, t))):set( " +
			"                    prod(A, prod(Z, D))) | " +
			"                U:A, " +
			"                x:Z, " +
			"                s:D, " +
			"                V:A, " +
			"                y:Z, " +
			"                t:D, " +
			"                g:M, " +
			"                h:M, " +
			"                z:Z | " +
			"                (U, x, s) ∈ γ ∧ (V, y, t) ∈ δ ∧ site_point_span(C, P, a, U, x, V, y, g, h, z)}, " +
			"        ⋃{«germ»(U, x, F(U).zero):set(prod(A, prod(Z, D))) | " +
			"            U:A, " +
			"            x:Z | " +
			"            U ∈ C.objects ∧ x ∈ P(U)}, " +
			"        λγ:set(prod(A, prod(Z, D))). " +
			"            ⋃{«germ»(U, x, F(U).neg(s)):set(prod(A, prod(Z, D))) | " +
			"                U:A, " +
			"                x:Z, " +
			"                s:D | " +
			"                (U, x, s) ∈ γ}, " +
			"        λc:B. λγ:set(prod(A, prod(Z, D))). " +
			"            ⋃{«germ»(U, x, F(U).smul(c, s)):set(prod(A, prod(Z, D))) | " +
			"                U:A, " +
			"                x:Z, " +
			"                s:D | " +
			"                (U, x, s) ∈ γ}, " +
			"        {«germ»(U, x, s):set(prod(A, prod(Z, D))) | " +
			"            U:A, " +
			"            x:Z, " +
			"            s:D | " +
			"            U ∈ C.objects ∧ x ∈ P(U) ∧ s ∈ F(U).carrier})",
	},
	Deps: []registry.EntryLike{SiteGermDef, SitePointSpanDef},
	Reading: "Each operation is the union of the germs computed from the " +
		"representatives, which at a point of the site is one germ: two germs are added after " +
		"restriction to a common refinement of their lifts, and the zero is the germ of every " +
		"zero section. The carrier is the set of germs of sections over objects with a lift.",
})}

// SiteStalkMapDef — The map a family of maps of sections induces on germs.
var SiteStalkMapDef = siteStalkMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteStalkMapDef",
	Key:   "prop_3ce2fe9531176685",
	Const: "site_stalk_map",
	Type: "category_ops(A, M) → " +
		"(A → set(Z)) → " +
		"(M → Z → Z) → " +
		"(A → set(E)) → " +
		"(M → E → E) → " +
		"(A → D → E) → " +
		"set(prod(A, prod(Z, D))) → " +
		"set(prod(A, prod(Z, E)))",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀G:(A → set(E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"∀γ:set(prod(A, prod(Z, D))). " +
			"    site_stalk_map(C, P, a, G, res', φ, γ) = " +
			"    ⋃{site_germ(C, P, a, G, res', U, x, φ(U, s)):set(prod(A, prod(Z, E))) | " +
			"        U:A, " +
			"        x:Z, " +
			"        s:D | " +
			"        (U, x, s) ∈ γ}",
	},
	Deps: []registry.EntryLike{SiteGermDef},
	Reading: "The germ of the image of each representative, in the target's germs; G is the " +
		"family of the target's sets of sections. For a map of presheaves the germs so obtained are one.",
})}

// ConservativePointsDef — A family of points that detects coverings: a family of morphisms covering every lift of every point is refined by a covering family.
var ConservativePointsDef = conservativePointsDefThm{family.Define(registry.DefEntry{
	Name:  "ConservativePointsDef",
	Key:   "prop_3c5e83afc9ad1743",
	Const: "conservative_points",
	Type: "category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"    conservative_points(C, J, X, P, a) ⇔ " +
			"    (∀i:I. i ∈ X ⇒ site_point(C, J, P(i), a(i))) ∧ " +
			"    (∀U:A. ∀S:set(M). " +
			"        U ∈ C.objects ∧ " +
			"        (∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ∧ " +
			"        (∀i:I. ∀x:Z. " +
			"            i ∈ X ∧ x ∈ P(i, U) ⇒ " +
			"            (∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(i, C.source(f)) ∧ a(i, f, y) = x)) ⇒ " +
			"        (∃S':set(M). " +
			"            S' ∈ J(U) ∧ " +
			"            (∀h:M. " +
			"                h ∈ S' ⇒ " +
			"                (∃f k:M. " +
			"                    f ∈ S ∧ " +
			"                    k ∈ C.morphisms ∧ " +
			"                    C.source(k) = C.source(h) ∧ " +
			"                    C.target(k) = C.source(f) ∧ " +
			"                    C.compose(f, k) = h))))",
	},
	Deps: []registry.EntryLike{SitePointDef},
	Reading: "The points are indexed by X, all on one host type of lifts. Conservativity " +
		"is stated on families of morphisms, with no quantifier over sheaves: a family into U " +
		"that reaches every lift of every point is refined by a covering family. For the empty " +
		"family of points this makes the empty family refine to a covering of every object.",
})}

// ConservativePointsArePoints — each member of a conservative family of points is a point of the site.
var ConservativePointsArePoints = conservativePointsArePointsThm{family.Add(registry.ProofEntry{
	Name: "ConservativePointsArePoints",
	Key:  "prop_c1af261dd5fee16a",
	Build: ConservativePointsDef.Entry().Conjunct(Statement{
		Binders:    "∀i:I.",
		Hypotheses: []string{"i ∈ X"},
		Conclusion: "site_point(C, J, P(i), a(i))",
	}),
})}

// ConservativePointsRefine — a family of morphisms into an object that reaches every lift of every point is refined by a covering family.
var ConservativePointsRefine = conservativePointsRefineThm{family.Add(registry.ProofEntry{
	Name: "ConservativePointsRefine",
	Key:  "prop_106e1dc3ef178efc",
	Build: ConservativePointsDef.Entry().Conjunct(Statement{
		Binders: "∀U:A. ∀S:set(M).",
		Hypotheses: []string{
			"U ∈ C.objects",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"∀i:I. ∀x:Z. i ∈ X ∧ x ∈ P(i, U) ⇒ (∃f:M. ∃y:Z. f ∈ S ∧ y ∈ P(i, C.source(f)) ∧ a(i, f, y) = x)",
		},
		Conclusion: "∃S':set(M). " +
			"    S' ∈ J(U) ∧ " +
			"    (∀h:M. " +
			"        h ∈ S' ⇒ " +
			"        (∃f k:M. " +
			"            f ∈ S ∧ " +
			"            k ∈ C.morphisms ∧ " +
			"            C.source(k) = C.source(h) ∧ " +
			"            C.target(k) = C.source(f) ∧ " +
			"            C.compose(f, k) = h))",
	}),
})}
