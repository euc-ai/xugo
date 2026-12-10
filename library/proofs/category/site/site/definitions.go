// definitions.go — a coverage on a category, presheaves and sheaves of
// sets and of modules on it with their maps, isomorphisms and short exact
// sequences, and the coverage of a topological space.

package site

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
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CoverageDef — Covering families of morphisms into each object: they hold the identity, pull back along every morphism up to refinement, and compose.
var CoverageDef = coverageDefThm{family.Define(registry.DefEntry{
	Name:  "CoverageDef",
	Key:   "prop_75d5baef63ca9138",
	Const: "coverage",
	Type:  "category_ops(A, M) → (A → set(set(M))) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀J:(A → set(set(M))). " +
			"    coverage(C, J) ⇔ " +
			"    category(C) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀f:M. " +
			"        U ∈ C.objects ∧ S ∈ J(U) ∧ f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ∧ " +
			"    (∀U:A. U ∈ C.objects ⇒ {C.identity(U)} ∈ J(U)) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀g:M. " +
			"        U ∈ C.objects ∧ S ∈ J(U) ∧ g ∈ C.morphisms ∧ C.target(g) = U ⇒ " +
			"        (∃S':set(M). " +
			"            S' ∈ J(C.source(g)) ∧ " +
			"            (∀h:M. " +
			"                h ∈ S' ⇒ " +
			"                (∃f k:M. " +
			"                    f ∈ S ∧ " +
			"                    k ∈ C.morphisms ∧ " +
			"                    C.source(k) = C.source(h) ∧ " +
			"                    C.target(k) = C.source(f) ∧ " +
			"                    C.compose(f, k) = C.compose(g, h))))) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀T:(M → set(M)). " +
			"        U ∈ C.objects ∧ S ∈ J(U) ∧ (∀f:M. f ∈ S ⇒ T(f) ∈ J(C.source(f))) ⇒ " +
			"        {C.compose(f, h):M | f:M, h:M | f ∈ S ∧ h ∈ T(f)} ∈ J(U))",
	},
	Reading: "J(U) is the set of covering families of U, each a set of morphisms with target " +
		"U. No fibre product is asked of the category: a covering family pulls back along g only up " +
		"to a covering family of the source of g each of whose members, composed with g, factors " +
		"through a member of the first. The identity family and the composite of a covering family " +
		"with covering families of its members are covering, so two covering families of one object " +
		"have a common refinement. The empty family may cover an object; J is read only at objects.",
})}

// CoverageCategory — a coverage lives on a category.
var CoverageCategory = coverageCategoryThm{family.Add(registry.ProofEntry{
	Name: "CoverageCategory",
	Key:  "prop_77708e1210fd26da",
	Build: CoverageDef.Entry().Conjunct(Statement{
		Conclusion: "category(C)",
	}),
})}

// CoverageArrows — each member of a covering family of U is a morphism with target U.
var CoverageArrows = coverageArrowsThm{family.Add(registry.ProofEntry{
	Name: "CoverageArrows",
	Key:  "prop_1b2586103f2923fc",
	Build: CoverageDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A. ∀S:set(M). ∀f:M.",
		Hypotheses: []string{"U ∈ C.objects", "S ∈ J(U)", "f ∈ S"},
		Conclusion: "f ∈ C.morphisms ∧ C.target(f) = U",
	}),
})}

// CoverageIdentity — the identity of an object is a covering family of it.
var CoverageIdentity = coverageIdentityThm{family.Add(registry.ProofEntry{
	Name: "CoverageIdentity",
	Key:  "prop_a7e86a532791cbfa",
	Build: CoverageDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "{C.identity(U)} ∈ J(U)",
	}),
})}

// CoveragePullback — a covering family of U pulls back along a morphism into U up to refinement: some covering family of its source has each member, composed with the morphism, factor through a member of the first.
var CoveragePullback = coveragePullbackThm{family.Add(registry.ProofEntry{
	Name: "CoveragePullback",
	Key:  "prop_f544147b374d496",
	Build: CoverageDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A. ∀S:set(M). ∀g:M.",
		Hypotheses: []string{"U ∈ C.objects", "S ∈ J(U)", "g ∈ C.morphisms", "C.target(g) = U"},
		Conclusion: "∃S':set(M). " +
			"    S' ∈ J(C.source(g)) ∧ " +
			"    (∀h:M. " +
			"        h ∈ S' ⇒ " +
			"        (∃f k:M. " +
			"            f ∈ S ∧ " +
			"            k ∈ C.morphisms ∧ " +
			"            C.source(k) = C.source(h) ∧ " +
			"            C.target(k) = C.source(f) ∧ " +
			"            C.compose(f, k) = C.compose(g, h)))",
	}),
})}

// CoverageCompose — the composites of a covering family of U with covering families of its members cover U.
var CoverageCompose = coverageComposeThm{family.Add(registry.ProofEntry{
	Name: "CoverageCompose",
	Key:  "prop_e6b96edc8dcae607",
	Build: CoverageDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A. ∀S:set(M). ∀T:(M → set(M)).",
		Hypotheses: []string{"U ∈ C.objects", "S ∈ J(U)", "∀f:M. f ∈ S ⇒ T(f) ∈ J(C.source(f))"},
		Conclusion: "{C.compose(f, h):M | f:M, h:M | f ∈ S ∧ h ∈ T(f)} ∈ J(U)",
	}),
})}

// SitePresheafDef — A presheaf of sets on a category: a set of sections over each object, restricted along each morphism.
var SitePresheafDef = sitePresheafDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SitePresheafDef",
	Key:     "prop_f9c33403f35a7ded",
	Const:   "site_presheaf",
	Subject: "F",
	Type:    "category_ops(A, M) → (A → set(D)) → (M → D → D) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀F:(A → set(D)). ∀res:(M → D → D). " +
			"    site_presheaf(C, F, res) ⇔ " +
			"    category(C) ∧ " +
			"    (∀f:M. ∀s:D. f ∈ C.morphisms ∧ s ∈ F(C.target(f)) ⇒ res(f, s) ∈ F(C.source(f))) ∧ " +
			"    (∀U:A. ∀s:D. U ∈ C.objects ∧ s ∈ F(U) ⇒ res(C.identity(U), s) = s) ∧ " +
			"    (∀f g:M. ∀s:D. " +
			"        f ∈ C.morphisms ∧ g ∈ C.morphisms ∧ C.target(f) = C.source(g) ∧ s ∈ F(C.target(g)) ⇒ " +
			"        res(C.compose(g, f), s) = res(f, res(g, s)))",
	},
	Reading: "The restriction along f carries the sections over the target " +
		"of f to those over its source; every set of sections lies in the one host " +
		"type D. Nothing is asked of res off the sections, nor of F off the objects.",
})}

// PresheafCategory — a presheaf lives on a category.
var PresheafCategory = presheafCategoryThm{family.Add(registry.ProofEntry{
	Name:  "PresheafCategory",
	Key:   "prop_d1d3ad2a07c7d92b",
	Build: SitePresheafDef.Axiom("category(C)"),
})}

// PresheafRestricts — restriction along a morphism carries the sections over its target to sections over its source.
var PresheafRestricts = presheafRestrictsThm{family.Add(registry.ProofEntry{
	Name: "PresheafRestricts",
	Key:  "prop_8f2a510e6fe3dbf8",
	Build: SitePresheafDef.Axiom(Statement{
		Binders:    "∀f:M. ∀s:D.",
		Hypotheses: []string{"f ∈ C.morphisms", "s ∈ F(C.target(f))"},
		Conclusion: "res(f, s) ∈ F(C.source(f))",
	}),
})}

// PresheafIdentity — restriction along an identity is the identity on sections.
var PresheafIdentity = presheafIdentityThm{family.Add(registry.ProofEntry{
	Name: "PresheafIdentity",
	Key:  "prop_c56ed90798d17c45",
	Build: SitePresheafDef.Axiom(Statement{
		Binders:    "∀U:A. ∀s:D.",
		Hypotheses: []string{"U ∈ C.objects", "s ∈ F(U)"},
		Conclusion: "res(C.identity(U), s) = s",
	}),
})}

// PresheafCompose — restriction along a composite is restriction in two steps.
var PresheafCompose = presheafComposeThm{family.Add(registry.ProofEntry{
	Name: "PresheafCompose",
	Key:  "prop_8957c4078d8cd6e2",
	Build: SitePresheafDef.Axiom(Statement{
		Binders: "∀f g:M. ∀s:D.",
		Hypotheses: []string{
			"f ∈ C.morphisms",
			"g ∈ C.morphisms",
			"C.target(f) = C.source(g)",
			"s ∈ F(C.target(g))",
		},
		Conclusion: "res(C.compose(g, f), s) = res(f, res(g, s))",
	}),
})}

// SiteSheafDef — A sheaf of sets for a coverage: sections are determined by, and glue from, their restrictions to a covering family.
var SiteSheafDef = siteSheafDefThm{family.Define(registry.DefEntry{
	Name:  "SiteSheafDef",
	Key:   "prop_8b3dc437ee7466d6",
	Const: "site_sheaf",
	Type:  "category_ops(A, M) → (A → set(set(M))) → (A → set(D)) → (M → D → D) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀J:(A → set(set(M))). ∀F:(A → set(D)). ∀res:(M → D → D). " +
			"    site_sheaf(C, J, F, res) ⇔ " +
			"    site_presheaf(C, F, res) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀s t:D. " +
			"        U ∈ C.objects ∧ " +
			"        S ∈ J(U) ∧ " +
			"        s ∈ F(U) ∧ " +
			"        t ∈ F(U) ∧ " +
			"        (∀f:M. f ∈ S ⇒ res(f, s) = res(f, t)) ⇒ " +
			"        s = t) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀σ:(M → D). " +
			"        U ∈ C.objects ∧ " +
			"        S ∈ J(U) ∧ " +
			"        (∀f:M. f ∈ S ⇒ σ(f) ∈ F(C.source(f))) ∧ " +
			"        (∀f f' g g':M. " +
			"            f ∈ S ∧ " +
			"            f' ∈ S ∧ " +
			"            g ∈ C.morphisms ∧ " +
			"            g' ∈ C.morphisms ∧ " +
			"            C.target(g) = C.source(f) ∧ " +
			"            C.target(g') = C.source(f') ∧ " +
			"            C.source(g) = C.source(g') ∧ " +
			"            C.compose(f, g) = C.compose(f', g') ⇒ " +
			"            res(g, σ(f)) = res(g', σ(f'))) ⇒ " +
			"        (∃s:D. s ∈ F(U) ∧ (∀f:M. f ∈ S ⇒ res(f, s) = σ(f))))",
	},
	Deps: []registry.EntryLike{SitePresheafDef},
	Reading: "A family of sections over the members of a covering family is " +
		"compatible when its restrictions agree on every pair of morphisms from one object " +
		"that the two members carry to the same morphism into U; no fibre product names " +
		"the overlap. Over an object the empty family covers, the sections are one point.",
})}

// SheafPresheaf — a sheaf of sets is a presheaf of sets.
var SheafPresheaf = sheafPresheafThm{family.Add(registry.ProofEntry{
	Name:  "SheafPresheaf",
	Key:   "prop_a8315423edce618b",
	Build: SiteSheafDef.Entry().Conjunct("site_presheaf(C, F, res)"),
})}

// SheafSeparated — two sections that agree on every member of a covering family are equal.
var SheafSeparated = sheafSeparatedThm{family.Add(registry.ProofEntry{
	Name: "SheafSeparated",
	Key:  "prop_4b029cd6fc911972",
	Build: SiteSheafDef.Entry().Conjunct(Statement{
		Binders: "∀U:A. ∀S:set(M). ∀s t:D.",
		Hypotheses: []string{
			"U ∈ C.objects",
			"S ∈ J(U)",
			"s ∈ F(U)",
			"t ∈ F(U)",
			"∀f:M. f ∈ S ⇒ res(f, s) = res(f, t)",
		},
		Conclusion: "s = t",
	}),
})}

// SheafGlues — a compatible family of sections over the members of a covering family glues to a section.
var SheafGlues = sheafGluesThm{family.Add(registry.ProofEntry{
	Name: "SheafGlues",
	Key:  "prop_c5f86d1e56a81e5f",
	Build: SiteSheafDef.Entry().Conjunct(Statement{
		Binders: "∀U:A. ∀S:set(M). ∀σ:(M → D).",
		Hypotheses: []string{
			"U ∈ C.objects",
			"S ∈ J(U)",
			"∀f:M. f ∈ S ⇒ σ(f) ∈ F(C.source(f))",
			"∀f f' g g':M. " +
				"    f ∈ S ∧ " +
				"    f' ∈ S ∧ " +
				"    g ∈ C.morphisms ∧ " +
				"    g' ∈ C.morphisms ∧ " +
				"    C.target(g) = C.source(f) ∧ " +
				"    C.target(g') = C.source(f') ∧ " +
				"    C.source(g) = C.source(g') ∧ " +
				"    C.compose(f, g) = C.compose(f', g') ⇒ " +
				"    res(g, σ(f)) = res(g', σ(f'))",
		},
		Conclusion: "∃s:D. s ∈ F(U) ∧ (∀f:M. f ∈ S ⇒ res(f, s) = σ(f))",
	}),
})}

// ModuleSitePresheafDef — A presheaf of modules: a module record over each object on one host type, with linear restrictions.
var ModuleSitePresheafDef = moduleSitePresheafDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "ModuleSitePresheafDef",
	Key:     "prop_3dbef93a2824cd92",
	Const:   "module_site_presheaf",
	Subject: "F",
	Type:    "ring_ops(B) → category_ops(A, M) → (A → module_ops(B, D)) → (M → D → D) → bool",
	Equations: []string{
		"∀R:ring_ops(B). ∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀res:(M → D → D). " +
			"    module_site_presheaf(R, C, F, res) ⇔ " +
			"    comm_ring_on(R) ∧ " +
			"    site_presheaf(C, λU:A. F(U).carrier, res) ∧ " +
			"    (∀U:A. U ∈ C.objects ⇒ module_on(R, F(U))) ∧ " +
			"    (∀f:M. f ∈ C.morphisms ⇒ module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f)))",
	},
	Deps: []registry.EntryLike{SitePresheafDef},
	Reading: "The underlying presheaf of sets is that of the carriers. A presheaf of abelian " +
		"groups is the case of the ring of integers. The ring is asked to be a commutative ring " +
		"here, which the module over an object would give, because the category may have no object.",
})}

// ModulePresheafRing — the scalars of a presheaf of modules form a commutative ring.
var ModulePresheafRing = modulePresheafRingThm{family.Add(registry.ProofEntry{
	Name:  "ModulePresheafRing",
	Key:   "prop_31122209b7973c2a",
	Build: ModuleSitePresheafDef.Axiom("comm_ring_on(R)"),
})}

// ModulePresheafSets — the carriers of a presheaf of modules are a presheaf of sets.
var ModulePresheafSets = modulePresheafSetsThm{family.Add(registry.ProofEntry{
	Name:  "ModulePresheafSets",
	Key:   "prop_9630ae2efda548bf",
	Build: ModuleSitePresheafDef.Axiom("site_presheaf(C, λU:A. F(U).carrier, res)"),
})}

// ModulePresheafModule — the sections over an object form a module.
var ModulePresheafModule = modulePresheafModuleThm{family.Add(registry.ProofEntry{
	Name: "ModulePresheafModule",
	Key:  "prop_6efada7a7e422246",
	Build: ModuleSitePresheafDef.Axiom(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "module_on(R, F(U))",
	}),
})}

// ModulePresheafLinear — the restriction along a morphism is linear.
var ModulePresheafLinear = modulePresheafLinearThm{family.Add(registry.ProofEntry{
	Name: "ModulePresheafLinear",
	Key:  "prop_f994656ea54014db",
	Build: ModuleSitePresheafDef.Axiom(Statement{
		Binders:    "∀f:M.",
		Hypotheses: []string{"f ∈ C.morphisms"},
		Conclusion: "module_homomorphism(R, F(C.target(f)), F(C.source(f)), res(f))",
	}),
})}

// ModuleSiteSheafDef — A sheaf of modules: a presheaf of modules whose carriers are a sheaf of sets.
var ModuleSiteSheafDef = moduleSiteSheafDefThm{family.Define(registry.DefEntry{
	Name:  "ModuleSiteSheafDef",
	Key:   "prop_33b0336ff1910e9e",
	Const: "module_site_sheaf",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"    module_site_sheaf(R, C, J, F, res) ⇔ " +
			"    module_site_presheaf(R, C, F, res) ∧ site_sheaf(C, J, λU:A. F(U).carrier, res)",
	},
	Deps: []registry.EntryLike{ModuleSitePresheafDef, SiteSheafDef},
	Reading: "The sheaf condition is the one of sets; the glued section of a " +
		"family of sections is unique, so gluing is linear without being asked to be.",
})}

// ModuleSheafPresheaf — a sheaf of modules is a presheaf of modules.
var ModuleSheafPresheaf = moduleSheafPresheafThm{family.Add(registry.ProofEntry{
	Name:  "ModuleSheafPresheaf",
	Key:   "prop_715b23c7357b91c2",
	Build: ModuleSiteSheafDef.Entry().Conjunct("module_site_presheaf(R, C, F, res)"),
})}

// ModuleSheafSets — the carriers of a sheaf of modules are a sheaf of sets.
var ModuleSheafSets = moduleSheafSetsThm{family.Add(registry.ProofEntry{
	Name:  "ModuleSheafSets",
	Key:   "prop_e5cb5422b31417b",
	Build: ModuleSiteSheafDef.Entry().Conjunct("site_sheaf(C, J, λU:A. F(U).carrier, res)"),
})}

// SiteSheafMapDef — A map of presheaves of modules: a linear map over each object, commuting with the restrictions.
var SiteSheafMapDef = siteSheafMapDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteSheafMapDef",
	Key:     "prop_470714ae9721cb63",
	Const:   "site_sheaf_map",
	Subject: "φ",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"(A → D → E) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"    site_sheaf_map(R, C, F, res, G, res', φ) ⇔ " +
			"    (∀U:A. U ∈ C.objects ⇒ module_homomorphism(R, F(U), G(U), φ(U))) ∧ " +
			"    (∀f:M. ∀s:D. " +
			"        f ∈ C.morphisms ∧ s ∈ F(C.target(f)).carrier ⇒ " +
			"        φ(C.source(f), res(f, s)) = res'(f, φ(C.target(f), s)))",
	},
	Reading: "The map is a family indexed by the objects. The definition reads no " +
		"sheaf condition, so it is the notion of a map for presheaves and for sheaves alike.",
})}

// SheafMapLinear — the map of sections over an object is linear.
var SheafMapLinear = sheafMapLinearThm{family.Add(registry.ProofEntry{
	Name: "SheafMapLinear",
	Key:  "prop_5a2b608b76aed668",
	Build: SiteSheafMapDef.Axiom(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "module_homomorphism(R, F(U), G(U), φ(U))",
	}),
})}

// SheafMapNatural — the maps of sections commute with the restrictions.
var SheafMapNatural = sheafMapNaturalThm{family.Add(registry.ProofEntry{
	Name: "SheafMapNatural",
	Key:  "prop_b5de7aa4b91653f5",
	Build: SiteSheafMapDef.Axiom(Statement{
		Binders: "∀f:M. ∀s:D.",
		Hypotheses: []string{
			"f ∈ C.morphisms",
			"s ∈ F(C.target(f)).carrier",
		},
		Conclusion: "φ(C.source(f), res(f, s)) = res'(f, φ(C.target(f), s))",
	}),
})}

// SiteSheafIsomorphismDef — An isomorphism of presheaves of modules: a map of presheaves whose component over every object is an isomorphism of modules.
var SiteSheafIsomorphismDef = siteSheafIsomorphismDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "SiteSheafIsomorphismDef",
	Key:     "prop_131aa812b6da1488",
	Const:   "site_sheaf_isomorphism",
	Subject: "φ",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"(A → D → E) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀φ:(A → D → E). " +
			"    site_sheaf_isomorphism(R, C, F, res, G, res', φ) ⇔ " +
			"    site_sheaf_map(R, C, F, res, G, res', φ) ∧ " +
			"    (∀U:A. U ∈ C.objects ⇒ module_isomorphism(R, F(U), G(U), φ(U)))",
	},
	Deps: []registry.EntryLike{SiteSheafMapDef},
	Reading: "The inverse components commute with the restrictions as well, so they are an " +
		"isomorphism back (SiteSheafIsomorphismInverse). Like site_sheaf_map it reads no sheaf condition.",
})}

// SheafIsomorphismMap — an isomorphism of presheaves of modules is a map of presheaves.
var SheafIsomorphismMap = sheafIsomorphismMapThm{family.Add(registry.ProofEntry{
	Name:  "SheafIsomorphismMap",
	Key:   "prop_ef41a99e56bd4375",
	Build: SiteSheafIsomorphismDef.Axiom("site_sheaf_map(R, C, F, res, G, res', φ)"),
})}

// SheafIsomorphismComponent — the component over an object is an isomorphism of modules.
var SheafIsomorphismComponent = sheafIsomorphismComponentThm{family.Add(registry.ProofEntry{
	Name: "SheafIsomorphismComponent",
	Key:  "prop_754fd9f5e2c0adfc",
	Build: SiteSheafIsomorphismDef.Axiom(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "module_isomorphism(R, F(U), G(U), φ(U))",
	}),
})}

// SiteShortExactDef — A short exact sequence of sheaves of modules: left exact over every object, and onto locally.
var SiteShortExactDef = siteShortExactDefThm{family.Define(registry.DefEntry{
	Name:  "SiteShortExactDef",
	Key:   "prop_2e5a9f0c0bc88ba0",
	Const: "site_short_exact",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"(A → module_ops(B, H)) → " +
		"(M → H → H) → " +
		"(A → D → E) → " +
		"(A → E → H) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"    site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p) ⇔ " +
			"    module_site_sheaf(R, C, J, F', res') ∧ " +
			"    module_site_sheaf(R, C, J, F, res) ∧ " +
			"    module_site_sheaf(R, C, J, F'', res'') ∧ " +
			"    site_sheaf_map(R, C, F', res', F, res, i) ∧ " +
			"    site_sheaf_map(R, C, F, res, F'', res'', p) ∧ " +
			"    (∀U:A. " +
			"        U ∈ C.objects ⇒ " +
			"        injective_on(F'(U).carrier, i(U)) ∧ " +
			"        exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))) ∧ " +
			"    (∀U:A. ∀s:H. " +
			"        U ∈ C.objects ∧ s ∈ F''(U).carrier ⇒ " +
			"        (∃S:set(M). " +
			"            S ∈ J(U) ∧ " +
			"            (∀f:M. " +
			"                f ∈ S ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s)))))",
	},
	Deps: []registry.EntryLike{ModuleSiteSheafDef, SiteSheafMapDef},
	Reading: "The sequence is 0 → F' → F → F'' → 0. Over an object i is injective and its " +
		"image is the kernel of p; p need not be onto there: a section of F'' lifts only over " +
		"the members of some covering family. The three sheaves may sit on three host types.",
})}

// ShortExactSubSheaf — the kernel term of a short exact sequence is a sheaf of modules.
var ShortExactSubSheaf = shortExactSubSheafThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactSubSheaf",
	Key:   "prop_3a332c8be724d81d",
	Build: SiteShortExactDef.Entry().Conjunct("module_site_sheaf(R, C, J, F', res')"),
})}

// ShortExactSheaf — the middle term of a short exact sequence is a sheaf of modules.
var ShortExactSheaf = shortExactSheafThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactSheaf",
	Key:   "prop_a594f2a540314c69",
	Build: SiteShortExactDef.Entry().Conjunct("module_site_sheaf(R, C, J, F, res)"),
})}

// ShortExactQuotientSheaf — the quotient term of a short exact sequence is a sheaf of modules.
var ShortExactQuotientSheaf = shortExactQuotientSheafThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactQuotientSheaf",
	Key:   "prop_fc825aa8d050e95d",
	Build: SiteShortExactDef.Entry().Conjunct("module_site_sheaf(R, C, J, F'', res'')"),
})}

// ShortExactInclusion — the first map of a short exact sequence is a map of presheaves of modules.
var ShortExactInclusion = shortExactInclusionThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactInclusion",
	Key:   "prop_ddb038cf33f7b9b",
	Build: SiteShortExactDef.Entry().Conjunct("site_sheaf_map(R, C, F', res', F, res, i)"),
})}

// ShortExactProjection — the second map of a short exact sequence is a map of presheaves of modules.
var ShortExactProjection = shortExactProjectionThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactProjection",
	Key:   "prop_33e189a3c5bcc1d1",
	Build: SiteShortExactDef.Entry().Conjunct("site_sheaf_map(R, C, F, res, F'', res'', p)"),
})}

// ShortExactAtObjects — over each object the first map is injective and its image is the kernel of the second.
var ShortExactAtObjects = shortExactAtObjectsThm{family.Add(registry.ProofEntry{
	Name: "ShortExactAtObjects",
	Key:  "prop_6b7b00a256854b4c",
	Build: SiteShortExactDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A.",
		Hypotheses: []string{"U ∈ C.objects"},
		Conclusion: "injective_on(F'(U).carrier, i(U)) ∧ " +
			"exact_at(F''(U).zero, F'(U).carrier, F(U).carrier, i(U), p(U))",
	}),
})}

// ShortExactLocallyOnto — a section of the quotient lifts over the members of some covering family.
var ShortExactLocallyOnto = shortExactLocallyOntoThm{family.Add(registry.ProofEntry{
	Name: "ShortExactLocallyOnto",
	Key:  "prop_e214e91a89d8a9a",
	Build: SiteShortExactDef.Entry().Conjunct(Statement{
		Binders:    "∀U:A. ∀s:H.",
		Hypotheses: []string{"U ∈ C.objects", "s ∈ F''(U).carrier"},
		Conclusion: "∃S:set(M). " +
			"    S ∈ J(U) ∧ " +
			"    (∀f:M. f ∈ S ⇒ (∃u:E. u ∈ F(C.source(f)).carrier ∧ p(C.source(f), u) = res''(f, s)))",
	}),
})}
