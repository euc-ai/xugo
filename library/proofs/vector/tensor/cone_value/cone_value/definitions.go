// definitions.go — the definitional layer of the cone value: the rear sites and the sites of a
// context at a radius, the rear word of an assignment, the tensor with rear taps, the lettered
// tensor and where its indices stand, the rear reference, the value of a truncation at a radius, the
// value at a radius as a supremum over truncations, and the cone value as its limit.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeRearSitesDef — the rear sites of a context at the radius r: the rear
// points of the sectors of its variables at r, and the origin.
var ConeRearSitesDef = coneRearSitesDefThm{family.Define(registry.DefEntry{
	Name:  "ConeRearSitesDef",
	Key:   "prop_a8c16301662b8d32",
	Const: "cone_rear_sites",
	Type:  "cone_context(A) → real → set(num → real)",
	Equations: []string{
		"∀C:cone_context(A). ∀r:real. " +
			"    cone_rear_sites(C, r) = " +
			"    {v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} ∪ {λk:num. &0}",
	},
})}

// ConeSitesDef — the sites of a context at the radius r: the sites of its
// legs, and its rear sites at r.
var ConeSitesDef = coneSitesDefThm{family.Define(registry.DefEntry{
	Name:  "ConeSitesDef",
	Key:   "prop_445343df48768a8b",
	Const: "cone_sites",
	Type:  "cone_context(A) → real → set(num → real)",
	Equations: []string{
		"∀C:cone_context(A). ∀r:real. " +
			"    cone_sites(C, r) = {C.site(j) | j | j < C.legs} ∪ cone_rear_sites(C, r)",
	},
	Deps: []registry.EntryLike{ConeRearSitesDef},
	Reading: "The tensor with rear taps of a context at the radius r, and " +
		"of each of its truncations at a level, is a nonzero tensor on these sites.",
})}

// ConeRearWordDef — the rear word of the assignment x at the radius r, as
// a choice of labels: at the site d the letters x(i) of the variables i
// that have d among the rear points of their sector, packed into one
// label.
var ConeRearWordDef = coneRearWordDefThm{family.Define(registry.DefEntry{
	Name:  "ConeRearWordDef",
	Key:   "prop_bcf84c3d7a9dfdd0",
	Const: "cone_rear_word",
	Type:  "cone_context(A) → real → (num → num) → (num → real) → num → num",
	Equations: []string{
		"∀C:cone_context(A). ∀r:real. ∀x:(num → num). ∀d:(num → real). " +
			"    cone_rear_word(C, r, x, d) = " +
			"    label_pack(λi:num. " +
			"            COND(i < C.arity ∧ d ∈ sector_rear_points(C.sector(i), r), " +
			"                number_label(x(i)), " +
			"                λk:num. 0))",
	},
})}

// ConeBackedDef — the tensor of a context with its rear taps at the radius
// r: the sum over the assignments x of the term at x times the basis
// tensor recording, at the rear points of each variable's sector, the
// letter x gives that variable.
var ConeBackedDef = coneBackedDefThm{family.Define(registry.DefEntry{
	Name:  "ConeBackedDef",
	Key:   "prop_c1bf866404ca42f5",
	Const: "cone_backed",
	Type:  "field_ops(A) → cone_context(A) → real → site_tensor(A, num → real)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀r:real. " +
			"    cone_backed(K, C, r) = " +
			"    site_family_sum(field_ring(K), " +
			"        cone_assignments(C), " +
			"        λx:(num → num). " +
			"            site_product(field_ring(K), " +
			"                cone_term(K, C, x), " +
			"                site_word(field_ring(K), " +
			"                    λd:(num → real). " +
			"                        {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}, " +
			"                    cone_rear_word(C, r, x))))",
	},
	Deps: []registry.EntryLike{
		ConeRearWordDef,
	},
})}

// ConeLetteredDef — the lettered tensor of a context, the one tensor F the
// tensor with rear taps is read at: δ lists below N pairs of a variable with
// a point, and F is the sum over the assignments x of the body at x beside
// the basis tensor that carries, on the rear index C.legs + l of each listed
// pair δ(l), the letter x gives the pair's variable. Its indices are
// numbered: the legs, then the N rear indices.
var ConeLetteredDef = coneLetteredDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLetteredDef",
	Key:   "prop_d70dd99e09a90a7f",
	Const: "cone_lettered",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → prod(num, num → real)) → " +
		"num → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀δ:(num → prod(num, num → real)). ∀N:num. " +
			"    cone_lettered(K, C, δ, N) = site_family_sum(field_ring(K), cone_assignments(C), «piece»)",
	},
	Abbrev: Abbrev{
		{Name: "letters", Text: "λl:num. " +
			"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
		{Name: "spelled", Text: "λx:(num → num). λl:num. " +
			"    COND(l < N, number_label(x(fst(δ(l)))), λk:num. 0)"},
		{Name: "piece", Text: "λx:(num → num). " +
			"    site_juxtapose(field_ring(K), " +
			"        C.legs, " +
			"        C.body(x), " +
			"        site_word(field_ring(K), «letters», «spelled»(x)))"},
	},
	Reading: "Where every leg has finitely many labels and δ lists below N the pairs " +
		"of a variable with a rear point of its sector at the radius one, F does not move " +
		"with the placement of the legs or with the radius: placed at cone_rear_placement, " +
		"the tensor with rear taps relabels onto it. Only the sites its indices stand at move.",
})}

// ConeRearPlacementDef — where the indices of the lettered tensor stand in
// the plane: a leg i at its site z(i), and the rear index C.legs + l of a
// listed pair δ(l), l < N, at r times the pair's point. An index past them
// stands at the origin.
var ConeRearPlacementDef = coneRearPlacementDefThm{family.Define(registry.DefEntry{
	Name:  "ConeRearPlacementDef",
	Key:   "prop_e4e716bdd44c9ca4",
	Const: "cone_rear_placement",
	Type: "cone_context(A) → " +
		"(num → prod(num, num → real)) → " +
		"num → " +
		"(num → num → real) → " +
		"real → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀C:cone_context(A). ∀δ:(num → prod(num, num → real)). ∀N:num. ∀z:(num → num → real). ∀r:real. " +
			"    cone_rear_placement(C, δ, N, z, r) = λi:num. λk:num. COND(i < C.legs, z(i, k), r * «e»(i, k))",
	},
	Abbrev: Abbrev{
		{Name: "e", Text: "λj:num. COND(j - C.legs < N, snd(δ(j - C.legs)), λk:num. &0)"},
	},
	Reading: "Where δ lists below N the pairs of a variable with a rear point of its sector at " +
		"the radius one and r is positive, a rear index stands at a rear point at r of its " +
		"variable's sector, and every rear point at r is where the rear index of a listed pair stands.",
})}

// ConeRearReferenceDef — the rear reference of a context at the radius r:
// the sum over the variables of the logarithm of the alphabet's size times
// the width of the origin with the rear points of the variable's sector at r.
// It is the value the rear taps have with one tap of each variable at the
// origin for body.
var ConeRearReferenceDef = coneRearReferenceDefThm{family.Define(registry.DefEntry{
	Name:  "ConeRearReferenceDef",
	Key:   "prop_5a7a17f3165dd1ea",
	Const: "cone_rear_reference",
	Type:  "cone_context(A) → real → real",
	Equations: []string{
		"∀C:cone_context(A). ∀r:real. " +
			"    cone_rear_reference(C, r) = " +
			"    Σ_{i<C.arity} log(&card(C.alphabet(i))) * " +
			"    plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), r))",
	},
	Reading: "It is what the value at the radius subtracts from the functional " +
		"at the tensor with rear taps. For positive r the rear points at r are r " +
		"times those at the radius one, so the rear reference grows linearly in r.",
})}

// ConeBackedValueDef — the value at the radius r of a context whose legs
// have finitely many labels: the functional p at the tensor with the rear
// taps, less the rear reference.
var ConeBackedValueDef = coneBackedValueDefThm{family.Define(registry.DefEntry{
	Name:  "ConeBackedValueDef",
	Key:   "prop_12bb3e2cdaf14efe",
	Const: "cone_backed_value",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A). ∀r:real. " +
			"    cone_backed_value(K, p, C, r) = p(cone_backed(K, C, r)) - cone_rear_reference(C, r)",
	},
	Deps: []registry.EntryLike{ConeBackedDef, ConeRearReferenceDef},
	Reading: "At the truncation of a context at the level n it is the value of that " +
		"truncation at the radius r: cone_backed_value(K, p, cone_truncate(K, n, C), r).",
})}

// ConeRearValueDef — the value of a context at the radius r: the supremum,
// over the levels n at which every term truncated at n is nonzero, of the
// value at the radius r of the context truncated at n.
var ConeRearValueDef = coneRearValueDefThm{family.Define(registry.DefEntry{
	Name:  "ConeRearValueDef",
	Key:   "prop_9d717b0f3435f192",
	Const: "cone_rear_value",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A). ∀r:real. " +
			"    cone_rear_value(K, p, C, r) = " +
			"    sup({cone_backed_value(K, p, cone_truncate(K, n, C), r) | " +
			"            n:num | " +
			"            ∀x:(num → num). " +
			"                x ∈ cone_assignments(C) ⇒ " +
			"                site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))})",
	},
	Deps: []registry.EntryLike{
		ConeBackedValueDef,
	},
	Reading: "A truncation that kills a term is left out: the functional says nothing of " +
		"a zero tensor. For a context the levels kept are all the levels from some level on, " +
		"the values at them increase with the level, a projection of a leg being integral, and " +
		"the decay bounds them. For a context whose legs have finitely many labels every level " +
		"gives the same value, that of cone_backed_value at the context itself.",
})}

// ConeValueDef — the cone value of a context for the functional p: the
// limit of its value at the radius r as r grows. The supremum over the
// truncations is taken first, at each radius, and the limit in the radius
// second.
var ConeValueDef = coneValueDefThm{family.Define(registry.DefEntry{
	Name:  "ConeValueDef",
	Key:   "prop_ef62b5a5cee33d64",
	Const: "cone_value",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A). " +
			"    cone_value(K, p, C) = εl:real. (λr:real. cone_rear_value(K, p, C, r)) ⟶ l (at +∞)",
	},
	Deps: []registry.EntryLike{ConeRearValueDef},
})}
