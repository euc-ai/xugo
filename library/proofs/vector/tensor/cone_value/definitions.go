// definitions.go — the chapter's definitional layer: tensor functionals of a
// valued field, simultaneous integral restrictions of a family of tensors,
// the truncation of the legs indexed by all natural numbers and restriction
// through truncations, sectors of slopes with their widths and rear points,
// contexts with their assignments, values and types, the tensor of a context
// with its rear taps, the value at a radius as a supremum over truncations,
// the cone value, and the operations on contexts: product, extension, tap,
// change of variables, motion of the body.

package cone_value

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's derivations
// read, and the pair rows its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// SiteScalarDef — the scalar c as a tensor: the label `λk. 0` at every
// site and the coefficient c at the one choice of labels. At c the ring's
// one it is the unit tensor.
var SiteScalarDef = siteScalarDefThm{family.Define(registry.DefEntry{
	Name:  "SiteScalarDef",
	Key:   "prop_d77258d7e92b1290",
	Const: "site_scalar",
	Type:  "ring_ops(A) → A → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀c:A. " +
			"    site_scalar(R, c) = " +
			"    site_tensor_of(λs:B. {λk:num. 0}, λy:(B → num → num). COND(y = (λs:B. λk:num. 0), c, R.zero))",
	},
})}

// SiteWordDef — the basis tensor of the format L at the word w: the labels
// L(s) at each site s, and coefficient one at the choice of labels w and
// zero at every other.
var SiteWordDef = siteWordDefThm{family.Define(registry.DefEntry{
	Name:  "SiteWordDef",
	Key:   "prop_a06b09d20445b152",
	Const: "site_word",
	Type:  "ring_ops(A) → (B → set(num → num)) → (B → num → num) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀L:(B → set(num → num)). ∀w:(B → num → num). " +
			"    site_word(R, L, w) = site_tensor_of(L, λy:(B → num → num). COND(y = w, R.one, R.zero))",
	},
})}

// SiteFamilySumDef — the sum of the tensors T(e), e in the finite set E:
// at each site the labels of all of them, which is their common format
// when they have one, and at each choice of labels the sum of their
// coefficients.
var SiteFamilySumDef = siteFamilySumDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFamilySumDef",
	Key:   "prop_114c3edd80b060ad",
	Const: "site_family_sum",
	Type:  "ring_ops(A) → set(D) → (D → site_tensor(A, B)) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀E:set(D). ∀T:(D → site_tensor(A, B)). " +
			"    site_family_sum(R, E, T) = " +
			"    site_tensor_of(λs:B. ⋃{T(e).labels(s) | e | e ∈ E}, " +
			"        λy:(B → num → num). module_sum(R.add, R.zero, E, λe:D. T(e).coeff(y)))",
	},
})}

// SiteJuxtaposeDef — two tensors on numbered legs side by side: T on the
// legs below m and U, its legs renumbered from m on, after it. The
// coefficient at a choice of labels is T's at the labels of the legs below
// m times U's at the labels of the legs from m on.
var SiteJuxtaposeDef = siteJuxtaposeDefThm{family.Define(registry.DefEntry{
	Name:  "SiteJuxtaposeDef",
	Key:   "prop_f1f1ed1cfcb102c2",
	Const: "site_juxtapose",
	Type:  "ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) → site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀m:num. ∀T U:site_tensor(A, num). " +
			"    site_juxtapose(R, m, T, U) = " +
			"    site_tensor_of(λj:num. COND(j < m, T.labels(j), U.labels(j - m)), " +
			"        λy:(num → num → num). " +
			"            T.coeff(λj:num. COND(j < m, y(j), λk:num. 0)) * U.coeff(λj:num. y(m + j)))",
	},
})}

// SimultaneousRestrictionDef — the family X is a simultaneous integral
// restriction of the family Y over the index set E, on the sites S, for the
// field K with the valuation -ν: every Y(e) is a tensor over K on S, and
// finitely many linear maps, each at one site of S with finitely many new
// labels and entries of K that are zero or have ν at most zero, carry
// Y(e) to X(e) for every e of E at once, the maps not depending on e.
var SimultaneousRestrictionDef = simultaneousRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "SimultaneousRestrictionDef",
	Key:   "prop_b44329b513738076",
	Const: "simultaneous_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, B)) → " +
		"(D → site_tensor(A, B)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)). " +
			"    simultaneous_restriction(K, ν, S, E, X, Y) ⇔ " +
			"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))) ∧ " +
			"    reflexive_transitive_closure(λU:(D → site_tensor(A, B)). λV:(D → site_tensor(A, B)). " +
			"            (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∨ " +
			"            (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
			"                s ∈ S ∧ " +
			"                finite(L) ∧ " +
			"                (∀u v:(num → num). " +
			"                    M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
			"                (∀e:D. e ∈ E ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e)))), " +
			"        X, " +
			"        Y)",
	},
	Reading: "The index set E carries the family: off E the two families are not " +
		"compared. A step that changes nothing on E is allowed, so two families that " +
		"agree on E are restrictions of each other. A single tensor is the family over " +
		"a one-point index set. With ν identically zero every entry of K is integral.",
})}

// SiteTruncateDef — a tensor on numbered legs with its infinite legs cut at
// the level n: a leg with infinitely many labels keeps those of its labels
// that are the labels of the numbers below n, a leg with finitely many labels
// is left alone, and the coefficient is kept where every infinite leg carries
// the label of a number below n and is zero at every other choice of labels.
var SiteTruncateDef = siteTruncateDefThm{family.Define(registry.DefEntry{
	Name:  "SiteTruncateDef",
	Key:   "prop_1cf8863322571773",
	Const: "site_truncate",
	Type:  "ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀T:site_tensor(A, num). " +
			"    site_truncate(R, n, T) = " +
			"    site_tensor_of( " +
			"        λj:num. COND(finite(T.labels(j)), T.labels(j), T.labels(j) ∩ number_labels(n)), " +
			"        λy:(num → num → num). " +
			"            COND(∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ number_labels(n), T.coeff(y), R.zero))",
	},
	Reading: "A leg indexed by all natural numbers carries the labels number_label(i), " +
		"i its index. Every leg of a truncation has finitely many labels, and a tensor whose " +
		"legs all have finitely many labels is its own truncation at every level.",
})}

// TruncationRestrictionDef — the family X of tensors on numbered legs, the
// leg j placed at the site v(j), is a simultaneous integral restriction of
// the family Y, the leg j placed at w(j), over the index set E and on the
// sites S: for every level n there is a level m such that the Y(e) truncated
// at m and grouped at their sites restrict to the X(e) truncated at n and
// grouped at theirs, by the same integral maps at sites of S for every e of
// E.
var TruncationRestrictionDef = truncationRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "TruncationRestrictionDef",
	Key:   "prop_609d94a83f70920f",
	Const: "truncation_restriction",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(B) → " +
		"set(D) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"(D → site_tensor(A, num)) → " +
		"(num → B) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"    truncation_restriction(K, ν, S, E, X, v, Y, w) ⇔ " +
			"    ∀n:num. ∃m:num. " +
			"        simultaneous_restriction(K, " +
			"            ν, " +
			"            S, " +
			"            E, " +
			"            λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v), " +
			"            λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w))",
	},
	Deps: []registry.EntryLike{SimultaneousRestrictionDef, SiteTruncateDef},
	Reading: "The set S of sites is fixed before the levels, and the source level m and " +
		"the maps are chosen for each target level n but not for each index e. A tensor is " +
		"grouped at its sites after it is truncated, so the infinite legs stay separate until " +
		"then. Where the legs of the X(e) and Y(e), e in E, have finitely many labels, the " +
		"truncations change nothing and this is simultaneous_restriction of the grouped tensors.",
})}

// TensorFunctionalDef — p is a tensor functional of the field K with the
// valuation -ν: ν is additive on products of nonzero elements and
// ultrametric; p is ν on scalars; and on the nonzero tensors over K on a
// finite nonempty set S of sites of the plane p adds on tensor products,
// does not increase under an integral restriction, and at a direct sum on
// S is the soft maximum at the width of S.
var TensorFunctionalDef = tensorFunctionalDefThm{family.Define(registry.DefEntry{
	Name:  "TensorFunctionalDef",
	Key:   "prop_fca1c0b49541cf4f",
	Const: "tensor_functional",
	Type:  "field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real). " +
			"    tensor_functional(K, ν, p) ⇔ " +
			"    field_on(K) ∧ " +
			"    (∀a b:A. " +
			"        a ∈ K.carrier ∧ b ∈ K.carrier ∧ a ≠ K.zero ∧ b ≠ K.zero ⇒ " +
			"        ν(a * b) = ν(a) + ν(b) ∧ (a + b ≠ K.zero ⇒ ν(a + b) ≤ max(ν(a), ν(b)))) ∧ " +
			"    (∀c:A. " +
			"        c ∈ K.carrier ∧ c ≠ K.zero ⇒ " +
			"        p(site_scalar⟨A:A, B:num → real⟩(field_ring(K), c)) = ν(c)) ∧ " +
			"    (∀S:set(num → real). ∀T U:site_tensor(A, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ⇒ " +
			"        p(site_product(field_ring(K), T, U)) = p(T) + p(U) ∧ " +
			"        (simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U) ⇒ p(T) ≤ p(U)) ∧ " +
			"        p(site_direct_sum(field_ring(K), S, T, U)) = " +
			"        local_tensor_soft(plane_width(S), p(T), p(U)))",
	},
	Deps: []registry.EntryLike{SiteScalarDef, SimultaneousRestrictionDef},
	Reading: "ν is the negative of the valuation, the logarithm of an absolute " +
		"value: an element of K is integral when it is zero or ν is at most zero there. " +
		"The trivial valuation is ν identically zero. Zero tensors are outside every clause.",
})}

// ConeContextData — the record `cone_context(A)`: `cone_context_of(n, X,
// I, m, z, S)` is the context with the variables i < n, the alphabet X(i)
// and the sector I(i) of the variable i, a pair of slopes, the legs j < m,
// the site z(j) of the leg j, and the body S, the tensor S(x) on the legs
// at each assignment x of the variables. Under a binder C of the type,
// `C.arity`, `C.alphabet(i)`, `C.sector(i)`, `C.legs`, `C.site(j)` and
// `C.body(x)`.
var ConeContextData = family.DefineData(registry.DataEntry{
	Name:   "ConeContext",
	Type:   "cone_context",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "cone_context_of",
			Args: []string{
				"num",
				"num → set(num)",
				"num → prod(real, real)",
				"num",
				"num → num → real",
				"(num → num) → site_tensor(A, num)",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "ConeArityDef", Const: "cone_arity", Field: "arity"},
		{Name: "ConeAlphabetDef", Const: "cone_alphabet", Field: "alphabet"},
		{Name: "ConeSectorDef", Const: "cone_sector", Field: "sector"},
		{Name: "ConeLegsDef", Const: "cone_legs", Field: "legs"},
		{Name: "ConeSiteDef", Const: "cone_site", Field: "site"},
		{Name: "ConeBodyDef", Const: "cone_body", Field: "body"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "ConeContextInduction",
		Recursion:      "ConeContextRecursion",
		Injective:      "ConeContextOfInjective",
		Extensionality: "ConeContextEq",
	},
	Deps: recordRows,
})

// ConeAssignmentsDef — the assignments of a context: a letter of its
// alphabet for each variable, and 0 at every number that is no variable.
// A context with no variable has the one assignment `λi. 0`.
var ConeAssignmentsDef = coneAssignmentsDefThm{family.Define(registry.DefEntry{
	Name:  "ConeAssignmentsDef",
	Key:   "prop_74250aad20e1f639",
	Const: "cone_assignments",
	Type:  "cone_context(A) → set(num → num)",
	Equations: []string{
		"∀C:cone_context(A). " +
			"    cone_assignments(C) = indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet)",
	},
	Deps: []registry.EntryLike{ConeContextData.Fields[0], ConeContextData.Fields[1]},
})}

// SlopeDirectionDef — the direction of slope s: the vector (s, 1). The
// temperature of a point z at the slope s is its inner product with it,
// s · z(0) + z(1).
var SlopeDirectionDef = slopeDirectionDefThm{family.Define(registry.DefEntry{
	Name:  "SlopeDirectionDef",
	Key:   "prop_693a0d5b418c3365",
	Const: "slope_direction",
	Type:  "real → num → real",
	Equations: []string{
		"∀s:real. slope_direction(s) = λi:num. COND(i = 0, s, COND(i = 1, &1, &0))",
	},
})}

// DepthSiteDef — the point of the vertical axis at the height a, the site
// (0, a): its temperature is a at every slope.
var DepthSiteDef = depthSiteDefThm{family.Define(registry.DefEntry{
	Name:  "DepthSiteDef",
	Key:   "prop_b2d4e6fe117eb105",
	Const: "depth_site",
	Type:  "real → num → real",
	Equations: []string{
		"∀a:real. depth_site(a) = λi:num. COND(i = 1, a, &0)",
	},
})}

// SectorWithinDef — the sector J, a pair of slopes, lies within the sector
// I: its interval of slopes is contained in I's.
var SectorWithinDef = sectorWithinDefThm{family.Define(registry.DefEntry{
	Name:  "SectorWithinDef",
	Key:   "prop_14f17cbdbe6ef461",
	Const: "sector_within",
	Type:  "prod(real, real) → prod(real, real) → bool",
	Equations: []string{
		"∀J I:prod(real, real). sector_within(J, I) ⇔ fst(I) ≤ fst(J) ∧ snd(J) ≤ snd(I)",
	},
})}

// SectorWidthDef — the width of the set S of sites in the sector I: the
// integral over the slopes s of I of the greatest temperature of S at s,
// against the angular mass ds / (2 (1 + s²)^(3/2)). It is the part of the
// mean width of S that the unit directions of positive height and slope in
// I contribute.
var SectorWidthDef = sectorWidthDefThm{family.Define(registry.DefEntry{
	Name:  "SectorWidthDef",
	Key:   "prop_f06717fd15aa3175",
	Const: "sector_width",
	Type:  "prod(real, real) → set(num → real) → real",
	Equations: []string{
		"∀I:prod(real, real). ∀S:set(num → real). " +
			"    sector_width(I, S) = " +
			"    real_integral(λs:real. " +
			"            plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)), " +
			"        fst(I), " +
			"        snd(I))",
	},
	Deps: []registry.EntryLike{SlopeDirectionDef},
	Reading: "The unit direction at the angle θ of the open upper half circle has slope " +
		"s = cot θ and is slope_direction(s) / √(1 + s²), so the integrand is the support " +
		"function of S at the unit direction times dθ / 2. The width of {depth_site(&1)} is " +
		"the angular mass of the sector. S is finite and nonempty wherever the width is read.",
})}

// SectorRearConeDef — the rear cone of a sector: the points of the plane
// whose temperature is at most zero at every slope of the sector.
var SectorRearConeDef = sectorRearConeDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearConeDef",
	Key:   "prop_f062b22e9ad6892",
	Const: "sector_rear_cone",
	Type:  "prod(real, real) → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). " +
			"    sector_rear_cone(I) = " +
			"    {v:num → real | " +
			"        v ∈ vec_plane ∧ " +
			"        (∀s:real. " +
			"            fst(I) ≤ s ∧ s ≤ snd(I) ⇒ dot⟨2⟩(real_add, real_mul, v, slope_direction(s)) ≤ &0)}",
	},
	Deps: []registry.EntryLike{SlopeDirectionDef},
})}

// SectorRearSideDef — the part of one side of the square [-r, r]² in the
// rear cone of a sector: the side is the points whose coordinate i is c,
// with c one of r and -r.
var SectorRearSideDef = sectorRearSideDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearSideDef",
	Key:   "prop_70c8a11785c0b793",
	Const: "sector_rear_side",
	Type:  "prod(real, real) → real → num → real → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀r:real. ∀i:num. ∀c:real. " +
			"    sector_rear_side(I, r, i, c) = " +
			"    {v:num → real | v ∈ sector_rear_cone(I) ∧ v(i) = c ∧ |v(1 - i)| ≤ r}",
	},
	Deps: []registry.EntryLike{SectorRearConeDef},
})}

// SectorRearPointsDef — the rear points of a sector at the radius r: on
// each of the four sides of the square [-r, r]², the end points of the
// segment in which the side meets the rear cone.
var SectorRearPointsDef = sectorRearPointsDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearPointsDef",
	Key:   "prop_467b84ccde19692c",
	Const: "sector_rear_points",
	Type:  "prod(real, real) → real → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀r:real. " +
			"    sector_rear_points(I, r) = " +
			"    {v:num → real | " +
			"        ∃i:num. ∃c:real. " +
			"            i < 2 ∧ " +
			"            (c = r ∨ c = -r) ∧ " +
			"            v ∈ sector_rear_side(I, r, i, c) ∧ " +
			"            (∀u w:(num → real). ∀t:real. " +
			"                u ∈ sector_rear_side(I, r, i, c) ∧ " +
			"                w ∈ sector_rear_side(I, r, i, c) ∧ " +
			"                &0 < t ∧ " +
			"                t < &1 ∧ " +
			"                (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ " +
			"                u = w)}",
	},
	Deps: []registry.EntryLike{SectorRearSideDef},
	Reading: "A point of the segment is an end point when it lies strictly between no two distinct " +
		"points of the segment. At a positive radius the set is finite, has at most eight points and is " +
		"the radius times the set at radius one; the foot (0, -r) of the vertical lies in its convex hull.",
})}

// ConeTruncateDef — a context truncated at the level n: the same variables,
// alphabets, sectors, legs and sites, and the body truncated at n at every
// assignment.
var ConeTruncateDef = coneTruncateDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTruncateDef",
	Key:   "prop_b117de2db3394d68",
	Const: "cone_truncate",
	Type:  "field_ops(A) → num → cone_context(A) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀n:num. ∀C:cone_context(A). " +
			"    cone_truncate(K, n, C) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        C.site, " +
			"        λx:(num → num). site_truncate(field_ring(K), n, C.body(x)))",
	},
	Deps: []registry.EntryLike{
		SiteTruncateDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
	Reading: "The truncations have the assignments, the values and the types " +
		"of the context. Where the body of a context has finitely many labels on " +
		"every leg, the body of each truncation is the body of the context.",
})}

// ConeContextOnDef — C is a context over the field K with the valuation
// -ν: each variable has a finite nonempty alphabet and a sector of positive
// length; the legs stand in the plane; the body has one format for all
// assignments, in which some of the legs may have infinitely many labels;
// from some level on, the body truncated at the level is at each assignment
// a nonzero tensor over K on the legs; among the legs with finitely many
// labels are separating taps, legs J and labels l(j, x) such that the
// tensor at x carries the one label l(j, x) on the leg j, the labels
// together telling the assignments apart; and the coefficients decay along
// the infinite legs: for some e > 0 and M, a nonzero coefficient sits on
// each infinite leg at the label of a number, the index, and its ν is at
// most M less e times the sum of the indices.
var ConeContextOnDef = coneContextOnDefThm{family.Define(registry.DefEntry{
	Name:  "ConeContextOnDef",
	Key:   "prop_64244b9b067fb976",
	Const: "cone_context_on",
	Type:  "field_ops(A) → (A → real) → cone_context(A) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). " +
			"    cone_context_on(K, ν, C) ⇔ " +
			"    (∀i:num. " +
			"        i < C.arity ⇒ " +
			"        finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅ ∧ fst(C.sector(i)) < snd(C.sector(i))) ∧ " +
			"    (∀j:num. j < C.legs ⇒ C.site(j) ∈ vec_plane) ∧ " +
			"    (∀x y:(num → num). " +
			"        x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ " +
			"        C.body(x).labels = C.body(y).labels) ∧ " +
			"    (∀x:(num → num). ∀j:num. " +
			"        x ∈ cone_assignments(C) ∧ ¬finite(C.body(x).labels(j)) ⇒ j < C.legs) ∧ " +
			"    (∃N:num. ∀n:num. ∀x:(num → num). " +
			"        N ≤ n ∧ x ∈ cone_assignments(C) ⇒ " +
			"        site_tensor_on(field_ring(K), " +
			"            {j:num | j < C.legs}, " +
			"            site_truncate(field_ring(K), n, C.body(x))) ∧ " +
			"        site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))) ∧ " +
			"    (∃J:set(num). ∃l:(num → (num → num) → num → num). " +
			"        (∀j:num. j ∈ J ⇒ j < C.legs) ∧ " +
			"        (∀j:num. ∀x:(num → num). " +
			"            j ∈ J ∧ x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))) ∧ " +
			"        (∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
			"            j ∈ J ∧ x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = l(j, x)) ∧ " +
			"        (∀x y:(num → num). " +
			"            x ∈ cone_assignments(C) ∧ " +
			"            y ∈ cone_assignments(C) ∧ " +
			"            (∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)) ⇒ " +
			"            x = y)) ∧ " +
			"    (∃e M:real. " +
			"        &0 < e ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ " +
			"            (∀j:num. ¬finite(C.body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
			"            ν(C.body(x).coeff(y)) ≤ " +
			"            M - e * (Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0)))))",
	},
	Deps: []registry.EntryLike{
		SiteTruncateDef,
		ConeAssignmentsDef,
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
	Reading: "The body is read at assignments only. A leg with infinitely many labels is an " +
		"infinite leg, indexed by all natural numbers: the index i is the label number_label(i). ν is " +
		"the negative of the valuation, so the decay says that an entry at the indices i₁, …, i_r of " +
		"the infinite legs has valuation at least e·(i₁ + ⋯ + i_r) − M. Where every leg has finitely " +
		"many labels the truncations are the body itself and the decay holds for every ν: the predicate " +
		"is then the same for all ν. Every coefficient of the body lies in K and vanishes off the " +
		"format, as it does for a tensor on the legs: a nonzero one shows in the truncations from some " +
		"level on. A context with no variable has one assignment, which the empty set of legs separates.",
})}

// ConeTermDef — the term of a context at the assignment x as a tensor in
// the plane: the body at x with each leg placed at its site, the legs at
// one site grouped into one local space. It is read where the legs have
// finitely many labels: for a context with an infinite leg, at a truncation.
var ConeTermDef = coneTermDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTermDef",
	Key:   "prop_1335de2b3ad8aaf1",
	Const: "cone_term",
	Type:  "field_ops(A) → cone_context(A) → (num → num) → site_tensor(A, num → real)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀x:(num → num). " +
			"    cone_term(K, C, x) = site_group(field_ring(K), C.body(x), C.site)",
	},
	Deps: []registry.EntryLike{ConeContextData.Fields[4], ConeContextData.Fields[5]},
})}

// ConeRearWordDef — the rear taps of the assignment x at the radius r, as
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
	Deps: []registry.EntryLike{
		SectorRearPointsDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[2],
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
		SiteWordDef,
		SiteFamilySumDef,
		ConeAssignmentsDef,
		ConeTermDef,
		ConeRearWordDef,
	},
})}

// ConeBackedValueDef — the value at the radius r of a context whose legs
// have finitely many labels: the functional p at the tensor with the rear
// taps, less the value those rear taps have with one tap of each variable at
// the origin for body, the sum over the variables of the logarithm of the
// alphabet's size times the width of the origin with the rear points.
var ConeBackedValueDef = coneBackedValueDefThm{family.Define(registry.DefEntry{
	Name:  "ConeBackedValueDef",
	Key:   "prop_9896fff5fef549c5",
	Const: "cone_backed_value",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀C:cone_context(A). ∀r:real. " +
			"    cone_backed_value(K, p, C, r) = " +
			"    p(cone_backed(K, C, r)) - " +
			"    Σ_{i<C.arity} log(&card(C.alphabet(i))) * " +
			"    plane_width({λk:num. &0} ∪ sector_rear_points(C.sector(i), r))",
	},
	Deps: []registry.EntryLike{
		SectorRearPointsDef,
		ConeBackedDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
	},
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
		SiteTruncateDef,
		ConeTruncateDef,
		ConeAssignmentsDef,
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

// ConeTypeDef — the value f, a function of the assignment, has the type I
// in the context C: it depends only on the variables whose sector lies
// within I.
var ConeTypeDef = coneTypeDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTypeDef",
	Key:   "prop_4799dcb9b2d26128",
	Const: "cone_type",
	Type:  "cone_context(A) → prod(real, real) → ((num → num) → num) → bool",
	Equations: []string{
		"∀C:cone_context(A). ∀I:prod(real, real). ∀f:((num → num) → num). " +
			"    cone_type(C, I, f) ⇔ " +
			"    ∀x y:(num → num). " +
			"        x ∈ cone_assignments(C) ∧ " +
			"        y ∈ cone_assignments(C) ∧ " +
			"        (∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
			"        f(x) = f(y)",
	},
	Deps: []registry.EntryLike{
		SectorWithinDef,
		ConeAssignmentsDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[2],
	},
})}

// ConeEntropyDef — the entropy of the value f of a context: the Shannon
// entropy, with natural logarithms, of the law of f when every assignment
// is equally likely.
var ConeEntropyDef = coneEntropyDefThm{family.Define(registry.DefEntry{
	Name:  "ConeEntropyDef",
	Key:   "prop_9885d1a2901da08b",
	Const: "cone_entropy",
	Type:  "cone_context(A) → ((num → num) → num) → real",
	Equations: []string{
		"∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    cone_entropy(C, f) = " +
			"    -Σ_{c∈image(f, cone_assignments(C))} &card({x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}) / " +
			"    &card(cone_assignments(C)) * " +
			"    log(&card({x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}) / &card(cone_assignments(C)))",
	},
	Deps: []registry.EntryLike{ConeAssignmentsDef},
})}

// ConeProductDef — the product of two separate contexts: the variables of
// C followed by those of D, each with its alphabet and sector, the legs of
// C followed by those of D at their sites, and at an assignment the body
// of C at its part beside the body of D at its part.
var ConeProductDef = coneProductDefThm{family.Define(registry.DefEntry{
	Name:  "ConeProductDef",
	Key:   "prop_e3818e3b64bd5536",
	Const: "cone_product",
	Type:  "field_ops(A) → cone_context(A) → cone_context(A) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C D:cone_context(A). " +
			"    cone_product(K, C, D) = " +
			"    cone_context_of(C.arity + D.arity, " +
			"        λi:num. COND(i < C.arity, C.alphabet(i), D.alphabet(i - C.arity)), " +
			"        λi:num. COND(i < C.arity, C.sector(i), D.sector(i - C.arity)), " +
			"        C.legs + D.legs, " +
			"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(λi:num. COND(i < C.arity, x(i), 0)), " +
			"                D.body(λi:num. x(C.arity + i))))",
	},
	Deps: []registry.EntryLike{
		SiteJuxtaposeDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
})}

// ConeAssignmentPullDef — an assignment read along a renumbering u of n
// variables: the variable i < n takes the letter x gives u(i).
var ConeAssignmentPullDef = coneAssignmentPullDefThm{family.Define(registry.DefEntry{
	Name:  "ConeAssignmentPullDef",
	Key:   "prop_f02361c712a556fe",
	Const: "cone_assignment_pull",
	Type:  "num → (num → num) → (num → num) → num → num",
	Equations: []string{
		"∀n:num. ∀u x:(num → num). cone_assignment_pull(n, u, x) = λi:num. COND(i < n, x(u(i)), 0)",
	},
})}

// ConeExtensionDef — E is an extension of the context C along the
// renumbering u of the variables, over the field K with the valuation -ν:
// both are contexts over K and ν; u sends the variables
// of C to distinct variables of E with the same alphabets and sectors; and
// some renumbering w sends the legs of C to distinct legs of E at the same
// sites with the same labels, so that the body of E at an assignment is
// the body of C at the assignment's old part, read on those legs, times a
// factor g with values in K that depends on the labels of the other legs
// only.
var ConeExtensionDef = coneExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "ConeExtensionDef",
	Key:   "prop_1b0c40f657a4977",
	Const: "cone_extension",
	Type:  "field_ops(A) → (A → real) → cone_context(A) → cone_context(A) → (num → num) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀C E:cone_context(A). ∀u:(num → num). " +
			"    cone_extension(K, ν, C, E, u) ⇔ " +
			"    cone_context_on(K, ν, C) ∧ " +
			"    cone_context_on(K, ν, E) ∧ " +
			"    injective_on({i:num | i < C.arity}, u) ∧ " +
			"    (∀i:num. " +
			"        i < C.arity ⇒ " +
			"        u(i) < E.arity ∧ E.alphabet(u(i)) = C.alphabet(i) ∧ E.sector(u(i)) = C.sector(i)) ∧ " +
			"    (∃w:(num → num). ∃g:((num → num) → (num → num → num) → A). " +
			"        injective_on({j:num | j < C.legs}, w) ∧ " +
			"        (∀j:num. j < C.legs ⇒ w(j) < E.legs ∧ E.site(w(j)) = C.site(j)) ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). g(x, y) ∈ K.carrier) ∧ " +
			"        (∀x:(num → num). ∀y z:(num → num → num). " +
			"            (∀j:num. (∀k:num. k < C.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)) ⇒ g(x, y) = g(x, z)) ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(E) ⇒ " +
			"            (∀j:num. " +
			"                j < C.legs ⇒ " +
			"                E.body(x).labels(w(j)) = " +
			"                C.body(cone_assignment_pull(C.arity, u, x)).labels(j)) ∧ " +
			"            E.body(x).coeff(y) = " +
			"            C.body(cone_assignment_pull(C.arity, u, x)).coeff( " +
			"                λj:num. COND(j < C.legs, y(w(j)), λk:num. 0)) * " +
			"            g(x, y)))",
	},
	Deps: []registry.EntryLike{ConeContextOnDef, ConeAssignmentPullDef},
	Reading: "The old variables and the old factors are kept as they are, and the new factors, " +
		"whose product is g, may depend on every variable. The factor g is zero at a choice of labels " +
		"that is none of E's on the other legs. A value f of C is the value λx. " +
		"f(cone_assignment_pull(C.arity, u, x)) of E. Every context extends itself along the identity. " +
		"An infinite leg of C is an infinite leg of E, and the new factors may have infinite legs.",
})}

// ConeTapDef — a context with one more tap: a new leg at the site b that
// carries, at each assignment x, the one label of the number f(x), its
// labels being those of the values f takes.
var ConeTapDef = coneTapDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTapDef",
	Key:   "prop_fbb9e27c7268f5c7",
	Const: "cone_tap",
	Type:  "field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀b:(num → real). " +
			"    cone_tap(K, C, f, b) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs + 1, " +
			"        λj:num. COND(j < C.legs, C.site(j), b), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(x), " +
			"                site_word(field_ring(K), " +
			"                    λj:num. " +
			"                        COND(j = 0, " +
			"                            {number_label(f(y)) | y | y ∈ cone_assignments(C)}, " +
			"                            {λk:num. 0}), " +
			"                    λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))))",
	},
	Deps: []registry.EntryLike{SiteWordDef, SiteJuxtaposeDef, ConeAssignmentsDef},
})}

// ConeExplicitTapDef — the context C has an explicit tap of the value f at
// the site a: a leg at a on which the body at each assignment x carries
// the one label of the number f(x).
var ConeExplicitTapDef = coneExplicitTapDefThm{family.Define(registry.DefEntry{
	Name:  "ConeExplicitTapDef",
	Key:   "prop_732e503c1fd0c940",
	Const: "cone_explicit_tap",
	Type:  "field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀a:(num → real). " +
			"    cone_explicit_tap(K, C, f, a) ⇔ " +
			"    ∃j:num. " +
			"        j < C.legs ∧ " +
			"        C.site(j) = a ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = number_label(f(x)))",
	},
	Deps: []registry.EntryLike{ConeAssignmentsDef},
})}

// ConeLabelDef — the context of one variable with the alphabet Q and the
// sector I whose body is k taps of the variable, at the sites a(j), j < k.
var ConeLabelDef = coneLabelDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLabelDef",
	Key:   "prop_9281bb192bd47f72",
	Const: "cone_label",
	Type: "field_ops(A) → " +
		"set(num) → " +
		"prod(real, real) → " +
		"num → " +
		"(num → num → real) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀Q:set(num). ∀I:prod(real, real). ∀k:num. ∀a:(num → num → real). " +
			"    cone_label(K, Q, I, k, a) = " +
			"    cone_context_of(1, " +
			"        λi:num. Q, " +
			"        λi:num. I, " +
			"        k, " +
			"        a, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. COND(j < k, {number_label(c) | c | c ∈ Q}, {λn:num. 0}), " +
			"                λj:num. COND(j < k, number_label(x(0)), λn:num. 0)))",
	},
	Deps: []registry.EntryLike{SiteWordDef, ConeContextData.Fields[0]},
})}

// ConeTriangularDef — σ is a triangular change of variables from the
// assignments of D to those of C: it maps the assignments of D onto those
// of C, and for every sector J two assignments of D agree on the variables
// of D with sector within J exactly when their images agree on the
// variables of C with sector within J.
var ConeTriangularDef = coneTriangularDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTriangularDef",
	Key:   "prop_f6e12702ca6b9d15",
	Const: "cone_triangular",
	Type:  "cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool",
	Equations: []string{
		"∀C D:cone_context(A). ∀σ:((num → num) → num → num). " +
			"    cone_triangular(C, D, σ) ⇔ " +
			"    (∀x:(num → num). x ∈ cone_assignments(D) ⇒ σ(x) ∈ cone_assignments(C)) ∧ " +
			"    (∀y:(num → num). " +
			"        y ∈ cone_assignments(C) ⇒ ∃x:(num → num). x ∈ cone_assignments(D) ∧ σ(x) = y) ∧ " +
			"    (∀J:prod(real, real). ∀x y:(num → num). " +
			"        x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ " +
			"        ((∀i:num. i < D.arity ∧ sector_within(D.sector(i), J) ⇒ x(i) = y(i)) ⇔ " +
			"            (∀i:num. i < C.arity ∧ sector_within(C.sector(i), J) ⇒ σ(x)(i) = σ(y)(i))))",
	},
	Deps: []registry.EntryLike{SectorWithinDef, ConeAssignmentsDef},
	Reading: "Taking J to contain every sector shows σ injective. For the variables " +
		"of one sector as a block: the old block is a function of the new block and of " +
		"the new variables of strictly smaller sectors, and a bijection of the blocks " +
		"when those are held fixed. A block of one letter may stand for no variable.",
})}

// ConePlaceDef — a context with its legs moved: the leg j at the site
// z(j), everything else kept.
var ConePlaceDef = conePlaceDefThm{family.Define(registry.DefEntry{
	Name:  "ConePlaceDef",
	Key:   "prop_c251d1cd96ece577",
	Const: "cone_place",
	Type:  "cone_context(A) → (num → num → real) → cone_context(A)",
	Equations: []string{
		"∀C:cone_context(A). ∀z:(num → num → real). " +
			"    cone_place(C, z) = cone_context_of(C.arity, C.alphabet, C.sector, C.legs, z, C.body)",
	},
	Deps: []registry.EntryLike{
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[5],
	},
})}

// ConeTranslateDef — a context with every leg of its body translated by
// the vector v.
var ConeTranslateDef = coneTranslateDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTranslateDef",
	Key:   "prop_b6f93dc721e3eb30",
	Const: "cone_translate",
	Type:  "cone_context(A) → (num → real) → cone_context(A)",
	Equations: []string{
		"∀C:cone_context(A). ∀v:(num → real). " +
			"    cone_translate(C, v) = cone_place(C, λj:num. λk:num. C.site(j, k) + v(k))",
	},
	Deps: []registry.EntryLike{ConePlaceDef, ConeContextData.Fields[4]},
})}

// ConeCopiesDef — n copies of the context C side by side: the product of n
// copies of C, the copy number c holding the variables c · C.arity + i and
// the legs c · C.legs + l.
var ConeCopiesDef = coneCopiesDefThm{family.Define(registry.DefEntry{
	Name:  "ConeCopiesDef",
	Key:   "prop_aa7751ec911a3a61",
	Const: "cone_copies",
	Type:  "field_ops(A) → cone_context(A) → num → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). " +
			"    cone_copies(K, C, 0) = " +
			"    cone_context_of(0, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        0, " +
			"        C.site, " +
			"        λx:(num → num). site_unit⟨A:A, B:num⟩(field_ring(K)))",
		"∀K:field_ops(A). ∀C:cone_context(A). ∀n:num. " +
			"    cone_copies(K, C, suc(n)) = cone_product(K, cone_copies(K, C, n), C)",
	},
	Reading: "The copies are independent: an assignment of the product is an " +
		"assignment of each copy, and its term is the product of their terms. With no copy " +
		"it is the context with no variable and no leg, whose one term is the unit tensor.",
})}
