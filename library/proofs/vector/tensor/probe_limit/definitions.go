// definitions.go — the chapter's definitional layer: restriction of a
// probe's port sector, cuts of a sector into pieces, the splice of probes
// on the pieces and the mask of taps, classes of real sequences along an
// ultrafilter and the iterated ultrafilter, limit systems with their
// contexts, probes, arguments and extensions, supply and order in the
// limit, and the reading of a probe across a sector.

package probe_limit

import (
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeRestrictDef — the restriction of a probe to the sector J: the port
// sector changed to J, every seed sector and the body kept.
var ProbeRestrictDef = probeRestrictDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeRestrictDef",
	Key:   "prop_9af3c64cacd8510f",
	Const: "probe_restrict",
	Type:  "cone_probe(A) → prod(real, real) → cone_probe(A)",
	Equations: []string{
		"∀F:cone_probe(A). ∀J:prod(real, real). " +
			"    probe_restrict(F, J) = " +
			"    cone_probe_of(cone_context_of(F.context.arity, " +
			"            F.context.alphabet, " +
			"            λi:num. COND(i = 0, J, F.context.sector(i)), " +
			"            F.context.legs, " +
			"            F.context.site, " +
			"            F.context.body), " +
			"        F.group)",
	},
})}

// SectorPieceDef — the piece j of a sequence c of cut slopes: the sector
// from c(j) to c(j + 1).
var SectorPieceDef = sectorPieceDefThm{family.Define(registry.DefEntry{
	Name:  "SectorPieceDef",
	Key:   "prop_5c34fdf299df0bda",
	Const: "sector_piece",
	Type:  "(num → real) → num → prod(real, real)",
	Equations: []string{
		"∀c:(num → real). ∀j:num. sector_piece(c, j) = (c(j), c(suc(j)))",
	},
})}

// SectorCutDef — c cuts the sector I into k pieces: the slopes c(0) <
// c(1) < … < c(k) run from the lower end of I to its upper end.
var SectorCutDef = sectorCutDefThm{family.Define(registry.DefEntry{
	Name:  "SectorCutDef",
	Key:   "prop_e611a4a1d34254c9",
	Const: "sector_cut",
	Type:  "prod(real, real) → (num → real) → num → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀c:(num → real). ∀k:num. " +
			"    sector_cut(I, c, k) ⇔ " +
			"    0 < k ∧ c(0) = fst(I) ∧ c(k) = snd(I) ∧ (∀j:num. j < k ⇒ c(j) < c(suc(j)))",
	},
})}

// ProbeSpliceDef — the splice of the probes G(j), j < k, with the upper
// tap at the site b on the sector I: the port is the product of one
// witness for each G(j), read by G(j) and of the sector of its port, and of
// a remainder tapped at b.
var ProbeSpliceDef = probeSpliceDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSpliceDef",
	Key:   "prop_d490c193b3a0108d",
	Const: "probe_splice",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(num → cone_probe(A)) → " +
		"num → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀b:(num → real). " +
			"∀G:(num → cone_probe(A)). " +
			"    probe_splice(K, X, I, b, G, 0) = probe_tap(K, X, I, b)",
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀b:(num → real). " +
			"∀G:(num → cone_probe(A)). " +
			"∀k:num. " +
			"    probe_splice(K, X, I, b, G, suc(k)) = " +
			"    probe_transfer(K, λx:num. x, G(k), probe_splice(K, X, I, b, G, k))",
	},
	Reading: "Each step is the transfer along the identity: it adjoins a witness, " +
		"read by G(k) and of the sector of the port of G(k), and reads the earlier splice " +
		"at the quotient of the port by the witness. The witnesses have the sectors of " +
		"the pieces and the port the sector I. Only the probes G(j) with j < k are read.",
})}

// ProbeMaskDef — the mask on the cut c of the sector I with the site a(j)
// on the piece j: the splice of the taps at a(j) on the pieces j < k, with
// the upper tap at the site b.
var ProbeMaskDef = probeMaskDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeMaskDef",
	Key:   "prop_7584cb5b028a415c",
	Const: "probe_mask",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"num → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀c:(num → real). " +
			"∀a:(num → num → real). " +
			"∀b:(num → real). " +
			"∀k:num. " +
			"    probe_mask(K, X, I, c, a, b, k) = " +
			"    probe_splice(K, X, I, b, λj:num. probe_tap(K, X, sector_piece(c, j), a(j)), k)",
	},
	Deps: []registry.EntryLike{SectorPieceDef, ProbeSpliceDef},
	Reading: "The temperature of the mask at a slope s of the piece j is that of the site a(j), " +
		"s · a(j)(0) + a(j)(1): a function of the slope that is affine on each piece and may jump at " +
		"the cuts. The mask is read where b is at least as warm as every a(j) across its piece.",
})}

// UltraEqualDef — two real sequences have one class along U: their
// difference tends to zero along U.
var UltraEqualDef = ultraEqualDefThm{family.Define(registry.DefEntry{
	Name:  "UltraEqualDef",
	Key:   "prop_eab9598756a3b1ce",
	Const: "ultra_equal",
	Type:  "set(set(D)) → (D → real) → (D → real) → bool",
	Equations: []string{
		"∀U:set(set(D)). ∀a b:(D → real). " +
			"    ultra_equal(U, a, b) ⇔ ∀e:real. &0 < e ⇒ {i:D | |a(i) - b(i)| < e} ∈ U",
	},
})}

// UltraBelowDef — the class of the real sequence a along U is at most the
// class of b: the positive part of their difference tends to zero along U.
var UltraBelowDef = ultraBelowDefThm{family.Define(registry.DefEntry{
	Name:  "UltraBelowDef",
	Key:   "prop_6357368768fb60c9",
	Const: "ultra_below",
	Type:  "set(set(D)) → (D → real) → (D → real) → bool",
	Equations: []string{
		"∀U:set(set(D)). ∀a b:(D → real). " +
			"    ultra_below(U, a, b) ⇔ ∀e:real. &0 < e ⇒ {i:D | a(i) < b(i) + e} ∈ U",
	},
})}

// UltraIterateDef — the iterated ultrafilter on pairs of an outer index b
// and an inner index n: a set of pairs is large when, for a V-large set of
// outer indices b, its inner indices at b form a W(b)-large set.
var UltraIterateDef = ultraIterateDefThm{family.Define(registry.DefEntry{
	Name:  "UltraIterateDef",
	Key:   "prop_31ee13258c939ad8",
	Const: "ultra_iterate",
	Type:  "set(set(B)) → (B → set(set(D))) → set(set(prod(B, D)))",
	Equations: []string{
		"∀V:set(set(B)). ∀W:(B → set(set(D))). " +
			"    ultra_iterate(V, W) = {S:set(prod(B, D)) | {b:B | {n:D | (b, n) ∈ S} ∈ W(b)} ∈ V}",
	},
})}

// ProbeLimitSystemDef — a limit system on the index type D: an ultrafilter
// U on the indices along which some sequence of natural numbers tends to
// infinity, and at each index i a field K(i), the negative ν(i) of a
// valuation and a functional p(i), which form a tensor functional on a
// U-large set of indices.
var ProbeLimitSystemDef = probeLimitSystemDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitSystemDef",
	Key:   "prop_c4ec88b7c3571143",
	Const: "probe_limit_system",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"    probe_limit_system(U, K, ν, p) ⇔ " +
			"    ultra_on(U) ∧ " +
			"    (∃m:(D → num). ∀n:num. {i:D | n ≤ m(i)} ∈ U) ∧ " +
			"    {i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
	},
	Reading: "A set of indices is large when it belongs to U. A nonprincipal ultrafilter on a " +
		"countable index set has a sequence tending to infinity along it, and so has every iterated " +
		"ultrafilter whose inner ultrafilters have one. The data need only be given on a large set.",
})}

// ProbeLimitContextDef — the sequence C is a context of the limit system:
// C(i) is a context over K(i) and ν(i) on a large set of indices.
var ProbeLimitContextDef = probeLimitContextDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitContextDef",
	Key:   "prop_ee6a966a3dc2e847",
	Const: "probe_limit_context",
	Type:  "set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → cone_context(A)) → bool",
	Equations: []string{
		"∀U:set(set(D)). ∀K:(D → field_ops(A)). ∀ν:(D → A → real). ∀C:(D → cone_context(A)). " +
			"    probe_limit_context(U, K, ν, C) ⇔ {i:D | cone_context_on(K(i), ν(i), C(i))} ∈ U",
	},
})}

// ProbeLimitOnDef — the sequence F is a probe of the limit system on the
// groups X(i) with the port sectors I(i): F(i) is a probe on X(i) with the
// port sector I(i) on a large set of indices.
var ProbeLimitOnDef = probeLimitOnDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitOnDef",
	Key:   "prop_e554c2f4d719335c",
	Const: "probe_limit_on",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → group_ops(num)) → " +
		"(D → prod(real, real)) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"    probe_limit_on(U, K, ν, X, I, F) ⇔ {i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∈ U",
	},
})}

// ProbeLimitArgumentDef — the sequence f of values is an admissible
// argument, in the contexts C(i), of the probes on X(i) with the port
// sectors I(i), on a large set of indices.
var ProbeLimitArgumentDef = probeLimitArgumentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitArgumentDef",
	Key:   "prop_73d196d823c2bd4b",
	Const: "probe_limit_argument",
	Type: "set(set(D)) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"(D → prod(real, real)) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀f:(D → (num → num) → num). " +
			"    probe_limit_argument(U, C, X, I, f) ⇔ {i:D | probe_argument(C(i), X(i), I(i), f(i))} ∈ U",
	},
})}

// ProbeLimitExtensionDef — the sequence E extends the sequence C along
// the renumberings u(i), on a large set of indices.
var ProbeLimitExtensionDef = probeLimitExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitExtensionDef",
	Key:   "prop_822c8ac083203ab4",
	Const: "probe_limit_extension",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → cone_context(A)) → " +
		"(D → cone_context(A)) → " +
		"(D → num → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"    probe_limit_extension(U, K, ν, C, E, u) ⇔ " +
			"    {i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ∈ U",
	},
})}

// ProbeLimitCarryDef — a sequence f of values of the contexts C(i) read in
// extensions along the renumberings u(i): at each index the value f(i) at
// the old part of the assignment.
var ProbeLimitCarryDef = probeLimitCarryDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitCarryDef",
	Key:   "prop_1e01388fa94cf921",
	Const: "probe_limit_carry",
	Type: "(D → cone_context(A)) → " +
		"(D → num → num) → " +
		"(D → (num → num) → num) → " +
		"D → " +
		"(num → num) → " +
		"num",
	Equations: []string{
		"∀C:(D → cone_context(A)). ∀u:(D → num → num). ∀f:(D → (num → num) → num). " +
			"    probe_limit_carry(C, u, f) = " +
			"    λi:D. λx:(num → num). f(i, cone_assignment_pull(C(i).arity, u(i), x))",
	},
})}

// ProbeLimitSuppliedDef — the contexts C(i) supply the reading F(f) in the
// limit: for every sequence of extensions of them, the original contexts
// included, the cost of the reading tends to zero along U.
var ProbeLimitSuppliedDef = probeLimitSuppliedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitSuppliedDef",
	Key:   "prop_f0afe0564aad80ad",
	Const: "probe_limit_supplied",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → cone_probe(A)) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num). " +
			"    probe_limit_supplied(U, K, ν, p, C, F, f) ⇔ " +
			"    ∀E:(D → cone_context(A)). ∀u:(D → num → num). " +
			"        probe_limit_extension(U, K, ν, C, E, u) ⇒ " +
			"        ultra_equal(U, " +
			"            λi:D. probe_cost(K(i), p(i), E(i), F(i), probe_limit_carry(C, u, f, i)), " +
			"            λi:D. &0)",
	},
	Deps: []registry.EntryLike{UltraEqualDef, ProbeLimitExtensionDef, ProbeLimitCarryDef},
	Reading: "The cost may be positive at every index. A sequence of contexts that are " +
		"contexts on no large set has no sequence of extensions and supplies everything, so " +
		"the statements about supply in the limit carry the context hypothesis.",
})}

// ProbeLimitBelowDef — G is below F in the order of the limit: the
// directed defect of G(i) given F(i) tends to zero along U.
var ProbeLimitBelowDef = probeLimitBelowDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitBelowDef",
	Key:   "prop_ddcc5fead317ab57",
	Const: "probe_limit_below",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_probe(A)) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀G F:(D → cone_probe(A)). " +
			"    probe_limit_below(U, K, p, G, F) ⇔ " +
			"    ultra_equal(U, λi:D. probe_defect(K(i), p(i), G(i), F(i)), λi:D. &0)",
	},
	Deps: []registry.EntryLike{UltraEqualDef},
})}

// ProbeLimitAcrossDef — G reads F across the sector J, on the ambient
// sector I with the floor a elsewhere: G is a probe of the limit system on
// the fixed sector I, its restriction to J is F up to the order of the
// limit both ways, and its restriction to every sector of I that meets J
// in at most an end is the tap at the site a, both ways.
var ProbeLimitAcrossDef = probeLimitAcrossDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitAcrossDef",
	Key:   "prop_3fddbc84775f6066",
	Const: "probe_limit_across",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(D → cone_probe(A)) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F G:(D → cone_probe(A)). " +
			"    probe_limit_across(U, K, ν, p, X, I, J, a, F, G) ⇔ " +
			"    sector_within(J, I) ∧ " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, G) ∧ " +
			"    probe_limit_below(U, K, p, λi:D. probe_restrict(G(i), J), F) ∧ " +
			"    probe_limit_below(U, K, p, F, λi:D. probe_restrict(G(i), J)) ∧ " +
			"    (∀L:prod(real, real). " +
			"        fst(L) < snd(L) ∧ sector_within(L, I) ∧ (snd(L) ≤ fst(J) ∨ snd(J) ≤ fst(L)) ⇒ " +
			"        probe_limit_below(U, " +
			"            K, " +
			"            p, " +
			"            λi:D. probe_restrict(G(i), L), " +
			"            λi:D. probe_tap(K(i), X(i), L, a)) ∧ " +
			"        probe_limit_below(U, " +
			"            K, " +
			"            p, " +
			"            λi:D. probe_tap(K(i), X(i), L, a), " +
			"            λi:D. probe_restrict(G(i), L)))",
	},
	Deps: []registry.EntryLike{ProbeRestrictDef, ProbeLimitOnDef, ProbeLimitBelowDef},
	Reading: "This is the splice of F on J with the tap at a on the remaining pieces of I, " +
		"named by what it restricts to, so that J may share an end with I. With F the tap at a " +
		"height h it is the mask of temperature h across J and of the temperature of a elsewhere.",
})}

// ProbeLimitDescentDef — the probe F on the groups X descends to the groups Y
// along the maps α, through the probe G, at the floor a: on a large set of
// indices α(i) is a homomorphism of X(i) onto the finite abelian group Y(i);
// G is a probe of the limit system on Y with the port sector I, above the tap
// at a; and F is, up to the order of the limit both ways, the pull of G along
// α at the floor a.
var ProbeLimitDescentDef = probeLimitDescentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitDescentDef",
	Key:   "prop_3531c23c8e2cc5e9",
	Const: "probe_limit_descent",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → group_ops(num)) → " +
		"(D → group_ops(num)) → " +
		"(D → num → num) → " +
		"prod(real, real) → " +
		"real → " +
		"(D → cone_probe(A)) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F G:(D → cone_probe(A)). " +
			"    probe_limit_descent(U, K, ν, p, X, Y, α, I, a, F, G) ⇔ " +
			"    {i:D | " +
			"        group_homomorphism(X(i), Y(i), α(i)) ∧ " +
			"        abelian_group_on(Y(i)) ∧ " +
			"        finite(Y(i).carrier) ∧ " +
			"        image(α(i), X(i).carrier) = Y(i).carrier} ∈ " +
			"    U ∧ " +
			"    probe_limit_on(U, K, ν, Y, λi:D. I, G) ∧ " +
			"    probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), I, depth_site(a)), G) ∧ " +
			"    probe_limit_below(U, K, p, F, λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), G(i))) ∧ " +
			"    probe_limit_below(U, K, p, λi:D. probe_pull(K(i), α(i), X(i), depth_site(a), G(i)), F)",
	},
	Reading: "For a probe between the tap at a and a tap at a height h the probe G between " +
		"the same taps is unique up to the order of the limit, and one exists exactly when F is " +
		"supplied on every value in the kernel of α tapped at the floor, in every context.",
})}
