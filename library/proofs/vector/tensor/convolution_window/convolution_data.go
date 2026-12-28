// convolution_data.go — the vocabulary of the convolution-window estimate:
// the two sectors of the inputs and their hull, the diagonal of a convolution
// coefficient and the coefficient itself, the gain of a row of powers with
// the bidegrees and the words it is summed over, the leg counts of the
// query lists, the depth sites and the sites of a block, the fresh inputs,
// the output queries and the attached list of a block; and the predicates
// that name the data the estimate is stated over: the local scale, the
// multipliers of the levels, the two sectors and their hull, the grid and
// the range of the lines, the window data of a block with its levels, an
// ultra window system, an integral valued element, and the integral power
// correction of a row.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvSectorDef — the sector of the input a among 2k inputs with the two
// sectors I₁ and I₂: the first sector for the k inputs below k, the second
// for the k inputs from k on.
var ConvSectorDef = convSectorDefThm{family.Define(registry.DefEntry{
	Name:  "ConvSectorDef",
	Key:   "prop_886c64bfdd24d806",
	Const: "conv_sector",
	Type:  "num → prod(real, real) → prod(real, real) → num → prod(real, real)",
	Equations: []string{
		"∀k:num. ∀I₁ I₂:prod(real, real). conv_sector(k, I₁, I₂) = λa:num. COND(a < k, I₁, I₂)",
	},
	Reading: "The fresh inputs of a block are placed on these sectors: input a has its " +
		"tap on conv_sector(k, I₁, I₂, a), the k inputs of each block on one sector. It is " +
		"the sector list fresh_queries and fresh_context read for the inputs of the window.",
})}

// ConvHullDef — the hull of the two sectors I₁ and I₂: the sector from the
// lower end of the first to the upper end of the second.
var ConvHullDef = convHullDefThm{family.Define(registry.DefEntry{
	Name:  "ConvHullDef",
	Key:   "prop_e1a9aa07147df2c0",
	Const: "conv_hull",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real)",
	Equations: []string{
		"∀I₁ I₂:prod(real, real). conv_hull(I₁, I₂) = (fst(I₁), snd(I₂))",
	},
	Reading: "The output queries of a block are sent on the hull: it holds the sums " +
		"of a momentum of the first cone and one of the second, which is what sector_hull " +
		"asks of a sector J between the two, and it is the sector of the 2k − 1 output taps.",
})}

// ConvDiagDef — the diagonal of the convolution coefficient m of two blocks
// of k variables: the indices i below k with i ≤ m whose partner m − i is
// below k.
var ConvDiagDef = convDiagDefThm{family.Define(registry.DefEntry{
	Name:  "ConvDiagDef",
	Key:   "prop_b83fece17af491f9",
	Const: "conv_diag",
	Type:  "num → num → set(num)",
	Equations: []string{
		"∀k m:num. conv_diag(k, m) = {i:num | i < k ∧ i ≤ m ∧ m - i < k}",
	},
	Reading: "The coefficient of degree m in the product of two " +
		"polynomials of degree below k sums over this diagonal; it is empty " +
		"from m = 2k − 1 on and holds one index at m = 0 and at m = 2k − 2.",
})}

// ConvCoeffDef — the convolution coefficient m of the word y over the ring
// R: the sum over the diagonal of m of the products of the letter i of the
// first block and the letter m − i of the second.
var ConvCoeffDef = convCoeffDefThm{family.Define(registry.DefEntry{
	Name:  "ConvCoeffDef",
	Key:   "prop_1b26babe76c85485",
	Const: "conv_coeff",
	Type:  "ring_ops(A) → num → num → (num → A) → A",
	Deps:  []registry.EntryLike{ConvDiagDef},
	Equations: []string{
		"∀R:ring_ops(A). ∀k m:num. ∀y:(num → A). " +
			"    conv_coeff(R, k, m, y) = " +
			"    module_sum(R.add, R.zero, conv_diag(k, m), λi:num. R.mul(y(i), y(k + (m - i))))",
	},
	Reading: "It is read over the ring of residues of a block, with y the " +
		"letters a word assigns to the 2k inputs, as the value of the output query " +
		"m; and over the integer polynomial ring in the 2k variables, with y the " +
		"variables, as the coefficient whose powers the row of a block expands.",
})}

// ConvGainDef — the gain of the exponents p of a row at the correction B:
// the smaller of the total degree of the first block and that of the
// second, less B.
var ConvGainDef = convGainDefThm{family.Define(registry.DefEntry{
	Name:  "ConvGainDef",
	Key:   "prop_47aebc18af96a5ab",
	Const: "conv_gain",
	Type:  "num → num → (num → num) → num",
	Equations: []string{
		"∀k B:num. ∀p:(num → num). conv_gain(k, B, p) = nat_min(Σ_{i<k} p(i), Σ_{i<k} p(k + i)) - B",
	},
	Reading: "A product of powers of the 2k inputs with the exponents p is a " +
		"polynomial in the convolution coefficients of a degree the smaller total degree " +
		"bounds; the gain is the power of the correction factor the row extracts, in " +
		"natural numbers, so it is zero where B exceeds the smaller total degree.",
})}

// ConvBigradeDef — the monomials in the 2k variables of bidegree (a, b): the
// exponent vectors supported below 2k whose first block has the total degree
// a and whose second block has the total degree b.
var ConvBigradeDef = convBigradeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvBigradeDef",
	Key:   "prop_c02bbd0d3c74c580",
	Const: "conv_bigrade",
	Type:  "num → num → num → set(num → num)",
	Equations: []string{
		"∀k a b:num. " +
			"    conv_bigrade(k, a, b) = " +
			"    {ν:num → num | ν ∈ monomials({r:num | r < 2 * k}) ∧ Σ_{i<k} ν(i) = a ∧ Σ_{i<k} ν(k + i) = b}",
	},
	Reading: "The residual of a row of exponents p after the gain is a " +
		"monomial of bidegree (left degree − gain, right degree − gain); the " +
		"set is finite, and it is the second factor of the words of a row.",
})}

// ConvWordsDef — the words of the row with the exponents p over the
// exponents q at the correction B: a weak composition of the gain of p − q
// into the 2k − 1 output degrees, paired with a monomial of the residual
// bidegree of p − q.
var ConvWordsDef = convWordsDefThm{family.Define(registry.DefEntry{
	Name:  "ConvWordsDef",
	Key:   "prop_7d3bf97ab9270f8",
	Const: "conv_words",
	Type:  "num → num → (num → num) → (num → num) → set(prod(num → num, num → num))",
	Deps:  []registry.EntryLike{ConvGainDef, ConvBigradeDef},
	Equations: []string{
		"∀k B:num. ∀p q:(num → num). " +
			"    conv_words(k, B, p, q) = " +
			"    set_cross(weak_compositions(2 * k - 1, «gain»), " +
			"        conv_bigrade(k, Σ_{i<k} (p(i) - q(i)) - «gain», Σ_{i<k} (p(k + i) - q(k + i)) - «gain»))",
	},
	Abbrev: Abbrev{
		{Name: "gain", Text: "conv_gain(k, B, λi:num. p(i) - q(i))"},
	},
	Reading: "The power correction of a row sums over these words: the composition says how " +
		"the gain is distributed over the output queries and the monomial what is left of the " +
		"inputs. The set is finite, by WeakCompositionsFinite and the finiteness of a bidegree.",
})}

// ConvLegCountDef — the number of legs of the input list of a block with k
// inputs on each sector and s + 1 lines: the 2k taps and the three legs of
// each of the 2k(s + 1) input queries.
var ConvLegCountDef = convLegCountDefThm{family.Define(registry.DefEntry{
	Name:  "ConvLegCountDef",
	Key:   "prop_b9b0605766a91eb5",
	Const: "conv_leg_count",
	Type:  "num → num → num",
	Equations: []string{
		"∀k s:num. conv_leg_count(k, s) = 2 * k + 3 * (2 * k * (s + 1))",
	},
	Reading: "It is the leg at which the first output query of the attached list begins: the legs " +
		"of fresh_queries at 2k inputs and s + 1 lines, which conv_leg addresses one query at a time.",
})}

// ConvOutputCountDef — the number of output queries of a block with k
// inputs on each sector and s active lines: one query of each of the 2k − 1
// convolution coefficients on each line.
var ConvOutputCountDef = convOutputCountDefThm{family.Define(registry.DefEntry{
	Name:  "ConvOutputCountDef",
	Key:   "prop_bc73964776d4e10b",
	Const: "conv_output_count",
	Type:  "num → num → num",
	Equations: []string{
		"∀k s:num. conv_output_count(k, s) = (2 * k - 1) * s",
	},
	Reading: "The output query r reads the coefficient div(r, s) on the line " +
		"rem(r, s); it is the count the first attachment of conv_attached makes.",
})}

// ConvQueryCountDef — the number of input queries of a block with k inputs
// on each sector and s + 1 lines: one query of each input on each line.
var ConvQueryCountDef = convQueryCountDefThm{family.Define(registry.DefEntry{
	Name:  "ConvQueryCountDef",
	Key:   "prop_2ff9ce88133a0e63",
	Const: "conv_query_count",
	Type:  "num → num → num",
	Equations: []string{
		"∀k s:num. conv_query_count(k, s) = 2 * k * (s + 1)",
	},
	Reading: "The input query q is the query of the input div(q, s + 1) on the line " +
		"rem(q, s + 1); the s + 1 lines are the s active lines and the guard line above them.",
})}

// ConvLegDef — the first leg of the query of the input i on the line j in
// the input list of a block with k inputs on each sector and s + 1 lines:
// after the 2k taps, three legs for each query of the inputs before i and
// of the lines before j.
var ConvLegDef = convLegDefThm{family.Define(registry.DefEntry{
	Name:  "ConvLegDef",
	Key:   "prop_c8568285781cde6e",
	Const: "conv_leg",
	Type:  "num → num → num → num → num",
	Equations: []string{
		"∀k s i j:num. conv_leg(k, s, i, j) = 2 * k + 3 * (i * (s + 1) + j)",
	},
	Reading: "The query's tap is at this leg, its power index at the depth of the " +
		"line at the next and its coefficient index at the origin at the one after; the " +
		"labels of a word at these legs are what the stages of the restriction read.",
})}

// ConvDepthDef — the depth site of the line j at the spacing g: the point
// of the vertical axis at the height (j + 1) · g.
var ConvDepthDef = convDepthDefThm{family.Define(registry.DefEntry{
	Name:  "ConvDepthDef",
	Key:   "prop_395100bff3061287",
	Const: "conv_depth",
	Type:  "real → num → num → real",
	Equations: []string{
		"∀g:real. ∀j:num. conv_depth(g, j) = depth_site(&(j + 1) * g)",
	},
	Reading: "The lines of a block are equally spaced below the origin, " +
		"the line j at the depth (j + 1) · g; the input queries of the line j " +
		"and the output queries read on it have their far leg at this site.",
})}

// ConvSitesDef — the sites of a block with k inputs on each of the sectors
// I₁ and I₂, s + 1 lines at the spacing g and the rear radius r: the origin,
// the depth sites of the s + 1 lines, and the rear points at the radius r of
// the sector of each of the 2k inputs.
var ConvSitesDef = convSitesDefThm{family.Define(registry.DefEntry{
	Name:  "ConvSitesDef",
	Key:   "prop_741c9cc419cd7b72",
	Const: "conv_sites",
	Type:  "num → num → real → real → prod(real, real) → prod(real, real) → set(num → real)",
	Deps:  []registry.EntryLike{ConvDepthDef, ConvSectorDef},
	Equations: []string{
		"∀k s:num. ∀g r:real. ∀I₁ I₂:prod(real, real). " +
			"    conv_sites(k, s, g, r, I₁, I₂) = " +
			"    {depth_site(&0)} ∪ " +
			"    {conv_depth(g, j) | j:num | j < s + 1} ∪ " +
			"    {v:num → real | ∃u:num. u < 2 * k ∧ v ∈ sector_rear_points(conv_sector(k, I₁, I₂, u), r)}",
	},
	Reading: "It is the finite set of sites the tensors of the stages of a block are formed on: " +
		"every leg of the attached list sits at the origin or at a depth site, and the rear points carry " +
		"the labels the restriction to a sector reads. The active sites conv_active(s, g) lie in it.",
})}

// ConvActiveDef — the active sites of a block with s lines at the spacing
// g: the depth sites of the lines below s.
var ConvActiveDef = convActiveDefThm{family.Define(registry.DefEntry{
	Name:  "ConvActiveDef",
	Key:   "prop_bf7186f9a652f92d",
	Const: "conv_active",
	Type:  "num → real → set(num → real)",
	Deps:  []registry.EntryLike{ConvDepthDef},
	Equations: []string{
		"∀s:num. ∀g:real. conv_active(s, g) = {conv_depth(g, j) | j:num | j < s}",
	},
	Reading: "The output queries are read on the active lines and the guard " +
		"line s carries input queries only; the restriction proceeds one active " +
		"site at a time, and the index of a site is the line whose depth it is.",
})}

// ConvInputsDef — the input list of the block z of the window system S
// with the input multipliers U, k inputs on each of the sectors I₁ and I₂,
// s + 1 lines at the spacing g: the fresh queries over the field and the
// group of the block, with its lifts and modulus, of the 2k inputs on the
// s + 1 lines, the query of the line j with the multiplier U(j, z) to the
// depth (j + 1) · g.
var ConvInputsDef = convInputsDefThm{family.Define(registry.DefEntry{
	Name:  "ConvInputsDef",
	Key:   "prop_593558c0af89ec6b",
	Const: "conv_inputs",
	Type: "window_system(D) → " +
		"D → " +
		"(num → D → rational_function(complex)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"num → " +
		"num → " +
		"real → " +
		"cone_context(rational_function(complex))",
	Deps: []registry.EntryLike{FreshQueriesDef, ConvSectorDef},
	Equations: []string{
		"∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"    conv_inputs(S, z, U, I₁, I₂, k, s, g) = " +
			"    fresh_queries(window_field(S, z), " +
			"        window_group(S, z), " +
			"        conv_sector(k, I₁, I₂), " +
			"        S.lift(z), " +
			"        λx:num. λj:num. U(j, z), " +
			"        S.modulus(z), " +
			"        λj:num. &(j + 1) * g, " +
			"        2 * k, " +
			"        s + 1)",
	},
	Reading: "Every input is sent with the same multiplier on a line: U(j, z) is the scalar of " +
		"the block whose valuation is the score of the line j. The list has the 2k input variables " +
		"and conv_leg_count(k, s) legs, and it is the context the output queries are attached to.",
})}

// ConvQueryDef — the output query r of the block z of the window system S
// with the output multipliers W, the sectors I₁ and I₂, s active lines at
// the spacing g: the window query on the hull of the two sectors with the
// multiplier W of the line rem(r, s), from the origin to the depth of that
// line.
var ConvQueryDef = convQueryDefThm{family.Define(registry.DefEntry{
	Name:  "ConvQueryDef",
	Key:   "prop_d9db9d17bd3d7521",
	Const: "conv_query",
	Type: "window_system(D) → " +
		"D → " +
		"(num → D → rational_function(complex)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"num → " +
		"real → " +
		"num → " +
		"cone_probe(rational_function(complex))",
	Deps: []registry.EntryLike{ConvHullDef, ConvDepthDef},
	Equations: []string{
		"∀S:window_system(D). " +
			"∀z:D. " +
			"∀W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀r:num. " +
			"    conv_query(S, z, W, I₁, I₂, s, g, r) = " +
			"    window_query(S, conv_hull(I₁, I₂), W(rem(r, s)), depth_site(&0), conv_depth(g, rem(r, s)), z)",
	},
	Reading: "The query r reads the convolution coefficient div(r, s) on the " +
		"line rem(r, s): the queries of one coefficient on the s lines stand in a row. " +
		"Its value is conv_coeff of the ring of the block at the letters of the word.",
})}

// ConvAttachedDef — the attached list of the block z of the window system
// S with the input multipliers U and the output multipliers W, k inputs on
// each of the sectors I₁ and I₂, s active lines at the spacing g: the input
// list with the (2k − 1) · s output queries attached, reading the
// convolution coefficients of the word, and then the 2k · s power queries
// of the ratio W/U of each line on the sector of each input, reading zero.
var ConvAttachedDef = convAttachedDefThm{family.Define(registry.DefEntry{
	Name:  "ConvAttachedDef",
	Key:   "prop_3ad8bbe5b80a824c",
	Const: "conv_attached",
	Type: "window_system(D) → " +
		"D → " +
		"(num → D → rational_function(complex)) → " +
		"(num → D → rational_function(complex)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"num → " +
		"num → " +
		"real → " +
		"cone_context(rational_function(complex))",
	Deps: []registry.EntryLike{ConvInputsDef, ConvQueryDef, ConvCoeffDef, ConvOutputCountDef},
	Equations: []string{
		"∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real. " +
			"    conv_attached(S, z, U, W, I₁, I₂, k, s, g) = " +
			"    probe_list_attach(window_field(S, z), " +
			"        probe_list_attach(window_field(S, z), " +
			"            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"            λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), " +
			"            λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), " +
			"            conv_output_count(k, s)), " +
			"        λr:num. " +
			"            power_query(window_field(S, z), " +
			"                window_group(S, z), " +
			"                COND(div(r, s) < k, I₁, I₂), " +
			"                λx:num. window_field(S, z).zero, " +
			"                window_field(S, z).mul(W(rem(r, s), z), " +
			"                    window_field(S, z).inv(U(rem(r, s), z))), " +
			"                S.modulus(z), " +
			"                depth_site(&0), " +
			"                depth_site(&(rem(r, s) + 1) * g)), " +
			"        λr:num. λy:(num → num). S.ring(z).zero, " +
			"        2 * k * s)",
	},
	Reading: "The output queries are read at the old part of the assignment, the " +
		"letters of the 2k inputs; the power queries of the ratios have zero lifts and no " +
		"reading, and they supply the powers of W/U the correction of the output rows at each " +
		"line needs. The stages of the restriction run over this list truncated at a level.",
})}

// ConvRatioDef — the correction ratio of the block z of the window system
// S with the input multipliers U, the output multipliers W and the line
// index ι: at the site v it is the output multiplier of the line ι(v)
// divided by the square of the input multiplier of that line.
var ConvRatioDef = convRatioDefThm{family.Define(registry.DefEntry{
	Name:  "ConvRatioDef",
	Key:   "prop_c2a36b602e223f8d",
	Const: "conv_ratio",
	Type: "window_system(D) → " +
		"D → " +
		"(num → D → rational_function(complex)) → " +
		"(num → D → rational_function(complex)) → " +
		"((num → real) → num) → " +
		"(num → real) → " +
		"rational_function(complex)",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀ι:((num → real) → num). " +
			"    conv_ratio(S, z, U, W, ι) = " +
			"    λv:(num → real). " +
			"        window_field(S, z).mul( " +
			"            window_field(S, z).mul(W(ι(v), z), window_field(S, z).inv(U(ι(v), z))), " +
			"            window_field(S, z).inv(U(ι(v), z)))",
	},
	Reading: "It is the γ of the stages of the restriction, read at the active sites, " +
		"where ι is the index of the line: a row of exponents on the line ι(v) extracts the " +
		"power conv_gain of this ratio, an integral valued element of the field of the block, " +
		"and the power queries of conv_attached supply the powers of W/U it is built from.",
})}

// LocalScaleDef — S is the local limit system of the geometric price H at
// the prime p with the scale κ / b, at a scale index b at least N: b is
// positive and at least N, κ is positive, and S is a local limit system at
// the scale κ / b.
var LocalScaleDef = localScaleDefThm{family.Define(registry.DefEntry{
	Name:  "LocalScaleDef",
	Key:   "prop_23031061316eadd6",
	Const: "local_scale",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"num → " +
		"real → " +
		"num → " +
		"num → " +
		"window_system(D) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀κ:real. ∀b N:num. ∀S:window_system(D). " +
			"    local_scale(H, p, κ, b, N, S) ⇔ 0 < b ∧ N ≤ b ∧ &0 < κ ∧ local_limit_system(H, p, κ / &b, S)",
	},
	Reading: "The window estimate is read along a sequence of scales κ / " +
		"b, and its profiles are stated at one scale index b beyond a threshold " +
		"N the error fixes; the system S is the local system at that scale.",
})}

// ConvScoresDef — the scores of the input lines of a block at the spacing
// g, the step ρ and the first index m: the line j has the score
// (j + 1)(2m + j) · g · ρ / 2.
var ConvScoresDef = convScoresDefThm{family.Define(registry.DefEntry{
	Name:  "ConvScoresDef",
	Key:   "prop_af51dab78f67641b",
	Const: "conv_scores",
	Type:  "real → real → num → num → real",
	Equations: []string{
		"∀g ρ:real. ∀m:num. conv_scores(g, ρ, m) = λj:num. &(j + 1) * &(2 * m + j) * g * ρ / &2",
	},
	Reading: "It is the σ of the multipliers of the levels: the input multiplier of the line j has " +
		"the valuation σ(j) / (2b) and the output multiplier σ(j) − h · (m + j) · ρ over b. The score " +
		"grows quadratically in j, so the envelope of the lines is the ramp the profiles compare with.",
})}

// WindowLevelsDef — U and W are the multipliers of the levels of the window
// system S with the scores σ at the scale index b, the height h, the first
// index m, the step ρ and s active lines: on the line j of the s + 1 lines
// U(j) is a multiplier of the system of valuation σ(j) / (2b), and on each
// active line j W(j) is one of valuation (σ(j) − h · (m + j) · ρ) / b.
var WindowLevelsDef = windowLevelsDefThm{family.Define(registry.DefEntry{
	Name:  "WindowLevelsDef",
	Key:   "prop_76d5dd97ab1999a2",
	Const: "window_levels",
	Type: "window_system(D) → " +
		"(num → D → rational_function(complex)) → " +
		"(num → D → rational_function(complex)) → " +
		"(num → real) → " +
		"num → " +
		"real → " +
		"num → " +
		"real → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀σ:(num → real). " +
			"∀b:num. " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀s:num. " +
			"    window_levels(S, U, W, σ, b, h, m, ρ, s) ⇔ " +
			"    (∀j:num. j < s + 1 ⇒ window_multiplier(S, U(j), σ(j) / (&2 * &b))) ∧ " +
			"    (∀j:num. j < s ⇒ window_multiplier(S, W(j), (σ(j) - h * (&(m + j) * ρ)) / &b))",
	},
	Reading: "The scores are conv_scores(g, ρ, m) wherever the estimate is stated. A multiplier " +
		"is a sequence of scalars, one at each index, nonzero and of the prescribed valuation on a " +
		"large set of indices; at such an index the levels of the block are block_levels.",
})}

// TwoSectorsDef — I₁ and I₂ are two sectors for a convolution window: the
// first is nondegenerate, the second lies above it, and the two have the
// same width.
var TwoSectorsDef = twoSectorsDefThm{family.Define(registry.DefEntry{
	Name:  "TwoSectorsDef",
	Key:   "prop_f8cd41cf7c08611e",
	Const: "two_sectors",
	Type:  "prod(real, real) → prod(real, real) → bool",
	Equations: []string{
		"∀I₁ I₂:prod(real, real). " +
			"    two_sectors(I₁, I₂) ⇔ " +
			"    fst(I₁) < snd(I₁) ∧ snd(I₁) < fst(I₂) ∧ snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂)",
	},
	Reading: "The k inputs of the first block are placed on I₁ and those " +
		"of the second on I₂; the equal widths give the two blocks the same " +
		"capacity, and the gap between the sectors keeps the input cones apart.",
})}

// HullSectorDef — J is a hull sector of the two sectors I₁ and I₂: it lies
// within the hull of the two, and the sum of a momentum of the cone of I₁
// and a momentum of the cone of I₂ of the same radius lies in the cone of J.
var HullSectorDef = hullSectorDefThm{family.Define(registry.DefEntry{
	Name:  "HullSectorDef",
	Key:   "prop_7903928c41e4941c",
	Const: "hull_sector",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real) → bool",
	Deps:  []registry.EntryLike{ConvHullDef},
	Equations: []string{
		"∀I₁ I₂ J:prod(real, real). " +
			"    hull_sector(I₁, I₂, J) ⇔ " +
			"    sector_within(J, conv_hull(I₁, I₂)) ∧ " +
			"    (∀ξ ζ:(num → real). " +
			"        ξ ∈ momentum_cone(I₁) ∧ ζ ∈ momentum_cone(I₂) ∧ ξ(1) = ζ(1) ⇒ " +
			"        (λi:num. ξ(i) + ζ(i)) ∈ momentum_cone(J))",
	},
	Reading: "The output of a product of two inputs has the sum of " +
		"their momenta, so the outputs read on the hull have their momenta in " +
		"the cone of J, and the window rectangle over J bounds their profile.",
})}

// ConvGridDef — the grid of a convolution window at the height h, the
// spacing g, the step ρ, the first index m and s active lines: the spacing
// exceeds twice the height, the step is positive, and there are a first
// index and an active line.
var ConvGridDef = convGridDefThm{family.Define(registry.DefEntry{
	Name:  "ConvGridDef",
	Key:   "prop_beee3da403221633",
	Const: "conv_grid",
	Type:  "real → real → real → num → num → bool",
	Equations: []string{
		"∀h g ρ:real. ∀m s:num. conv_grid(h, g, ρ, m, s) ⇔ &2 * h < g ∧ &0 < ρ ∧ 0 < m ∧ 0 < s",
	},
	Reading: "The lines of a block are the depths (j + 1) · g and the radii " +
		"of the rectangle the multiples (m + j) · ρ; the spacing above twice the " +
		"height separates the input and the output valuations of one line.",
})}

// ConvRangeDef — the lines of the grid with the first index m, s active
// lines, the step ρ, the height h and the spacing g run through the range
// from l to u with the mesh d: the step is below the mesh, the first line
// clears the inner radius l by a step, the last line clears the outer
// radius u by a step, and the jumps of the lines absorb the radial error.
var ConvRangeDef = convRangeDefThm{family.Define(registry.DefEntry{
	Name:  "ConvRangeDef",
	Key:   "prop_90eea42a2b102c2",
	Const: "conv_range",
	Type:  "real → real → real → num → num → real → real → real → bool",
	Equations: []string{
		"∀l u d:real. ∀m s:num. ∀ρ h g:real. " +
			"    conv_range(l, u, d, m, s, ρ, h, g) ⇔ " +
			"    ρ < d ∧ l + ρ ≤ &(m + 0) * ρ ∧ &(m + s) * ρ + ρ ≤ u ∧ &2 * h * u ≤ g * ρ",
	},
	Reading: "The radii of the s + 1 lines are (m + j) · ρ for j ≤ s, and the range " +
		"places them, with a margin of one step, between the inner and the outer radius " +
		"of the profiles; the positivity of h, l and u − l is stated beside it, not in it.",
})}

// WindowBlockOnDef — the block z of the window system S carries the window
// data: the field, valuation and price of the block form a tensor
// functional, the ring of the block is a window ring, its group is a finite
// abelian group, and the lifts of the block with its modulus lift the
// letters of the group to the field at the valuation.
var WindowBlockOnDef = windowBlockOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowBlockOnDef",
	Key:   "prop_84de15f099fcf6e8",
	Const: "window_block_on",
	Type:  "window_system(D) → D → bool",
	Equations: []string{
		"∀S:window_system(D). ∀z:D. " +
			"    window_block_on(S, z) ⇔ " +
			"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ " +
			"    window_ring_on(S, z) ∧ " +
			"    finite(window_group(S, z).carrier) ∧ " +
			"    abelian_group_on(window_group(S, z)) ∧ " +
			"    power_lift_on(window_field(S, z), " +
			"        window_valuation(S, z), " +
			"        window_group(S, z), " +
			"        S.modulus(z), " +
			"        S.lift(z))",
	},
	Reading: "The stages of the restriction of one block are stated at an index z of a " +
		"local limit system where these hold, which is a large set of indices; the queries " +
		"of the block are probes over its field and group and the restriction reads its lifts.",
})}

// BlockLevelsDef — the levels of the block z of the window system S with
// the input multipliers U and the output multipliers W, k inputs on each
// sector, s active lines, the first index m, the spacing g, the step ρ, the
// height h and the scale index b: on each of the s + 1 lines U(j, z) is a
// nonzero scalar of negative valuation, its valuation is minus the score of
// the line over 2b, and on each active line W(j, z) is a nonzero scalar
// whose valuation is minus the score less h · (m + j) · ρ, over b.
var BlockLevelsDef = blockLevelsDefThm{family.Define(registry.DefEntry{
	Name:  "BlockLevelsDef",
	Key:   "prop_395fa70ff323416d",
	Const: "block_levels",
	Type: "window_system(D) → " +
		"D → " +
		"(num → D → rational_function(complex)) → " +
		"(num → D → rational_function(complex)) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀k s m:num. " +
			"∀g ρ h:real. " +
			"∀b:num. " +
			"    block_levels(S, z, U, W, k, s, m, g, ρ, h, b) ⇔ " +
			"    (∀x j:num. " +
			"        x < 2 * k ∧ j < s + 1 ⇒ " +
			"        U(j, z) ∈ window_field(S, z).carrier ∧ " +
			"        U(j, z) ≠ window_field(S, z).zero ∧ " +
			"        window_valuation(S, z)(U(j, z)) < &0) ∧ " +
			"    (∀j:num. " +
			"        j < s + 1 ⇒ " +
			"        window_valuation(S, z)(U(j, z)) = " +
			"        -(&(j + 1) * &(2 * m + j) * g * ρ / &2 / (&2 * &b))) ∧ " +
			"    (∀j:num. " +
			"        j < s ⇒ " +
			"        W(j, z) ∈ window_field(S, z).carrier ∧ " +
			"        W(j, z) ≠ window_field(S, z).zero ∧ " +
			"        window_valuation(S, z)(W(j, z)) = " +
			"        -((&(j + 1) * &(2 * m + j) * g * ρ / &2 - h * (&(m + j) * ρ)) / &b))",
	},
	Reading: "It is what window_levels at the scores conv_scores(g, ρ, m) gives at an index " +
		"z of the large set where every multiplier has its valuation: the first clause is stated " +
		"for each of the 2k inputs, as the input queries read it, and does not depend on the input.",
})}

// UltraWindowDef — S is an ultra window system: its filter is an
// ultrafilter and, with its fields, valuations and prices, a probe limit
// system.
var UltraWindowDef = ultraWindowDefThm{family.Define(registry.DefEntry{
	Name:  "UltraWindowDef",
	Key:   "prop_b879e04a2028f1c0",
	Const: "ultra_window",
	Type:  "window_system(D) → bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"    ultra_window(S) ⇔ " +
			"    ultra_on(S.filter) ∧ " +
			"    probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
	},
	Reading: "The profiles and the supplies of the convolution window are limits " +
		"along the filter of S: a probe limit system has a sequence tending to infinity " +
		"along the ultrafilter and a tensor functional at a large set of indices.",
})}

// IntegralValuedDef — γ is an integral valued element of the field K with
// the ultrametric log-absolute value ν: ν is an ultrametric log-absolute
// value on K, and γ is a nonzero element of K of nonnegative ν.
var IntegralValuedDef = integralValuedDefThm{family.Define(registry.DefEntry{
	Name:  "IntegralValuedDef",
	Key:   "prop_54fbaf0b3b28955a",
	Const: "integral_valued",
	Type:  "field_ops(A) → (A → real) → A → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀γ:A. " +
			"    integral_valued(K, ν, γ) ⇔ ultrametric_log_abs(K, ν) ∧ γ ∈ K.carrier ∧ γ ≠ K.zero ∧ &0 ≤ ν(γ)",
	},
	Reading: "ν is the negative of a valuation, so γ has valuation at most " +
		"zero: it is the correction factor of a row, the ratio W/U of an active line, " +
		"whose powers the row's gain extracts without leaving the integral elements.",
})}

// PowerCorrectionDef — B is a power correction for rows of k inputs on each
// of two blocks: for every field K of rational functions with an
// ultrametric log-absolute value ν, every integral valued γ and every pair
// of exponents p ≥ q supported on the 2k inputs, there is a table M on the
// words of the row, integral at every word, such that γ to the gain of p
// times the column of the power query entries at (p, q) is the sum over the
// words of M times the monomials of the word at the scaled coefficients and
// inputs times the column of the entries of u · γ at (q, q).
var PowerCorrectionDef = powerCorrectionDefThm{family.Define(registry.DefEntry{
	Name:  "PowerCorrectionDef",
	Key:   "prop_6e580847a6072200",
	Const: "power_correction",
	Type:  "num → num → bool",
	Deps:  []registry.EntryLike{IntegralValuedDef, ConvWordsDef, ConvGainDef},
	Equations: []string{
		"∀k B:num. " +
			"    power_correction(k, B) ⇔ " +
			"    ∀K:field_ops(rational_function(complex)). " +
			"    ∀ν:(rational_function(complex) → real). " +
			"    ∀γ:rational_function(complex). " +
			"    ∀p q:(num → num). " +
			"        integral_valued(K, ν, γ) ∧ " +
			"        fun_support(0, λi:num. p(i) - q(i)) ⊆ {r:num | r < 2 * k} ∧ " +
			"        (∀i:num. i < 2 * k ⇒ q(i) ≤ p(i)) ⇒ " +
			"        ∃M:(prod(num → num, num → num) → rational_function(complex)). " +
			"            (∀word:prod(num → num, num → num). " +
			"                word ∈ conv_words(k, B, p, q) ⇒ " +
			"                M(word) ∈ K.carrier ∧ (M(word) = K.zero ∨ ν(M(word)) ≤ &0)) ∧ " +
			"            (∀u η:rational_function(complex). ∀c w:(num → rational_function(complex)). " +
			"                u ∈ K.carrier ∧ " +
			"                η ∈ K.carrier ∧ " +
			"                (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ " +
			"                (∀j:num. " +
			"                    j < 2 * k - 1 ⇒ " +
			"                    w(j) = " +
			"                    module_sum(K.add, " +
			"                        K.zero, " +
			"                        {i₀:num | i₀ < k ∧ i₀ ≤ j ∧ j - i₀ < k}, " +
			"                        λi:num. u * c(i) * (u * c(k + (j - i)))) * " +
			"                    γ) ⇒ " +
			"                monoid_pow(K.mul, K.one, γ, conv_gain(k, B, p)) * " +
			"                module_sum(K.mul, " +
			"                    K.one, " +
			"                    {r:num | r < 2 * k}, " +
			"                    λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))) = " +
			"                module_sum(K.add, " +
			"                    K.zero, " +
			"                    conv_words(k, B, p, q), " +
			"                    λz:prod(num → num, num → num). " +
			"                        M(z) * " +
			"                        (monomial_eval(field_ring(K), w, fst(z)) * " +
			"                            monomial_eval(field_ring(K), λi:num. u * c(i), snd(z)) * " +
			"                            module_sum(K.mul, " +
			"                                K.one, " +
			"                                {r:num | r < 2 * k}, " +
			"                                λi:num. power_query_entry(K, u * γ, η, K.zero, q(i), q(i))))))",
	},
	Reading: "It is the conclusion of ExtractionRow at its chosen B, read at the " +
		"field of rational functions over the complex numbers: the stages of the " +
		"restriction of a block assume it for the k of the block and the B the row fixes. " +
		"The exponents w are the convolution coefficients of the scaled inputs u · c " +
		"times γ, and the table M depends on the row (p, q) and on nothing of the block.",
})}
