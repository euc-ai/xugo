package double_window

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

// DoubleWindowData — the record `double_window`: `double_window_of(K, E, b,
// c, x)` is the double window of the base field K in the host field E, of
// width b, at the Frobenius class c, an element of the group of K, and at
// the offset x, the height of the far band. Under a binder 𝒲 of the type the
// parts are `𝒲.base`, `𝒲.host`, `𝒲.width`, `𝒲.frobenius` and `𝒲.offset`.
var DoubleWindowData = family.DefineData(registry.DataEntry{
	Name: "DoubleWindow",
	Type: "double_window",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "double_window_of",
			Args: []string{
				"field_ops(complex)",
				"field_ops(complex)",
				"real",
				"permutation(complex)",
				"real",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "DoubleWindowBaseDef", Const: "double_window_base", Field: "base"},
		{Name: "DoubleWindowHostDef", Const: "double_window_host", Field: "host"},
		{Name: "DoubleWindowWidthDef", Const: "double_window_width", Field: "width"},
		{Name: "DoubleWindowFrobeniusDef", Const: "double_window_frobenius", Field: "frobenius"},
		{Name: "DoubleWindowOffsetDef", Const: "double_window_offset", Field: "offset"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "DoubleWindowInduction",
		Recursion:      "DoubleWindowRecursion",
		Injective:      "DoubleWindowOfInjective",
		Extensionality: "DoubleWindowEq",
	},
	Deps: recordRows,
})

var WindowKernelDef = windowKernelDefThm{family.Define(registry.DefEntry{
	Name:  "WindowKernelDef",
	Key:   "prop_47f3894b767ce2fb",
	Deps:  []registry.EntryLike{},
	Const: "window_kernel",
	Type:  "real → real → real",
	Equations: []string{
		"∀b v:real. window_kernel(b, v) = exp(-(|v| / &2)) * (&1 - exp(-max(b - |v|, &0)))",
	},
	Reading: "The correlation at shift v of the band of logarithmic width b, weighted by " +
		"the inverse square root of the frequency, with itself. It is zero for every v when b ≤ 0.",
})}

var FrobPowerWeightDef = frobPowerWeightDefThm{family.Define(registry.DefEntry{
	Name:  "FrobPowerWeightDef",
	Key:   "prop_edaac5d608036dce",
	Deps:  []registry.EntryLike{},
	Const: "frob_power_weight",
	Type:  "field_ops(complex) → permutation(complex) → num → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀c:permutation(complex). ∀p j:num. " +
			"    frob_power_weight(K, c, p, j) = " +
			"    Σ_{d∈{d:permutation(complex) | d ∈ nf_group(K).carrier ∧ permutation_pow(d, j) = c}} nf_frob_weight(K, d, p)",
	},
	Reading: "The probability that the j-th power of an element drawn " +
		"uniformly from the Frobenius class of p in the group of K equals c. It " +
		"is zero where p is not a prime unramified in K, as nf_frob_weight is.",
})}

var WindowTermDef = windowTermDefThm{family.Define(registry.DefEntry{
	Name: "WindowTermDef",
	Key:  "prop_c6a3600793d0d7d4",
	Deps: []registry.EntryLike{
		WindowKernelDef,
		FrobPowerWeightDef,
	},
	Const: "window_term",
	Type:  "field_ops(complex) → real → permutation(complex) → real → num → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀c:permutation(complex). ∀x:real. ∀p j:num. " +
			"    window_term(K, b, c, x, p, j) = " +
			"    log(&p) / " +
			"    real_sqrt(&p ^ j) * " +
			"    frob_power_weight(K, c, p, j) * " +
			"    window_kernel(b, x - &j * log(&p))",
	},
})}

var WindowPrimeSumDef = windowPrimeSumDefThm{family.Define(registry.DefEntry{
	Name: "WindowPrimeSumDef",
	Key:  "prop_66c4243944b55090",
	Deps: []registry.EntryLike{
		WindowTermDef,
	},
	Const: "window_prime_sum",
	Type:  "field_ops(complex) → real → num → permutation(complex) → real → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. " +
			"    window_prime_sum(K, b, k, c, x) = " +
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q)}} window_term(K, b, c, x, fst(q), snd(q))",
	},
	Reading: "The weighted sum over the powers p^j, j ≥ 1, of the primes " +
		"p above the truncation k. For every x only finitely many terms are " +
		"nonzero, so the sum over the infinite index set is that finite sum.",
})}

var WindowCoeffDef = windowCoeffDefThm{family.Define(registry.DefEntry{
	Name: "WindowCoeffDef",
	Key:  "prop_c97d26efc842b513",
	Deps: []registry.EntryLike{
		FrobPowerWeightDef,
	},
	Const: "window_coeff",
	Type:  "field_ops(complex) → num → permutation(complex) → num → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀k:num. ∀c:permutation(complex). ∀n:num. " +
			"    window_coeff(K, k, c, n) = " +
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ fst(q) ^ snd(q) = n}} frob_power_weight(K, c, fst(q), snd(q)) * " +
			"    log(&fst(q))",
	},
	Reading: "The Dirichlet coefficient of the prime sum at n. The index set holds the " +
		"one way of writing n as a power p^j of a prime above k, and is empty for every other n.",
})}

var WindowErrorDef = windowErrorDefThm{family.Define(registry.DefEntry{
	Name: "WindowErrorDef",
	Key:  "prop_4a29622b504fe73c",
	Deps: []registry.EntryLike{
		WindowPrimeSumDef,
	},
	Const: "window_error",
	Type:  "field_ops(complex) → real → num → permutation(complex) → real → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. " +
			"    window_error(K, b, k, c, x) = " +
			"    window_prime_sum(K, b, k, c, x) - " +
			"    b * (&1 - exp(-b)) / &nf_degree(K) * (exp(x / &2) + &2 + exp(-(x / &2)))",
	},
})}

var WindowCenteredSumDef = windowCenteredSumDefThm{family.Define(registry.DefEntry{
	Name: "WindowCenteredSumDef",
	Key:  "prop_119538371e7d3255",
	Deps: []registry.EntryLike{
		WindowPrimeSumDef,
	},
	Const: "window_centered_sum",
	Type:  "field_ops(complex) → real → num → permutation(complex) → real → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. " +
			"    window_centered_sum(K, b, k, c, x) = " +
			"    window_prime_sum(K, b, k, c, x) - b * (&1 - exp(-b)) / &nf_degree(K) * exp(x / &2)",
	},
})}

var WindowErrorBoundDef = windowErrorBoundDefThm{family.Define(registry.DefEntry{
	Name: "WindowErrorBoundDef",
	Key:  "prop_d7c42bdfbc6ff405",
	Deps: []registry.EntryLike{
		WindowErrorDef,
	},
	Const: "window_error_bound",
	Type:  "field_ops(complex) → real → num → real → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀C:real. " +
			"    window_error_bound(K, b, k, C) ⇔ " +
			"    ∀c:permutation(complex). ∀x:real. " +
			"        c ∈ nf_group(K).carrier ∧ b < x ⇒ window_error(K, b, k, c, x) ≤ C",
	},
	Reading: "C bounds the double-window error from above at every element of the group " +
		"of K and every height above the width b. It asks nothing of K, b or k themselves.",
})}

var WindowTreeDepthDef = windowTreeDepthDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTreeDepthDef",
	Key:   "prop_86c710d29c97a20b",
	Deps:  []registry.EntryLike{},
	Const: "window_tree_depth",
	Type:  "real → num",
	Equations: []string{
		"∀x:real. " +
			"    window_tree_depth(x) = εn:num. exp(x / &2) ≤ &2 ^ n ∧ (∀m:num. exp(x / &2) ≤ &2 ^ m ⇒ n ≤ m)",
	},
})}

var WindowFarLeavesDef = windowFarLeavesDefThm{family.Define(registry.DefEntry{
	Name: "WindowFarLeavesDef",
	Key:  "prop_1a3b80ade2ef345d",
	Deps: []registry.EntryLike{
		WindowTreeDepthDef,
	},
	Const: "window_far_leaves",
	Type:  "real → num",
	Equations: []string{
		"∀x:real. window_far_leaves(x) = 2 ^ window_tree_depth(x)",
	},
})}

var WindowRoundingDef = windowRoundingDefThm{family.Define(registry.DefEntry{
	Name: "WindowRoundingDef",
	Key:  "prop_c5a885074da21242",
	Deps: []registry.EntryLike{
		WindowFarLeavesDef,
	},
	Const: "window_rounding",
	Type:  "real → real",
	Equations: []string{
		"∀x:real. window_rounding(x) = &window_far_leaves(x) / exp(x / &2)",
	},
})}

var WindowLeafShareDef = windowLeafShareDefThm{family.Define(registry.DefEntry{
	Name: "WindowLeafShareDef",
	Key:  "prop_93630f84616ab41",
	Deps: []registry.EntryLike{
		WindowFarLeavesDef,
	},
	Const: "window_leaf_share",
	Type:  "real → num → real",
	Equations: []string{
		"∀x:real. ∀l:num. " +
			"    window_leaf_share(x, l) = " +
			"    COND(l = 0, &1 / &2, COND(l ≤ window_far_leaves(x), &1 / (&2 * &window_far_leaves(x)), &0))",
	},
})}

var WindowBandDef = windowBandDefThm{family.Define(registry.DefEntry{
	Name:  "WindowBandDef",
	Key:   "prop_65a1b4da708e9514",
	Deps:  []registry.EntryLike{},
	Const: "window_band",
	Type: "field_ops(complex) → " +
		"real → " +
		"permutation(complex) → " +
		"real → " +
		"permutation(complex) → " +
		"real → " +
		"real",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀b:real. " +
			"∀c:permutation(complex). " +
			"∀x:real. " +
			"∀g:permutation(complex). " +
			"∀u:real. " +
			"    window_band(K, b, c, x, g, u) = " +
			"    COND(permutation_restrict(K.carrier, g) = c ∧ exp(x) ≤ u ∧ u < exp(x + b), &1, &0)",
	},
	Reading: "The indicator of the band of c at height x: the labels g " +
		"whose restriction to K is c, at the frequencies u with exp(x) ≤ u < " +
		"exp(x + b). The near band is the one of the identity at height 0.",
})}

var WindowMarkDef = windowMarkDefThm{family.Define(registry.DefEntry{
	Name: "WindowMarkDef",
	Key:  "prop_b0c046a4079c6093",
	Deps: []registry.EntryLike{
		WindowFarLeavesDef,
		WindowBandDef,
		DoubleWindowData.Fields[0],
		DoubleWindowData.Fields[2],
		DoubleWindowData.Fields[3],
		DoubleWindowData.Fields[4],
	},
	Const: "window_mark",
	Type:  "double_window → num → num → permutation(complex) → real → real",
	Equations: []string{
		"∀𝒲:double_window. ∀i l:num. ∀g:permutation(complex). ∀u:real. " +
			"    window_mark(𝒲, i, l, g, u) = " +
			"    COND(i = 1 ∧ l = 0, " +
			"        window_band(𝒲.base, 𝒲.width, permutation_identity, &0, g, u), " +
			"        COND(i = 2 ∧ 0 < l ∧ l ≤ window_far_leaves(𝒲.offset), " +
			"            window_band(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, g, u), " +
			"            &0))",
	},
	Reading: "Where leaf l of packet i is marked. The first packet " +
		"marks leaf 0 on the near band, the second marks each of the far " +
		"leaves on the far band, and every other mark is the zero profile.",
})}

var WindowOrderDef = windowOrderDefThm{family.Define(registry.DefEntry{
	Name: "WindowOrderDef",
	Key:  "prop_78c0e25087b89980",
	Deps: []registry.EntryLike{
		WindowFarLeavesDef,
		WindowBandDef,
		DoubleWindowData.Fields[0],
		DoubleWindowData.Fields[2],
		DoubleWindowData.Fields[3],
		DoubleWindowData.Fields[4],
	},
	Const: "window_order",
	Type:  "double_window → permutation(complex) → real → real",
	Equations: []string{
		"∀𝒲:double_window. ∀g:permutation(complex). ∀u:real. " +
			"    window_order(𝒲, g, u) = " +
			"    window_band(𝒲.base, 𝒲.width, permutation_identity, &0, g, u) + " +
			"    &window_far_leaves(𝒲.offset) * window_band(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, g, u)",
	},
})}

var WindowProfileWidthDef = windowProfileWidthDefThm{family.Define(registry.DefEntry{
	Name:  "WindowProfileWidthDef",
	Key:   "prop_5e14f19109420463",
	Deps:  []registry.EntryLike{},
	Const: "window_profile_width",
	Type:  "field_ops(complex) → (permutation(complex) → real → real) → real",
	Equations: []string{
		"∀E:field_ops(complex). ∀f:(permutation(complex) → real → real). " +
			"    window_profile_width(E, f) = " +
			"    Σ_{g∈nf_group(E).carrier} lebesgue_integral(λu:real. COND(&0 < u, f(g, u) / u, &0))",
	},
})}

var WindowProfileMassDef = windowProfileMassDefThm{family.Define(registry.DefEntry{
	Name:  "WindowProfileMassDef",
	Key:   "prop_6eae4fd9379f4ce9",
	Deps:  []registry.EntryLike{},
	Const: "window_profile_mass",
	Type:  "field_ops(complex) → (permutation(complex) → real → real) → real",
	Equations: []string{
		"∀E:field_ops(complex). ∀f:(permutation(complex) → real → real). " +
			"    window_profile_mass(E, f) = " +
			"    Σ_{g∈nf_group(E).carrier} lebesgue_integral(λu:real. COND(&0 < u, f(g, u) / u ^ 2, &0))",
	},
})}

var WindowOrderWidthDef = windowOrderWidthDefThm{family.Define(registry.DefEntry{
	Name: "WindowOrderWidthDef",
	Key:  "prop_8cd7d2ef388a2dec",
	Deps: []registry.EntryLike{
		WindowOrderDef,
		WindowProfileWidthDef,
		DoubleWindowData.Fields[1],
	},
	Const: "window_order_width",
	Type:  "double_window → real",
	Equations: []string{
		"∀𝒲:double_window. window_order_width(𝒲) = window_profile_width(𝒲.host, window_order(𝒲))",
	},
})}

var WindowOrderMassDef = windowOrderMassDefThm{family.Define(registry.DefEntry{
	Name: "WindowOrderMassDef",
	Key:  "prop_42f1885c6fc89f88",
	Deps: []registry.EntryLike{
		WindowOrderDef,
		WindowProfileMassDef,
		DoubleWindowData.Fields[1],
	},
	Const: "window_order_mass",
	Type:  "double_window → real",
	Equations: []string{
		"∀𝒲:double_window. window_order_mass(𝒲) = window_profile_mass(𝒲.host, window_order(𝒲))",
	},
})}

var WindowDepthDropDef = windowDepthDropDefThm{family.Define(registry.DefEntry{
	Name: "WindowDepthDropDef",
	Key:  "prop_cc18472393cce42c",
	Deps: []registry.EntryLike{
		WindowOrderMassDef,
		DoubleWindowData.Fields[1],
	},
	Const: "window_depth_drop",
	Type:  "double_window → real",
	Equations: []string{
		"∀𝒲:double_window. window_depth_drop(𝒲) = window_order_mass(𝒲) / &nf_degree(𝒲.host)",
	},
})}
