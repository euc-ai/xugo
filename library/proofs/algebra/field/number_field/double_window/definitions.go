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

var WindowFirstSumDef = windowFirstSumDefThm{family.Define(registry.DefEntry{
	Name: "WindowFirstSumDef",
	Key:  "prop_8f2770f60062ac96",
	Deps: []registry.EntryLike{
		WindowTermDef,
	},
	Const: "window_first_sum",
	Type:  "field_ops(complex) → real → num → permutation(complex) → real → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. " +
			"    window_first_sum(K, b, k, c, x) = " +
			"    Σ_{p∈{p:num | nat_prime(p) ∧ k < p}} window_term(K, b, c, x, p, 1)",
	},
	Reading: "The terms of the prime sum at the first power alone: the sum over the primes " +
		"p above the truncation k of the term at (p, 1), whose weight is the Frobenius weight of " +
		"c at p when c lies in the group of K. For every x only finitely many terms are nonzero.",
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

var WeightedWindowSumDef = weightedWindowSumDefThm{family.Define(registry.DefEntry{
	Name: "WeightedWindowSumDef",
	Key:  "prop_2bc782d31141c6ff",
	Deps: []registry.EntryLike{
		WindowKernelDef,
	},
	Const: "weighted_window_sum",
	Type:  "(num → num → real) → real → num → real → real",
	Equations: []string{
		"∀w:(num → num → real). ∀b:real. ∀k:num. ∀x:real. " +
			"    weighted_window_sum(w, b, k, x) = " +
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q)}} log(&fst(q)) / " +
			"    real_sqrt(&fst(q) ^ snd(q)) * " +
			"    w(fst(q), snd(q)) * " +
			"    window_kernel(b, x - &snd(q) * log(&fst(q)))",
	},
	Reading: "The window sum of a weight w on the prime powers: the sum over the powers " +
		"p^j, j ≥ 1, of the primes p above the truncation k of log p · p^(−j/2) · w(p, j) " +
		"times the kernel at x − j·log p. The kernel vanishes at the shifts of absolute value " +
		"b or more, so for every x only finitely many terms are nonzero, whatever w is. The " +
		"prime sum of K at c is the case w = frob_power_weight(K, c), term by term.",
})}

var WeightedWindowCoeffDef = weightedWindowCoeffDefThm{family.Define(registry.DefEntry{
	Name:  "WeightedWindowCoeffDef",
	Key:   "prop_3deb1ad22e522609",
	Deps:  []registry.EntryLike{},
	Const: "weighted_window_coeff",
	Type:  "(num → num → real) → num → num → real",
	Equations: []string{
		"∀w:(num → num → real). ∀k n:num. " +
			"    weighted_window_coeff(w, k, n) = " +
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ fst(q) ^ snd(q) = n}} w(fst(q), snd(q)) * " +
			"    log(&fst(q))",
	},
	Reading: "The Dirichlet coefficient at n of the window sum of the weight w: w(p, j)·log " +
		"p where n is the power p^j of a prime above k with j ≥ 1, and zero at every other n. The " +
		"coefficient of the prime sum of K at c is the case w = frob_power_weight(K, c).",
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

var WindowBudgetDef = windowBudgetDefThm{family.Define(registry.DefEntry{
	Name: "WindowBudgetDef",
	Key:  "prop_887c19a6d7b879b7",
	Deps: []registry.EntryLike{
		WeightedWindowSumDef,
	},
	Const: "window_budget",
	Type:  "(num → num → real) → real → num → real → num → bool",
	Equations: []string{
		"∀w:(num → num → real). ∀b:real. ∀k:num. ∀C:real. ∀r:num. " +
			"    window_budget(w, b, k, C, r) ⇔ " +
			"    ∀x:real. " +
			"        b < x ⇒ " +
			"        weighted_window_sum(w, b, k, x) - b * (&1 - exp(-b)) * exp(x / &2) ≤ C * (&1 + x) ^ r",
	},
	Reading: "The window sum of the weight w, less the main term b·(1 − exp(−b))·exp(x/2), " +
		"is at most C·(1 + x)^r at every height x above the width b: a one-sided bound, polynomial " +
		"in the height, and the constant C at r = 0. The main term has coefficient one, the mean " +
		"of the weights a budget is stated for. It asks nothing of w, b or k themselves.",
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

var WindowLeafClassDef = windowLeafClassDefThm{family.Define(registry.DefEntry{
	Name: "WindowLeafClassDef",
	Key:  "prop_48ca787a88d54678",
	Deps: []registry.EntryLike{
		DoubleWindowData.Fields[3],
	},
	Const: "window_leaf_class",
	Type:  "double_window → num → permutation(complex)",
	Equations: []string{
		"∀𝒲:double_window. ∀l:num. " +
			"    window_leaf_class(𝒲, l) = COND(l = 0, permutation_identity, 𝒲.frobenius)",
	},
	Reading: "The element of the group of the base field a leaf is marked at: the identity " +
		"on the leaf 0 and the Frobenius element of the window on every other leaf, the leaves " +
		"beyond the far leaves included. Nothing says that the Frobenius element lies in the group.",
})}

var WindowLeafLabelsDef = windowLeafLabelsDefThm{family.Define(registry.DefEntry{
	Name: "WindowLeafLabelsDef",
	Key:  "prop_8d1b2dacb9d7fcdb",
	Deps: []registry.EntryLike{
		WindowLeafClassDef,
		DoubleWindowData.Fields[0],
		DoubleWindowData.Fields[1],
	},
	Const: "window_leaf_labels",
	Type:  "double_window → num → set(permutation(complex))",
	Equations: []string{
		"∀𝒲:double_window. ∀l:num. " +
			"    window_leaf_labels(𝒲, l) = nf_restriction_fibre(𝒲.base, 𝒲.host, window_leaf_class(𝒲, l))",
	},
	Reading: "The labels a leaf is marked at: the elements of the group of the host " +
		"whose restriction to the base field is the identity on the leaf 0 and the " +
		"Frobenius element of the window on every other leaf, a fibre of the restriction " +
		"to the base. On the leaf 0 it is the group of the host over the base. It is empty " +
		"at the other leaves when the Frobenius element is not in the group of the base, " +
		"and the same set at every leaf above 0, the leaves beyond the far leaves included.",
})}

var DoubleWindowOnDef = doubleWindowOnDefThm{family.Define(registry.DefEntry{
	Name: "DoubleWindowOnDef",
	Key:  "prop_3f13c3988b5a62d0",
	Deps: []registry.EntryLike{
		DoubleWindowData.Fields[0],
		DoubleWindowData.Fields[1],
		DoubleWindowData.Fields[2],
		DoubleWindowData.Fields[3],
		DoubleWindowData.Fields[4],
	},
	Const: "double_window_on",
	Type:  "double_window → bool",
	Equations: []string{
		"∀𝒲:double_window. " +
			"    double_window_on(𝒲) ⇔ " +
			"    nf_galois_tower(𝒲.base, 𝒲.host) ∧ " +
			"    𝒲.frobenius ∈ nf_group(𝒲.base).carrier ∧ " +
			"    &0 < 𝒲.width ∧ " +
			"    𝒲.width ≤ &1 / &10 ∧ " +
			"    𝒲.width < 𝒲.offset",
	},
	Reading: "What a double window is asked to be where a statement reads all of it: the " +
		"base and the host are Galois number fields with the base inside the host, the Frobenius " +
		"class is an element of the group of the base, the width is positive and at most 1/10, " +
		"and the offset exceeds the width, so the near band and the far band are disjoint.",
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
