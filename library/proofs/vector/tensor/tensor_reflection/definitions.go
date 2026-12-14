package tensor_reflection

import (
	"github.com/euc-ai/xugo/library/registry"
)

var MirrorRateDef = mirrorRateDefThm{family.Define(registry.DefEntry{
	Name:  "MirrorRateDef",
	Key:   "prop_c3c5ecf5635b113",
	Deps:  []registry.EntryLike{},
	Const: "mirror_rate",
	Type:  "(num → real) → real",
	Equations: []string{
		"∀a:(num → real). mirror_rate(a) = inf({x:real | ∃n:num. 0 < n ∧ x = a(n) / &n})",
	},
})}

var MirrorPagesDef = mirrorPagesDefThm{family.Define(registry.DefEntry{
	Name:  "MirrorPagesDef",
	Key:   "prop_a6706db1b759975f",
	Deps:  []registry.EntryLike{},
	Const: "mirror_pages",
	Type:  "set(num) → set(num) → set(num) → (num → num → real) → bool",
	Equations: []string{
		"∀I:set(num). ∀B:set(num). ∀C:set(num). ∀z:(num → num → real). " +
			"    mirror_pages(I, B, C, z) ⇔ " +
			"    finite(I) ∧ " +
			"    B ⊆ I ∧ " +
			"    finite(C) ∧ " +
			"    I ∩ C = ∅ ∧ " +
			"    (∀i:num. i ∈ I ∪ C ⇒ digit_plane(z(i))) ∧ " +
			"    (∀i:num. i ∈ C ⇒ z(i, 1) ≤ &0) ∧ " +
			"    digit_axis(&0) ∈ image(z, C) ∧ " +
			"    2 ≤ card(image(z, C)) ∧ " +
			"    injective_on(C, z) ∧ " +
			"    injective_on(B, z) ∧ " +
			"    injective_on(I ∖ B, z)",
	},
})}

var LanePermutationDef = lanePermutationDefThm{family.Define(registry.DefEntry{
	Name:  "LanePermutationDef",
	Key:   "prop_57bc5c45df227972",
	Deps:  []registry.EntryLike{},
	Const: "lane_permutation",
	Type:  "num → (num → num) → bool",
	Equations: []string{
		"∀n:num. ∀p:(num → num). " +
			"    lane_permutation(n, p) ⇔ " +
			"    image(p, {i:num | i < n}) = {i:num | i < n} ∧ (∀i:num. n ≤ i ⇒ p(i) = 0)",
	},
})}

var MirrorVectorDef = mirrorVectorDefThm{family.Define(registry.DefEntry{
	Name:  "MirrorVectorDef",
	Key:   "prop_6f1ec5a31ab532f2",
	Deps:  []registry.EntryLike{},
	Const: "mirror_vector",
	Type: "ring_ops(A) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"(num → num → A) → " +
		"site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:set(num → real). ∀m:num. ∀d:num. ∀v:(num → num → A). " +
			"    mirror_vector(R, S, m, d, v) = " +
			"    site_tensor_of(λu:(num → real). " +
			"            COND(u ∈ S, " +
			"                number_labels(m), " +
			"                COND(u = (λi:num. COND(i = 0, &0, COND(i = 1, &1, &0))), " +
			"                    number_labels(d), " +
			"                    {λk:num. 0})), " +
			"        λx:((num → real) → num → num). " +
			"            COND((∀u:(num → real). " +
			"                    (u ∈ S ⇒ x(u) = x(digit_axis(&0))) ∧ " +
			"                    (u ∉ S ∧ u ≠ (λi:num. COND(i = 0, &0, COND(i = 1, &1, &0))) ⇒ " +
			"                        x(u) = (λk:num. 0))) ∧ " +
			"                x(digit_axis(&0)) ∈ number_labels(m) ∧ " +
			"                x((λi:num. COND(i = 0, &0, COND(i = 1, &1, &0)))) ∈ number_labels(d), " +
			"                v(x(digit_axis(&0), 0), x((λi:num. COND(i = 0, &0, COND(i = 1, &1, &0))), 0)), " +
			"                R.zero))",
	},
})}

var MirrorLabelsDef = mirrorLabelsDefThm{family.Define(registry.DefEntry{
	Name: "MirrorLabelsDef",
	Key:  "prop_b036a2dae3706e06",
	Deps: []registry.EntryLike{
		LanePermutationDef,
	},
	Const: "mirror_labels",
	Type:  "set(num) → set(num) → set(num) → site_tensor(A, num) → num → num → set(num → num)",
	Equations: []string{
		"∀I:set(num). ∀B:set(num). ∀C:set(num). ∀T:site_tensor(A, num). ∀n:num. ∀i:num. " +
			"    mirror_labels(I, B, C, T, n, i) = " +
			"    COND(i ∈ C, " +
			"        {p:(num → num) | lane_permutation(n, p)}, " +
			"        COND(i ∈ I, " +
			"            {label_pack(y):(num → num) | " +
			"                y:(num → num → num) | " +
			"                y ∈ " +
			"                indexed_functions({j:num | j < n}, λj:num. λk:num. 0, λj:num. T.labels(i))}, " +
			"            {λk:num. 0}))",
	},
})}

var MirrorTwistDef = mirrorTwistDefThm{family.Define(registry.DefEntry{
	Name: "MirrorTwistDef",
	Key:  "prop_7a693929103db1f9",
	Deps: []registry.EntryLike{
		MirrorLabelsDef,
	},
	Const: "mirror_twist",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"site_tensor(A, num) → " +
		"num → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀I:set(num). ∀B:set(num). ∀C:set(num). ∀T:site_tensor(A, num). ∀n:num. " +
			"    mirror_twist(R, I, B, C, T, n) = " +
			"    site_tensor_of(mirror_labels(I, B, C, T, n), " +
			"        λx:(num → num → num). " +
			"            COND((∀i:num. x(i) ∈ mirror_labels(I, B, C, T, n, i)) ∧ " +
			"                (∀i j:num. i ∈ C ∧ j ∈ C ⇒ x(i) = x(j)), " +
			"                module_sum(R.mul, " +
			"                    R.one, " +
			"                    {j:num | j < n}, " +
			"                    λj:num. " +
			"                        T.coeff(λi:num. λk:num. " +
			"                                x(i, num_pair(COND(i ∈ B, x(εl:num. l ∈ C, j), j), k)))), " +
			"                R.zero))",
	},
})}

var MirrorExpenseDef = mirrorExpenseDefThm{family.Define(registry.DefEntry{
	Name: "MirrorExpenseDef",
	Key:  "prop_55aa7cff7f4f16cb",
	Deps: []registry.EntryLike{
		MirrorTwistDef,
	},
	Const: "mirror_expense",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num → real) → " +
		"site_tensor(A, num) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I:set(num). " +
			"∀B:set(num). " +
			"∀C:set(num). " +
			"∀z:(num → num → real). " +
			"∀T:site_tensor(A, num). " +
			"∀n:num. " +
			"    mirror_expense(R, G, I, B, C, z, T, n) = " +
			"    G(site_group(R, mirror_twist(R, I, B, C, T, n), z)) - " +
			"    plane_width(image(z, C)) * log(&factorial(n))",
	},
})}

var PermutedPriceDef = permutedPriceDefThm{family.Define(registry.DefEntry{
	Name: "PermutedPriceDef",
	Key:  "prop_24e41df8fc6d577",
	Deps: []registry.EntryLike{
		MirrorExpenseDef,
		MirrorRateDef,
	},
	Const: "permuted_price",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num → real) → " +
		"site_tensor(A, num) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀G:(site_tensor(A, num → real) → real). " +
			"∀I:set(num). " +
			"∀B:set(num). " +
			"∀C:set(num). " +
			"∀z:(num → num → real). " +
			"∀T:site_tensor(A, num). " +
			"    permuted_price(R, G, I, B, C, z, T) = " +
			"    -(mirror_rate(λn:num. -(mirror_expense(R, G, I, B, C, z, T, n))))",
	},
})}
