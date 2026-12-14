package ordered_windows

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ClockBlockDef = clockBlockDefThm{family.Define(registry.DefEntry{
	Name:  "ClockBlockDef",
	Key:   "prop_a0953003436402dc",
	Deps:  []registry.EntryLike{},
	Const: "clock_block",
	Type:  "ring_ops(A) → num → (num → num → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀X:(num → num → A). " +
			"    clock_block(R, n, X) ⇔ ∀i j:num. i < n ∧ j < n ⇒ X(i, j) ∈ R.carrier",
	},
})}

var SlotProductDef = slotProductDefThm{family.Define(registry.DefEntry{
	Name:  "SlotProductDef",
	Key:   "prop_96a88d66565111e3",
	Deps:  []registry.EntryLike{},
	Const: "slot_product",
	Type:  "ring_ops(A) → (set(num) → A) → (set(num) → A) → set(num) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀f:(set(num) → A). ∀g:(set(num) → A). ∀S:set(num). " +
			"    slot_product(R, f, g, S) = " +
			"    module_sum(R.add, R.zero, {T:set(num) | T ⊆ S}, λT:set(num). R.mul(f(T), g(S ∖ T)))",
	},
})}

var SlotUnitDef = slotUnitDefThm{family.Define(registry.DefEntry{
	Name:  "SlotUnitDef",
	Key:   "prop_b9e1eb177b102774",
	Deps:  []registry.EntryLike{},
	Const: "slot_unit",
	Type:  "ring_ops(A) → set(num) → (set(num) → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:set(num). ∀f:(set(num) → A). " +
			"    slot_unit(R, S, f) ⇔ f(∅) = R.one ∧ (∀T:set(num). T ⊆ S ⇒ f(T) ∈ R.carrier)",
	},
})}

var SlotWindowDef = slotWindowDefThm{family.Define(registry.DefEntry{
	Name: "SlotWindowDef",
	Key:  "prop_b3b5a62ea0599d93",
	Deps: []registry.EntryLike{
		SlotUnitDef,
	},
	Const: "slot_window",
	Type:  "ring_ops(A) → set(num) → (set(num) → A) → set(set(num)) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:set(num). ∀f:(set(num) → A). ∀W:set(set(num)). " +
			"    slot_window(R, S, f, W) ⇔ " +
			"    slot_unit(R, S, f) ∧ (∀T:set(num). T ⊆ S ∧ T ≠ ∅ ∧ T ∉ W ⇒ f(T) = R.zero)",
	},
})}

var ForcesPadDef = forcesPadDefThm{family.Define(registry.DefEntry{
	Name:  "ForcesPadDef",
	Key:   "prop_f49425fb032eced6",
	Deps:  []registry.EntryLike{},
	Const: "forces_pad",
	Type:  "set(set(num)) → set(num) → bool",
	Equations: []string{
		"∀L:set(set(num)). ∀P:set(num). forces_pad(L, P) ⇔ ∀s:set(num). s ∈ L ⇒ s ∩ P ≠ ∅",
	},
})}

var MatrixAgreeDef = matrixAgreeDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixAgreeDef",
	Key:   "prop_e6864ec0739214fd",
	Deps:  []registry.EntryLike{},
	Const: "matrix_agree",
	Type:  "num → (num → num → A) → (num → num → A) → bool",
	Equations: []string{
		"∀n:num. ∀X:(num → num → A). ∀Y:(num → num → A). " +
			"    matrix_agree(n, X, Y) ⇔ ∀i j:num. i < n ∧ j < n ⇒ X(i, j) = Y(i, j)",
	},
})}

var ClockIdentityDef = clockIdentityDefThm{family.Define(registry.DefEntry{
	Name:  "ClockIdentityDef",
	Key:   "prop_c040f864567ecda6",
	Deps:  []registry.EntryLike{},
	Const: "clock_identity",
	Type:  "ring_ops(A) → num → set(num) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀U:set(num). ∀i:num. ∀j:num. " +
			"    clock_identity(R, n, U, i, j) = COND(U = ∅, matrix_identity(R, n, i, j), R.zero)",
	},
})}

var ClockConvolutionDef = clockConvolutionDefThm{family.Define(registry.DefEntry{
	Name:  "ClockConvolutionDef",
	Key:   "prop_53bdccbeaa63df3e",
	Deps:  []registry.EntryLike{},
	Const: "clock_convolution",
	Type: "ring_ops(A) → " +
		"num → " +
		"(set(num) → num → num → A) → " +
		"(set(num) → num → num → A) → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"A",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀X:(set(num) → num → num → A). " +
			"∀Y:(set(num) → num → num → A). " +
			"∀U:set(num). " +
			"∀i:num. " +
			"∀j:num. " +
			"    clock_convolution(R, n, X, Y, U, i, j) = " +
			"    module_sum(R.add, " +
			"        R.zero, " +
			"        {V:set(num) | V ⊆ U}, " +
			"        λV:set(num). matrix_product(R, n, X(V), Y(U ∖ V), i, j))",
	},
})}

var SlotCountsDef = slotCountsDefThm{family.Define(registry.DefEntry{
	Name:  "SlotCountsDef",
	Key:   "prop_db7f731ba8bea74c",
	Deps:  []registry.EntryLike{},
	Const: "slot_counts",
	Type:  "(num → num) → set(num) → num → num",
	Equations: []string{
		"∀c:(num → num). ∀U:set(num). ∀i:num. slot_counts(c, U, i) = card({j:num | j ∈ U ∧ c(j) = i})",
	},
})}

var ClockScalarDef = clockScalarDefThm{family.Define(registry.DefEntry{
	Name:  "ClockScalarDef",
	Key:   "prop_bd84878f960e3f9d",
	Deps:  []registry.EntryLike{},
	Const: "clock_scalar",
	Type:  "ring_ops(A) → int → A → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀z:int. ∀x:A. " +
			"    clock_scalar(R, z, x) = " +
			"    monoid_pow(R.add, R.zero, COND(int_of_num(0) ≤ z, x, R.neg(x)), num_of_int(|z|))",
	},
})}

var ClockPartitionDef = clockPartitionDefThm{family.Define(registry.DefEntry{
	Name:  "ClockPartitionDef",
	Key:   "prop_96bcff32a695e203",
	Deps:  []registry.EntryLike{},
	Const: "clock_partition",
	Type:  "num → (num → real → bool) → bool",
	Equations: []string{
		"∀l:num. ∀P:(num → real → bool). " +
			"    clock_partition(l, P) ⇔ " +
			"    (∀x:real. ∃i:num. i < l ∧ P(i, x)) ∧ " +
			"    (∀i j:num. ∀x y:real. i < j ∧ j < l ∧ P(i, x) ∧ P(j, y) ⇒ y < x) ∧ " +
			"    (∀i:num. i < l ⇒ ∃x:real. P(i, x))",
	},
})}

var EndSlotDef = endSlotDefThm{family.Define(registry.DefEntry{
	Name:  "EndSlotDef",
	Key:   "prop_59c623bea8fa4117",
	Deps:  []registry.EntryLike{},
	Const: "end_slot",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(set(num) → num → num → A) → " +
		"num → " +
		"bool → " +
		"(num → num → A) → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"A",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀E:(set(num) → num → num → A). " +
			"∀h:num. " +
			"∀u:bool. " +
			"∀L:(num → num → A). " +
			"∀U:set(num). " +
			"∀i:num. " +
			"∀j:num. " +
			"    end_slot(R, n, S, E, h, u, L, U, i, j) = " +
			"    COND(h ∉ U, " +
			"        E(U, i, j), " +
			"        COND(u, " +
			"            matrix_product(R, n, L, E(U ∖ {h}), i, j), " +
			"            matrix_product(R, n, E(U ∖ {h}), L, i, j)))",
	},
})}

var BitCoefficientDef = bitCoefficientDefThm{family.Define(registry.DefEntry{
	Name:  "BitCoefficientDef",
	Key:   "prop_6f5d2898c2c938e8",
	Deps:  []registry.EntryLike{},
	Const: "bit_coefficient",
	Type:  "num → num → int",
	Equations: []string{
		"∀k:num. ∀i:num. " +
			"    bit_coefficient(k, i) = " +
			"    Σ_{u∈{h:num | k ≤ h ∧ h ≤ i ∧ h < 2 * k}} (-int_of_num(1)) ^ (i - u) * " +
			"    int_of_num(binomial(2 * k - 1, u) * binomial(2 * k - 1 - u, i - u))",
	},
})}

var ClockTreeDef = clockTreeDefThm{family.Define(registry.DefEntry{
	Name:  "ClockTreeDef",
	Key:   "prop_9900fd5b3535b19d",
	Deps:  []registry.EntryLike{},
	Const: "clock_tree",
	Type:  "num → num → (num → num → num) → num → bool",
	Equations: []string{
		"∀n:num. ∀B:num. ∀f:(num → num → num). ∀h:num. " +
			"    clock_tree(n, B, f, h) ⇔ " +
			"    ∀i:num. " +
			"        i ≤ h ⇒ " +
			"        f(i, 0) ≤ 3 ∧ " +
			"        (f(i, 0) = 1 ⇒ f(i, 1) < n ∧ f(i, 2) < n ∧ f(i, 3) ≤ 2 * B) ∧ " +
			"        (2 ≤ f(i, 0) ⇒ f(i, 1) < i ∧ f(i, 2) < i)",
	},
})}

var ClockMetricsDef = clockMetricsDefThm{family.Define(registry.DefEntry{
	Name:  "ClockMetricsDef",
	Key:   "prop_7fc5702ea2385ff",
	Deps:  []registry.EntryLike{},
	Const: "clock_metrics",
	Type: "num → " +
		"(num → real) → " +
		"real → " +
		"(num → num → num) → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"set(num) → " +
		"bool",
	Equations: []string{
		"∀B:num. " +
			"∀t:(num → real). " +
			"∀a:real. " +
			"∀f:(num → num → num). " +
			"∀h:num. " +
			"∀l:(num → num). " +
			"∀w:(num → num). " +
			"∀d:(num → num). " +
			"∀c:(num → num). " +
			"∀P:set(num). " +
			"    clock_metrics(B, t, a, f, h, l, w, d, c, P) ⇔ " +
			"    ∀i:num. " +
			"        i ≤ h ⇒ " +
			"        l(i) = " +
			"        COND(f(i, 0) = 0, " +
			"            0, " +
			"            COND(f(i, 0) = 1, " +
			"                1, " +
			"                COND(f(i, 0) = 2, l(f(i, 1)) + l(f(i, 2)), l(f(i, 1)) + l(f(i, 2))))) ∧ " +
			"        w(i) = " +
			"        COND(f(i, 0) = 0, " +
			"            max(1, f(i, 5)), " +
			"            COND(f(i, 0) = 1, " +
			"                1, " +
			"                COND(f(i, 0) = 2, w(f(i, 1)) + w(f(i, 2)), w(f(i, 1)) * w(f(i, 2))))) ∧ " +
			"        d(i) = " +
			"        COND(f(i, 0) = 0, " +
			"            0, " +
			"            COND(f(i, 0) = 1, " +
			"                1, " +
			"                COND(f(i, 0) = 2, max(d(f(i, 1)), d(f(i, 2))), d(f(i, 1)) + d(f(i, 2))))) ∧ " +
			"        c(i) = " +
			"        COND(f(i, 0) = 0, " +
			"            0, " +
			"            COND(f(i, 0) = 1, " +
			"                COND(0 < f(i, 3) ∧ f(i, 3) ≤ B, 1, 0), " +
			"                COND(f(i, 0) = 2, max(c(f(i, 1)), c(f(i, 2))), c(f(i, 1)) + c(f(i, 2))))) ∧ " +
			"        (i ∈ P ⇔ " +
			"            COND(f(i, 0) = 0, " +
			"                f(i, 5) = 0, " +
			"                COND(f(i, 0) = 1, " +
			"                    B < f(i, 3) ∧ a ≤ t(f(i, 1)) - t(f(i, 2)), " +
			"                    COND(f(i, 0) = 2, f(i, 1) ∈ P ∧ f(i, 2) ∈ P, f(i, 1) ∈ P ∨ f(i, 2) ∈ P))))",
	},
})}

var ClockHomogeneousDef = clockHomogeneousDefThm{family.Define(registry.DefEntry{
	Name:  "ClockHomogeneousDef",
	Key:   "prop_fdaf9f90992ff582",
	Deps:  []registry.EntryLike{},
	Const: "clock_homogeneous",
	Type:  "(num → num → num) → num → num → bool",
	Equations: []string{
		"∀f:(num → num → num). ∀h:num. ∀u:num. " +
			"    clock_homogeneous(f, h, u) ⇔ " +
			"    ∃D:(num → num → bool). " +
			"        D(h, u) ∧ " +
			"        (∀i j:num. " +
			"            i ≤ h ⇒ " +
			"            (D(i, j) ⇔ " +
			"                COND(f(i, 0) = 0, " +
			"                    f(i, 5) = 0 ∨ j = 0, " +
			"                    COND(f(i, 0) = 1, " +
			"                        j = COND(f(i, 3) = 0, 0, 1), " +
			"                        COND(f(i, 0) = 2, " +
			"                            D(f(i, 1), j) ∧ D(f(i, 2), j), " +
			"                            ∃x y:num. x + y = j ∧ D(f(i, 1), x) ∧ D(f(i, 2), y))))))",
	},
})}

var ClockZDef = clockZDefThm{family.Define(registry.DefEntry{
	Name:  "ClockZDef",
	Key:   "prop_a13c21cbec345226",
	Deps:  []registry.EntryLike{},
	Const: "clock_z",
	Type:  "(num → num → num) → num → int",
	Equations: []string{
		"∀f:(num → num → num). ∀i:num. " +
			"    clock_z(f, i) = COND(f(i, 4) = 0, int_of_num(f(i, 5)), -int_of_num(f(i, 5)))",
	},
})}

var ClockUpdateDef = clockUpdateDefThm{family.Define(registry.DefEntry{
	Name:  "ClockUpdateDef",
	Key:   "prop_782b7c136d304f79",
	Deps:  []registry.EntryLike{},
	Const: "clock_update",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(num → real) → " +
		"(set(num) → num → num → A) → " +
		"real → " +
		"bool → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"A",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀X:(set(num) → num → num → A). " +
			"∀a:real. " +
			"∀u:bool. " +
			"∀U:set(num). " +
			"∀i:num. " +
			"∀j:num. " +
			"    clock_update(R, n, S, t, X, a, u, U, i, j) = " +
			"    COND(U = ∅, " +
			"        matrix_identity(R, n, i, j), " +
			"        COND((a * &card(U) ≤ t(i) - t(j)) ⇔ u, R.neg(X(U, i, j)), R.zero))",
	},
})}

var ClockParametersDef = clockParametersDefThm{family.Define(registry.DefEntry{
	Name:  "ClockParametersDef",
	Key:   "prop_221b70e958d5c248",
	Deps:  []registry.EntryLike{},
	Const: "clock_parameters",
	Type:  "num → num → num → num → num → real → real → bool",
	Equations: []string{
		"∀q:num. ∀m:num. ∀B:num. ∀k:num. ∀d:num. ∀a:real. ∀b:real. " +
			"    clock_parameters(q, m, B, k, d, a, b) ⇔ " +
			"    1000000 ≤ q ∧ " +
			"    q ≤ B ∧ " +
			"    B ^ 500 ≤ m ∧ " +
			"    &m ≤ exp(&B) ∧ " +
			"    k = 4 * m * B ∧ " +
			"    d = 2 * m * B ∧ " +
			"    a = &1 / (&10 * &q * &k) ∧ " +
			"    b = &10 / (&q * &k)",
	},
})}

var ClockSeriesDef = clockSeriesDefThm{family.Define(registry.DefEntry{
	Name: "ClockSeriesDef",
	Key:  "prop_8d3ccb18bd036642",
	Deps: []registry.EntryLike{
		ClockBlockDef,
		MatrixAgreeDef,
	},
	Const: "clock_series",
	Type:  "ring_ops(A) → num → set(num) → (set(num) → num → num → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀S:set(num). ∀X:(set(num) → num → num → A). " +
			"    clock_series(R, n, S, X) ⇔ " +
			"    matrix_agree(n, X(∅), matrix_identity(R, n)) ∧ (∀U:set(num). U ⊆ S ⇒ clock_block(R, n, X(U)))",
	},
})}

var ClockEqualDef = clockEqualDefThm{family.Define(registry.DefEntry{
	Name: "ClockEqualDef",
	Key:  "prop_94da1fbe15ef0fb5",
	Deps: []registry.EntryLike{
		MatrixAgreeDef,
	},
	Const: "clock_equal",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(set(num) → num → num → A) → " +
		"(set(num) → num → num → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀X:(set(num) → num → num → A). " +
			"∀Y:(set(num) → num → num → A). " +
			"    clock_equal(R, n, S, X, Y) ⇔ ∀U:set(num). U ⊆ S ⇒ matrix_agree(n, X(U), Y(U))",
	},
})}

var ClockGradingDef = clockGradingDefThm{family.Define(registry.DefEntry{
	Name: "ClockGradingDef",
	Key:  "prop_5f93ec1e03a53e9b",
	Deps: []registry.EntryLike{
		ClockBlockDef,
		MatrixAgreeDef,
	},
	Const: "clock_grading",
	Type:  "ring_ops(A) → num → (num → num → (num → num → A) → bool) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀D:(num → num → (num → num → A) → bool). " +
			"    clock_grading(R, n, D) ⇔ " +
			"    D(0, 0, matrix_identity(R, n)) ∧ " +
			"    (∀d c e g:num. ∀X Y:(num → num → A). " +
			"        D(d, c, X) ⇒ " +
			"        clock_block(R, n, X) ∧ " +
			"        (d ≤ e ∧ g ≤ c ⇒ D(e, g, X)) ∧ " +
			"        (matrix_agree(n, X, Y) ⇒ D(d, c, Y)) ∧ " +
			"        (D(d, c, Y) ⇒ D(d, c, (λi j:num. R.sub(X(i, j), Y(i, j))))) ∧ " +
			"        (D(e, g, Y) ⇒ D(d + e, c + g, matrix_product(R, n, X, Y))) ∧ " +
			"        (∀p:(num → num → bool). D(d, c, λi j:num. COND(p(i, j), X(i, j), R.zero)))) ∧ " +
			"    (∀d c:num. D(d, c, λi j:num. R.zero))",
	},
})}

var ClockEvaluationDef = clockEvaluationDefThm{family.Define(registry.DefEntry{
	Name: "ClockEvaluationDef",
	Key:  "prop_f567d6d2c974e301",
	Deps: []registry.EntryLike{
		ClockScalarDef,
		ClockZDef,
	},
	Const: "clock_evaluation",
	Type: "ring_ops(A) → " +
		"num → " +
		"(num → num → num) → " +
		"num → " +
		"(num → num → num → A) → " +
		"(num → num → num → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀f:(num → num → num). " +
			"∀h:num. " +
			"∀T:(num → num → num → A). " +
			"∀X:(num → num → num → A). " +
			"    clock_evaluation(R, n, f, h, T, X) ⇔ " +
			"    ∀i j k:num. " +
			"        i ≤ h ∧ j < n ∧ k < n ⇒ " +
			"        X(i, j, k) = " +
			"        COND(f(i, 0) = 0, " +
			"            COND(j = k ∧ f(i, 6 + j) ≠ 0, clock_scalar(R, clock_z(f, i), R.one), R.zero), " +
			"            COND(f(i, 0) = 1, " +
			"                COND(f(i, 1) = j ∧ f(i, 2) = k, T(f(i, 3), j, k), R.zero), " +
			"                COND(f(i, 0) = 2, " +
			"                    R.add(X(f(i, 1), j, k), X(f(i, 2), j, k)), " +
			"                    matrix_product(R, n, X(f(i, 1)), X(f(i, 2)), j, k))))",
	},
})}

var SlopeSupportDef = slopeSupportDefThm{family.Define(registry.DefEntry{
	Name: "SlopeSupportDef",
	Key:  "prop_594d5d5b72da227e",
	Deps: []registry.EntryLike{
		ClockSeriesDef,
	},
	Const: "slope_support",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(num → real) → " +
		"(set(num) → num → num → A) → " +
		"(real → bool) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀X:(set(num) → num → num → A). " +
			"∀p:(real → bool). " +
			"    slope_support(R, n, S, t, X, p) ⇔ " +
			"    clock_series(R, n, S, X) ∧ " +
			"    (∀U:set(num). ∀i j:num. " +
			"        U ⊆ S ∧ U ≠ ∅ ∧ i < n ∧ j < n ∧ X(U, i, j) ≠ R.zero ⇒ p((t(i) - t(j)) / &card(U)))",
	},
})}

var PolarizedWordDef = polarizedWordDefThm{family.Define(registry.DefEntry{
	Name: "PolarizedWordDef",
	Key:  "prop_f06198339a3c2a14",
	Deps: []registry.EntryLike{
		ClockBlockDef,
		ClockSeriesDef,
		MatrixAgreeDef,
	},
	Const: "polarized_word",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(num → num → num → A) → " +
		"(set(num) → num → num → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀S:set(num). ∀T:(num → num → num → A). ∀E:(set(num) → num → num → A). " +
			"    polarized_word(R, n, S, T, E) ⇔ " +
			"    (∀h:num. h ∈ S ⇒ clock_block(R, n, T(h))) ∧ " +
			"    clock_series(R, n, S, E) ∧ " +
			"    (∀U:set(num). ∀i:num. " +
			"        U ⊆ S ∧ i ∈ U ⇒ " +
			"        matrix_agree(n, E(U), matrix_product(R, n, T(i), E(U ∖ {i}))) ∧ " +
			"        matrix_agree(n, E(U), matrix_product(R, n, E(U ∖ {i}), T(i))))",
	},
})}

var WindowInverseDef = windowInverseDefThm{family.Define(registry.DefEntry{
	Name: "WindowInverseDef",
	Key:  "prop_c46b44feac28ce8a",
	Deps: []registry.EntryLike{
		ClockConvolutionDef,
		ClockEqualDef,
		ClockIdentityDef,
		ClockSeriesDef,
	},
	Const: "window_inverse",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(set(num) → num → num → A) → " +
		"(set(num) → num → num → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀X:(set(num) → num → num → A). " +
			"∀Y:(set(num) → num → num → A). " +
			"    window_inverse(R, n, S, X, Y) ⇔ " +
			"    clock_series(R, n, S, Y) ∧ " +
			"    clock_equal(R, n, S, clock_convolution(R, n, X, Y), clock_identity(R, n)) ∧ " +
			"    clock_equal(R, n, S, clock_convolution(R, n, Y, X), clock_identity(R, n))",
	},
})}

var ClockTestDef = clockTestDefThm{family.Define(registry.DefEntry{
	Name: "ClockTestDef",
	Key:  "prop_25e5c921e04964cb",
	Deps: []registry.EntryLike{
		ClockGradingDef,
		MatrixAgreeDef,
	},
	Const: "clock_test",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"(num → num → num → A) → " +
		"(num → num → (num → num → A) → bool) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀B:num. " +
			"∀m:num. " +
			"∀t:(num → real). " +
			"∀a:real. " +
			"∀b:real. " +
			"∀T:(num → num → num → A). " +
			"∀D:(num → num → (num → num → A) → bool). " +
			"    clock_test(R, n, B, m, t, a, b, T, D) ⇔ " +
			"    clock_grading(R, n, D) ∧ " +
			"    (∀i:num. i ≤ 2 * B ⇒ D(1, 0, T(i))) ∧ " +
			"    matrix_agree(n, matrix_product(R, n, T(0), T(0)), T(0)) ∧ " +
			"    (∀r:num. " +
			"        r < B ⇒ matrix_agree(n, (λi j:num. R.sub(T(r + 1)(i, j), T(B + r + 1)(i, j))), T(0))) ∧ " +
			"    (∃u:num. ∃L M H:(num → num → A). " +
			"        u < B ∧ " +
			"        (∀X Y:(num → num → A). " +
			"            X ∈ (image(T, {i:num | i ≤ 2 * B}) ∪ {L, M, H}) ∧ " +
			"            Y ∈ (image(T, {i:num | i ≤ 2 * B}) ∪ {L, M, H}) ⇒ " +
			"            matrix_agree(n, matrix_product(R, n, X, Y), matrix_product(R, n, Y, X))) ∧ " +
			"        matrix_agree(n, " +
			"            (λi j:num. R.add((λi j:num. R.add(L(i, j), M(i, j)))(i, j), H(i, j))), " +
			"            T(u + 1)) ∧ " +
			"        D(1, 0, L) ∧ " +
			"        D(1, 1, M) ∧ " +
			"        D(1, 0, H) ∧ " +
			"        D(1, m, λi j:num. COND(a ≤ t(i) - t(j), L(i, j), R.zero)) ∧ " +
			"        D(1, m, λi j:num. COND(t(i) - t(j) < b, H(i, j), R.zero)))",
	},
})}

var ClockValueDef = clockValueDefThm{family.Define(registry.DefEntry{
	Name: "ClockValueDef",
	Key:  "prop_f9ef571f67e72bb0",
	Deps: []registry.EntryLike{
		ClockEvaluationDef,
	},
	Const: "clock_value",
	Type:  "ring_ops(A) → num → (num → num → num) → num → (num → num → num → A) → (num → num → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀f:(num → num → num). ∀h:num. ∀T:(num → num → num → A). " +
			"    clock_value(R, n, f, h, T) = " +
			"    εY:(num → num → A). ∃X:(num → num → num → A). clock_evaluation(R, n, f, h, T, X) ∧ Y = X(h)",
	},
})}

var ClockFactorsDef = clockFactorsDefThm{family.Define(registry.DefEntry{
	Name: "ClockFactorsDef",
	Key:  "prop_e438a9612c834d8c",
	Deps: []registry.EntryLike{
		ClockConvolutionDef,
		ClockEqualDef,
		ClockIdentityDef,
		SlopeSupportDef,
		WindowInverseDef,
	},
	Const: "clock_factors",
	Type: "ring_ops(A) → " +
		"num → " +
		"set(num) → " +
		"(num → real) → " +
		"(set(num) → num → num → A) → " +
		"num → " +
		"(num → real → bool) → " +
		"(num → (set(num) → num → num → A)) → " +
		"(num → (set(num) → num → num → A)) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀S:set(num). " +
			"∀t:(num → real). " +
			"∀E:(set(num) → num → num → A). " +
			"∀l:num. " +
			"∀P:(num → real → bool). " +
			"∀F:(num → (set(num) → num → num → A)). " +
			"∀W:(num → (set(num) → num → num → A)). " +
			"    clock_factors(R, n, S, t, E, l, P, F, W) ⇔ " +
			"    (∀i:num. " +
			"        i < l ⇒ " +
			"        slope_support(R, n, S, t, F(i), P(i)) ∧ " +
			"        slope_support(R, n, S, t, W(i), P(i)) ∧ " +
			"        window_inverse(R, n, S, F(i), W(i))) ∧ " +
			"    (∃A:(num → (set(num) → num → num → A)). " +
			"        clock_equal(R, n, S, A(0), clock_identity(R, n)) ∧ " +
			"        (∀i:num. i < l ⇒ clock_equal(R, n, S, A(i + 1), clock_convolution(R, n, A(i), F(i)))) ∧ " +
			"        clock_equal(R, n, S, A(l), E))",
	},
})}

var ClockCriterionDef = clockCriterionDefThm{family.Define(registry.DefEntry{
	Name: "ClockCriterionDef",
	Key:  "prop_9fc639217e68cbef",
	Deps: []registry.EntryLike{
		ClockTestDef,
		MatrixAgreeDef,
	},
	Const: "clock_criterion",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"(num → num → num → A) → " +
		"num → " +
		"(num → num → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀B:num. " +
			"∀m:num. " +
			"∀t:(num → real). " +
			"∀a:real. " +
			"∀b:real. " +
			"∀T:(num → num → num → A). " +
			"∀k:num. " +
			"∀Z:(num → num → A). " +
			"    clock_criterion(R, n, B, m, t, a, b, T, k, Z) ⇔ " +
			"    ∀D:(num → num → (num → num → A) → bool). " +
			"        clock_test(R, n, B, m, t, a, b, T, D) ⇒ " +
			"        ∃X Y:(num → num → A). " +
			"            D(2 * k, m, X) ∧ " +
			"            D(2 * k, 0, Y) ∧ " +
			"            matrix_agree(n, " +
			"                (λi j:num. R.sub(T(0)(i, j), Z(i, j))), " +
			"                (λi j:num. R.add(X(i, j), Y(i, j)))) ∧ " +
			"            (∀i j:num. i < n ∧ j < n ⇒ Y(i, j) ≠ R.zero ⇒ t(i) - t(j) < &2 * &k * a)",
	},
})}

var ClockFormulaDef = clockFormulaDefThm{family.Define(registry.DefEntry{
	Name: "ClockFormulaDef",
	Key:  "prop_6d2943b94ef1c6e1",
	Deps: []registry.EntryLike{
		ClockBlockDef,
		ClockCriterionDef,
		ClockHomogeneousDef,
		ClockMetricsDef,
		ClockTreeDef,
		ClockValueDef,
	},
	Const: "clock_formula",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"(num → real) → " +
		"(num → num → num) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀n:num. " +
			"∀q:num. " +
			"∀m:num. " +
			"∀B:num. " +
			"∀k:num. " +
			"∀d:num. " +
			"∀a:real. " +
			"∀b:real. " +
			"∀t:(num → real). " +
			"∀f:(num → num → num). " +
			"∀h:num. " +
			"    clock_formula(R, n, q, m, B, k, d, a, b, t, f, h) ⇔ " +
			"    clock_tree(n, B, f, h) ∧ " +
			"    clock_homogeneous(f, h, d) ∧ " +
			"    (∃l:(num → num). ∃w:(num → num). ∃Dg:(num → num). ∃c:(num → num). ∃P:set(num). " +
			"        clock_metrics(B, t, a, f, h, l, w, Dg, c, P) ∧ " +
			"        Dg(h) ≤ 2 * k ∧ " +
			"        c(h) ≤ d - m ∧ " +
			"        &l(h) ≤ exp(&B ^ 30) ∧ " +
			"        &w(h) ≤ exp(&m * &B ^ 30) ∧ " +
			"        h ∈ P) ∧ " +
			"    (∀T:(num → num → num → A). " +
			"        (∀i:num. i ≤ 2 * B ⇒ clock_block(R, n, T(i))) ⇒ " +
			"        clock_criterion(R, n, B, m, t, a, b, T, k, clock_value(R, n, f, h, T)))",
	},
})}
