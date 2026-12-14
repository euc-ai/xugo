package tensor_masks

import (
	"github.com/euc-ai/xugo/library/registry"
)

var MaskLayoutDef = maskLayoutDefThm{family.Define(registry.DefEntry{
	Name:  "MaskLayoutDef",
	Key:   "prop_d24494c19b21ac47",
	Deps:  []registry.EntryLike{},
	Const: "mask_layout",
	Type: "set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀B:set(num). " +
			"∀I J:set(num). " +
			"∀K:set(num). " +
			"∀a c r:(num → num). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"    mask_layout(B, I, J, K, a, c, r, v, b) ⇔ " +
			"    finite(B) ∧ " +
			"    finite(I) ∧ " +
			"    finite(J) ∧ " +
			"    finite(K) ∧ " +
			"    I ∩ J = ∅ ∧ " +
			"    I ∩ K = ∅ ∧ " +
			"    J ∩ K = ∅ ∧ " +
			"    image(a, I) ⊆ K ∧ " +
			"    image(c, J) ⊆ I ∪ K ∧ " +
			"    image(r, K) = B ∧ " +
			"    K ⊆ image(c, J) ∧ " +
			"    (∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(i))) ∧ " +
			"    (∀i j:num. i ∈ I ∧ j ∈ J ∧ (c(j) = i ∨ c(j) = a(i)) ⇒ b(j) < b(i)) ∧ " +
			"    (∀j:num. j ∈ J ∧ c(j) ∈ K ⇒ b(j) < &0)",
	},
})}

var MaskProfileDef = maskProfileDefThm{family.Define(registry.DefEntry{
	Name:  "MaskProfileDef",
	Key:   "prop_e860a33905030af2",
	Deps:  []registry.EntryLike{},
	Const: "mask_profile",
	Type: "set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"num → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀I J:set(num). " +
			"∀K:set(num). " +
			"∀a c r:(num → num). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀l:num. " +
			"∀x:(num → real). " +
			"    mask_profile(I, J, K, a, c, r, v, b, l, x) = " +
			"    sup( " +
			"        {inf({sup({dot⟨2⟩(real_add, real_mul, v(j), x) + b(j):real | j:num | (j ∈ J ∧ c(j) = i) ∨ (j ∈ I ∧ i = j)}):real | i:num | i = k ∨ (i ∈ I ∧ a(i) = k)}):real | " +
			"            k:num | " +
			"            k ∈ K ∧ r(k) = l})",
	},
})}

var MaskTapDef = maskTapDefThm{family.Define(registry.DefEntry{
	Name:  "MaskTapDef",
	Key:   "prop_230755ebd841e03a",
	Deps:  []registry.EntryLike{},
	Const: "mask_tap",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → A) → " +
		"num → " +
		"num → " +
		"((num → num) → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀I J:set(num). ∀K:set(num). ∀a c r:(num → num). ∀z:(num → num → A). ∀j e:num. " +
			"    mask_tap(R, I, J, K, a, c, r, z, j, e) = " +
			"    COND(c(j) ∈ I, " +
			"        polynomial_algebra_var(R, c(j)), " +
			"        polynomial_algebra_ring(R, I).sub(polynomial_algebra_const(R, z(r(c(j)), e)), " +
			"            module_sum(polynomial_algebra_ring(R, I).add, " +
			"                polynomial_algebra_ring(R, I).zero, " +
			"                {i:num | i ∈ I ∧ a(i) = c(j)}, " +
			"                polynomial_algebra_var(R))))",
	},
})}

var MaskCoefficientsDef = maskCoefficientsDefThm{family.Define(registry.DefEntry{
	Name: "MaskCoefficientsDef",
	Key:  "prop_19eb1734d3eb3746",
	Deps: []registry.EntryLike{
		MaskTapDef,
	},
	Const: "mask_coefficients",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → A) → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀I J:set(num). " +
			"∀K:set(num). " +
			"∀a c r:(num → num). " +
			"∀z:(num → num → A). " +
			"∀n:num. " +
			"∀d:(num → num). " +
			"∀e:(num → num). " +
			"    mask_coefficients(R, I, J, K, a, c, r, z, n, d, e) = " +
			"    site_tensor_of(λi:num. COND(i ∈ I ∪ J, sector_labels(n, d, i), {λk:num. 0}), " +
			"        λy:(num → num → num). " +
			"            COND(y ∈ indexed_functions(I ∪ J, λi:num. λk:num. 0, sector_labels(n, d)), " +
			"                module_sum(R.mul, " +
			"                    R.one, " +
			"                    {k:num | k < n}, " +
			"                    λk:num. " +
			"                        module_sum(polynomial_algebra_ring(R, I).mul, " +
			"                            polynomial_algebra_ring(R, I).one, " +
			"                            J, " +
			"                            λj:num. " +
			"                                monoid_pow(polynomial_algebra_ring(R, I).mul, " +
			"                                    polynomial_algebra_ring(R, I).one, " +
			"                                    mask_tap(R, I, J, K, a, c, r, z, j, e(k)), " +
			"                                    y(j, k)), " +
			"                            λi:num. COND(i ∈ I, y(i, k), 0))), " +
			"                R.zero))",
	},
})}

var LabelWordDef = labelWordDefThm{family.Define(registry.DefEntry{
	Name:  "LabelWordDef",
	Key:   "prop_dce9c7e7aded01f8",
	Deps:  []registry.EntryLike{},
	Const: "label_word",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"num → " +
		"(num → num) → " +
		"(num → real) → " +
		"(num → num)",
	Equations: []string{
		"∀E:set(num). ∀V:((num → real) → num → num → num). ∀n:num. ∀e:(num → num). ∀x:(num → real). " +
			"    label_word(E, V, n, e, x) = label_pack(λi:num. COND(i < n, V(x, e(i)), λj:num. 0))",
	},
})}

var MaskedSectorDef = maskedSectorDefThm{family.Define(registry.DefEntry{
	Name: "MaskedSectorDef",
	Key:  "prop_bdf7b0cd3c2cf77b",
	Deps: []registry.EntryLike{
		LabelWordDef,
		MaskCoefficientsDef,
	},
	Const: "masked_sector",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → A) → " +
		"(num → num → real) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I J:set(num). " +
			"∀K:set(num). " +
			"∀a c r:(num → num). " +
			"∀z:(num → num → A). " +
			"∀v:(num → num → real). " +
			"∀n:num. " +
			"∀d:(num → num). " +
			"    masked_sector(R, E, V, I, J, K, a, c, r, z, v, n, d) = " +
			"    site_tensor_of(site_product(R, " +
			"            site_tensor_of(λx:(num → real). " +
			"                    image(λw:(num → num). label_word(E, V, n, w, x), " +
			"                        indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E)), " +
			"                λy:((num → real) → num → num). " +
			"                    COND(y = label_word(E, V, n, (λi:num. 0)), R.one, R.zero)), " +
			"            site_group(R, " +
			"                mask_coefficients(R, I, J, K, a, c, r, z, n, d, (λi:num. 0)), " +
			"                v)).labels, " +
			"        λx:((num → real) → num → num). " +
			"            module_sum(R.add, " +
			"                R.zero, " +
			"                indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E), " +
			"                λe:(num → num). " +
			"                    site_product(R, " +
			"                        site_tensor_of(λx:(num → real). " +
			"                                image(λw:(num → num). label_word(E, V, n, w, x), " +
			"                                    indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E)), " +
			"                            λy:((num → real) → num → num). " +
			"                                COND(y = label_word(E, V, n, e), R.one, R.zero)), " +
			"                        site_group(R, " +
			"                            mask_coefficients(R, I, J, K, a, c, r, z, n, d, e), " +
			"                            v)).coeff(x)))",
	},
})}

var MaskedScoresDef = maskedScoresDefThm{family.Define(registry.DefEntry{
	Name: "MaskedScoresDef",
	Key:  "prop_c513aeddd10eb31f",
	Deps: []registry.EntryLike{
		MaskedSectorDef,
	},
	Const: "masked_scores",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"real → " +
		"set(real)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I J:set(num). " +
			"∀K:set(num). " +
			"∀a c r:(num → num). " +
			"∀z:(num → num → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀t:real. " +
			"    masked_scores(R, H, E, V, I, J, K, a, c, r, z, v, b, t) = " +
			"    {x:real | " +
			"        ∃n:num. ∃d:(num → num). " +
			"            0 < n ∧ " +
			"            site_nonzero(R, masked_sector(R, E, V, I, J, K, a, c, r, z, v, n, d)) ∧ " +
			"            x = " +
			"            (H(masked_sector(R, E, V, I, J, K, a, c, r, z, v, n, d)) + " +
			"                ((Σ_{j∈J} &d(j) * b(j)) - (Σ_{i∈I} &d(i) * b(i))) / t) / " +
			"            &n}",
	},
})}

var MaskBillDef = maskBillDefThm{family.Define(registry.DefEntry{
	Name: "MaskBillDef",
	Key:  "prop_4076ba6bcdffd9af",
	Deps: []registry.EntryLike{
		MaskLayoutDef,
		MaskProfileDef,
		MaskedScoresDef,
	},
	Const: "mask_bill",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → (num → real) → real) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀t u:real. " +
			"    mask_bill(R, H, E, V, B, z, f, t, u) ⇔ " +
			"    ∃I J:set(num). ∃K:set(num). ∃a c r:(num → num). ∃v:(num → num → real). ∃b:(num → real). " +
			"        mask_layout(B, I, J, K, a, c, r, v, b) ∧ " +
			"        (∀l:num. ∀x:(num → real). " +
			"            l ∈ B ∧ vec⟨2⟩(real_of_num(0), x) ⇒ " +
			"            f(l, x) = mask_profile(I, J, K, a, c, r, v, b, l, x)) ∧ " +
			"        (∃M:real. ∀y:real. " +
			"            y ∈ " +
			"            masked_scores(R, H, E, V, I, J, K, a, c, r, z, v, b, t) ∪ " +
			"            masked_scores(R, H, E, V, I, J, K, a, c, r, λl:num. λe:num. R.zero, v, b, t) ⇒ " +
			"            y ≤ M) ∧ " +
			"        u = " +
			"        sup(masked_scores(R, H, E, V, I, J, K, a, c, r, z, v, b, t)) - " +
			"        sup(masked_scores(R, H, E, V, I, J, K, a, c, r, λl:num. λe:num. R.zero, v, b, t))",
	},
})}

var DecompositionReadDef = decompositionReadDefThm{family.Define(registry.DefEntry{
	Name:  "DecompositionReadDef",
	Key:   "prop_6ddc1d7434e51db3",
	Deps:  []registry.EntryLike{},
	Const: "decomposition_read",
	Type: "ring_ops(A) → " +
		"set(A) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"(num → (num → num) → A) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀B:set(A). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀z:(num → (num → num) → A). " +
			"∀g:((num → real) → real). " +
			"    decomposition_read(R, B, E, V, I, J, P, v, b, z, g) ⇔ " +
			"    ∃l:num. " +
			"    ∃m h:(num → num). " +
			"    ∃Y:(num → num → num → (num → num) → A). " +
			"    ∃a:(num → num → num → real). " +
			"    ∃u:(num → num → num → num → real). " +
			"        0 < l ∧ " +
			"        (∀i:num. " +
			"            i < l ⇒ " +
			"            0 < m(i) ∧ " +
			"            (∀e:num. " +
			"                e ∈ E ⇒ " +
			"                z(e) = " +
			"                module_sum(polynomial_algebra_ring(R, I).add, " +
			"                    polynomial_algebra_ring(R, I).zero, " +
			"                    {j:num | j < m(i)}, " +
			"                    λj:num. Y(i, j, e))) ∧ " +
			"            (∀j:num. " +
			"                j < m(i) ⇒ " +
			"                0 < h(num_pair(i, j)) ∧ " +
			"                (∀k:num. " +
			"                    k < h(num_pair(i, j)) ⇒ " +
			"                    available_tap(R, " +
			"                        B, " +
			"                        E, " +
			"                        V, " +
			"                        I, " +
			"                        J, " +
			"                        P, " +
			"                        v, " +
			"                        b, " +
			"                        Y(i, j), " +
			"                        u(i, j, k), " +
			"                        a(i, j, k))))) ∧ " +
			"        (∀x:(num → real). " +
			"            vec⟨2⟩(&0, x) ⇒ " +
			"            ∃i:num. " +
			"                i < l ∧ " +
			"                (∀j:num. " +
			"                    j < m(i) ⇒ " +
			"                    ∃k:num. " +
			"                        k < h(num_pair(i, j)) ∧ " +
			"                        g(x) ≤ dot⟨2⟩(real_add, real_mul, u(i, j, k), x) + a(i, j, k)))",
	},
})}

var MaskLawDef = maskLawDefThm{family.Define(registry.DefEntry{
	Name: "MaskLawDef",
	Key:  "prop_9aa8296f1d10e8a2",
	Deps: []registry.EntryLike{
		DecompositionReadDef,
		MaskProfileDef,
	},
	Const: "mask_law",
	Type:  "ring_ops(A) → (site_tensor(A, num → real) → real) → set(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀H:(site_tensor(A, num → real) → real). ∀B:set(A). " +
			"    mask_law(R, H, B) ⇔ " +
			"    ∀E:set(num). " +
			"    ∀V:((num → real) → num → num → num). " +
			"    ∀I:set(num). " +
			"    ∀J:set(num). " +
			"    ∀s:num. " +
			"    ∀T:(num → (num → num) → A). " +
			"    ∀P:(num → num → (num → num) → A). " +
			"    ∀v:(num → num → real). " +
			"    ∀b:(num → real). " +
			"    ∀c:real. " +
			"    ∀L:set(num). " +
			"    ∀M:set(num). " +
			"    ∀o:num. " +
			"    ∀a:(num → num). " +
			"    ∀z:(num → (num → num) → A). " +
			"    ∀f:((num → real) → real). " +
			"    ∀g:((num → real) → real). " +
			"    ∀u:real. " +
			"        marked_system(R, B, E, V, I, J, s, T, P, v, b, c) ∧ " +
			"        finite(L) ∧ " +
			"        finite(M) ∧ " +
			"        L ∩ M = ∅ ∧ " +
			"        (L ∪ M) ∩ (I ∪ J ∪ {s}) = ∅ ∧ " +
			"        o ∉ L ∪ M ∧ " +
			"        image(a, M) ⊆ L ∪ {o} ∧ " +
			"        o ∈ image(a, M) ∧ " +
			"        (∀i:num. i ∈ L ∪ M ⇒ vec⟨2⟩(&0, v(i))) ∧ " +
			"        (∀i j:num. i ∈ L ∧ j ∈ M ∧ (a(j) = o ∨ a(j) = i) ⇒ b(j) < b(i)) ∧ " +
			"        (∀x:(num → real). " +
			"            vec⟨2⟩(&0, x) ⇒ " +
			"            f(x) = mask_profile(L, M, {o}, λi:num. o, a, λi:num. o, v, b, o, x)) ∧ " +
			"        pl_profile(g) ∧ " +
			"        f(digit_axis(&0)) < g(digit_axis(&0)) ∧ " +
			"        bose_signal(R, B, E, I, z) ∧ " +
			"        decomposition_read(R, B, E, V, I, J, P, v, b, z, g) ∧ " +
			"        marked_pressure(R, H, E, V, I, J, s, T, P, v, b, c, u) ⇒ " +
			"        ∃d w:real. " +
			"            marked_pressure(R, " +
			"                H, " +
			"                {0}, " +
			"                λx:(num → real). λe h:num. 0, " +
			"                L, " +
			"                M, " +
			"                s, " +
			"                λe:num. polynomial_algebra_one(R), " +
			"                λj e:num. " +
			"                    COND(a(j) ∈ L, " +
			"                        polynomial_algebra_var(R, a(j)), " +
			"                        polynomial_algebra_ring(R, L).sub(polynomial_algebra_ring(R, L).zero, " +
			"                            module_sum(polynomial_algebra_ring(R, L).add, " +
			"                                polynomial_algebra_ring(R, L).zero, " +
			"                                L, " +
			"                                polynomial_algebra_var(R)))), " +
			"                v, " +
			"                b, " +
			"                c, " +
			"                d) ∧ " +
			"            marked_pressure(R, " +
			"                H, " +
			"                E, " +
			"                V, " +
			"                I ∪ L, " +
			"                J ∪ M, " +
			"                s, " +
			"                T, " +
			"                λj e:num. " +
			"                    COND(j ∈ M, " +
			"                        COND(a(j) ∈ L, " +
			"                            polynomial_algebra_var(R, a(j)), " +
			"                            polynomial_algebra_ring(R, I ∪ L).sub(z(e), " +
			"                                module_sum(polynomial_algebra_ring(R, I ∪ L).add, " +
			"                                    polynomial_algebra_ring(R, I ∪ L).zero, " +
			"                                    L, " +
			"                                    polynomial_algebra_var(R)))), " +
			"                        P(j, e)), " +
			"                v, " +
			"                b, " +
			"                c, " +
			"                w) ∧ " +
			"            u + d ≤ w ∧ " +
			"            w ≤ u + d + scaled_bose(&1, λx:(num → real). max(f(x) - g(x), &0))",
	},
})}
