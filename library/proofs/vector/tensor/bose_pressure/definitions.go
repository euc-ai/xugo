package bose_pressure

import (
	"github.com/euc-ai/xugo/library/registry"
)

var RadialCostDef = radialCostDefThm{family.Define(registry.DefEntry{
	Name:  "RadialCostDef",
	Key:   "prop_50c2fea1ef19d258",
	Deps:  []registry.EntryLike{},
	Const: "radial_cost",
	Type:  "((num → real) → real) → real",
	Equations: []string{
		"∀f:((num → real) → real). " +
			"    radial_cost(f) = " +
			"    half_arc(λu:(num → real). " +
			"            lebesgue_integral(λr:real. COND(&0 < r, f(λi:num. r * u(i)) / r ^ 2, &0)))",
	},
})}

var ScaledBoseDef = scaledBoseDefThm{family.Define(registry.DefEntry{
	Name:  "ScaledBoseDef",
	Key:   "prop_43ab13d9b08f33e4",
	Deps:  []registry.EntryLike{},
	Const: "scaled_bose",
	Type:  "real → ((num → real) → real) → real",
	Equations: []string{
		"∀t:real. ∀f:((num → real) → real). " +
			"    scaled_bose(t, f) = " +
			"    measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), " +
			"                {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"        bose_mass, " +
			"        λx:(num → real). f(λi:num. t * x(i))) / " +
			"    t",
	},
})}

var SectorLabelsDef = sectorLabelsDefThm{family.Define(registry.DefEntry{
	Name:  "SectorLabelsDef",
	Key:   "prop_e19e8d516731f2f9",
	Deps:  []registry.EntryLike{},
	Const: "sector_labels",
	Type:  "num → (num → num) → num → set(num → num)",
	Equations: []string{
		"∀n:num. ∀d:(num → num). ∀i:num. " +
			"    sector_labels(n, d, i) = {x:num → num | (∀k:num. n ≤ k ⇒ x(k) = 0) ∧ (Σ_{k<n} x(k)) = d(i)}",
	},
})}

var BoseSectorDef = boseSectorDefThm{family.Define(registry.DefEntry{
	Name: "BoseSectorDef",
	Key:  "prop_ea931e2c297662cd",
	Deps: []registry.EntryLike{
		SectorLabelsDef,
	},
	Const: "bose_sector",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → (num → num) → A) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). ∀I J:set(num). ∀P:(num → (num → num) → A). ∀n:num. ∀d:(num → num). " +
			"    bose_sector(R, I, J, P, n, d) = " +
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
			"                                    P(j), " +
			"                                    y(j, k)), " +
			"                            λi:num. COND(i ∈ I, y(i, k), 0))), " +
			"                R.zero))",
	},
})}

var BoseScoresDef = boseScoresDefThm{family.Define(registry.DefEntry{
	Name: "BoseScoresDef",
	Key:  "prop_3589c6e32db862a4",
	Deps: []registry.EntryLike{
		BoseSectorDef,
	},
	Const: "bose_scores",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"set(real)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"    bose_scores(R, H, I, J, P, v, b) = " +
			"    {x:real | " +
			"        ∃n:num. ∃d:(num → num). " +
			"            0 < n ∧ " +
			"            site_nonzero(R, bose_sector(R, I, J, P, n, d)) ∧ " +
			"            x = " +
			"            (H(site_group(R, bose_sector(R, I, J, P, n, d), v)) + " +
			"                (Σ_{j∈J} &d(j) * b(j)) - " +
			"                (Σ_{i∈I} &d(i) * b(i))) / " +
			"            &n}",
	},
})}

var BosePressureDef = bosePressureDefThm{family.Define(registry.DefEntry{
	Name: "BosePressureDef",
	Key:  "prop_7e32bfc7ec9f738",
	Deps: []registry.EntryLike{
		BoseScoresDef,
	},
	Const: "bose_pressure",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"    bose_pressure(R, H, I, J, P, v, b) = sup(bose_scores(R, H, I, J, P, v, b))",
	},
})}

var RowTapDef = rowTapDefThm{family.Define(registry.DefEntry{
	Name:  "RowTapDef",
	Key:   "prop_40381f56404a62a6",
	Deps:  []registry.EntryLike{},
	Const: "row_tap",
	Type:  "ring_ops(A) → set(num) → (num → A) → ((num → num) → A)",
	Equations: []string{
		"∀R:ring_ops(A). ∀I:set(num). ∀c:(num → A). " +
			"    row_tap(R, I, c) = " +
			"    module_sum(polynomial_algebra_ring(R, I).add, " +
			"        polynomial_algebra_ring(R, I).zero, " +
			"        I, " +
			"        λi:num. " +
			"            polynomial_algebra_ring(R, I).mul(polynomial_algebra_const(R, c(i)), " +
			"                polynomial_algebra_var(R, i)))",
	},
})}

var RowBasisDef = rowBasisDefThm{family.Define(registry.DefEntry{
	Name:  "RowBasisDef",
	Key:   "prop_ee17119270852487",
	Deps:  []registry.EntryLike{},
	Const: "row_basis",
	Type:  "ring_ops(A) → set(num) → set(num) → (num → num → A) → set(num) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀I J:set(num). ∀L:(num → num → A). ∀B:set(num). " +
			"    row_basis(R, I, J, L, B) ⇔ " +
			"    B ⊆ I ∪ J ∧ " +
			"    card(B) = card(I) ∧ " +
			"    (∀x:(num → A). " +
			"        image(x, I) ⊆ R.carrier ∧ " +
			"        (∀i:num. i ∈ B ∩ I ⇒ x(i) = R.zero) ∧ " +
			"        (∀j:num. " +
			"            j ∈ B ∩ J ⇒ module_sum(R.add, R.zero, I, λi:num. R.mul(L(j, i), x(i))) = R.zero) ⇒ " +
			"        ∀i:num. i ∈ I ⇒ x(i) = R.zero)",
	},
})}

var BasisSurplusDef = basisSurplusDefThm{family.Define(registry.DefEntry{
	Name: "BasisSurplusDef",
	Key:  "prop_429bbd8cc8fa652b",
	Deps: []registry.EntryLike{
		RowBasisDef,
	},
	Const: "basis_surplus",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀I J:set(num). " +
			"∀L:(num → num → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀x:(num → real). " +
			"    basis_surplus(R, I, J, L, v, b, x) = " +
			"    sup({(Σ_{j∈B} (dot⟨2⟩(real_add, real_mul, v(j), x) + b(j))):real | " +
			"            B:set(num) | " +
			"            row_basis(R, I, J, L, B)}) - " +
			"    (Σ_{i∈I} (dot⟨2⟩(real_add, real_mul, v(i), x) + b(i)))",
	},
})}

var MajorantValueDef = majorantValueDefThm{family.Define(registry.DefEntry{
	Name:  "MajorantValueDef",
	Key:   "prop_b324b00b543d57ef",
	Deps:  []registry.EntryLike{},
	Const: "majorant_value",
	Type: "set((num → real) → real) → " +
		"set((num → real) → real) → " +
		"(((num → real) → real) → real) → " +
		"((num → real) → real) → " +
		"real",
	Equations: []string{
		"∀C Z:set((num → real) → real). ∀R:(((num → real) → real) → real). ∀f:((num → real) → real). " +
			"    majorant_value(C, Z, R, f) = " +
			"    inf({b:real | " +
			"            ∃h z:((num → real) → real). " +
			"                h ∈ C ∧ z ∈ Z ∧ (∀x:(num → real). f(x) ≤ h(x) - z(x)) ∧ b = R(h) - R(z)})",
	},
})}

var BoseSignalDef = boseSignalDefThm{family.Define(registry.DefEntry{
	Name:  "BoseSignalDef",
	Key:   "prop_a82b69564842416e",
	Deps:  []registry.EntryLike{},
	Const: "bose_signal",
	Type:  "ring_ops(A) → set(A) → set(num) → set(num) → (num → (num → num) → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀B:set(A). ∀E:set(num). ∀I:set(num). ∀z:(num → (num → num) → A). " +
			"    bose_signal(R, B, E, I, z) ⇔ " +
			"    ∀e:num. e ∈ E ⇒ z(e) ∈ polynomial_algebra_ring(R, I).carrier ∧ image(z(e), 𝕌) ⊆ B",
	},
})}

var BoseWordDef = boseWordDefThm{family.Define(registry.DefEntry{
	Name:  "BoseWordDef",
	Key:   "prop_2b0eacf868d2ff88",
	Deps:  []registry.EntryLike{},
	Const: "bose_word",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"num → " +
		"(num → num) → " +
		"(num → real) → " +
		"(num → num)",
	Equations: []string{
		"∀E:set(num). ∀V:((num → real) → num → num → num). ∀n:num. ∀e:(num → num). ∀x:(num → real). " +
			"    bose_word(E, V, n, e, x) = label_pack(λi:num. COND(i < n, V(x, e(i)), λj:num. 0))",
	},
})}

var MarkedCoefficientsDef = markedCoefficientsDefThm{family.Define(registry.DefEntry{
	Name: "MarkedCoefficientsDef",
	Key:  "prop_469d16045c72967e",
	Deps: []registry.EntryLike{
		SectorLabelsDef,
	},
	Const: "marked_coefficients",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → num → (num → num) → A) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(A, num)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀s:num. " +
			"∀T:(num → (num → num) → A). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀n:num. " +
			"∀d:(num → num). " +
			"∀k:num. " +
			"∀e:(num → num). " +
			"    marked_coefficients(R, I, J, s, T, P, n, d, k, e) = " +
			"    site_tensor_of(λi:num. COND(i ∈ I ∪ J, sector_labels(n, d, i), {λh:num. 0}), " +
			"        λy:(num → num → num). " +
			"            COND(y ∈ indexed_functions(I ∪ J, λi:num. λh:num. 0, sector_labels(n, d)), " +
			"                module_sum(R.add, " +
			"                    R.zero, " +
			"                    sector_labels(n, λi:num. k, 0), " +
			"                    λu:(num → num). " +
			"                        module_sum(R.mul, " +
			"                            R.one, " +
			"                            {h:num | h < n}, " +
			"                            λh:num. " +
			"                                formal_series_ring(R, I ∪ {s}).mul(T(e(h)), " +
			"                                    module_sum(formal_series_ring(R, I ∪ {s}).mul, " +
			"                                        formal_series_ring(R, I ∪ {s}).one, " +
			"                                        J, " +
			"                                        λj:num. " +
			"                                            monoid_pow(formal_series_ring(R, I ∪ {s}).mul, " +
			"                                                formal_series_ring(R, I ∪ {s}).one, " +
			"                                                P(j, e(h)), " +
			"                                                y(j, h))), " +
			"                                    λi:num. COND(i = s, u(h), COND(i ∈ I, y(i, h), 0))))), " +
			"                R.zero))",
	},
})}

var AvailableTapDef = availableTapDefThm{family.Define(registry.DefEntry{
	Name:  "AvailableTapDef",
	Key:   "prop_66464161f298f019",
	Deps:  []registry.EntryLike{},
	Const: "available_tap",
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
		"(num → real) → " +
		"real → " +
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
			"∀Z:(num → (num → num) → A). " +
			"∀X:(num → real). " +
			"∀a:real. " +
			"    available_tap(R, B, E, V, I, J, P, v, b, Z, X, a) ⇔ " +
			"    ∀D:((num → (num → num) → A) → (num → real) → real → bool). " +
			"        (∀j:num. j ∈ J ⇒ D(P(j), v(j), b(j))) ∧ " +
			"        (∀i:num. i ∈ I ⇒ D(λe:num. polynomial_algebra_var(R, i), v(i), b(i))) ∧ " +
			"        (∀x:(num → real). ∀z:(num → A). " +
			"            vec⟨2⟩(&0, x) ∧ image(z, E) ⊆ B ∧ decodes_signal(E, V, z, {x}) ⇒ " +
			"            D(λe:num. polynomial_algebra_const(R, z(e)), x, &0)) ∧ " +
			"        (∀y z:(num → (num → num) → A). ∀x u:(num → real). ∀a₁ d l:real. ∀h:A. " +
			"            D(y, x, a₁) ⇒ " +
			"            (d ≤ a₁ ⇒ D(y, x, d)) ∧ " +
			"            ((∀e:num. e ∈ E ⇒ y(e) = z(e)) ⇒ D(z, x, a₁)) ∧ " +
			"            (h ∈ B ⇒ " +
			"                D(λe:num. " +
			"                        polynomial_algebra_ring(R, I).mul(polynomial_algebra_const(R, h), " +
			"                            y(e)), " +
			"                    x, " +
			"                    a₁)) ∧ " +
			"            (D(z, x, a₁) ⇒ D(λe:num. polynomial_algebra_ring(R, I).add(y(e), z(e)), x, a₁)) ∧ " +
			"            (D(z, x, d) ⇒ " +
			"                D(λe:num. polynomial_algebra_ring(R, I).mul(y(e), z(e)), x, a₁ + d)) ∧ " +
			"            (D(y, u, d) ∧ &0 ≤ l ∧ l ≤ &1 ⇒ " +
			"                D(y, λi:num. l * x(i) + (&1 - l) * u(i), l * a₁ + (&1 - l) * d))) ⇒ " +
			"        D(Z, X, a)",
	},
})}

var MarkedSystemDef = markedSystemDefThm{family.Define(registry.DefEntry{
	Name: "MarkedSystemDef",
	Key:  "prop_2b29755bccd76bee",
	Deps: []registry.EntryLike{
		BoseSignalDef,
	},
	Const: "marked_system",
	Type: "ring_ops(A) → " +
		"set(A) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀B:set(A). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀s:num. " +
			"∀T:(num → (num → num) → A). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀c:real. " +
			"    marked_system(R, B, E, V, I, J, s, T, P, v, b, c) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    finite(I) ∧ " +
			"    finite(J) ∧ " +
			"    I ∩ J = ∅ ∧ " +
			"    s ∉ I ∪ J ∧ " +
			"    (∀e:num. e ∈ E ⇒ T(e) ∈ formal_series_ring(R, I ∪ {s}).carrier ∧ T(e, λi:num. 0) = R.one) ∧ " +
			"    (∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(&0, v(i))) ∧ " +
			"    (∀j:num. j ∈ J ⇒ bose_signal(R, B, E, I, P(j)))",
	},
})}

var MarkedSectorDef = markedSectorDefThm{family.Define(registry.DefEntry{
	Name: "MarkedSectorDef",
	Key:  "prop_5248a55a39d1f4df",
	Deps: []registry.EntryLike{
		BoseWordDef,
		MarkedCoefficientsDef,
	},
	Const: "marked_sector",
	Type: "ring_ops(A) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → num → (num → num) → A) → " +
		"(num → num → real) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀s:num. " +
			"∀T:(num → (num → num) → A). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀n:num. " +
			"∀d:(num → num). " +
			"∀k:num. " +
			"    marked_sector(R, E, V, I, J, s, T, P, v, n, d, k) = " +
			"    site_tensor_of(site_product(R, " +
			"            site_tensor_of(λx:(num → real). " +
			"                    image(λw:(num → num). bose_word(E, V, n, w, x), " +
			"                        indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E)), " +
			"                λy:((num → real) → num → num). " +
			"                    COND(y = bose_word(E, V, n, (λi:num. 0)), R.one, R.zero)), " +
			"            site_group(R, " +
			"                marked_coefficients(R, I, J, s, T, P, n, d, k, (λi:num. 0)), " +
			"                v)).labels, " +
			"        λx:((num → real) → num → num). " +
			"            module_sum(R.add, " +
			"                R.zero, " +
			"                indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E), " +
			"                λe:(num → num). " +
			"                    site_product(R, " +
			"                        site_tensor_of(λx:(num → real). " +
			"                                image(λw:(num → num). bose_word(E, V, n, w, x), " +
			"                                    indexed_functions({i:num | i < n}, λi:num. 0, λi:num. E)), " +
			"                            λy:((num → real) → num → num). " +
			"                                COND(y = bose_word(E, V, n, e), R.one, R.zero)), " +
			"                        site_group(R, " +
			"                            marked_coefficients(R, I, J, s, T, P, n, d, k, e), " +
			"                            v)).coeff(x)))",
	},
})}

var MarkedRateDef = markedRateDefThm{family.Define(registry.DefEntry{
	Name: "MarkedRateDef",
	Key:  "prop_e25467b33f9bb251",
	Deps: []registry.EntryLike{
		MarkedSectorDef,
	},
	Const: "marked_rate",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀s:num. " +
			"∀T:(num → (num → num) → A). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀c:real. " +
			"∀x:real. " +
			"    marked_rate(R, H, E, V, I, J, s, T, P, v, b, c, x) ⇔ " +
			"    ∃M:num. ∀N:num. ∃n k:num. ∃d:(num → num). " +
			"        N < n ∧ " +
			"        k ≤ M * n ∧ " +
			"        (∀i:num. i ∈ I ∪ J ⇒ d(i) ≤ M * n) ∧ " +
			"        site_nonzero(R, marked_sector(R, E, V, I, J, s, T, P, v, n, d, k)) ∧ " +
			"        &n * x ≤ " +
			"        H(marked_sector(R, E, V, I, J, s, T, P, v, n, d, k)) + " +
			"        &k * c + " +
			"        (Σ_{j∈J} &d(j) * b(j)) - " +
			"        (Σ_{i∈I} &d(i) * b(i))",
	},
})}

var MarkedPressureDef = markedPressureDefThm{family.Define(registry.DefEntry{
	Name: "MarkedPressureDef",
	Key:  "prop_dc74010d9be497d4",
	Deps: []registry.EntryLike{
		MarkedRateDef,
	},
	Const: "marked_pressure",
	Type: "ring_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → num → (num → num) → A) → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀s:num. " +
			"∀T:(num → (num → num) → A). " +
			"∀P:(num → num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀c:real. " +
			"∀u:real. " +
			"    marked_pressure(R, H, E, V, I, J, s, T, P, v, b, c, u) ⇔ " +
			"    (∀x:real. marked_rate(R, H, E, V, I, J, s, T, P, v, b, c, x) ⇒ x ≤ u) ∧ " +
			"    (∀x:real. x < u ⇒ marked_rate(R, H, E, V, I, J, s, T, P, v, b, c, x))",
	},
})}

var IncrementLawDef = incrementLawDefThm{family.Define(registry.DefEntry{
	Name: "IncrementLawDef",
	Key:  "prop_45b88b392ced72cb",
	Deps: []registry.EntryLike{
		AvailableTapDef,
		BoseSignalDef,
		MarkedPressureDef,
		MarkedSystemDef,
		RowTapDef,
	},
	Const: "increment_law",
	Type:  "ring_ops(A) → (site_tensor(A, num → real) → real) → set(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀H:(site_tensor(A, num → real) → real). ∀B:set(A). " +
			"    increment_law(R, H, B) ⇔ " +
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
			"    ∀U:set(num). " +
			"    ∀N:set(num). " +
			"    ∀Z:(num → num → (num → num) → A). " +
			"    ∀F:(num → num → A). " +
			"    ∀Q:(num → (num → num) → A). " +
			"    ∀u:real. " +
			"    ∀a:real. " +
			"    ∀d:real. " +
			"        marked_system(R, B, E, V, I, J, s, T, P, v, b, c) ∧ " +
			"        finite(L) ∧ " +
			"        L ∩ (I ∪ J ∪ {s}) = ∅ ∧ " +
			"        finite(M) ∧ " +
			"        M ∩ (I ∪ J ∪ {s} ∪ L) = ∅ ∧ " +
			"        finite(U) ∧ " +
			"        U ∩ (I ∪ J ∪ {s} ∪ L ∪ M) = ∅ ∧ " +
			"        finite(N) ∧ " +
			"        N ∩ (I ∪ J ∪ {s} ∪ L ∪ M ∪ U) = ∅ ∧ " +
			"        (∀i:num. i ∈ L ∪ M ∪ U ∪ N ⇒ vec⟨2⟩(&0, v(i))) ∧ " +
			"        (∀i:num. " +
			"            i ∈ L ⇒ " +
			"            bose_signal(R, B, E, I, Z(i)) ∧ " +
			"            available_tap(R, B, E, V, I, J, P, v, b, Z(i), v(i), b(i))) ∧ " +
			"        (∀j:num. " +
			"            j ∈ M ⇒ " +
			"            image(F(j), L) ⊆ B ∧ " +
			"            available_tap(R, " +
			"                B, " +
			"                E, " +
			"                V, " +
			"                I, " +
			"                J, " +
			"                P, " +
			"                v, " +
			"                b, " +
			"                λe:num. " +
			"                    polynomial_algebra_eval(R, " +
			"                        polynomial_algebra_ring(R, I ∪ U), " +
			"                        polynomial_algebra_const(R), " +
			"                        λi:num. COND(i ∈ L, Z(i, e), polynomial_algebra_var(R, i)), " +
			"                        row_tap(R, L, F(j))), " +
			"                v(j), " +
			"                b(j))) ∧ " +
			"        (∀j:num. " +
			"            j ∈ N ⇒ Q(j) ∈ polynomial_algebra_ring(R, L ∪ U).carrier ∧ image(Q(j), 𝕌) ⊆ B) ∧ " +
			"        marked_pressure(R, H, E, V, I, J, s, T, P, v, b, c, u) ∧ " +
			"        marked_pressure(R, " +
			"            H, " +
			"            {0}, " +
			"            λx:(num → real). λe h:num. 0, " +
			"            L, " +
			"            M, " +
			"            s, " +
			"            λe:num. polynomial_algebra_one(R), " +
			"            λj e:num. row_tap(R, L, F(j)), " +
			"            v, " +
			"            b, " +
			"            c, " +
			"            a) ∧ " +
			"        marked_pressure(R, " +
			"            H, " +
			"            {0}, " +
			"            λx:(num → real). λe h:num. 0, " +
			"            L ∪ U, " +
			"            M ∪ N, " +
			"            s, " +
			"            λe:num. polynomial_algebra_one(R), " +
			"            λj e:num. COND(j ∈ N, Q(j), row_tap(R, L, F(j))), " +
			"            v, " +
			"            b, " +
			"            c, " +
			"            d) ⇒ " +
			"        ∃w:real. " +
			"            marked_pressure(R, " +
			"                H, " +
			"                E, " +
			"                V, " +
			"                I ∪ U, " +
			"                J ∪ N, " +
			"                s, " +
			"                T, " +
			"                λj e:num. " +
			"                    COND(j ∈ N, " +
			"                        polynomial_algebra_eval(R, " +
			"                            polynomial_algebra_ring(R, I ∪ U), " +
			"                            polynomial_algebra_const(R), " +
			"                            λi:num. COND(i ∈ L, Z(i, e), polynomial_algebra_var(R, i)), " +
			"                            Q(j)), " +
			"                        P(j, e)), " +
			"                v, " +
			"                b, " +
			"                c, " +
			"                w) ∧ " +
			"            w + a ≤ u + d",
	},
})}
