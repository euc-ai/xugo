package tensor_tag

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_dwork"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/registry"
)

var DworkEstimate = dworkEstimateThm{family.Add(registry.ProofEntry{
	Name: "DworkEstimate",
	Key:  "prop_cb6b174740b74e1",
	Reading: "The degree j coefficient of exp(u(Z − Zᵖ)) " +
		"has p-adic valuation at least j(p−1)/p² for uᵖ⁻¹ = −p.",
	Deps: []registry.EntryLike{
		formal_dwork.ArtinHasseIntegral,
		number_field_places.ProductFormula,
		finite_field.FrobeniusRingHomomorphism,
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀u:complex.",
		Hypotheses: []string{
			"tag_place(K, v, p, u)",
		},
		Conclusion: "tag_slope(K, " +
			"    v, " +
			"    p, " +
			"    0, " +
			"    tag_phase({0}, " +
			"        u, " +
			"        λa:(num → num). " +
			"            complex_of_real(COND(a = monomial_var(0), &1, &0) - " +
			"                COND(a ∈ monomials({0}) ∧ a(0) = p, &1, &0))))",
	},
		"U01 · §9.2 · Pressure/Tag/Dwork. Factor out the Artin–Hasse exponential at uZ. "+
			"In each remaining exponential indexed by r ≥ 2 bound the factorial valuation by "+
			"k/(p−1) at degree kpʳ. Only finitely many factors affect a given coefficient."),
})}

var FormalPhaseSeries = formalPhaseSeriesThm{family.Add(registry.ProofEntry{
	Name: "FormalPhaseSeries",
	Key:  "prop_add47c03e70e1fc0",
	Reading: "Formal phases on positive-degree arguments multiply under addition. " +
		"Marker valuation bounds survive products, powers and extraction in the other rows.",
	Deps: []registry.EntryLike{
		DworkEstimate,
		formal_dwork.ArtinHasseIntegral,
		formal_composition.FiniteVariableSeries,
		polynomial_algebra.PolynomialAlgebraMulDef,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀u:complex. " +
			"∀I:set(num). " +
			"∀s:num. " +
			"∀X Y W Z:((num → num) → complex).",
		Hypotheses: []string{
			"tag_place(K, v, p, u)",
			"finite(I)",
			"s ∈ I",
			"X ∈ formal_series_ring(field_ring(K), I).carrier",
			"Y ∈ formal_series_ring(field_ring(K), I).carrier",
			"W ∈ formal_series_ring(field_ring(K), I).carrier",
			"Z ∈ formal_series_ring(field_ring(K), I).carrier",
			"X(λi:num. 0) = complex_of_real(&0)",
			"Y(λi:num. 0) = complex_of_real(&0)",
			"tag_slope(K, v, p, s, W)",
			"tag_slope(K, v, p, s, Z)",
		},
		Conclusion: "tag_phase(I, u, formal_series_ring(complex_ring, I).add(X, Y)) = " +
			"formal_series_ring(complex_ring, I).mul(tag_phase(I, u, X), tag_phase(I, u, Y)) ∧ " +
			"tag_slope(K, v, p, s, formal_series_ring(complex_ring, I).mul(W, Z)) ∧ " +
			"(∀j:num. " +
			"    tag_slope(K, " +
			"        v, " +
			"        p, " +
			"        s, " +
			"        monoid_pow(formal_series_ring(complex_ring, I).mul, " +
			"            formal_series_ring(complex_ring, I).one, " +
			"            W, " +
			"            j))) ∧ " +
			"(∀J:set(num). ∀a:(num → num). " +
			"    J ⊆ I ∧ s ∉ J ⇒ tag_slope(K, v, p, s, λb:(num → num). W(λi:num. COND(i ∈ J, a(i), b(i)))))",
	},
		"U31 · Theorem 9.2 · Pressure/Exchange/TagPressure. Truncate at the target total degree "+
			"and use the binomial formula. Each convolution summand has the sum of its marker degrees "+
			"and hence the required valuation. Fixing other coordinates leaves this degree unchanged."),
})}

var RowTapExchange = rowTapExchangeThm{family.Add(registry.ProofEntry{
	Name: "RowTapExchange",
	Key:  "prop_37d914aff3846758",
	Reading: "Row exchange multiplies coefficients by explicit invertible diagonal " +
		"factors. Under a uniform reward bound each leg changes local price per copy " +
		"by arbitrarily little in either direction and preserves geometric price.",
	Deps: []registry.EntryLike{
		FormalPhaseSeries,
		tensor_local_price.IntegralRestriction,
		bose_pressure.SectorComparison,
		bose_pressure.TapRules,
		bose_pressure.RadialBound,
		nat_multiplicity.Legendre,
		real_convex.Jensen,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀w:complex. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀c δ C:real.",
		Hypotheses: []string{
			"tag_place(K, v, p, w)",
			"geom_price(field_ring(K), H)",
			"&0 < c",
			"&0 < δ",
			"&0 ≤ C",
		},
		Conclusion: "(∀I:set(num). ∀x:complex. ∀d:num. ∀r:(num → num). " +
			"    finite(I) ∧ r ∈ monomials(I) ⇒ " +
			"    module_sum(complex_mul, complex_of_real(&1), I, λi:num. tag_coeff(w, r(i))) ≠ " +
			"    complex_of_real(&0) ∧ " +
			"    tag_coeff(w, d) ≠ complex_of_real(&0) ∧ " +
			"    tag_coeff(w, d) * " +
			"    monoid_pow(polynomial_algebra_ring(complex_ring, I).mul, " +
			"        polynomial_algebra_ring(complex_ring, I).one, " +
			"        polynomial_algebra_ring(complex_ring, I).sub(polynomial_algebra_const(complex_ring, x), " +
			"            module_sum(polynomial_algebra_ring(complex_ring, I).add, " +
			"                polynomial_algebra_ring(complex_ring, I).zero, " +
			"                I, " +
			"                polynomial_algebra_var(complex_ring))), " +
			"        d, " +
			"        r) = " +
			"    module_sum(complex_mul, complex_of_real(&1), I, λi:num. tag_coeff(w, r(i))) * " +
			"    COND(iterated_op(λi:num. λj:num. i + j, I, r) ≤ d, " +
			"        monoid_pow(complex_mul, " +
			"            complex_of_real(&1), " +
			"            -complex_of_real(&1), " +
			"            iterated_op(λi:num. λj:num. i + j, I, r)) * " +
			"        tag_coeff(w, d - iterated_op(λi:num. λj:num. i + j, I, r)) * " +
			"        monoid_pow(complex_mul, " +
			"            complex_of_real(&1), " +
			"            x, " +
			"            d - iterated_op(λi:num. λj:num. i + j, I, r)), " +
			"        complex_of_real(&0))) ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃t₀:num. ∀t:num. ∀F:(site_tensor(complex, num → real) → real). " +
			"        t₀ ≤ t ∧ " +
			"        0 < t ∧ " +
			"        local_price(K, v, c / &t, F) ∧ " +
			"        tensor_local_bound(K, v, c / &t, H, F) ⇒ " +
			"        ∀X:site_tensor(complex, num → real). ∀L:set(num → real). ∀a:(num → real). ∀N d:num. " +
			"            a ∈ L ∧ " +
			"            L ⊆ {u:num → real | digit_plane(u)} ∧ " +
			"            site_tensor_on(field_ring(K), L, X) ∧ " +
			"            site_nonzero(field_ring(K), X) ∧ " +
			"            0 < N ∧ " +
			"            X.labels(a) = sector_labels(N, λj:num. d, 0) ∧ " +
			"            δ * &d ≤ &t * &N * (&1 + C * log(&2 + &t)) ⇒ " +
			"            H(tag_diagonal(w, N, X, a)) = H(X) ∧ |F(tag_diagonal(w, N, X, a)) - F(X)| ≤ &N * ε)",
	},
		"U32 · Theorem 9.2 · Pressure/Exchange/TagPressure. Expand the multinomial with "+
			"x equal to the marked signal. Both sides vanish for excessive row degree. Bound "+
			"the valuation of each diagonal entry and its inverse by Legendre and concavity, "+
			"factor out the largest absolute entry and apply integral monotonicity. The "+
			"reward bound makes the resulting logarithmic loss divided by t vanish."),
})}

var PairedRows = pairedRowsThm{family.Add(registry.ProofEntry{
	Name: "PairedRows",
	Key:  "prop_af58cafaa806c663",
	Reading: "Two rows weighted by exp(−wuv) with strict top pieces and " +
		"positive intercept sum have finite geometric pressure. Its excess " +
		"over every admissible local pressure tends uniformly to zero.",
	Deps: []registry.EntryLike{
		tensor_masks.BosePressure,
		DworkEstimate,
		FormalPhaseSeries,
		RowTapExchange,
		formal_composition.FiniteVariableSeries,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀w:complex. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀c:real. " +
			"∀I J:set(num). " +
			"∀u:(num → num → real). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))).",
		Hypotheses: []string{
			"tag_place(K, v, p, w)",
			"geom_price(field_ring(K), H)",
			"&0 < c",
			"tag_pair(I, J, u, T)",
		},
		Conclusion: "(∀t:num. " +
			"    0 < t ⇒ " +
			"    ∃M:real. ∀x:real. " +
			"        x ∈ " +
			"        tag_scores(H, " +
			"            {0}, " +
			"            λX:(num → real). λe:num. λi:num. 0, " +
			"            T, " +
			"            λe:num. " +
			"                tag_phase({0, 1}, " +
			"                    w, " +
			"                    λa:(num → num). " +
			"                        COND(a ∈ monomials({0, 1}) ∧ a(0) = 1 ∧ a(1) = 1, " +
			"                            -complex_of_real(&1), " +
			"                            complex_of_real(&0))), " +
			"            &t) ⇒ " +
			"        x ≤ M) ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃t₀:num. ∀t:num. ∀F:(site_tensor(complex, num → real) → real). " +
			"        t₀ ≤ t ∧ " +
			"        0 < t ∧ " +
			"        local_price(K, v, c / &t, F) ∧ " +
			"        tensor_local_bound(K, v, c / &t, H, F) ⇒ " +
			"        &0 ≤ " +
			"        sup(tag_scores(H, " +
			"                {0}, " +
			"                λX:(num → real). λe:num. λi:num. 0, " +
			"                T, " +
			"                λe:num. " +
			"                    tag_phase({0, 1}, " +
			"                        w, " +
			"                        λa:(num → num). " +
			"                            COND(a ∈ monomials({0, 1}) ∧ a(0) = 1 ∧ a(1) = 1, " +
			"                                -complex_of_real(&1), " +
			"                                complex_of_real(&0))), " +
			"                &t)) - " +
			"        sup(tag_scores(F, " +
			"                {0}, " +
			"                λX:(num → real). λe:num. λi:num. 0, " +
			"                T, " +
			"                λe:num. " +
			"                    tag_phase({0, 1}, " +
			"                        w, " +
			"                        λa:(num → num). " +
			"                            COND(a ∈ monomials({0, 1}) ∧ a(0) = 1 ∧ a(1) = 1, " +
			"                                -complex_of_real(&1), " +
			"                                complex_of_real(&0))), " +
			"                &t)) ∧ " +
			"        sup(tag_scores(H, " +
			"                {0}, " +
			"                λX:(num → real). λe:num. λi:num. 0, " +
			"                T, " +
			"                λe:num. " +
			"                    tag_phase({0, 1}, " +
			"                        w, " +
			"                        λa:(num → num). " +
			"                            COND(a ∈ monomials({0, 1}) ∧ a(0) = 1 ∧ a(1) = 1, " +
			"                                -complex_of_real(&1), " +
			"                                complex_of_real(&0))), " +
			"                &t)) - " +
			"        sup(tag_scores(F, " +
			"                {0}, " +
			"                λX:(num → real). λe:num. λi:num. 0, " +
			"                T, " +
			"                λe:num. " +
			"                    tag_phase({0, 1}, " +
			"                        w, " +
			"                        λa:(num → num). " +
			"                            COND(a ∈ monomials({0, 1}) ∧ a(0) = 1 ∧ a(1) = 1, " +
			"                                -complex_of_real(&1), " +
			"                                complex_of_real(&0))), " +
			"                &t)) ≤ " +
			"        ε)",
	},
		"U03 · Lemma 9.3 · Pressure/Exchange/Paired. Exchange the second row and its "+
			"taps in reverse. The positive sum makes the new tap strictly lower than every "+
			"row it uses. The coordinate forms and one unit-coefficient form preserve all "+
			"bases. Perturb their rewards before applying the diagonal loss bound."),
})}

var CertificateRules = certificateRulesThm{family.Add(registry.ProofEntry{
	Name: "CertificateRules",
	Key:  "prop_227c5eb0dca5d7fe",
	Reading: "The least certificate relation on integral signals admits the five introduction " +
		"rules and induction. Extending the system and decreasing a positive tag preserve certification.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		bose_pressure.SectorComparison,
		tensor_masks.MaskBound,
		bose_pressure.TapRules,
		pl_profiles.LatticeProfile,
		pl_profiles.ProfileConvolution,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T U:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"tag_system(tensor_valuation_ring(K, v), E, V, U)",
			"tag_included(T, U)",
		},
		Conclusion: "tag_rules(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)), " +
			"    m, " +
			"    p, " +
			"    tag_mod_read(tensor_valuation_ring(K, v), E, V, T, p), " +
			"    tag_taps(tensor_valuation_ring(K, v), E, V, T), " +
			"    tag_certificate(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)), " +
			"        m, " +
			"        p, " +
			"        tag_mod_read(tensor_valuation_ring(K, v), E, V, T, p), " +
			"        tag_taps(tensor_valuation_ring(K, v), E, V, T))) ∧ " +
			"(∀C:((num → (num → num) → complex) → num → ((num → real) → real) → bool). " +
			"    tag_rules(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)), " +
			"        m, " +
			"        p, " +
			"        tag_mod_read(tensor_valuation_ring(K, v), E, V, T, p), " +
			"        tag_taps(tensor_valuation_ring(K, v), E, V, T), " +
			"        C) ⇒ " +
			"    ∀x:(num → (num → num) → complex). ∀j:num. ∀f:((num → real) → real). " +
			"        tag_certificate(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)), " +
			"            m, " +
			"            p, " +
			"            tag_mod_read(tensor_valuation_ring(K, v), E, V, T, p), " +
			"            tag_taps(tensor_valuation_ring(K, v), E, V, T), " +
			"            x, " +
			"            j, " +
			"            f) ⇒ " +
			"        C(x, j, f)) ∧ " +
			"(∀x:(num → (num → num) → complex). ∀i j:num. ∀f:((num → real) → real). " +
			"    tag_valid(tensor_valuation_ring(K, v), E, V, T, m, p, x, j, f) ∧ 1 ≤ i ∧ i ≤ j ⇒ " +
			"    tag_valid(tensor_valuation_ring(K, v), E, V, U, m, p, x, i, f))",
	},
		"U22 · Definition 9.1 · Pressure/Tag/Defs. Use polynomial signals on the row set, "+
			"close the available taps under the tap rules, and read modulo pRᵥ. Intersect all "+
			"relations closed under the rules. For a smaller tag at a two-sided node either "+
			"use one factor alone or split the requested tag between the factors."),
})}

var ProgramJoin = programJoinThm{family.Add(registry.ProofEntry{
	Name: "ProgramJoin",
	Key:  "prop_d1e92491cfa0cbd1",
	Reading: "Two virtual programs from a finite-pressure system admit a common extension of cost " +
		"at most the sum. The second program uses fresh rows. Both reads and certificates survive.",
	Deps: []registry.EntryLike{
		CertificateRules,
		tensor_masks.MaskBound,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T U W:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀a b:real. " +
			"∀H:(site_tensor(complex, num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"tag_path(tensor_valuation_ring(K, v), E, V, T, U, a)",
			"tag_path(tensor_valuation_ring(K, v), E, V, T, W, b)",
			"geom_price(field_ring(K), H)",
			"tag_finite(H, E, V, T)",
		},
		Conclusion: "∃Z:prod(set(prod(num, num → real)), " +
			"        set(prod(num → (num → num) → complex, num → real))). " +
			"∃h:(num → num). " +
			"∃d:real. " +
			"    tag_included(U, Z) ∧ " +
			"    tag_finite(H, E, V, Z) ∧ " +
			"    tag_path(tensor_valuation_ring(K, v), E, V, T, Z, d) ∧ " +
			"    d ≤ a + b ∧ " +
			"    (∀i:num. i ∈ tag_rows(T) ⇒ h(i) = i) ∧ " +
			"    (∀i j:num. h(i) = h(j) ⇒ i = j) ∧ " +
			"    image(h, tag_rows(W)) ⊆ tag_rows(Z) ∧ " +
			"    image(h, tag_rows(W) ∖ tag_rows(T)) ∩ tag_rows(U) = ∅ ∧ " +
			"    (∀x:(num → (num → num) → complex). ∀f:((num → real) → real). ∀j:num. " +
			"        (tag_read(tensor_valuation_ring(K, v), E, V, U, x, f) ⇒ " +
			"            tag_read(tensor_valuation_ring(K, v), E, V, Z, x, f)) ∧ " +
			"        (tag_valid(tensor_valuation_ring(K, v), E, V, U, m, p, x, j, f) ⇒ " +
			"            tag_valid(tensor_valuation_ring(K, v), E, V, Z, m, p, x, j, f)) ∧ " +
			"        (tag_read(tensor_valuation_ring(K, v), E, V, W, x, f) ⇒ " +
			"            tag_read(tensor_valuation_ring(K, v), " +
			"                E, " +
			"                V, " +
			"                Z, " +
			"                λe:num. " +
			"                    polynomial_algebra_eval(complex_ring, " +
			"                        polynomial_algebra_ring(complex_ring, tag_rows(Z)), " +
			"                        polynomial_algebra_const(complex_ring), " +
			"                        λi:num. polynomial_algebra_var(complex_ring, h(i)), " +
			"                        x(e)), " +
			"                f)) ∧ " +
			"        (tag_valid(tensor_valuation_ring(K, v), E, V, W, m, p, x, j, f) ⇒ " +
			"            tag_valid(tensor_valuation_ring(K, v), " +
			"                E, " +
			"                V, " +
			"                Z, " +
			"                m, " +
			"                p, " +
			"                λe:num. " +
			"                    polynomial_algebra_eval(complex_ring, " +
			"                        polynomial_algebra_ring(complex_ring, tag_rows(Z)), " +
			"                        polynomial_algebra_const(complex_ring), " +
			"                        λi:num. polynomial_algebra_var(complex_ring, h(i)), " +
			"                        x(e)), " +
			"                j, " +
			"                f)) ∧ " +
			"        (tag_taps(tensor_valuation_ring(K, v), E, V, U, x, f) ⇒ " +
			"            tag_taps(tensor_valuation_ring(K, v), E, V, Z, x, f)) ∧ " +
			"        (tag_valid(tensor_valuation_ring(K, v), E, V, U, m, p, x, j, f) ⇒ " +
			"            tag_valid(tensor_valuation_ring(K, v), E, V, Z, m, p, x, j, f)) ∧ " +
			"        (tag_taps(tensor_valuation_ring(K, v), E, V, W, x, f) ⇒ " +
			"            tag_taps(tensor_valuation_ring(K, v), " +
			"                E, " +
			"                V, " +
			"                Z, " +
			"                λe:num. " +
			"                    polynomial_algebra_eval(complex_ring, " +
			"                        polynomial_algebra_ring(complex_ring, tag_rows(Z)), " +
			"                        polynomial_algebra_const(complex_ring), " +
			"                        λi:num. polynomial_algebra_var(complex_ring, h(i)), " +
			"                        x(e)), " +
			"                f)) ∧ " +
			"        (tag_valid(tensor_valuation_ring(K, v), E, V, W, m, p, x, j, f) ⇒ " +
			"            tag_valid(tensor_valuation_ring(K, v), " +
			"                E, " +
			"                V, " +
			"                Z, " +
			"                m, " +
			"                p, " +
			"                λe:num. " +
			"                    polynomial_algebra_eval(complex_ring, " +
			"                        polynomial_algebra_ring(complex_ring, tag_rows(Z)), " +
			"                        polynomial_algebra_const(complex_ring), " +
			"                        λi:num. polynomial_algebra_var(complex_ring, h(i)), " +
			"                        x(e)), " +
			"                j, " +
			"                f)))",
	},
		"U23 · §10.1 · Activation/Gain/Path. Fix the original rows and inject the new rows of the "+
			"second list away from the first. Transport the tap derivations and verify each actual read "+
			"before adjoining its mask. Sum at fixed scale and use subadditivity of the upper limit."),
})}

var TagPressure = tagPressureThm{family.Add(registry.ProofEntry{
	Name: "TagPressure",
	Key:  "prop_f0590c7918c24a60",
	Reading: "For finitely many simple masks with a strict certificate gap, lowering " +
		"every new intercept by its tag times c(p−1) log p/p² gives a geometric upper " +
		"bound for the initial local pressure up to a uniform vanishing error.",
	Deps: []registry.EntryLike{
		DworkEstimate,
		bose_pressure.SectorComparison,
		tensor_masks.MaskBound,
		CertificateRules,
		bose_pressure.TapRules,
		pl_profiles.LatticeProfile,
		pl_profiles.MatchingTaps,
		pl_profiles.ProfileConvolution,
		PairedRows,
		FormalPhaseSeries,
		RowTapExchange,
		tensor_masks.BosePressure,
		formal_composition.FiniteVariableSeries,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀w:complex. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀c:real. " +
			"∀m:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀N:num. " +
			"∀U W:(num → " +
			"        prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real)))). " +
			"∀x:(num → num → (num → num) → complex). " +
			"∀f g:(num → (num → real) → real). " +
			"∀j:(num → num).",
		Hypotheses: []string{
			"tag_place(K, v, p, w)",
			"geom_price(field_ring(K), H)",
			"&0 < c",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"tag_finite(H, E, V, T)",
			"U(0) = T",
			"W(0) = T",
			"∀i:num. " +
				"    i < N ⇒ " +
				"    tag_at(tensor_valuation_ring(K, v), E, V, T, x(i), λi:num. real_of_num(0)) ∧ " +
				"    tag_valid(tensor_valuation_ring(K, v), E, V, T, m, p, x(i), j(i), g(i)) ∧ " +
				"    (∃δ:real. &0 < δ ∧ (∀X:(num → real). digit_plane(X) ⇒ f(i, X) + δ ≤ g(i, X))) ∧ " +
				"    (∃I J:set(num). ∃a:(num → num). ∃u:(num → num → real). " +
				"        tag_mask(E, U(i), x(i), I, J, a, u, U(i + 1), f(i)) ∧ " +
				"        card(J) = 1 ∧ " +
				"        f(i, λi:num. real_of_num(0)) < &0 ∧ " +
				"        (∃h:((num → real) → real). " +
				"            tag_mask(E, " +
				"                W(i), " +
				"                x(i), " +
				"                I, " +
				"                J, " +
				"                a, " +
				"                λk:num. λl:num. COND(l = 2, u(k, l) - &j(i) * c * tag_unit(p), u(k, l)), " +
				"                W(i + 1), " +
				"                h)))",
		},
		Conclusion: "tag_finite(H, E, V, U(N)) ∧ " +
			"tag_finite(H, E, V, W(N)) ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃t₀:num. ∀t:num. ∀F:(site_tensor(complex, num → real) → real). " +
			"        t₀ ≤ t ∧ " +
			"        0 < t ∧ " +
			"        local_price(K, v, c / &t, F) ∧ " +
			"        tensor_local_bound(K, v, c / &t, H, F) ⇒ " +
			"        sup(tag_scores(F, E, V, U(N), λe:num. formal_series_ring(complex_ring, ∅).one, &t)) ≤ " +
			"        sup(tag_scores(H, E, V, W(N), λe:num. formal_series_ring(complex_ring, ∅).one, &t)) + ε)",
	},
		"U02 · Theorem 9.2 · Pressure/Exchange/TagPressure. Control the rewarded tap degrees before "+
			"exchanging rows. Follow the certificate trees backwards, splitting maxima into masks and "+
			"two-sided products with paired rows. Dwork divisibility cancels the marker charge. Allocate "+
			"the error across the finite tree before choosing a threshold independent of the local price."),
})}

var Envelopes = envelopesThm{family.Add(registry.ProofEntry{
	Name: "Envelopes",
	Key:  "prop_ca85530e6c1fc209",
	Reading: "The uncovered envelope integral bounds the excess of normalized local over " +
		"geometric pressure, uniformly in the local functional. Each mask list pays its own dummy cost.",
	Deps: []registry.EntryLike{
		TagPressure,
		tensor_masks.EnvelopePrinciple,
		pl_profiles.LatticeProfile,
		pl_profiles.ProfileConvolution,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀p:num. " +
			"∀w:complex. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀c:real. " +
			"∀m:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T U W:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀N M A:num. " +
			"∀x y z:(num → num → (num → num) → complex). " +
			"∀f g h:(num → (num → real) → real). " +
			"∀D B:(num → real). " +
			"∀j:(num → num). " +
			"∀ε:real.",
		Hypotheses: []string{
			"tag_place(K, v, p, w)",
			"geom_price(field_ring(K), H)",
			"&0 < c",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"tag_finite(H, E, V, T)",
			"tag_extra(H, V, E, T, U, N, x, f, D)",
			"tag_extra(H, V, E, T, W, M, y, g, B)",
			"∀i:num. " +
				"    i < N ⇒ " +
				"    tag_at(tensor_valuation_ring(K, v), E, V, T, x(i), λi:num. real_of_num(0)) ∧ " +
				"    f(i, λi:num. real_of_num(0)) < &0",
			"∀i:num. " +
				"    i < M ⇒ " +
				"    tag_at(tensor_valuation_ring(K, v), E, V, T, y(i), λi:num. real_of_num(0)) ∧ " +
				"    g(i, λi:num. real_of_num(0)) < &0",
			"∀i:num. i < A ⇒ tag_valid(tensor_valuation_ring(K, v), E, V, T, m, p, z(i), j(i), h(i))",
			"&0 < ε",
		},
		Conclusion: "∃t₀:num. ∀t:num. ∀F:(site_tensor(complex, num → real) → real). " +
			"    t₀ ≤ t ∧ 0 < t ∧ local_price(K, v, c / &t, F) ∧ tensor_local_bound(K, v, c / &t, H, F) ⇒ " +
			"    sup(tag_scores(F, E, V, U, λe:num. formal_series_ring(complex_ring, ∅).one, &t)) - D(t) ≤ " +
			"    sup(tag_scores(H, E, V, W, λe:num. formal_series_ring(complex_ring, ∅).one, &t)) - " +
			"    B(t) + " +
			"    real_sum(image(x, {i:num | i < N}), " +
			"        λY:(num → (num → num) → complex). " +
			"            scaled_bose(&t, " +
			"                λX:(num → real). " +
			"                    max(tag_envelope(N, x, f, Y, X) - " +
			"                        sup({tag_envelope(M, y, g, Y, X)} ∪ " +
			"                            image(λi:num. " +
			"                                    min(h(i, X), " +
			"                                        tag_envelope(M, y, g, Y, X) + &j(i) * c * tag_unit(p)), " +
			"                                {i:num | i < A ∧ z(i) = Y})), " +
			"                        real_of_num(0)))) + " +
			"    ε",
	},
		"U04 · Corollary 9.4 · Pressure/Exchange/Envelope. Cap each certificate by the "+
			"requested profile and the lowered envelope plus its tag allowance. Write the cap "+
			"as a maximum of affine minima and perturb to make the head and gap strict. Apply "+
			"the tag comparison, then remove the perturbation on the region of bounded mass."),
})}
