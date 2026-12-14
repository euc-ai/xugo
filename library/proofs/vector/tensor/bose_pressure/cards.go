package bose_pressure

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/radon_representation"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/greedy_basis_tree"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var SectorComparison = sectorComparisonThm{family.Add(registry.ProofEntry{
	Name: "SectorComparison",
	Key:  "prop_f0c800e1ba4541e1",
	Reading: "The price of a sum of n local images exceeds the source " +
		"price by at most the width of the sites times log n. Subexponential " +
		"image counts therefore have zero cost per copy in the limit.",
	Deps: []registry.EntryLike{
		tensor_local_price.IntegralRestriction,
		tensor_mean_width.PlaneWidth,
		formal_composition.FiniteVariableSeries,
		spectral_prices.PriceSum,
		polynomial_algebra.PolynomialAlgebraMulDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀T U:site_tensor(A, num → real). " +
			"∀X:(num → site_tensor(A, num → real)).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"0 < n",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
			"∀i:num. i < n ⇒ X(i).labels = T.labels ∧ site_restriction(R, S, X(i), U)",
			"∀y:((num → real) → num → num). " +
				"    T.coeff(y) = module_sum(R.add, R.zero, {i:num | i < n}, λi:num. X(i).coeff(y))",
		},
		Conclusion: "H(T) ≤ H(U) + plane_width(S) * log(&n)",
	},
		"R08 · Lemma 7.2 · Pressure/Sector/Comparison. Compare fixed homogeneous blocks "+
			"on N copies, divide by N and then take the upper limit. At finite places use "+
			"integral matrices. Price only nonzero blocks and handle an empty feasible family "+
			"separately. Treat row variables and the marker S coefficientwise using R32."),
})}

var TapRules = tapRulesThm{family.Add(registry.ProofEntry{
	Name: "TapRules",
	Key:  "prop_76b6822d82aa812f",
	Reading: "Adding a duplicate tap, an admissible same-site sum or an admissible " +
		"same-site product preserves Bose pressure under the stated intercept bounds.",
	Deps: []registry.EntryLike{
		SectorComparison,
		pl_profiles.LatticeProfile,
		pl_profiles.MatchingTaps,
		pl_profiles.ProfileConvolution,
		formal_composition.FiniteVariableSeries,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalHom,
		polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀k i j:num.",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(I)",
			"finite(J)",
			"I ∩ J = ∅",
			"∀δ:num. δ ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(δ))",
			"∀η:num. η ∈ J ⇒ P(η) ∈ polynomial_algebra(R, I)",
			"∃M:real. ∀x:real. x ∈ bose_scores(R, H, I, J, P, v, b) ⇒ x ≤ M",
			"k ∉ I ∪ J",
			"i ∈ J",
			"j ∈ J",
			"v(k) = v(i)",
			"v(k) = v(j)",
			"P(k) = P(i) ∧ b(k) ≤ b(i) ∨ " +
				"(P(k) = polynomial_algebra_ring(R, I).add(P(i), P(j)) ∧ b(k) ≤ min(b(i), b(j))) ∨ " +
				"(P(k) = polynomial_algebra_ring(R, I).mul(P(i), P(j)) ∧ b(k) ≤ b(i) + b(j))",
		},
		Conclusion: "bose_pressure(R, H, I, J ∪ {k}, P, v, b) = bose_pressure(R, H, I, J, P, v, b) ∧ " +
			"(∃M:real. ∀x:real. x ∈ bose_scores(R, H, I, J ∪ {k}, P, v, b) ⇒ x ≤ M)",
	},
		"R09 · Lemma 7.4 · Pressure/Bose/TapPL. Substitute coefficients term by term, tracking degree, "+
			"intercept and integrality at finite places. Use G25 for barycentric matching of actual taps. "+
			"G26 supplies closure for general profiles. For infinite series require zero constant terms or "+
			"verify separately that only finitely many terms contribute to each coefficient."),
})}

var RadialBound = radialBoundThm{family.Add(registry.ProofEntry{
	Name: "RadialBound",
	Key:  "prop_44525fc5947fa007",
	Reading: "Scaled Bose integrals of nonnegative profiles supported " +
		"on an annulus increase to the radial integral. A unit projection " +
		"has tail mass at most the reciprocal of the positive threshold.",
	Deps: []registry.EntryLike{
		tensor_mean_width.PlaneWidth,
		bose_measure.BoseMeasure,
		product_coordinates.PlanePolar,
	},
	Build: family.Card(Statement{
		Binders: "∀f:((num → real) → real). ∀s t a:real. ∀u:(num → real).",
		Hypotheses: []string{
			"vec⟨2⟩(real_of_num(0), u)",
			"‖u‖_2 = &1",
			"&0 < a",
			"&0 < s",
			"s ≤ t",
			"continuous_map(euclidean_topology(2), real_topology, f)",
			"∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ⇒ &0 ≤ f(x)",
			"∃r R:real. " +
				"    &0 < r ∧ (∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ∧ (‖x‖_2 ≤ r ∨ R ≤ ‖x‖_2) ⇒ f(x) = &0)",
		},
		Conclusion: "scaled_bose(s, f) ≤ scaled_bose(t, f) ∧ " +
			"scaled_bose(t, f) ≤ radial_cost(f) ∧ " +
			"real_limit_at_pos_infinity(λb:real. scaled_bose(b, f), radial_cost(f)) ∧ " +
			"scaled_bose(t, " +
			"    λx:(num → real). " +
			"        COND(a ≤ dot⟨2⟩(real_add, real_mul, u, x), real_of_num(1), real_of_num(0))) ≤ " +
			"&1 / a",
	},
		"R11 · Lemma 7.7 · Pressure/Measure/Radial. Compute the density in polar "+
			"coordinates. Compare it monotonically with the radial density and integrate "+
			"along a projection. Distinguish the origin from positive thresholds."),
})}

var UniversalIncrement = universalIncrementThm{family.Add(registry.ProofEntry{
	Name: "UniversalIncrement",
	Key:  "prop_935240e7611cd4e7",
	Reading: "For geometric and integral finite-place functionals, adding " +
		"fresh rows and polynomial taps raises marked pressure by at most the " +
		"finite increase for the independent model with the same old linear taps.",
	Deps: []registry.EntryLike{
		TapRules,
	},
	Build: family.Card(
		"(∀R:ring_ops(A). ∀H:(site_tensor(A, num → real) → real). "+
			"    geom_price(R, H) ⇒ increment_law(R, H, R.carrier)) ∧ "+
			"(∀K:field_ops(complex). "+
			"∀p:set(complex). "+
			"∀t:real. "+
			"∀H h:(site_tensor(complex, num → real) → real). "+
			"    nf_host(K) ∧ "+
			"    nf_prime(K, p) ∧ "+
			"    &0 < t ∧ "+
			"    adelic_comparison(H) ∧ "+
			"    local_price(K, p, t, h) ∧ "+
			"    tensor_local_bound(K, p, t, H, h) ⇒ "+
			"    increment_law(field_ring(K), h, tensor_valuation_ring(K, p).carrier))",
		"R10 · Lemma 7.6 · Pressure/Bose/Universal. Keep the marker in the actual weight and extract its "+
			"total coefficient only after multiplying the copies. Form the product of the enlarged model "+
			"with the actual system. Shear independent variables by the genuine signals, use the available "+
			"linear taps to restore old pairs, and transfer the new polynomial taps. Undo the shear in the "+
			"opposite order. Apply additivity with one marked factor, then cancel the finite model pressures."),
})}

var Extrusion = extrusionThm{family.Add(registry.ProofEntry{
	Name: "Extrusion",
	Key:  "prop_eb0a6e62da8431df",
	Reading: "Translating and extending a system of r rows by an affine piece " +
		"raises its geometric pressure by exactly r times the single-wire hinge integral.",
	Deps: []registry.EntryLike{
		UniversalIncrement,
		tensor_spectrum_geometry.JointMotion,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀L:(num → num → A). " +
			"∀a:(num → real). " +
			"∀c:real. " +
			"∀r:(num → num).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(I)",
			"finite(J)",
			"I ∩ J = ∅",
			"∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(i))",
			"∀j:num. j ∈ J ⇒ P(j) ∈ polynomial_algebra(R, I)",
			"∀j i:num. j ∈ J ∧ i ∈ I ⇒ L(j, i) ∈ R.carrier ∧ (L(j, i) ≠ R.zero ⇒ b(j) < b(i))",
			"P = λj:num. row_tap(R, I, L(j))",
			"vec⟨2⟩(real_of_num(0), a)",
			"c < &0",
			"injective_on(I ∪ J, r)",
			"image(r, I ∪ J) ∩ (I ∪ J) = ∅",
			"∀j:num. " +
				"    j ∈ I ∪ J ⇒ " +
				"    v(r(j)) = vec_add(real_add, v(j), a) ∧ " +
				"    b(r(j)) = b(j) + c ∧ " +
				"    L(r(j)) = COND(j ∈ I, λi:num. COND(i = j, R.one, R.zero), L(j))",
		},
		Conclusion: "bose_pressure(R, H, I, J ∪ image(r, I ∪ J), λj:num. row_tap(R, I, L(j)), v, b) = " +
			"bose_pressure(R, H, I, J, P, v, b) + " +
			"&card(I) * " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), " +
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λx:(num → real). max(dot⟨2⟩(real_add, real_mul, a, x) + c, &0))",
	},
		"R12 · Lemma 7.9 · Pressure/Mask/ProofExtrusion. Use joint convexity for the upper bound. Repeat "+
			"the translation and compare successive marginal increases to obtain the matching lower bound."),
})}

var ProfileMajorant = profileMajorantThm{family.Add(registry.ProofEntry{
	Name: "ProfileMajorant",
	Key:  "prop_a47e7cd59bdcf42e",
	Reading: "The infimum of R(h)−R(Z) over majorants h−Z of a compactly " +
		"supported function is finite, monotone and sublinear. It agrees " +
		"with R on allowed profiles and with −R on negative hinge sums.",
	Deps: []registry.EntryLike{
		TapRules,
		Extrusion,
	},
	Build: family.Card(Statement{
		Binders: "∀V C Z:set((num → real) → real). ∀R:(((num → real) → real) → real).",
		Hypotheses: []string{
			"(λx:(num → real). real_of_num(0)) ∈ Z",
			"Z ⊆ C",
			"C ⊆ V",
			"R(λx:(num → real). real_of_num(0)) = &0",
			"∀f g:((num → real) → real). ∀a:real. f ∈ V ∧ g ∈ V ⇒ (λx:(num → real). a * f(x) + g(x)) ∈ V",
			"∀f g:((num → real) → real). ∀a:real. " +
				"    f ∈ C ∧ g ∈ C ∧ &0 ≤ a ⇒ " +
				"    (λx:(num → real). a * f(x) + g(x)) ∈ C ∧ " +
				"    R(λx:(num → real). a * f(x) + g(x)) ≤ a * R(f) + R(g)",
			"∀f g:((num → real) → real). ∀a:real. " +
				"    f ∈ Z ∧ g ∈ Z ∧ &0 ≤ a ⇒ (λx:(num → real). a * f(x) + g(x)) ∈ Z",
			"∀f g:((num → real) → real). f ∈ C ∧ g ∈ C ∧ (∀x:(num → real). f(x) ≤ g(x)) ⇒ R(f) ≤ R(g)",
			"∀h z:((num → real) → real). h ∈ C ∧ z ∈ Z ⇒ R(λx:(num → real). h(x) + z(x)) = R(h) + R(z)",
			"∀f:((num → real) → real). " +
				"    f ∈ V ⇒ ∃z:((num → real) → real). z ∈ Z ∧ (∀x:(num → real). |f(x)| ≤ z(x))",
		},
		Conclusion: "(∀h z:((num → real) → real). " +
			"    h ∈ C ∧ z ∈ Z ⇒ " +
			"    majorant_value(C, Z, R, h) = R(h) ∧ " +
			"    majorant_value(C, Z, R, λx:(num → real). -z(x)) = -R(z)) ∧ " +
			"(∀f g:((num → real) → real). ∀a:real. " +
			"    f ∈ V ∧ g ∈ V ∧ &0 ≤ a ⇒ " +
			"    majorant_value(C, Z, R, λx:(num → real). a * f(x) + g(x)) ≤ " +
			"    a * majorant_value(C, Z, R, f) + majorant_value(C, Z, R, g) ∧ " +
			"    ((∀x:(num → real). f(x) ≤ g(x)) ⇒ majorant_value(C, Z, R, f) ≤ majorant_value(C, Z, R, g)))",
	},
		"R21 · §7 · Pressure/Measure/Sandwich. Homogenize the affine pieces on the closed "+
			"upper hemisphere with its north pole removed. Strict intercepts make profiles vanish "+
			"near the pole. Bound the function and its negative by finite hinge sums covering the "+
			"compact support. Use the extrusion identity R(h+Z)=R(h)+R(Z) for equality."),
})}

var SupportingMeasure = supportingMeasureThm{family.Add(registry.ProofEntry{
	Name: "SupportingMeasure",
	Key:  "prop_2d8b5b489a4a450",
	Reading: "For each fixed profile h a positive measure on the punctured plane " +
		"integrates h to its prescribed value and agrees with the Bose measure on every hinge.",
	Deps: []registry.EntryLike{
		ProfileMajorant,
		radon_representation.PositiveExtension,
		radon_representation.RadonRepresentation,
		bose_measure.BoseMeasure,
	},
	Build: family.Card(Statement{
		Binders: "∀V C Z:set((num → real) → real). " +
			"∀R:(((num → real) → real) → real). " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"(λx:(num → real). real_of_num(0)) ∈ Z",
			"Z ⊆ C",
			"C ⊆ V",
			"R(λx:(num → real). real_of_num(0)) = &0",
			"∀δ g:((num → real) → real). ∀a:real. δ ∈ V ∧ g ∈ V ⇒ (λx:(num → real). a * δ(x) + g(x)) ∈ V",
			"∀δ g:((num → real) → real). ∀a:real. " +
				"    δ ∈ C ∧ g ∈ C ∧ &0 ≤ a ⇒ " +
				"    (λx:(num → real). a * δ(x) + g(x)) ∈ C ∧ " +
				"    R(λx:(num → real). a * δ(x) + g(x)) ≤ a * R(δ) + R(g)",
			"∀δ g:((num → real) → real). ∀a:real. " +
				"    δ ∈ Z ∧ g ∈ Z ∧ &0 ≤ a ⇒ (λx:(num → real). a * δ(x) + g(x)) ∈ Z",
			"∀δ g:((num → real) → real). δ ∈ C ∧ g ∈ C ∧ (∀x:(num → real). δ(x) ≤ g(x)) ⇒ R(δ) ≤ R(g)",
			"∀h z:((num → real) → real). h ∈ C ∧ z ∈ Z ⇒ R(λx:(num → real). h(x) + z(x)) = R(h) + R(z)",
			"∀δ:((num → real) → real). " +
				"    δ ∈ V ⇒ ∃z:((num → real) → real). z ∈ Z ∧ (∀x:(num → real). |δ(x)| ≤ z(x))",
			"f ∈ C",
			"∀h:((num → real) → real). " +
				"    h ∈ C ⇒ " +
				"    continuous_map(euclidean_topology(2), real_topology, h) ∧ " +
				"    (∀x:(num → real). ¬vec⟨2⟩(real_of_num(0), x) ⇒ h(x) = &0)",
			"∀v:(num → real). ∀a:real. " +
				"    vec⟨2⟩(real_of_num(0), v) ∧ &0 < a ⇒ " +
				"    (λx:(num → real). " +
				"        COND(vec⟨2⟩(real_of_num(0), x), max(dot⟨2⟩(real_add, real_mul, v, x) - a, &0), &0)) ∈ " +
				"    Z ∧ " +
				"    R(λx:(num → real). " +
				"            COND(vec⟨2⟩(real_of_num(0), x), " +
				"                max(dot⟨2⟩(real_add, real_mul, v, x) - a, &0), " +
				"                &0)) = " +
				"    measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
				"        borel_sets(subtopology(euclidean_topology(2), " +
				"                {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
				"        bose_mass, " +
				"        λx:(num → real). max(dot⟨2⟩(real_add, real_mul, v, x) - a, &0))",
			"∀h:((num → real) → real). " +
				"    h ∈ C ⇒ ∃r K:real. &0 < r ∧ (∀x:(num → real). |h(x)| ≤ K * max(‖x‖_2 - r, &0))",
		},
		Conclusion: "∃m:(set(num → real) → extended_nonneg_real). " +
			"    bose_hinges(m) ∧ " +
			"    real_integrable({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), " +
			"                {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"        m, " +
			"        f) ∧ " +
			"    R(f) = " +
			"    measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), " +
			"                {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"        m, " +
			"        λx:(num → real). f(x))",
	},
		"R22 · §7 · Pressure/Measure/Sandwich. Choose a dominated functional attaining the "+
			"majorant at h. Fix the hinge values with positive and negative hinge sums and represent "+
			"the functional by a measure. Send thresholds to infinity in both coordinate directions to "+
			"exclude equatorial mass. Weight by the last coordinate v and push forward by (u,v) ↦ u/v."),
})}

var ScalarPressure = scalarPressureThm{family.Add(registry.ProofEntry{
	Name: "ScalarPressure",
	Key:  "prop_4db69f4043ea178c",
	Reading: "With each tap intercept strictly below the row it uses, scalar pressure is the Bose " +
		"integral of the affine maximum minus its row baseline. The row intercept may be nonpositive.",
	Deps: []registry.EntryLike{
		Extrusion,
		RadialBound,
		SupportingMeasure,
		bose_measure.HingeUniqueness,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀L:(num → num → A). " +
			"∀i:num.",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(I)",
			"finite(J)",
			"I ∩ J = ∅",
			"∀δ:num. δ ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(δ))",
			"∀j:num. j ∈ J ⇒ P(j) ∈ polynomial_algebra(R, I)",
			"∀j δ:num. j ∈ J ∧ δ ∈ I ⇒ L(j, δ) ∈ R.carrier ∧ (L(j, δ) ≠ R.zero ⇒ b(j) < b(δ))",
			"P = λj:num. row_tap(R, I, L(j))",
			"I = {i}",
			"∀j:num. j ∈ J ⇒ L(j, i) ≠ R.zero",
		},
		Conclusion: "(∃M:real. ∀x:real. x ∈ bose_scores(R, H, I, J, P, v, b) ⇒ x ≤ M) ∧ " +
			"bose_pressure(R, H, I, J, P, v, b) = " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), " +
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λx:(num → real). " +
			"        sup({dot⟨2⟩(real_add, real_mul, v(j), x) + b(j):real | j:num | j ∈ I ∪ J}) - " +
			"        (dot⟨2⟩(real_add, real_mul, v(i), x) + b(i)))",
	},
		"R13 · Lemma 7.10 · Pressure/Mask/ProofScalar. Choose a supporting measure "+
			"for the given profile by R22. P17 identifies it uniquely from all hinge "+
			"integrals. Undo translation and restore the row baseline. This avoids any "+
			"assumption that a planar profile decomposes into a finite sum of hinges."),
})}

var GeometricBose = geometricBoseThm{family.Add(registry.ProofEntry{
	Name: "GeometricBose",
	Key:  "prop_7c716039c1629ad4",
	Reading: "Geometric multirow Bose pressure equals the integral " +
		"of the pointwise maximum basis weight minus the row baseline.",
	Deps: []registry.EntryLike{
		ScalarPressure,
		UniversalIncrement,
		Extrusion,
		greedy_basis_tree.ThresholdBasis,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀L:(num → num → A).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(I)",
			"finite(J)",
			"I ∩ J = ∅",
			"∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(i))",
			"∀j:num. j ∈ J ⇒ P(j) ∈ polynomial_algebra(R, I)",
			"∀j i:num. j ∈ J ∧ i ∈ I ⇒ L(j, i) ∈ R.carrier ∧ (L(j, i) ≠ R.zero ⇒ b(j) < b(i))",
			"P = λj:num. row_tap(R, I, L(j))",
		},
		Conclusion: "(∃M:real. ∀x:real. x ∈ bose_scores(R, H, I, J, P, v, b) ⇒ x ≤ M) ∧ " +
			"bose_pressure(R, H, I, J, P, v, b) = " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), " +
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λx:(num → real). basis_surplus(R, I, J, L, v, b, x))",
	},
		"R23 · §7 · Pressure/Mask/ProofInsertion. Insert linear forms one by one and use "+
			"the greedy threshold-rank formula to compute each increment. Correct the downward "+
			"bends of minima with positive parts of affine differences. Apply scalar pressure "+
			"and extrusion to match the bounds. Resolve tied intercepts by continuity."),
})}
