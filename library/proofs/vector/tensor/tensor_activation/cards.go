package tensor_activation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/smooth_average"
	"github.com/euc-ai/xugo/library/proofs/probability/entropy_budget"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tag"
	"github.com/euc-ai/xugo/library/registry"
)

var SectorBounds = sectorBoundsThm{family.Add(registry.ProofEntry{
	Name: "SectorBounds",
	Key:  "prop_c4c6484a1e632fa3",
	Reading: "Near-optimal sectors have bounded normalized degrees. At cutoff d " +
		"each limiting activation lies between zero and the head degree, itself at " +
		"most 1/d. The archimedean charge remains valid with arbitrary later sensors.",
	Deps: []registry.EntryLike{
		bose_pressure.SectorComparison,
		bose_pressure.RadialBound,
		tensor_masks.MaskBound,
		entropy_budget.EntropyBudget,
		tensor_masks.EnvelopePrinciple,
		real_sequences.BolzanoWeierstrass,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x d h:(num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"centered_labels(E, V)",
			"sensor_data(K, E, S, x)",
			"∀j:num. j ∈ sensor_rows(S) ⇒ sensor_cut(S, x, j, d(j)) ∧ sensor_width(K, E, S, j, h(j))",
		},
		Conclusion: "(∃C:real. ∀t N:num. ∀D:(num → num). " +
			"    sensor_near(H, E, V, S, x, t, N, D, &1) ⇒ real_sum(fst(S), λi:num. &D(i)) ≤ C * &(t * N)) ∧ " +
			"(∀t N:(num → num). ∀D:(num → num → num). ∀k a:(num → real). " +
			"    sensor_limit(H, E, V, S, x, t, N, D, k, a) ⇒ " +
			"    (∀j:num. j ∈ sensor_rows(S) ⇒ &0 ≤ k(j) ∧ k(j) ≤ a(j) ∧ a(j) ≤ &1 / d(j)) ∧ " +
			"    (∀l:num. ∃B:set(num → real). " +
			"        site_tensor_on(nf_integers(K), B, sensor_sector(E, V, S, x, N(l), D(l)))) ∧ " +
			"    (∀u:(complex → complex). ∀ε:real. " +
			"        u ∈ nf_embeddings(K) ∧ &0 < ε ⇒ " +
			"        ∃M:num. ∀l:num. ∀B:set(num → real). " +
			"            M ≤ l ∧ site_tensor_on(nf_integers(K), B, sensor_sector(E, V, S, x, N(l), D(l))) ⇒ " +
			"            log(tensor_arch_norm(B, sensor_sector(E, V, S, x, N(l), D(l)), u)) / " +
			"            &(t(l) * N(l)) ≤ " +
			"            real_sum(sensor_rows(S), λj:num. entropy_cost(a(j), h(j), k(j))) + ε)) ∧ " +
			"sensor_charged(K, H, E, V, S, x, real_sum(sensor_rows(S), λj:num. (h(j) + &4) / d(j)))",
	},
		"U07 · Lemma 11.1 · Activation/Arch/Word. Raise all head intercepts slightly. Together "+
			"the actual increment and the dummy correction vanish below the cutoff, so the tail "+
			"controls the head degree. Bound the other taps using the strict row maximum. Apply "+
			"Vandermonde to the binomial factors and charge the Euclidean norm at every embedding."),
})}

var PressureLimsup = pressureLimsupThm{family.Add(registry.ProofEntry{
	Name: "PressureLimsup",
	Key:  "prop_5ee5967db82607bf",
	Reading: "Pressure normalized at each scale is bounded. Its upper limit is " +
		"monotone, locally Lipschitz and convex under simultaneous translations " +
		"within each sensor. A realizing subsequence has convergent sector degrees.",
	Deps: []registry.EntryLike{
		tensor_masks.MaskBound,
		tensor_masks.EnvelopePrinciple,
		bose_pressure.RadialBound,
		SectorBounds,
		real_sequences.RealLimsupDef,
		real_sequences.TailSupConvergesToLimsup,
		real_sequences.BolzanoWeierstrass,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"centered_labels(E, V)",
			"sensor_data(K, E, S, x)",
		},
		Conclusion: "(∃M:real. ∀t:num. 0 < t ⇒ |sensor_net(H, E, V, S, x, t)| ≤ M) ∧ " +
			"(∃t N:(num → num). ∃D:(num → num → num). ∃k a:(num → real). " +
			"    sensor_limit(H, E, V, S, x, t, N, D, k, a) ∧ " +
			"    (λl:num. sensor_net(H, E, V, S, x, t(l))) ⟶ sensor_bar(H, E, V, S, x)) ∧ " +
			"(∃δ C:real. " +
			"    &0 < δ ∧ " +
			"    (∀y z:(num → real). " +
			"        sensor_gap(S, x, y) < δ ∧ sensor_gap(S, x, z) < δ ⇒ " +
			"        sensor_data(K, E, S, y) ∧ " +
			"        |sensor_bar(H, E, V, S, y) - sensor_bar(H, E, V, S, z)| ≤ C * sensor_gap(S, y, z))) ∧ " +
			"(∀y:(num → real). " +
			"    sensor_data(K, E, S, y) ⇒ " +
			"    ((∀i:num. i ∈ fst(S) ⇒ x(i) ≤ y(i)) ⇒ " +
			"        sensor_bar(H, E, V, S, x) ≤ sensor_bar(H, E, V, S, y)) ∧ " +
			"    ((∀i:num. i ∈ fst(S) ⇒ x(i) - y(i) = x(sensor_row(S, i)) - y(sensor_row(S, i))) ⇒ " +
			"        ∀t:real. " +
			"            &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            sensor_bar(H, E, V, S, λi:num. t * x(i) + (&1 - t) * y(i)) ≤ " +
			"            t * sensor_bar(H, E, V, S, x) + (&1 - t) * sensor_bar(H, E, V, S, y)))",
	},
		"U29 · §11 · Activation/Gain/Global. Use the envelope estimate on a common compact "+
			"interval. The dummy pressure stays fixed under synchronized translations, so the "+
			"sector supremum and upper limit preserve convexity there. Approach the upper limit "+
			"at the base point and extract a common subsequence for the finitely many degrees."),
})}

var ActiveBox = activeBoxThm{family.Add(registry.ProofEntry{
	Name: "ActiveBox",
	Key:  "prop_507a8dbc743c5c81",
	Reading: "An open intercept box preserves inactivity and the given open covers of active " +
		"sets. Outside those covers a maximizing facet over a nonnegative tent has a uniform " +
		"gap. Inactive coordinates, including row intercepts, leave normalized pressure unchanged.",
	Deps: []registry.EntryLike{
		tensor_masks.EnvelopePrinciple,
		tensor_masks.MaskBound,
		pl_profiles.LatticeProfile,
		PressureLimsup,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x:(num → real). " +
			"∀O:(num → set(real)).",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"centered_labels(E, V)",
			"sensor_data(K, E, S, x)",
			"∀i:num. i ∈ fst(S) ⇒ O(i) ∈ real_topology ∧ (∀s:real. sensor_active(S, x, i, s) ⇒ s ∈ O(i))",
		},
		Conclusion: "∃δ g:real. " +
			"    &0 < δ ∧ " +
			"    &0 < g ∧ " +
			"    (∀y:(num → real). ∀i:num. ∀s:real. " +
			"        sensor_gap(S, x, y) < δ ∧ i ∈ fst(S) ⇒ " +
			"        sensor_data(K, E, S, y) ∧ " +
			"        (sensor_active(S, y, i, s) ⇒ sensor_live(S, x, i) ∧ s ∈ O(i)) ∧ " +
			"        (&0 ≤ sensor_tent(S, y, sensor_row(S, i), s) ∧ " +
			"            s ∉ O(i) ∧ " +
			"            sensor_slope(S, i) * s + y(i) = " +
			"            sensor_clause(S, y, sensor_row(S, i), &0 < sensor_slope(S, i), s) ⇒ " +
			"            sensor_tent(S, y, sensor_row(S, i), s) + g ≤ sensor_slope(S, i) * s + y(i))) ∧ " +
			"    (∀y z:(num → real). " +
			"        sensor_gap(S, x, y) < δ ∧ " +
			"        sensor_gap(S, x, z) < δ ∧ " +
			"        (∀i:num. sensor_live(S, x, i) ⇒ y(i) = z(i)) ⇒ " +
			"        sensor_bar(H, E, V, S, y) = sensor_bar(H, E, V, S, z))",
	},
		"U28 · §11 · Activation/Gain/Perturb. Use the slope signs to confine nearby active "+
			"sets to a common compact interval. Closedness and compactness give the gap. If the "+
			"positive part changed along an inactive coordinate, the facet would become active "+
			"somewhere on the segment. Compare envelopes with separate dummy corrections."),
})}

var LocalShifts = localShiftsThm{family.Add(registry.ProofEntry{
	Name: "LocalShifts",
	Key:  "prop_3b73108e158e43b3",
	Reading: "On each inner box one step bound works for all local downward " +
		"shifts. Their weighted pressure differences are controlled by the " +
		"simultaneous upward difference and the old and new archimedean charges.",
	Deps: []registry.EntryLike{
		tensor_tag.Envelopes,
		SectorBounds,
		entropy_budget.EntropyBudget,
		tensor_masks.BosePressure,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		PressureLimsup,
		ActiveBox,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀m:num. " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"∀U h f:real. " +
			"∀d:(num → real).",
		Hypotheses: []string{
			"sensor_install(K, H, E, V, S, x, J, m, L, a, U, h, f, d)",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀r:real. " +
			"        &0 < r ∧ r < δ ⇒ " +
			"        ∃b:real. " +
			"            &0 < b ∧ " +
			"            (∀y:(num → real). " +
			"                sensor_gap(S, x, y) ≤ r ∧ (∀i:num. i ∉ J ⇒ y(i) = x(i)) ⇒ " +
			"                ∃k:real. " +
			"                    &0 ≤ k ∧ " +
			"                    (∀η:real. " +
			"                        &0 < η ∧ η < b ⇒ " +
			"                        real_sum(L, " +
			"                            λv:set(complex). " +
			"                                nf_weight(K, v) * " +
			"                                (sensor_bar(H, E, V, S, y) - " +
			"                                    sensor_bar(H, " +
			"                                        E, " +
			"                                        V, " +
			"                                        S, " +
			"                                        λi:num. " +
			"                                            COND(i ∈ J, " +
			"                                                y(i) - η * sensor_direction(K, a, v, i), " +
			"                                                y(i))))) ≤ " +
			"                        η * (f * k + sensor_error(S, J, U, h, f, d)) ∧ " +
			"                        η * k ≤ " +
			"                        sensor_bar(H, E, V, S, λi:num. COND(i ∈ J, y(i) + η, y(i))) - " +
			"                        sensor_bar(H, E, V, S, y) ∧ " +
			"                        real_sum(L, " +
			"                            λv:set(complex). " +
			"                                nf_weight(K, v) * " +
			"                                (sensor_bar(H, E, V, S, y) - " +
			"                                    sensor_bar(H, " +
			"                                        E, " +
			"                                        V, " +
			"                                        S, " +
			"                                        λi:num. " +
			"                                            COND(i ∈ J, " +
			"                                                y(i) - η * sensor_direction(K, a, v, i), " +
			"                                                y(i))))) ≤ " +
			"                        f * " +
			"                        (sensor_bar(H, E, V, S, λi:num. COND(i ∈ J, y(i) + η, y(i))) - " +
			"                            sensor_bar(H, E, V, S, y)) + " +
			"                        η * sensor_error(S, J, U, h, f, d))))",
	},
		"U19 · §11 · Activation/Gain/Global. Take the same near-optimal sectors at the base point "+
			"for all places. Adjoin the phase roots and specialize the adelic comparison supplied by the "+
			"sensor installation to the resulting test. Keep its given geometric price for every shift. "+
			"Combine virtual programs, take the upper limit and then remove program costs. Feasibility "+
			"after an upward shift eliminates the limiting total activation without differentiating."),
})}

var AveragedActivation = averagedActivationThm{family.Add(registry.ProofEntry{
	Name: "AveragedActivation",
	Key:  "prop_82872fcde0b4588a",
	Reading: "A smooth probability kernel above the center gives a pressure " +
		"gradient with nonnegative components, zero on inactive facets, and a " +
		"weighted gain bounded by the height term plus the archimedean charge.",
	Deps: []registry.EntryLike{
		LocalShifts,
		smooth_average.SmoothAverage,
		entropy_budget.EntropyBudget,
		tensor_masks.EnvelopePrinciple,
		ActiveBox,
		product_coordinates.LinearChange,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀m:num. " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"∀U h f:real. " +
			"∀d:(num → real). " +
			"∀N:num. " +
			"∀ε:real.",
		Hypotheses: []string{
			"sensor_install(K, H, E, V, S, x, J, m, L, a, U, h, f, d)",
			"∀i:num. i ∈ J ⇒ i < N",
			"&0 < ε",
		},
		Conclusion: "∃φ B:((num → real) → real). ∃b:(num → real). " +
			"    vec_smooth_on⟨N⟩({u:num → real | vec⟨N⟩(real_of_num(0), u)}, φ) ∧ " +
			"    vec_compactly_supported_in⟨N⟩( " +
			"        {z:num → real | vec⟨N⟩(real_of_num(0), z) ∧ (∀i:num. i < N ⇒ &0 < z(i) ∧ z(i) < ε)}, " +
			"        φ) ∧ " +
			"    (∀z:(num → real). &0 ≤ φ(z)) ∧ " +
			"    measure_integral({u:num → real | vec⟨N⟩(real_of_num(0), u)}, " +
			"        borel_sets(euclidean_topology(N)), " +
			"        product_lebesgue(N), " +
			"        φ) = " +
			"    &1 ∧ " +
			"    (∀y:(num → real). " +
			"        B(y) = " +
			"        measure_integral({u:num → real | vec⟨N⟩(real_of_num(0), u)}, " +
			"            borel_sets(euclidean_topology(N)), " +
			"            product_lebesgue(N), " +
			"            λz:(num → real). " +
			"                φ(z) * " +
			"                sensor_bar(H, E, V, S, λi:num. COND(i ∈ J, x(i) + z(i) + y(i), x(i))))) ∧ " +
			"    (∀i:num. " +
			"        i ∈ J ⇒ " +
			"        partial_derivative_at(B, i, λi:num. real_of_num(0), b(i)) ∧ " +
			"        &0 ≤ b(i) ∧ " +
			"        (¬sensor_live(S, x, i) ⇒ b(i) = &0)) ∧ " +
			"    real_sum(J, λi:num. b(i) * sensor_gain(K, L, a, i)) ≤ " +
			"    f * real_sum(J, b) + sensor_error(S, J, U, h, f, d)",
	},
		"U08 · Theorem 11.2 · Activation/Gain/Variation. Choose compact support inside the common step "+
			"box, integrate the finite differences, then translate the kernel. Bounded first derivatives "+
			"dominate its difference quotients. Monotonicity and local constancy give the signs and zeros."),
})}

var Surplus = surplusThm{family.Add(registry.ProofEntry{
	Name: "Surplus",
	Key:  "prop_cddf8a608e6aa0bd",
	Reading: "If each active facet gains at least f + r, then r times the pressure " +
		"increase is at most the peak excess bound times the archimedean error.",
	Deps: []registry.EntryLike{
		AveragedActivation,
		entropy_budget.EntropyBudget,
		tensor_masks.MaskBound,
		PressureLimsup,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀x:(num → real). " +
			"∀J:set(num). " +
			"∀m:num. " +
			"∀L:set(set(complex)). " +
			"∀a:(set(complex) → num → num). " +
			"∀U h f:real. " +
			"∀d:(num → real). " +
			"∀r b:real.",
		Hypotheses: []string{
			"sensor_install(K, H, E, V, S, x, J, m, L, a, U, h, f, d)",
			"&0 < r",
			"&0 ≤ b",
			"∀i:num. i ∈ J ∧ sensor_live(S, x, i) ⇒ f + r ≤ sensor_gain(K, L, a, i)",
			"∀i:num. i ∈ sensor_rows(sensor_part(S, J)) ⇒ sensor_peak(K, E, V, S, x, J, i, b)",
		},
		Conclusion: "r * " +
			"(sensor_bar(H, E, V, S, x) - sensor_bar(H, E, V, sensor_part(S, fst(S) ∖ J), x)) ≤ " +
			"b * sensor_error(S, J, U, h, f, d)",
	},
		"U09 · Corollary 11.3 · Activation/Gain/Global. Lower each whole sensor by "+
			"its peak excess over a previous read. Its dummy stays fixed and the "+
			"endpoint costs nothing. Use the convex secant estimate in the averaged "+
			"gradient inequality and let the enlargement of the peak bounds go to zero."),
})}
