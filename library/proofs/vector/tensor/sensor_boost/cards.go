package sensor_boost

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/probability/entropy_budget"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_transfer"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_activation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tag"
	"github.com/euc-ai/xugo/library/registry"
)

var LowExpense = lowExpenseThm{family.Add(registry.ProofEntry{
	Name: "LowExpense",
	Key:  "prop_7a1bb4af8132c587",
	Reading: "At every sufficiently large scale low tents cover a common " +
		"logarithmic neighborhood of all low bands. Their pressure costs at most the " +
		"low charge plus n and their reusable archimedean charge is at most nm²b⁶⁰.",
	Deps: []registry.EntryLike{
		tensor_activation.SectorBounds,
		tensor_masks.MaskBound,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q j:num. " +
			"∀c:real. " +
			"∀C:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"adelic_comparison(H)",
			"nat_prime(q)",
		},
		Conclusion: "eventually_scale(q, " +
			"    j, " +
			"    c, " +
			"    λb:num. " +
			"    λm:num. " +
			"    λL:set(prod(real, real)). " +
			"    λI:set(prod(real, real)). " +
			"    λW:set(prod(real, real)). " +
			"    ∀n:num. " +
			"    ∀E:set(num). " +
			"    ∀V:((num → real) → num → num → num). " +
			"    ∀D:set(num). " +
			"    ∀x:(num → num → complex). " +
			"    ∀h t v:(num → real). " +
			"    ∀U:(num → set(num → real)). " +
			"    ∀B:(num → set(prod(real, real))). " +
			"    ∀y:(num → num → complex). " +
			"        admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ⇒ " +
			"        ∃S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"        ∃z:(num → real). " +
			"        ∃ρ:real. " +
			"            sensor_seed(K, H, q, b, m, n, E, V, D, x, v, U, B, S, z, ρ))",
	},
		"U10 · Lemma 12.1 · Activation/Low/Statement. Use fine logarithmic nets and narrow "+
			"tents majorizing each requested slope. Compare their envelopes with support functions "+
			"of the held sites. Raise all tents on each signal together to bound activation by the "+
			"angular budget, then absorb the binomial entropy in the spare factor b¹⁰."),
})}

var Eligible = eligibleThm{family.Add(registry.ProofEntry{
	Name: "Eligible",
	Key:  "prop_da86b4385a67e8eb",
	Reading: "At an eligible unramified place, each conjugated output admits one tag-m certificate " +
		"strictly above 3s/4 on the entire compact target after a program of arbitrarily small cost.",
	Deps: []registry.EntryLike{
		spectral_transfer.Transfer,
		number_field_places.FrobeniusWeight,
		tensor_tag.CertificateRules,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q C b m:num. " +
			"∀I:set(prod(real, real)). " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀D:set(num). " +
			"∀x:(num → num → complex). " +
			"∀h t v:(num → real). " +
			"∀U:(num → set(num → real)). " +
			"∀B:(num → set(prod(real, real))). " +
			"∀y:(num → num → complex). " +
			"∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀z:(num → real). " +
			"∀ρ:real. " +
			"∀g:permutation(complex). " +
			"∀p a:num. " +
			"∀P:set(complex). " +
			"∀A:set(real).",
		Hypotheses: []string{
			"nf_galois(K)",
			"nat_prime(q)",
			"nat_prime(p)",
			"q ≠ p",
			"1 ≤ m",
			"m < p",
			"a < n",
			"g ∈ nf_group(K).carrier",
			"nf_unramified(K, p)",
			"P ∈ nf_above(K, p)",
			"∀u:complex. " +
				"    u ∈ nf_integers(K).carrier ⇒ " +
				"    permutation_map(nf_group(K).inv(g), u) - " +
				"    monoid_pow(complex_mul, complex_of_real(&1), u, p) ∈ " +
				"    P",
			"admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y)",
			"sensor_data(K, E, S, z)",
			"sensor_low(S, z, D, x, v, B, ρ)",
			"compact_in(real_topology, A)",
			"∀s:real. s ∈ A ⇒ sensor_eligible(I, p, ρ, s)",
		},
		Conclusion: "sensor_wide(K, P, E, V, S, z, m, p, λe:num. permutation_map(g, y(a, e)), A)",
	},
		"U11 · Lemma 12.2 · Activation/High/Eligible. Divide all momenta by the target "+
			"horizontal coordinate. Use the same fundamental-band representative for every low "+
			"signal. The inverse Frobenius congruence turns its neighborhood read into the required "+
			"first tag. Apply transfer to the full inverse image of the compact interval set."),
})}

var HistoryCharge = historyChargeThm{family.Add(registry.ProofEntry{
	Name: "HistoryCharge",
	Key:  "prop_88f5371f8fca9c98",
	Reading: "Each finite history has an archimedean charge before the next " +
		"scale is chosen. An installation updates the charge by the cutoff sum " +
		"and bounds the difference of the two normalized pressure limits per lane.",
	Deps: []registry.EntryLike{
		tensor_activation.SectorBounds,
		tensor_activation.Surplus,
		entropy_budget.EntropyBudget,
		tensor_activation.PressureLimsup,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"∀y:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"adelic_comparison(H)",
			"centered_labels(E, V)",
			"sensor_data(K, E, B, y)",
			"0 < n",
		},
		Conclusion: "(∃U:real. sensor_charged(K, H, E, V, B, y, U)) ∧ " +
			"(∀U:real. " +
			"    sensor_charged(K, H, E, V, B, y, U) ⇒ " +
			"    ∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"    ∀x:(num → real). " +
			"    ∀J:set(num). " +
			"    ∀m:num. " +
			"    ∀L:set(set(complex)). " +
			"    ∀a:(set(complex) → num → num). " +
			"    ∀h:real. " +
			"    ∀d:(num → real). " +
			"    ∀l b σ M:real. " +
			"        &0 < l ∧ " +
			"        &0 ≤ b ∧ " +
			"        &2 ≤ σ ∧ " +
			"        &card(sensor_rows(sensor_part(S, J))) ≤ &n * M ∧ " +
			"        sensor_extends(B, y, S, x) ∧ " +
			"        fst(S) ∖ fst(B) = J ∧ " +
			"        sensor_install(K, H, E, V, S, x, J, m, L, a, U, h, h + σ / &2, d) ∧ " +
			"        (∀i:num. i ∈ J ∧ sensor_live(S, x, i) ⇒ h + σ ≤ sensor_gain(K, L, a, i)) ∧ " +
			"        (∀i:num. " +
			"            i ∈ sensor_rows(sensor_part(S, J)) ⇒ " +
			"            l / &2 ≤ d(i) ∧ sensor_peak(K, E, V, S, x, J, i, b)) ⇒ " +
			"        sensor_charged(K, " +
			"            H, " +
			"            E, " +
			"            V, " +
			"            S, " +
			"            x, " +
			"            U + real_sum(sensor_rows(sensor_part(S, J)), λi:num. (h + &4) / d(i))) ∧ " +
			"        (sensor_bar(H, E, V, S, x) - sensor_bar(H, E, V, B, y)) / &n ≤ " +
			"        b * (U / &n) + &8 * exp(-(σ / &2)) * M * b / l)",
	},
		"U24 · §12 · Activation/High/Install. Sum the old entropy costs under arbitrary extensions. "+
			"For new rows add (h + 4)/d. Apply surplus with f = h + σ/2 and use at most nM rows of cutoff "+
			"at least l/2. Divide the pressure difference by n without adding the old charge a second time."),
})}

var FirstBatch = firstBatchThm{family.Add(registry.ProofEntry{
	Name: "FirstBatch",
	Key:  "prop_f2db8d80598de364",
	Reading: "Install the first high batches together at the rescaled interval centers. " +
		"Their half-depth cores are disjoint and retain a uniform positive radius. Pressure " +
		"rises by at most n and the extended history carries its next charge.",
	Deps: []registry.EntryLike{
		tensor_activation.Surplus,
		LowExpense,
		Eligible,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		HistoryCharge,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q j:num. " +
			"∀c:real. " +
			"∀C:num. " +
			"∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
			"adelic_comparison(H)",
			"nat_prime(q)",
			"g ∈ nf_group(K).carrier",
		},
		Conclusion: "∃R:real. " +
			"    &0 < R ∧ " +
			"    R < log(&2) ∧ " +
			"    (∀r:real. " +
			"        &0 < r ∧ r ≤ R ⇒ " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"            ∀n:num. " +
			"            ∀E:set(num). " +
			"            ∀V:((num → real) → num → num → num). " +
			"            ∀D:set(num). " +
			"            ∀x:(num → num → complex). " +
			"            ∀h t v:(num → real). " +
			"            ∀U:(num → set(num → real)). " +
			"            ∀B:(num → set(prod(real, real))). " +
			"            ∀y:(num → num → complex). " +
			"            ∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"            ∀z:(num → real). " +
			"            ∀ρ:real. " +
			"                admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"                sensor_seed(K, H, q, b, m, n, E, V, D, x, v, U, B, S, z, ρ) ∧ " +
			"                prime_excess_at(K, q, b, m, I, W, g) ⇒ " +
			"                ∃T:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"                ∃u:(num → real). " +
			"                ∃A:real. " +
			"                ∃F:set(real). " +
			"                    sensor_data(K, E, T, u) ∧ " +
			"                    sensor_extends(S, z, T, u) ∧ " +
			"                    sensor_charged(K, H, E, V, T, u, A) ∧ " +
			"                    sensor_bar(H, E, V, T, u) ≤ sensor_bar(H, E, V, S, z) + &n ∧ " +
			"                    sensor_cores(T, u, n, g, y, b, m, &1 / &2, r, F) ∧ " +
			"                    card(F) = card(W) ∧ " +
			"                    (∀i:prod(real, real). " +
			"                        i ∈ W ⇒ real_sqrt(fst(i) * snd(i)) / (&m ^ 2 * &b ^ 100) ∈ F)))",
	},
		"U12 · §12.2 · Activation/High/Seed. Choose each active set short enough to keep the "+
			"selected dilation eligible. Prime excess at tag m leaves b/2 beyond height. Apply "+
			"the history inequality over the whole scale range of ratio b². The seed term is at "+
			"most b⁻³⁹ and the exponentially small remainder absorbs the logarithmic batch count."),
})}

var CoreGrowth = coreGrowthThm{family.Add(registry.ProofEntry{
	Name: "CoreGrowth",
	Key:  "prop_6eb89425760fe944",
	Reading: "For a fixed charged history of separated cores, all sufficiently small scales admit a " +
		"batch with gain at least m log(q)/d − 1 + r times the core count divided by 2d. From " +
		"half-depth cores obtain ⌈C₀ log m⌉ disjoint fifth-depth cores for at most n additional pressure.",
	Deps: []registry.EntryLike{
		FirstBatch,
		tensor_activation.Surplus,
		number_field_places.Places,
		Eligible,
		number_field_places.FrobeniusWeight,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		HistoryCharge,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q j:num. " +
			"∀c:real. " +
			"∀C:num. " +
			"∀g:permutation(complex). " +
			"∀C₀:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"adelic_comparison(H)",
			"nat_prime(q)",
			"g ∈ nf_group(K).carrier",
			"prime_density(K)",
			"&0 < C₀",
		},
		Conclusion: "∃R:real. " +
			"    &0 < R ∧ " +
			"    R < log(&2) ∧ " +
			"    (∀r:real. " +
			"        &0 < r ∧ r ≤ R ⇒ " +
			"        eventually_scale(q, " +
			"            j, " +
			"            c, " +
			"            λb:num. " +
			"            λm:num. " +
			"            λL:set(prod(real, real)). " +
			"            λI:set(prod(real, real)). " +
			"            λW:set(prod(real, real)). " +
			"            ∀n:num. " +
			"            ∀E:set(num). " +
			"            ∀V:((num → real) → num → num → num). " +
			"            ∀D:set(num). " +
			"            ∀x:(num → num → complex). " +
			"            ∀h t v:(num → real). " +
			"            ∀U:(num → set(num → real)). " +
			"            ∀B:(num → set(prod(real, real))). " +
			"            ∀y:(num → num → complex). " +
			"            ∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"            ∀z:(num → real). " +
			"            ∀ρ A:real. " +
			"            ∀F:set(real). " +
			"                admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"                sensor_data(K, E, S, z) ∧ " +
			"                sensor_low(S, z, D, x, v, B, ρ) ∧ " +
			"                sensor_charged(K, H, E, V, S, z, A) ∧ " +
			"                c * log(&m) ≤ &card(F) ⇒ " +
			"                (∀d Dp:real. " +
			"                    (d = &1 / &2 ∧ Dp = &1 / &5 ∨ (d = &1 / &5 ∧ Dp = &1 / &16)) ∧ " +
			"                    sensor_cores(S, z, n, g, y, b, m, d, r, F) ⇒ " +
			"                    ∃δ:real. " +
			"                        &0 < δ ∧ " +
			"                        (∀s:real. " +
			"                            &0 < s ∧ s < δ ⇒ " +
			"                            sensor_boost_step(K, " +
			"                                H, " +
			"                                q, " +
			"                                m, " +
			"                                I, " +
			"                                n, " +
			"                                g, " +
			"                                y, " +
			"                                E, " +
			"                                V, " +
			"                                S, " +
			"                                z, " +
			"                                F, " +
			"                                Dp, " +
			"                                r, " +
			"                                s))) ∧ " +
			"                (sensor_cores(S, z, n, g, y, b, m, &1 / &2, r, F) ⇒ " +
			"                    ∃T:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"                    ∃u:(num → real). " +
			"                    ∃A₁:real. " +
			"                    ∃G:set(real). " +
			"                        sensor_data(K, E, T, u) ∧ " +
			"                        sensor_extends(S, z, T, u) ∧ " +
			"                        sensor_charged(K, H, E, V, T, u, A₁) ∧ " +
			"                        sensor_bar(H, E, V, T, u) ≤ sensor_bar(H, E, V, S, z) + &n ∧ " +
			"                        sensor_cores(T, u, n, g, y, b, m, &1 / &5, r, G) ∧ " +
			"                        C₀ * log(&m) ≤ &card(G) ∧ " +
			"                        &card(G) < C₀ * log(&m) + &1)))",
	},
		"U30 · §12.2 · Activation/High/Propagate. Combine the tag-m eligible primes with split primes "+
			"landing in the old half-radius cores. The intervals are disjoint. At split primes use "+
			"Frobenius at tag one. Keep the facet diameters small enough for both covers. After every "+
			"charge update take the next scale sufficiently small, then sum the decaying batch costs."),
})}

var Boost = boostThm{family.Add(registry.ProofEntry{
	Name: "Boost",
	Key:  "prop_8cd78a65de445e87",
	Reading: "Starting from the low history, obtain a charged extension and a split " +
		"prime with m² ≤ log ℓ ≤ 2m². Every conjugated lane is covered at depth 1/100 " +
		"modulo ℓ by sensors of uniformly bounded slope. The three stages cost at most 3n.",
	Deps: []registry.EntryLike{
		FirstBatch,
		tensor_activation.Surplus,
		number_field_places.Places,
		Eligible,
		number_field_places.FrobeniusWeight,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		HistoryCharge,
		CoreGrowth,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q j:num. " +
			"∀c:real. " +
			"∀C:num. " +
			"∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
			"adelic_comparison(H)",
			"nat_prime(q)",
			"g ∈ nf_group(K).carrier",
			"prime_density(K)",
		},
		Conclusion: "∃M:real. " +
			"    &0 < M ∧ " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀n:num. " +
			"        ∀E:set(num). " +
			"        ∀V:((num → real) → num → num → num). " +
			"        ∀D:set(num). " +
			"        ∀x:(num → num → complex). " +
			"        ∀h t v:(num → real). " +
			"        ∀U:(num → set(num → real)). " +
			"        ∀B:(num → set(prod(real, real))). " +
			"        ∀y:(num → num → complex). " +
			"        ∀S:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"        ∀z:(num → real). " +
			"        ∀ρ:real. " +
			"            admissible(K, q, b, m, I, C, n, E, V, D, x, h, t, v, U, B, y) ∧ " +
			"            sensor_seed(K, H, q, b, m, n, E, V, D, x, v, U, B, S, z, ρ) ∧ " +
			"            prime_excess_at(K, q, b, m, I, W, g) ⇒ " +
			"            ∃T:prod(set(num), prod(num → num, prod(num → num → complex, num → real))). " +
			"            ∃u:(num → real). " +
			"            ∃A:real. " +
			"            ∃l:num. " +
			"            ∃P:set(complex). " +
			"            ∃πq:(complex → num). " +
			"                sensor_prime(K, m, l, P, πq) ∧ " +
			"                sensor_data(K, E, T, u) ∧ " +
			"                sensor_extends(S, z, T, u) ∧ " +
			"                sensor_charged(K, H, E, V, T, u, A) ∧ " +
			"                sensor_bar(H, E, V, T, u) ≤ sensor_bar(H, E, V, S, z) + &3 * &n ∧ " +
			"                (∀i:num. i < n ⇒ sensor_period(T, u, λe:num. permutation_map(g, y(i, e)), l, M)))",
	},
		"U13 · §12.2 · Activation/High/Propagate. Use the seed batches and take C₀ large "+
			"enough to leave 6 log m of surplus in the third stage. Cover the circle by O(m²) "+
			"points. Translate each representative separately by enough negative periods to "+
			"meet the updated charge bound. Retain the prime, place and residue map."),
})}
