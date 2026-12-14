package pulse_secant

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/pulse_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/pulse_tangent"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/registry"
)

var SecantAccounting = secantAccountingThm{family.Add(registry.ProofEntry{
	Name: "SecantAccounting",
	Key:  "prop_6bf3693c2791efd6",
	Reading: "The reflected conditioning bill cancels on the shell and " +
		"the completion cost leaves the aperture gain up to explicit losses",
	Deps: []registry.EntryLike{
		pulse_circuit.PulseParameters,
		tensor_mean_width.PlaneWidth,
		product_coordinates.PlanePolar,
		bose_pressure.RadialBound,
	},
	Build: family.Card(Statement{
		Binders: "∀q k:num. ∀B:real. ∀ψ:(real → real).",
		Hypotheses: []string{
			"pulse_parameters(q, k, B)",
			"∃t:(num → real). ∃N:num. pulse_mesh(q, B, t, N, ψ)",
		},
		Conclusion: "radial_cost(λP:(num → real). " +
			"        COND(secant_shell(q, k, B, P), " +
			"            &k * " +
			"            secant_input(q, B, ψ, λi:num. COND(i = 0, P(0) / &k, COND(i = 1, -P(1) / &k, &0))), " +
			"            &0)) = " +
			"radial_cost(secant_input(q, B, ψ)) ∧ " +
			"secant_completion(q, k, B, ψ) + " +
			"radial_cost(secant_input(q, B, ψ)) + " +
			"aperture_mass * (&1 - &3 * &q / B ^ 2) * log((&q - &2 / B ^ 2) / (&1 + &2 / B ^ 2)) / B ^ 105 ≤ " +
			"((real_sqrt(real_of_num(2)) - &1) / &2 + &16 / B ^ 5000 + &16 / B ^ 120) * log(&q) ∧ " +
			"log(&q) - (&1 - &3 * &q / B ^ 2) * log((&q - &2 / B ^ 2) / (&1 + &2 / B ^ 2)) ≤ &1 / (&4 * B) ∧ " +
			"(&16 / B ^ 5000 + &16 / B ^ 120) * log(&q) + &1 / B ^ 110 ≤ &1 / (&4 * B ^ 106)",
	},
		"D27 · §18.2 · Resonance/Secant/Accounting. Reflect the conditioning integrand and dilate "+
			"by k on the same radial shell. Add the completion deficit, the reflected bill and the gain "+
			"pointwise. The homogeneous majorant differs from the mirror integral only on the negative "+
			"strip and the diagonal strip. Their costs are bounded by 16/B⁵⁰⁰⁰ and 16/B¹²⁰ times log q. "+
			"Integrate the trimmed radial interval exactly before estimating the secant slope."),
})}

var SecantPrices = secantPricesThm{family.Add(registry.ProofEntry{
	Name: "SecantPrices",
	Key:  "prop_f9bbed8b8dbe6303",
	Reading: "One convex joint probe price satisfies the " +
		"conditioning, enhanced-depth and finite-read comparisons",
	Deps: []registry.EntryLike{
		pulse_tangent.Propagation,
		pulse_tangent.DepthTransfer,
		pulse_circuit.PulseSeedBounds,
		SecantAccounting,
		tensor_probe.ProbeRules,
		tensor_probe.ShellCopies,
		pl_profiles.LatticeProfile,
		tensor_probe.ProbeFiniteRead,
		pulse_circuit.MirrorRealization,
		tensor_probe.DepthImplementation,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V Z:((num → real) → num → num → num). " +
			"∀p Y A:(num → num → num). " +
			"∀v a f h:(num → num → num → complex). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀low:bool. " +
			"∀F:((num → real) → real). " +
			"∀τ:real. " +
			"∀ψ:(real → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, low, E, V, A, Z)",
			"pulse_mirror(q, n, B, J, E, Z, p, Y)",
			"geom_price(digit_ring(q), J)",
			"aperture_profile(F)",
			"&1 / B ≤ τ",
			"τ ≤ &1",
			"∃t:(num → real). ∃N:num. pulse_mesh(q, B, t, N, ψ)",
		},
		Conclusion: "probe_table({i:num | i < 2 * n}, " +
			"    λi:num. λP:(num → real). " +
			"        COND(i < n, " +
			"            min(pulse_taper(q, B, ψ, &0, P(0)) / B ^ 60, max(B ^ 125 - |P(1)|, &0)), " +
			"            τ * min(F(P), &k * pulse_taper(q, B, ψ, &1 / B ^ 2, P(0) / &k)))) ∧ " +
			"real_convex_on({t:real | &0 < t}, secant_price(q, k, n, B, ψ, J, E, Z, Y, red, v, F)) ∧ " +
			"secant_price(q, k, n, B, ψ, J, E, Z, Y, red, v, F, &1 / B ^ 60) ≤ " +
			"radial_cost(secant_input(q, B, ψ)) ∧ " +
			"radial_cost(secant_input(q, B, ψ)) + (aperture_mass * log(&q) - &1 / (&2 * B)) / B ^ 105 ≤ " +
			"secant_price(q, k, n, B, ψ, J, E, Z, Y, red, v, F, &1 / B ^ 60 + &1 / B ^ 105) ∧ " +
			"secant_price(q, k, n, B, ψ, J, E, Z, Y, red, v, F, τ) ≤ " +
			"radial_cost(secant_input(q, B, ψ)) + " +
			"read_cost(digit_ring(q), " +
			"    J, " +
			"    cyclic_power_group(q, n), " +
			"    E, " +
			"    Z, " +
			"    λe:num. λi:num. COND(i < n, red(1, v(k, i, e)), 0), " +
			"    λP:(num → real). τ * F(P)) / " +
			"&n",
	},
		"D28 · §18.2 · Resonance/Secant/Proof. Cap the conditioning profile vertically and recover the "+
			"rest from the input wall. Start with signals on E and close the seeds under the depth rules, "+
			"zero, negation and weakening. At each stage adjoin one indeterminate u per eligible split "+
			"request, seeding u and x−u at the two requested profiles. Transport old derivations along "+
			"inclusions by R24. The union supplies the full split rule for D09 and D10. Use x^q=x only for "+
			"genuine inputs. Retain the finite derivations for the tangent cover, include all ancestral "+
			"split requests and renumber their variables. Extend the fixed-scale construction of R26 to this "+
			"finite tower. Realize each variable by a sum of shares with slack, budget errors before taking "+
			"limits and combine the wall, reflected input and enhanced depth by maximum. Add the resulting "+
			"genuine probes at zero extra cost with compact piecewise linear cutoffs agreeing on the shell. "+
			"Use these probe seeds in R17 and R18, then the mirror bound and D27 for shell cancellation. At "+
			"the last scale perform the joint finite read before charging the conditioning probes."),
})}

var CoordinateSaturation = coordinateSaturationThm{family.Add(registry.ProofEntry{
	Name: "CoordinateSaturation",
	Key:  "prop_c1b1dd2917b66df9",
	Reading: "The joint residue read on n original " +
		"coordinates costs at least n times τΔ log q minus n/B",
	Deps: []registry.EntryLike{
		SecantPrices,
		pulse_circuit.PulseParameters,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V Z:((num → real) → num → num → num). " +
			"∀p Y A:(num → num → num). " +
			"∀v a f h:(num → num → num → complex). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀low:bool. " +
			"∀F:((num → real) → real). " +
			"∀τ:real.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, low, E, V, A, Z)",
			"pulse_mirror(q, n, B, J, E, Z, p, Y)",
			"geom_price(digit_ring(q), J)",
			"aperture_profile(F)",
			"&1 / B ≤ τ",
			"τ ≤ &1",
		},
		Conclusion: "&n * (τ * aperture_mass * log(&q) - &1 / B) ≤ " +
			"read_cost(digit_ring(q), " +
			"    J, " +
			"    cyclic_power_group(q, n), " +
			"    E, " +
			"    Z, " +
			"    λe:num. λi:num. COND(i < n, red(1, v(k, i, e)), 0), " +
			"    λP:(num → real). τ * F(P))",
	},
		"D11 · Proposition 18.3 · Resonance/Secant/Proof. The two probe scales B⁻⁶⁰ "+
			"and B⁻⁶⁰+B⁻¹⁰⁵ precede τ. Convexity extrapolates their secant slope past the "+
			"second point. Cancel the conditioning bill once and absorb the starting shift "+
			"with B⁻⁶⁰Δ log q ≤ 1/(2B). Multiply the resulting per-lane estimate by n."),
})}

var FilteredPowers = filteredPowersThm{family.Add(registry.ProofEntry{
	Name: "FilteredPowers",
	Key:  "prop_3b64f066b39af69d",
	Reading: "For every aperture profile produce a complete low digit or a " +
		"high seed with a shared final multiplication and a uniform size bound",
	Deps: []registry.EntryLike{
		pulse_circuit.PulseCircuit,
		pulse_circuit.PulseSeedBounds,
		pulse_tangent.Propagation,
		CoordinateSaturation,
		tensor_read.Knowledge,
		pulse_circuit.MirrorRealization,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
		},
		Conclusion: "∃C:num. " +
			"    1 ≤ C ∧ " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀d:num. " +
			"        ∀F:((num → real) → real). " +
			"            m ≤ d ∧ d < m * b ^ 2 ∧ aperture_profile(F) ⇒ " +
			"            ∃N:num. " +
			"                0 < N ∧ " +
			"                (∀n:num. " +
			"                    N ≤ n ⇒ " +
			"                    (2 * d < m * b ^ 2 ⇒ " +
			"                        ∃E:set(num). " +
			"                        ∃V:((num → real) → num → num → num). " +
			"                        ∃D:set(num). " +
			"                        ∃x:(num → num → complex). " +
			"                        ∃h t v:(num → real). " +
			"                        ∃U:(num → set(num → real)). " +
			"                        ∃B:(num → set(prod(real, real))). " +
			"                        ∃Z:((num → real) → num → num → num). " +
			"                        ∃o z:(num → num → complex). " +
			"                            full_digit(K, " +
			"                                q, " +
			"                                β, " +
			"                                red, " +
			"                                b, " +
			"                                m, " +
			"                                I, " +
			"                                d, " +
			"                                F, " +
			"                                H, " +
			"                                J, " +
			"                                C, " +
			"                                n, " +
			"                                E, " +
			"                                V, " +
			"                                D, " +
			"                                x, " +
			"                                h, " +
			"                                t, " +
			"                                v, " +
			"                                U, " +
			"                                B, " +
			"                                Z, " +
			"                                o, " +
			"                                z)) ∧ " +
			"                    (m * b ^ 2 ≤ 2 * d ⇒ " +
			"                        ∃E:set(num). " +
			"                        ∃V:((num → real) → num → num → num). " +
			"                        ∃o:(num → num → complex). " +
			"                        ∃M:real. " +
			"                        ∃X T:set(num). " +
			"                        ∃idx:(num → num). " +
			"                        ∃sgn:(num → bool). " +
			"                        ∃perm:(num → num → num → num). " +
			"                        ∃x y u:(num → num → num → complex). " +
			"                        ∃Ix Iy Iu:(num → prod(real, real)). " +
			"                            high_seed(K, " +
			"                                q, " +
			"                                red, " +
			"                                b, " +
			"                                m, " +
			"                                d, " +
			"                                F, " +
			"                                H, " +
			"                                J, " +
			"                                C, " +
			"                                n, " +
			"                                E, " +
			"                                V, " +
			"                                o, " +
			"                                M, " +
			"                                X, " +
			"                                T, " +
			"                                idx, " +
			"                                sgn, " +
			"                                perm, " +
			"                                x, " +
			"                                y, " +
			"                                u, " +
			"                                Ix, " +
			"                                Iy, " +
			"                                Iu))))",
	},
		"D12 · Theorem 17.1 · Resonance/Construct/Pulse. Choose the scale exponent before the "+
			"digit and the lane threshold after the profile. Use the paired pulse and the joint "+
			"read at the inverse square root of the precision. In the low case multiply the full "+
			"output by the integral quotient β(d)/β(1)^m. Propagate its tag and transfer the "+
			"residual by the additive map modulo the terminal ideal. In the high case retain both "+
			"banks of first factors, all final packet selections and their common controller."),
})}
