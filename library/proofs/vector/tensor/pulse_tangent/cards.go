package pulse_tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/integer_split"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/pulse_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/registry"
)

var PairedResidual = pairedResidualThm{family.Add(registry.ProofEntry{
	Name: "PairedResidual",
	Key:  "prop_361146d620ea9d56",
	Reading: "Each low-stage residual modulo the terminal ideal " +
		"admits a single free profile of depth at least one across its band",
	Deps: []registry.EntryLike{
		pulse_circuit.PulseCircuit,
		tensor_read.Knowledge,
		finite_polyhedra.PolygonSupport,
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
			"∀N i l:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, ⊤, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, ⊤, E, V, A, Z)",
			"geom_price(digit_ring(q), J)",
			"1 ≤ i",
			"i ≤ k",
			"l < n",
		},
		Conclusion: "∃g:((num → real) → real). " +
			"    knowledge(digit_ring(q), " +
			"        J, " +
			"        additive_group(digit_ring(q ^ N)), " +
			"        E, " +
			"        Z, " +
			"        λe:num. " +
			"            red(N, " +
			"                f(i, l, e) - " +
			"                monoid_pow(complex_mul, complex_of_real(&1), β(1), i) * v(i, l, e)), " +
			"        g) ∧ " +
			"    (∀P₁:(num → real). digit_plane(P₁) ∧ pulse_band(B, i, k, P₁(0)) ⇒ &1 ≤ g(P₁))",
	},
		"D26 · §18 · Resonance/Propagate/Low. The first residual is the representative "+
			"selected by the copied residue. At a split recover each piece inside its sector by "+
			"subtracting its siblings. Outside use its own wall. Expand the product residual as "+
			"the first residual times the full factor plus the scaled leading factor times the "+
			"other residual. For every momentum decomposition pay from a support of size one or "+
			"put both operands back inside their bands. Treat controller entries as degree zero."),
})}

var Propagation = propagationThm{family.Add(registry.ProofEntry{
	Name: "Propagation",
	Key:  "prop_71b9fb0ce14cc01e",
	Reading: "Propagate convex probe depth in both branches " +
		"and the full tag and residual profile at each low degree",
	Deps: []registry.EntryLike{
		pulse_circuit.PulseCircuit,
		pulse_circuit.PulseSeedBounds,
		integer_split.FanSplit,
		tensor_read.Knowledge,
		momentum_compact.MomentumClosure,
		tensor_read.FormalDepth,
		PairedResidual,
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
			"∀k:num. " +
			"∀B:real. " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V Z:((num → real) → num → num → num). " +
			"∀p Y A:(num → num → num). " +
			"∀v a f h:(num → num → num → complex). " +
			"∀low:bool. " +
			"∀ψ:(real → real). " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ρ:((num → num) → A). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀N:num. " +
			"∀L I:set(prod(real, real)). " +
			"∀i l:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, low, E, V, A, Z)",
			"∃t:(num → real). ∃N₁:num. pulse_mesh(q, B, t, N₁, ψ)",
			"pulse_probe_model(q, n, B, E, Z, Y, ψ, R, D, ρ)",
			"geom_price(digit_ring(q), J)",
			"low ⇒ ∀t s:real. t ∈ band_points(I) ∧ |s - &1 / &k| ≤ &1 / B ^ 4 ⇒ t * s ∈ band_points(L)",
			"1 ≤ i",
			"i ≤ k",
			"l < n",
		},
		Conclusion: "(∃g:((num → real) → real). " +
			"    pulse_profile(g) ∧ " +
			"    D(ρ(λe:num. COND(e ∈ E, red(1, v(i, l, e)), 0)), g) ∧ " +
			"    (∀P₁₁:(num → real). " +
			"        digit_plane(P₁₁) ∧ " +
			"        &1 + &1 / (&2 * B ^ 2) ≤ P₁₁(0) / &i ∧ " +
			"        P₁₁(0) / &i ≤ &q - &1 / (&2 * B ^ 2) ⇒ " +
			"        &i * ψ(P₁₁(0) / &i) / B ^ 60 ≤ g(P₁₁))) ∧ " +
			"(low ⇒ " +
			"    (∃g:((num → real) → real). " +
			"        knowledge(digit_ring(q), " +
			"            J, " +
			"            additive_group(digit_ring(q ^ N)), " +
			"            E, " +
			"            Z, " +
			"            λe:num. " +
			"                red(N, " +
			"                    f(i, l, e) - " +
			"                    monoid_pow(complex_mul, complex_of_real(&1), β(1), i) * v(i, l, e)), " +
			"            g) ∧ " +
			"        (∀P₁:(num → real). digit_plane(P₁) ∧ pulse_band(B, i, k, P₁(0)) ⇒ &1 ≤ g(P₁))) ∧ " +
			"    (∀u:field_ops(num → real). " +
			"    ∀G:ring_ops(num → real). " +
			"    ∀ι:((num → real) → num → real). " +
			"    ∀S:(num → (num → real) → set((num → real) → real)). " +
			"    ∀r:(complex → num → real). " +
			"    ∀φ:((num → num → real) → num → real). " +
			"    ∀t s:real. " +
			"    ∀M:((num → real) → real). " +
			"        tag_test(K, " +
			"            q, " +
			"            k, " +
			"            I, " +
			"            E, " +
			"            V, " +
			"            {j:num | j < n}, " +
			"            λl:num. λe:num. " +
			"                COND(low, rep(1, A(e, l)) + β(1) * rep(1, Y(e, l)), rep(1, Y(e, l))), " +
			"            λj:num. &10 * &k, " +
			"            λj:num. L, " +
			"            u, " +
			"            G, " +
			"            ι, " +
			"            S, " +
			"            r, " +
			"            φ, " +
			"            t) ∧ " +
			"        M(digit_axis(&1)) = momentum_bound(s) ∧ " +
			"        pulse_band(B, i, k, s) ⇒ " +
			"        M ∉ S(i, φ(λe:num. r(f(i, l, e))))))",
	},
		"D09 · Lemma 18.1 · Resonance/Propagate/Engine. Induct on the pulse stages. "+
			"Retained triples localize the first horizontal fraction near 1/i. Under the "+
			"small-support conditions both factors return to their input bands. Compactified "+
			"addition rules out infinite operands there. Combine the test multiplication law, "+
			"the residual estimate and Jensen’s inequality for the convolution. At each split "+
			"take a maximum with the packet wall to obtain one profile valid on the entire band."),
})}

var GradedDepth = gradedDepthThm{family.Add(registry.ProofEntry{
	Name: "GradedDepth",
	Key:  "prop_6cbe89f464f9e591",
	Reading: "Tilted affine depth bounds form graded additive " +
		"groups with compatible multiplication and a fixed-gap ideal",
	Deps: []registry.EntryLike{
		Propagation,
		tensor_read.FormalDepth,
		pl_profiles.ProfileConvolution,
	},
	Build: family.Card(Statement{
		Binders: "∀q:num. " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀B A₀ C₀:real. " +
			"∀i j:num. " +
			"∀x y u v:A. " +
			"∀δ:real.",
		Hypotheses: []string{
			"pulse_calculus(q, R, D)",
			"&1 < B",
			"&0 ≤ δ",
			"pulse_grade(R, D, B, A₀, C₀, i, δ, x)",
			"pulse_grade(R, D, B, A₀, C₀, j, &0, y)",
		},
		Conclusion: "pulse_grade(R, D, B, A₀, C₀, i + j, δ, R.mul(x, y)) ∧ " +
			"pulse_grade(R, D, B, A₀, C₀, i, δ, R.neg(x)) ∧ " +
			"(pulse_grade(R, D, B, A₀, C₀, i, δ, u) ⇒ pulse_grade(R, D, B, A₀, C₀, i, δ, R.sub(x, u))) ∧ " +
			"(pulse_congruence(R, D, B, A₀, C₀, i, x, u) ∧ pulse_congruence(R, D, B, A₀, C₀, j, y, v) ⇒ " +
			"    pulse_congruence(R, D, B, A₀, C₀, i + j, R.mul(x, y), R.mul(u, v)))",
	},
		"D21 · §18.3 · Resonance/Tangent/Grades. Use nonnegative PL witness profiles. "+
			"Negation preserves the witness and subtraction takes its minimum. Under infimal "+
			"convolution the affine term adds exactly on each decomposition, leaving the entire "+
			"extra depth on one factor. Replace the two factors successively modulo the same gap."),
})}

var TangentLocalization = tangentLocalizationThm{family.Add(registry.ProofEntry{
	Name: "TangentLocalization",
	Key:  "prop_fbdc05c6ba8434bc",
	Reading: "Localize any main signal by a symbolic split " +
		"retaining a B⁻³ window and a B⁻¹⁵ restriction on shallow points",
	Deps: []registry.EntryLike{
		GradedDepth,
		pulse_circuit.PulseParameters,
		tensor_read.FormalDepth,
	},
	Build: family.Card(Statement{
		Binders: "∀q k:num. " +
			"∀B:real. " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ψ:(real → real). " +
			"∀A₀ C₀ t:real. " +
			"∀i:num. " +
			"∀x:A. " +
			"∀U:set(num → real). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"pulse_parameters(q, k, B)",
			"pulse_calculus(q, R, D)",
			"pulse_tangent_line(q, B, ψ, A₀, C₀, t)",
			"1 ≤ i",
			"i ≤ k",
			"pulse_main_depth(q, R, D, B, ψ, i, x, U, g)",
		},
		Conclusion: "∃y:A. " +
			"    pulse_local(R, D, B, A₀, C₀, t, i, x, y, U) ∧ " +
			"    D(y, λP:(num → real). g(P) + max(|P(0) / &i - t| - &1 / B ^ 3, &0) / B ^ 40) ∧ " +
			"    D(R.sub(x, y), λP:(num → real). g(P) + max(&1 / B ^ 3 - |P(0) / &i - t|, &0) / B ^ 40)",
	},
		"D22 · Claim 18.4 · Resonance/Tangent/Locate. Choose complementary positive parts so that the "+
			"minimum of the split profiles is the original profile. In depth units the penalty is B²⁰. The "+
			"mesh chord has quadratic excess outside B⁻¹⁵. The common wall and the tilt exclude large "+
			"negative and positive slopes, respectively. Apply the estimates to each node in one extension."),
})}

var LinearCongruence = linearCongruenceThm{family.Add(registry.ProofEntry{
	Name: "LinearCongruence",
	Key:  "prop_f166596b57ede567",
	Reading: "Local representatives commute with controlled linear " +
		"combinations and deletion of fan packets excluded by their walls",
	Deps: []registry.EntryLike{
		TangentLocalization,
		GradedDepth,
		pulse_circuit.PulseCircuit,
		tensor_read.FormalDepth,
	},
	Build: family.Card(Statement{
		Binders: "∀q k:num. " +
			"∀B:real. " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ψ:(real → real). " +
			"∀A₀ C₀ t:real. " +
			"∀i:num. " +
			"∀x y b:(num → A). " +
			"∀U:(num → set(num → real)). " +
			"∀L T:set(num). " +
			"∀z w:A. " +
			"∀W:set(num → real).",
		Hypotheses: []string{
			"pulse_parameters(q, k, B)",
			"pulse_calculus(q, R, D)",
			"pulse_tangent_line(q, B, ψ, A₀, C₀, t)",
			"1 ≤ i",
			"i ≤ k",
			"finite(L)",
			"T ⊆ L",
			"pulse_local(R, D, B, A₀, C₀, t, i, z, w, W)",
			"∀j:num. " +
				"    j ∈ L ⇒ " +
				"    pulse_local(R, D, B, A₀, C₀, t, i, x(j), y(j), U(j)) ∧ " +
				"    b(j) ∈ R.carrier ∧ " +
				"    D(b(j), plane_support(pulse_control(B)))",
			"z = module_sum(R.add, R.zero, L, λj:num. R.mul(b(j), x(j)))",
			"∀j:num. ∀P:(num → real). " +
				"    j ∈ L ∖ T ∧ " +
				"    digit_plane(P) ∧ " +
				"    |P(0) / &i - t| < &1 / B ^ 15 ∧ " +
				"    &1 ≤ P(0) ∧ " +
				"    |P(1) / P(0)| < B ^ 130 ⇒ " +
				"    B ^ 2 ≤ plane_support(U(j), P)",
		},
		Conclusion: "pulse_congruence(R, " +
			"    D, " +
			"    B, " +
			"    A₀, " +
			"    C₀, " +
			"    i, " +
			"    w, " +
			"    module_sum(R.add, R.zero, T, λj:num. R.mul(b(j), y(j)))) ∧ " +
			"(∀j:num. " +
			"    j ∈ L ⇒ " +
			"    pulse_grade(R, D, B, A₀, C₀, 0, &0, b(j)) ∧ " +
			"    (j ∉ T ⇒ pulse_grade(R, D, B, A₀, C₀, i, &1 / B ^ 40, y(j))))",
	},
		"D31 · §18.3 · Resonance/Tangent/Split. Expand a permutation or its inverse by its "+
			"matrix entries. The degree-zero controller profile bounds the horizontal shift at "+
			"shallow points by B⁻⁵⁰⁰⁰. The wider remainder window absorbs each such shift. "+
			"Combine the minimum profile for the sum with the difference of the remainders. At "+
			"boundary ties retain all packets whose walls allow a shallow point."),
})}

var FilteredCongruence = filteredCongruenceThm{family.Add(registry.ProofEntry{
	Name: "FilteredCongruence",
	Key:  "prop_59dec6dc7f84da4b",
	Reading: "In the graded congruence the filtered output at every degree " +
		"agrees with the corresponding power of the first local representative",
	Deps: []registry.EntryLike{
		TangentLocalization,
		GradedDepth,
		pulse_circuit.PulseCircuit,
		tensor_read.FormalDepth,
		LinearCongruence,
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
			"∀low:bool. " +
			"∀ψ:(real → real). " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ρ:((num → num) → A). " +
			"∀A₀ C₀ t:real.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, low, E, V, A, Z)",
			"∃t₁:(num → real). ∃N:num. pulse_mesh(q, B, t₁, N, ψ)",
			"pulse_probe_model(q, n, B, E, Z, Y, ψ, R, D, ρ)",
			"pulse_tangent_line(q, B, ψ, A₀, C₀, t)",
		},
		Conclusion: "∃star:(num → num → A). " +
			"    (∀i l:num. " +
			"        1 ≤ i ∧ i ≤ k ∧ l < n ⇒ " +
			"        pulse_local(R, " +
			"            D, " +
			"            B, " +
			"            A₀, " +
			"            C₀, " +
			"            t, " +
			"            i, " +
			"            ρ(λe:num. COND(e ∈ E, red(1, v(i, l, e)), 0)), " +
			"            star(i, l), " +
			"            COND(i < k, pulse_gap(B, ⊤), pulse_common(B)))) ∧ " +
			"    (∀i l:num. " +
			"        1 ≤ i ∧ i ≤ k ∧ l < n ⇒ " +
			"        pulse_congruence(R, " +
			"            D, " +
			"            B, " +
			"            A₀, " +
			"            C₀, " +
			"            i, " +
			"            star(i, l), " +
			"            monoid_pow(R.mul, R.one, star(1, l), i))) ∧ " +
			"    (∀l:num. " +
			"        l < n ⇒ " +
			"        monoid_pow(R.mul, R.one, ρ(λe:num. COND(e ∈ E, red(1, v(1, l, e)), 0)), k) = " +
			"        ρ(λe:num. COND(e ∈ E, red(1, v(1, l, e)), 0)) ∧ " +
			"        monoid_pow(R.mul, R.one, star(1, l), k) = " +
			"        R.sub(ρ(λe:num. COND(e ∈ E, red(1, v(1, l, e)), 0)), " +
			"            monoid_pow(R.mul, " +
			"                R.one, " +
			"                R.sub(ρ(λe:num. COND(e ∈ E, red(1, v(1, l, e)), 0)), star(1, l)), " +
			"                k)))",
	},
		"D23 · §18.3 · Resonance/Tangent/Power. Separate both branches by slope. A shallow product "+
			"admits a decomposition with two shallow operands, so every possible bin at that slope "+
			"survives the filter. Use the wider window for the two product remainders. Reassemble by "+
			"controlled linearity and remove the down packet in the ideal. Iterate multiplication and "+
			"apply Frobenius to the difference, using the fixed-power identity only for genuine inputs."),
})}

var DepthTransfer = depthTransferThm{family.Add(registry.ProofEntry{
	Name: "DepthTransfer",
	Key:  "prop_ff139b11c3db4718",
	Reading: "The filtered output minus the permuted input has " +
		"enhanced depth on the inner cone across the trimmed horizontal band",
	Deps: []registry.EntryLike{
		Propagation,
		TangentLocalization,
		FilteredCongruence,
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
			"∀low:bool. " +
			"∀ψ:(real → real). " +
			"∀R:ring_ops(A). " +
			"∀D:(A → ((num → real) → real) → bool). " +
			"∀ρ:((num → num) → A). " +
			"∀l:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"pulse_parameters(q, k, B)",
			"0 < n",
			"pulse_batch(K, q, P, β, red, rep, w, k, B, n, low, E, V, p, Y, A, v, a, f, h)",
			"pulse_low_view(k, low, E, V, A, Z)",
			"∃t:(num → real). ∃N:num. pulse_mesh(q, B, t, N, ψ)",
			"pulse_probe_model(q, n, B, E, Z, Y, ψ, R, D, ρ)",
			"l < n",
		},
		Conclusion: "∃g:((num → real) → real). " +
			"    pulse_profile(g) ∧ " +
			"    D(R.sub(ρ(λe:num. COND(e ∈ E, red(1, v(k, l, e)), 0)), " +
			"            ρ(λe:num. COND(e ∈ E, Y(e, p(e, l)), 0))), " +
			"        g) ∧ " +
			"    (∀P₁:(num → real). " +
			"        digit_plane(P₁) ∧ " +
			"        &1 + &2 / B ^ 2 ≤ P₁(0) / &k ∧ " +
			"        P₁(0) / &k ≤ &q - &2 / B ^ 2 ∧ " +
			"        (&1 + &2 / B ^ 60) * P₁(0) ≤ P₁(1) ∧ " +
			"        P₁(1) ≤ B ^ 120 * P₁(0) ⇒ " +
			"        (&1 + &1 / B ^ 45) * &k * ψ(P₁(0) / &k) ≤ B ^ 60 * g(P₁))",
	},
		"D10 · Lemma 18.2 · Resonance/Tangent/Transfer. Use a tangent at each target frequency. "+
			"Subtract the top representative, its power, the genuine up packet and the down packet. Control "+
			"the congruence error by the tilted affine bound plus its gap. Frobenius multiplies the depth "+
			"of the first remainder. Its window and the down wall pay the other terms. The strict surplus "+
			"survives on a neighborhood, so a finite cover and a maximum give one profile per lane."),
})}
