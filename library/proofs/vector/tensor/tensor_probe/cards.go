package tensor_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var ProbeLimit = probeLimitThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimit",
	Key:  "prop_3dd6de3c589a1fe1",
	Reading: "At fixed t the normalized perturbed mask price has a choice-independent limit. Its " +
		"upper limit over t is finite, zero for an empty list and jointly convex in positive scales.",
	Deps: []registry.EntryLike{
		bose_pressure.RadialBound,
		tensor_masks.MaskBound,
		tensor_spectrum_geometry.JointMotion,
		pl_profiles.LatticeProfile,
		pl_profiles.ProfileConvolution,
		tensor_masks.EnvelopePrinciple,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀t:real.",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"probe_table(B, f)",
			"&0 < t",
		},
		Conclusion: "(∀d:real. " +
			"    &0 < d ⇒ " +
			"    ∃g:(num → (num → real) → real). ∃w:real. " +
			"        mask_bill(R, H, E, V, B, z, g, t, w) ∧ " +
			"        (∀l:num. ∀x:(num → real). " +
			"            l ∈ B ∧ vec⟨2⟩(real_of_num(0), x) ⇒ f(l, x) - d ≤ g(l, x) ∧ g(l, x) ≤ f(l, x))) ∧ " +
			"(∃u:real. " +
			"    probe_stage(R, H, E, V, B, z, f, t, u) ∧ " +
			"    &0 ≤ u ∧ " +
			"    u ≤ Σ_{l∈B} radial_cost(λx:(num → real). max(f(l, x), &0))) ∧ " +
			"&0 ≤ probe_cost(R, H, E, V, B, z, f) ∧ " +
			"(B = ∅ ⇒ probe_cost(R, H, E, V, B, z, f) = &0) ∧ " +
			"(∀s:real. ∀a b:(num → real). " +
			"    &0 ≤ s ∧ s ≤ &1 ∧ (∀i:num. i ∈ B ⇒ &0 < a(i) ∧ &0 < b(i)) ⇒ " +
			"    probe_cost(R, " +
			"        H, " +
			"        E, " +
			"        V, " +
			"        B, " +
			"        z, " +
			"        λi:num. λx:(num → real). (s * a(i) + (&1 - s) * b(i)) * f(i, x)) ≤ " +
			"    s * probe_cost(R, H, E, V, B, z, λi:num. λx:(num → real). a(i) * f(i, x)) + " +
			"    (&1 - s) * probe_cost(R, H, E, V, B, z, λi:num. λx:(num → real). b(i) * f(i, x)))",
	},
		"R25 · §8 · Reflection/Probes/Convex. Lower intercepts by less than ε and break ties at "+
			"the origin. Insert two mask families in opposite orders, with error at most ε times the "+
			"scaled Bose mass of the support. Use convexity in placement and scores and linearity of "+
			"each empty model in its scale. Remove the perturbation before taking the upper limit."),
})}

var DepthImplementation = depthImplementationThm{family.Add(registry.ProofEntry{
	Name: "DepthImplementation",
	Key:  "prop_b3780ce394dade1c",
	Reading: "An extra probe above an available formal depth costs " +
		"between zero and the radial integral of the positive deficit.",
	Deps: []registry.EntryLike{
		tensor_read.FormalDepth,
		ProbeLimit,
		bose_pressure.TapRules,
		tensor_masks.MaskBound,
		bose_pressure.RadialBound,
		bose_pressure.UniversalIncrement,
		pl_profiles.LatticeProfile,
		pl_profiles.MatchingTaps,
		pl_profiles.ProfileConvolution,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀q:num. " +
			"∀F:field_ops(A). " +
			"∀j:num. " +
			"∀y:(num → A). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"probe_table(B, f)",
			"finite_field(F)",
			"R = field_ring(F)",
			"nat_prime(q)",
			"card(F.carrier) = q",
			"j ∉ B",
			"probe_table(B ∪ {j}, f)",
			"∀e:num. y(e) ∈ R.carrier",
			"∀e:num. e ∈ E ⇒ z(j, e) = y(e)",
			"formal_depth(signal_ring(R), q, probe_seed(E, V, B, z, f), y, g)",
		},
		Conclusion: "&0 ≤ probe_cost(R, H, E, V, B ∪ {j}, z, f) - probe_cost(R, H, E, V, B, z, f) ∧ " +
			"probe_cost(R, H, E, V, B ∪ {j}, z, f) - probe_cost(R, H, E, V, B, z, f) ≤ " +
			"radial_cost(λx:(num → real). max(f(j, x) - max(g(x), &0), &0))",
	},
		"R26 · §8 · Reflection/Probes/Implementation. At fixed t implement a finite derivation to "+
			"within η in the Bose row polynomials. Move the intercepts of the two split families down "+
			"by 2ε to 3ε to keep them strictly below the available read. Interpret the new variable by "+
			"a sum of shares without requiring injectivity. Realize the finite product convolutions "+
			"pairwise and reserve error according to derivation length and power multiplicities."),
})}

var ProbeFiniteRead = probeFiniteReadThm{family.Add(registry.ProofEntry{
	Name: "ProbeFiniteRead",
	Key:  "prop_9853011c8fdb9c65",
	Reading: "A common finite homogeneous read profile dominating every probe " +
		"bounds their joint probe cost by the baseline-subtracted vector read increment.",
	Deps: []registry.EntryLike{
		ProbeLimit,
		tensor_read.FiniteRead,
		bose_pressure.SectorComparison,
		tensor_masks.MaskBound,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀q:num. " +
			"∀F:field_ops(A). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"probe_table(B, f)",
			"finite_field(F)",
			"R = field_ring(F)",
			"nat_prime(q)",
			"card(F.carrier) = q",
			"∃n:num. ∃U:(num → set(num → real)). read_cover(n, U, g)",
			"∀l:num. ∀x:(num → real). l ∈ B ∧ vec⟨2⟩(real_of_num(0), x) ⇒ f(l, x) ≤ g(x)",
		},
		Conclusion: "probe_cost(R, H, E, V, B, z, f) ≤ " +
			"read_cost(R, H, signal_group(R, B), E, V, λe:num. λl:num. COND(l ∈ B, z(l, e), R.zero), g)",
	},
		"R27 · §8 · Reflection/Probes/ComparisonMain. Reading first supplies zero-cost "+
			"masks from the shares. Probing first, fix a nonzero degree block, retain the full "+
			"center labels and apply R04 to each copy. Keep the new legs separate from degree "+
			"legs. Compare the two orders, remove the perturbation and take the upper limit."),
})}

var ProbeRules = probeRulesThm{family.Add(registry.ProofEntry{
	Name: "ProbeRules",
	Key:  "prop_a2e67615d3ef7b9c",
	Reading: "Probe costs start at zero, obey the depth increment bound and are " +
		"jointly convex in positive scales. Joint reads dominate them. Completing a finite " +
		"list of copies costs at most the probe bill plus the sum of the shell deficits.",
	Deps: []registry.EntryLike{
		tensor_read.FormalDepth,
		ProbeLimit,
		DepthImplementation,
		ProbeFiniteRead,
		bose_pressure.RadialBound,
		tensor_masks.MaskBound,
		tensor_masks.FrobeniusRead,
		bose_pressure.SectorComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀q:num. " +
			"∀F:field_ops(A). " +
			"∀ρ:((num → real) → real).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"probe_table(B, f)",
			"finite_field(F)",
			"R = field_ring(F)",
			"nat_prime(q)",
			"card(F.carrier) = q",
			"continuous_map(euclidean_topology(2), real_topology, ρ)",
			"∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ∧ x ≠ (λi:num. real_of_num(0)) ⇒ &0 < ρ(x)",
			"∀x:(num → real). ∀s:real. vec⟨2⟩(real_of_num(0), x) ∧ &0 ≤ s ⇒ ρ(λi:num. s * x(i)) = s * ρ(x)",
		},
		Conclusion: "&0 ≤ probe_cost(R, H, E, V, B, z, f) ∧ " +
			"(B = ∅ ⇒ probe_cost(R, H, E, V, B, z, f) = &0) ∧ " +
			"(∀s:real. ∀a b:(num → real). " +
			"    &0 ≤ s ∧ s ≤ &1 ∧ (∀i:num. i ∈ B ⇒ &0 < a(i) ∧ &0 < b(i)) ⇒ " +
			"    probe_cost(R, " +
			"        H, " +
			"        E, " +
			"        V, " +
			"        B, " +
			"        z, " +
			"        λi:num. λx:(num → real). (s * a(i) + (&1 - s) * b(i)) * f(i, x)) ≤ " +
			"    s * probe_cost(R, H, E, V, B, z, λi:num. λx:(num → real). a(i) * f(i, x)) + " +
			"    (&1 - s) * probe_cost(R, H, E, V, B, z, λi:num. λx:(num → real). b(i) * f(i, x))) ∧ " +
			"(∀j:num. ∀y:(num → A). ∀g:((num → real) → real). " +
			"    j ∉ B ∧ " +
			"    probe_table(B ∪ {j}, f) ∧ " +
			"    (∀e:num. y(e) ∈ R.carrier) ∧ " +
			"    (∀e:num. e ∈ E ⇒ z(j, e) = y(e)) ∧ " +
			"    formal_depth(signal_ring(R), q, probe_seed(E, V, B, z, f), y, g) ⇒ " +
			"    &0 ≤ probe_cost(R, H, E, V, B ∪ {j}, z, f) - probe_cost(R, H, E, V, B, z, f) ∧ " +
			"    probe_cost(R, H, E, V, B ∪ {j}, z, f) - probe_cost(R, H, E, V, B, z, f) ≤ " +
			"    radial_cost(λx:(num → real). max(f(j, x) - max(g(x), &0), &0))) ∧ " +
			"(∀l:num. " +
			"∀b:(num → num). " +
			"∀g:(num → (num → real) → real). " +
			"∀I:(num → set(num)). " +
			"∀W:(num → (num → real) → num → num → num). " +
			"∀p:(num → num → num). " +
			"∀m:(num → num). " +
			"∀U:(num → num → set(num → real)). " +
			"    image(b, {i:num | i < l}) = B ∧ " +
			"    injective_on({i:num | i < l}, b) ∧ " +
			"    (∀i:num. ∀x:(num → real). i < l ∧ vec⟨2⟩(&0, x) ⇒ f(b(i), x) ≤ g(i, x)) ∧ " +
			"    joint_read(E, " +
			"        V, " +
			"        λi:num. mk_group(R.add, R.zero, R.neg, R.carrier), " +
			"        λi:num. z(b(i)), " +
			"        g, " +
			"        l, " +
			"        I, " +
			"        W, " +
			"        p, " +
			"        m, " +
			"        U) ⇒ " +
			"    probe_cost(R, H, E, V, B, z, f) ≤ " +
			"    joint_bill(R, " +
			"        H, " +
			"        λi:num. mk_group(R.add, R.zero, R.neg, R.carrier), " +
			"        λi:num. z(b(i)), " +
			"        g, " +
			"        l, " +
			"        I, " +
			"        W, " +
			"        p, " +
			"        m, " +
			"        U)) ∧ " +
			"(∀I:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀v:(num → num → real). " +
			"∀y:(num → num → A). " +
			"∀g:(num → (num → real) → real). " +
			"    joint_copies(E, V, I, y, λi:num. {v(i)}, W) ∧ " +
			"    (∀i:num. " +
			"        i ∈ I ⇒ " +
			"        (∀e:num. y(i, e) ∈ R.carrier) ∧ " +
			"        formal_depth(signal_ring(R), q, probe_seed(E, V, B, z, f), y(i), g(i))) ⇒ " +
			"    signal_price(R, H, E, W) - signal_price(R, H, E, V) ≤ " +
			"    probe_cost(R, H, E, V, B, z, f) + " +
			"    Σ_{i∈I} radial_cost(λx:(num → real). COND(&1 ≤ ρ(x) ∧ ρ(x) ≤ &q, max(dot⟨2⟩(real_add, real_mul, v(i), x) - g(i, x), &0), &0)))",
	},
		"R17 · Theorem 8.2 · Reflection/Probes/Main. Use R25 for the limit and convexity, then "+
			"R26 and the read comparison with separate shares for each signal. Frobenius "+
			"transports a genuine signal across successive shells. Use a common negative "+
			"intercept, remove the outer tail at fixed scale and interpolate powers zero through q "+
			"minus one by Vandermonde inversion. For l destinations the loss is at most l(q−1)A/t. "+
			"Fill the remaining gaps with thin auxiliary shells and shrink their thickness."),
})}

var ShellCopies = shellCopiesThm{family.Add(registry.ProofEntry{
	Name: "ShellCopies",
	Key:  "prop_8e88715a1594e43a",
	Reading: "For each signal copy to an entire finite destination set. " +
		"The excess over one probe per signal lies between zero and the " +
		"joint shell deficit, with equality of prices under full coverage.",
	Deps: []registry.EntryLike{
		ProbeRules,
		tensor_read.FiniteRead,
		tensor_reveal.CenteredCopies,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀q:num. " +
			"∀F:field_ops(A). " +
			"∀ρ:((num → real) → real). " +
			"∀W:((num → real) → num → num → num). " +
			"∀U:(num → set(num → real)).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"probe_table(B, f)",
			"finite_field(F)",
			"R = field_ring(F)",
			"nat_prime(q)",
			"card(F.carrier) = q",
			"continuous_map(euclidean_topology(2), real_topology, ρ)",
			"∀x:(num → real). vec⟨2⟩(real_of_num(0), x) ∧ x ≠ (λi:num. real_of_num(0)) ⇒ &0 < ρ(x)",
			"∀x:(num → real). ∀s:real. vec⟨2⟩(real_of_num(0), x) ∧ &0 ≤ s ⇒ ρ(λi:num. s * x(i)) = s * ρ(x)",
			"joint_copies(E, V, B, z, U, W)",
			"∀i:num. ∀x:(num → real). " +
				"    i ∈ B ∧ vec⟨2⟩(&0, x) ⇒ f(i, x) ≤ plane_support(U(i) ∪ {digit_axis(&0)}, x)",
		},
		Conclusion: "probe_cost(R, H, E, V, B, z, f) ≤ " +
			"signal_price(R, H, E, W) - signal_price(R, H, E, V) ∧ " +
			"signal_price(R, H, E, W) - signal_price(R, H, E, V) - probe_cost(R, H, E, V, B, z, f) ≤ " +
			"Σ_{i∈B} radial_cost(λx:(num → real). COND(&1 ≤ ρ(x) ∧ ρ(x) ≤ &q, max(plane_support(U(i) ∪ {digit_axis(&0)}, x) - f(i, x), &0), &0)) ∧ " +
			"((∀i:num. ∀x:(num → real). " +
			"        i ∈ B ∧ vec⟨2⟩(&0, x) ∧ &1 ≤ ρ(x) ∧ ρ(x) ≤ &q ⇒ " +
			"        f(i, x) = plane_support(U(i) ∪ {digit_axis(&0)}, x)) ⇒ " +
			"    probe_cost(R, H, E, V, B, z, f) = signal_price(R, H, E, W) - signal_price(R, H, E, V))",
	},
		"R18 · Corollary 8.3 · Reflection/Probes/ComparisonMain. Adjoin the origin to each "+
			"destination set and use its support as a single-share read in the lower comparison. For the "+
			"upper bound supply missing depth for all destinations of each signal at once on the common "+
			"radial shell. Keep the signals in the same tensor, so the deficit is counted once per signal."),
})}
