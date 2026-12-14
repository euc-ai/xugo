package tensor_masks

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/greedy_basis_tree"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/bose_pressure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

var BosePressure = bosePressureThm{family.Add(registry.ProofEntry{
	Name: "BosePressure",
	Key:  "prop_77dd06ed26beabe6",
	Reading: "For integral coefficients preserving the available bases " +
		"under reduction, the local and dominating geometric pressures equal " +
		"the same integral of maximum basis weight minus the row baseline.",
	Deps: []registry.EntryLike{
		bose_pressure.GeometricBose,
		tensor_local_price.ResidueSlope,
		bose_pressure.UniversalIncrement,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀I J:set(num). " +
			"∀P:(num → (num → num) → A). " +
			"∀v:(num → num → real). " +
			"∀b:(num → real). " +
			"∀L:(num → num → A). " +
			"∀S:ring_ops(B). " +
			"∀Q:(num → (num → num) → B). " +
			"∀C:(num → num → B). " +
			"∀K:(site_tensor(B, num → real) → real). " +
			"∀Y:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"geom_price(R, H)",
			"finite(I)",
			"finite(J)",
			"I ∩ J = ∅",
			"∀i:num. i ∈ I ∪ J ⇒ vec⟨2⟩(real_of_num(0), v(i))",
			"∀j:num. j ∈ J ⇒ P(j) ∈ polynomial_algebra(R, I)",
			"∀j i:num. j ∈ J ∧ i ∈ I ⇒ L(j, i) ∈ R.carrier ∧ (L(j, i) ≠ R.zero ⇒ b(j) < b(i))",
			"P = λj:num. row_tap(R, I, L(j))",
			"geom_price(S, K)",
			"Q = λj:num. row_tap(S, I, C(j))",
			"∀j i:num. j ∈ J ∧ i ∈ I ⇒ C(j, i) ∈ S.carrier ∧ (C(j, i) ≠ S.zero ⇒ b(j) < b(i))",
			"∀B:set(num). row_basis(R, I, J, L, B) ⇔ row_basis(S, I, J, C, B)",
			"∀n:num. ∀d:(num → num). " +
				"    0 < n ∧ site_nonzero(R, bose_sector(R, I, J, P, n, d)) ⇒ " +
				"    Y(site_group(R, bose_sector(R, I, J, P, n, d), v)) ≤ " +
				"    H(site_group(R, bose_sector(R, I, J, P, n, d), v))",
			"∀n:num. ∀d:(num → num). " +
				"    0 < n ∧ site_nonzero(S, bose_sector(S, I, J, Q, n, d)) ⇒ " +
				"    site_nonzero(R, bose_sector(R, I, J, P, n, d)) ∧ " +
				"    K(site_group(S, bose_sector(S, I, J, Q, n, d), v)) ≤ " +
				"    Y(site_group(R, bose_sector(R, I, J, P, n, d), v))",
		},
		Conclusion: "bose_pressure(R, Y, I, J, P, v, b) = " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), " +
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λx:(num → real). basis_surplus(R, I, J, L, v, b, x)) ∧ " +
			"bose_pressure(R, H, I, J, P, v, b) = " +
			"measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), " +
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λx:(num → real). basis_surplus(R, I, J, L, v, b, x))",
	},
		"R14 · Theorem 7.8 · Pressure/Mask/Proof. Apply A14 on the blocks surviving "+
			"reduction for the lower bound. Use geometric domination on every nonzero "+
			"integral block for the upper bound. The common list of bases makes the two "+
			"R23 integrals equal. No homogeneity of the local price is needed."),
})}

var MaskBound = maskBoundThm{family.Add(registry.ProofEntry{
	Name: "MaskBound",
	Key:  "prop_5b596a652269110f",
	Reading: "For a signal read by decompositions, a mask strictly below that read at " +
		"zero costs between its dummy pressure and that pressure plus the Bose integral " +
		"of the positive profile gap, including for marked systems and integral local data.",
	Deps: []registry.EntryLike{
		BosePressure,
		bose_pressure.UniversalIncrement,
		greedy_basis_tree.TreeThresholdSpan,
		greedy_basis_tree.PotentialTreeBasis,
		pl_profiles.LatticeProfile,
	},
	Build: family.Card(
		"(∀R:ring_ops(A). ∀H:(site_tensor(A, num → real) → real). "+
			"    geom_price(R, H) ⇒ mask_law(R, H, R.carrier)) ∧ "+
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
			"    mask_law(field_ring(K), h, tensor_valuation_ring(K, p).carrier))",
		"R15 · Theorem 7.12 · Pressure/Mask/Theorem. Use balanced row and tap degrees to "+
			"isolate the old system times the dummy for the lower bound. Draw each decomposition as "+
			"a path between the same two terminals. Apply R10 to the resulting linear model, use "+
			"the tree basis and integral path coefficients of R28 to preserve the available bases "+
			"after reduction, then evaluate the bottleneck surplus. Only the residual clause must "+
			"lie strictly below the other clauses at zero. The row intercepts may be nonpositive."),
})}

var EnvelopePrinciple = envelopePrincipleThm{family.Add(registry.ProofEntry{
	Name: "EnvelopePrinciple",
	Key:  "prop_6bf824f78a608479",
	Reading: "For two families of masks on the same signals, the difference of " +
		"their normalized prices is at most the sum of the scaled Bose integrals " +
		"of the positive envelope differences. Equal envelopes give equal prices.",
	Deps: []registry.EntryLike{
		MaskBound,
		bose_pressure.UniversalIncrement,
		pl_profiles.LatticeProfile,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀t u:real. " +
			"∀g:(num → (num → real) → real). " +
			"∀w:real.",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀l e:num. l ∈ B ∧ e ∈ E ⇒ z(l, e) ∈ R.carrier",
			"&0 < t",
			"mask_bill(R, H, E, V, B, z, f, t, u)",
			"mask_bill(R, H, E, V, B, z, g, t, w)",
		},
		Conclusion: "u - w ≤ Σ_{l∈B} scaled_bose(t, λx:(num → real). max(f(l, x) - max(g(l, x), &0), &0))",
	},
		"R29 · §7 · Pressure/Mask/Proof. Give each family independent new rows and subtract its "+
			"own empty model, allowing different row intercepts. Starting with the second family, use "+
			"the current envelope as the available read and telescope R15 over the new masks. Exchange "+
			"the families for the reverse bound and sum over signals with the external system fixed."),
})}

var FrobeniusRead = frobeniusReadThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusRead",
	Key:  "prop_5b013ae0e8a9d197",
	Reading: "In prime characteristic q, a mask covering a full " +
		"multiplicative set of scales for a prime-field signal recovers its " +
		"basis copy with cost at most (q−1)(sup S+1)/t in projected coordinates.",
	Deps: []registry.EntryLike{
		MaskBound,
		finite_field.FiniteFieldFixedByFrobenius,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B:set(num). " +
			"∀z:(num → num → A). " +
			"∀f:(num → (num → real) → real). " +
			"∀t u:real. " +
			"∀q:num. " +
			"∀F:field_ops(A). " +
			"∀l:num. " +
			"∀v:(num → real). " +
			"∀S:set(real). " +
			"∀a w:real.",
		Hypotheses: []string{
			"geom_price(R, H)",
			"centered_labels(E, V)",
			"finite(B)",
			"∀δ e:num. δ ∈ B ∧ e ∈ E ⇒ z(δ, e) ∈ R.carrier",
			"&0 < t",
			"finite_field(F)",
			"R = field_ring(F)",
			"nat_prime(q)",
			"card(F.carrier) = q",
			"mask_bill(R, H, E, V, B, z, f, t, u)",
			"l ∈ B",
			"vec⟨2⟩(real_of_num(0), v)",
			"compact_in(real_topology, S)",
			"∀s:real. s ∈ S ⇒ &0 < s",
			"∀x:real. &0 < x ⇒ ∃i j:num. x * &q ^ i / &q ^ j ∈ S",
			"∀x:(num → real). " +
				"    vec⟨2⟩(real_of_num(0), x) ∧ dot⟨2⟩(real_add, real_mul, v, x) ∈ S ⇒ " +
				"    dot⟨2⟩(real_add, real_mul, v, x) ≤ f(l, x)",
			"a = sup(S)",
			"mask_bill(R, H, E, signal_copy(E, V, z(l), {v}), B, z, f, t, w)",
		},
		Conclusion: "w + " +
			"signal_price(R, H, E, signal_copy(E, V, z(l), {v})) - " +
			"u - " +
			"signal_price(R, H, E, V) ≤ " +
			"(&q - &1) * (a + &1) / t",
	},
		"R16 · Lemma 7.14 · Reflection/FrobRead/Extraction. Propagate the read by Frobenius and take "+
			"the common cutoff A = sup S+1. Remove the exponential tail at fixed t. Recover labels by "+
			"Vandermonde interpolation in powers zero through q−1. The N-copy system has at most 1+N(q−1) "+
			"total-degree classes and costs at most (q−1)A/t per copy. Sum this bound over finite lists."),
})}
