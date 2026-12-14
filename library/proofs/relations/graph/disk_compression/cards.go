package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_scale"
	"github.com/euc-ai/xugo/library/registry"
)

var PolygonUncrossing = polygonUncrossingThm{family.Add(registry.ProofEntry{
	Name: "PolygonUncrossing",
	Key:  "prop_d88724a97d6c5126",
	Reading: "Compile ordered ports on a polygon of 4K sites. A thick " +
		"crossing has a common expansion for all exterior words with both " +
		"errors controlled, nonincreasing loads and energy drop at least k.",
	Deps: []registry.EntryLike{
		port_map.PortContraction,
		port_map.PortProjection,
		port_map.PortFlow,
	},
	Build: family.Card(Statement{
		Binders: "∀N C A D:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < N",
			"0 < A",
			"0 < D",
		},
		Conclusion: "∃M B:num. ∀w:num. " +
			"    M ≤ w ⇒ " +
			"    0 < div(w, N ^ 2 + 1) ∧ " +
			"    (∀K:num. " +
			"    ∀V:set(num). " +
			"    ∀σ:(prod(num, num) → prod(num, num)). " +
			"    ∀s:num. " +
			"    ∀b:(num → prod(num, num)). " +
			"    ∀w:num. " +
			"    ∀f:(num → (num → num) → int). " +
			"        N = 4 * K ∧ " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ K ∧ " +
			"        0 < s ∧ " +
			"        injective_on({i:num | i < s}, b) ∧ " +
			"        port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"        (∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w) ⇒ " +
			"        ∃u:(prod(num, num) → num). ∃g:(num → num → (num → num) → real). " +
			"            polygon_web(N, s, w, u, g, 8) ∧ " +
			"            (∀x:(num → num). " +
			"                (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"                polygon_value(N, s, w, u, g, x) = " +
			"                real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)))) ∧ " +
			"    (∀s k:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). " +
			"        k = div(w, N ^ 2 + 1) ∧ polygon_web(N, s, w, u, g, C) ∧ ¬polygon_straight(N, k, u) ⇒ " +
			"        ∃m:num. ∃v:(num → prod(num, num) → num). ∃f:(num → num → num → (num → num) → real). " +
			"            m ^ D ≤ 2 ^ k ∧ " +
			"            (∀j:num. " +
			"                j < m ⇒ " +
			"                polygon_web(N, s, w, v(j), f(j), C + 4 * B + 4) ∧ " +
			"                polygon_energy(N, v(j)) + k ≤ polygon_energy(N, u) ∧ " +
			"                (∀i:num. i < N ⇒ polygon_load(N, v(j), i) ≤ polygon_load(N, u, i))) ∧ " +
			"            (∀x:(num → num). " +
			"                (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"                disk_near(A * w, " +
			"                    real_of_num(1) / &2 ^ (A * w), " +
			"                    polygon_value(N, s, w, u, g, x), " +
			"                    real_sum({j:num | j < m}, λj:num. polygon_value(N, s, w, v(j), f(j), x)))))",
	},
		"A88 · §4 · Diagonal/PatchUncross. Assign each vertex its own position and use the first "+
			"s positions for the terminal words. Bundle parallel equality wires by concatenation and "+
			"sum out loops locally. Extract k bits from each alternating diagonal. Apply the "+
			"crossing rule at precision covering the product of all local heights and the number of "+
			"interior assignments. Sum the new corner matrices into the four endpoint tables. Each "+
			"side pairing strictly decreases the sum of chord length times complementary length."),
})}

var DiskGluing = diskGluingThm{family.Add(registry.ProofEntry{
	Name: "DiskGluing",
	Key:  "prop_382b0fb919a9a819",
	Reading: "Each terminal polygon admits an exact sum of small disk contractions " +
		"with the prescribed terminal order. The total width of thin chords is at most w.",
	Deps: []registry.EntryLike{
		PolygonUncrossing,
		port_map.PortFlow,
		port_map.DiskEuler,
		port_map.PortContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀N s w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀k C:num.",
		Hypotheses: []string{
			"polygon_web(N, s, w, u, g, C)",
			"k = div(w, N ^ 2 + 1)",
			"0 < k",
			"polygon_straight(N, k, u)",
		},
		Conclusion: "nat_sum({a:prod(num, num) | fst(a) < snd(a) ∧ snd(a) < N ∧ u(a) < k}, u) ≤ w ∧ " +
			"(∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
			"    m ≤ (2 * N * (C + 32) * w + 1) ^ (4 * N) ∧ " +
			"    (∀i:num. " +
			"        i < m ⇒ " +
			"        disk_bounded_piece(s, w, 1000 * w, F(i)) ∧ |e(i)| ≤ int_of_num(N * (C + 32) * w)) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"        polygon_value(N, s, w, u, g, x) = " +
			"        real_sum({i:num | i < m}, " +
			"            λi:num. real_zpow(real_of_num(2), e(i)) * real_of_int(F(i, x)))))",
	},
		"A89 · §4 · Diagonal/PatchStraighten. Carry the thin chord assignment as a shared word of "+
			"at most w bits. Recursively split the noninterleaving chords into intervals and record "+
			"their interface words. Reverse each joining interval and negate its flow so that the two "+
			"area contributions and their mixed terms cancel. Contract regions with no terminal, then "+
			"suppress unary joins. Split the resulting dyadic entries by bit position and retain "+
			"their signs. The choices of positions are independent of the exterior assignment."),
})}

var PatchWindows = patchWindowsThm{family.Add(registry.ProofEntry{
	Name: "PatchWindows",
	Key:  "prop_8dab3211babf1b53",
	Reading: "One exact dyadic expansion works for every exterior assignment. Its " +
		"exponents occupy a bounded window and the interior terms use narrow local tables.",
	Deps: []registry.EntryLike{
		port_map.PortContraction,
		port_map.OpenRouting,
		PolygonUncrossing,
		DiskGluing,
		port_map.PortFlow,
	},
	Build: family.Card(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ " +
			"    (∀L H:num. " +
			"        2 * M < L ∧ 2 * M < H ⇒ " +
			"        ∃W:num. " +
			"        ∀V:set(num). " +
			"        ∀σ:(prod(num, num) → prod(num, num)). " +
			"        ∀s:num. " +
			"        ∀b:(num → prod(num, num)). " +
			"        ∀w:num. " +
			"        ∀f:(num → (num → num) → int). " +
			"            W ≤ w ∧ " +
			"            port_map_on(V, σ) ∧ " +
			"            card(V) ≤ K ∧ " +
			"            0 < s ∧ " +
			"            injective_on({i:num | i < s}, b) ∧ " +
			"            port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"            (∀v:num. ∀y:(num → num). v ∈ V ⇒ |real_of_int(f(v, y))| ≤ &2 ^ w) ⇒ " +
			"            ∃m:num. ∃F:(num → (num → num) → int). ∃e:(num → int). " +
			"                m ≤ 2 ^ (2 * w) ∧ " +
			"                (∀i:num. " +
			"                    i < m ⇒ " +
			"                    -int_of_num(L * w) ≤ e(i) ∧ " +
			"                    e(i) ≤ int_of_num((H + M) * w) ∧ " +
			"                    disk_bounded_piece(s, w, 1000 * (K + 1) * w, F(i)) ∧ " +
			"                    (-int_of_num((L - M) * w) < e(i) ∧ e(i) < int_of_num(H * w) ⇒ " +
			"                        disk_bounded_piece(s, w, 1000 * w, F(i)))) ∧ " +
			"                (∀x:(num → num). " +
			"                    (∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇒ " +
			"                    real_of_int(disk_boundary_value(V, σ, s, b, w, f, x)) = " +
			"                    real_sum({i:num | i < m}, " +
			"                        λi:num. real_zpow(real_of_num(2), e(i)) * real_of_int(F(i, x)))))",
	},
		"A60 · §4 · Tensor/Diagonal/PatchLocal. Induct on the quotient of energy by k, choosing "+
			"the accuracy before each child height bound. Sum the two errors over the children and "+
			"apply disk gluing at the leaves. Split the powers of two into a central interval, an "+
			"integral high multiple and a low remainder. Tabulate the two end corrections on the "+
			"ordered boundary by wide disks. Only the central interval requires the narrower tables."),
})}

var PlanarPatch = planarPatchThm{family.Add(registry.ProofEntry{
	Name: "PlanarPatch",
	Key:  "prop_c7c2b62c08182f18",
	Reading: "Under the crossing rule, for fixed K choose M first. For " +
		"L,H > 2M and sufficiently large w, every nonempty prescribed order " +
		"of exterior legs has an exact expansion into at most 2^(2w) disks.",
	Deps: []registry.EntryLike{
		port_map.OpenRouting,
		port_map.PortContraction,
		PatchWindows,
		port_map.PortFlow,
		port_map.DiskEuler,
		DiskGluing,
	},
	Build: family.Card(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. ∀L H:num. " +
			"    2 * M < L ∧ 2 * M < H ⇒ " +
			"    ∃N:num. ∀w:num. " +
			"        N ≤ w ⇒ " +
			"        ∀V:set(num). " +
			"        ∀σ:(prod(num, num) → prod(num, num)). " +
			"        ∀n:num. " +
			"        ∀b:(num → prod(num, num)). " +
			"        ∀f:(num → (num → num) → int). " +
			"            port_map_on(V, σ) ∧ " +
			"            card(V) ≤ K ∧ " +
			"            0 < n ∧ " +
			"            injective_on({i:num | i < n}, b) ∧ " +
			"            port_boundary(n, b) ⊆ port_open(V, σ) ∧ " +
			"            (∀v:num. ∀x:(num → num). v ∈ V ⇒ |real_of_int(f(v, x))| ≤ &2 ^ w) ⇒ " +
			"            ∃r:num. ∃F:(num → (num → num) → int). ∃s:(num → int). " +
			"                r ≤ 2 ^ (2 * w) ∧ " +
			"                (∀i:num. " +
			"                    i < r ⇒ " +
			"                    disk_piece(M, n, w, F(i)) ∧ " +
			"                    -int_of_num(L * w) ≤ s(i) ∧ " +
			"                    s(i) ≤ int_of_num((H + M) * w)) ∧ " +
			"                (∀x:(num → num). " +
			"                    real_of_int(disk_boundary_value(V, σ, n, b, w, f, x)) = " +
			"                    real_sum({i:num | i < r}, " +
			"                        λi:num. real_zpow(real_of_num(2), s(i)) * real_of_int(F(i, x))))",
	},
		"A29 · §4 · Tensor/Diagonal/PatchSpec. Regroup the integral tables from A60. In [−Lw,(H+M)w] "+
			"retain narrow central tables and allow wider ones at the two ends. Use a single identity "+
			"for every assignment to the distinct marked openings. Defer truncation until summation."),
})}

var CompressionGrammar = compressionGrammarThm{family.Add(registry.ProofEntry{
	Name: "CompressionGrammar",
	Key:  "prop_c01eb6ed6418bcd5",
	Reading: "One replacement table serves every finite batch of ordered " +
		"patches, with repeated occurrences indexed separately. The exact weighted " +
		"sum preserves the exterior exponent, record width and the two end windows.",
	Deps: []registry.EntryLike{
		port_map.OpenRouting,
		PlanarPatch,
		certified_separator.CertifiedSeparator,
		diagonal_scale.DiagonalScale,
		certified_separator.PanelCertificate,
	},
	Build: family.Card(Statement{
		Binders: "∀K:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"0 < K",
		},
		Conclusion: "∃M:num. " +
			"    0 < M ∧ " +
			"    (∀L H:num. " +
			"        2 * M < L ∧ 2 * M < H ⇒ " +
			"        ∃W:num. ∀w:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int). " +
			"            W ≤ w ∧ disk_batch(K, w, I, s, F) ⇒ " +
			"            ∃m:(num → num). ∃P:(num → num → (num → num) → int). ∃e:(num → num → int). " +
			"                (∀j:num. " +
			"                    j ∈ I ⇒ " +
			"                    m(j) ≤ 2 ^ (2 * w) ∧ " +
			"                    (∀i:num. " +
			"                        i < m(j) ⇒ " +
			"                        -int_of_num(L * w) ≤ e(j, i) ∧ " +
			"                        e(j, i) ≤ int_of_num((H + M) * w) ∧ " +
			"                        disk_bounded_piece(s(j), w, 1000 * (K + 1) * w, P(j, i)) ∧ " +
			"                        (-int_of_num((L - M) * w) < e(j, i) ∧ e(j, i) < int_of_num(H * w) ⇒ " +
			"                            disk_bounded_piece(s(j), w, 1000 * w, P(j, i))))) ∧ " +
			"                (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
			"                    finite(J) ∧ " +
			"                    image(a, J) ⊆ I ∧ " +
			"                    (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2 ^ w) ⇒ " +
			"                    real_zpow(real_of_num(2), b) * " +
			"                    real_product(J, λi:num. real_of_int(F(a(i), x(i)))) = " +
			"                    real_sum(indexed_functions(J, λi:num. 0, λi:num. {j:num | j < m(a(i))}), " +
			"                        λz:(num → num). " +
			"                            real_zpow(real_of_num(2), b + int_sum(J, λi:num. e(a(i), z(i)))) * " +
			"                            real_product(J, λi:num. real_of_int(P(a(i), z(i), x(i)))))))",
	},
		"A64 · §4 · Tensor/Diagonal/GrammarSpec. Use the unique local partition and list "+
			"every cut port in its prescribed order. Apply the window expansion once per patch "+
			"type. Each occurrence selects a record of at most 2w bits, with at most three "+
			"replacement vertices per terminal. Multiply the finite sums with their occurrence "+
			"indices intact. Matching assignments on the two copies of each socket gives the "+
			"same contraction after summing, with one common power of two outside the batch."),
})}

var CircuitCompression = circuitCompressionThm{family.Add(registry.ProofEntry{
	Name: "CircuitCompression",
	Key:  "prop_785415e84fc503a8",
	Reading: "After T rounds the same disk records work for all bundles of at most " +
		"N B(z) boundary bits. At most N B(z) B(1) records contribute, and the error " +
		"modulo two after exterior scaling is at most two to the negative of that budget.",
	Deps: []registry.EntryLike{
		PlanarPatch,
		certified_separator.CertifiedSeparator,
		diagonal_scale.DiagonalScale,
		CompressionGrammar,
	},
	Build: family.Card(Statement{
		Binders: "∀p z t:num.",
		Hypotheses: []string{
			"disk_crossing_rule",
			"100 ≤ t",
		},
		Conclusion: "∃M:num. " +
			"∀A T n L N D:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀F:(num → (num → num) → int). " +
			"    M ≤ T ∧ " +
			"    diagonal_scale_at(A, T, n, L, N, D) ∧ " +
			"    disk_batch(diag_budget(T, p), diag_budget(T, t), I, s, F) ⇒ " +
			"    ∃d:num. " +
			"    ∃r:(num → num). " +
			"    ∃e g:(num → num → int). " +
			"    ∃u v c:(num → num → num → int). " +
			"    ∃l h:(num → int). " +
			"        disk_records(diag_budget(T, t + 100), diag_budget(T, 1), d, I, s, r, e, g, u, v, c) ∧ " +
			"        (∀k:num. k < d ⇒ |l(k)| ≤ int_of_num(1) ∧ |h(k)| ≤ int_of_num(D)) ∧ " +
			"        (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
			"            finite(J) ∧ " +
			"            image(a, J) ⊆ I ∧ " +
			"            nat_sum(J, λi:num. s(a(i))) ≤ N * diag_budget(T, z) ∧ " +
			"            (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ∧ " +
			"            b ≤ int_of_num(0) ⇒ " +
			"            disk_near(1, " +
			"                real_of_num(1) / &2 ^ (N * diag_budget(T, z) * diag_budget(T, 1)), " +
			"                real_zpow(real_of_num(2), b) * " +
			"                real_product(J, λi:num. real_of_int(F(a(i), x(i)))), " +
			"                disk_bundle(diag_budget(T, t + 100), " +
			"                    N * diag_budget(T, z) * diag_budget(T, 1), " +
			"                    D, " +
			"                    d, " +
			"                    s, " +
			"                    r, " +
			"                    e, " +
			"                    g, " +
			"                    u, " +
			"                    v, " +
			"                    c, " +
			"                    l, " +
			"                    h, " +
			"                    J, " +
			"                    a, " +
			"                    x, " +
			"                    b)))",
	},
		"A31 · §4 · Tensor/Diagonal/GrammarStep. Use the separator at each round, marking the "+
			"boundary so that each terminal is read once. Keep the patch selector and the two copies "+
			"of every socket in the record alphabet. Charge each occurrence by the signed window costs "+
			"and test their totals together with the exterior exponent. Iterate the size and width "+
			"bounds, using wider tables only at the ends. Positive final exponents vanish modulo two. "+
			"Sum the discarded low contributions after multiplication by the common exterior factor."),
})}
