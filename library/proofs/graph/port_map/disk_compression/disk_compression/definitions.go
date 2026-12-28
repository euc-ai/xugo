package disk_compression

import (
	"github.com/euc-ai/xugo/library/registry"

	// The chapters whose constants the definitions spell, initialized before them.
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_dyadic"
)

// DiskRecordsDef — disk records of width W and height H: the gate has d ≤ H coordinates, and
// every slab i ∈ I has at most 2^W terminals s(i) and at most 2^W records r(i). A record j of the
// slab has a weight g(i, j) of size at most 1, an exponent e(i, j) and gate charges c(i, j, k) of
// size at most 2^H, socket letters u(i, j, k) and terminal letters v(i, j, k) of size at most 1,
// and at most H letters that are not zero among its 2^W socket letters and its 2·s(i) terminal
// letters.
var DiskRecordsDef = diskRecordsDefThm{family.Define(registry.DefEntry{
	Name:  "DiskRecordsDef",
	Key:   "prop_1619658342abbdbc",
	Deps:  []registry.EntryLike{},
	Const: "disk_records",
	Type: "num → " +
		"num → " +
		"num → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"bool",
	Equations: []string{
		"∀W:num. " +
			"∀H:num. " +
			"∀d:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀e:(num → num → int). " +
			"∀g:(num → num → int). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀c:(num → num → num → int). " +
			"    disk_records(W, H, d, I, s, r, e, g, u, v, c) ⇔ " +
			"    d ≤ H ∧ " +
			"    (∀i:num. " +
			"        i ∈ I ⇒ " +
			"        s(i) ≤ 2 ^ W ∧ " +
			"        r(i) ≤ 2 ^ W ∧ " +
			"        (∀j:num. " +
			"            j < r(i) ⇒ " +
			"            |g(i, j)| ≤ int_of_num(1) ∧ " +
			"            |e(i, j)| ≤ int_of_num(2 ^ H) ∧ " +
			"            (∀k:num. " +
			"                |c(i, j, k)| ≤ int_of_num(2 ^ H) ∧ " +
			"                |u(i, j, k)| ≤ int_of_num(1) ∧ " +
			"                |v(i, j, k)| ≤ int_of_num(1)) ∧ " +
			"            card({k:num | k < 2 ^ W ∧ u(i, j, k) ≠ int_of_num(0)}) + " +
			"            card({k:num | k < 2 * s(i) ∧ v(i, j, k) ≠ int_of_num(0)}) ≤ " +
			"            H))",
	},
})}

// DiskStageDef — the stage after m rounds of T: a gate of at most 4m coordinates bounded by D, and
// for every slab q ∈ I a well kit Φ(q) at the width, cap and area of the round, such that on every
// finite tuple of occurrences of slabs with at most N·diag_budget(T, z) terminals in all, read at
// input bits, under an exterior exponent b ≤ 0, the kits' bundle is near the batch's value two to b
// times the product of the slabs, within the quota of the round, and every tuple the gate accepts
// has a volume within the quota and, after the first round, an exponent at least −D.
var DiskStageDef = diskStageDefThm{family.Define(registry.DefEntry{
	Name:  "DiskStageDef",
	Key:   "prop_f62638fa89d02126",
	Const: "disk_stage",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → (num → num) → int) → " +
		"num → " +
		"disk_gate → " +
		"(num → disk_slab_kit) → " +
		"bool",
	Equations: []string{
		"∀α K T N D p z t:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀F:(num → (num → num) → int). " +
			"∀m:num. " +
			"∀G:disk_gate. " +
			"∀Φ:(num → disk_slab_kit). " +
			"    disk_stage(α, K, T, N, D, p, z, t, I, s, F, m, G, Φ) ⇔ " +
			"    G.size ≤ 4 * m ∧ " +
			"    disk_gate_bounded(D, G) ∧ " +
			"    (∀q:num. " +
			"        q ∈ I ⇒ " +
			"        disk_slab_kit_well(K, " +
			"            s(q), " +
			"            16384 ^ m * diag_budget(T, t + 1), " +
			"            (K + 2) ^ m * diag_budget(T, t + 50), " +
			"            36 ^ m * diag_budget(T, p + 1), " +
			"            Φ(q))) ∧ " +
			"    (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
			"        finite(J) ∧ " +
			"        image(a, J) ⊆ I ∧ " +
			"        Σ_{i∈J} s(a(i)) ≤ N * diag_budget(T, z) ∧ " +
			"        (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ∧ " +
			"        b ≤ &0 ⇒ " +
			"        real_near(1, " +
			"            real_of_num(1) / &2 ^ (α ^ (T - m) * (N * diag_budget(T, z) * diag_budget(T, 1))), " +
			"            real_zpow(real_of_num(2), b) * Π_{i∈J} real_of_int(F(a(i), x(i))), " +
			"            disk_bundle_sum(J, " +
			"                λi:num. " +
			"                    disk_configurations({j:num | j < Φ(a(i)).size}, " +
			"                        s(a(i)), " +
			"                        Φ(a(i)).terminal, " +
			"                        Φ(a(i)).bit, " +
			"                        Φ(a(i)).socket, " +
			"                        x(i)), " +
			"                λi j:num. Φ(a(i)).exponent(j), " +
			"                λi:num. λS:set(num). Π_{j∈S} Φ(a(i)).weight(j), " +
			"                λi j k:num. Φ(a(i)).charge(j, k), " +
			"                G, " +
			"                b)) ∧ " +
			"        (∀C:(num → set(num)). " +
			"            C ∈ " +
			"            disk_accepted_tuples(J, " +
			"                λi:num. " +
			"                    disk_configurations({j:num | j < Φ(a(i)).size}, " +
			"                        s(a(i)), " +
			"                        Φ(a(i)).terminal, " +
			"                        Φ(a(i)).bit, " +
			"                        Φ(a(i)).socket, " +
			"                        x(i)), " +
			"                λi j:num. Φ(a(i)).exponent(j), " +
			"                λi j k:num. Φ(a(i)).charge(j, k), " +
			"                G, " +
			"                b) ⇒ " +
			"            Σ_{i∈J} Σ_{j∈C(i)} (4 * α * (K + 1)) ^ Φ(a(i)).heat(j) ≤ " +
			"            α ^ (T - m) * (N * diag_budget(T, z) * diag_budget(T, 1)) ∧ " +
			"            (0 < m ⇒ -&D ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(j))))",
	},
})}
