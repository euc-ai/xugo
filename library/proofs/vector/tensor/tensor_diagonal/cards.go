package tensor_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/fast_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_compression"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_sparsity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_host"
	"github.com/euc-ai/xugo/library/registry"
)

var CableAssembly = cableAssemblyThm{family.Add(registry.ProofEntry{
	Name: "CableAssembly",
	Key:  "prop_f58dd6f5eb84fa59",
	Reading: "Assembling processor disks along reversed hypercube cables preserves " +
		"the input dependence and gives the intermediate graph defect at most NL.",
	Deps: []registry.EntryLike{
		disk_compression.CircuitCompression,
		diagonal_host.CubeCables,
		port_sparsity.DiskSparse,
		port_map.PortAreaSplit,
	},
	Build: family.Card(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀L n:num. " +
			"∀b:(num → num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"diag_cable_assembly(V, σ, p, L, n, b)",
		},
		Conclusion: "port_limited(V, σ, 2 ^ L * L) ∧ port_sparse(V, σ, 2 ^ L * L)",
	},
		"Use one wiring for every input and count actual ports at cuts. Reversed "+
			"slots cancel internal area contributions. Test the first-coordinate sum "+
			"on each directed cable end to obtain Limited(NL), then apply DiskSparse."),
})}

var SlabEncoding = slabEncodingThm{family.Add(registry.ProofEntry{
	Name: "SlabEncoding",
	Key:  "prop_3faa5eecc793bc06",
	Reading: "For each first-stage system a bounded disk computes each group’s signed " +
		"multiplicity at its prescribed size, exponent and ordered list of net charges. The " +
		"active terminal lengths fit the second-stage budget even after compression overhead.",
	Deps: []registry.EntryLike{
		fast_separator.FastSeparator,
		disk_compression.CircuitCompression,
		diagonal_host.MessageCodec,
	},
	Build: family.Card(Statement{
		Hypotheses: []string{
			"disk_crossing_rule",
		},
		Conclusion: "∃M:num. " +
			"∀A T n L N D:num. " +
			"∀R C l:set(num). " +
			"∀c d:(num → num → int). " +
			"∀e g:(num → int). " +
			"∀b:num. " +
			"∀p:(num → num). " +
			"    M ≤ T ∧ " +
			"    diagonal_scale_at(A, T, n, L, N, D) ∧ " +
			"    b ≤ N * diag_budget(T, 10 ^ 1000 + 10 ^ 20) ∧ " +
			"    diag_row_speed(N, diag_budget(T, 1000), diag_budget(T, 10 ^ 200), R, C, l, c, d, e, g, p) ∧ " +
			"    diag_sparse_rows(T, N, R, C, l, c, d, e, g, b, p) ⇒ " +
			"    ∃w:num. " +
			"        w = diag_budget(T, 10 ^ 300) ∧ " +
			"        (∀j h:num. " +
			"            j ∈ image(p, R) ∧ h ≤ diag_budget(T, 10 ^ 950) * diag_budget(T, 10 ^ 200) ⇒ " +
			"            ∃F:((num → num) → int). " +
			"                disk_slab(diag_budget(T, 10 ^ 990), (2 + 2 * h) * w, diag_budget(T, 2000), F) ∧ " +
			"                (∀y:(num → num). " +
			"                    (∀i:num. i < (2 + 2 * h) * w ⇒ y(i) < 2) ⇒ " +
			"                    F(y) = " +
			"                    slab_signed_count(R, " +
			"                        C, " +
			"                        p, " +
			"                        c, " +
			"                        e, " +
			"                        g, " +
			"                        j, " +
			"                        h, " +
			"                        w, " +
			"                        diag_budget(T, 10 ^ 950), " +
			"                        y))) ∧ " +
			"        (∀x:num. ∀m:(num → num). " +
			"            x < 2 ^ N ∧ diag_config(N, R, C, l, c, d, e, g, b, x, m) ⇒ " +
			"            ∃G:set(num). ∃H:(num → num). ∃Y:(num → num → num). " +
			"                G = {j:num | j ∈ image(p, R) ∧ 0 < nat_sum({i:num | i ∈ R ∧ p(i) = j}, m)} ∧ " +
			"                (∀j:num. " +
			"                    j ∈ G ⇒ " +
			"                    H(j) ≤ diag_budget(T, 10 ^ 950) * diag_budget(T, 10 ^ 200) ∧ " +
			"                    (∀i:num. Y(j, i) < 2) ∧ " +
			"                    slab_distribution(R, C, p, c, e, j, m, H(j), w, Y(j))) ∧ " +
			"                nat_sum(G, λj:num. 1 + H(j)) ≤ N * diag_budget(T, 10 ^ 1000 - 10 ^ 900) ∧ " +
			"                nat_sum(G, λj:num. (2 + 2 * H(j)) * w) * diag_budget(T, 1) ≤ " +
			"                N * diag_budget(T, 10 ^ 1000 - 10 ^ 899))",
	},
		"Fix the key and list length before the input. Use padded sorted row names, check "+
			"the key, expand each emitted charge and sort by coordinate. Suppress zero totals "+
			"and compare the remaining signed totals in coordinate order, so both ends of an "+
			"exterior message use the same index. Use bounded local truth tables at the vertices "+
			"of a disk, with a deterministic swap at each wire crossing. The unique trace "+
			"retains the signed count. Sum one header and one pair of fields per surviving "+
			"coordinate. Apply group sparsity before multiplying by the compression overhead."),
})}

var PhaseACompression = phaseACompressionThm{family.Add(registry.ProofEntry{
	Name: "PhaseACompression",
	Key:  "prop_29956cc71218a522",
	Reading: "Under the crossing rule, at sufficiently large scales " +
		"every fast host admits one first-stage description meeting the size " +
		"and speed budgets and approximating all inputs modulo two within 1/4.",
	Deps: []registry.EntryLike{
		fast_separator.FastSeparator,
		disk_compression.CircuitCompression,
		diagonal_scale.DiagonalScale,
		CableAssembly,
	},
	Build: family.Card(Statement{
		Hypotheses: []string{
			"disk_crossing_rule",
		},
		Conclusion: "∃M:num. ∀a T n L N D:num. " +
			"    M ≤ T ∧ diagonal_scale_at(a, T, n, L, N, D) ⇒ " +
			"    ∀f:(num → real). " +
			"        diag_host(T, n, L, N, f) ⇒ " +
			"        ∃g:(num → real). " +
			"            diag_first(T, N, g) ∧ " +
			"            (∀x:num. x < 2 ^ N ⇒ real_near(1, real_of_num(1) / &4, f(x), g(x)))",
	},
		"Compress local tables and attach the buses by CableAssembly. Sum the size, "+
			"bit and two error budgets, retaining the defect for the second stage. Use "+
			"the common DiagonalScale scale and choose one threshold T₃₃ for all inputs."),
})}

var PhaseBCompression = phaseBCompressionThm{family.Add(registry.ProofEntry{
	Name: "PhaseBCompression",
	Key:  "prop_6f13d93f0301a5b2",
	Reading: "Under the crossing rule every first-stage description at sufficiently large scale " +
		"admits a short, fast second-stage description approximating all inputs modulo two within 1/4.",
	Deps: []registry.EntryLike{
		disk_compression.CircuitCompression,
		fast_separator.FastSeparator,
		SlabEncoding,
		diagonal_scale.DiagonalScale,
	},
	Build: family.Card(Statement{
		Hypotheses: []string{
			"disk_crossing_rule",
		},
		Conclusion: "∃M:num. ∀a T n L N D:num. " +
			"    M ≤ T ∧ diagonal_scale_at(a, T, n, L, N, D) ⇒ " +
			"    ∀f:(num → real). " +
			"        diag_first(T, N, f) ⇒ " +
			"        ∃g:(num → real). " +
			"            diag_short(T, N, g) ∧ " +
			"            (∀x:num. x < 2 ^ N ⇒ real_near(1, real_of_num(1) / &4, f(x), g(x)))",
	},
		"Reorganize the SlabEncoding slabs into a row system. Verify the second size and speed "+
			"bounds and the second approximation after exterior scaling. Choose one threshold T₃₄ "+
			"on the DiagonalScale scale so the two approximations exclude a difference of one."),
})}

var NoCrossing = noCrossingThm{family.Add(registry.ProofEntry{
	Name:    "NoCrossing",
	Key:     "prop_aa2531d826af404a",
	Reading: "No crossing elimination rule achieves every precision at arbitrarily small rate.",
	Deps: []registry.EntryLike{
		diagonal_host.UniversalHost,
		PhaseACompression,
		PhaseBCompression,
		diagonal_scale.DiagonalScale,
	},
	Build: family.Card("¬disk_crossing_rule",
		"Fix far and choose one T above all three thresholds satisfying the growth conditions of "+
			"DiagonalScale. Apply PhaseACompression and PhaseBCompression to the host of UniversalHost "+
			"to obtain one short description valid on all inputs. At the input supplied by "+
			"UniversalHost the difference is one, contradicting the combined half-unit bound modulo two."),
})}
