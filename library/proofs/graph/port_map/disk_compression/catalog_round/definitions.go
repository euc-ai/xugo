// definitions.go — the chapter's definitional layer: the expansion of a small patch into connected
// disk alternatives, the alternatives of a descriptor as a record and the predicate they satisfy,
// the shift indicators of an exponent, and the gate and charges of the clip.

package catalog_round

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"

	// The chapters whose constants the definitions spell, initialized before them.
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	_ "github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_zpow"
)

// recordRows are the recursive-type universe's rows a record's derivations read, and the pair rows
// its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// DiskPatchExpandsDef — small patches expand from the width W on: every window on at most K
// vertices with a stub and tables within w ≥ W is, at its boundary value of the wide width, a sum of
// at most 2^(2w) connected disk alternatives on at most 9s vertices, each scaled by two to an
// exponent in [−L·w, (H + M)·w], its tables within the wide width, and within the narrow width
// 1000·w when the exponent is calm.
var DiskPatchExpandsDef = diskPatchExpandsDefThm{family.Define(registry.DefEntry{
	Name:  "DiskPatchExpandsDef",
	Key:   "prop_1d6a15a5f0213679",
	Const: "disk_patch_expands",
	Type:  "num → num → num → num → num → bool",
	Equations: []string{
		"∀K M L H W:num. " +
			"    disk_patch_expands(K, M, L, H, W) ⇔ " +
			"    (∀w:num. " +
			"    ∀U:set(num). " +
			"    ∀τ:(prod(num, num) → prod(num, num)). " +
			"    ∀s:num. " +
			"    ∀b:(num → prod(num, num)). " +
			"    ∀f:(num → (num → num) → int). " +
			"        W ≤ w ∧ port_window(U, τ, s, b) ∧ card(U) ≤ K ∧ 0 < s ∧ disk_tables_within(U, w, f) ⇒ " +
			"        ∃m:num. " +
			"            m ≤ 2 ^ (2 * w) ∧ " +
			"            (∃V:(num → set(num)). " +
			"            ∃σ:(num → prod(num, num) → prod(num, num)). " +
			"            ∃c:(num → num → prod(num, num)). " +
			"            ∃g:(num → num → (num → num) → int). " +
			"            ∃e:(num → int). " +
			"                (∀i:num. " +
			"                    i < m ⇒ " +
			"                    V(i) ≠ ∅ ∧ " +
			"                    port_window(V(i), σ(i), s, c(i)) ∧ " +
			"                    graph_connected(V(i), port_simple(σ(i))) ∧ " +
			"                    card(V(i)) ≤ 9 * s ∧ " +
			"                    port_disk(V(i), σ(i), s, c(i)) ∧ " +
			"                    -&(L * w) ≤ e(i) ∧ " +
			"                    e(i) ≤ &((H + M) * w) ∧ " +
			"                    disk_tables_within(V(i), 1000 * (K + 1) * w, g(i)) ∧ " +
			"                    (-&((L - M) * w) < e(i) ∧ e(i) < &(H * w) ⇒ " +
			"                        disk_tables_within(V(i), 1000 * w, g(i)))) ∧ " +
			"                (∀y:(num → num). " +
			"                    real_of_int(disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * w, f, y)) = " +
			"                    Σ_{i<m} real_zpow(&2, e(i)) * " +
			"                    real_of_int( " +
			"                        disk_boundary_value(V(i), σ(i), s, c(i), 1000 * (K + 1) * w, g(i), y)))))",
	},
})}

// DiskAlternativesData — the alternatives of a descriptor: their number, and for each a window with
// its port map and stubs, an exponent, and at each of its vertices a terminal label, a bit, a heat,
// a table and a socket at each port.
var DiskAlternativesData = family.DefineData(registry.DataEntry{
	Name:   "DiskAlternatives",
	Type:   "disk_alternatives",
	Params: []string{"B"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "disk_alternatives_pack",
			Args: []string{
				"num",
				"num → set(num)",
				"num → prod(num, num) → prod(num, num)",
				"num → num → prod(num, num)",
				"num → int",
				"num → num → num",
				"num → num → num",
				"num → num → num",
				"num → num → (num → num) → int",
				"num → num → num → prod(B, B)",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "DiskAlternativesCountDef", Const: "disk_alternatives_count", Field: "count"},
		{Name: "DiskAlternativesWindowDef", Const: "disk_alternatives_window", Field: "window"},
		{Name: "DiskAlternativesMapDef", Const: "disk_alternatives_map", Field: "map"},
		{Name: "DiskAlternativesStubDef", Const: "disk_alternatives_stub", Field: "stub"},
		{Name: "DiskAlternativesExponentDef", Const: "disk_alternatives_exponent", Field: "exponent"},
		{Name: "DiskAlternativesTerminalDef", Const: "disk_alternatives_terminal", Field: "terminal"},
		{Name: "DiskAlternativesBitDef", Const: "disk_alternatives_bit", Field: "bit"},
		{Name: "DiskAlternativesHeatDef", Const: "disk_alternatives_heat", Field: "heat"},
		{Name: "DiskAlternativesTableDef", Const: "disk_alternatives_table", Field: "table"},
		{Name: "DiskAlternativesSocketDef", Const: "disk_alternatives_socket", Field: "socket"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "DiskAlternativesInduction",
		Recursion:      "DiskAlternativesRecursion",
		Injective:      "DiskAlternativesPackInjective",
		Extensionality: "DiskAlternativesEq",
	},
	Deps: recordRows,
})

// DiskLowShiftDef — the low shift of an exponent e at the threshold x: 1 when 2e ≤ −x, else 0.
var DiskLowShiftDef = diskLowShiftDefThm{family.Define(registry.DefEntry{
	Name:  "DiskLowShiftDef",
	Key:   "prop_e3f6d56e012a0121",
	Const: "disk_low_shift",
	Type:  "num → int → num",
	Equations: []string{
		"∀x:num. ∀e:int. disk_low_shift(x, e) = COND(2 * e ≤ -&x, 1, 0)",
	},
})}

// DiskHighShiftDef — the high shift of an exponent e at the threshold x: 1 when x ≤ e, else 0.
var DiskHighShiftDef = diskHighShiftDefThm{family.Define(registry.DefEntry{
	Name:  "DiskHighShiftDef",
	Key:   "prop_10123bf5d6f60099",
	Const: "disk_high_shift",
	Type:  "num → int → num",
	Equations: []string{
		"∀x:num. ∀e:int. disk_high_shift(x, e) = COND(&x ≤ e, 1, 0)",
	},
})}

// DiskAlternativesOfDef — Λ is a set of alternatives of the descriptor (U, τ, s, b) with terminal
// labels t, bits β, tables f and heats θ: at most 2^(4w) connected windows with the descriptor's s
// stubs, exponents in the low and high windows of the margin M at the width 2w, at most 36 times as
// many vertices, as many roots and the same terminals with their bits, each the descriptor itself or
// a terminal-free disk patch when the descriptor holds no terminal; their boundary values, scaled by
// two to their exponents, sum to the descriptor's at the wide width; each pays its volume of heats
// against the descriptor's, its terminals, its stubs and the damage of its shifts; and their heats are
// at most K, their tables within the wide width and bounded by their heats, with few states.
var DiskAlternativesOfDef = diskAlternativesOfDefThm{family.Define(registry.DefEntry{
	Name: "DiskAlternativesOfDef",
	Key:  "prop_99d60c2d694f6245",
	Deps: []registry.EntryLike{
		DiskAlternativesData.Fields[0],
		DiskAlternativesData.Fields[1],
		DiskAlternativesData.Fields[2],
		DiskAlternativesData.Fields[3],
		DiskAlternativesData.Fields[4],
		DiskAlternativesData.Fields[5],
		DiskAlternativesData.Fields[6],
		DiskAlternativesData.Fields[7],
		DiskAlternativesData.Fields[8],
		DiskLowShiftDef,
		DiskHighShiftDef,
	},
	Const: "disk_alternatives_of",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → (num → num) → int) → " +
		"(num → num) → " +
		"disk_alternatives(B) → " +
		"bool",
	Equations: []string{
		"∀K M a w:num. " +
			"∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀t β:(num → num). " +
			"∀f:(num → (num → num) → int). " +
			"∀θ:(num → num). " +
			"∀Λ:disk_alternatives(B). " +
			"    disk_alternatives_of(K, M, a, w, U, τ, s, b, t, β, f, θ, Λ) ⇔ " +
			"    Λ.count ≤ 2 ^ (2 * (2 * w)) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        Λ.window(j) ≠ ∅ ∧ " +
			"        port_window(Λ.window(j), Λ.map(j), s, Λ.stub(j)) ∧ " +
			"        graph_connected(Λ.window(j), port_simple(Λ.map(j)))) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        -&(max(8 * " +
			"                (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                (1000 * (K + 1) * (180 * K) + 2 * (1000 * (K + 1)) + 4 + 2), " +
			"                2 * M + 1) * " +
			"            (2 * w)) ≤ " +
			"        Λ.exponent(j) ∧ " +
			"        Λ.exponent(j) ≤ " +
			"        &((2 * " +
			"                (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                max(8 * " +
			"                    (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                    (1000 * (K + 1) * (180 * K) + 2 * (1000 * (K + 1)) + 4 + 2), " +
			"                    2 * M + 1) + " +
			"                M) * " +
			"            (2 * w))) ∧ " +
			"    (∀j:num. j < Λ.count ⇒ card(Λ.window(j)) ≤ 36 * card(U)) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        card({u:num | u ∈ Λ.window(j) ∧ Λ.terminal(j, u) = 1}) = " +
			"        card({u:num | u ∈ U ∧ t(u) = 1})) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        {(Λ.terminal(j, u), Λ.bit(j, u)):prod(num, num) | " +
			"            u:num | " +
			"            u ∈ Λ.window(j) ∧ Λ.terminal(j, u) ≠ 0} = " +
			"        {(t(u), β(u)):prod(num, num) | u:num | u ∈ U ∧ t(u) ≠ 0}) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        Λ.window(j) = U ∧ " +
			"        Λ.map(j) = τ ∧ " +
			"        Λ.stub(j) = b ∧ " +
			"        (∀u:num. u ∈ U ⇒ Λ.terminal(j, u) = t(u)) ∨ " +
			"        ((∀u:num. u ∈ U ⇒ t(u) = 0) ∧ " +
			"            (∀u:num. u ∈ Λ.window(j) ⇒ Λ.terminal(j, u) = 0) ∧ " +
			"            port_patch(Λ.window(j), Λ.map(j), s, Λ.stub(j)) ∧ " +
			"            port_disk(Λ.window(j), Λ.map(j), s, Λ.stub(j)))) ∧ " +
			"    (∀y:(num → num). " +
			"        real_of_int(disk_boundary_value(U, τ, s, b, 1000 * (K + 1) * (2 * w), f, y)) = " +
			"        Σ_{j<Λ.count} real_zpow(&2, Λ.exponent(j)) * " +
			"        real_of_int(disk_boundary_value(Λ.window(j), " +
			"                Λ.map(j), " +
			"                s, " +
			"                Λ.stub(j), " +
			"                1000 * (K + 1) * (2 * w), " +
			"                Λ.table(j), " +
			"                y))) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ " +
			"        4 * a * (Σ_{u∈Λ.window(j)} (4 * a * (K + 1)) ^ Λ.heat(j, u)) ≤ " +
			"        Σ_{u∈U} (4 * a * (K + 1)) ^ θ(u) + " +
			"        4 * a * K * card({u:num | u ∈ U ∧ t(u) ≠ 0}) + " +
			"        36 * a * s + " +
			"        (144 * a * K * (4 * a * (K + 1)) ^ K) * " +
			"        (disk_low_shift(max(8 * " +
			"                    (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                    (1000 * (K + 1) * (180 * K) + 2 * (1000 * (K + 1)) + 4 + 2), " +
			"                    2 * M + 1) * " +
			"                (2 * w), " +
			"                Λ.exponent(j)) + " +
			"            disk_high_shift(2 * " +
			"                (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                max(8 * " +
			"                    (2 * (144 * a * K * (4 * a * (K + 1)) ^ K)) * " +
			"                    (1000 * (K + 1) * (180 * K) + 2 * (1000 * (K + 1)) + 4 + 2), " +
			"                    2 * M + 1) * " +
			"                (2 * w), " +
			"                Λ.exponent(j)))) ∧ " +
			"    (∀j u:num. j < Λ.count ∧ u ∈ Λ.window(j) ⇒ Λ.heat(j, u) ≤ K) ∧ " +
			"    (∀j:num. " +
			"        j < Λ.count ⇒ disk_tables_within(Λ.window(j), 1000 * (K + 1) * (2 * w), Λ.table(j))) ∧ " +
			"    (∀j u:num. ∀y:(num → num). " +
			"        j < Λ.count ∧ u ∈ Λ.window(j) ⇒ " +
			"        |Λ.table(j, u, y)| ≤ 2 ^ (1000 * (Λ.heat(j, u) + 1) * (2 * w))) ∧ " +
			"    (∀j u:num. " +
			"        j < Λ.count ∧ u ∈ Λ.window(j) ⇒ " +
			"        finite({y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ Λ.table(j, u, y) ≠ 0}) ∧ " +
			"        card({y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ Λ.table(j, u, y) ≠ 0}) ≤ " +
			"        2 ^ (4 * (1000 * (Λ.heat(j, u) + 1) * (2 * w))))",
	},
})}

// DiskClipGateDef — the gate of the clip: G with four more coordinates, testing that the exponent is
// at most 0, the volume at most N, the exponent at least −X and the low shifts at most N.
var DiskClipGateDef = diskClipGateDefThm{family.Define(registry.DefEntry{
	Name:  "DiskClipGateDef",
	Key:   "prop_204e6a7ae408bb6",
	Const: "disk_clip_gate",
	Type:  "disk_gate → num → num → disk_gate",
	Equations: []string{
		"∀G:disk_gate. ∀N X:num. " +
			"    disk_clip_gate(G, N, X) = " +
			"    disk_gate_append( " +
			"        disk_gate_append(disk_gate_append(disk_gate_append(G, &1, &0), &0, &N), -&1, &X), &0, &N)",
	},
})}

// DiskClipTariffDef — the tariff of the clip: the charges v at the d old coordinates, then the
// exponent e, the volume μ, the negated exponent and the shift y at the four new ones.
var DiskClipTariffDef = diskClipTariffDefThm{family.Define(registry.DefEntry{
	Name:  "DiskClipTariffDef",
	Key:   "prop_2f478e39da96be9a",
	Const: "disk_clip_tariff",
	Type:  "num → (num → int) → int → int → int → num → int",
	Equations: []string{
		"∀d:num. ∀v:(num → int). ∀e μ y:int. " +
			"    disk_clip_tariff(d, v, e, μ, y) = " +
			"    disk_coordinate_append(d + 3, " +
			"        disk_coordinate_append(d + 2, " +
			"            disk_coordinate_append(d + 1, disk_coordinate_append(d, v, e), μ), " +
			"            -e), " +
			"        y)",
	},
})}
