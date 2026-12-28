package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"

	// port_panel, the disk an assembly of a knit is.
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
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

// DiskSlabDef — a slab: F is the boundary value at width w, its labels below 2^w, of a connected
// port disk on at most K vertices with s > 0 distinct open terminals, whose tables f(v) are at most
// 2^w in absolute value.
var DiskSlabDef = diskSlabDefThm{family.Define(registry.DefEntry{
	Name:  "DiskSlabDef",
	Key:   "prop_9a2bf71f70cf498f",
	Deps:  []registry.EntryLike{},
	Const: "disk_slab",
	Type:  "num → num → num → ((num → num) → int) → bool",
	Equations: []string{
		"∀K:num. ∀s:num. ∀w:num. ∀F:((num → num) → int). " +
			"    disk_slab(K, s, w, F) ⇔ " +
			"    ∃V:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃b:(num → prod(num, num)). " +
			"    ∃f:(num → (num → num) → int). " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ K ∧ " +
			"        graph_connected(V, port_simple(σ)) ∧ " +
			"        0 < s ∧ " +
			"        injective_on({i:num | i < s}, b) ∧ " +
			"        port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"        port_disk(V, σ, s, b) ∧ " +
			"        (∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ int_of_num(2 ^ w)) ∧ " +
			"        F = disk_boundary_value(V, σ, s, b, w, f)",
	},
})}

// DiskRecordSumDef — the record sum of f over a tuple of rows: over the occurrences i ∈ J, each
// reading the slab a(i) with its r(a(i)) records, the row m(i) of multiplicities weighs f(a(i), j)
// at the record j.
var DiskRecordSumDef = diskRecordSumDefThm{family.Define(registry.DefEntry{
	Name:  "DiskRecordSumDef",
	Key:   "prop_fb3c7e3349ea2ff",
	Deps:  []registry.EntryLike{},
	Const: "disk_record_sum",
	Type:  "(num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int",
	Equations: []string{
		"∀J:(num → bool). ∀a:(num → num). ∀r:(num → num). ∀m:(num → num → num). ∀f:(num → num → int). " +
			"    disk_record_sum(J, a, r, m, f) = " +
			"    int_sum(J, λi:num. int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * f(a(i), j)))",
	},
})}

// DiskAttachedDef — an attached tuple of rows. Each occurrence i ∈ J reads the slab a(i), which has
// s(a(i)) terminals and r(a(i)) records; m gives i a row of multiplicities at most M over those
// records, is 0 past them and off J, and takes at most M copies in all. At every occurrence the
// row balances each socket letter k < 2^W (the sum of m(i, j)·u(a(i), j, k) over the records is 0)
// and reads the inputs x(i) on the terminal letters k < 2·s(a(i)) (the sum of m(i, j)·v(a(i), j, k)
// is 1 when the letter k = 2z + b has b = x(i, z) and 0 otherwise). W is the width of the socket
// letters and M the budget of records.
var DiskAttachedDef = diskAttachedDefThm{family.Define(registry.DefEntry{
	Name:  "DiskAttachedDef",
	Key:   "prop_5b4a7aa7d1085725",
	Deps:  []registry.EntryLike{},
	Const: "disk_attached",
	Type: "num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀W:num. " +
			"∀M:num. " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀m:(num → num → num). " +
			"    disk_attached(W, M, s, r, u, v, J, a, x, m) ⇔ " +
			"    m ∈ " +
			"    indexed_functions(J, " +
			"        λi:num. λj:num. 0, " +
			"        λi:num. indexed_functions({j:num | j < r(a(i))}, λj:num. 0, λj:num. {h:num | h ≤ M})) ∧ " +
			"    nat_sum(J, λi:num. nat_sum({j:num | j < r(a(i))}, m(i))) ≤ M ∧ " +
			"    (∀i:num. " +
			"        i ∈ J ⇒ " +
			"        (∀k:num. " +
			"            k < 2 ^ W ⇒ " +
			"            int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * u(a(i), j, k)) = " +
			"            int_of_num(0)) ∧ " +
			"        (∀k:num. " +
			"            k < 2 * s(a(i)) ⇒ " +
			"            int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * v(a(i), j, k)) = " +
			"            int_of_num(bit_value(rem(k, 2) = x(i, div(k, 2))))))",
	},
})}

// DiskBatchDef — a batch: finitely many slabs F(i), i ∈ I, with s(i) terminals each, on at most K
// vertices and at width w.
var DiskBatchDef = diskBatchDefThm{family.Define(registry.DefEntry{
	Name: "DiskBatchDef",
	Key:  "prop_afcbd1c9a9f2430f",
	Deps: []registry.EntryLike{
		DiskSlabDef,
	},
	Const: "disk_batch",
	Type:  "num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool",
	Equations: []string{
		"∀K:num. ∀w:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int). " +
			"    disk_batch(K, w, I, s, F) ⇔ finite(I) ∧ (∀i:num. i ∈ I ⇒ disk_slab(K, s(i), w, F(i)))",
	},
})}

// DiskBundleDef — the bundle: the sum, over the attached tuples of rows m (letter width W, budget
// M, terminals s, records r, socket letters u, terminal letters v, occurrences J, the slab a(i) of
// an occurrence, inputs x) that the gate accepts, of two to the exponent times the weight of m.
// The exponent of m is the exterior exponent b plus the record sum of the exponents e, the weight
// the product over the occurrences and their records of g(a(i), j)^m(i, j). The gate accepts m
// when its exponent lies in [−D, 0], D the depth, and at each of its d coordinates k the slope
// l(k) times b plus the record sum of the charges c(·, ·, k) is at most the limit h(k).
var DiskBundleDef = diskBundleDefThm{family.Define(registry.DefEntry{
	Name: "DiskBundleDef",
	Key:  "prop_b1f04b6cd683d0e4",
	Deps: []registry.EntryLike{
		DiskAttachedDef,
		DiskRecordSumDef,
	},
	Const: "disk_bundle",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"int → " +
		"real",
	Equations: []string{
		"∀W:num. " +
			"∀M:num. " +
			"∀D:num. " +
			"∀d:num. " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀e:(num → num → int). " +
			"∀g:(num → num → int). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀c:(num → num → num → int). " +
			"∀l:(num → int). " +
			"∀h:(num → int). " +
			"∀J:(num → bool). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int. " +
			"    disk_bundle(W, M, D, d, s, r, e, g, u, v, c, l, h, J, a, x, b) = " +
			"    real_sum({m:num → num → num | " +
			"            disk_attached(W, M, s, r, u, v, J, a, x, m) ∧ " +
			"            -int_of_num(D) ≤ b + disk_record_sum(J, a, r, m, e) ∧ " +
			"            b + disk_record_sum(J, a, r, m, e) ≤ int_of_num(0) ∧ " +
			"            (∀k:num. " +
			"                k < d ⇒ " +
			"                b * l(k) + disk_record_sum(J, a, r, m, λi:num. λj:num. c(i, j, k)) ≤ h(k))}, " +
			"        λm:(num → num → num). " +
			"            real_zpow(real_of_num(2), b + disk_record_sum(J, a, r, m, e)) * " +
			"            real_of_int(int_product(J, " +
			"                    λi:num. int_product({j:num | j < r(a(i))}, λj:num. g(a(i), j) ^ m(i, j)))))",
	},
})}

// DiskBalancedDef — records balance their sockets at a multiplicity: over R, each record i counted
// m(i) times, every socket is carried at the four ports as often as its reverse. The plain balance
// of a set is the multiplicity one, `disk_balanced(S, κ, λj. 1)`.
var DiskBalancedDef = diskBalancedDefThm{family.Define(registry.DefEntry{
	Name:  "DiskBalancedDef",
	Key:   "prop_a936937e6505f727",
	Const: "disk_balanced",
	Type:  "set(A) → (A → num → prod(B, B)) → (A → num) → bool",
	Equations: []string{
		"∀R:set(A). ∀κ:(A → num → prod(B, B)). ∀m:(A → num). " +
			"    disk_balanced(R, κ, m) ⇔ " +
			"    (∀k:prod(B, B). " +
			"        Σ_{i∈R} m(i) * card({p:num | p < 4 ∧ κ(i, p) = pair_swap(k)}) = " +
			"        Σ_{i∈R} m(i) * card({p:num | p < 4 ∧ κ(i, p) = k}))",
	},
})}

// DiskConfigurationsDef — the configurations of a knit at the input y: the sets S of its records
// whose sockets balance, with exactly one root (terminal label 1), every record of S at a terminal
// z < n showing the input bit y(z) there.
var DiskConfigurationsDef = diskConfigurationsDefThm{family.Define(registry.DefEntry{
	Name:  "DiskConfigurationsDef",
	Key:   "prop_e82340344f284cdd",
	Deps:  []registry.EntryLike{DiskBalancedDef},
	Const: "disk_configurations",
	Type: "set(A) → " +
		"num → " +
		"(A → num) → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"(num → num) → " +
		"set(set(A))",
	MembershipRead: true,
	Equations: []string{
		"∀R:set(A). ∀n:num. ∀t β:(A → num). ∀κ:(A → num → prod(B, B)). ∀y:(num → num). " +
			"    disk_configurations(R, n, t, β, κ, y) = " +
			"    {S:set(A) | " +
			"        S ⊆ R ∧ " +
			"        disk_balanced(S, κ, λj:A. 1) ∧ " +
			"        card({j:A | j ∈ S ∧ t(j) = 1}) = 1 ∧ " +
			"        (∀j:A. ∀z:num. j ∈ S ∧ z < n ∧ t(j) = z + 1 ⇒ β(j) = y(z))}",
	},
})}

// SocketsJoinedDef — the port map σ joins the sockets of the records f places on V: every dart of
// V is joined to one carrying its reversed socket.
var SocketsJoinedDef = socketsJoinedDefThm{family.Define(registry.DefEntry{
	Name:  "SocketsJoinedDef",
	Key:   "prop_47a1aea68f783762",
	Const: "sockets_joined",
	Type: "set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → A) → " +
		"(A → num → prod(B, B)) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀f:(num → A). ∀κ:(A → num → prod(B, B)). " +
			"    sockets_joined(V, σ, f, κ) ⇔ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ⇒ κ(f(fst(σ(d))), snd(σ(d))) = pair_swap(κ(f(fst(d)), snd(d))))",
	},
})}

// KnitAssemblyDef — an assembly of records of R: f places them on a finite nonempty set V of
// vertices, the port map σ on V joins their sockets, and at most one of them is a root.
var KnitAssemblyDef = knitAssemblyDefThm{family.Define(registry.DefEntry{
	Name:  "KnitAssemblyDef",
	Key:   "prop_cdc128ea66787002",
	Deps:  []registry.EntryLike{SocketsJoinedDef},
	Const: "knit_assembly",
	Type: "set(A) → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"set(num) → " +
		"(num → A) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"bool",
	Equations: []string{
		"∀R:set(A). " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"    knit_assembly(R, t, κ, V, f, σ) ⇔ " +
			"    finite(V) ∧ " +
			"    V ≠ ∅ ∧ " +
			"    image(f, V) ⊆ R ∧ " +
			"    port_map_on(V, σ) ∧ " +
			"    sockets_joined(V, σ, f, κ) ∧ " +
			"    card({v:num | v ∈ V ∧ t(f(v)) = 1}) ≤ 1",
	},
})}

// KnitDiskDef — an assembly is a knit's disk: its sockets are one-to-one on the darts, and the port
// map is a panel with n terminals marked by the records' terminal labels.
var KnitDiskDef = knitDiskDefThm{family.Define(registry.DefEntry{
	Name:  "KnitDiskDef",
	Key:   "prop_8cd5afab518c3e97",
	Const: "knit_disk",
	Type: "num → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"set(num) → " +
		"(num → A) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"bool",
	Equations: []string{
		"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"    knit_disk(n, t, κ, V, f, σ) ⇔ " +
			"    injective_on(port_darts(V), λd:prod(num, num). κ(f(fst(d)), snd(d))) ∧ " +
			"    port_panel(V, σ, n, λv:num. t(f(v)))",
	},
})}

// DiskKnitDef — a knit: records R with terminal labels t (0 for none, i + 1 for terminal i) and a
// socket, an ordered pair of keys, at each of the four ports, every assembly of which is a disk with
// n terminals.
var DiskKnitDef = diskKnitDefThm{family.Define(registry.DefEntry{
	Name:  "DiskKnitDef",
	Key:   "prop_883ec7983940497",
	Deps:  []registry.EntryLike{KnitAssemblyDef, KnitDiskDef},
	Const: "disk_knit",
	Type:  "set(A) → num → (A → num) → (A → num → prod(B, B)) → bool",
	Equations: []string{
		"∀R:set(A). ∀n:num. ∀t:(A → num). ∀κ:(A → num → prod(B, B)). " +
			"    disk_knit(R, n, t, κ) ⇔ " +
			"    (∀V:set(num). ∀f:(num → A). ∀σ:(prod(num, num) → prod(num, num)). " +
			"        knit_assembly(R, t, κ, V, f, σ) ⇒ knit_disk(n, t, κ, V, f, σ))",
	},
})}

// SocketLabelDef — a socket labelled ℓ: each of its two keys paired with the label.
var SocketLabelDef = socketLabelDefThm{family.Define(registry.DefEntry{
	Name:  "SocketLabelDef",
	Key:   "prop_64eceaaf68de71ec",
	Const: "socket_label",
	Type:  "prod(B, B) → num → prod(prod(B, num), prod(B, num))",
	Equations: []string{
		"∀k:prod(B, B). ∀ℓ:num. socket_label(k, ℓ) = ((fst(k), ℓ), (snd(k), ℓ))",
	},
})}

// SocketLetterDef — the socket letter ℓ of the record j under the coding c: the ports of j whose
// socket is coded ℓ, less those whose reversed socket is.
var SocketLetterDef = socketLetterDefThm{family.Define(registry.DefEntry{
	Name:  "SocketLetterDef",
	Key:   "prop_cc475745ef63c820",
	Const: "socket_letter",
	Type:  "(num → num → prod(B, B)) → (prod(B, B) → num) → num → num → int",
	Equations: []string{
		"∀κ:(num → num → prod(B, B)). ∀c:(prod(B, B) → num). ∀j ℓ:num. " +
			"    socket_letter(κ, c, j, ℓ) = " +
			"    &card({p:num | p < 4 ∧ c(κ(j, p)) = ℓ}) - &card({p:num | p < 4 ∧ c(pair_swap(κ(j, p))) = ℓ})",
	},
})}

// TerminalLetterDef — the terminal letter k = 2z + b of the record j: 1 when j sits at terminal z
// with the bit b, and 0 otherwise.
var TerminalLetterDef = terminalLetterDefThm{family.Define(registry.DefEntry{
	Name:  "TerminalLetterDef",
	Key:   "prop_21532f9ab0648ba4",
	Const: "terminal_letter",
	Type:  "(num → num) → (num → num) → num → num → int",
	Equations: []string{
		"∀t β:(num → num). ∀j k:num. " +
			"    terminal_letter(t, β, j, k) = &bit_value(t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2))",
	},
})}

// KnitProjectionDef — π projects the records R onto the records Q of another knit: it lands in Q,
// keeps each record's terminal label and bit, and carries matched sockets to matched sockets.
var KnitProjectionDef = knitProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "KnitProjectionDef",
	Key:   "prop_17517a31c63a28f6",
	Const: "knit_projection",
	Type: "set(A) → " +
		"(A → num) → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"set(C) → " +
		"(C → num) → " +
		"(C → num) → " +
		"(C → num → prod(D, D)) → " +
		"(A → C) → " +
		"bool",
	Equations: []string{
		"∀R:set(A). " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀Q:set(C). " +
			"∀τ γ:(C → num). " +
			"∀ρ:(C → num → prod(D, D)). " +
			"∀π:(A → C). " +
			"    knit_projection(R, t, β, κ, Q, τ, γ, ρ, π) ⇔ " +
			"    image(π, R) ⊆ Q ∧ " +
			"    (∀j:A. j ∈ R ⇒ τ(π(j)) = t(j) ∧ γ(π(j)) = β(j)) ∧ " +
			"    (∀j h:A. ∀a b:num. " +
			"        j ∈ R ∧ h ∈ R ∧ a < 4 ∧ b < 4 ∧ κ(j, a) = pair_swap(κ(h, b)) ⇒ " +
			"        ρ(π(j), a) = pair_swap(ρ(π(h), b)))",
	},
})}

// DiskGateData — a gate: its number of coordinates, and at each coordinate a slope and a limit.
var DiskGateData = family.DefineData(registry.DataEntry{
	Name: "DiskGate",
	Type: "disk_gate",
	Constructors: []proof.DataConstructorSpec{
		{Name: "disk_gate_of", Args: []string{"num", "num → int", "num → int"}},
	},
	Fields: []registry.DataField{
		{Name: "DiskGateSizeDef", Const: "disk_gate_size", Field: "size"},
		{Name: "DiskGateSlopeDef", Const: "disk_gate_slope", Field: "slope"},
		{Name: "DiskGateLimitDef", Const: "disk_gate_limit", Field: "limit"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "DiskGateInduction",
		Recursion:      "DiskGateRecursion",
		Injective:      "DiskGateOfInjective",
		Extensionality: "DiskGateEq",
	},
	Deps: recordRows,
})

// DiskGatePassesDef — the gate G passes the charges v at the exterior exponent b: at each of its
// coordinates k, b times the slope plus v(k) is at most the limit.
var DiskGatePassesDef = diskGatePassesDefThm{family.Define(registry.DefEntry{
	Name:  "DiskGatePassesDef",
	Key:   "prop_8e736df01964b7fd",
	Deps:  []registry.EntryLike{DiskGateData.Fields[0], DiskGateData.Fields[1], DiskGateData.Fields[2]},
	Const: "disk_gate_passes",
	Type:  "disk_gate → int → (num → int) → bool",
	Equations: []string{
		"∀G:disk_gate. ∀b:int. ∀v:(num → int). " +
			"    disk_gate_passes(G, b, v) ⇔ (∀k:num. k < G.size ⇒ b * G.slope(k) + v(k) ≤ G.limit(k))",
	},
})}

// DiskGateBoundedDef — the gate is bounded by D: its slopes are at most 1 and its limits at most D
// in absolute value.
var DiskGateBoundedDef = diskGateBoundedDefThm{family.Define(registry.DefEntry{
	Name:  "DiskGateBoundedDef",
	Key:   "prop_c273443d1b463a70",
	Deps:  []registry.EntryLike{DiskGateData.Fields[0], DiskGateData.Fields[1], DiskGateData.Fields[2]},
	Const: "disk_gate_bounded",
	Type:  "num → disk_gate → bool",
	Equations: []string{
		"∀D:num. ∀G:disk_gate. " +
			"    disk_gate_bounded(D, G) ⇔ (∀k:num. k < G.size ⇒ |G.slope(k)| ≤ &1 ∧ |G.limit(k)| ≤ &D)",
	},
})}

// DiskCoordinateAppendDef — v with the value y appended at the coordinate d: v below d, y from d on.
var DiskCoordinateAppendDef = diskCoordinateAppendDefThm{family.Define(registry.DefEntry{
	Name:  "DiskCoordinateAppendDef",
	Key:   "prop_4e1c810a85f33f86",
	Const: "disk_coordinate_append",
	Type:  "num → (num → int) → int → num → int",
	Equations: []string{
		"∀d:num. ∀v:(num → int). ∀y:int. disk_coordinate_append(d, v, y) = (λk:num. COND(k < d, v(k), y))",
	},
})}

// DiskGateAppendDef — the gate G with one more coordinate, of slope l and limit h.
var DiskGateAppendDef = diskGateAppendDefThm{family.Define(registry.DefEntry{
	Name: "DiskGateAppendDef",
	Key:  "prop_8a170eeee6a1cc85",
	Deps: []registry.EntryLike{
		DiskGateData.Fields[0],
		DiskGateData.Fields[1],
		DiskGateData.Fields[2],
		DiskCoordinateAppendDef,
	},
	Const: "disk_gate_append",
	Type:  "disk_gate → int → int → disk_gate",
	Equations: []string{
		"∀G:disk_gate. ∀l h:int. " +
			"    disk_gate_append(G, l, h) = " +
			"    disk_gate_of(G.size + 1, " +
			"        disk_coordinate_append(G.size, G.slope, l), " +
			"        disk_coordinate_append(G.size, G.limit, h))",
	},
})}

// DiskAcceptedTuplesDef — the tuples the gate accepts: the choices C of one set C(i) ∈ X(i) at each
// occurrence i ∈ J whose summed charges c the gate passes at the exterior exponent b, and whose
// exponent, b plus the summed exponents e, is at most 0.
var DiskAcceptedTuplesDef = diskAcceptedTuplesDefThm{family.Define(registry.DefEntry{
	Name:  "DiskAcceptedTuplesDef",
	Key:   "prop_20b6eafc5d4d2934",
	Deps:  []registry.EntryLike{DiskGatePassesDef},
	Const: "disk_accepted_tuples",
	Type: "set(num) → " +
		"(num → set(set(E))) → " +
		"(num → E → int) → " +
		"(num → E → num → int) → " +
		"disk_gate → " +
		"int → " +
		"set(num → set(E))",
	MembershipRead: true,
	Equations: []string{
		"∀J:set(num). " +
			"∀X:(num → set(set(E))). " +
			"∀e:(num → E → int). " +
			"∀c:(num → E → num → int). " +
			"∀G:disk_gate. " +
			"∀b:int. " +
			"    disk_accepted_tuples(J, X, e, c, G, b) = " +
			"    {C:num → set(E) | " +
			"        C ∈ indexed_functions(J, λi:num. ∅, X) ∧ " +
			"        disk_gate_passes(G, b, λk:num. Σ_{i∈J} Σ_{j∈C(i)} c(i, j, k)) ∧ " +
			"        b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j) ≤ &0}",
	},
})}

// DiskBundleSumDef — the bundle sum: over the accepted tuples C, two to the exponent of C times the
// product of the weights ω(i, C(i)) of its sets.
var DiskBundleSumDef = diskBundleSumDefThm{family.Define(registry.DefEntry{
	Name:  "DiskBundleSumDef",
	Key:   "prop_a4212780fc8be810",
	Deps:  []registry.EntryLike{DiskAcceptedTuplesDef},
	Const: "disk_bundle_sum",
	Type: "set(num) → " +
		"(num → set(set(E))) → " +
		"(num → E → int) → " +
		"(num → set(E) → int) → " +
		"(num → E → num → int) → " +
		"disk_gate → " +
		"int → " +
		"real",
	Equations: []string{
		"∀J:set(num). " +
			"∀X:(num → set(set(E))). " +
			"∀e:(num → E → int). " +
			"∀ω:(num → set(E) → int). " +
			"∀c:(num → E → num → int). " +
			"∀G:disk_gate. " +
			"∀b:int. " +
			"    disk_bundle_sum(J, X, e, ω, c, G, b) = " +
			"    Σ_{C∈disk_accepted_tuples(J, X, e, c, G, b)} real_zpow(&2, b + Σ_{i∈J} Σ_{j∈C(i)} e(i, j)) * " +
			"    real_of_int(Π_{i∈J} ω(i, C(i)))",
	},
})}

// DiskSlabKitData — a slab's kit: its number of records and, at each record, its socket at each
// port, its terminal label, bit, heat, exponent and weight, and its charge at each gate coordinate.
var DiskSlabKitData = family.DefineData(registry.DataEntry{
	Name: "DiskSlabKit",
	Type: "disk_slab_kit",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "disk_slab_kit_of",
			Args: []string{
				"num",
				"num → num → prod(num, num)",
				"num → num",
				"num → num",
				"num → num",
				"num → int",
				"num → int",
				"num → num → int",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "DiskSlabKitSizeDef", Const: "disk_slab_kit_size", Field: "size"},
		{Name: "DiskSlabKitSocketDef", Const: "disk_slab_kit_socket", Field: "socket"},
		{Name: "DiskSlabKitTerminalDef", Const: "disk_slab_kit_terminal", Field: "terminal"},
		{Name: "DiskSlabKitBitDef", Const: "disk_slab_kit_bit", Field: "bit"},
		{Name: "DiskSlabKitHeatDef", Const: "disk_slab_kit_heat", Field: "heat"},
		{Name: "DiskSlabKitExponentDef", Const: "disk_slab_kit_exponent", Field: "exponent"},
		{Name: "DiskSlabKitWeightDef", Const: "disk_slab_kit_weight", Field: "weight"},
		{Name: "DiskSlabKitChargeDef", Const: "disk_slab_kit_charge", Field: "charge"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "DiskSlabKitInduction",
		Recursion:      "DiskSlabKitRecursion",
		Injective:      "DiskSlabKitOfInjective",
		Extensionality: "DiskSlabKitEq",
	},
	Deps: recordRows,
})

// DiskSlabKitWellDef — a well kit for a slab with n terminals: n is positive and at most A, the
// records form a knit, each has a bit, a terminal label at most n, a heat at most K, an exponent and
// charges at most Z and a weight at most 2^((heat + 1)·w), at most 2^((v + 1)·w) records have heat at
// most v, and every configuration at an input of bits has at most A records.
var DiskSlabKitWellDef = diskSlabKitWellDefThm{family.Define(registry.DefEntry{
	Name: "DiskSlabKitWellDef",
	Key:  "prop_2d0a65c68197fb0f",
	Deps: []registry.EntryLike{
		DiskSlabKitData.Fields[0],
		DiskSlabKitData.Fields[1],
		DiskSlabKitData.Fields[2],
		DiskSlabKitData.Fields[3],
		DiskSlabKitData.Fields[4],
		DiskSlabKitData.Fields[5],
		DiskSlabKitData.Fields[6],
		DiskSlabKitData.Fields[7],
		DiskKnitDef,
		DiskConfigurationsDef,
	},
	Const: "disk_slab_kit_well",
	Type:  "num → num → num → num → num → disk_slab_kit → bool",
	Equations: []string{
		"∀K n w Z A:num. ∀X:disk_slab_kit. " +
			"    disk_slab_kit_well(K, n, w, Z, A, X) ⇔ " +
			"    (0 < n ∧ n ≤ A) ∧ " +
			"    disk_knit({j:num | j < X.size}, n, X.terminal, X.socket) ∧ " +
			"    (∀j:num. " +
			"        j < X.size ⇒ " +
			"        X.bit(j) < 2 ∧ " +
			"        X.terminal(j) ≤ n ∧ " +
			"        X.heat(j) ≤ K ∧ " +
			"        |X.exponent(j)| ≤ &Z ∧ " +
			"        |X.weight(j)| ≤ &(2 ^ ((X.heat(j) + 1) * w)) ∧ " +
			"        (∀k:num. |X.charge(j, k)| ≤ &Z)) ∧ " +
			"    (∀v:num. card({j:num | j < X.size ∧ X.heat(j) ≤ v}) ≤ 2 ^ ((v + 1) * w)) ∧ " +
			"    (∀y:(num → num). ∀S:set(num). " +
			"        (∀i:num. i < n ⇒ y(i) < 2) ∧ S ∈ «kit configurations»(n, X, y) ⇒ card(S) ≤ A)",
	},
})}

// DiskLiesOverDef — the kit's configurations X lie over the sets O through Φ: X is finite, Φ(S) ∈ O
// carries the exponent of S and its charges at the d gate coordinates, and the weight ω(T) of each
// T ∈ O is the sum, over the configurations Φ carries to T, of the product of their weights.
var DiskLiesOverDef = diskLiesOverDefThm{family.Define(registry.DefEntry{
	Name:  "DiskLiesOverDef",
	Key:   "prop_c70399bbb2f8a9c4",
	Const: "disk_lies_over",
	Type: "num → " +
		"set(set(D)) → " +
		"(D → int) → " +
		"(D → num → int) → " +
		"(set(D) → int) → " +
		"(set(E) → set(D)) → " +
		"set(set(E)) → " +
		"(E → int) → " +
		"(E → num → int) → " +
		"(E → int) → " +
		"bool",
	Equations: []string{
		"∀d:num. " +
			"∀O:set(set(D)). " +
			"∀e':(D → int). " +
			"∀c':(D → num → int). " +
			"∀ω:(set(D) → int). " +
			"∀Φ:(set(E) → set(D)). " +
			"∀X:set(set(E)). " +
			"∀e:(E → int). " +
			"∀c:(E → num → int). " +
			"∀g:(E → int). " +
			"    disk_lies_over(d, O, e', c', ω, Φ, X, e, c, g) ⇔ " +
			"    finite(X) ∧ " +
			"    (∀S:set(E). " +
			"        S ∈ X ⇒ " +
			"        Φ(S) ∈ O ∧ " +
			"        Σ_{q∈Φ(S)} e'(q) = Σ_{j∈S} e(j) ∧ " +
			"        (∀k:num. k < d ⇒ Σ_{q∈Φ(S)} c'(q, k) = Σ_{j∈S} c(j, k))) ∧ " +
			"    (∀T:set(D). T ∈ O ⇒ ω(T) = Σ_{S∈{S:set(E) | S ∈ X ∧ Φ(S) = T}} Π_{j∈S} g(j))",
	},
})}

// DiskLiftsDef — the lifts of S along ν: the sets T of full records of Q that ν maps one-to-one onto
// S and whose sockets χ balance.
var DiskLiftsDef = diskLiftsDefThm{family.Define(registry.DefEntry{
	Name:           "DiskLiftsDef",
	Key:            "prop_6e0434d2f0113235",
	Deps:           []registry.EntryLike{DiskBalancedDef},
	Const:          "disk_lifts",
	Type:           "set(D) → (D → A) → (D → num → prod(C, C)) → set(A) → set(set(D))",
	MembershipRead: true,
	Equations: []string{
		"∀Q:set(D). ∀ν:(D → A). ∀χ:(D → num → prod(C, C)). ∀S:set(A). " +
			"    disk_lifts(Q, ν, χ, S) = " +
			"    {T:set(D) | T ⊆ Q ∧ bijective_on(T, S, ν) ∧ disk_balanced(T, χ, λj:D. 1)}",
	},
})}

// DiskWindowAssemblyDef — the assembly (V, f, σ) of the records T is read off the windows of P
// through q and π: q names the window of each vertex and π its vertex there, f takes the window's
// record, σ joins the sockets, one-to-one on the darts, inside a window as the window's own map τ
// does and out of it exactly at the window's stubs.
var DiskWindowAssemblyDef = diskWindowAssemblyDefThm{family.Define(registry.DefEntry{
	Name:  "DiskWindowAssemblyDef",
	Key:   "prop_a46feb893a51e2bd",
	Deps:  []registry.EntryLike{SocketsJoinedDef},
	Const: "disk_window_assembly",
	Type: "(A → num → prod(B, B)) → " +
		"(C → set(num)) → " +
		"(C → prod(num, num) → prod(num, num)) → " +
		"(C → num) → " +
		"(C → num → prod(num, num)) → " +
		"(C → num → A) → " +
		"set(C) → " +
		"set(A) → " +
		"set(num) → " +
		"(num → A) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → C) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀κ:(A → num → prod(B, B)). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:set(C). " +
			"∀T:set(A). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → C). " +
			"∀π:(num → num). " +
			"    disk_window_assembly(κ, U, τ, s, b, ρ, P, T, V, f, σ, q, π) ⇔ " +
			"    port_map_on(V, σ) ∧ " +
			"    image(f, V) = T ∧ " +
			"    sockets_joined(V, σ, f, κ) ∧ " +
			"    injective_on(port_darts(V), λd:prod(num, num). κ(f(fst(d)), snd(d))) ∧ " +
			"    image(q, V) = P ∧ " +
			"    (∀i:C. i ∈ P ⇒ bijective_on({v:num | v ∈ V ∧ q(v) = i}, U(i), π)) ∧ " +
			"    (∀v:num. v ∈ V ⇒ f(v) = ρ(q(v), π(v))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ∧ q(fst(σ(d))) = q(fst(d)) ⇒ " +
			"        port_dart_map(π, σ(d)) = τ(q(fst(d)), port_dart_map(π, d))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ⇒ " +
			"        (q(fst(σ(d))) ≠ q(fst(d)) ⇔ " +
			"            port_dart_map(π, d) ∈ port_boundary(s(q(fst(d))), b(q(fst(d))))))",
	},
})}

// DiskSlabKitWellTerminals — a well kit's slab has terminals, at most A of them.
var DiskSlabKitWellTerminals = diskSlabKitWellTerminalsThm{family.Add(registry.ProofEntry{
	Name:  "DiskSlabKitWellTerminals",
	Key:   "prop_798f4087a73a2e95",
	Build: DiskSlabKitWellDef.Entry().Conjunct("0 < n ∧ n ≤ A"),
})}

// DiskSlabKitWellKnit — the records of a well kit form a knit.
var DiskSlabKitWellKnit = diskSlabKitWellKnitThm{family.Add(registry.ProofEntry{
	Name: "DiskSlabKitWellKnit",
	Key:  "prop_a257ee7dd789d750",
	Build: DiskSlabKitWellDef.Entry().Conjunct(
		"disk_knit({j:num | j < X.size}, n, X.terminal, X.socket)"),
})}

// DiskSlabKitWellBounds — each record of a well kit has a bit, a terminal label at most n, a heat
// at most K, an exponent and charges at most Z and a weight at most 2^((heat + 1)·w).
var DiskSlabKitWellBounds = diskSlabKitWellBoundsThm{family.Add(registry.ProofEntry{
	Name: "DiskSlabKitWellBounds",
	Key:  "prop_cb4b86a37117c98f",
	Build: DiskSlabKitWellDef.Entry().Conjunct(Statement{
		Binders:    "∀j:num.",
		Hypotheses: []string{"j < X.size"},
		Conclusion: "X.bit(j) < 2 ∧ " +
			"X.terminal(j) ≤ n ∧ " +
			"X.heat(j) ≤ K ∧ " +
			"|X.exponent(j)| ≤ &Z ∧ " +
			"|X.weight(j)| ≤ &(2 ^ ((X.heat(j) + 1) * w)) ∧ " +
			"(∀k:num. |X.charge(j, k)| ≤ &Z)",
	}),
})}

// DiskSlabKitWellCounted — a well kit has at most 2^((v + 1)·w) records of heat at most v.
var DiskSlabKitWellCounted = diskSlabKitWellCountedThm{family.Add(registry.ProofEntry{
	Name: "DiskSlabKitWellCounted",
	Key:  "prop_57c5ffe4463168c2",
	Build: DiskSlabKitWellDef.Entry().Conjunct(
		"∀v:num. card({j:num | j < X.size ∧ X.heat(j) ≤ v}) ≤ 2 ^ ((v + 1) * w)"),
})}

// DiskSlabKitWellSized — every configuration of a well kit at an input of bits has at most A
// records.
var DiskSlabKitWellSized = diskSlabKitWellSizedThm{family.Add(registry.ProofEntry{
	Name: "DiskSlabKitWellSized",
	Key:  "prop_d3081fd25a512c24",
	Build: DiskSlabKitWellDef.Entry().Conjunct(Statement{
		Binders:    "∀y:(num → num). ∀S:set(num).",
		Hypotheses: []string{"∀i:num. i < n ⇒ y(i) < 2", "S ∈ «kit configurations»(n, X, y)"},
		Conclusion: "card(S) ≤ A",
	}),
})}

// DiskWindowAssemblyPortMap — an assembly read off windows is a port map.
var DiskWindowAssemblyPortMap = diskWindowAssemblyPortMapThm{family.Add(registry.ProofEntry{
	Name:  "DiskWindowAssemblyPortMap",
	Key:   "prop_ae17b5699e3c16a5",
	Build: DiskWindowAssemblyDef.Entry().Conjunct("port_map_on(V, σ)"),
})}

// DiskWindowAssemblyRecords — it places exactly the records T.
var DiskWindowAssemblyRecords = diskWindowAssemblyRecordsThm{family.Add(registry.ProofEntry{
	Name:  "DiskWindowAssemblyRecords",
	Key:   "prop_634d21e589491528",
	Build: DiskWindowAssemblyDef.Entry().Conjunct("image(f, V) = T"),
})}

// DiskWindowAssemblyJoined — its port map joins the sockets of its records.
var DiskWindowAssemblyJoined = diskWindowAssemblyJoinedThm{family.Add(registry.ProofEntry{
	Name:  "DiskWindowAssemblyJoined",
	Key:   "prop_86f7858b55d48ade",
	Build: DiskWindowAssemblyDef.Entry().Conjunct("sockets_joined(V, σ, f, κ)"),
})}

// DiskWindowAssemblyOneToOne — its sockets are one-to-one on the darts.
var DiskWindowAssemblyOneToOne = diskWindowAssemblyOneToOneThm{family.Add(registry.ProofEntry{
	Name: "DiskWindowAssemblyOneToOne",
	Key:  "prop_2280e4300b4f6292",
	Build: DiskWindowAssemblyDef.Entry().Conjunct(
		"injective_on(port_darts(V), λd:prod(num, num). κ(f(fst(d)), snd(d)))"),
})}

// DiskWindowAssemblyWindows — its vertices come from exactly the windows of P.
var DiskWindowAssemblyWindows = diskWindowAssemblyWindowsThm{family.Add(registry.ProofEntry{
	Name:  "DiskWindowAssemblyWindows",
	Key:   "prop_955a87ae237c99bd",
	Build: DiskWindowAssemblyDef.Entry().Conjunct("image(q, V) = P"),
})}

// DiskWindowAssemblyListing — the vertices from the window i list its vertices one-to-one through π.
var DiskWindowAssemblyListing = diskWindowAssemblyListingThm{family.Add(registry.ProofEntry{
	Name: "DiskWindowAssemblyListing",
	Key:  "prop_d4147fdbd9f49266",
	Build: DiskWindowAssemblyDef.Entry().Conjunct(Statement{
		Binders:    "∀i:C.",
		Hypotheses: []string{"i ∈ P"},
		Conclusion: "bijective_on({v:num | v ∈ V ∧ q(v) = i}, U(i), π)",
	}),
})}

// DiskWindowAssemblyReading — a vertex carries the record its window places at its vertex there.
var DiskWindowAssemblyReading = diskWindowAssemblyReadingThm{family.Add(registry.ProofEntry{
	Name: "DiskWindowAssemblyReading",
	Key:  "prop_6bb07d54c56e7c6f",
	Build: DiskWindowAssemblyDef.Entry().Conjunct(Statement{
		Binders:    "∀v:num.",
		Hypotheses: []string{"v ∈ V"},
		Conclusion: "f(v) = ρ(q(v), π(v))",
	}),
})}

// DiskWindowAssemblyInside — inside a window the port map is the window's own.
var DiskWindowAssemblyInside = diskWindowAssemblyInsideThm{family.Add(registry.ProofEntry{
	Name: "DiskWindowAssemblyInside",
	Key:  "prop_d5bf1c88c129fffa",
	Build: DiskWindowAssemblyDef.Entry().Conjunct(Statement{
		Binders:    "∀d:prod(num, num).",
		Hypotheses: []string{"d ∈ port_darts(V)", "q(fst(σ(d))) = q(fst(d))"},
		Conclusion: "port_dart_map(π, σ(d)) = τ(q(fst(d)), port_dart_map(π, d))",
	}),
})}

// DiskWindowAssemblyStubs — a dart leaves its window exactly at the window's stubs.
var DiskWindowAssemblyStubs = diskWindowAssemblyStubsThm{family.Add(registry.ProofEntry{
	Name: "DiskWindowAssemblyStubs",
	Key:  "prop_437398e18d43a4da",
	Build: DiskWindowAssemblyDef.Entry().Conjunct(Statement{
		Binders:    "∀d:prod(num, num).",
		Hypotheses: []string{"d ∈ port_darts(V)"},
		Conclusion: "q(fst(σ(d))) ≠ q(fst(d)) ⇔ " +
			"port_dart_map(π, d) ∈ port_boundary(s(q(fst(d))), b(q(fst(d))))",
	}),
})}
