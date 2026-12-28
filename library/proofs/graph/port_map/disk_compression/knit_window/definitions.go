// definitions.go — the chapter's definitional layer: a window of records, and a layout of a part.

package knit_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"

	// The chapters whose constants the definitions spell, initialized before them.
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	_ "github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
)

// DiskWindowDef — a window of records: a connected window W of the port map σ with k stubs c, whose
// records f carry sockets joined along σ off the stubs, none carrying the reverse of a stub's
// socket, and which lifts along c.
var DiskWindowDef = diskWindowDefThm{family.Define(registry.DefEntry{
	Name:  "DiskWindowDef",
	Key:   "prop_70ffc80ebc7a48c7",
	Const: "disk_window",
	Type: "set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"(num → A) → " +
		"(A → num → prod(B, B)) → " +
		"bool",
	Equations: []string{
		"∀W:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀k:num. " +
			"∀c:(num → prod(num, num)). " +
			"∀f:(num → A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"    disk_window(W, σ, k, c, f, κ) ⇔ " +
			"    port_window(W, σ, k, c) ∧ " +
			"    graph_connected(W, port_simple(σ)) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(W) ∧ d ∉ port_boundary(k, c) ⇒ " +
			"        κ(f(fst(σ(d))), snd(σ(d))) = pair_swap(κ(f(fst(d)), snd(d)))) ∧ " +
			"    (∀i u p:num. i < k ∧ u ∈ W ∧ p < 4 ⇒ κ(f(u), p) ≠ pair_swap(κ(f(fst(c(i))), snd(c(i))))) ∧ " +
			"    port_lifts(W, σ, port_boundary(k, c), k, c)",
	},
})}

// DiskLayoutDef — a layout of the records D of one part: a nonempty window of records listing D
// one-to-one on at most K vertices, all of whose records belong to the part named by one of them,
// with a stub when it holds no terminal, its stubs counting the ports whose socket's keys lie in two
// parts.
var DiskLayoutDef = diskLayoutDefThm{family.Define(registry.DefEntry{
	Name:  "DiskLayoutDef",
	Key:   "prop_f3be3e0c12bc5ea4",
	Deps:  []registry.EntryLike{DiskWindowDef},
	Const: "disk_layout",
	Type: "num → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"(A → num) → " +
		"(A → num) → " +
		"(B → num) → " +
		"set(A) → " +
		"set(num) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"(num → A) → " +
		"bool",
	Equations: []string{
		"∀K:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀D:set(A). " +
			"∀W:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀k:num. " +
			"∀c:(num → prod(num, num)). " +
			"∀f:(num → A). " +
			"    disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f) ⇔ " +
			"    W ≠ ∅ ∧ " +
			"    disk_window(W, σ, k, c, f, κ) ∧ " +
			"    bijective_on(W, D, f) ∧ " +
			"    card(W) ≤ K ∧ " +
			"    (∃u:num. u ∈ W ∧ (∀v:num. v ∈ W ⇒ part(f(v)) = name(f(u)))) ∧ " +
			"    ((∀u:num. u ∈ W ⇒ t(f(u)) = 0) ⇒ 0 < k) ∧ " +
			"    k = Σ_{u∈W} card({p:num | p < 4 ∧ peer(fst(κ(f(u), p))) ≠ peer(snd(κ(f(u), p)))})",
	},
})}

// DiskLayoutNonempty — a layout has a vertex.
var DiskLayoutNonempty = diskLayoutNonemptyThm{family.Add(registry.ProofEntry{
	Name:  "DiskLayoutNonempty",
	Key:   "prop_1a3f9da32ac4a4e6",
	Build: DiskLayoutDef.Entry().Conjunct("W ≠ ∅"),
})}

// DiskLayoutWindow — a layout is a window of records.
var DiskLayoutWindow = diskLayoutWindowThm{family.Add(registry.ProofEntry{
	Name:  "DiskLayoutWindow",
	Key:   "prop_9ea599c7dfa59cc2",
	Build: DiskLayoutDef.Entry().Conjunct("disk_window(W, σ, k, c, f, κ)"),
})}

// DiskLayoutListing — a layout lists the records of its part one-to-one.
var DiskLayoutListing = diskLayoutListingThm{family.Add(registry.ProofEntry{
	Name:  "DiskLayoutListing",
	Key:   "prop_18242df3d876e4b8",
	Build: DiskLayoutDef.Entry().Conjunct("bijective_on(W, D, f)"),
})}

// DiskLayoutSize — a layout has at most K vertices.
var DiskLayoutSize = diskLayoutSizeThm{family.Add(registry.ProofEntry{
	Name:  "DiskLayoutSize",
	Key:   "prop_6bb69a33b74ce87",
	Build: DiskLayoutDef.Entry().Conjunct("card(W) ≤ K"),
})}

// DiskLayoutLeader — the records of a layout belong to the part one of them names.
var DiskLayoutLeader = diskLayoutLeaderThm{family.Add(registry.ProofEntry{
	Name:  "DiskLayoutLeader",
	Key:   "prop_ded39379a5bcd52b",
	Build: DiskLayoutDef.Entry().Conjunct("∃u:num. u ∈ W ∧ (∀v:num. v ∈ W ⇒ part(f(v)) = name(f(u)))"),
})}

// DiskLayoutStub — a layout that holds no terminal has a stub.
var DiskLayoutStub = diskLayoutStubThm{family.Add(registry.ProofEntry{
	Name: "DiskLayoutStub",
	Key:  "prop_2dd35206f5e82b1e",
	Build: DiskLayoutDef.Entry().Conjunct(Statement{
		Hypotheses: []string{"∀u:num. u ∈ W ⇒ t(f(u)) = 0"},
		Conclusion: "0 < k",
	}),
})}

// DiskLayoutStubCount — the stubs of a layout count the ports of its records whose socket's keys
// lie in two parts.
var DiskLayoutStubCount = diskLayoutStubCountThm{family.Add(registry.ProofEntry{
	Name: "DiskLayoutStubCount",
	Key:  "prop_5d5bcf85ca0315f9",
	Build: DiskLayoutDef.Entry().Conjunct(
		"k = Σ_{u∈W} card({p:num | p < 4 ∧ peer(fst(κ(f(u), p))) ≠ peer(snd(κ(f(u), p)))})"),
})}
