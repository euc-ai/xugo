// definitions.go — the chapter's definitional layer: a catalog of alternatives for the descriptors,
// its tags and its new records.

package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"

	// The chapters whose constants the definitions spell, initialized before them.
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	_ "github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
)

// DiskCatalogTagsDef — the tags of a catalog: the pairs of a descriptor x ∈ X₀ and the number j of
// one of its alternatives.
var DiskCatalogTagsDef = diskCatalogTagsDefThm{family.Define(registry.DefEntry{
	Name:           "DiskCatalogTagsDef",
	Key:            "prop_599d7813c3b987d0",
	Const:          "disk_catalog_tags",
	Type:           "set(C) → (C → disk_alternatives(B)) → set(prod(C, num))",
	MembershipRead: true,
	Equations: []string{
		"∀X₀:set(C). ∀Γ:(C → disk_alternatives(B)). " +
			"    disk_catalog_tags(X₀, Γ) = {w:prod(C, num) | fst(w) ∈ X₀ ∧ snd(w) < Γ(fst(w)).count}",
	},
})}

// DiskCatalogRecordsDef — the new records of a catalog: a tag with a vertex of its alternative's
// window.
var DiskCatalogRecordsDef = diskCatalogRecordsDefThm{family.Define(registry.DefEntry{
	Name:           "DiskCatalogRecordsDef",
	Key:            "prop_c0bc91e0d5ffea80",
	Deps:           []registry.EntryLike{DiskCatalogTagsDef},
	Const:          "disk_catalog_records",
	Type:           "set(C) → (C → disk_alternatives(B)) → set(prod(prod(C, num), num))",
	MembershipRead: true,
	Equations: []string{
		"∀X₀:set(C). ∀Γ:(C → disk_alternatives(B)). " +
			"    disk_catalog_records(X₀, Γ) = " +
			"    {r:prod(prod(C, num), num) | " +
			"        fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
	},
})}

// DiskCatalogDef — Γ catalogs alternatives for the descriptors X₀, the windows U(x) with s(x)
// stubs b(x) carrying the records ρ(x) of a knit with terminal labels t, bits β and sockets κ: every
// alternative is a connected window with the descriptor's number of stubs, its records joined along
// its port map off the stubs, each socket off the stubs on one port of one new record; at its stubs
// it carries the descriptor's sockets, and it has as many roots and the same terminals with their
// bits.
var DiskCatalogDef = diskCatalogDefThm{family.Define(registry.DefEntry{
	Name:  "DiskCatalogDef",
	Key:   "prop_7ba5ad4f765adbf4",
	Const: "disk_catalog",
	Type: "(A → num) → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"set(C) → " +
		"(C → set(num)) → " +
		"(C → num) → " +
		"(C → num → prod(num, num)) → " +
		"(C → num → A) → " +
		"(C → disk_alternatives(B)) → " +
		"bool",
	Equations: []string{
		"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"    disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ) ⇔ " +
			"    (∀x:C. ∀j:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"        Γ(x).window(j) ≠ ∅ ∧ " +
			"        port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
			"        graph_connected(Γ(x).window(j), port_simple(Γ(x).map(j)))) ∧ " +
			"    (∀x:C. ∀j:num. ∀d:prod(num, num). " +
			"        x ∈ X₀ ∧ " +
			"        j < Γ(x).count ∧ " +
			"        d ∈ port_darts(Γ(x).window(j)) ∧ " +
			"        d ∉ port_boundary(s(x), Γ(x).stub(j)) ⇒ " +
			"        Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = " +
			"        pair_swap(Γ(x).socket(j, fst(d), snd(d)))) ∧ " +
			"    (∀x y:C. ∀j i v p:num. ∀d:prod(num, num). " +
			"        x ∈ X₀ ∧ " +
			"        j < Γ(x).count ∧ " +
			"        d ∈ port_darts(Γ(x).window(j)) ∧ " +
			"        d ∉ port_boundary(s(x), Γ(x).stub(j)) ∧ " +
			"        y ∈ X₀ ∧ " +
			"        i < Γ(y).count ∧ " +
			"        v ∈ Γ(y).window(i) ∧ " +
			"        p < 4 ∧ " +
			"        Γ(y).socket(i, v, p) = Γ(x).socket(j, fst(d), snd(d)) ⇒ " +
			"        y = x ∧ i = j ∧ v = fst(d) ∧ p = snd(d)) ∧ " +
			"    (∀x:C. ∀j i:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ∧ i < s(x) ⇒ " +
			"        Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) = " +
			"        κ(ρ(x, fst(b(x, i))), snd(b(x, i)))) ∧ " +
			"    (∀x:C. ∀j:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"        card({u:num | u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) = 1}) = " +
			"        card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) = 1})) ∧ " +
			"    (∀x:C. ∀j:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"        {(Γ(x).terminal(j, u), Γ(x).bit(j, u)):prod(num, num) | " +
			"            u:num | " +
			"            u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) ≠ 0} = " +
			"        {(t(ρ(x, u)), β(ρ(x, u))):prod(num, num) | u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0})",
	},
})}

// DiskCatalogWindows — the alternatives of a catalog are nonempty connected windows with the
// descriptor's number of stubs.
var DiskCatalogWindows = diskCatalogWindowsThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogWindows",
	Key:  "prop_4b8abaf72ca23779",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders:    "∀x:C. ∀j:num.",
		Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count"},
		Conclusion: "Γ(x).window(j) ≠ ∅ ∧ " +
			"port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
			"graph_connected(Γ(x).window(j), port_simple(Γ(x).map(j)))",
	}),
})}

// DiskCatalogJoined — the records of an alternative are joined along its port map off its stubs.
var DiskCatalogJoined = diskCatalogJoinedThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogJoined",
	Key:  "prop_ce0b54435f39f5dc",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders: "∀x:C. ∀j:num. ∀d:prod(num, num).",
		Hypotheses: []string{
			"x ∈ X₀",
			"j < Γ(x).count",
			"d ∈ port_darts(Γ(x).window(j))",
			"d ∉ port_boundary(s(x), Γ(x).stub(j))",
		},
		Conclusion: "Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = " +
			"pair_swap(Γ(x).socket(j, fst(d), snd(d)))",
	}),
})}

// DiskCatalogUnique — a socket of an alternative off its stubs is carried by one port of one new
// record.
var DiskCatalogUnique = diskCatalogUniqueThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogUnique",
	Key:  "prop_82dfe559d2c2fe58",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders: "∀x y:C. ∀j i v p:num. ∀d:prod(num, num).",
		Hypotheses: []string{
			"x ∈ X₀",
			"j < Γ(x).count",
			"d ∈ port_darts(Γ(x).window(j))",
			"d ∉ port_boundary(s(x), Γ(x).stub(j))",
			"y ∈ X₀",
			"i < Γ(y).count",
			"v ∈ Γ(y).window(i)",
			"p < 4",
			"Γ(y).socket(i, v, p) = Γ(x).socket(j, fst(d), snd(d))",
		},
		Conclusion: "y = x ∧ i = j ∧ v = fst(d) ∧ p = snd(d)",
	}),
})}

// DiskCatalogStubs — at its stubs an alternative carries the descriptor's sockets.
var DiskCatalogStubs = diskCatalogStubsThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogStubs",
	Key:  "prop_a203cab19c5619f3",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders:    "∀x:C. ∀j i:num.",
		Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count", "i < s(x)"},
		Conclusion: "Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) = " +
			"κ(ρ(x, fst(b(x, i))), snd(b(x, i)))",
	}),
})}

// DiskCatalogRoots — an alternative has as many roots as its descriptor.
var DiskCatalogRoots = diskCatalogRootsThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogRoots",
	Key:  "prop_2927e438e1f4d546",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders:    "∀x:C. ∀j:num.",
		Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count"},
		Conclusion: "card({u:num | u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) = 1}) = " +
			"card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) = 1})",
	}),
})}

// DiskCatalogTerminals — an alternative carries its descriptor's terminals with their bits.
var DiskCatalogTerminals = diskCatalogTerminalsThm{family.Add(registry.ProofEntry{
	Name: "DiskCatalogTerminals",
	Key:  "prop_fa6ed8f7dc2702a4",
	Build: DiskCatalogDef.Entry().Conjunct(Statement{
		Binders:    "∀x:C. ∀j:num.",
		Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count"},
		Conclusion: "{(Γ(x).terminal(j, u), Γ(x).bit(j, u)):prod(num, num) | " +
			"    u:num | " +
			"    u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) ≠ 0} = " +
			"{(t(ρ(x, u)), β(ρ(x, u))):prod(num, num) | u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}",
	}),
})}
