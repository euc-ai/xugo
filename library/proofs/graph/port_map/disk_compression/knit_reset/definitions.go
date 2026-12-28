// definitions.go — the chapter's definitional layer: the label of a tile and the environment of a
// vertex as records, and the cut a deck of records promises.

package knit_reset

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"

	// The chapters whose constants the definitions spell, initialized before them.
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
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

// TileLabelData — the label of a tile: a profile, a panel label and a separator label.
var TileLabelData = family.DefineData(registry.DataEntry{
	Name:   "TileLabel",
	Type:   "tile_label",
	Params: []string{"C"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "tile_label_of", Args: []string{"C", "num", "num"}},
	},
	Fields: []registry.DataField{
		{Name: "TileProfileDef", Const: "tile_profile", Field: "profile"},
		{Name: "TilePanelDef", Const: "tile_panel", Field: "panel"},
		{Name: "TileSeparatorDef", Const: "tile_separator", Field: "separator"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "TileLabelInduction",
		Recursion:      "TileLabelRecursion",
		Injective:      "TileLabelOfInjective",
		Extensionality: "TileLabelEq",
	},
	Deps: recordRows,
})

// PortEnvironmentData — the environment of a vertex at radius one: a label of its own and, at each
// port, the label reported there and the port behind it.
var PortEnvironmentData = family.DefineData(registry.DataEntry{
	Name:   "PortEnvironment",
	Type:   "port_environment",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "port_environment_of", Args: []string{"A", "num → A", "num → num"}},
	},
	Fields: []registry.DataField{
		{Name: "EnvironmentOwnDef", Const: "environment_own", Field: "own"},
		{Name: "EnvironmentReportDef", Const: "environment_report", Field: "report"},
		{Name: "EnvironmentBackDef", Const: "environment_back", Field: "back"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "PortEnvironmentInduction",
		Recursion:      "PortEnvironmentRecursion",
		Injective:      "PortEnvironmentOfInjective",
		Extensionality: "PortEnvironmentEq",
	},
	Deps: recordRows,
})

// DiskCutDef — the records R are cut below N: every assembly of them is named apart below N and is
// cut, for those names, by the parts as a separator promises.
var DiskCutDef = diskCutDefThm{family.Define(registry.DefEntry{
	Name:  "DiskCutDef",
	Key:   "prop_e2fcc155f0f64210",
	Const: "disk_cut",
	Type: "set(A) → " +
		"(A → num) → " +
		"(A → num → prod(B, B)) → " +
		"num → " +
		"num → " +
		"num → " +
		"(A → num) → " +
		"(A → num) → " +
		"bool",
	Equations: []string{
		"∀R:set(A). ∀t:(A → num). ∀κ:(A → num → prod(B, B)). ∀N a K:num. ∀name part:(A → num). " +
			"    disk_cut(R, t, κ, N, a, K, name, part) ⇔ " +
			"    (∀V:set(num). ∀f:(num → A). ∀σ:(prod(num, num) → prod(num, num)). " +
			"        knit_assembly(R, t, κ, V, f, σ) ⇒ " +
			"        port_names(V, N, λv:num. name(f(v))) ∧ " +
			"        port_cut(V, σ, a, K, λv:num. name(f(v)), λv:num. part(f(v))))",
	},
})}
