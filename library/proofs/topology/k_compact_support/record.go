// record.go — a compactly supported relative K-theory triple packed into one
// record: its source and target projection bundles and the connecting matrix
// map between them.

package k_compact_support

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// RelativeTripleData — the record `relative_triple(A)`:
// `mk_kc_triple(E, F, U)` packs the source bundle E, target bundle F and
// connecting matrix map U of a relative K-theory triple on type A.
var RelativeTripleData = family.DefineData(registry.DataEntry{
	Name:   "RelativeTriple",
	Type:   "relative_triple",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_kc_triple",
			Args: []string{"projection_bundle_ops(A)", "projection_bundle_ops(A)", "A → num → num → complex"},
		},
	},
	Fields: []registry.DataField{
		{Name: "RelativeTripleSourceDef", Const: "relative_triple_source", Field: "source"},
		{Name: "RelativeTripleTargetDef", Const: "relative_triple_target", Field: "target"},
		{Name: "RelativeTripleMapDef", Const: "relative_triple_map", Field: "map"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "RelativeTripleInduction",
		Recursion:      "RelativeTripleRecursion",
		Injective:      "MkKcTripleInjective",
		Extensionality: "RelativeTripleEq",
	},
	Deps: []registry.EntryLike{
		datatype_universe.Recursion,
		datatype_universe.FamilyCons,
		datatype_universe.NodeInjective,
		pairs.PairEq,
		pairs.Fst,
		pairs.Snd,
	},
})
