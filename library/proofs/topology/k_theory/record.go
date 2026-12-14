// record.go — a virtual bundle packed into one record: its positive and
// negative finite complex projection bundles.

package k_theory

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// VirtualBundleData — the record `virtual_bundle(A)`:
// `mk_virtual(E, F)` packs the positive bundle E and negative bundle F
// of a formal difference [E] − [F] on type A.
var VirtualBundleData = family.DefineData(registry.DataEntry{
	Name:   "VirtualBundle",
	Type:   "virtual_bundle",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_virtual",
			Args: []string{"projection_bundle_ops(A)", "projection_bundle_ops(A)"},
		},
	},
	Fields: []registry.DataField{
		{Name: "VirtualBundlePosDef", Const: "virtual_bundle_pos", Field: "pos"},
		{Name: "VirtualBundleNegDef", Const: "virtual_bundle_neg", Field: "neg"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "VirtualBundleInduction",
		Recursion:      "VirtualBundleRecursion",
		Injective:      "MkVirtualInjective",
		Extensionality: "VirtualBundleEq",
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
