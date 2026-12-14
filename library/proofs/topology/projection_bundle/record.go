// record.go — a finite complex projection bundle packed into one record: its
// ambient dimension bound and matrix-valued Hermitian projection.

package projection_bundle

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ProjectionBundleOpsData — the record `projection_bundle_ops(A)`:
// `mk_projection_bundle(r, P)` packs the ambient dimension bound r and the
// matrix-valued projection P of a complex projection bundle on type A.
var ProjectionBundleOpsData = family.DefineData(registry.DataEntry{
	Name:   "ProjectionBundleOps",
	Type:   "projection_bundle_ops",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_projection_bundle",
			Args: []string{"num", "A → num → num → complex"},
		},
	},
	Fields: []registry.DataField{
		{Name: "ProjectionBundleSizeDef", Const: "projection_bundle_size", Field: "size"},
		{Name: "ProjectionBundleMatrixDef", Const: "projection_bundle_matrix", Field: "projection"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "ProjectionBundleOpsInduction",
		Recursion:      "ProjectionBundleOpsRecursion",
		Injective:      "MkProjectionBundleInjective",
		Extensionality: "ProjectionBundleOpsEq",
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
