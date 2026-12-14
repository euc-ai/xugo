// record.go — a manifold's Spin structure data packed into one record: half
// dimension, Euclidean embedding, finite open cover, oriented orthonormal
// tangent frames, Spin transition lifts, spinor projection bundle, unitary
// spinor frames and lifted metric connection.

package spin_geometry

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// SpinStructureOpsData — the record `spin_structure_ops(A)`:
// `mk_spin_structure(m, N, f, L, U, F, g, S, W, Γ)` packs the half dimension m,
// ambient Euclidean dimension N, embedding f, cover count L, open cover U,
// local oriented orthonormal tangent frames F, Spin-valued transition lifts g,
// spinor projection bundle S, local unitary spinor frames W and lifted spinor
// connection Γ on type A.
var SpinStructureOpsData = family.DefineData(registry.DataEntry{
	Name:   "SpinStructureOps",
	Type:   "spin_structure_ops",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_spin_structure",
			Args: []string{
				"num",
				"num",
				"A → num → real",
				"num",
				"num → set(A)",
				"num → A → num → num → real",
				"num → num → A → num → real",
				"projection_bundle_ops(A)",
				"num → A → num → num → complex",
				"num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "SpinHalfDimDef", Const: "spin_half_dim", Field: "half_dim"},
		{Name: "SpinAmbientDimDef", Const: "spin_ambient_dim", Field: "ambient_dim"},
		{Name: "SpinEmbeddingDef", Const: "spin_embedding", Field: "embedding"},
		{Name: "SpinCountDef", Const: "spin_count", Field: "count"},
		{Name: "SpinCoverDef", Const: "spin_cover", Field: "cover"},
		{Name: "SpinFrameDef", Const: "spin_frame", Field: "frame"},
		{Name: "SpinTransitionDef", Const: "spin_transition", Field: "transition"},
		{Name: "SpinBundleDef", Const: "spin_bundle", Field: "bundle"},
		{Name: "SpinSpinorFrameDef", Const: "spin_spinor_frame", Field: "spinor_frame"},
		{Name: "SpinConnectionFormDef", Const: "spin_connection_form", Field: "connection"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "SpinStructureOpsInduction",
		Recursion:      "SpinStructureOpsRecursion",
		Injective:      "MkSpinStructureInjective",
		Extensionality: "SpinStructureOpsEq",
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
