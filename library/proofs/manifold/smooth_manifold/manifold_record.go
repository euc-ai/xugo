// manifold_record.go — a smooth manifold packed into one record: its
// dimension, topology and smooth atlas; and the structure predicate
// `smooth_manifold_on(M)` stating the Hausdorff, second countable and
// smooth-atlas axioms on those fields.

package smooth_manifold

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ManifoldOpsData — the record `manifold_ops(A)`: `mk_manifold(n, T, 𝒜)`
// packs the dimension n, topology T and atlas 𝒜 of a manifold on type A.
var ManifoldOpsData = family.DefineData(registry.DataEntry{
	Name:   "ManifoldOps",
	Type:   "manifold_ops",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "mk_manifold",
			Args: []string{"num", "set(set(A))", "set(prod(set(A), A → num → real))"},
		},
	},
	Fields: []registry.DataField{
		{Name: "ManifoldDimDef", Const: "manifold_dim", Field: "dim"},
		{Name: "ManifoldTopologyDef", Const: "manifold_topology", Field: "topology"},
		{Name: "ManifoldAtlasDef", Const: "manifold_atlas", Field: "atlas"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "ManifoldOpsInduction",
		Recursion:      "ManifoldOpsRecursion",
		Injective:      "MkManifoldInjective",
		Extensionality: "ManifoldOpsEq",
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

// SmoothManifoldOn — a Hausdorff, second countable topological space with
// a smooth atlas of dimension M.dim.
var SmoothManifoldOn = smoothManifoldOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "SmoothManifoldOn",
	Key:     "prop_9f3b53fc45432f04",
	Const:   "smooth_manifold_on",
	Subject: "M",
	Type:    "manifold_ops(A) → bool",
	Reading: "Dimension is fixed over the whole carrier, including " +
		"disconnected spaces. The empty space is allowed in every dimension; " +
		"dimension zero uses the singleton carrier of zero-padded zero-vectors.",
	Deps: []registry.EntryLike{
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
		ManifoldOpsData.Fields[2],
		AtlasDef,
	},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    smooth_manifold_on(M) ⇔ " +
			"    is_topology(M.topology) ∧ " +
			"    hausdorff(M.topology) ∧ " +
			"    second_countable_space(M.topology) ∧ " +
			"    smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
	},
})}

var SmoothManifoldTopology = smoothManifoldTopologyThm{family.Add(registry.ProofEntry{
	Name:  "SmoothManifoldTopology",
	Key:   "prop_f2ac19d54a88a573",
	Build: SmoothManifoldOn.Axiom("is_topology(M.topology)"),
})}

var SmoothManifoldHausdorff = smoothManifoldHausdorffThm{family.Add(registry.ProofEntry{
	Name:  "SmoothManifoldHausdorff",
	Key:   "prop_390f8093c7fe580d",
	Build: SmoothManifoldOn.Axiom("hausdorff(M.topology)"),
})}

var SmoothManifoldSecondCountable = smoothManifoldSecondCountableThm{family.Add(registry.ProofEntry{
	Name:  "SmoothManifoldSecondCountable",
	Key:   "prop_3da647e95dc7d9f0",
	Build: SmoothManifoldOn.Axiom("second_countable_space(M.topology)"),
})}

var SmoothManifoldAtlas = smoothManifoldAtlasThm{family.Add(registry.ProofEntry{
	Name:  "SmoothManifoldAtlas",
	Key:   "prop_8925cc2b62735d41",
	Build: SmoothManifoldOn.Axiom("smooth_atlas⟨M.dim⟩(M.topology, M.atlas)"),
})}
