// packing.go — the laws of packed labels: what label_pack(y) holds at
// each place, read through the pairing of numbers, and the pack of the
// family of zero labels.

package index_placement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelPackEval — the packed label holds the place j of the label of the
// index i at the place num_pair(i, j): no pair is encoded by 0, so the
// packing reads y at the two projections of num_pair(i, j), which are i
// and j.
var LabelPackEval = labelPackEvalThm{family.Add(registry.ProofEntry{
	Name: "LabelPackEval",
	Key:  "prop_f8b7b11719c8d48e",
	Build: family.Theorem(
		"∀y:(num → num → num). ∀i j:num. label_pack(y, num_pair(i, j)) = y(i, j)",
		func(a *Argument, y *Arrow2[Nat, Nat, Nat], i, j *Expr[Nat]) {
			a.Do(Unfold(LabelPackDef))
			a.Show(
				"num_pair(i, j) is not 0, and its projections are i and j",
				By(Normalized, datatype_universe.NumPairNonzero, datatype_universe.NumPairProjections))
		}),
})}

// LabelPackZero — the family of the zero labels packs to the zero label: at
// the place 0 the pack holds 0, and at every other place it reads a zero
// label, which holds 0.
var LabelPackZero = labelPackZeroThm{family.Add(registry.ProofEntry{
	Name: "LabelPackZero",
	Key:  "prop_522e41bad3eba47d",
	Build: family.Theorem("label_pack(λi:num. λk:num. 0) = λk:num. 0",
		func(a *Argument) {
			a.Do(Funext(), Unfold(LabelPackDef))
		}),
})}
