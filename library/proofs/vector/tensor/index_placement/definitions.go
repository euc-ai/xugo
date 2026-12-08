// definitions.go — placing the indices of a tensor at sites.

package index_placement

import (
	// The equations below spell these chapters' constants: the imports
	// initialize their mints before the equations are read.
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelPackDef — a family of labels, one for each index, as one label:
// its place `num_pair(i, j)` holds the place j of the label of the index
// i, and its place 0, which no pair reaches, holds 0. The family of the
// labels `λk. 0` packs to `λk. 0` (LabelPackZero).
var LabelPackDef = labelPackDefThm{family.Define(registry.DefEntry{
	Name:  "LabelPackDef",
	Key:   "prop_d61e54d34e259ac8",
	Const: "label_pack",
	Type:  "(num → num → num) → num → num",
	Equations: []string{
		"∀y:(num → num → num). ∀k:num. " +
			"    label_pack(y, k) = COND(k = 0, 0, y(num_pair_fst(k), num_pair_snd(k)))",
	},
})}

// SiteGroupDef — the tensor T, whose sites are its indices, with the
// index i placed at the site x(i): at a site b the labels pack the
// labels of the indices placed at b, and the coefficient at a choice of
// packed labels is T's at the labels they pack.
var SiteGroupDef = siteGroupDefThm{family.Define(registry.DefEntry{
	Name:  "SiteGroupDef",
	Key:   "prop_259cdeed2d3ea50a",
	Const: "site_group",
	Type:  "ring_ops(A) → site_tensor(A, num) → (num → B) → site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). " +
			"    site_group(R, T, x) = " +
			"    site_tensor_of(λb:B. " +
			"            {label_pack(y) | " +
			"                y | " +
			"                y ∈ indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels)}, " +
			"        λz:(B → num → num). " +
			"            COND(∀b:B. ∃y:(num → num → num). " +
			"                    y ∈ indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels) ∧ " +
			"                    z(b) = label_pack(y), " +
			"                T.coeff(λi:num. λj:num. z(x(i), num_pair(i, j))), " +
			"                R.zero))",
	},
	Deps: []registry.EntryLike{LabelPackDef},
})}
