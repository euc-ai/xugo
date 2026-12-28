// definitions.go — placing the indices of a tensor at sites.

package index_placement

import (
	// The equations below spell these chapters' constants: the imports
	// initialize their mints before the equations are read.
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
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

// LabelUnpackDef — the first half of a label pair, unpacked: the family of
// labels whose label of the index i holds at the place j the place
// 2 · num_pair(i, j) of v. A label pair keeps its first half at the even
// places, and a pack keeps the label of the index i at the places
// num_pair(i, ·), so the unpacking of the pair of the pack of t with any
// label is t (LabelUnpackPair).
var LabelUnpackDef = labelUnpackDefThm{family.Define(registry.DefEntry{
	Name:  "LabelUnpackDef",
	Key:   "prop_9d511e4bb3567305",
	Const: "label_unpack",
	Type:  "(num → num) → num → num → num",
	Equations: []string{
		"∀v:(num → num). label_unpack(v) = λi:num. λj:num. v(2 * num_pair(i, j))",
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
			"    site_tensor_of(λb:B. {label_pack(y) | y | y ∈ «fibreChoices»(x, T.labels, b)}, " +
			"        λz:(B → num → num). " +
			"            COND(∀b:B. ∃y:(num → num → num). " +
			"                    y ∈ «fibreChoices»(x, T.labels, b) ∧ z(b) = label_pack(y), " +
			"                T.coeff(λi:num. λj:num. z(x(i), num_pair(i, j))), " +
			"                R.zero))",
	},
	Deps: []registry.EntryLike{LabelPackDef},
})}

// SiteFactorFormDef — the tensor W on numbered legs is of the factor form over the tensor U on m
// legs, along ρ, with the factor G: ρ sends the legs below m one-to-one to legs of W, where W carries
// U's labels; U carries only the label `λk. 0` from the leg m on; G reads a choice of W's labels
// only at the legs that are no ρ(j); and W's coefficient at a choice is U's at the labels the choice
// carries on the legs ρ(j), times G at the choice.
var SiteFactorFormDef = siteFactorFormDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFactorFormDef",
	Key:   "prop_aa5606d73a820500",
	Const: "site_factor_form",
	Type: "ring_ops(A) → " +
		"site_tensor(A, num) → " +
		"site_tensor(A, num) → " +
		"(num → num) → " +
		"num → " +
		"((num → num → num) → A) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀W U:site_tensor(A, num). ∀ρ:(num → num). ∀m:num. ∀G:((num → num → num) → A). " +
			"    site_factor_form(R, W, U, ρ, m, G) ⇔ " +
			"    injective_on({j:num | j < m}, ρ) ∧ " +
			"    (∀j:num. m ≤ j ⇒ U.labels(j) = {λk:num. 0}) ∧ " +
			"    (∀j:num. j < m ⇒ W.labels(ρ(j)) = U.labels(j)) ∧ " +
			"    (∀y z:(num → num → num). " +
			"        (∀k:num. (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ y(k) = z(k)) ⇒ G(y) = G(z)) ∧ " +
			"    (∀y:(num → num → num). W.coeff(y) = U.coeff(λj:num. COND(j < m, y(ρ(j)), λk:num. 0)) * G(y))",
	},
	Reading: "The form asks nothing of W's labels off the legs ρ(j), of the values of G or of the " +
		"coefficients of U: a statement that uses it asks for those apart. A family W(e) is of the form " +
		"over U(φ(e)) with the factors G(e) when each member is. A juxtaposition is of the form over " +
		"its first block, and over its second where that block's coefficients vanish off its own legs.",
})}
