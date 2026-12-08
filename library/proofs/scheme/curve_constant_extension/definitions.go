// definitions.go — the extension of a pair, and of a class of pairs, along a
// field of constants l: each chart module of the pair is replaced by its span
// over l, and a class goes to the nonzero multiples of the extensions of its
// members.

package curve_constant_extension

import (
	"github.com/euc-ai/xugo/library/registry"
)

// LatticePairConstantExtensionDef — `lattice_pair_constant_extension(R, l,
// N)`: the pair of the l-spans of the two chart modules of N.
var LatticePairConstantExtensionDef = latticePairConstantExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "LatticePairConstantExtensionDef",
	Key:   "prop_12ee9edecdf5aa49",
	Const: "lattice_pair_constant_extension",
	Type:  "ring_ops(A) → set(A) → prod(set(A), set(A)) → prod(set(A), set(A))",
	Equations: []string{
		"∀R:ring_ops(A). ∀l:set(A). ∀N:prod(set(A), set(A)). " +
			"    lattice_pair_constant_extension(R, l, N) = " +
			"    (constant_chart(R, l, fst(N)), constant_chart(R, l, snd(N)))",
	},
	Reading: "A pair of a curve read on the curve with the larger constants l: each " +
		"chart module is replaced by its span over l inside R, as constant_chart replaces " +
		"a chart. The structure pair goes to the structure pair of the extended charts.",
})}

// CurveClassConstantExtensionDef — `curve_class_constant_extension(R, S,
// l, X)`: the nonzero multiples in S of the extensions by l of the members
// of X.
var CurveClassConstantExtensionDef = curveClassConstantExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "CurveClassConstantExtensionDef",
	Key:   "prop_c8d293ba762b1912",
	Const: "curve_class_constant_extension",
	Type:  "ring_ops(A) → set(A) → set(A) → set(prod(set(A), set(A))) → set(prod(set(A), set(A)))",
	Equations: []string{
		"∀R:ring_ops(A). ∀S l:set(A). ∀X:set(prod(set(A), set(A))). " +
			"    curve_class_constant_extension(R, S, l, X) = " +
			"    {N:prod(set(A), set(A)) | " +
			"        ∃P:prod(set(A), set(A)). " +
			"            P ∈ X ∧ " +
			"            curve_pair_multiple(restrict_ring(R, S), " +
			"                lattice_pair_constant_extension(R, l, P), " +
			"                N)}",
	},
	Deps: []registry.EntryLike{LatticePairConstantExtensionDef},
	Reading: "S is the function field of the curve with constants l, inside R. On the " +
		"class of a pair P of the smaller curve this is the class of the extension of P on the " +
		"larger one (CurveClassConstantExtensionOfClass): the extensions of two multiples of P " +
		"are multiples of each other, the smaller field lying in S. On the empty set it is empty.",
})}
