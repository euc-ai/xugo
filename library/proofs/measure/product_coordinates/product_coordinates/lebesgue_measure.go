// lebesgue_measure.go — product Lebesgue measure is a measure on the Borel
// sets of ℝⁿ.

package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductLebesgueMeasureOn — product Lebesgue measure is a measure on the
// Borel sets of ℝⁿ: it is a box-volume measure (ProductLebesgueBoxVolume).
var ProductLebesgueMeasureOn = productLebesgueMeasureOnThm{family.Add(registry.ProofEntry{
	Name: "ProductLebesgueMeasureOn",
	Key:  "prop_58479892b2e24484",
	Build: family.Theorem(
		"∀n:num. "+
			"    measure_on({x:num → real | vec⟨n⟩(&0, x)}, "+
			"        borel_sets(euclidean_topology(n)), "+
			"        product_lebesgue(n))",
		func(arg *Argument, n *Expr[Nat]) {
			arg.Show(
				"the finite product construction is a box-volume measure",
				By(ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef))
		}),
})}
