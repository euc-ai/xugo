// product_same_labels.go — a product reads only the labels of its factors.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductSameLabels — a product reads only the labels of its factors: where the first factors
// have the same labels and the second factors too, the products have the same labels, the pairs
// of a label of each factor at every site.
var ProductSameLabels = productSameLabelsThm{family.Add(registry.ProofEntry{
	Name: "ProductSameLabels",
	Key:  "prop_1cf686bea88d6c8b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T Tʹ U Uʹ:site_tensor(A, B).",
		Hypotheses: []string{
			"T.labels = Tʹ.labels",
			"U.labels = Uʹ.labels",
		},
		Conclusion: "site_product(R, T, U).labels = site_product(R, Tʹ, Uʹ).labels",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, Tʹ, U, Uʹ *Expr[SiteTensor[A, B]],
		sameFirst, sameSecond Fact,
	) {
		a.Show(
			"the product's labels pair the factors' labels",
			Simp(Fwd(SiteProductDef), Fwd(SiteLabelsDef), Fwd(sameFirst), Fwd(sameSecond)),
			Refl())
	}),
})}
