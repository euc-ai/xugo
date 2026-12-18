package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductLabelCoefficient: a word labelled by the product of two tensors splits, site by site, into its even
// coordinates, labelled by the first factor, and its odd coordinates, labelled by the second, and its
// coefficient in the product is the product of their coefficients.
var ProductLabelCoefficient = productLabelCoefficientThm{family.Add(registry.ProofEntry{
	Name: "ProductLabelCoefficient",
	Key:  "prop_ec614731c0aa85e6",
	Build: family.Theorem(Statement{
		Binders: "∀V W:site_tensor(complex, B). ∀x:(B → num → num).",
		Hypotheses: []string{
			"∀s:B. x(s) ∈ site_product(complex_ring, V, W).labels(s)",
		},
		Conclusion: "(∀s:B. (λk:num. x(s, 2 * k)) ∈ V.labels(s)) ∧ " +
			"(∀s:B. (λk:num. x(s, 2 * k + 1)) ∈ W.labels(s)) ∧ " +
			"site_product(complex_ring, V, W).coeff(x) = " +
			"V.coeff(λs:B. λk:num. x(s, 2 * k)) * W.coeff(λs:B. λk:num. x(s, 2 * k + 1))",
	},
		func(a *Argument, V, W *Expr[SiteTensor[Complex, B]], x *Arrow2[B, Nat, Nat], productLabels Fact) {
			projections := a.Have(
				"at every site, the even and odd coordinates are labels of V and W pairing back to x(s)",
				"∀s:B. "+
					"    (λk:num. x(s, 2 * k)) ∈ V.labels(s) ∧ "+
					"    (λk:num. x(s, 2 * k + 1)) ∈ W.labels(s) ∧ "+
					"    x(s) = label_pair(λk:num. x(s, 2 * k), λk:num. x(s, 2 * k + 1))",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					pairs := b.Have(
						"the labels of the product are the pairs of labels of the factors",
						"site_product(complex_ring, V, W).labels(s) = "+
							"{label_pair(u, v):num → num | u:num → num, v:num → num | u ∈ V.labels(s) ∧ v ∈ W.labels(s)}",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
						Basic(),
					)
					b.Show(
						"x(s) is such a pair",
						By(
							productLabels.At(s),
							pairs,
							site_tensor.PairLabelProjections.At(
								b.TermAs[Set[Fun[Nat, Nat]]]("V.labels(s)"),
								b.TermAs[Set[Fun[Nat, Nat]]]("W.labels(s)"),
								b.TermAs[Fun[Nat, Nat]]("x(s)"))),
					)
				}),
			)
			evens := a.Have(
				"the even coordinates are labels of V",
				"∀s:B. (λk:num. x(s, 2 * k)) ∈ V.labels(s)",
				By(projections),
			)
			odds := a.Have(
				"the odd coordinates are labels of W",
				"∀s:B. (λk:num. x(s, 2 * k + 1)) ∈ W.labels(s)",
				By(projections),
			)
			reassembled := a.Have(
				"x is the word of their pairs",
				"x = λs:B. label_pair(λk:num. x(s, 2 * k), λk:num. x(s, 2 * k + 1))",
				By(projections),
			)
			coefficient := a.Have(
				"the coefficient of a word of pairs is the product of the coefficients",
				"site_product(complex_ring, V, W).coeff( "+
					"    λs:B. label_pair(λk:num. x(s, 2 * k), λk:num. x(s, 2 * k + 1))) = "+
					"V.coeff(λs:B. λk:num. x(s, 2 * k)) * W.coeff(λs:B. λk:num. x(s, 2 * k + 1))",
				By(
					evens,
					odds,
					At(
						site_tensor.ProductCoeffPairing.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
						a.Term("complex_ring"),
						V,
						W,
						a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. x(s, 2 * k)"),
						a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. x(s, 2 * k + 1)"))),
			)
			a.Show(
				"so the coefficient of x is the product",
				By(evens, odds, coefficient, reassembled),
			)
		}),
})}
