// definitions.go — prices of tensors placed in a metric space.

package spectral_prices

import (
	// The equations below spell these chapters' constants: the imports
	// initialize their mints before the equations are read.
	_ "github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	_ "github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PriceDiversityDef — the price of a bit shared by the sites S: H at the
// diagonal on S with the two labels 0 and 1.
var PriceDiversityDef = priceDiversityDefThm{family.Define(registry.DefEntry{
	Name:  "PriceDiversityDef",
	Key:   "prop_7c743787a72e6430",
	Const: "price_diversity",
	Type:  "ring_ops(A) → (site_tensor(A, B) → real) → set(B) → real",
	Equations: []string{
		"∀R:ring_ops(A). ∀H:(site_tensor(A, B) → real). ∀S:set(B). " +
			"    price_diversity(R, H, S) = H(site_diagonal(R, S, number_labels(2)))",
	},
})}

// PriceDistanceDef — the price of a binary wire between a and b: the
// diversity of the two sites.
var PriceDistanceDef = priceDistanceDefThm{family.Define(registry.DefEntry{
	Name:  "PriceDistanceDef",
	Key:   "prop_dda91a47fbb2ba33",
	Const: "price_distance",
	Type:  "ring_ops(A) → (site_tensor(A, B) → real) → B → B → real",
	Equations: []string{
		"∀R:ring_ops(A). ∀H:(site_tensor(A, B) → real). ∀a b:B. " +
			"    price_distance(R, H, a, b) = price_diversity(R, H, {a, b})",
	},
	Deps: []registry.EntryLike{PriceDiversityDef},
})}

// SpectralPricesDef — H is a system of spectral prices on the set of
// sites M: the wire prices make M a metric space, and on each finite set
// S of at least two sites of M there is one spectral point φ with
// φ(T) = 2^(H(T) / δ(S)) at every nonzero tensor T on S, δ(S) the price
// of a bit shared by S. A tensor on a smaller set is a tensor on S, its
// other sites carrying the one-dimensional space, so the prices of
// different sets are one function.
var SpectralPricesDef = spectralPricesDefThm{family.Define(registry.DefEntry{
	Name:  "SpectralPricesDef",
	Key:   "prop_d9fa6a13ab8ffbc",
	Const: "spectral_prices",
	Type:  "ring_ops(A) → set(B) → (site_tensor(A, B) → real) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). " +
			"    spectral_prices(R, M, H) ⇔ " +
			"    metric_space(M, price_distance(R, H)) ∧ " +
			"    (∀S:set(B). " +
			"        finite(S) ∧ S ⊆ M ∧ (∃a b:B. a ∈ S ∧ b ∈ S ∧ a ≠ b) ⇒ " +
			"        ∃φ:(site_tensor(A, B) → real). " +
			"            asymptotic_spectrum(R, S, φ) ∧ " +
			"            (∀T:site_tensor(A, B). " +
			"                site_tensor_on(R, S, T) ∧ (∃y:(B → num → num). T.coeff(y) ≠ R.zero) ⇒ " +
			"                φ(T) = real_rpow(&2, H(T) / price_diversity(R, H, S))))",
	},
	Deps: []registry.EntryLike{PriceDistanceDef, PriceDiversityDef},
})}
