package tensor_reveal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

var CenteredCopies = centeredCopiesThm{family.Add(registry.ProofEntry{
	Name: "CenteredCopies",
	Key:  "prop_5f119fb55cc5775a",
	Reading: "Adding copies of a signal at finitely many sites " +
		"where the centered labels already decode it preserves the price.",
	Deps: []registry.EntryLike{
		index_placement.SiteGroupDef,
		site_tensor.RestrictionByLabelMap,
		spectral_prices.PriceMutualRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, {x:num → real | vec⟨2⟩(real_of_num(0), x)}, H)",
			"centered_labels(E, V)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"decodes_signal(E, V, z, S)",
		},
		Conclusion: "signal_price(R, H, E, signal_copy(E, V, z, S)) = signal_price(R, H, E, V)",
	},
		"R01 · §4.1 · Label/Holds. Number the finite alphabet. One local map appends the "+
			"basis vector and another deletes it. Retain the center label in both directions."),
})}

var Reveal = revealThm{family.Add(registry.ProofEntry{
	Name: "Reveal",
	Key:  "prop_dd15a0d9b4374940",
	Reading: "Revealing a d-valued signal from a nonempty set S to a finite " +
		"superset T costs at most the increase in shared-bit diversity times log₂ d.",
	Deps: []registry.EntryLike{
		CenteredCopies,
		tensor_spectrum_geometry.Degeneration,
		spectral_prices.PriceDiagonal,
		placed_networks.PlacedPowerPrice,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀S T:set(num → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, {x:num → real | vec⟨2⟩(real_of_num(0), x)}, H)",
			"centered_labels(E, V)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
			"decodes_signal(E, V, z, S)",
			"S ⊆ T",
			"finite(T)",
			"T ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)}",
		},
		Conclusion: "signal_price(R, H, E, signal_copy(E, V, z, T)) - signal_price(R, H, E, V) ≤ " +
			"(price_diversity(R, H, T) - price_diversity(R, H, S)) * " +
			"log(&card(image(z, E))) / " +
			"log(real_of_num(2))",
	},
		"R02 · Lemma 6.1 · SpectralPrice/Reveal. Pass to tensor powers, "+
			"interpolate using a borrowed diagonal label and eliminate the auxiliary "+
			"label after degeneration. Measure diversity by diagonal prices throughout."),
})}
