package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPartsTariffValues — the five values of the tariff of an alternative, the clip tariff of its
// descriptor's charges, exponent and volume: its coordinate k < d is the charge k of the descriptor, the
// coordinate d its exponent, d + 1 its volume, d + 2 the negative of its exponent, and d + 3 the density
// where the shift is in the low window and 0 otherwise. Each is the clip tariff read at that coordinate.
var KitSlabPartsTariffValues = kitSlabPartsTariffValuesThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPartsTariffValues",
	Key:  "prop_c6dd25648de1c176",
	Reading: "«tariff» is ClipGate's tariff of the alternative j of the descriptor x, as " +
		"KitSlabParts spells it: U(x) is the window of x and ρ(x, u) its rows, θ, e and c " +
		"the heats, exponents and charges of the deck, and ε(x, j) the exponent shift. The " +
		"conclusion is the «parts» clauses of KitSlabParts on the tariff, at every x and j.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w d:num. " +
			"∀θ:(A → num). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀ε:(C → num → int).",
		Conclusion: "(∀x:C. ∀j k:num. " +
			"    k < d ⇒ «tariff»(α, K, M, w, d, U, ρ, θ, e, c, ε, x, j, k) = Σ_{u∈U(x)} c(ρ(x, u), k)) ∧ " +
			"(∀x:C. ∀j:num. «tariff»(α, K, M, w, d, U, ρ, θ, e, c, ε, x, j, d) = Σ_{u∈U(x)} e(ρ(x, u))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    «tariff»(α, K, M, w, d, U, ρ, θ, e, c, ε, x, j, d + 1) = " +
			"    &(Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u)))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    «tariff»(α, K, M, w, d, U, ρ, θ, e, c, ε, x, j, d + 2) = -(Σ_{u∈U(x)} e(ρ(x, u)))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    «tariff»(α, K, M, w, d, U, ρ, θ, e, c, ε, x, j, d + 3) = " +
			"    &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, j))))",
		Abbrev: Abbrev{
			{Name: "tariff", Text: "λα:num. " +
				"λK:num. " +
				"λM:num. " +
				"λw:num. " +
				"λd:num. " +
				"λU:(C → set(num)). " +
				"λρ:(C → num → A). " +
				"λθ:(A → num). " +
				"λe:(A → int). " +
				"λc:(A → num → int). " +
				"λε:(C → num → int). " +
				"λx:C. " +
				"λj:num. " +
				"λk:num. " +
				"    disk_clip_tariff(d, " +
				"        λi:num. Σ_{u∈U(x)} c(ρ(x, u), i), " +
				"        Σ_{u∈U(x)} e(ρ(x, u)), " +
				"        &(Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))), " +
				"        &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, j))), " +
				"        k)"},
		},
	},
		func(
			a *Argument,
			K, M, α, w, d *Expr[Nat],
			θ *Arrow[A, Nat],
			e *Arrow[A, Int],
			c *Arrow2[A, Nat, Int],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			ε *Arrow2[C, Nat, Int],
		) {
			a.Show(
				"each coordinate reads its own coordinate of the clip tariff",
				Unfold(catalog_round.DiskClipTariffDef),
				Unfold(disk_knit.DiskCoordinateAppendDef),
				SplitConjAll(
					Case(
						"below d the tariff is the charge of the descriptor",
						ByArith()),
					Case(
						"at d it is the exponent",
						ByArith()),
					Case(
						"at d + 1 the volume",
						ByArith()),
					Case(
						"at d + 2 the negated exponent",
						ByArith()),
					Case(
						"at d + 3 the density where the shift is low",
						ByArith())))
		}),
})}
