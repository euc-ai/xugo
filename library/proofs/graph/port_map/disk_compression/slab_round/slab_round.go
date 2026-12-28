package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabRound — one round on the kit of one slab: past a patch width, a kit that is well at a
// width w, a cap Z and an area A, under a separator scheme at rate 36α on assemblies of at most A
// vertices, is replaced by a kit that is well at 16384w, (K + 2)Z and 36A, and at every bit input
// the configurations of the two kits lie over structural configurations that carry what the round
// on a bundle reads at one occurrence: the parts of an old configuration, their alternatives and
// the new configurations as the expansions of the choices of alternatives, the masses, exponents
// and charges as sums over the parts, the weights as sums over stub labellings of products of the
// parts' values, and the weight of a structural configuration as the sum of the weights of the kit
// configurations sent to it.
var KitSlabRound = kitSlabRoundThm{family.Add(registry.ProofEntry{
	Name: "KitSlabRound",
	Key:  "prop_3b717d78f70e09c9",
	Reading: "«slab»(α, K, M, w, d, n, X, X', y) states, at the input y, the hypotheses of " +
		"KitBundleRound that name an occurrence, for the old kit X and the new kit X' of this slab. O " +
		"and Q are the old and the new structural configurations, sets of records of R and of new " +
		"records, with masses μ and μ', exponents f and f', charges χ and χ' and weights ω and ω'; π " +
		"sends a new configuration to the old one under it; P(T) are the parts of T, descriptors of " +
		"X₀, a descriptor x having v(x) alternatives, mass m(x), exponent η(x), charges γ(x), t(x) " +
		"terminals and s(x) stubs, and its alternative j the mass m'(x, j) and the exponent increment " +
		"ε(x, j), its charges being ClipGate's tariff at the density, the window «low» and the width " +
		"2w; ξ(T) expands a choice of alternatives, Λ(T) are the stub labellings, φ and ψ the values " +
		"of a part and of its alternatives, and Φ and Φ' send the configurations of the old and of the " +
		"new kit to structural ones, the old kit lying over O and the new kit under Q. The four types " +
		"«slab» is read at are those of the construction: a structural record is a tile of ResetRound, " +
		"a descriptor a set of tiles, a new record a vertex of the window of an alternative of a " +
		"descriptor, and a labelling a map from the stubs of the descriptors to labels.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α W E w Z A d n:num. ∀X:disk_slab_kit.",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"disk_patch_expands(K, M, «low»(α, K, M), «high»(α, K, M), W)",
			"∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ρ:(num → num). " +
				"    port_scheme(36 * α, K, A, (A + 2) ^ E, f, ρ)",
			"36 * K ≤ w",
			"«buffer»(α, K, M, w) ≤ Z",
			"«overhead»(K, E, A, Z, d + 1) ≤ 2 ^ w",
			"W ≤ 2 * w",
			"disk_slab_kit_well(K, n, w, Z, A, X)",
		},
		Conclusion: "∃X':disk_slab_kit. " +
			"    disk_slab_kit_well(K, n, 16384 * w, (K + 2) * Z, 36 * A, X') ∧ " +
			"    (∀y:(num → num). " +
			"        (∀k:num. k < n ⇒ y(k) < 2) ⇒ " +
			"        «slab»⟨A:port_environment( " +
			"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
			"            B:prod(prod(set(port_environment(tile_label( " +
			"                                prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
			"                    num), " +
			"                num), " +
			"            C:set(port_environment( " +
			"                    tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
			"            E:prod(set(port_environment( " +
			"                        tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))), " +
			"                num) → " +
			"            num⟩(α, K, M, w, d, n, X, X', y))",
		Abbrev: Abbrev{
			{Name: "slab", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"∃O:set(set(A)). " +
				"∃Q:set(set(B)). " +
				"∃R:set(A). " +
				"∃X₀:set(C). " +
				"∃Λ:(set(A) → set(E)). " +
				"∃π:(set(B) → set(A)). " +
				"∃P:(set(A) → set(C)). " +
				"∃ξ:(set(A) → (C → num) → set(B)). " +
				"∃ω:(set(A) → int). " +
				"∃ω':(set(B) → int). " +
				"∃φ:(set(A) → E → C → int). " +
				"∃ψ:(set(A) → E → C → num → int). " +
				"∃μ:(A → num). " +
				"∃μ':(B → num). " +
				"∃f:(A → int). " +
				"∃f':(B → int). " +
				"∃χ:(A → num → int). " +
				"∃χ':(B → num → int). " +
				"∃v m t s:(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε γ:(C → num → int). " +
				"∃Φ:(set(num) → set(A)). " +
				"∃Φ':(set(num) → set(B)). " +
				"    (finite(R) ∧ card(R) < 2 ^ w) ∧ " +
				"    (∀q:A. q ∈ R ⇒ 0 < μ(q)) ∧ " +
				"    finite(Q) ∧ " +
				"    (∀S:set(B). S ∈ Q ⇒ π(S) ∈ O) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ " +
				"        bijective_on(indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}), " +
				"            {S:set(B) | S ∈ Q ∧ π(S) = T}, " +
				"            ξ(T))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} μ(q) = Σ_{x∈P(T)} m(x)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} f(q) = Σ_{x∈P(T)} η(x)) ∧ " +
				"    (∀k:num. ∀T:set(A). T ∈ O ∧ k < d ⇒ Σ_{q∈T} χ(q, k) = Σ_{x∈P(T)} γ(x, k)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{x∈P(T)} t(x) ≤ n) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ 36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{q∈T} μ(q)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} μ'(q) = Σ_{x∈P(T)} m'(x, z(x))) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} f'(q) = Σ_{x∈P(T)} (η(x) + ε(x, z(x)))) ∧ " +
				"    (∀k:num. ∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ∧ k < d + 4 ⇒ " +
				"        Σ_{q∈ξ(T, z)} χ'(q, k) = " +
				"        Σ_{x∈P(T)} disk_clip_tariff(d, γ(x), η(x), &m(x), &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, z(x)))), k)) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} φ(T, ζ, x)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{x∈P(T)} ψ(T, ζ, x, z(x))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ⇒ " +
				"        |φ(T, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
				"        real_of_int(φ(T, ζ, x)) = " +
				"        Σ_{j<v(x)} real_zpow(&2, ε(x, j)) * real_of_int(ψ(T, ζ, x, j))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. ∀j:num. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P(T) ∧ j < v(x) ⇒ " +
				"        |ψ(T, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. x ∈ X₀ ⇒ 0 < m(x) ∧ v(x) ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. ∀j:num. x ∈ X₀ ∧ j < v(x) ⇒ -&(«low»(α, K, M) * (2 * w)) ≤ ε(x, j)) ∧ " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ X₀ ∧ j < v(x) ⇒ " +
				"        4 * α * m'(x, j) ≤ " +
				"        m(x) + " +
				"        4 * α * K * t(x) + " +
				"        36 * α * s(x) + " +
				"        «damage»(α, K) * " +
				"        (disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, j)) + " +
				"            disk_high_shift(«high»(α, K, M) * (2 * w), ε(x, j)))) ∧ " +
				"    disk_lies_over(d, " +
				"        O, " +
				"        f, " +
				"        χ, " +
				"        ω, " +
				"        Φ, " +
				"        «kit configurations»(n, X, y), " +
				"        X.exponent, " +
				"        X.charge, " +
				"        X.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X, y) ⇒ Σ_{q∈Φ(S)} μ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j)) ∧ " +
				"    disk_lies_over(d + 4, " +
				"        Q, " +
				"        f', " +
				"        χ', " +
				"        ω', " +
				"        Φ', " +
				"        «kit configurations»(n, X', y), " +
				"        X'.exponent, " +
				"        X'.charge, " +
				"        X'.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X', y) ⇒ Σ_{j∈S} «q»(α, K) ^ X'.heat(j) ≤ Σ_{q∈Φ'(S)} μ'(q))"},
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "old above", Text: "λκ:(A → num → prod(num, num)). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λT:set(A). " +
				"    disk_lifts(F, fst, λj:prod(A, num). λp:num. socket_label(κ(fst(j), p), ℓ(j, p)), T)"},
			{Name: "deck", Text: "λK:num. " +
				"λα:num. " +
				"λw:num. " +
				"λZ:num. " +
				"λN:num. " +
				"λd:num. " +
				"λn:num. " +
				"λR:set(A). " +
				"λt:(A → num). " +
				"λβ:(A → num). " +
				"λθ:(A → num). " +
				"λe:(A → int). " +
				"λc:(A → num → int). " +
				"λκ:(A → num → prod(num, num)). " +
				"λg:(A → (num → num) → int). " +
				"λX₀:set(C). " +
				"λU:(C → set(num)). " +
				"λτ:(C → prod(num, num) → prod(num, num)). " +
				"λs:(C → num). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λP:(set(A) → set(C)). " +
				"    (0 < n) ∧ " +
				"    (n ≤ N) ∧ " +
				"    (disk_knit(R, n, t, κ)) ∧ " +
				"    (finite(R)) ∧ " +
				"    ((card(R) + 2) ^ K ≤ 2 ^ w) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ card(T) ≤ N) ∧ " +
				"    (∀j:A. " +
				"        j ∈ R ⇒ " +
				"        t(j) ≤ n ∧ β(j) < 2 ∧ θ(j) ≤ K ∧ |e(j)| ≤ &Z ∧ (∀k:num. k < d ⇒ |c(j, k)| ≤ &Z)) ∧ " +
				"    (∀r:A. ∀y:(num → num). r ∈ R ⇒ |g(r, y)| ≤ 2 ^ ((θ(r) + 1) * (2 * w))) ∧ " +
				"    (∀r:A. ∀y:(num → num). ∀p:num. " +
				"        r ∈ R ∧ p < 4 ∧ 2 ^ ((K + 1) * (2 * w)) ≤ y(p) ⇒ g(r, y) = 0) ∧ " +
				"    (∀r:A. ∀y:(num → num). ∀p:num. " +
				"        r ∈ R ∧ θ(r) = 0 ∧ p < 4 ∧ 2 ^ (2 * w) ≤ y(p) ⇒ g(r, y) = 0) ∧ " +
				"    (∀r:A. r ∈ R ⇒ finite(«states»(g(r))) ∧ card(«states»(g(r))) ≤ 2 ^ ((θ(r) + 1) * w)) ∧ " +
				"    (finite(X₀)) ∧ " +
				"    (∀x:C. " +
				"        x ∈ X₀ ⇒ " +
				"        U(x) ≠ ∅ ∧ " +
				"        card(U(x)) ≤ K ∧ " +
				"        disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"        injective_on(U(x), ρ(x)) ∧ " +
				"        image(ρ(x), U(x)) ⊆ R ∧ " +
				"        ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ⇒ 0 < s(x))) ∧ " +
				"    (injective_on(X₀, λx:C. image(ρ(x), U(x)))) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        ∀G:set(C). " +
				"            G ⊆ X₀ ∧ " +
				"            (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
				"            ⋃image(λx:C. image(ρ(x), U(x)), G) = T ⇔ " +
				"            G = P(T)) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        (∀h:(A → num). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u))) ∧ " +
				"        (∀h:(A → int). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u)))) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n) ∧ " +
				"    (∀y:(num → num). ∀T:set(A). ∀μ:(A → num). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ " +
				"        36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{j∈T} μ(j))"},
			{Name: "fulls", Text: "λK:num. " +
				"λw:num. " +
				"λR:set(A). " +
				"λκ:(A → num → prod(num, num)). " +
				"λg:(A → (num → num) → int). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λω:(num → int). " +
				"    (finite(F)) ∧ " +
				"    (∀q:prod(A, num). q ∈ F ⇒ fst(q) ∈ R) ∧ " +
				"    (∀q:prod(A, num). ∀p:num. q ∈ F ∧ p < 4 ⇒ ℓ(q, p) < 2 ^ ((K + 1) * (2 * w))) ∧ " +
				"    (∀r:A. ∀y:(num → num). " +
				"        (∀p:num. p < 4 ∧ κ(r, p) = pair_swap(κ(r, p)) ⇒ y(p) = 0) ⇒ " +
				"        g(r, y) = " +
				"        Σ_{j∈{j:prod(A, num) | j ∈ F ∧ fst(j) = r ∧ (∀p:num. p < 4 ∧ ¬(κ(r, p) = pair_swap(κ(r, p))) ⇒ ℓ(j, p) = y(p))}} ω(snd(j)))"},
			{Name: "catalog", Text: "λK M α w:num. " +
				"λt β:(A → num). " +
				"λκ:(A → num → prod(num, num)). " +
				"λg:(A → (num → num) → int). " +
				"λθ:(A → num). " +
				"λX₀:set(C). " +
				"λU:(C → set(num)). " +
				"λτ:(C → prod(num, num) → prod(num, num)). " +
				"λs:(C → num). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λΓ:(C → disk_alternatives(num)). " +
				"    disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ) ∧ " +
				"    (∀x:C. " +
				"        x ∈ X₀ ⇒ " +
				"        disk_alternatives_of(K, " +
				"            M, " +
				"            α, " +
				"            w, " +
				"            U(x), " +
				"            τ(x), " +
				"            s(x), " +
				"            b(x), " +
				"            λu:num. t(ρ(x, u)), " +
				"            λu:num. β(ρ(x, u)), " +
				"            λu:num. g(ρ(x, u)), " +
				"            λu:num. θ(ρ(x, u)), " +
				"            Γ(x)))"},
		},
	},
		func(
			a *Argument,
			K, M, α, W, E, w, Z, A, d, n *Expr[Nat],
			X Term,
			positive, shrink, patch, scheme, basic, buffer, overhead, twice, well Fact,
		) {
			// The reset: a deck of tiles under the kit, with tables, full records and descriptors.
			reset := a.Simplified(
				GroupPremises(positive, scheme, basic, overhead, well, At(KitSlabDeck, K, α, E, w, Z, A, d, n, X)))
			R, t, β, θ, e, tiles := a.Unpack5(reset, "R", "t", "β", "θ", "e")
			c, κ, g, F, ℓ, records := a.Unpack5(tiles, "c", "κ", "g", "F", "ℓ")
			X0, U, τ, s, b, windows := a.Unpack5(records, "X₀", "U", "τ", "s", "b")
			ρ, P, ready := a.Unpack2(windows, "ρ", "P")
			deck, after := deckClausesOf(
				a,
				ready,
				"the full records are finitely many",
				"a full record lies over a tile",
				"the labels of a full record are below the width of the hottest tile",
				"a table is the total weight of the full records above its tile",
				"at every bit input the kit lies over the configurations of tiles")
			lies := after[4]
			listing := a.Have(
				"a window of a descriptor is a nonempty window of records listing tiles of the deck one-to-one",
				Statement{
					Binders: "∀x:set( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))).",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "U(x) ≠ ∅ ∧ " +
						"disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
						"injective_on(U(x), ρ(x)) ∧ " +
						"image(ρ(x), U(x)) ⊆ R",
				},
				By(deck.windows))
			views := a.Conjuncts(
				GroupPremises(listing, At(slab_weights.DescriptorWindowClauses, R, κ, X0, U, τ, s, b, ρ)),
				"a window is a nonempty connected window of its port map listing tiles of the deck one-to-one",
				"a dart of a window that is no stub is joined inside it to the reversed socket",
				"no socket of a window is the reverse of the socket of one of its stubs")

			// The catalog: the alternatives of the descriptors, at patch width 2w.
			connected := a.Have(
				"a window of a descriptor is a nonempty connected window of its port map",
				Statement{
					Binders: "∀x:set( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))).",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "U(x) ≠ ∅ ∧ " +
						"port_window(U(x), τ(x), s(x), b(x)) ∧ " +
						"graph_connected(U(x), port_simple(τ(x)))",
				},
				By(views[0]))
			rows := a.Have(
				"the rows of a descriptor are at most K tiles of the deck",
				Statement{
					Binders: "∀x:set( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))).",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "card(U(x)) ≤ K ∧ image(ρ(x), U(x)) ⊆ R",
				},
				By(deck.windows))
			stubbed := a.Have(
				"a window without a terminal has a stub",
				Statement{
					Binders: "∀x:set( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))).",
					Hypotheses: []string{
						"x ∈ X₀",
						"∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0",
					},
					Conclusion: "0 < s(x)",
				},
				By(deck.windows))
			heats := a.Have(
				"a tile has heat at most K",
				Statement{
					Binders: "∀r:port_environment( " +
						"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))).",
					Hypotheses: []string{
						"r ∈ R",
					},
					Conclusion: "θ(r) ≤ K",
				},
				By(deck.ranged))
			Γ, alternatives := a.Unpack(
				GroupPremises(
					twice,
					patch,
					deck.finiteX,
					connected,
					rows,
					stubbed,
					heats,
					deck.tables,
					deck.tableEnds,
					deck.coldEnds,
					deck.states,
					At(catalog_round.CatalogRound, K, M, α, W, w, R, t, β, κ, g, θ, X0, U, τ, s, b, ρ)),
				"Γ")
			cataloged := a.Conjuncts(
				alternatives,
				"each Γ(x) is a set of alternatives of x",
				"the records of an alternative are joined along its port map off its stubs",
				"a socket of an alternative off its stubs is on one port of one new record",
				"at its stubs an alternative carries the descriptor's sockets")
			sets, joined, once, stubSockets := cataloged[0], cataloged[1], cataloged[2], cataloged[3]
			clauses := func(p *Argument, inX Fact, x Term) []Fact {
				return p.Conjuncts(
					p.Unfolded(GroupPremises(inX, sets.At(x)), catalog_round.DiskAlternativesOfDef),
					"the descriptor has at most 2^(2·2w) alternatives",
					"which are nonempty connected windows with its stubs",
					"of bounded exponent",
					"and size",
					"with its roots",
					"and terminals",
					"each the descriptor itself or a terminal-free disk",
					"summing to its boundary value",
					"their volume paid",
					"their heats at most K",
					"their tables within the wide width",
					"bounded at the width of their heat",
					"with the states that width allows")
			}
			diskCatalog := a.Have(
				"Γ catalogs alternatives for the descriptors",
				"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
				Unfold(knit_catalog.DiskCatalogDef),
				SplitConjAll(
					Case(
						"every alternative is a nonempty connected window with the descriptor's stubs",
						Derive(func(p *Argument) {
							x := p.Fix("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							p.Show(
								"as its alternatives say",
								By(given[1], clauses(p, given[0], x)[1].At(j)))
						})),
					Case(
						"its records are joined along its port map off its stubs",
						By(joined)),
					Case(
						"a socket off its stubs is on one port of one new record",
						By(once)),
					Case(
						"at its stubs it carries the descriptor's sockets",
						By(stubSockets)),
					Case(
						"it has as many roots as its descriptor",
						Derive(func(p *Argument) {
							x := p.Fix("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							p.Show(
								"as its alternatives say",
								By(given[1], clauses(p, given[0], x)[4].At(j)))
						})),
					Case(
						"and the same terminals with their bits",
						Derive(func(p *Argument) {
							x := p.Fix("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							p.Show(
								"as its alternatives say",
								By(given[1], clauses(p, given[0], x)[5].At(j)))
						}))))
			catalog := a.Have(
				"the deck's catalog of alternatives",
				"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
				By(diskCatalog, sets))

			// The new kit: the new records with the tariffs, numbered.
			e1, c1, tariffed := a.Unpack2(
				GroupPremises(
					positive,
					shrink,
					basic,
					buffer,
					ready,
					catalog,
					At(KitSlabNextKit, K, M, α, w, Z, A, d, n, R, t, β, θ, e, c, κ, g, X0, U, τ, s, b, ρ, P, Γ)),
				"e₁", "c₁")
			tariffs := a.Conjuncts(
				tariffed,
				"the exponents of the window of an alternative sum "+
					"to the exponent of its descriptor with its shift",
				"its charges sum to its tariff",
				"the new records lie under a kit")
			exponents, charges := tariffs[0], tariffs[1]
			Xʹ, kitted := a.Unpack(tariffs[2], "X'")
			nextKit := a.Conjuncts(
				kitted,
				"the new kit is well at 16384w, (K + 2)Z and 36A",
				"at every input the new kit lies over the configurations of new records")
			newWell, liesUnder := nextKit[0], nextKit[1]

			a.Take(Xʹ)
			a.Show(
				"the numbered kit is the new kit of the slab",
				SplitConj(
					Case(
						"the new kit is well at 16384w, (K + 2)Z and 36A",
						By(newWell)),
					Case(
						"at every bit input the two kits lie over structural configurations",
						Derive(func(q *Argument) {
							y := q.FixAs[Fun[Nat, Nat]]("y")
							bits := q.Assume()
							Φ, under := q.Unpack(GroupPremises(bits, lies.At(y)), "Φ")
							Ψ, over := q.Unpack(liesUnder.At(y), "Ψ")
							joined := q.Simplified(
								GroupPremises(
									positive,
									shrink,
									ready,
									catalog,
									exponents,
									charges,
									under,
									over,
									At(
										KitSlabJoin,
										K, M, α, w, Z, A, d, n,
										X, Xʹ,
										R, t, β, θ, e, c, κ, g, X0, U, τ, s, b, ρ, P,
										F, ℓ, Γ, e1, c1,
										y, Φ, Ψ)))
							q.Show(
								"the deck, its catalog and the two kits join into the structural configurations of the slab",
								By(joined))
						}))))
		}),
})}
