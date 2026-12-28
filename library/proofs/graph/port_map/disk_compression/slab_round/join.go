package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabJoin — the round on one slab at one input, from its parts: when a deck ready for a round,
// with its full records, its catalog and the tariffs on its new records, lies under the old kit
// and the new kit lies over its new records at an input ι, as KitSlabDeck and KitSlabNextKit
// conclude, the two kits lie over structural configurations as KitSlabRound's «slab» states, at
// the configurations of the deck and of the new records: the maps between these configurations,
// the masses and the sums over windows are those of KitSlabParts, the labellings of stubs and the
// boundary values those of KitSlabWeights at the weights of the old kit, the weight of a
// configuration is the total weight of the configurations of full records above it, and at these
// witnesses every clause is a clause of one of the two, or of the hypotheses on the kits.
var KitSlabJoin = kitSlabJoinThm{family.Add(registry.ProofEntry{
	Name: "KitSlabJoin",
	Key:  "prop_5a031a203e0e592c",
	Reading: "X is the old kit and X' the new one. R is the deck's set of records, with terminals t " +
		"(0 for none), bits β, heats θ, exponents e, charges c(j, k), numeric sockets κ(j, p) at the " +
		"ports p < 4 and tables g; n is the number of terminals. X₀ are the descriptors: U(x), τ(x), " +
		"b(x, i) for i < s(x) and ρ(x, u) are the window, the port map, the stubs and the rows of x, and " +
		"P(T) are the parts of a configuration T. «deck» states that the deck is ready for a round at " +
		"the width w, the cap Z and the area N; «fulls» states its full records F with their labels ℓ, " +
		"each over a record of the old kit, whose weights total the tables; «catalog» that Γ catalogs " +
		"alternatives for the descriptors, the vertex u of the window of the alternative j of x being " +
		"the new record ((x, j), u); e₁ and c₁ are the exponent and the charges of a new record, with " +
		"the window sums «tariffs». At the input ι, Φ sends the configurations of the old kit to " +
		"configurations of the deck and Ψ those of the new kit to configurations of new records, the old " +
		"kit lying over the deck and the new kit over the new records. «slab» is KitSlabRound's, read at " +
		"the records of the deck, the new records, the descriptors and the labellings of stubs.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w Z N d n:num. " +
			"∀X X':disk_slab_kit. " +
			"∀R:set(A). " +
			"∀t β θ:(A → num). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀g:(A → (num → num) → int). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀F:set(prod(A, num)). " +
			"∀ℓ:(prod(A, num) → num → num). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀e₁:(prod(prod(C, num), num) → int). " +
			"∀c₁:(prod(prod(C, num), num) → num → int). " +
			"∀ι:(num → num). " +
			"∀Φ:(set(num) → set(A)). " +
			"∀Ψ:(set(num) → set(prod(prod(C, num), num))).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"«deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P)",
			"«fulls»(K, w, R, κ, g, F, ℓ, X.weight)",
			"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
			"«tariffs»(α, K, M, w, d, X₀, U, ρ, θ, e, c, Γ, e₁, c₁)",
			"disk_lies_over(d, " +
				"    disk_configurations(R, n, t, β, κ, ι), " +
				"    e, " +
				"    c, " +
				"    λT:set(A). Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} X.weight(snd(q))), " +
				"    Φ, " +
				"    «kit configurations»(n, X, ι), " +
				"    X.exponent, " +
				"    X.charge, " +
				"    X.weight) ∧ " +
				"(∀S:set(num). " +
				"    S ∈ «kit configurations»(n, X, ι) ⇒ " +
				"    Σ_{q∈Φ(S)} «q»(α, K) ^ θ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j))",
			"disk_lies_over(d + 4, " +
				"    disk_configurations(disk_catalog_records(X₀, Γ), " +
				"        n, " +
				"        «new terminal», " +
				"        «new bit», " +
				"        «new socket», " +
				"        ι), " +
				"    e₁, " +
				"    c₁, " +
				"    λT:set(prod(prod(C, num), num)). " +
				"        Σ_{S∈«new above»(T)} (Π_{q∈S} «new table»(fst(q), snd(q))), " +
				"    Ψ, " +
				"    «kit configurations»(n, X', ι), " +
				"    X'.exponent, " +
				"    X'.charge, " +
				"    X'.weight) ∧ " +
				"(∀S:set(num). " +
				"    S ∈ «kit configurations»(n, X', ι) ⇒ " +
				"    Σ_{j∈S} «q»(α, K) ^ X'.heat(j) ≤ Σ_{q∈Ψ(S)} «q»(α, K) ^ «new heat»(q))",
		},
		Conclusion: "«slab»⟨A:A, B:prod(prod(C, num), num), C:C, E:(prod(C, num) → num)⟩(α, " +
			"    K, " +
			"    M, " +
			"    w, " +
			"    d, " +
			"    n, " +
			"    X, " +
			"    X', " +
			"    ι)",
		Abbrev: Abbrev{
			{Name: "slab", Text: "λα K M w d n:num. " +
				"λX X':disk_slab_kit. " +
				"λy:(num → num). " +
				"∃O:set(set(A)). " +
				"∃Q:set(set(B)). " +
				"∃R':set(A). " +
				"∃Y₀:set(C). " +
				"∃Λ:(set(A) → set(E)). " +
				"∃π:(set(B) → set(A)). " +
				"∃P':(set(A) → set(C)). " +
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
				"∃v m t' s':(C → num). " +
				"∃m':(C → num → num). " +
				"∃η:(C → int). " +
				"∃ε γ:(C → num → int). " +
				"∃Φ₀:(set(num) → set(A)). " +
				"∃Φ':(set(num) → set(B)). " +
				"    (finite(R') ∧ card(R') < 2 ^ w) ∧ " +
				"    (∀q:A. q ∈ R' ⇒ 0 < μ(q)) ∧ " +
				"    finite(Q) ∧ " +
				"    (∀S:set(B). S ∈ Q ⇒ π(S) ∈ O) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ T ⊆ R' ∧ finite(P'(T)) ∧ P'(T) ⊆ Y₀) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ " +
				"        bijective_on(indexed_functions(P'(T), λx:C. 0, λx:C. {j:num | j < v(x)}), " +
				"            {S:set(B) | S ∈ Q ∧ π(S) = T}, " +
				"            ξ(T))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} μ(q) = Σ_{x∈P'(T)} m(x)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{q∈T} f(q) = Σ_{x∈P'(T)} η(x)) ∧ " +
				"    (∀k:num. ∀T:set(A). T ∈ O ∧ k < d ⇒ Σ_{q∈T} χ(q, k) = Σ_{x∈P'(T)} γ(x, k)) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ Σ_{x∈P'(T)} t'(x) ≤ n) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ 36 * α * Σ_{x∈P'(T)} s'(x) ≤ Σ_{q∈T} μ(q)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P'(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} μ'(q) = Σ_{x∈P'(T)} m'(x, z(x))) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P'(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        Σ_{q∈ξ(T, z)} f'(q) = Σ_{x∈P'(T)} (η(x) + ε(x, z(x)))) ∧ " +
				"    (∀k:num. ∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P'(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ∧ k < d + 4 ⇒ " +
				"        Σ_{q∈ξ(T, z)} χ'(q, k) = " +
				"        Σ_{x∈P'(T)} disk_clip_tariff(d, γ(x), η(x), &m(x), &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, z(x)))), k)) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ O ⇒ finite(Λ(T)) ∧ card(Λ(T)) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P'(T)} s'(x))) ∧ " +
				"    (∀T:set(A). T ∈ O ⇒ ω(T) = Σ_{ζ∈Λ(T)} Π_{x∈P'(T)} φ(T, ζ, x)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ O ∧ z ∈ indexed_functions(P'(T), λx:C. 0, λx:C. {j:num | j < v(x)}) ⇒ " +
				"        ω'(ξ(T, z)) = Σ_{ζ∈Λ(T)} Π_{x∈P'(T)} ψ(T, ζ, x, z(x))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P'(T) ⇒ " +
				"        |φ(T, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
				"        real_of_int(φ(T, ζ, x)) = " +
				"        Σ_{j<v(x)} real_zpow(&2, ε(x, j)) * real_of_int(ψ(T, ζ, x, j))) ∧ " +
				"    (∀T:set(A). ∀ζ:E. ∀x:C. ∀j:num. " +
				"        T ∈ O ∧ ζ ∈ Λ(T) ∧ x ∈ P'(T) ∧ j < v(x) ⇒ " +
				"        |ψ(T, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. x ∈ Y₀ ⇒ 0 < m(x) ∧ v(x) ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. ∀j:num. x ∈ Y₀ ∧ j < v(x) ⇒ -&(«low»(α, K, M) * (2 * w)) ≤ ε(x, j)) ∧ " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ Y₀ ∧ j < v(x) ⇒ " +
				"        4 * α * m'(x, j) ≤ " +
				"        m(x) + " +
				"        4 * α * K * t'(x) + " +
				"        36 * α * s'(x) + " +
				"        «damage»(α, K) * " +
				"        (disk_low_shift(«low»(α, K, M) * (2 * w), ε(x, j)) + " +
				"            disk_high_shift(«high»(α, K, M) * (2 * w), ε(x, j)))) ∧ " +
				"    disk_lies_over(d, " +
				"        O, " +
				"        f, " +
				"        χ, " +
				"        ω, " +
				"        Φ₀, " +
				"        «kit configurations»(n, X, y), " +
				"        X.exponent, " +
				"        X.charge, " +
				"        X.weight) ∧ " +
				"    (∀S:set(num). " +
				"        S ∈ «kit configurations»(n, X, y) ⇒ Σ_{q∈Φ₀(S)} μ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j)) ∧ " +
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
			{Name: "expand", Text: "λG:set(C). λz:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = z(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "rows", Text: "λU:(C → set(num)). λρ:(C → num → A). λx:C. image(ρ(x), U(x))"},
			{Name: "back", Text: "λU:(C → set(num)). λρ:(C → num → A). λS:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(U, ρ, fst(fst(r))), S)"},
			{Name: "stubs", Text: "λs:(C → num). λG:set(C). " +
				"    {v:prod(C, num) | fst(v) ∈ G ∧ snd(v) < s(fst(v))}"},
			{Name: "labels", Text: "λK:num. " +
				"λw:num. " +
				"λs:(C → num). " +
				"λG:set(C). " +
				"λφ:(prod(C, num) → prod(C, num)). " +
				"    {ζ:prod(C, num) → num | " +
				"        ζ ∈ " +
				"        indexed_functions(«stubs»(s, G), " +
				"            λv:prod(C, num). 0, " +
				"            λv:prod(C, num). {j:num | j < 2 ^ («wide»(K) * (2 * w))}) ∧ " +
				"        (∀v:prod(C, num). v ∈ «stubs»(s, G) ⇒ ζ(v) = ζ(φ(v)))}"},
			{Name: "value", Text: "λK:num. " +
				"λw:num. " +
				"λU:(C → set(num)). " +
				"λτ:(C → prod(num, num) → prod(num, num)). " +
				"λs:(C → num). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λg:(A → (num → num) → int). " +
				"λζ:(prod(C, num) → num). " +
				"λx:C. " +
				"    disk_boundary_value(U(x), " +
				"        τ(x), " +
				"        s(x), " +
				"        b(x), " +
				"        «wide»(K) * (2 * w), " +
				"        λu:num. g(ρ(x, u)), " +
				"        λk:num. ζ((x, k)))"},
			{Name: "alternative", Text: "λK:num. " +
				"λw:num. " +
				"λs:(C → num). " +
				"λΓ:(C → disk_alternatives(num)). " +
				"λζ:(prod(C, num) → num). " +
				"λx:C. " +
				"λj:num. " +
				"    disk_boundary_value(Γ(x).window(j), " +
				"        Γ(x).map(j), " +
				"        s(x), " +
				"        Γ(x).stub(j), " +
				"        «wide»(K) * (2 * w), " +
				"        Γ(x).table(j), " +
				"        λk:num. ζ((x, k)))"},
			{Name: "vanishing", Text: "λr:prod(prod(C, num), num). " +
				"    {y:num → num | " +
				"        y ∈ «states»(«new table»(r)) ∧ " +
				"        (∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0)}"},
			{Name: "new full", Text: "{q:prod(prod(prod(C, num), num), num → num) | " +
				"    fst(q) ∈ disk_catalog_records(X₀, Γ) ∧ snd(q) ∈ «vanishing»(fst(q))}"},
			{Name: "new above", Text: "λS:set(prod(prod(C, num), num)). " +
				"    disk_lifts(«new full», " +
				"        fst, " +
				"        λj:prod(prod(prod(C, num), num), num → num). λp:num. " +
				"            socket_label(«new socket»(fst(j), p), snd(j)(p)), " +
				"        S)"},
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
				"λΓ:(C → disk_alternatives(num)). " +
				"λx:C. " +
				"λj:num. " +
				"λk:num. " +
				"    disk_clip_tariff(d, " +
				"        λi:num. Σ_{u∈U(x)} c(ρ(x, u), i), " +
				"        Σ_{u∈U(x)} e(ρ(x, u)), " +
				"        &(Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))), " +
				"        &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), Γ(x).exponent(j))), " +
				"        k)"},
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
			{Name: "tariffs", Text: "λα:num. " +
				"λK:num. " +
				"λM:num. " +
				"λw:num. " +
				"λd:num. " +
				"λX₀:set(C). " +
				"λU:(C → set(num)). " +
				"λρ:(C → num → A). " +
				"λθ:(A → num). " +
				"λe:(A → int). " +
				"λc:(A → num → int). " +
				"λΓ:(C → disk_alternatives(num)). " +
				"λe₁:(prod(prod(C, num), num) → int). " +
				"λc₁:(prod(prod(C, num), num) → num → int). " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"        Σ_{u∈Γ(x).window(j)} e₁(((x, j), u)) = Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(j)) ∧ " +
				"    (∀x:C. ∀j k:num. " +
				"        x ∈ X₀ ∧ j < Γ(x).count ∧ k < d + 4 ⇒ " +
				"        Σ_{u∈Γ(x).window(j)} c₁(((x, j), u), k) = " +
				"        «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, j, k))"},
		},
	},
		func(
			a *Argument,
			K, M, α, w, Z, N, d, n *Expr[Nat],
			X, Xʹ Term,
			R *Expr[Set[A]],
			t, β, θ *Expr[Fun[A, Nat]],
			e *Expr[Fun[A, Int]],
			c *Expr[Fun2[A, Nat, Int]],
			κ *Expr[Fun2[A, Nat, Prod[Nat, Nat]]],
			g *Expr[Fun2[A, Fun[Nat, Nat], Int]],
			X0 *Expr[Set[C]],
			U *Expr[Fun[C, Set[Nat]]],
			τ *Expr[Fun2[C, Prod[Nat, Nat], Prod[Nat, Nat]]],
			s *Expr[Fun[C, Nat]],
			b *Expr[Fun2[C, Nat, Prod[Nat, Nat]]],
			ρ *Expr[Fun2[C, Nat, A]],
			P *Expr[Fun[Set[A], Set[C]]],
			F *Expr[Set[Prod[A, Nat]]],
			ℓ *Expr[Fun2[Prod[A, Nat], Nat, Nat]],
			Γ Term,
			e1 *Expr[Fun[Prod[Prod[C, Nat], Nat], Int]],
			c1 *Expr[Fun2[Prod[Prod[C, Nat], Nat], Nat, Int]],
			ι *Expr[Fun[Nat, Nat]],
			Φ *Expr[Fun[Set[Nat], Set[A]]],
			Ψ *Expr[Fun[Set[Nat], Set[Prod[Prod[C, Nat], Nat]]]],
			positive, shrink, deck, fulls, catalog, tariffs, olds, news Fact,
		) {
			// The clauses that name neither a weight nor a kit, and the clauses on the weights
			// with the pairing φ of the stubs, the weight of a full record being that of the old kit.
			structure := a.Simplified(
				GroupPremises(
					positive,
					shrink,
					deck,
					catalog,
					tariffs,
					At(
						KitSlabParts,
						K, M, α, w, Z, N, d, n,
						R, t, β, θ, e, c, κ, g, X0, U, τ, s, b, ρ, P,
						Γ, e1, c1, ι)))
			_, weights := a.Unpack(
				GroupPremises(
					deck,
					fulls,
					catalog,
					At(
						slab_weights.KitSlabWeights,
						K, M, α, w, Z, N, d, n,
						R, t, β, θ, e, c, κ, g, X0, U, τ, s, b, ρ, P,
						F, ℓ, a.Term("X.weight"), Γ, ι)),
				"φ")

			// The structural configurations are the configurations of the deck and of the new
			// records at ι, over the records and the descriptors; a configuration has its parts and,
			// for each choice of alternatives, its expansion; the labellings of a configuration are
			// those of the stubs of its parts that agree across its pairing; a configuration weighs as
			// the configurations of full records above it; the factors of the two weights are the
			// boundary values of a part and of its alternatives; the mass of a record is q to its heat;
			// a descriptor has the alternatives Γ and the masses, terminals, stubs, exponent and charges
			// of its window, an alternative its tariff; Φ and Ψ lift the configurations of the two kits.
			a.Take(a.Term("disk_configurations(R, n, t, β, κ, ι)"))
			a.Take(a.Term(
				"disk_configurations(disk_catalog_records(X₀, Γ), n, «new terminal», «new bit», «new socket», ι)"))
			a.Take(R)
			a.Take(X0)
			a.Take(a.Term("λT:set(A). «labels»(K, w, s, P(T), φ(T))"))
			a.Take(a.Term("λS:set(prod(prod(C, num), num)). «back»(U, ρ, S)"))
			a.Take(P)
			a.Take(a.Term("λT:set(A). «expand»(P(T))"))
			a.Take(a.Term("λT:set(A). Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} X.weight(snd(q)))"))
			a.Take(a.Term(
				"λT:set(prod(prod(C, num), num)). Σ_{S∈«new above»(T)} (Π_{q∈S} «new table»(fst(q), snd(q)))"))
			a.Take(a.Term("λT:set(A). λζ:(prod(C, num) → num). λx:C. «value»(K, w, U, τ, s, b, ρ, g, ζ, x)"))
			a.Take(
				a.Term("λT:set(A). λζ:(prod(C, num) → num). λx:C. λj:num. «alternative»(K, w, s, Γ, ζ, x, j)"))
			a.Take(a.Term("λq:A. «q»(α, K) ^ θ(q)"))
			a.Take(a.Term("λq:prod(prod(C, num), num). «q»(α, K) ^ «new heat»(q)"))
			a.Take(e)
			a.Take(e1)
			a.Take(c)
			a.Take(c1)
			a.Take(a.Term("λx:C. Γ(x).count"))
			a.Take(a.Term("λx:C. Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))"))
			a.Take(a.Term("λx:C. card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0})"))
			a.Take(s)
			a.Take(a.Term("λx:C. λj:num. Σ_{u∈Γ(x).window(j)} «q»(α, K) ^ Γ(x).heat(j, u)"))
			a.Take(a.Term("λx:C. Σ_{u∈U(x)} e(ρ(x, u))"))
			a.Take(a.Term("λx:C. λj:num. Γ(x).exponent(j)"))
			a.Take(a.Term("λx:C. λk:num. Σ_{u∈U(x)} c(ρ(x, u), k)"))
			a.Take(Φ)
			a.Take(Ψ)
			a.Show(
				"every clause is one on the parts, on the weights or on one of the two kits",
				SplitConjAll(
					Case(
						"the deck is finite",
						By(structure)),
					Case(
						"with fewer than 2^w records",
						By(structure)),
					Case(
						"a record has positive mass",
						By(structure)),
					Case(
						"the new configurations are finitely many",
						By(structure)),
					Case(
						"a new configuration lies over the rows of its descriptors, a configuration of the deck",
						By(structure)),
					Case(
						"the parts of a configuration are finitely many descriptors",
						By(structure)),
					Case(
						"the configurations over a configuration are the "+
							"expansions of the choices of alternatives, one-to-one",
						Derive(func(p *Argument) {
							p.FixAs[Set[A]]("T")
							configured := p.Assume()
							p.Show(
								"the fibre is the image of the choices under the expansion, which is one-to-one on them",
								By(configured, structure, functions.BijectiveOnDef))
						})),
					Case(
						"the mass of a configuration is the sum of the masses of its parts",
						By(structure)),
					Case(
						"so is its exponent",
						By(structure)),
					Case(
						"and each of its charges below d",
						By(structure)),
					Case(
						"its parts hold at most n terminals",
						By(structure)),
					Case(
						"36α times the stubs of its parts is at most its mass",
						By(structure)),
					Case(
						"the mass of an expansion is the sum of the masses of the chosen windows",
						By(structure)),
					Case(
						"its exponent is the sum over the parts of the exponent of the part with its shift",
						By(structure)),
					Case(
						"each of its charges below d + 4 is the sum of the tariffs of the chosen alternatives",
						By(structure)),
					Case(
						"the labellings of a configuration are few",
						By(weights)),
					Case(
						"the weight of a configuration is the sum of the products of the values of its parts",
						By(weights)),
					Case(
						"the weight of an expansion is the sum of the products of the values of the chosen alternatives",
						By(weights)),
					Case(
						"the value of a part is bounded and expands in the values of its alternatives",
						By(weights)),
					Case(
						"the value of an alternative is bounded",
						By(weights)),
					Case(
						"a descriptor has positive mass and at most 2^(factor·2w) alternatives",
						By(structure)),
					Case(
						"the shift of an alternative is above the low window",
						By(structure)),
					Case(
						"the mass of an alternative is within ClipBudget's allowance",
						By(structure)),
					Case(
						"the old kit lies over the configurations of the deck",
						By(olds)),
					Case(
						"with at least their masses",
						By(olds)),
					Case(
						"the new kit lies over the configurations of the new records",
						By(news)),
					Case(
						"with at most their masses",
						By(news))))
		}),
})}
