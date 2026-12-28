package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabParts — the parts of a deck with its catalog at one input: on a deck ready for a round,
// with the alternatives Γ of its descriptors and the tariffs on its new records, a configuration of
// new records lies over a configuration of the deck, the configurations over a configuration T
// are the expansions of the choices of alternatives of the parts of T, one-to-one; the volumes,
// exponents and charges of T and of an expansion are the sums over the parts of those of their
// windows, the parts hold at most n terminals and 36α times their stubs is at most the volume of T;
// and a descriptor has positive volume, at most 2^(factor·2w) alternatives, shifts within the low
// and the high window, and alternatives within ClipBudget's allowance.
// The windows and the alternatives are read clause by clause (DescriptorWindowClauses,
// AlternativeClauses). The counts are KitSlabPartsCounts', the map «back» and its fibres
// KitSlabPartsFibres', the sums over a configuration KitSlabPartsDeckSums' and those over an
// expansion KitSlabPartsExpandSums', each read at the clauses of the deck, the catalog and the
// tariffs it needs; the shifts and the allowance are the alternatives' own clauses.
var KitSlabParts = kitSlabPartsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabParts",
	Key:  "prop_b5e94bc4aa73ce9a",
	Reading: "R is the deck's set of records, with terminals t (0 for none), bits β, heats θ, " +
		"exponents e, charges c(j, k), numeric sockets κ(j, p) at the ports p < 4 and tables g; n is " +
		"the number of terminals. X₀ are the descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, u) " +
		"are the window, the port map, the stubs and the rows of x, and P(T) are the parts of a " +
		"configuration T. «deck» states that the deck is ready for a round at the width w, the cap Z " +
		"and the area N: a knit of few records within the kit's bounds, whose configurations have at " +
		"most N records, with the table bounds CatalogRound asks for, and cut by the separator at rate " +
		"36α into descriptors as CutDeckDescriptors concludes. «catalog» states that Γ catalogs " +
		"alternatives for the descriptors, each Γ(x) a set of alternatives of x: the vertex u of the " +
		"window of the alternative j is the new record ((x, j), u). e₁ and c₁ are the exponent and the " +
		"charges of a new record, with the window sums «tariffs». «parts» is the list of the clauses " +
		"of KitSlabRound's «slab» that name neither a weight nor a kit, at the configurations of the " +
		"deck and of the new records at the input y, the map «back» from a configuration of new " +
		"records to the rows of its descriptors, the expansion «expand» of a choice of alternatives, " +
		"the mass q^θ of a record and the sums over the window of a descriptor or of an alternative.",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w Z N d n:num. " +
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
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀e₁:(prod(prod(C, num), num) → int). " +
			"∀c₁:(prod(prod(C, num), num) → num → int). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"«deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P)",
			"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
			"«tariffs»(α, K, M, w, d, X₀, U, ρ, θ, e, c, Γ, e₁, c₁)",
		},
		Conclusion: "«parts»(K, M, α, w, d, n, R, t, β, θ, e, c, κ, U, s, ρ, P, e₁, c₁, ι)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "expand", Text: "λG:set(C). λz:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = z(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "rows", Text: "λU:(C → set(num)). λρ:(C → num → A). λx:C. image(ρ(x), U(x))"},
			{Name: "back", Text: "λU:(C → set(num)). λρ:(C → num → A). λS:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(U, ρ, fst(fst(r))), S)"},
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
			{Name: "parts", Text: "λK:num. " +
				"λM:num. " +
				"λα:num. " +
				"λw:num. " +
				"λd:num. " +
				"λn:num. " +
				"λR:set(A). " +
				"λt:(A → num). " +
				"λβ:(A → num). " +
				"λθ:(A → num). " +
				"λe:(A → int). " +
				"λc:(A → num → int). " +
				"λκ:(A → num → prod(num, num)). " +
				"λU:(C → set(num)). " +
				"λs:(C → num). " +
				"λρ:(C → num → A). " +
				"λP:(set(A) → set(C)). " +
				"λe₁:(prod(prod(C, num), num) → int). " +
				"λc₁:(prod(prod(C, num), num) → num → int). " +
				"λy:(num → num). " +
				"    (finite(R) ∧ card(R) < 2 ^ w) ∧ " +
				"    (∀q:A. q ∈ R ⇒ 0 < «q»(α, K) ^ θ(q)) ∧ " +
				"    finite(disk_configurations(disk_catalog_records(X₀, Γ), " +
				"            n, " +
				"            «new terminal», " +
				"            «new bit», " +
				"            «new socket», " +
				"            y)) ∧ " +
				"    (∀S:set(prod(prod(C, num), num)). " +
				"        S ∈ " +
				"        disk_configurations(disk_catalog_records(X₀, Γ), " +
				"            n, " +
				"            «new terminal», " +
				"            «new bit», " +
				"            «new socket», " +
				"            y) ⇒ " +
				"        «back»(U, ρ, S) ∈ disk_configurations(R, n, t, β, κ, y)) ∧ " +
				"    (∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        {S:set(prod(prod(C, num), num)) | " +
				"            S ∈ " +
				"            disk_configurations(disk_catalog_records(X₀, Γ), " +
				"                n, " +
				"                «new terminal», " +
				"                «new bit», " +
				"                «new socket», " +
				"                y) ∧ " +
				"            «back»(U, ρ, S) = T} = " +
				"        image(«expand»(P(T)), «choices»(P(T))) ∧ " +
				"        injective_on(«choices»(P(T)), «expand»(P(T)))) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        Σ_{q∈T} «q»(α, K) ^ θ(q) = Σ_{x∈P(T)} Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        Σ_{q∈T} e(q) = Σ_{x∈P(T)} Σ_{u∈U(x)} e(ρ(x, u))) ∧ " +
				"    (∀k:num. ∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ k < d ⇒ " +
				"        Σ_{q∈T} c(q, k) = Σ_{x∈P(T)} Σ_{u∈U(x)} c(ρ(x, u), k)) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{q∈T} «q»(α, K) ^ θ(q)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ z ∈ «choices»(P(T)) ⇒ " +
				"        Σ_{q∈«expand»(P(T), z)} «q»(α, K) ^ «new heat»(q) = " +
				"        Σ_{x∈P(T)} Σ_{u∈Γ(x).window(z(x))} «q»(α, K) ^ Γ(x).heat(z(x), u)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ z ∈ «choices»(P(T)) ⇒ " +
				"        Σ_{q∈«expand»(P(T), z)} e₁(q) = " +
				"        Σ_{x∈P(T)} (Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(z(x)))) ∧ " +
				"    (∀k:num. ∀T:set(A). ∀z:(C → num). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ z ∈ «choices»(P(T)) ∧ k < d + 4 ⇒ " +
				"        Σ_{q∈«expand»(P(T), z)} c₁(q, k) = " +
				"        Σ_{x∈P(T)} «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, z(x), k)) ∧ " +
				"    (∀x:C. " +
				"        x ∈ X₀ ⇒ " +
				"        0 < Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u)) ∧ Γ(x).count ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"        -&(«low»(α, K, M) * (2 * w)) ≤ Γ(x).exponent(j) ∧ " +
				"        Γ(x).exponent(j) ≤ &((«high»(α, K, M) + M) * (2 * w))) ∧ " +
				"    (∀x:C. ∀j:num. " +
				"        x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"        4 * α * (Σ_{u∈Γ(x).window(j)} «q»(α, K) ^ Γ(x).heat(j, u)) ≤ " +
				"        Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u)) + " +
				"        4 * α * K * card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) + " +
				"        36 * α * s(x) + " +
				"        «damage»(α, K) * " +
				"        (disk_low_shift(«low»(α, K, M) * (2 * w), Γ(x).exponent(j)) + " +
				"            disk_high_shift(«high»(α, K, M) * (2 * w), Γ(x).exponent(j))))"},
		},
	},
		func(
			a *Argument,
			K, M, α, w, Z, N, d, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β, θ *Arrow[A, Nat],
			e *Arrow[A, Int],
			c *Arrow2[A, Nat, Int],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			Γ Term,
			e1 *Arrow[Prod[Prod[C, Nat], Nat], Int],
			c1 *Arrow2[Prod[Prod[C, Nat], Nat], Nat, Int],
			ι *Arrow[Nat, Nat],
			positive, shrink, ready, catalog, tariffed Fact,
		) {
			deck, _ := deckClausesOf(a, ready)
			windows := deckWindowsOf(a, deck, At(slab_weights.DescriptorWindowClauses, R, κ, X0, U, τ, s, b, ρ))
			cataloged := a.Conjuncts(
				catalog,
				"Γ catalogs alternatives for the descriptors",
				"each Γ(x) is a set of alternatives of x")
			alternatives := alternativeClausesOf(
				a,
				GroupPremises(
					cataloged[1],
					At(slab_weights.AlternativeClauses, K, M, α, w, t, β, g, θ, X0, U, τ, s, b, ρ, Γ)))
			tariffs := a.Conjuncts(
				tariffed,
				"the exponents of the window of an alternative sum "+
					"to the exponent of its descriptor with its shift",
				"its charges sum to its tariff")
			exponents, charges := tariffs[0], tariffs[1]
			nonempty := a.Have(
				"a window is nonempty and finite",
				"∀x:C. x ∈ X₀ ⇒ U(x) ≠ ∅ ∧ finite(U(x))",
				By(windows.descriptors))
			newFinite := a.Have(
				"the window of an alternative is finite",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
				By(alternatives.grown))
			counts := a.Conjuncts(
				GroupPremises(
					positive,
					shrink,
					deck.finiteR,
					deck.few,
					deck.finiteX,
					nonempty,
					alternatives.count,
					newFinite,
					At(KitSlabPartsCounts, K, α, w, n, R, θ, X0, U, ρ, Γ, ι)),
				"the deck is finite",
				"with fewer than 2^w records",
				"each of positive mass",
				"the configurations of new records are finitely many",
				"a descriptor has positive volume and at most 2^(factor·2w) alternatives")
			finiteDeck, fewRecords, heavyRecords, finiteNew, descriptorCounts :=
				counts[0], counts[1], counts[2], counts[3], counts[4]
			windowed := a.Have(
				"a window is a window of its port map listing records of the deck one-to-one",
				Statement{
					Binders: "∀x:C.",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "port_window(U(x), τ(x), s(x), b(x)) ∧ " +
						"injective_on(U(x), ρ(x)) ∧ " +
						"image(ρ(x), U(x)) ⊆ R",
				},
				By(windows.descriptors))
			fibres := a.Conjuncts(
				GroupPremises(
					deck.knit,
					deck.finiteR,
					deck.finiteX,
					windowed,
					windows.inside,
					deck.unique,
					cataloged[0],
					At(KitSlabPartsFibres, n, R, t, β, κ, X0, U, τ, s, b, ρ, P, Γ, ι)),
				"a configuration of new records covers a configuration of the deck",
				"the configurations over a configuration are the "+
					"expansions of the choices of alternatives of its parts")
			covers, expansions := fibres[0], fibres[1]
			sums := a.Conjuncts(
				GroupPremises(
					shrink,
					deck.parts,
					deck.sums,
					deck.terminals,
					deck.cut,
					At(KitSlabPartsDeckSums, K, α, d, n, R, t, β, θ, e, c, κ, X0, U, s, ρ, P, ι)),
				"the parts of a configuration are finitely many descriptors",
				"its volume is the sum over its parts of the volumes of their windows",
				"its exponent is the sum over its parts of the exponents of their windows",
				"each of its charges is the sum over its parts of the charges of their windows",
				"its parts hold at most n terminals",
				"36α times the stubs of its parts is at most its volume")
			finiteParts, volumeSum, exponentSum, chargeSums, fewTerminals, fewStubs :=
				sums[0], sums[1], sums[2], sums[3], sums[4], sums[5]
			sized := a.Have(
				"the parts of a configuration are finitely many descriptors",
				"∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ finite(P(T)) ∧ P(T) ⊆ X₀",
				By(deck.parts))
			expanded := a.Conjuncts(
				GroupPremises(
					sized,
					newFinite,
					exponents,
					charges,
					At(KitSlabPartsExpandSums, K, M, α, w, d, n, R, t, β, θ, e, c, κ, X0, U, ρ, P, Γ, e1, c1, ι)),
				"the volume of an expansion is the sum of the volumes of the chosen windows",
				"its exponent is the sum over the parts of the exponent of the part with its shift",
				"each of its charges is the sum of the tariffs of the chosen alternatives")
			newVolume, newExponent, newCharges := expanded[0], expanded[1], expanded[2]
			a.Show(
				"these are the clauses of the parts",
				SplitConjAll(
					Case(
						"the deck is finite",
						By(finiteDeck)),
					Case(
						"with fewer than 2^w records",
						By(fewRecords)),
					Case(
						"a record has positive mass",
						By(heavyRecords)),
					Case(
						"the configurations of new records are finitely many",
						By(finiteNew)),
					Case(
						"a configuration of new records covers a configuration of the deck",
						By(covers)),
					Case(
						"the parts of a configuration are finitely many descriptors",
						By(finiteParts)),
					Case(
						"the configurations over a configuration are the expansions of the choices, one-to-one",
						By(expansions)),
					Case(
						"the volume of a configuration is the sum over its parts",
						By(volumeSum)),
					Case(
						"so is its exponent",
						By(exponentSum)),
					Case(
						"and each of its charges",
						By(chargeSums)),
					Case(
						"its parts hold at most n terminals",
						By(fewTerminals)),
					Case(
						"36α times the stubs of its parts is at most its volume",
						By(fewStubs)),
					Case(
						"the volume of an expansion is the sum of the volumes of the chosen windows",
						By(newVolume)),
					Case(
						"its exponent is the sum over the parts of the exponent of the part with its shift",
						By(newExponent)),
					Case(
						"each of its charges is the sum of the tariffs of the chosen alternatives",
						By(newCharges)),
					Case(
						"a descriptor has positive volume and at most 2^(factor·2w) alternatives",
						By(descriptorCounts)),
					Case(
						"the shift of an alternative is within the low and the high window",
						By(alternatives.shifts)),
					Case(
						"the volume of an alternative is within ClipBudget's allowance",
						By(alternatives.allowance))))
		}),
})}
