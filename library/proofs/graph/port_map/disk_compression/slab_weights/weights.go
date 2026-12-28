package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabWeights — the weights of a deck with its catalog at one input, over stub labellings: on
// a deck ready for a round, with its full records and the alternatives Γ of its descriptors, the
// stubs of the parts of every configuration T are paired so that, over the labellings of the
// stubs that agree across the pairing, the weight of T is the sum of the products of the values
// of its parts and the weight of the expansion of a choice of alternatives is the sum of the
// products of the values of the chosen alternatives; the labellings number at most
// 2^(wide·2w·stubs), every value is at most 2^(factor·2w) in size, and the value of a part is the
// sum of the values of its alternatives scaled by their shifts.
// The windows and the alternatives are read clause by clause (DescriptorWindowClauses,
// AlternativeClauses). The stubs are paired through an assembly of the configuration from the
// windows of its parts (KitSlabPairing); the weight of the configuration is read at that assembly
// (KitSlabConfigurationWeight) and the weight of an expansion at an assembly of the chosen windows
// (KitSlabExpansionWeight); the counts and the bounds are StubValueBounds at the parts
// (KitSlabValueBounds).
var KitSlabWeights = kitSlabWeightsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabWeights",
	Key:  "prop_5f8d2484a73ea29",
	Reading: "R is the deck's set of records, with terminals t (0 for none), bits β, heats θ, " +
		"exponents e, charges c(j, k), numeric sockets κ(j, p) at the ports p < 4 and tables g; n is " +
		"the number of terminals. X₀ are the descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, " +
		"u) are the window, the port map, the stubs and the rows of x, and P(T) are the parts of a " +
		"configuration T. «deck» states that the deck is ready for a round at the width w, the cap Z " +
		"and the area N: a knit of few records within the kit's bounds, whose configurations have at " +
		"most N records, with the table bounds CatalogRound asks for, and cut by the separator at " +
		"rate 36α into descriptors as CutDeckDescriptors concludes. «fulls» states the full records " +
		"of the deck: F holds pairs of a record and a number of the old kit, finitely many, each " +
		"over a record of R, with the label ℓ(q, p) below 2^((K + 1)·2w) at port p; the table g(r), " +
		"read at a word vanishing at the self-reversed ports of r, is the total weight ω(snd(q)) of " +
		"the full records over r that carry the word at the other ports. «catalog» states that Γ " +
		"catalogs alternatives for the descriptors, each Γ(x) a set of alternatives of x: the " +
		"alternative j < Γ(x).count has the window Γ(x).window(j), and its vertex u is the new " +
		"record ((x, j), u). φ(T) pairs the stubs (x, i), i < s(x), of the parts x of T, and " +
		"«labels» are the labellings of those stubs below 2^(wide·2w) that agree across φ(T). " +
		"«value» and «alternative» are the boundary values of the window of a part and of the window " +
		"of one of its alternatives at the labels of its stubs. The weight of a configuration is the " +
		"sum, over the configurations of full records above it («old above», and «new above» for the " +
		"new records, whose full records are «new full»), of the products of their weights.",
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
			"∀F:set(prod(A, num)). " +
			"∀ℓ:(prod(A, num) → num → num). " +
			"∀ω:(num → int). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"«deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P)",
			"«fulls»(K, w, R, κ, g, F, ℓ, ω)",
			"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
		},
		Conclusion: "∃φ:(set(A) → prod(C, num) → prod(C, num)). " +
			"    «weights»(K, w, n, R, t, β, κ, g, U, τ, s, b, ρ, P, F, ℓ, ω, ι, φ)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "expand", Text: "λG:set(C). λz:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = z(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "old above", Text: "λκ:(A → num → prod(num, num)). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λT:set(A). " +
				"    disk_lifts(F, fst, λj:prod(A, num). λp:num. socket_label(κ(fst(j), p), ℓ(j, p)), T)"},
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
			{Name: "stubs", Text: "λs:(C → num). λG:set(C). " +
				"    {v:prod(C, num) | fst(v) ∈ G ∧ snd(v) < s(fst(v))}"},
			{Name: "stub socket", Text: "λκ:(A → num → prod(num, num)). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λv:prod(C, num). " +
				"    κ(ρ(fst(v), fst(b(fst(v), snd(v)))), snd(b(fst(v), snd(v))))"},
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
			{Name: "weights", Text: "λK:num. " +
				"λw:num. " +
				"λn:num. " +
				"λR:set(A). " +
				"λt:(A → num). " +
				"λβ:(A → num). " +
				"λκ:(A → num → prod(num, num)). " +
				"λg:(A → (num → num) → int). " +
				"λU:(C → set(num)). " +
				"λτ:(C → prod(num, num) → prod(num, num)). " +
				"λs:(C → num). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λP:(set(A) → set(C)). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λω:(num → int). " +
				"λy:(num → num). " +
				"λφ:(set(A) → prod(C, num) → prod(C, num)). " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        finite(«labels»(K, w, s, P(T), φ(T))) ∧ " +
				"        card(«labels»(K, w, s, P(T), φ(T))) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))) ∧ " +
				"    (∀T:set(A). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"        Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} ω(snd(q))) = " +
				"        Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «value»(K, w, U, τ, s, b, ρ, g, ζ, x)) ∧ " +
				"    (∀T:set(A). ∀z:(C → num). " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ z ∈ «choices»(P(T)) ⇒ " +
				"        Σ_{S∈«new above»(«expand»(P(T), z))} (Π_{q∈S} «new table»(fst(q), snd(q))) = " +
				"        Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «alternative»(K, w, s, Γ, ζ, x, z(x))) ∧ " +
				"    (∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C. " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ " +
				"        ζ ∈ «labels»(K, w, s, P(T), φ(T)) ∧ " +
				"        x ∈ P(T) ⇒ " +
				"        |«value»(K, w, U, τ, s, b, ρ, g, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
				"        real_of_int(«value»(K, w, U, τ, s, b, ρ, g, ζ, x)) = " +
				"        Σ_{j<Γ(x).count} real_zpow(&2, Γ(x).exponent(j)) * " +
				"        real_of_int(«alternative»(K, w, s, Γ, ζ, x, j))) ∧ " +
				"    (∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C. ∀j:num. " +
				"        T ∈ disk_configurations(R, n, t, β, κ, y) ∧ " +
				"        ζ ∈ «labels»(K, w, s, P(T), φ(T)) ∧ " +
				"        x ∈ P(T) ∧ " +
				"        j < Γ(x).count ⇒ " +
				"        |«alternative»(K, w, s, Γ, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w)))"},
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
			F *Expr[Set[Prod[A, Nat]]],
			ℓ *Arrow2[Prod[A, Nat], Nat, Nat],
			ω *Arrow[Nat, Int],
			Γ Term,
			ι *Arrow[Nat, Nat],
			given Fact,
		) {
			ready := a.Conjuncts(
				given,
				"the slab has a terminal",
				"its terminals are at most the area",
				"the records of the deck are a knit on numeric sockets",
				"they are finitely many",
				"and few enough for the width",
				"a configuration of the deck has at most as many records as the area",
				"a record is within the bounds of the kit",
				"a table is bounded by the heat of its record",
				"a table vanishes at a label past the width of the hottest record",
				"the table of a cold record vanishes at a label past the patch width",
				"a table has few states",
				"the descriptors are finitely many",
				"the window of a descriptor is a small window of records with a stub unless it holds a terminal",
				"distinct descriptors have distinct rows",
				"a configuration is cut into descriptors in exactly one way, its parts",
				"the parts of a configuration are finitely many descriptors",
				"a sum over a configuration is the sum over its parts of the sums over their windows",
				"the parts hold at most n terminals",
				"36α times the stubs of the parts is at most the "+
					"total of any positive weights on the configuration",
				"the full records are finitely many",
				"a full record lies above a record of the deck",
				"its labels are below 2^((K + 1)·2w)",
				"a table is the total weight of the full records carrying the word",
				"Γ catalogs alternatives for the descriptors",
				"each Γ(x) is a set of alternatives of x")
			knit, finiteR, ranged, tableBounds := ready[2], ready[3], ready[6], ready[7]
			finiteX, windows, unique, parts := ready[11], ready[12], ready[14], ready[15]
			finiteF, labelled, tables := ready[19], ready[21], ready[22]
			cataloged, alternativesOf := ready[23], ready[24]
			listing := a.Have(
				"a window of a descriptor is a nonempty window of records listing records of the deck one-to-one",
				Statement{
					Binders: "∀x:C.",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "U(x) ≠ ∅ ∧ " +
						"disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
						"injective_on(U(x), ρ(x)) ∧ " +
						"image(ρ(x), U(x)) ⊆ R",
				},
				By(windows))
			windowed := a.Conjuncts(
				GroupPremises(listing, At(DescriptorWindowClauses, R, κ, X0, U, τ, s, b, ρ)),
				"a window is a nonempty connected window of its port map listing records of the deck one-to-one",
				"a dart of a window that is no stub is joined inside it to the reversed socket",
				"no socket of a window is the reverse of the socket of one of its stubs")
			descriptors, inside, unreversed := windowed[0], windowed[1], windowed[2]
			alternatives := a.Conjuncts(
				GroupPremises(
					alternativesOf,
					At(AlternativeClauses, K, M, α, w, t, β, g, θ, X0, U, τ, s, b, ρ, Γ)),
				"a descriptor has at most 2^(2·2w) alternatives",
				"the shift of an alternative is within the low and the high window",
				"the window of an alternative is finite, with at most 36 vertices for each of its descriptor's",
				"an alternative is the descriptor itself or a terminal-free disk patch",
				"the boundary value of a descriptor is the sum of the shifted values of its alternatives",
				"an alternative pays its volume within the allowance of its descriptor",
				"a vertex of the window of an alternative has heat at most K",
				"the tables of the window of an alternative are within the wide width",
				"the table of a new record is bounded at the width of its heat",
				"the table of a new record has few states")
			counts, newWindows, replaced, expands :=
				alternatives[0], alternatives[2], alternatives[3], alternatives[4]
			within, states := alternatives[7], alternatives[9]
			// The pairing of the stubs, chosen over the configurations.
			φ, pairing := a.ObtainAs[Fun2[Set[A], Prod[C, Nat], Prod[C, Nat]]](
				"the stubs of the parts of every configuration are paired with reversed sockets",
				"∃φ:(set(A) → prod(C, num) → prod(C, num)). ∀T:set(A). ∀v:prod(C, num). "+
					"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ v ∈ «stubs»(s, P(T)) ⇒ "+
					"    φ(T, v) ∈ «stubs»(s, P(T)) ∧ "+
					"    «stub socket»(κ, b, ρ, φ(T, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
				By(
					knit,
					descriptors,
					inside,
					unreversed,
					unique,
					parts,
					At(KitSlabPairing, R, n, t, β, κ, X0, U, τ, s, b, ρ, P, ι)))
			// The weights over the labellings that agree across the pairing.
			weight := a.Have(
				"the weight of a configuration is the sum of the products of the values of its parts",
				Statement{
					Binders:    "∀T:set(A).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, ι)"},
					Conclusion: "Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} ω(snd(q))) = " +
						"Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «value»(K, w, U, τ, s, b, ρ, g, ζ, x)",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					config := p.Assume()
					p.Show(
						"read at an assembly of the configuration from the windows of its parts",
						By(
							knit,
							descriptors,
							inside,
							unreversed,
							unique,
							parts,
							finiteF,
							labelled,
							tables,
							pairing,
							config,
							At(KitSlabConfigurationWeight, K, w, n, R, t, β, κ, g, X0, U, τ, s, b, ρ, P, F, ℓ, ω, ι, φ, T)))
				}))
			expansion := a.Have(
				"the weight of an expansion is the sum of the products of the values of the chosen alternatives",
				Statement{
					Binders:    "∀T:set(A). ∀z:(C → num).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, ι)", "z ∈ «choices»(P(T))"},
					Conclusion: "Σ_{S∈«new above»(«expand»(P(T), z))} (Π_{q∈S} «new table»(fst(q), snd(q))) = " +
						"Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «alternative»(K, w, s, Γ, ζ, x, z(x))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					z := p.FixAs[Fun[C, Nat]]("z")
					chosen := p.Assume()
					p.Show(
						"read at an assembly of the expansion from the chosen windows",
						By(
							knit,
							finiteR,
							finiteX,
							windows,
							unique,
							cataloged,
							replaced,
							within,
							states,
							pairing,
							chosen,
							At(KitSlabExpansionWeight, K, w, n, R, t, β, κ, X0, U, τ, s, b, ρ, P, Γ, ι, φ, T, z)))
				}))
			// The bounds on the labellings and on the values.
			heat := a.Have(
				"a record of the deck is at most as hot as K",
				"∀j:A. j ∈ R ⇒ θ(j) ≤ K",
				By(ranged))
			small := a.Have(
				"a window is finite, has at most K vertices and lists records of the deck",
				"∀x:C. x ∈ X₀ ⇒ finite(U(x)) ∧ card(U(x)) ≤ K ∧ image(ρ(x), U(x)) ⊆ R",
				By(windows, descriptors))
			sizes := a.Have(
				"the parts of a configuration are finitely many descriptors",
				"∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ finite(P(T)) ∧ P(T) ⊆ X₀",
				By(parts))
			bounds := a.Conjuncts(
				GroupPremises(
					heat,
					tableBounds,
					small,
					sizes,
					counts,
					newWindows,
					within,
					expands,
					At(KitSlabValueBounds, K, w, n, R, t, β, θ, κ, g, X0, U, τ, s, b, ρ, P, Γ, ι, φ)),
				"the labellings of the stubs of a configuration are few",
				"the value of a part is bounded and expands in the values of its alternatives",
				"the value of an alternative is bounded")
			labellings, values, alternativeValues := bounds[0], bounds[1], bounds[2]
			a.Take(φ)
			a.Show(
				"the five weight clauses at the pairing φ",
				By(labellings, weight, expansion, values, alternativeValues))
		}),
})}
