package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabDeckTiles — a deck of tiles with the properties ResetRound concludes is the reset of the
// kit: let a kit have a terminal and at most N of them, records that weigh at most 2^((θ + 1)·w)
// and at most N records in a configuration at a bit input, as a kit that is well at a width w,
// a cap Z and an area N has; and let tiles with their full records over the kit be a knit
// within the kit's bounds, few enough for the width, cut by the separator at the rate 36α, a
// bound N on a balanced set with one root, few states per tile, bounded codes, and full records
// whose configurations the second projection carries one-to-one onto those of the kit wherever
// these have at most N records. Then the tiles, their sockets coded by numbers, are a deck with
// tables, full records and descriptors over which the kit lies, as KitSlabDeck states.
// The sockets are coded by SocketPairCodes, which keeps the knit and the balanced sets
// (KnitRecode, ConfigurationsRecode); the table of a tile is the one DeckTableBounds sums from the
// full records above it, each with the weight of its record of the kit; CutDeckDescriptors cuts
// the configurations into descriptors; and at a bit input, where the full records refine the
// kit, KitSlabDeckOlds sends its configurations to those of tiles.
var KitSlabDeckTiles = kitSlabDeckTilesThm{family.Add(registry.ProofEntry{
	Name: "KitSlabDeckTiles",
	Key:  "prop_bbbb706822be13e8",
	Reading: "X is the kit. R₄ holds the tiles, with terminals t₄, bits β₄, heats θ₄, " +
		"exponents e₄, charges c₄ and sockets σ₄; name and part are the separator's names and " +
		"parts of the tiles, and peer reads the part off the first key of a socket. F₄ holds the " +
		"full records, pairs of a tile and a record of the kit; a full record carries the label " +
		"ℓ₄(q, p) at the port p, its socket the socket of its tile beside the label, and " +
		"«upper»(y) are the configurations of full records at the input y. The hypotheses are " +
		"what ResetRound concludes, read at the kit. «reset» is the conclusion of KitSlabDeck: a " +
		"deck ready for a round, with its full records, over which the kit lies at every bit input.",
	Build: family.Theorem(Statement{
		Binders: "∀K α w Z N d n:num. " +
			"∀X:disk_slab_kit. " +
			"∀R₄:set(A). " +
			"∀t₄ β₄ θ₄:(A → num). " +
			"∀e₄:(A → int). " +
			"∀c₄:(A → num → int). " +
			"∀σ₄:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀F₄:set(prod(A, num)). " +
			"∀ℓ₄:(prod(A, num) → num → num).",
		Hypotheses: []string{
			"0 < n",
			"n ≤ N",
			"∀j:num. j < X.size ⇒ |X.weight(j)| ≤ &(2 ^ ((X.heat(j) + 1) * w))",
			"∀y:(num → num). ∀S:set(num). " +
				"    (∀i:num. i < n ⇒ y(i) < 2) ∧ S ∈ «kit configurations»(n, X, y) ⇒ card(S) ≤ N",
			"finite(R₄)",
			"disk_knit(R₄, n, t₄, σ₄)",
			"finite(F₄)",
			"∀q:prod(A, num). " +
				"    q ∈ F₄ ⇒ " +
				"    fst(q) ∈ R₄ ∧ " +
				"    snd(q) < X.size ∧ " +
				"    θ₄(fst(q)) = X.heat(snd(q)) ∧ " +
				"    e₄(fst(q)) = X.exponent(snd(q)) ∧ " +
				"    (∀k:num. k < d ⇒ c₄(fst(q), k) = X.charge(snd(q), k))",
			"∀x:A. " +
				"    x ∈ R₄ ⇒ t₄(x) ≤ n ∧ β₄(x) < 2 ∧ θ₄(x) ≤ K ∧ |e₄(x)| ≤ &Z ∧ (∀k:num. k < d ⇒ |c₄(x, k)| ≤ &Z)",
			"disk_cut(R₄, t₄, σ₄, N, 36 * α, K, name, part)",
			"∀S:set(A). " +
				"    S ⊆ R₄ ∧ disk_balanced(S, σ₄, λx:A. 1) ∧ card({x:A | x ∈ S ∧ t₄(x) = 1}) = 1 ⇒ " +
				"    injective_on(S, name) ∧ (∀x:A. x ∈ S ⇒ name(x) < N) ∧ card(S) ≤ N",
			"(card(R₄) + 2) ^ K ≤ 2 ^ w",
			"∀x:A. card({j:num | (x, j) ∈ F₄}) ≤ 2 ^ ((θ₄(x) + 1) * w)",
			"∀q:prod(A, num). ∀p:num. q ∈ F₄ ∧ p < 4 ⇒ ℓ₄(q, p) < 2 ^ ((K + 1) * (2 * w))",
			"∀q:prod(A, num). ∀p:num. q ∈ F₄ ∧ p < 4 ∧ θ₄(fst(q)) = 0 ⇒ ℓ₄(q, p) < 2 ^ (2 * w)",
			"∀y:(num → num). " +
				"    (∀T:set(num). T ∈ «kit configurations»(n, X, y) ⇒ card(T) ≤ N) ⇒ " +
				"    (∀S:set(prod(A, num)). S ∈ «upper»(y) ⇒ injective_on(S, snd)) ∧ " +
				"    bijective_on(«upper»(y), «kit configurations»(n, X, y), λS:set(prod(A, num)). image(snd, S))",
			"∀j:A. ∀p:num. j ∈ R₄ ∧ p < 4 ⇒ peer(fst(σ₄(j, p))) = part(j)",
		},
		Conclusion: "«reset»(K, α, w, Z, N, d, n, X)",
		Abbrev: Abbrev{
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
			{Name: "reset", Text: "λK α w Z N d n:num. " +
				"λX:disk_slab_kit. " +
				"∃R:set(A). " +
				"∃t β θ:(A → num). " +
				"∃e:(A → int). " +
				"∃c:(A → num → int). " +
				"∃κ:(A → num → prod(num, num)). " +
				"∃g:(A → (num → num) → int). " +
				"∃F:set(prod(A, num)). " +
				"∃ℓ:(prod(A, num) → num → num). " +
				"∃X₀:set(set(A)). " +
				"∃U:(set(A) → set(num)). " +
				"∃τ:(set(A) → prod(num, num) → prod(num, num)). " +
				"∃s:(set(A) → num). " +
				"∃b:(set(A) → num → prod(num, num)). " +
				"∃ρ:(set(A) → num → A). " +
				"∃P:(set(A) → set(set(A))). " +
				"    «deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P) ∧ " +
				"    «fulls»(K, w, R, κ, g, F, ℓ, X.weight) ∧ " +
				"    (∀y:(num → num). " +
				"        (∀k:num. k < n ⇒ y(k) < 2) ⇒ " +
				"        ∃Φ:(set(num) → set(A)). " +
				"            disk_lies_over(d, " +
				"                disk_configurations(R, n, t, β, κ, y), " +
				"                e, " +
				"                c, " +
				"                λT:set(A). Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} X.weight(snd(q))), " +
				"                Φ, " +
				"                «kit configurations»(n, X, y), " +
				"                X.exponent, " +
				"                X.charge, " +
				"                X.weight) ∧ " +
				"            (∀S:set(num). " +
				"                S ∈ «kit configurations»(n, X, y) ⇒ " +
				"                Σ_{q∈Φ(S)} «q»(α, K) ^ θ(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j)))"},
			{Name: "upper", Text: "λy:(num → num). " +
				"    disk_configurations(F₄, " +
				"        n, " +
				"        λq:prod(A, num). t₄(fst(q)), " +
				"        λq:prod(A, num). β₄(fst(q)), " +
				"        λq:prod(A, num). λp:num. socket_label(σ₄(fst(q), p), ℓ₄(q, p)), " +
				"        y)"},
			{Name: "sockets", Text: "λX:set(A). " +
				"    {σ₄(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(σ₄(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λc:(prod(B, B) → num). λj:A. λp:num. (c(σ₄(j, p)), c(pair_swap(σ₄(j, p))))"},
			{Name: "table", Text: "λκ:(A → num → prod(num, num)). λr:A. λy:(num → num). " +
				"    COND(∀p:num. p < 4 ∧ κ(r, p) = pair_swap(κ(r, p)) ⇒ y(p) = 0, " +
				"        Σ_{j∈{j:prod(A, num) | j ∈ F₄ ∧ fst(j) = r ∧ (∀p:num. p < 4 ∧ ¬(κ(r, p) = pair_swap(κ(r, p))) ⇒ ℓ₄(j, p) = y(p))}} X.weight(snd(j)), " +
				"        0)"},
		},
	},
		func(
			a *Argument,
			K, α, w, Z, N, d, n *Expr[Nat],
			X Term,
			R4 *Expr[Set[A]],
			t4, β4, θ4 *Expr[Fun[A, Nat]],
			e4 *Expr[Fun[A, Int]],
			c4 *Expr[Fun2[A, Nat, Int]],
			σ4 *Expr[Fun2[A, Nat, Prod[B, B]]],
			name, part *Expr[Fun[A, Nat]],
			peer *Expr[Fun[B, Nat]],
			F4 *Expr[Set[Prod[A, Nat]]],
			ℓ4 *Expr[Fun2[Prod[A, Nat], Nat, Nat]],
			positive, within, kitWeights, kitSized,
			finiteR, knit, finiteF, profiled, bounded, cut, rooted, few, states, labelled, cold,
			refinement, own Fact,
		) {
			// The sockets of the tiles coded by numbers: still a knit, with the same balanced sets.
			ν, coding := a.ObtainAs[Fun[Prod[B, B], Nat]](
				"code the sockets of the tiles and their reverses one-to-one by numbers (SocketPairCodes)",
				"∃ν:(prod(B, B) → num). injective_on(«sockets»(R₄), ν)",
				By(finiteR, set_order.SubsetRefl.At(R4), At(knit_reset.SocketPairCodes, R4, R4, σ4)))
			coded := a.Term("«coded»(ν)")
			knitted := a.Have(
				"the tiles on the coded sockets are still a knit (KnitRecode)",
				"disk_knit(R₄, n, t₄, «coded»(ν))",
				By(knit, coding, At(knit_recode.KnitRecode, R4, n, t4, σ4, ν)))
			sized := a.Have(
				"a configuration of tiles on the coded sockets has at most N tiles",
				"∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y) ⇒ card(T) ≤ N",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					T := b.FixAs[Set[A]]("T")
					is := b.Conjuncts(
						b.Assume(),
						"T is a set of tiles",
						"its coded sockets balance",
						"it holds one root",
						"and its terminals read y")
					ofTiles, codedBalance, oneRoot := is[0], is[1], is[2]
					balanced := b.Have(
						"so its sockets balance (ConfigurationsRecode)",
						"disk_balanced(T, σ₄, λx:A. 1)",
						By(ofTiles, codedBalance, coding, At(knit_recode.ConfigurationsRecode, R4, T, σ4, ν)))
					b.Show(
						"and a balanced set of tiles with one root has at most N tiles",
						By(ofTiles, balanced, oneRoot, rooted.At(T)))
				}))

			// The tables: the total weight of the full records above a tile, as DeckTableBounds reads them.
			fibres := a.Have(
				"a tile has at most 2^((θ + 1)·w) full records above it, as many as its states (PairFibreCard)",
				"∀r:A. r ∈ R₄ ⇒ card({j:prod(A, num) | j ∈ F₄ ∧ fst(j) = r}) ≤ 2 ^ ((θ₄(r) + 1) * w)",
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					b.Assume()
					b.Show(
						"the full records above r are as many as the records paired with it",
						ByArith(finiteF, states.At(r), At(cardinality.PairFibreCard, F4, r)))
				}))
			heavy := a.Have(
				"a full record weighs at most 2^((θ + 1)·w) at the heat of its tile, which is that of its record",
				"∀j:prod(A, num). j ∈ F₄ ⇒ |X.weight(snd(j))| ≤ 2 ^ ((θ₄(fst(j)) + 1) * w)",
				Derive(func(b *Argument) {
					j := b.FixAs[Prod[A, Nat]]("j")
					member := b.Assume()
					under := b.Have(
						"its record is a record of the kit, with the heat of its tile",
						"snd(j) < X.size ∧ θ₄(fst(j)) = X.heat(snd(j))",
						By(member, profiled.At(j)))
					weight := b.Have(
						"which weighs at most 2^((heat + 1)·w)",
						"|X.weight(snd(j))| ≤ &(2 ^ ((X.heat(snd(j)) + 1) * w))",
						By(under, kitWeights.At(b.TermAs[Nat]("snd(j)"))))
					b.Show(
						"at equal heats the two bounds are one",
						ByArith(under, weight))
				}))
			g, table := a.ObtainAs[Fun2[A, Fun[Nat, Nat], Int]](
				"let g(r) total the weights of the full records above r that carry "+
					"the word, and be 0 unless the word vanishes at the self-reversed ports",
				"∃g:(A → (num → num) → int). ∀r:A. ∀y:(num → num). g(r, y) = «table»(«coded»(ν), r, y)",
				Derive(func(b *Argument) {
					b.Take(b.Term("«table»(«coded»(ν))"))
					b.Show(
						"the table so defined",
						Basic())
				}))
			tables := a.Conjuncts(
				GroupPremises(
					finiteF,
					fibres,
					heavy,
					labelled,
					cold,
					table,
					At(
						kit_deck.DeckTableBounds,
						K, w, coded, R4, θ4, F4, a.TermAs[Fun[Prod[A, Nat], A]]("fst"), ℓ4,
						a.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). X.weight(snd(q))"), g)),
				"a table is the total weight of the full records above its tile",
				"a table is bounded by the heat of its tile",
				"a table vanishes at a label past the width of the hottest tile",
				"the table of a cold tile vanishes at a label past the patch width",
				"a table has few states")
			tableTotals, tableBounds, tableEnds, coldEnds, tableStates :=
				tables[0], tables[1], tables[2], tables[3], tables[4]

			// The descriptors: the parts the separator cuts the configurations into.
			separated := a.Have(
				"the separator cuts the configurations of tiles into descriptors (CutDeckDescriptors)",
				"∃X₀:set(set(A)). "+
					"∃U:(set(A) → set(num)). "+
					"∃τ:(set(A) → prod(num, num) → prod(num, num)). "+
					"∃s:(set(A) → num). "+
					"∃b:(set(A) → num → prod(num, num)). "+
					"∃ρ:(set(A) → num → A). "+
					"∃P:(set(A) → set(set(A))). "+
					"    finite(X₀) ∧ "+
					"    (∀x:set(A). "+
					"        x ∈ X₀ ⇒ "+
					"        U(x) ≠ ∅ ∧ "+
					"        card(U(x)) ≤ K ∧ "+
					"        disk_window(U(x), τ(x), s(x), b(x), ρ(x), «coded»(ν)) ∧ "+
					"        injective_on(U(x), ρ(x)) ∧ "+
					"        image(ρ(x), U(x)) ⊆ R₄ ∧ "+
					"        ((∀u:num. u ∈ U(x) ⇒ t₄(ρ(x, u)) = 0) ⇒ 0 < s(x))) ∧ "+
					"    injective_on(X₀, λx:set(A). image(ρ(x), U(x))) ∧ "+
					"    (∀y:(num → num). ∀T:set(A). "+
					"        T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y) ⇒ "+
					"        (∀G:set(set(A)). "+
					"            G ⊆ X₀ ∧ "+
					"            (∀x z:set(A). "+
					"                x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ "+
					"            ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ "+
					"            G = P(T)) ∧ "+
					"        finite(P(T)) ∧ "+
					"        P(T) ⊆ X₀ ∧ "+
					"        (∀h:(A → num). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u))) ∧ "+
					"        (∀h:(A → int). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u))) ∧ "+
					"        Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t₄(ρ(x, u)) ≠ 0}) ≤ n ∧ "+
					"        (∀μ:(A → num). (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ 36 * α * Σ_{x∈P(T)} s(x) ≤ Σ_{j∈T} μ(j)))",
				By(
					finiteR,
					knit,
					own,
					cut,
					coding,
					At(
						kit_deck.CutDeckDescriptors,
						R4,
						n,
						t4,
						β4,
						σ4,
						name,
						part,
						peer,
						ν,
						N,
						a.TermAs[Nat]("36 * α"),
						K)))
			X0, U, τ, s, b, described := a.Unpack5(separated, "X₀", "U", "τ", "s", "b")
			ρ, P, rowed := a.Unpack2(described, "ρ", "P")
			cutInto := a.Conjuncts(
				rowed,
				"the descriptors are finitely many",
				"the window of a descriptor is a small window of tiles with a stub unless it holds a terminal",
				"distinct descriptors have distinct rows",
				"a configuration of tiles is cut into parts as the separator reads it")
			finiteX, windows, distinct, configured := cutInto[0], cutInto[1], cutInto[2], cutInto[3]
			unique := a.Have(
				"a configuration of tiles is cut into descriptors in exactly one way, its parts",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y)",
					},
					Conclusion: "∀G:set(set(A)). " +
						"    G ⊆ X₀ ∧ " +
						"    (∀x z:set(A). x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
						"    ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ " +
						"    G = P(T)",
				},
				By(configured))
			parts := a.Have(
				"the parts of a configuration are finitely many descriptors",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y)",
					},
					Conclusion: "T ⊆ R₄ ∧ finite(P(T)) ∧ P(T) ⊆ X₀",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[Fun[Nat, Nat]]("y")
					T := c.FixAs[Set[A]]("T")
					member := c.Assume()
					inside := c.Have(
						"a configuration is a set of tiles",
						"T ⊆ R₄",
						BySets(member))
					c.Show(
						"and its parts are as the separator cuts it",
						By(member, inside, configured.At(y, T)))
				}))
			partSums := a.Have(
				"a sum over a configuration is the sum over its parts of the sums over their windows",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y)",
					},
					Conclusion: "(∀h:(A → num). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u))) ∧ " +
						"(∀h:(A → int). Σ_{j∈T} h(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} h(ρ(x, u)))",
				},
				By(configured))
			fewTerminals := a.Have(
				"the parts hold at most n terminals",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(A).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y)",
					},
					Conclusion: "Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t₄(ρ(x, u)) ≠ 0}) ≤ n",
				},
				By(configured))
			fewStubs := a.Have(
				"36α times the stubs of the parts is at most the "+
					"total of any positive weights on the configuration",
				Statement{
					Binders: "∀y:(num → num). ∀T:set(A). ∀μ:(A → num).",
					Hypotheses: []string{
						"T ∈ disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y)",
						"∀j:A. j ∈ T ⇒ 0 < μ(j)",
					},
					Conclusion: "36 * α * (Σ_{x∈P(T)} s(x)) ≤ Σ_{j∈T} μ(j)",
				},
				By(configured))

			// The kit over the deck: at a bit input its configurations are small, so the full records
			// refine it there.
			agreeing := a.Have(
				"a full record lies over a tile with the heat, the exponent and the charges below d of its record",
				Statement{
					Binders:    "∀q:prod(A, num).",
					Hypotheses: []string{"q ∈ F₄"},
					Conclusion: "fst(q) ∈ R₄ ∧ " +
						"θ₄(fst(q)) = X.heat(snd(q)) ∧ " +
						"e₄(fst(q)) = X.exponent(snd(q)) ∧ " +
						"(∀k:num. k < d ⇒ c₄(fst(q), k) = X.charge(snd(q), k))",
				},
				By(profiled))
			lies := a.Have(
				"at every bit input the kit lies over the configurations of tiles (KitSlabDeckOlds)",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"∀k:num. k < n ⇒ y(k) < 2"},
					Conclusion: "∃Φ:(set(num) → set(A)). " +
						"    disk_lies_over(d, " +
						"        disk_configurations(R₄, n, t₄, β₄, «coded»(ν), y), " +
						"        e₄, " +
						"        c₄, " +
						"        λT:set(A). Σ_{S∈«old above»(«coded»(ν), F₄, ℓ₄, T)} (Π_{q∈S} X.weight(snd(q))), " +
						"        Φ, " +
						"        «kit configurations»(n, X, y), " +
						"        X.exponent, " +
						"        X.charge, " +
						"        X.weight) ∧ " +
						"    (∀S:set(num). " +
						"        S ∈ «kit configurations»(n, X, y) ⇒ " +
						"        Σ_{q∈Φ(S)} «q»(α, K) ^ θ₄(q) ≤ Σ_{j∈S} «q»(α, K) ^ X.heat(j))",
				},
				Derive(func(c *Argument) {
					y := c.FixAs[Fun[Nat, Nat]]("y")
					bits := c.Assume()
					small := c.Have(
						"at a bit input a configuration of the kit has at most N records",
						"∀T:set(num). T ∈ «kit configurations»(n, X, y) ⇒ card(T) ≤ N",
						By(bits, kitSized.At(y)))
					refined := c.Conjuncts(
						GroupPremises(small, refinement.At(y)),
						"the second projection is one-to-one on a configuration of full records",
						"and carries them one-to-one onto the configurations of the kit")
					thin, onto := refined[0], refined[1]
					listed := c.Have(
						"it tells the configurations of full records apart and reaches every configuration of the kit",
						"injective_on(«upper»(y), λS:set(prod(A, num)). image(snd, S)) ∧ "+
							"image(λS:set(prod(A, num)). image(snd, S), «upper»(y)) = «kit configurations»(n, X, y)",
						By(onto, functions.BijectiveOnDef))
					c.Show(
						"so the kit lies over the tiles of the full records there",
						By(
							GroupPremises(
								knit,
								coding,
								finiteF,
								agreeing,
								thin,
								listed,
								At(KitSlabDeckOlds, α, K, d, n, X, R4, t4, β4, θ4, e4, c4, σ4, ν, F4, ℓ4, y))))
				}))

			a.Take(R4)
			a.Take(t4)
			a.Take(β4)
			a.Take(θ4)
			a.Take(e4)
			a.Take(c4)
			a.Take(coded)
			a.Take(g)
			a.Take(F4)
			a.Take(ℓ4)
			a.Take(X0)
			a.Take(U)
			a.Take(τ)
			a.Take(s)
			a.Take(b)
			a.Take(ρ)
			a.Take(P)
			a.Show(
				"the tiles, with their charges, coded sockets, tables, "+
					"full records and descriptors, are the reset deck",
				SplitConjAll(
					Case(
						"the slab has a terminal",
						By(positive)),
					Case(
						"its terminals are at most the area",
						By(within)),
					Case(
						"the tiles are a knit on numeric sockets",
						By(knitted)),
					Case(
						"the tiles are finitely many",
						By(finiteR)),
					Case(
						"the tiles are few enough for the width",
						By(few)),
					Case(
						"a configuration of tiles has at most N tiles",
						By(sized)),
					Case(
						"a tile is within the bounds of the kit",
						By(bounded)),
					Case(
						"a table is bounded by the heat of its tile",
						By(tableBounds)),
					Case(
						"a table vanishes at a label past the width of the hottest tile",
						By(tableEnds)),
					Case(
						"the table of a cold tile vanishes at a label past the patch width",
						By(coldEnds)),
					Case(
						"a table has few states",
						By(tableStates)),
					Case(
						"the descriptors are finitely many",
						By(finiteX)),
					Case(
						"the window of a descriptor is a small window of tiles with a stub unless it holds a terminal",
						By(windows)),
					Case(
						"distinct descriptors have distinct rows",
						By(distinct)),
					Case(
						"a configuration of tiles is cut into descriptors in exactly one way, its parts",
						By(unique)),
					Case(
						"the parts of a configuration are finitely many descriptors",
						By(parts)),
					Case(
						"a sum over a configuration is the sum over its parts of the sums over their windows",
						By(partSums)),
					Case(
						"the parts hold at most n terminals",
						By(fewTerminals)),
					Case(
						"36α times the stubs of the parts is at most the "+
							"total of any positive weights on the configuration",
						By(fewStubs)),
					Case(
						"the full records are finitely many",
						By(finiteF)),
					Case(
						"a full record lies over a tile",
						By(profiled)),
					Case(
						"the labels of a full record are below the width of the hottest tile",
						By(labelled)),
					Case(
						"a table is the total weight of the full records above its tile",
						By(tableTotals)),
					Case(
						"at every bit input the kit lies over the configurations of tiles",
						By(lies))))
		}),
})}
