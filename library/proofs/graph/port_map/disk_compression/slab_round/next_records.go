package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/next_kit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// slabNewFull is the type of a full record of the new deck: a new record with a state of its table.
type slabNewFull = Prod[knit_catalog.CatalogRecord, Fun[Nat, Nat]]

// NextFullRecords — the full records of a catalog are well for the next round: over a deck ready
// for a round at a width w, a cap Z and an area N, with the alternatives Γ of its descriptors and
// with exponents and charges that are 0 or the exponent of the descriptor with the shift of the
// alternative and ClipGate's tariff, the new records form a knit, and the new records paired
// with a state of their table that vanishes at their self-reversed ports lie over them, form a
// knit on the sockets each beside its state, are finitely many and at most 2^((h + 1)·16384w) of
// heat at most h, within the bounds of a kit at the cap (K + 2)·Z, in configurations of at most
// 36·N records. The vanishing states of a new record are among the states the catalog counts, so
// the pairs lie over the new records with at most 2^(4·1000(heat + 1)·2w) over each
// (FullRecordFibres); NextWell at these full records gives the knit, the bounds, the count and the
// size, the tariff read at k < d, d, d + 1, d + 2 and d + 3 (KitSlabPartsTariffValues) being what
// it asks of the charges; and CatalogSound makes the new records a knit.
var NextFullRecords = nextFullRecordsThm{family.Add(registry.ProofEntry{
	Name: "NextFullRecords",
	Key:  "prop_eb403e823b8bd475",
	Reading: "R is the deck's set of records and X₀ its descriptors, as in KitSlabParts' «deck»; " +
		"Γ catalogs their alternatives («catalog»), the vertex u of the window of the alternative j " +
		"of x being the new record ((x, j), u). e₁ and c₁ are the exponent and the charges of a new " +
		"record, each 0 or the exponent of its descriptor with its shift and the tariff «tariff» of " +
		"its alternative. «full» are the full records over the new records, a new record with a " +
		"state of its table vanishing at its self-reversed ports, «socket» their sockets, each " +
		"socket of the new record beside the state, and «next»(y) their configurations at the input y.",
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
			"∀c₁:(prod(prod(C, num), num) → num → int).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"36 * K ≤ w",
			"«buffer»(α, K, M, w) ≤ Z",
			"«deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P)",
			"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
			"∀r:prod(prod(C, num), num). e₁(r) = &0 ∨ e₁(r) = «exponent»(fst(fst(r))) + «new shift»(r)",
			"∀r:prod(prod(C, num), num). ∀k:num. " +
				"    c₁(r, k) = &0 ∨ " +
				"    c₁(r, k) = «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, fst(fst(r)), snd(fst(r)), k)",
		},
		Conclusion: "image(fst, «full») ⊆ disk_catalog_records(X₀, Γ) ∧ " +
			"disk_knit(disk_catalog_records(X₀, Γ), n, «new terminal», «new socket») ∧ " +
			"disk_knit(«full», " +
			"    n, " +
			"    λq:prod(prod(prod(C, num), num), num → num). «new terminal»(fst(q)), " +
			"    «socket») ∧ " +
			"finite(«full») ∧ " +
			"(∀q:prod(prod(prod(C, num), num), num → num). " +
			"    q ∈ «full» ⇒ " +
			"    «new terminal»(fst(q)) ≤ n ∧ " +
			"    («new terminal»(fst(q)) ≠ 0 ⇒ «new bit»(fst(q)) < 2) ∧ " +
			"    «new heat»(fst(q)) ≤ K ∧ " +
			"    |e₁(fst(q))| ≤ &((K + 2) * Z) ∧ " +
			"    (∀k:num. k < d + 4 ⇒ |c₁(fst(q), k)| ≤ &((K + 2) * Z))) ∧ " +
			"(∀i:num. " +
			"    card({q:prod(prod(prod(C, num), num), num → num) | q ∈ «full» ∧ «new heat»(fst(q)) ≤ i}) ≤ " +
			"    2 ^ ((i + 1) * (16384 * w))) ∧ " +
			"(∀y:(num → num). ∀S:set(prod(prod(prod(C, num), num), num → num)). " +
			"    S ∈ «next»(y) ⇒ card(S) ≤ 36 * N)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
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
			{Name: "new shift", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).exponent(snd(fst(r)))"},
			{Name: "exponent", Text: "λx:C. Σ_{u∈U(x)} e(ρ(x, u))"},
			{Name: "cost", Text: "λx:C. λk:num. Σ_{u∈U(x)} c(ρ(x, u), k)"},
			{Name: "volume", Text: "λx:C. Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))"},
			{Name: "vanishing", Text: "λr:prod(prod(C, num), num). " +
				"    {y:num → num | " +
				"        y ∈ «states»(«new table»(r)) ∧ " +
				"        (∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0)}"},
			{Name: "full", Text: "{q:prod(prod(prod(C, num), num), num → num) | " +
				"    fst(q) ∈ disk_catalog_records(X₀, Γ) ∧ snd(q) ∈ «vanishing»(fst(q))}"},
			{Name: "socket", Text: "λq:prod(prod(prod(C, num), num), num → num). λp:num. " +
				"    socket_label(«new socket»(fst(q), p), snd(q)(p))"},
			{Name: "next", Text: "λy:(num → num). " +
				"    disk_configurations(«full», " +
				"        n, " +
				"        λq:prod(prod(prod(C, num), num), num → num). «new terminal»(fst(q)), " +
				"        λq:prod(prod(prod(C, num), num), num → num). «new bit»(fst(q)), " +
				"        «socket», " +
				"        y)"},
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
			τ *Arrow2[C, knit_catalog.CatalogDart, knit_catalog.CatalogDart],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, knit_catalog.CatalogDart],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			Γ Term,
			e1 *Arrow[knit_catalog.CatalogRecord, Int],
			c1 *Arrow2[knit_catalog.CatalogRecord, Nat, Int],
			positiveK, large, basic, buffered, ready, catalog, exponentOr, chargeOr Fact,
		) {
			deck, _ := deckClausesOf(a, ready)
			cataloged := a.Conjuncts(
				catalog,
				"Γ catalogs alternatives for the descriptors",
				"each Γ(x) is a set of alternatives of x")
			alternatives := alternativeClausesOf(
				a,
				GroupPremises(
					cataloged[1],
					At(slab_weights.AlternativeClauses, K, M, α, w, t, β, g, θ, X0, U, τ, s, b, ρ, Γ)))
			records := a.TermAs[Set[knit_catalog.CatalogRecord]]("disk_catalog_records(X₀, Γ)")
			full := a.TermAs[Set[slabNewFull]]("«full»")
			first := a.TermAs[Fun[slabNewFull, knit_catalog.CatalogRecord]]("fst")
			labels := a.TermAs[Fun2[slabNewFull, Nat, Nat]]("snd")
			fewVanishing := a.Have(
				"a new record has at most 2^(4·1000(heat + 1)·2w) vanishing states",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "finite(«vanishing»(r)) ∧ " +
						"card(«vanishing»(r)) ≤ 2 ^ (4 * (1000 * («new heat»(r) + 1) * (2 * w)))",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					isRecord := p.Assume()
					among := p.Have(
						"the vanishing states of r are states of its table",
						"«vanishing»(r) ⊆ «states»(«new table»(r))",
						BySets())
					p.Show(
						"and the catalog counts those",
						By(
							among,
							isRecord,
							alternatives.states.At(r),
							cardinality.BoundedCountOfSubset.At(
								p.TermAs[Set[Fun[Nat, Nat]]]("«vanishing»(r)"),
								p.TermAs[Set[Fun[Nat, Nat]]]("«states»(«new table»(r))"),
								p.TermAs[Nat]("2 ^ (4 * (1000 * («new heat»(r) + 1) * (2 * w)))"))))
				}))
			fibred := a.Conjuncts(
				GroupPremises(
					fewVanishing,
					At(
						next_kit.FullRecordFibres,
						records,
						a.TermAs[Fun[knit_catalog.CatalogRecord, Set[Fun[Nat, Nat]]]](
							"λr:prod(prod(C, num), num). «vanishing»(r)"),
						a.TermAs[Fun[knit_catalog.CatalogRecord, Nat]](
							"λr:prod(prod(C, num), num). 2 ^ (4 * (1000 * («new heat»(r) + 1) * (2 * w)))"))),
				"the full records lie over the new records",
				"and over a new record there are at most 2^(4·1000(heat + 1)·2w) of them")
			over, fewAbove := fibred[0], fibred[1]
			bitAtTerminals := a.Have(
				"a record of the deck is within the bounds of the kit, its bit below 2 at a terminal in particular",
				Statement{
					Binders:    "∀j:A.",
					Hypotheses: []string{"j ∈ R"},
					Conclusion: "t(j) ≤ n ∧ " +
						"(t(j) ≠ 0 ⇒ β(j) < 2) ∧ " +
						"θ(j) ≤ K ∧ " +
						"|e(j)| ≤ &Z ∧ " +
						"(∀k:num. k < d ⇒ |c(j, k)| ≤ &Z)",
				},
				By(deck.ranged))
			windows := a.Have(
				"a window of a descriptor is a small nonempty window "+
					"of records listing records of the deck one-to-one",
				Statement{
					Binders: "∀x:C.",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "U(x) ≠ ∅ ∧ " +
						"card(U(x)) ≤ K ∧ " +
						"disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
						"injective_on(U(x), ρ(x)) ∧ " +
						"image(ρ(x), U(x)) ⊆ R",
				},
				By(deck.windows))
			decomposed := a.Have(
				"a configuration of the deck is cut into descriptors in exactly one way, its parts",
				Statement{
					Binders:    "∀y:(num → num). ∀T:set(A).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, y)"},
					Conclusion: "∃G₀:set(C). ∀G:set(C). " +
						"    G ⊆ X₀ ∧ " +
						"    (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
						"    ⋃image(λx:C. image(ρ(x), U(x)), G) = T ⇔ " +
						"    G = G₀",
				},
				Derive(func(p *Argument) {
					y := p.FixAs[Fun[Nat, Nat]]("y")
					T := p.FixAs[Set[A]]("T")
					configured := p.Assume()
					p.Take(p.TermAs[Set[C]]("P(T)"))
					p.Show(
						"the parts of T",
						By(configured, deck.unique.At(y, T)))
				}))
			grown := a.Have(
				"the window of an alternative has at most 36 vertices for each vertex of its descriptor",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ card(Γ(x).window(j)) ≤ 36 * card(U(x))",
				By(alternatives.grown))
			values := a.Conjuncts(
				At(
					KitSlabPartsTariffValues,
					K, M, α, w, d, θ, e, c, U, ρ,
					a.TermAs[Fun2[C, Nat, Int]]("λx:C. λj:num. Γ(x).exponent(j)")),
				"a coordinate k < d of the tariff is the charge k of the descriptor",
				"the coordinate d is its exponent",
				"the coordinate d + 1 is its volume",
				"the coordinate d + 2 is the negative of its exponent",
				"the coordinate d + 3 is the density in the low window and 0 otherwise")
			oldCharge, oldExponent, oldVolume, lessExponent, lowDensity :=
				values[0], values[1], values[2], values[3], values[4]
			oldCharges := a.Have(
				"below d a new record carries a charge of its descriptor or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num). ∀k:num.",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ) ∧ k < d"},
					Conclusion: "c₁(r, k) = &0 ∨ c₁(r, k) = «cost»(fst(fst(r)), k)",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					k := p.FixAs[Nat]("k")
					early := p.Assume()
					p.Show(
						"the tariff below d",
						By(
							early,
							chargeOr.At(r, k),
							oldCharge.At(p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))"), k)))
				}))
			exponentCharge := a.Have(
				"at d it carries the exponent of its descriptor or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "c₁(r, d) = &0 ∨ c₁(r, d) = «exponent»(fst(fst(r)))",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					p.Assume()
					p.Show(
						"the tariff at d",
						By(chargeOr.At(r, d), oldExponent.At(p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))"))))
				}))
			volumeCharge := a.Have(
				"at d + 1 the volume of its descriptor or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "c₁(r, d + 1) = &0 ∨ c₁(r, d + 1) = &«volume»(fst(fst(r)))",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					p.Assume()
					p.Show(
						"the tariff at d + 1",
						By(
							chargeOr.At(r, p.TermAs[Nat]("d + 1")),
							oldVolume.At(p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))"))))
				}))
			previousCharge := a.Have(
				"at d + 2 minus the exponent of its descriptor or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "c₁(r, d + 2) = &0 ∨ c₁(r, d + 2) = -«exponent»(fst(fst(r)))",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					p.Assume()
					p.Show(
						"the tariff at d + 2",
						By(
							chargeOr.At(r, p.TermAs[Nat]("d + 2")),
							lessExponent.At(p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))"))))
				}))
			lowCharge := a.Have(
				"and at d + 3 the density when the shift of its alternative is in the low window, or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "c₁(r, d + 3) = &0 ∨ " +
						"c₁(r, d + 3) = &(«density»(α, K) * disk_low_shift(«low»(α, K, M) * (2 * w), «new shift»(r)))",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[knit_catalog.CatalogRecord]("r")
					p.Assume()
					p.Show(
						"the tariff at d + 3",
						By(
							chargeOr.At(r, p.TermAs[Nat]("d + 3")),
							lowDensity.At(p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))"))))
				}))
			newExponent := a.Have(
				"a new record carries the exponent of its descriptor with the shift of its alternative, or nothing",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{"r ∈ disk_catalog_records(X₀, Γ)"},
					Conclusion: "e₁(r) = &0 ∨ e₁(r) = «exponent»(fst(fst(r))) + «new shift»(r)",
				},
				By(exponentOr))
			positiveA := a.Have(
				"α is positive",
				"0 < α",
				ByArith(large))
			well := a.Conjuncts(
				GroupPremises(
					deck.knit,
					deck.finiteR,
					deck.few,
					deck.sized,
					bitAtTerminals,
					deck.finiteX,
					windows,
					deck.distinct,
					decomposed,
					cataloged[0],
					alternatives.replaced,
					alternatives.count,
					grown,
					alternatives.heats,
					alternatives.shifts,
					over,
					fewAbove,
					oldCharges,
					exponentCharge,
					volumeCharge,
					previousCharge,
					lowCharge,
					newExponent,
					positiveA,
					positiveK,
					basic,
					buffered,
					At(
						next_kit.NextWell,
						R, n, t, β, θ, κ, e, c,
						X0, U, τ, s, b, ρ, Γ, e1, c1,
						full, first, labels,
						α, K, M, w, Z, N, d)),
				"the full records form a knit on the sockets each beside its state",
				"they are finitely many",
				"a full record is within the bounds of a kit at the cap (K + 2)·Z",
				"the full records of heat at most i are at most 2^((i + 1)·16384w)",
				"a configuration of full records has at most 36·N of them")
			fullKnit, finiteFull, fullBounds, fullCount, fullSize := well[0], well[1], well[2], well[3], well[4]
			newKnit := a.Have(
				"the new records form a knit (CatalogSound)",
				"disk_knit(disk_catalog_records(X₀, Γ), n, «new terminal», «new socket»)",
				By(
					deck.knit,
					deck.finiteR,
					deck.finiteX,
					windows,
					cataloged[0],
					alternatives.replaced,
					At(knit_catalog.CatalogSound, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ)))
			a.Show(
				"the full records over the new records are well for the next round",
				SplitConjAll(
					Case(
						"the full records lie over the new records",
						By(over)),
					Case(
						"the new records form a knit",
						By(newKnit)),
					Case(
						"the full records form a knit",
						By(fullKnit)),
					Case(
						"they are finitely many",
						By(finiteFull)),
					Case(
						"within the bounds of a kit at the cap (K + 2)·Z",
						By(fullBounds)),
					Case(
						"at most 2^((i + 1)·16384w) of heat at most i",
						By(fullCount)),
					Case(
						"in configurations of at most 36·N",
						By(fullSize))))
		}),
})}
