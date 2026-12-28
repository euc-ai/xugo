package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/slab_weights"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabNextKit — the new kit of a deck with its catalog: a deck ready for a round at a width w, a
// cap Z and an area N, with the alternatives Γ of its descriptors, carries on its new records
// exponents and charges whose sums over the window of an alternative are the exponent of the
// descriptor with the shift of the alternative and ClipGate's tariff, and a kit that is well at
// 16384w, (K + 2)Z and 36N lies over the new records: at every input each configuration of the
// new kit is sent to a configuration of new records with its exponent, its charges and at most
// its volume, the weight of a configuration of new records being the total weight of the
// configurations of full records above it.
// Every new window is nonempty, so one vertex of it can carry the exponent of the descriptor with
// the shift of the alternative and the tariff, the others carrying nothing (WindowCharges). The
// new records paired with their vanishing states are then full records that NextWell leaves well
// over the knit of the new records (NextFullRecords), and their numbered kit lies over the
// new records (KitOverRecords).
var KitSlabNextKit = kitSlabNextKitThm{family.Add(registry.ProofEntry{
	Name: "KitSlabNextKit",
	Key:  "prop_c2e2366a46d0f881",
	Reading: "R is the deck's set of records and X₀ its descriptors, as in KitSlabParts' «deck»; " +
		"Γ catalogs their alternatives («catalog»), the vertex u of the window of the alternative j " +
		"of x being the new record ((x, j), u). e₁ and c₁ are the exponent and the charges of a new " +
		"record, with the window sums «tariffs», ClipGate's tariff «tariff» at the alternative. X' is " +
		"the new kit; the full records over the new records are «new full», and «new above»(T) the " +
		"sets of them lying one above each record of T whose sockets, each beside its state, balance.",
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
			"∀Γ:(C → disk_alternatives(num)).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"36 * K ≤ w",
			"«buffer»(α, K, M, w) ≤ Z",
			"«deck»(K, α, w, Z, N, d, n, R, t, β, θ, e, c, κ, g, X₀, U, τ, s, b, ρ, P)",
			"«catalog»(K, M, α, w, t, β, κ, g, θ, X₀, U, τ, s, b, ρ, Γ)",
		},
		Conclusion: "∃e₁:(prod(prod(C, num), num) → int). ∃c₁:(prod(prod(C, num), num) → num → int). " +
			"    «tariffs»(α, K, M, w, d, X₀, U, ρ, θ, e, c, Γ, e₁, c₁) ∧ " +
			"    (∃X':disk_slab_kit. " +
			"        disk_slab_kit_well(K, n, 16384 * w, (K + 2) * Z, 36 * N, X') ∧ " +
			"        (∀y:(num → num). ∃Ψ:(set(num) → set(prod(prod(C, num), num))). " +
			"            disk_lies_over(d + 4, " +
			"                disk_configurations(disk_catalog_records(X₀, Γ), " +
			"                    n, " +
			"                    «new terminal», " +
			"                    «new bit», " +
			"                    «new socket», " +
			"                    y), " +
			"                e₁, " +
			"                c₁, " +
			"                λT:set(prod(prod(C, num), num)). " +
			"                    Σ_{S∈«new above»(T)} (Π_{q∈S} «new table»(fst(q), snd(q))), " +
			"                Ψ, " +
			"                «kit configurations»(n, X', y), " +
			"                X'.exponent, " +
			"                X'.charge, " +
			"                X'.weight) ∧ " +
			"            (∀S:set(num). " +
			"                S ∈ «kit configurations»(n, X', y) ⇒ " +
			"                Σ_{j∈S} «q»(α, K) ^ X'.heat(j) ≤ Σ_{q∈Ψ(S)} «q»(α, K) ^ «new heat»(q))))",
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
			positiveK, large, basic, buffered, ready, catalog Fact,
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
			nonempty := a.Have(
				"the window of an alternative is nonempty",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ Γ(x).window(j) ≠ ∅",
				By(Read(knit_catalog.DiskCatalogWindows, cataloged[0])))
			e1, c1, charged := a.Unpack2As[Fun[knit_catalog.CatalogRecord, Int], Fun2[knit_catalog.CatalogRecord, Nat, Int]](
				GroupPremises(
					nonempty,
					At(
						WindowCharges,
						X0,
						Γ,
						a.TermAs[Fun2[C, Nat, Int]]("λx:C. λj:num. Σ_{u∈U(x)} e(ρ(x, u)) + Γ(x).exponent(j)"),
						a.TermAs[Fun3[C, Nat, Nat, Int]](
							"λx:C. λj:num. λk:num. «tariff»(α, K, M, w, d, U, ρ, θ, e, c, Γ, x, j, k)"))),
				"e₁", "c₁")
			carried := a.Conjuncts(
				charged,
				"the exponents over the window of an alternative "+
					"sum to the exponent of its descriptor with its shift",
				"its charges sum to its tariff",
				"a new record carries that exponent or nothing",
				"and each charge of the tariff or nothing")
			exponents, charges, exponentOr, chargeOr := carried[0], carried[1], carried[2], carried[3]
			full := a.Conjuncts(
				GroupPremises(
					positiveK,
					large,
					basic,
					buffered,
					ready,
					catalog,
					exponentOr,
					chargeOr,
					At(
						NextFullRecords,
						K, M, α, w, Z, N, d, n,
						R, t, β, θ, e, c, κ, g,
						X0, U, τ, s, b, ρ, P, Γ,
						e1, c1)),
				"the full records lie over the new records",
				"the new records form a knit",
				"the full records form a knit on the sockets each beside its state",
				"they are finitely many",
				"a full record is within the bounds of a kit at the cap (K + 2)·Z",
				"the full records of heat at most i are at most 2^((i + 1)·16384w)",
				"a configuration of full records has at most 36·N of them")
			over, newKnit, fullKnit, finiteFull := full[0], full[1], full[2], full[3]
			fullBounds, fullCount, fullSize := full[4], full[5], full[6]
			kit := a.Simplified(
				GroupPremises(
					deck.hasTerminal,
					deck.withinArea,
					over,
					newKnit,
					alternatives.tables,
					fullKnit,
					finiteFull,
					fullBounds,
					fullCount,
					fullSize,
					At(
						KitOverRecords,
						a.TermAs[Set[knit_catalog.CatalogRecord]]("disk_catalog_records(X₀, Γ)"),
						n,
						a.Term("«new terminal»"),
						a.Term("«new bit»"),
						a.Term("«new heat»"),
						a.Term("«new socket»"),
						a.Term("«new table»"),
						e1,
						c1,
						a.TermAs[Set[slabNewFull]]("«new full»"),
						K,
						w,
						Z,
						N,
						d,
						a.TermAs[Nat]("«q»(α, K)"))))
			a.Take(e1)
			a.Take(c1)
			a.Show(
				"the new records carry the tariffs and lie under the numbered kit of their full records",
				SplitConjAll(
					Case(
						"the exponents over the window of an alternative "+
							"sum to the exponent of its descriptor with its shift",
						By(exponents)),
					Case(
						"its charges below d + 4 sum to its tariff",
						By(charges)),
					Case(
						"the numbered kit is well at 16384w, (K + 2)·Z and 36·N and lies over the new records",
						By(kit))))
		}),
})}
