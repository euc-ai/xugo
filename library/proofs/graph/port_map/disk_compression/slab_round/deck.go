package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_naming"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabDeck — the reset of the kit of one slab: a kit that is well at a width w, a cap Z and an
// area N, under a separator scheme at rate 36α on assemblies of at most N vertices, lies over a
// deck of tiles with tables, full records and descriptors. The tiles are a knit on numeric
// sockets within the kit's bounds, few enough for the width, their configurations have at most N
// tiles and are cut in one way into descriptors on windows of at most K vertices; the table of a
// tile is the total weight of the full records above it; and at every bit input the kit lies over
// the configurations of tiles, each of its configurations sent to one with its exponent, its
// charges and at most its volume. PanelNamingCertificate at N and n gives the check and the names
// of the panels, the separator scheme its check and its parts, and SocketPairCodes codes for the
// sockets of the kit and of its cold records: these are the certificates ResetRound reads, the
// kit's bounds being those of a well kit and the overhead the hypothesis. Its tiles, with the
// part of a tile read off the first key of each of its sockets, are a deck as KitSlabDeckTiles
// asks, which makes them the reset deck with its tables, full records and descriptors.
var KitSlabDeck = kitSlabDeckThm{family.Add(registry.ProofEntry{
	Name: "KitSlabDeck",
	Key:  "prop_52cd6ce8b7ac23a2",
	Reading: "X is the kit. «reset» is read at the type of ResetRound's tiles: it states that " +
		"there are a deck R, t, β, θ, e, c, κ, g with full records F, ℓ and descriptors X₀, U, τ, s, " +
		"b, ρ, P for which «deck» and «fulls» hold and, at every bit input y, a map Φ from the " +
		"configurations of the kit to those of the deck over which the kit lies, carrying at most " +
		"its volume. R is the deck's set of records, with terminals t (0 for none), bits β, heats θ, " +
		"exponents e, charges c(j, k), numeric sockets κ(j, p) at the ports p < 4 and tables g; n is " +
		"the number of terminals. X₀ are the descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, " +
		"u) are the window, the port map, the stubs and the rows of x, and P(T) are the parts of a " +
		"configuration T. «deck» states that the deck is ready for a round at the width w, the cap Z " +
		"and the area N: a knit of few records within the kit's bounds, whose configurations have at " +
		"most N records, with the table bounds CatalogRound asks for, and cut by the separator at " +
		"rate 36α into descriptors as CutDeckDescriptors concludes. «fulls» states the full records " +
		"of the deck: F holds pairs of a record and a record of the kit, finitely many, each over a " +
		"record of R, with the label ℓ(q, p) below 2^((K + 1)·2w) at port p; the table g(r), read at " +
		"a word vanishing at the self-reversed ports of r, is the total weight of the full records " +
		"over r that carry the word at the other ports. The tiles «tiles», their fields, the full " +
		"records «records» and their codes «code» are ResetRound's at the certificates.",
	Build: family.Theorem(Statement{
		Binders: "∀K α E w Z N d n:num. ∀X:disk_slab_kit.",
		Hypotheses: []string{
			"0 < K",
			"∃f:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃ρ:(num → num). " +
				"    port_scheme(36 * α, K, N, (N + 2) ^ E, f, ρ)",
			"36 * K ≤ w",
			"«overhead»(K, E, N, Z, d + 1) ≤ 2 ^ w",
			"disk_slab_kit_well(K, n, w, Z, N, X)",
		},
		Conclusion: "«reset»⟨ " +
			"    A:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))))⟩(K, " +
			"    α, " +
			"    w, " +
			"    Z, " +
			"    N, " +
			"    d, " +
			"    n, " +
			"    X)",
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
			{Name: "range", Text: "{z:int | |z| ≤ int_of_num(Z)}"},
			{Name: "words", Text: "indexed_functions({k:num | k < d}, λk:num. int_of_num(0), λk:num. «range»)"},
			{Name: "profiles", Text: "set_cross({i:num | i ≤ n}, " +
				"    set_cross({i:num | i < 2}, set_cross({i:num | i ≤ K}, set_cross(«range», «words»))))"},
			{Name: "kept", Text: "λj:num. COND(X.terminal(j) = 0, 0, X.bit(j))"},
			{Name: "profile", Text: "λj:num. " +
				"    (X.terminal(j), " +
				"        «kept»(j), " +
				"        X.heat(j), " +
				"        X.exponent(j), " +
				"        λk:num. COND(k < d, X.charge(j, k), int_of_num(0)))"},
			{Name: "tiles", Text: "λt s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
				"λν:(num → num). " +
				"    {x:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))) | " +
				"        x.own.profile ∈ «profiles» ∧ " +
				"        x.own.panel < (N + n + 2) ^ 1000 ∧ " +
				"        x.own.separator < (N + 2) ^ E ∧ " +
				"        (∀i:num. " +
				"            i < 4 ⇒ " +
				"            x.report(i).profile ∈ «profiles» ∧ " +
				"            x.report(i).panel < (N + n + 2) ^ 1000 ∧ " +
				"            x.report(i).separator < (N + 2) ^ E ∧ " +
				"            x.back(i) < 4) ∧ " +
				"        (∀i:num. ¬(i < 4) ⇒ x.report(i) = x.own ∧ x.back(i) = 0) ∧ " +
				"        port_passes(t, " +
				"            fst(x.own.profile), " +
				"            x.own.panel, " +
				"            x.back, " +
				"            λi:num. fst(x.report(i).profile), " +
				"            λi:num. x.report(i).panel) ∧ " +
				"        port_passes(s, " +
				"            ν(x.own.panel), " +
				"            x.own.separator, " +
				"            x.back, " +
				"            λi:num. ν(x.report(i).panel), " +
				"            λi:num. x.report(i).separator)}"},
			{Name: "terminal", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(x.own.profile)"},
			{Name: "bit", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(x.own.profile))"},
			{Name: "heat", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(snd(x.own.profile)))"},
			{Name: "exponent", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    fst(snd(snd(snd(x.own.profile))))"},
			{Name: "charge", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"λk:num. " +
				"    snd(snd(snd(snd(x.own.profile))))(k)"},
			{Name: "name", Text: "λν:(num → num). " +
				"λx:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    ν(x.own.panel)"},
			{Name: "part", Text: "λr:(num → num). " +
				"λx:port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"    r(x.own.separator)"},
			{Name: "peer", Text: "λr:(num → num). " +
				"λk:prod(tile_label(prod(num, prod(num, prod(num, prod(int, num → int))))), num). " +
				"    r(fst(k).separator)"},
			{Name: "socket", Text: "λx:port_environment( " +
				"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
				"λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
			{Name: "records", Text: "λt s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
				"λν:(num → num). " +
				"    {q:prod(port_environment( " +
				"                tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"            num) | " +
				"        fst(q) ∈ «tiles»(t, s, ν) ∧ " +
				"        snd(q) ∈ {j:num | j < X.size} ∧ " +
				"        fst(q).own.profile = «profile»(snd(q)) ∧ " +
				"        (∀p:num. " +
				"            p < 4 ∧ ν(fst(q).report(p).panel) = ν(fst(q).own.panel) ∧ fst(q).back(p) = p ⇒ " +
				"            X.socket(snd(q), p) = pair_swap(X.socket(snd(q), p)))}"},
			{Name: "code", Text: "λν:(num → num). " +
				"λc:(prod(num, num) → num). " +
				"λq:prod(port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
				"        num). " +
				"λp:num. " +
				"    COND(ν(fst(q).own.panel) < ν(fst(q).report(p).panel) ∨ " +
				"        ν(fst(q).own.panel) = ν(fst(q).report(p).panel) ∧ p ≤ fst(q).back(p), " +
				"        c(X.socket(snd(q), p)), " +
				"        c(pair_swap(X.socket(snd(q), p))))"},
		},
	},
		func(
			a *Argument,
			K, α, E, w, Z, N, d, n *Expr[Nat],
			X Term,
			positive, scheme, basic, overhead, well Fact,
		) {
			terminals := Read(disk_knit.DiskSlabKitWellTerminals, well)
			kitKnit := Read(disk_knit.DiskSlabKitWellKnit, well)
			kitBounds := Read(disk_knit.DiskSlabKitWellBounds, well)
			kitCounted := Read(disk_knit.DiskSlabKitWellCounted, well)
			kitSized := Read(disk_knit.DiskSlabKitWellSized, well)
			slab := a.Have(
				"the slab has a terminal, and at most N of them",
				"0 < n ∧ n ≤ N",
				By(terminals))
			// The certificates of the reset: a panel naming check, the separator's check, and codes
			// for the sockets of the kit.
			t3, ν3, certificate := a.Unpack2(
				GroupPremises(slab, At(panel_naming.PanelNamingCertificate, N, n)),
				"t₃", "ν₃")
			panel := a.Conjuncts(
				certificate,
				"on a panel of at most N vertices exactly one labeling passes the check",
				"a passing labeling under one root makes a panel, named apart below N",
				"and a passing labeling of a nonempty map finds a root")
			oneLabeling, panelNamed, rootFound := panel[0], panel[1], panel[2]
			s3, ρ3, separator := a.Unpack2(scheme, "s₃", "ρ₃")
			kit := a.TermAs[Set[Nat]]("{j:num | j < X.size}")
			finiteKit := a.Have(
				"the kit has finitely many records",
				"finite({j:num | j < X.size})",
				By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("X.size"))))
			coldAmong := a.Have(
				"its cold records are among them",
				"{j:num | j ∈ {j:num | j < X.size} ∧ X.heat(j) = 0} ⊆ {j:num | j < X.size}",
				BySets())
			c3, coding := a.Unpack(
				GroupPremises(
					finiteKit,
					coldAmong,
					At(
						knit_reset.SocketPairCodes,
						kit,
						a.TermAs[Set[Nat]]("{j:num | j ∈ {j:num | j < X.size} ∧ X.heat(j) = 0}"),
						a.Term("X.socket"))),
				"c₃")
			codes := a.Conjuncts(
				coding,
				"c₃ codes the sockets of the kit and their reverses one-to-one",
				"by numbers below eight times the number of records",
				"and those of the cold records below eight times their number")
			codesApart, kitCodes, coldCodes := codes[0], codes[1], codes[2]

			// The reset of the kit: ResetRound at the certificates.
			letters := a.Have(
				"the separator's alphabet is the one the reset reads",
				"(N + 2) ^ E ≤ (N + 2) ^ E",
				By(nat_order.LessEqRefl.At(a.TermAs[Nat]("(N + 2) ^ E"))))
			withinArea := a.Have(
				"the slab has at most N terminals",
				"n ≤ N",
				By(slab))
			ranged := a.Have(
				"a record of the kit is within the bounds the reset reads",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < X.size}"},
					Conclusion: "X.terminal(j) ≤ n ∧ " +
						"(X.terminal(j) ≠ 0 ⇒ X.bit(j) < 2) ∧ " +
						"X.heat(j) ≤ K ∧ " +
						"|X.exponent(j)| ≤ int_of_num(Z) ∧ " +
						"(∀k:num. k < d ⇒ |X.charge(j, k)| ≤ int_of_num(Z))",
				},
				BySets(kitBounds))
			counted := a.Have(
				"and the kit has few records at each heat",
				"∀h:num. card({j:num | j ∈ {j:num | j < X.size} ∧ X.heat(j) ≤ h}) ≤ 2 ^ ((h + 1) * w)",
				BySets(kitCounted))
			wide := a.Have(
				"the width is at least 3",
				"3 ≤ w",
				ByArith(positive, basic))
			knitted := a.Have(
				"the records of the kit are a knit",
				"disk_knit({j:num | j < X.size}, n, X.terminal, X.socket)",
				By(kitKnit))
			reset := a.Conjuncts(
				GroupPremises(
					oneLabeling,
					panelNamed,
					rootFound,
					separator,
					letters,
					withinArea,
					knitted,
					finiteKit,
					ranged,
					counted,
					codesApart,
					kitCodes,
					coldCodes,
					wide,
					overhead,
					At(
						knit_reset.ResetRound,
						n, N, a.TermAs[Nat]("(N + 2) ^ E"), a.TermAs[Nat]("36 * α"), K,
						t3, s3, ν3, ρ3,
						kit, a.Term("X.terminal"), a.Term("X.bit"), a.Term("X.heat"), a.Term("X.exponent"),
						a.Term("X.charge"), a.Term("X.socket"), c3,
						w, Z, d, E)),
				"the tiles are finitely many",
				"they are a knit on their sockets",
				"the full records are finitely many",
				"and a knit on the full sockets",
				"a full record pairs a tile and a record of the kit with "+
					"the same terminal, heat, exponent and charges below d",
				"a tile is within the bounds of the kit",
				"the separator cuts an assembly of tiles at the rate 36α, named apart below N",
				"a balanced set of tiles with one root is named apart below N, so has at most N tiles",
				"the tiles are few enough for the width",
				"a tile has at most 2^((θ + 1)·w) full records above it",
				"the code of a full record at a port is below the width of the hottest tile",
				"and below the patch width over a cold tile",
				"where a configuration of the kit has at most N "+
					"records, the full records refine the kit one-to-one")
			finiteTiles, tileKnit, finiteFull, pairing := reset[0], reset[1], reset[2], reset[4]
			tileBounds, cut, rooted, fewTiles := reset[5], reset[6], reset[7], reset[8]
			fibreCount, codeBound, coldBound, refinement := reset[9], reset[10], reset[11], reset[12]

			// The tiles read as a deck: the part of a tile is read off the first key of each of its
			// sockets.
			own := a.Have(
				"the part of a tile is read off the first key of each of its sockets",
				Statement{
					Binders: "∀j:port_environment( " +
						"        tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))). " +
						"∀p:num.",
					Hypotheses: []string{"j ∈ «tiles»(t₃, s₃, ν₃)", "p < 4"},
					Conclusion: "«peer»(ρ₃, fst(«socket»(j, p))) = «part»(ρ₃, j)",
				},
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				Basic())
			kitWeights := a.Have(
				"a record of the kit weighs at most 2^((heat + 1)·w)",
				"∀j:num. j < X.size ⇒ |X.weight(j)| ≤ &(2 ^ ((X.heat(j) + 1) * w))",
				By(kitBounds))
			agreeing := a.Have(
				"a full record lies over a tile and a record of the kit, with "+
					"the heat, the exponent and the charges below d of the record",
				Statement{
					Binders: "∀q:prod( " +
						"        port_environment(tile_label(prod(num, prod(num, prod(num, prod(int, num → int)))))), " +
						"        num).",
					Hypotheses: []string{"q ∈ «records»(t₃, s₃, ν₃)"},
					Conclusion: "fst(q) ∈ «tiles»(t₃, s₃, ν₃) ∧ " +
						"snd(q) < X.size ∧ " +
						"«heat»(fst(q)) = X.heat(snd(q)) ∧ " +
						"«exponent»(fst(q)) = X.exponent(snd(q)) ∧ " +
						"(∀k:num. k < d ⇒ «charge»(fst(q), k) = X.charge(snd(q), k))",
				},
				BySets(pairing))
			deck := a.Simplified(
				GroupPremises(
					slab,
					kitWeights,
					kitSized,
					finiteTiles,
					tileKnit,
					finiteFull,
					agreeing,
					tileBounds,
					cut,
					rooted,
					fewTiles,
					fibreCount,
					codeBound,
					coldBound,
					refinement,
					own,
					At(
						KitSlabDeckTiles,
						K, α, w, Z, N, d, n, X,
						a.Term("«tiles»(t₃, s₃, ν₃)"),
						a.Term("«terminal»"),
						a.Term("«bit»"),
						a.Term("«heat»"),
						a.Term("«exponent»"),
						a.Term("«charge»"),
						a.Term("«socket»"),
						a.Term("«name»(ν₃)"),
						a.Term("«part»(ρ₃)"),
						a.Term("«peer»(ρ₃)"),
						a.Term("«records»(t₃, s₃, ν₃)"),
						a.Term("«code»(ν₃, c₃)"))))
			a.Show(
				"so the tiles, with their full records over the kit, are the reset deck (KitSlabDeckTiles)",
				By(deck))
		}),
})}
