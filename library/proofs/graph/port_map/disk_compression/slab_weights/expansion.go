package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabExpansionWeight — the weight of the expansion of a choice of alternatives for the parts
// of a configuration is a sum over the labellings of the old stubs: when φ(T) pairs the stubs of
// the parts of every configuration T with reversed sockets, the sum, over the sets of new full
// records lying one above each record of the expansion of z whose sockets balance, of the products
// of their weights is the sum, over the labellings below 2^(wide·2w) of the stubs of the parts of T
// that agree across φ(T), of the products of the boundary values of the chosen windows. The
// expansion is assembled from the chosen windows (ExpansionAssembly), and ExpansionStubWeight
// reads its weight at that assembly with the full records «new full», finitely many
// (NewFullRecordsFinite), above their first components, labelled by their words, below
// 2^(wide·2w) where the table does not vanish, and weighing the table at their words: at a word cut
// at four ports the table of a new record is the total weight of the full records above it
// (NewFullTable). A new stub carries the socket of the old stub, so φ(T) pairs the new stubs.
var KitSlabExpansionWeight = kitSlabExpansionWeightThm{family.Add(registry.ProofEntry{
	Name: "KitSlabExpansionWeight",
	Key:  "prop_154e1a1cbb5c251e",
	Reading: "R, t, β and κ are the records of the deck with their terminals, bits and numeric " +
		"sockets, n the number of terminals, and X₀ the descriptors: U(x), τ(x), b(x, i) for i < s(x) " +
		"and ρ(x, u) are the window, the port map, the stubs and the rows of x, and P(Q) are the parts " +
		"of a configuration Q. Γ(x) are the alternatives of x, and the vertex u of the window of the " +
		"alternative j is the new record ((x, j), u). The hypotheses are the clauses of the deck and " +
		"of its catalog that the proof reads, then the pairing φ of the stubs, the configuration T at " +
		"the input ι and the choice z of an alternative for every part of T. «expand» is the expansion " +
		"of z, the new records of the chosen alternatives; «new full» are the pairs of a new record " +
		"and a state of its table that vanishes at its self-reversed ports, and «new above» the sets " +
		"of them lying one above each record of a set whose sockets, each beside its label, balance.",
	Build: family.Theorem(Statement{
		Binders: "∀K w n:num. " +
			"∀R:set(A). " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀ι:(num → num). " +
			"∀φ:(set(A) → prod(C, num) → prod(C, num)). " +
			"∀T:set(A). " +
			"∀z:(C → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
			"∀y:(num → num). ∀Q:set(A). " +
				"    Q ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    ∀G:set(C). " +
				"        G ⊆ X₀ ∧ " +
				"        (∀x c:C. x ∈ G ∧ c ∈ G ∧ x ≠ c ⇒ disjoint(image(ρ(x), U(x)), image(ρ(c), U(c)))) ∧ " +
				"        ⋃image(λx:C. image(ρ(x), U(x)), G) = Q ⇔ " +
				"        G = P(Q)",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    «kept»(x, j) ∨ " +
				"    ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ∧ " +
				"        (∀u:num. u ∈ Γ(x).window(j) ⇒ Γ(x).terminal(j, u) = 0) ∧ " +
				"        port_patch(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
				"        port_disk(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    disk_tables_within(Γ(x).window(j), «wide»(K) * (2 * w), Γ(x).table(j))",
			"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ⇒ finite(«states»(«new table»(r)))",
			"∀Q:set(A). ∀v:prod(C, num). " +
				"    Q ∈ disk_configurations(R, n, t, β, κ, ι) ∧ v ∈ «stubs»(s, P(Q)) ⇒ " +
				"    φ(Q, v) ∈ «stubs»(s, P(Q)) ∧ " +
				"    «stub socket»(κ, b, ρ, φ(Q, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
			"T ∈ disk_configurations(R, n, t, β, κ, ι)",
			"z ∈ «choices»(P(T))",
		},
		Conclusion: "Σ_{S∈«new above»(«expand»(P(T), z))} (Π_{q∈S} «new table»(fst(q), snd(q))) = " +
			"Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «alternative»(K, w, s, Γ, ζ, x, z(x))",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "kept", Text: "λx:C. λj:num. " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u)))"},
			{Name: "expand", Text: "λG:set(C). λc:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = c(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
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
			{Name: "stub socket", Text: "λκ:(A → num → prod(num, num)). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λv:prod(C, num). " +
				"    κ(ρ(fst(v), fst(b(fst(v), snd(v)))), snd(b(fst(v), snd(v))))"},
			{Name: "new stub socket", Text: "λv:prod(C, num). " +
				"    «new socket»(((fst(v), z(fst(v))), fst(Γ(fst(v)).stub(z(fst(v)), snd(v)))), " +
				"        snd(Γ(fst(v)).stub(z(fst(v)), snd(v))))"},
		},
	},
		func(
			a *Argument,
			K, w, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			Γ Term,
			ι *Arrow[Nat, Nat],
			φ *Arrow2[Set[A], Prod[C, Nat], Prod[C, Nat]],
			T *Expr[Set[A]],
			z *Arrow[C, Nat],
			knit, finiteR, finiteX, descriptors, parts, catalog, replaced, within, states, pairing, config, choice Fact,
		) {
			cut := a.TermAs[Set[C]]("P(T)")
			width := a.TermAs[Nat]("«wide»(K) * (2 * w)")
			full := a.TermAs[Set[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]]("«new full»")
			covering := a.Have(
				"the parts of T are descriptors with disjoint records whose windows cover T",
				"P(T) ⊆ X₀ ∧ "+
					"(∀x c:C. x ∈ P(T) ∧ c ∈ P(T) ∧ x ≠ c ⇒ disjoint(image(ρ(x), U(x)), image(ρ(c), U(c)))) ∧ "+
					"⋃image(λx:C. image(ρ(x), U(x)), P(T)) = T",
				By(config, parts.At(ι, T, cut)))
			V, f, σ, assembly := a.Obtain3As[Set[Nat], Fun[Nat, Prod[Prod[C, Nat], Nat]], Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the expansion of z is assembled from the chosen windows",
				"∃V:set(num). ∃f:(num → prod(prod(C, num), num)). ∃σ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(V, σ) ∧ "+
					"    image(f, V) = «expand»(P(T), z) ∧ "+
					"    sockets_joined(V, σ, f, «new socket») ∧ "+
					"    injective_on(port_darts(V), λd:prod(num, num). «new socket»(f(fst(d)), snd(d))) ∧ "+
					"    (∀d:prod(num, num). "+
					"        d ∈ port_darts(V) ∧ fst(fst(f(fst(σ(d))))) = fst(fst(f(fst(d)))) ⇒ "+
					"        port_dart_map(λv:num. snd(f(v)), σ(d)) = "+
					"        Γ(fst(fst(f(fst(d))))).map(snd(fst(f(fst(d)))), port_dart_map(λv:num. snd(f(v)), d))) ∧ "+
					"    (∀d:prod(num, num). "+
					"        d ∈ port_darts(V) ⇒ "+
					"        (d ∈ "+
					"            {e:prod(num, num) | "+
					"                e ∈ port_darts(V) ∧ fst(fst(f(fst(σ(e))))) ≠ fst(fst(f(fst(e))))} ⇔ "+
					"            port_dart_map(λv:num. snd(f(v)), d) ∈ "+
					"            port_boundary(s(fst(fst(f(fst(d))))), "+
					"                Γ(fst(fst(f(fst(d))))).stub(snd(fst(f(fst(d))))))))",
				By(
					knit,
					finiteR,
					finiteX,
					descriptors,
					catalog,
					replaced,
					config,
					covering,
					choice,
					At(ExpansionAssembly, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, ι, T, cut, z)))
			laid := a.Conjuncts(
				assembly,
				"σ is a port map on V",
				"f lists the expansion of z",
				"σ joins reversed sockets",
				"which are one-to-one",
				"inside a chosen window σ is the window's map",
				"a dart leaves its window exactly over a stub")
			portMap, listed, reversed, oneToOne := laid[0], laid[1], laid[2], laid[3]
			wiredInside, leaves := laid[4], laid[5]
			// The windows of the catalog: nonempty with their stubs listed once among their open darts.
			openStubs := a.Have(
				"the window of an alternative is not empty, and its stubs are listed once among its open darts",
				Statement{
					Binders:    "∀x:C. ∀j:num.",
					Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count"},
					Conclusion: "Γ(x).window(j) ≠ ∅ ∧ " +
						"injective_on({i:num | i < s(x)}, Γ(x).stub(j)) ∧ " +
						"port_boundary(s(x), Γ(x).stub(j)) ⊆ port_open(Γ(x).window(j), Γ(x).map(j))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					j := c.FixAs[Nat]("j")
					given := c.Assume()
					c.Show(
						"it is a window of its port map",
						By(given, At(Read(knit_catalog.DiskCatalogWindows, catalog), x, j), port_map.PortWindowDef))
				}))
			finiteWindows := a.Have(
				"the window of an alternative is finite",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					j := c.FixAs[Nat]("j")
					given := c.Assume()
					c.Show(
						"a port map lives on a finite set",
						By(
							given,
							At(Read(knit_catalog.DiskCatalogWindows, catalog), x, j),
							port_map.PortWindowDef,
							port_map.PortMapFinite))
				}))
			// The full records of the catalog: finitely many, with labels below 2^(wide·2w).
			finiteFull := a.Have(
				"so the full records are finitely many",
				"finite(«new full»)",
				By(finiteX, finiteWindows, states, At(NewFullRecordsFinite, X0, Γ)))
			wideLabels := a.Have(
				"the word of a full record is below 2^(wide·2w) at its four ports",
				Statement{
					Binders:    "∀j:prod(prod(prod(C, num), num), num → num). ∀p:num.",
					Hypotheses: []string{"j ∈ «new full»", "p < 4"},
					Conclusion: "snd(j)(p) < 2 ^ («wide»(K) * (2 * w))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("j")
					c.FixAs[Nat]("p")
					hyps := c.Conjuncts(
						c.Assume(),
						"j is a full record",
						"p is a port")
					isFull, isPort := hyps[0], hyps[1]
					x := c.TermAs[C]("fst(fst(fst(j)))")
					index := c.TermAs[Nat]("snd(fst(fst(j)))")
					member := c.Have(
						"its record is a vertex of the window of an alternative, and its table does not vanish at its word",
						"fst(fst(fst(j))) ∈ X₀ ∧ "+
							"snd(fst(fst(j))) < Γ(fst(fst(fst(j)))).count ∧ "+
							"snd(fst(j)) ∈ Γ(fst(fst(fst(j)))).window(snd(fst(fst(j)))) ∧ "+
							"«new table»(fst(j), snd(j)) ≠ 0",
						BySets(isFull))
					inside := c.Have(
						"the tables of that window are within 2^(wide·2w)",
						"disk_tables_within(Γ(fst(fst(fst(j)))).window(snd(fst(fst(j)))), "+
							"    «wide»(K) * (2 * w), "+
							"    Γ(fst(fst(fst(j)))).table(snd(fst(fst(j)))))",
						By(member, within.At(x, index)))
					vanishes := c.Have(
						"so the table of the vertex vanishes where the word reaches 2^(wide·2w) at p",
						"2 ^ («wide»(K) * (2 * w)) ≤ snd(j)(p) ⇒ «new table»(fst(j), snd(j)) = 0",
						By(inside, member, isPort, disk_value.DiskTablesWithinDef))
					c.Show(
						"and it does not vanish at the word, so the word is below 2^(wide·2w) at p",
						ByArith(vanishes, member))
				}))
			tables := a.Have(
				"at a word cut at four ports the table of a record of the "+
					"expansion is the total weight of the full records above it",
				Statement{
					Binders: "∀r:prod(prod(C, num), num). ∀y:(num → num).",
					Hypotheses: []string{
						"r ∈ «expand»(P(T), z)",
						"∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0",
						"∀i:num. ¬(i < 4) ⇒ y(i) = 0",
					},
					Conclusion: "«new table»(r, y) = " +
						"Σ_{j∈{j:prod(prod(prod(C, num), num), num → num) | j ∈ «new full» ∧ fst(j) = r ∧ (∀p:num. p < 4 ∧ ¬(«new socket»(r, p) = pair_swap(«new socket»(r, p))) ⇒ snd(j)(p) = y(p))}} «new table»(fst(j), snd(j))",
				},
				Derive(func(c *Argument) {
					r := c.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					given := c.Conjuncts(
						c.Assume(),
						"r is a record of the expansion",
						"y vanishes at the self-reversed ports of r",
						"and past the four ports")
					inExpansion, loops, past := given[0], given[1], given[2]
					isRecord := c.Have(
						"a record of the expansion is a record of the catalog",
						"r ∈ disk_catalog_records(X₀, Γ)",
						BySets(inExpansion))
					cutWord := c.Have(
						"cut at four ports, y is itself",
						"(λi:num. COND(i < 4, y(i), 0)) = y",
						Derive(func(e *Argument) {
							e.Do(Funext())
							e.FixAs[Nat]("i")
							e.Show(
								"below four the cut keeps y, past it both vanish",
								By(past))
						}))
					c.Show(
						"NewFullTable at the word y",
						By(loops, isRecord, cutWord, At(NewFullTable, X0, Γ, r, y)))
				}))
			// The chosen windows and the pairing of their stubs.
			newStub := a.Have(
				"a stub of the window chosen for a part carries the socket of the old stub",
				"∀v:prod(C, num). v ∈ «stubs»(s, P(T)) ⇒ «new stub socket»(v) = «stub socket»(κ, b, ρ, v)",
				Derive(func(c *Argument) {
					c.FixAs[Prod[C, Nat]]("v")
					stub := c.Assume()
					x := c.TermAs[C]("fst(v)")
					index := c.TermAs[Nat]("z(fst(v))")
					part := c.Have(
						"it is a stub of a part",
						"fst(v) ∈ P(T) ∧ snd(v) < s(fst(v))",
						BySets(stub))
					below := c.Have(
						"for which z chooses an alternative",
						"z(fst(v)) < Γ(fst(v)).count",
						BySets(
							part,
							choice,
							indexed_functions.IndexedFunctionsCoordinate.At(
								cut,
								c.TermAs[Fun[C, Nat]]("λx:C. 0"),
								c.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
								x,
								z)))
					descriptor := c.Have(
						"a part is a descriptor",
						"fst(v) ∈ X₀",
						BySets(part, covering))
					c.Show(
						"whose chosen alternative carries the sockets of the old stubs",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(
							part,
							below,
							descriptor,
							At(Read(knit_catalog.DiskCatalogStubs, catalog), x, index, c.TermAs[Nat]("snd(v)"))))
				}))
			paired := a.Have(
				"φ(T) pairs the stubs of the chosen windows with reversed sockets",
				Statement{
					Binders:    "∀v:prod(C, num).",
					Hypotheses: []string{"v ∈ «stubs»(s, P(T))"},
					Conclusion: "φ(T, v) ∈ «stubs»(s, P(T)) ∧ " +
						"«new stub socket»(φ(T, v)) = pair_swap(«new stub socket»(v))",
				},
				Derive(func(c *Argument) {
					v := c.FixAs[Prod[C, Nat]]("v")
					stub := c.Assume()
					old := c.Have(
						"it pairs the old stubs with reversed sockets",
						"φ(T, v) ∈ «stubs»(s, P(T)) ∧ "+
							"«stub socket»(κ, b, ρ, φ(T, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
						By(stub, config, pairing.At(T, v)))
					c.Show(
						"and the new stubs carry the old sockets",
						By(stub, old, newStub.At(v), newStub.At(c.TermAs[Prod[C, Nat]]("φ(T, v)"))))
				}))
			a.Show(
				"ExpansionStubWeight at the assembly, with the full records above their records",
				By(
					covering,
					choice,
					openStubs,
					portMap,
					listed,
					reversed,
					oneToOne,
					finiteFull,
					wideLabels,
					tables,
					wiredInside,
					leaves,
					paired,
					At(
						kit_deck.ExpansionStubWeight,
						X0,
						Γ,
						s,
						cut,
						z,
						V,
						f,
						σ,
						full,
						a.TermAs[Fun[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]], Prod[Prod[C, Nat], Nat]]](
							"λq:prod(prod(prod(C, num), num), num → num). fst(q)"),
						a.TermAs[Fun2[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]], Nat, Nat]](
							"λq:prod(prod(prod(C, num), num), num → num). λp:num. snd(q)(p)"),
						a.TermAs[Fun[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]], Int]](
							"λq:prod(prod(prod(C, num), num), num → num). «new table»(fst(q), snd(q))"),
						width,
						a.TermAs[Fun[Prod[C, Nat], Prod[C, Nat]]]("φ(T)"))))
		}),
})}
