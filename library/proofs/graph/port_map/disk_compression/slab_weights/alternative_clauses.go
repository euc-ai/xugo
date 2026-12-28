package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// AlternativeClauses — the alternatives of every descriptor, clause by clause: when Γ(x) is a set of
// alternatives of each descriptor x, a descriptor has at most 2^(2·2w) alternatives, each of finite
// window with at most 36 vertices for each vertex of the descriptor's, of exponent within the low
// and the high window, the descriptor itself or a terminal-free disk patch; the boundary value of
// the descriptor is the sum of the shifted boundary values of its alternatives; an alternative pays
// its volume within the descriptor's allowance; and a new record has heat at most K, a table within
// the wide width, bounded at the width of its heat, with few states. Each is a clause of
// DiskAlternativesOfDef at the descriptor, finiteness that of a port map.
var AlternativeClauses = alternativeClausesThm{family.Add(registry.ProofEntry{
	Name: "AlternativeClauses",
	Key:  "prop_ac8d88e154818bc4",
	Reading: "R's records carry terminals t, bits β, tables g and heats θ, and X₀ are the " +
		"descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, u) are the window, the port map, " +
		"the stubs and the rows of x. Γ(x) are the alternatives of x; the vertex u of the window of " +
		"the alternative j is the new record ((x, j), u), with heat «new heat» and table «new table».",
	Build: family.Theorem(Statement{
		Binders: "∀K M α w:num. " +
			"∀t β:(A → num). " +
			"∀g:(A → (num → num) → int). " +
			"∀θ:(A → num). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)).",
		Hypotheses: []string{
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    disk_alternatives_of(K, " +
				"        M, " +
				"        α, " +
				"        w, " +
				"        U(x), " +
				"        τ(x), " +
				"        s(x), " +
				"        b(x), " +
				"        λu:num. t(ρ(x, u)), " +
				"        λu:num. β(ρ(x, u)), " +
				"        λu:num. g(ρ(x, u)), " +
				"        λu:num. θ(ρ(x, u)), " +
				"        Γ(x))",
		},
		Conclusion: "(∀x:C. x ∈ X₀ ⇒ Γ(x).count ≤ 2 ^ (2 * (2 * w))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"    -&(«low»(α, K, M) * (2 * w)) ≤ Γ(x).exponent(j) ∧ " +
			"    Γ(x).exponent(j) ≤ &((«high»(α, K, M) + M) * (2 * w))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"    finite(Γ(x).window(j)) ∧ card(Γ(x).window(j)) ≤ 36 * card(U(x))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"    «kept»(x, j) ∨ " +
			"    ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ∧ " +
			"        (∀u:num. u ∈ Γ(x).window(j) ⇒ Γ(x).terminal(j, u) = 0) ∧ " +
			"        port_patch(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
			"        port_disk(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)))) ∧ " +
			"(∀x:C. ∀y:(num → num). " +
			"    x ∈ X₀ ⇒ " +
			"    real_of_int(disk_boundary_value(U(x), " +
			"            τ(x), " +
			"            s(x), " +
			"            b(x), " +
			"            «wide»(K) * (2 * w), " +
			"            λu:num. g(ρ(x, u)), " +
			"            y)) = " +
			"    Σ_{j<Γ(x).count} real_zpow(&2, Γ(x).exponent(j)) * " +
			"    real_of_int(disk_boundary_value(Γ(x).window(j), " +
			"            Γ(x).map(j), " +
			"            s(x), " +
			"            Γ(x).stub(j), " +
			"            «wide»(K) * (2 * w), " +
			"            Γ(x).table(j), " +
			"            y))) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"    4 * α * (Σ_{u∈Γ(x).window(j)} «q»(α, K) ^ Γ(x).heat(j, u)) ≤ " +
			"    Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u)) + " +
			"    4 * α * K * card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) + " +
			"    36 * α * s(x) + " +
			"    «damage»(α, K) * " +
			"    (disk_low_shift(«low»(α, K, M) * (2 * w), Γ(x).exponent(j)) + " +
			"        disk_high_shift(«high»(α, K, M) * (2 * w), Γ(x).exponent(j)))) ∧ " +
			"(∀x:C. ∀j u:num. x ∈ X₀ ∧ j < Γ(x).count ∧ u ∈ Γ(x).window(j) ⇒ Γ(x).heat(j, u) ≤ K) ∧ " +
			"(∀x:C. ∀j:num. " +
			"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
			"    disk_tables_within(Γ(x).window(j), «wide»(K) * (2 * w), Γ(x).table(j))) ∧ " +
			"(∀r:prod(prod(C, num), num). ∀y:(num → num). " +
			"    r ∈ disk_catalog_records(X₀, Γ) ⇒ " +
			"    |«new table»(r, y)| ≤ 2 ^ (1000 * («new heat»(r) + 1) * (2 * w))) ∧ " +
			"(∀r:prod(prod(C, num), num). " +
			"    r ∈ disk_catalog_records(X₀, Γ) ⇒ " +
			"    finite(«states»(«new table»(r))) ∧ " +
			"    card(«states»(«new table»(r))) ≤ 2 ^ (4 * (1000 * («new heat»(r) + 1) * (2 * w))))",
		Abbrev: Abbrev{
			{Name: "kept", Text: "λx:C. λj:num. " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u)))"},
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
		},
	},
		func(
			a *Argument,
			K, M, α, w *Expr[Nat],
			t, β *Arrow[A, Nat],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			θ *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			Γ Term,
			alternatives Fact,
		) {
			// The clauses of the alternatives of the descriptor x.
			at := func(p *Argument, inX Fact, x *Expr[C]) []Fact {
				return p.Conjuncts(
					p.Unfolded(GroupPremises(inX, alternatives.At(x)), catalog_round.DiskAlternativesOfDef),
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
			// A new record is a vertex of the window of an alternative of a descriptor.
			record := func(p *Argument, inRecords Fact) Fact {
				return p.Have(
					"its tag names a descriptor and one of its alternatives, and it is a vertex of that window",
					"fst(fst(r)) ∈ X₀ ∧ "+
						"snd(fst(r)) < Γ(fst(fst(r))).count ∧ "+
						"snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))",
					BySets(inRecords))
			}
			a.Show(
				"the clauses at every descriptor and alternative",
				SplitConjAll(
					Case(
						"a descriptor has at most 2^(2·2w) alternatives",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							inX := p.Assume()
							p.Show(
								"as its alternatives say",
								By(p.Unfolded(GroupPremises(inX, alternatives.At(x)), catalog_round.DiskAlternativesOfDef)))
						})),
					Case(
						"the shift of an alternative is within the low and the high window",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							clauses := at(p, given[0], x)
							p.Show(
								"as its alternatives say",
								By(given[1], clauses[2].At(j)))
						})),
					Case(
						"the window of an alternative is finite, with at most 36 vertices for each of its descriptor's",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							clauses := at(p, given[0], x)
							p.Show(
								"a port map lives on a finite set",
								By(given[1], clauses[1].At(j), clauses[3].At(j), port_map.PortWindowDef, port_map.PortMapFinite))
						})),
					Case(
						"an alternative is the descriptor itself or a terminal-free disk patch",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							clauses := at(p, given[0], x)
							p.Show(
								"as its alternatives say",
								By(given[1], clauses[6].At(j)))
						})),
					Case(
						"the boundary value of a descriptor is the sum of the shifted values of its alternatives",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							y := p.FixAs[Fun[Nat, Nat]]("y")
							inX := p.Assume()
							clauses := at(p, inX, x)
							p.Show(
								"as its alternatives say",
								By(clauses[7].At(y)))
						})),
					Case(
						"an alternative pays its volume within the allowance of its descriptor",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							clauses := at(p, given[0], x)
							p.Show(
								"as its alternatives say",
								By(given[1], clauses[8].At(j)))
						})),
					Case(
						"a vertex of the window of an alternative has heat at most K",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							u := p.FixAs[Nat]("u")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives",
								"u a vertex of its window")
							clauses := at(p, given[0], x)
							p.Show(
								"as its alternatives say",
								By(given[1], given[2], clauses[9].At(j, u)))
						})),
					Case(
						"the tables of the window of an alternative are within the wide width",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							given := p.Conjuncts(
								p.Assume(),
								"x is a descriptor",
								"j one of its alternatives")
							clauses := at(p, given[0], x)
							p.Show(
								"as its alternatives say",
								By(given[1], clauses[10].At(j)))
						})),
					Case(
						"the table of a new record is bounded at the width of its heat",
						Derive(func(p *Argument) {
							p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
							y := p.FixAs[Fun[Nat, Nat]]("y")
							placed := p.Conjuncts(
								record(p, p.Assume()),
								"its tag names a descriptor",
								"and one of its alternatives",
								"and it is a vertex of that window")
							x := p.TermAs[C]("fst(fst(r))")
							clauses := at(p, placed[0], x)
							p.Show(
								"as the alternatives of its descriptor say",
								By(placed[1], placed[2], clauses[11].At(p.TermAs[Nat]("snd(fst(r))"), p.TermAs[Nat]("snd(r)"), y)))
						})),
					Case(
						"the table of a new record has few states",
						Derive(func(p *Argument) {
							p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
							placed := p.Conjuncts(
								record(p, p.Assume()),
								"its tag names a descriptor",
								"and one of its alternatives",
								"and it is a vertex of that window")
							x := p.TermAs[C]("fst(fst(r))")
							clauses := at(p, placed[0], x)
							p.Show(
								"as the alternatives of its descriptor say",
								By(placed[1], placed[2], clauses[12].At(p.TermAs[Nat]("snd(fst(r))"), p.TermAs[Nat]("snd(r)"))))
						}))))
		}),
})}
