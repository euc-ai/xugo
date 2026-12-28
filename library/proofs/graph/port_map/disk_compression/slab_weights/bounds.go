package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabValueBounds — the values a round reads at the labellings of the stubs of a configuration
// of a deck with its catalog: whatever map φ(T) the labellings agree across, they number at most
// 2^(wide·2w·stubs), the value of a part and of each of its alternatives is at most 2^(factor·2w)
// in size, and the value of a part is the sum of the values of its alternatives scaled by 2 to
// their shifts. It is StubValueBounds at the parts of the configuration with tables of width
// wide·2w, read at the alternatives of the catalog Γ: a table of the deck is at most
// 2^((θ + 1)·2w) ≤ 2^(wide·2w) in size, a window has at most K vertices and an alternative at most
// 36 for each, and the new tables are within 2^(wide·2w).
var KitSlabValueBounds = kitSlabValueBoundsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabValueBounds",
	Key:  "prop_b3f6ef79227c703b",
	Reading: "R, t, β, θ, κ and g are the records of the deck with their terminals, bits, " +
		"heats, sockets and tables, and X₀ the descriptors: U(x), τ(x), b(x, i) for i < s(x) and " +
		"ρ(x, u) are the window, the port map, the stubs and the rows of x, and P(T) are the parts " +
		"of a configuration T at the input ι. Γ(x) are the alternatives of x: the alternative j < " +
		"Γ(x).count has the window Γ(x).window(j) with port map Γ(x).map(j), stubs Γ(x).stub(j), " +
		"tables Γ(x).table(j) and the exponent shift Γ(x).exponent(j). «labels» are the labellings " +
		"below 2^(wide·2w) of the stubs of the parts that agree across φ(T), which may be any map: " +
		"no bound reads it. «value» and «alternative» are the boundary values of the window of a " +
		"part and of the window of one of its alternatives at the labels of its stubs.",
	Build: family.Theorem(Statement{
		Binders: "∀K w n:num. " +
			"∀R:set(A). " +
			"∀t β θ:(A → num). " +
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
			"∀ι:(num → num). " +
			"∀φ:(set(A) → prod(C, num) → prod(C, num)).",
		Hypotheses: []string{
			"∀j:A. j ∈ R ⇒ θ(j) ≤ K",
			"∀r:A. ∀y:(num → num). r ∈ R ⇒ |g(r, y)| ≤ 2 ^ ((θ(r) + 1) * (2 * w))",
			"∀x:C. x ∈ X₀ ⇒ finite(U(x)) ∧ card(U(x)) ≤ K ∧ image(ρ(x), U(x)) ⊆ R",
			"∀y:(num → num). ∀T:set(A). T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ finite(P(T)) ∧ P(T) ⊆ X₀",
			"∀x:C. x ∈ X₀ ⇒ Γ(x).count ≤ 2 ^ (2 * (2 * w))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j)) ∧ card(Γ(x).window(j)) ≤ 36 * card(U(x))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    disk_tables_within(Γ(x).window(j), «wide»(K) * (2 * w), Γ(x).table(j))",
			"∀x:C. ∀y:(num → num). " +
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
				"            y))",
		},
		Conclusion: "(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    finite(«labels»(K, w, s, P(T), φ(T))) ∧ " +
			"    card(«labels»(K, w, s, P(T), φ(T))) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))) ∧ " +
			"(∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C. " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ ζ ∈ «labels»(K, w, s, P(T), φ(T)) ∧ x ∈ P(T) ⇒ " +
			"    |«value»(K, w, U, τ, s, b, ρ, g, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
			"    real_of_int(«value»(K, w, U, τ, s, b, ρ, g, ζ, x)) = " +
			"    Σ_{j<Γ(x).count} real_zpow(&2, Γ(x).exponent(j)) * " +
			"    real_of_int(«alternative»(K, w, s, Γ, ζ, x, j))) ∧ " +
			"(∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C. ∀j:num. " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ " +
			"    ζ ∈ «labels»(K, w, s, P(T), φ(T)) ∧ " +
			"    x ∈ P(T) ∧ " +
			"    j < Γ(x).count ⇒ " +
			"    |«alternative»(K, w, s, Γ, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w)))",
		Abbrev: Abbrev{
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
		},
	},
		func(
			a *Argument,
			K, w, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β, θ *Arrow[A, Nat],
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
			ι *Arrow[Nat, Nat],
			φ *Arrow2[Set[A], Prod[C, Nat], Prod[C, Nat]],
			heat, bounded, windows, sizes, counts, newWindows, within, expands Fact,
		) {
			atParts := a.Have(
				"at the parts of a configuration the values and the labellings are bounded",
				Statement{
					Binders:    "∀T:set(A).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, ι)"},
					Conclusion: "(∀ζ:(prod(C, num) → num). ∀x:C. " +
						"    x ∈ P(T) ⇒ " +
						"    |«value»(K, w, U, τ, s, b, ρ, g, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
						"    real_of_int(«value»(K, w, U, τ, s, b, ρ, g, ζ, x)) = " +
						"    Σ_{j<Γ(x).count} real_zpow(&2, Γ(x).exponent(j)) * " +
						"    real_of_int(«alternative»(K, w, s, Γ, ζ, x, j))) ∧ " +
						"(∀ζ:(prod(C, num) → num). ∀x:C. ∀j:num. " +
						"    x ∈ P(T) ∧ j < Γ(x).count ⇒ " +
						"    |«alternative»(K, w, s, Γ, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
						"finite(«labels»(K, w, s, P(T), φ(T))) ∧ " +
						"card(«labels»(K, w, s, P(T), φ(T))) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					config := p.Assume()
					cut := p.TermAs[Set[C]]("P(T)")
					width := p.TermAs[Nat]("«wide»(K) * (2 * w)")
					sized := p.Conjuncts(
						GroupPremises(config, sizes.At(ι, T)),
						"the parts of T are finitely many",
						"and they are descriptors")
					finiteParts, areDescriptors := sized[0], sized[1]
					partWindows := p.Have(
						"the window of a part is finite, of at most K vertices, with at most 2^(2·2w) alternatives",
						"∀c:C. c ∈ P(T) ⇒ finite(U(c)) ∧ card(U(c)) ≤ K ∧ Γ(c).count ≤ 2 ^ (2 * (2 * w))",
						Derive(func(q *Argument) {
							c := q.FixAs[C]("c")
							in := q.Assume()
							descriptor := q.Have(
								"a part is a descriptor",
								"c ∈ X₀",
								BySets(in, areDescriptors))
							q.Show(
								"as the deck and the catalog say",
								By(descriptor, windows.At(c), counts.At(c)))
						}))
					tables := p.Have(
						"a table of a part is at most 2^(wide·2w) in size",
						"∀c:C. ∀v:num. ∀z:(num → num). c ∈ P(T) ∧ v ∈ U(c) ⇒ |g(ρ(c, v), z)| ≤ 2 ^ («wide»(K) * (2 * w))",
						Derive(func(q *Argument) {
							c := q.FixAs[C]("c")
							v := q.FixAs[Nat]("v")
							z := q.FixAs[Fun[Nat, Nat]]("z")
							given := q.Assume()
							record := q.TermAs[A]("ρ(c, v)")
							descriptor := q.Have(
								"a part is a descriptor",
								"c ∈ X₀",
								BySets(given, areDescriptors))
							inDeck := q.Have(
								"the record at a vertex of its window is a record of the deck",
								"ρ(c, v) ∈ R",
								BySets(
									given,
									descriptor,
									windows.At(c),
									set_image.FunInImage.At(q.TermAs[Fun[Nat, A]]("ρ(c)"), q.TermAs[Set[Nat]]("U(c)"), v)))
							exponent := q.Have(
								"its heat is at most K",
								"(θ(ρ(c, v)) + 1) * (2 * w) ≤ «wide»(K) * (2 * w)",
								ByArith(inDeck, heat.At(record)))
							power := q.Have(
								"so the bound of its table is at most 2^(wide·2w)",
								"2 ^ ((θ(ρ(c, v)) + 1) * (2 * w)) ≤ 2 ^ («wide»(K) * (2 * w))",
								By(exponent, nat_order.PowTwoMonotone.At(q.TermAs[Nat]("(θ(ρ(c, v)) + 1) * (2 * w)"), width)))
							q.Show(
								"which bounds the table",
								ByArith(inDeck, power, bounded.At(record, z)))
						}))
					alternativeWindows := p.Have(
						"the window of an alternative is finite, of at most 36 vertices for each vertex of the part",
						Statement{
							Binders: "∀c:C. ∀k:num.",
							Hypotheses: []string{
								"c ∈ P(T)",
								"k < Γ(c).count",
							},
							Conclusion: "finite(Γ(c).window(k)) ∧ card(Γ(c).window(k)) ≤ 36 * card(U(c))",
						},
						Derive(func(q *Argument) {
							c := q.FixAs[C]("c")
							k := q.FixAs[Nat]("k")
							given := q.Assume()
							descriptor := q.Have(
								"a part is a descriptor",
								"c ∈ X₀",
								BySets(given, areDescriptors))
							q.Show(
								"whose alternatives' windows the catalog bounds",
								By(given, descriptor, newWindows.At(c, k)))
						}))
					alternativeTables := p.Have(
						"a table of an alternative is at most 2^(wide·2w) in size",
						Statement{
							Binders:    "∀c:C. ∀k v:num. ∀z:(num → num).",
							Hypotheses: []string{"c ∈ P(T)", "k < Γ(c).count", "v ∈ Γ(c).window(k)"},
							Conclusion: "|Γ(c).table(k, v, z)| ≤ 2 ^ («wide»(K) * (2 * w))",
						},
						Derive(func(q *Argument) {
							c := q.FixAs[C]("c")
							k := q.FixAs[Nat]("k")
							q.FixAs[Nat]("v")
							q.FixAs[Fun[Nat, Nat]]("z")
							given := q.Assume()
							descriptor := q.Have(
								"a part is a descriptor",
								"c ∈ X₀",
								BySets(given, areDescriptors))
							inside := q.Have(
								"the tables of its window are within 2^(wide·2w)",
								"disk_tables_within(Γ(c).window(k), «wide»(K) * (2 * w), Γ(c).table(k))",
								By(given, descriptor, within.At(c, k)))
							q.Show(
								"at every word",
								By(given, inside, disk_value.DiskTablesWithinDef))
						}))
					expansion := p.Have(
						"the boundary value of a part is the scaled sum of its alternatives' boundary values",
						Statement{
							Binders:    "∀c:C. ∀z:(num → num).",
							Hypotheses: []string{"c ∈ P(T)"},
							Conclusion: "real_of_int( " +
								"    disk_boundary_value(U(c), τ(c), s(c), b(c), «wide»(K) * (2 * w), λv:num. g(ρ(c, v)), z)) = " +
								"Σ_{k<Γ(c).count} real_zpow(&2, Γ(c).exponent(k)) * " +
								"real_of_int(disk_boundary_value(Γ(c).window(k), " +
								"        Γ(c).map(k), " +
								"        s(c), " +
								"        Γ(c).stub(k), " +
								"        «wide»(K) * (2 * w), " +
								"        Γ(c).table(k), " +
								"        z))",
						},
						Derive(func(q *Argument) {
							c := q.FixAs[C]("c")
							z := q.FixAs[Fun[Nat, Nat]]("z")
							in := q.Assume()
							descriptor := q.Have(
								"a part is a descriptor",
								"c ∈ X₀",
								BySets(in, areDescriptors))
							q.Show(
								"as the catalog expands it",
								By(descriptor, expands.At(c, z)))
						}))
					stubBounds := p.Simplified(
						At(
							kit_deck.StubValueBounds,
							K,
							w,
							width,
							cut,
							U,
							τ,
							s,
							b,
							ρ,
							g,
							p.TermAs[Fun[C, Nat]]("λx:C. Γ(x).count"),
							p.TermAs[Fun[Prod[C, Nat], Set[Nat]]]("λv:prod(C, num). Γ(fst(v)).window(snd(v))"),
							p.TermAs[Fun2[Prod[C, Nat], Prod[Nat, Nat], Prod[Nat, Nat]]](
								"λv:prod(C, num). Γ(fst(v)).map(snd(v))"),
							p.TermAs[Fun2[Prod[C, Nat], Nat, Prod[Nat, Nat]]]("λv:prod(C, num). Γ(fst(v)).stub(snd(v))"),
							p.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat], Int]]("«new table»"),
							p.TermAs[Fun2[C, Nat, Int]]("λx:C. λj:num. Γ(x).exponent(j)"),
							p.TermAs[Fun[Prod[C, Nat], Prod[C, Nat]]]("φ(T)")),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd))
					p.Show(
						"StubValueBounds at the parts of T and the alternatives Γ, with tables of width wide·2w",
						By(
							finiteParts,
							nat_order.LessEqRefl.At(width),
							partWindows,
							tables,
							alternativeWindows,
							alternativeTables,
							expansion,
							stubBounds))
				}))
			labellings := a.Have(
				"the labellings of the stubs of a configuration are few",
				Statement{
					Binders:    "∀T:set(A).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, ι)"},
					Conclusion: "finite(«labels»(K, w, s, P(T), φ(T))) ∧ " +
						"card(«labels»(K, w, s, P(T), φ(T))) ≤ 2 ^ («wide»(K) * (2 * w) * Σ_{x∈P(T)} s(x))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					given := p.Assume()
					p.Show(
						"as StubValueBounds counts them",
						By(given, atParts.At(T)))
				}))
			values := a.Have(
				"the value of a part is bounded and expands in the values of its alternatives",
				Statement{
					Binders: "∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C.",
					Hypotheses: []string{
						"T ∈ disk_configurations(R, n, t, β, κ, ι)",
						"ζ ∈ «labels»(K, w, s, P(T), φ(T))",
						"x ∈ P(T)",
					},
					Conclusion: "|«value»(K, w, U, τ, s, b, ρ, g, ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
						"real_of_int(«value»(K, w, U, τ, s, b, ρ, g, ζ, x)) = " +
						"Σ_{j<Γ(x).count} real_zpow(&2, Γ(x).exponent(j)) * " +
						"real_of_int(«alternative»(K, w, s, Γ, ζ, x, j))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					ζ := p.FixAs[Fun[Prod[C, Nat], Nat]]("ζ")
					x := p.FixAs[C]("x")
					given := p.Assume()
					bounded := p.Conjuncts(
						GroupPremises(given, atParts.At(T)),
						"the value of a part is bounded and expands in its alternatives' values",
						"the value of an alternative is bounded",
						"the labellings are finitely many",
						"at most 2^(wide·2w·stubs) of them")
					partValues := bounded[0]
					p.Show(
						"at the labelling ζ and the part x",
						By(given, partValues.At(ζ, x)))
				}))
			alternatives := a.Have(
				"the value of an alternative is bounded",
				Statement{
					Binders: "∀T:set(A). ∀ζ:(prod(C, num) → num). ∀x:C. ∀j:num.",
					Hypotheses: []string{
						"T ∈ disk_configurations(R, n, t, β, κ, ι)",
						"ζ ∈ «labels»(K, w, s, P(T), φ(T))",
						"x ∈ P(T)",
						"j < Γ(x).count",
					},
					Conclusion: "|«alternative»(K, w, s, Γ, ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					ζ := p.FixAs[Fun[Prod[C, Nat], Nat]]("ζ")
					x := p.FixAs[C]("x")
					j := p.FixAs[Nat]("j")
					given := p.Assume()
					bounded := p.Conjuncts(
						GroupPremises(given, atParts.At(T)),
						"the value of a part is bounded and expands in its alternatives' values",
						"the value of an alternative is bounded",
						"the labellings are finitely many",
						"at most 2^(wide·2w·stubs) of them")
					alternativeValues := bounded[1]
					p.Show(
						"at the labelling ζ, the part x and its alternative j",
						By(given, alternativeValues.At(ζ, x, j)))
				}))
			a.Show(
				"the three bounds at every configuration",
				By(labellings, values, alternatives))
		}),
})}
