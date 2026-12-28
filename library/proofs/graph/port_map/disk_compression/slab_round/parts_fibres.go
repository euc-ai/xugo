package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPartsFibres — the configurations of new records lie over those of the deck, in fibres that are
// expansions: at one input, a configuration S of new records covers a configuration of the deck, and the
// configurations covering a configuration T are the expansions of the choices of one alternative for
// each part of T, one for each choice. The first is CatalogBack; the second is CatalogConfigurations at
// the parts P(T), which are the one way to cut T into disjoint descriptors.
var KitSlabPartsFibres = kitSlabPartsFibresThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPartsFibres",
	Key:  "prop_53c2fddc8ef586e4",
	Reading: "R are the records of the deck, with terminals t (0 for none), bits β and numeric " +
		"sockets κ(j, p) at the ports p < 4; n is the number of terminals. X₀ are the descriptors: " +
		"U(x), τ(x), b(x, i) for i < s(x) and ρ(x, u) are the window, the port map, the stubs and " +
		"the rows of x, and P(T) are the parts of a configuration T. Γ catalogs the alternatives " +
		"of the descriptors; the vertex u of the window of the alternative j of x is the new " +
		"record ((x, j), u), with terminal «new terminal», bit «new bit» and sockets «new socket». " +
		"ι is the input. «back» sends a set of new records to the rows of its descriptors, and " +
		"«expand» a choice of alternatives to the new records of the chosen windows.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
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
			"∀ι:(num → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀δ:prod(num, num). " +
				"    x ∈ X₀ ∧ δ ∈ port_darts(U(x)) ∧ δ ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, δ))), snd(τ(x, δ))) = pair_swap(κ(ρ(x, fst(δ)), snd(δ)))",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    ∀G:set(C). " +
				"        G ⊆ X₀ ∧ " +
				"        (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
				"        ⋃image(λx:C. image(ρ(x), U(x)), G) = T ⇔ " +
				"        G = P(T)",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
		},
		Conclusion: "(∀S:set(prod(prod(C, num), num)). " +
			"    S ∈ " +
			"    disk_configurations(disk_catalog_records(X₀, Γ), " +
			"        n, " +
			"        «new terminal», " +
			"        «new bit», " +
			"        «new socket», " +
			"        ι) ⇒ " +
			"    «back»(U, ρ, S) ∈ disk_configurations(R, n, t, β, κ, ι)) ∧ " +
			"(∀T:set(A). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ⇒ " +
			"    {S:set(prod(prod(C, num), num)) | " +
			"        S ∈ " +
			"        disk_configurations(disk_catalog_records(X₀, Γ), " +
			"            n, " +
			"            «new terminal», " +
			"            «new bit», " +
			"            «new socket», " +
			"            ι) ∧ " +
			"        «back»(U, ρ, S) = T} = " +
			"    image(«expand»(P(T)), «choices»(P(T))) ∧ " +
			"    injective_on(«choices»(P(T)), «expand»(P(T))))",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λU:(C → set(num)). λρ:(C → num → A). λx:C. image(ρ(x), U(x))"},
			{Name: "expand", Text: "λG:set(C). λz:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ G ∧ snd(fst(r)) = z(fst(fst(r)))}"},
			{Name: "choices", Text: "λG:set(C). indexed_functions(G, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "back", Text: "λU:(C → set(num)). λρ:(C → num → A). λS:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(U, ρ, fst(fst(r))), S)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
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
			knit, finiteR, finiteX, descriptors, inside, unique, catalog Fact,
		) {
			a.Show(
				"the map «back» lands in the configurations of the deck, and its fibres are expansions",
				SplitConj(
					Case(
						"a configuration of new records covers a configuration of the deck",
						Derive(func(p *Argument) {
							S := p.FixAs[Set[Prod[Prod[C, Nat], Nat]]]("S")
							configured := p.Assume()
							p.Show(
								"the old records its windows place form a configuration",
								By(
									knit,
									finiteR,
									finiteX,
									descriptors,
									inside,
									catalog,
									configured,
									At(knit_catalog.CatalogBack, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, ι, S)))
						})),
					Case(
						"the configurations over T are the expansions of the choices of alternatives of its parts",
						Derive(func(p *Argument) {
							T := p.FixAs[Set[A]]("T")
							configured := p.Assume()
							decomposition := p.Simplified(GroupPremises(configured, unique.At(ι, T)))
							p.Show(
								"the parts P(T) being the one way to cut T into disjoint descriptors",
								By(
									knit,
									finiteR,
									finiteX,
									descriptors,
									inside,
									catalog,
									configured,
									decomposition,
									At(knit_catalog.CatalogConfigurations, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, ι, T, P.Apply(T))))
						}))))
		}),
})}
