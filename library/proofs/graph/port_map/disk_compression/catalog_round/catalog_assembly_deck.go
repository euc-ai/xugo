package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckAlternatives — the alternatives of every descriptor of a deck that is ready at width w,
// chosen at once: a catalog Γ of descriptors to alternatives, Γ(x) a set of alternatives of x
// (disk_alternatives_of) at the marks, bits, tables and heats of its records. The record at a vertex
// of a descriptor is a record of the deck, so a descriptor with the marks, tables and heats of its
// records satisfies DescriptorAlternatives' hypotheses; Γ is one choice of its alternatives at every
// descriptor.
var DeckAlternatives = deckAlternativesThm{family.Add(registry.ProofEntry{
	Name: "DeckAlternatives",
	Key:  "prop_e3f108a0d37ba799",
	Reading: "R is the set of records of the old deck, with terminal marks t, observed " +
		"bits β, tables g and heats θ; a descriptor x of X₀ has the window U(x) with port " +
		"map τ(x) and stubs b(x, i), i < s(x), and its vertex u carries the record ρ(x, " +
		"u). Γ(x) holds the alternatives of x: their number, windows, port maps, stubs and " +
		"exponents, and at a vertex of an alternative its mark, bit, table and heat. W, M, " +
		"the states of a table and the constants are as in DescriptorAlternatives.",
	Build: family.Theorem(Statement{
		Binders: "∀K M a W w:num. " +
			"∀R:set(A). " +
			"∀t β:(A → num). " +
			"∀g:(A → (num → num) → int). " +
			"∀θ:(A → num). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A).",
		Hypotheses: []string{
			"W ≤ 2 * w",
			"disk_patch_expands(K, M, «low»(a, K, M), «high»(a, K, M), W)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ port_window(U(x), τ(x), s(x), b(x)) ∧ graph_connected(U(x), port_simple(τ(x)))",
			"∀x:C. x ∈ X₀ ⇒ card(U(x)) ≤ K ∧ «rows»(x) ⊆ R",
			"∀x:C. x ∈ X₀ ∧ (∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ⇒ 0 < s(x)",
			"∀r:A. r ∈ R ⇒ θ(r) ≤ K",
			"∀r:A. ∀y:(num → num). r ∈ R ⇒ |g(r, y)| ≤ 2 ^ ((θ(r) + 1) * (2 * w))",
			"∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ p < 4 ∧ 2 ^ ((K + 1) * (2 * w)) ≤ y(p) ⇒ g(r, y) = 0",
			"∀r:A. ∀y:(num → num). ∀p:num. r ∈ R ∧ θ(r) = 0 ∧ p < 4 ∧ 2 ^ (2 * w) ≤ y(p) ⇒ g(r, y) = 0",
			"∀r:A. r ∈ R ⇒ finite(«states»(g(r))) ∧ card(«states»(g(r))) ≤ 2 ^ ((θ(r) + 1) * w)",
		},
		Conclusion: "∃Γ:(C → disk_alternatives(B)). ∀x:C. x ∈ X₀ ⇒ «alternatives»(x, Γ(x))",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "alternatives", Text: "λx:C. λΛ:disk_alternatives(B). " +
				"    disk_alternatives_of(K, " +
				"        M, " +
				"        a, " +
				"        w, " +
				"        U(x), " +
				"        τ(x), " +
				"        s(x), " +
				"        b(x), " +
				"        λu:num. t(ρ(x, u)), " +
				"        λu:num. β(ρ(x, u)), " +
				"        λu:num. g(ρ(x, u)), " +
				"        λu:num. θ(ρ(x, u)), " +
				"        Λ)"},
		},
	},
		func(
			arg *Argument,
			K, M, a, W, w *Expr[Nat],
			R *Expr[Set[A]],
			t, β *Arrow[A, Nat],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			θ *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			past, patch, descriptors, small, stubUnlessTerminal, heats, bounded, vanishing, coldVanishing, states Fact,
		) {
			inDeck := arg.Have(
				"the record at a vertex of a descriptor is a record of the deck",
				"∀x:C. ∀u:num. x ∈ X₀ ∧ u ∈ U(x) ⇒ ρ(x, u) ∈ R",
				BySets(small))
			each := arg.Have(
				"each descriptor has its alternatives",
				"∀x:C. x ∈ X₀ ⇒ ∃Λ:disk_alternatives(B). «alternatives»(x, Λ)",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					inX := p.Assume()
					stub := p.Have(
						"a descriptor without a terminal has a stub",
						"(∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ⇒ 0 < s(x)",
						By(inX, stubUnlessTerminal))
					hot := p.Have(
						"the heats of its records are at most K",
						"∀u:num. u ∈ U(x) ⇒ θ(ρ(x, u)) ≤ K",
						By(inX, inDeck, heats))
					graded := p.Have(
						"their tables are bounded at the width of their heat",
						"∀u:num. ∀y:(num → num). u ∈ U(x) ⇒ |g(ρ(x, u), y)| ≤ 2 ^ ((θ(ρ(x, u)) + 1) * (2 * w))",
						By(inX, inDeck, bounded))
					vanish := p.Have(
						"vanish at a label from 2^((K + 1)·2w) on",
						Statement{
							Binders: "∀u:num. ∀y:(num → num). ∀p:num.",
							Hypotheses: []string{
								"u ∈ U(x)",
								"p < 4",
								"2 ^ ((K + 1) * (2 * w)) ≤ y(p)",
							},
							Conclusion: "g(ρ(x, u), y) = 0",
						},
						By(inX, inDeck, vanishing))
					coldVanish := p.Have(
						"and at heat 0 from 2^(2w) on",
						Statement{
							Binders: "∀u:num. ∀y:(num → num). ∀p:num.",
							Hypotheses: []string{
								"u ∈ U(x)",
								"θ(ρ(x, u)) = 0",
								"p < 4",
								"2 ^ (2 * w) ≤ y(p)",
							},
							Conclusion: "g(ρ(x, u), y) = 0",
						},
						By(inX, inDeck, coldVanishing))
					counted := p.Have(
						"and have the states their heat allows",
						Statement{
							Binders: "∀u:num.",
							Hypotheses: []string{
								"u ∈ U(x)",
							},
							Conclusion: "finite(«states»(g(ρ(x, u)))) ∧ " +
								"card(«states»(g(ρ(x, u)))) ≤ 2 ^ ((θ(ρ(x, u)) + 1) * w)",
						},
						By(inX, inDeck, states))
					p.Show(
						"so its window, with the marks, bits, tables and heats of its records, has alternatives",
						By(
							inX,
							past,
							patch,
							descriptors.At(x),
							small.At(x),
							stub,
							hot,
							graded,
							vanish,
							coldVanish,
							counted,
							At(
								DescriptorAlternatives,
								K,
								M,
								a,
								W,
								w,
								U.Apply(x),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
								s.Apply(x),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
								p.TermAs[Fun[Nat, Nat]]("λu:num. t(ρ(x, u))"),
								p.TermAs[Fun[Nat, Nat]]("λu:num. β(ρ(x, u))"),
								p.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λu:num. g(ρ(x, u))"),
								p.TermAs[Fun[Nat, Nat]]("λu:num. θ(ρ(x, u))"))))
				}))
			arg.Show(
				"so the alternatives of every descriptor are chosen at once",
				By(each))
		}),
})}
