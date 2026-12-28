package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// DescriptorWindowClauses — the windows of descriptors, clause by clause: when the window of every
// descriptor x is a nonempty window of records listing records of R one-to-one, it is a connected
// window of its port map on finitely many vertices, a dart of it that is no stub is joined to one
// carrying the reversed socket, and no port of it carries the reverse of the socket of a stub. Each
// is a clause of the window of records at x (DiskWindowDef), finiteness that of the port map.
var DescriptorWindowClauses = descriptorWindowClausesThm{family.Add(registry.ProofEntry{
	Name: "DescriptorWindowClauses",
	Key:  "prop_ebb817f895d74c12",
	Reading: "R are the records, with the socket κ(j, p) at the port p " +
		"< 4, and X₀ the descriptors: U(x), τ(x), b(x, i) for i < s(x) and " +
		"ρ(x, u) are the window, the port map, the stubs and the rows of x.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A).",
		Hypotheses: []string{
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
		},
		Conclusion: "(∀x:C. " +
			"    x ∈ X₀ ⇒ " +
			"    U(x) ≠ ∅ ∧ " +
			"    port_window(U(x), τ(x), s(x), b(x)) ∧ " +
			"    graph_connected(U(x), port_simple(τ(x))) ∧ " +
			"    finite(U(x)) ∧ " +
			"    injective_on(U(x), ρ(x)) ∧ " +
			"    image(ρ(x), U(x)) ⊆ R) ∧ " +
			"(∀x:C. ∀δ:prod(num, num). " +
			"    x ∈ X₀ ∧ δ ∈ port_darts(U(x)) ∧ δ ∉ port_boundary(s(x), b(x)) ⇒ " +
			"    κ(ρ(x, fst(τ(x, δ))), snd(τ(x, δ))) = pair_swap(κ(ρ(x, fst(δ)), snd(δ)))) ∧ " +
			"(∀x:C. ∀i u p:num. " +
			"    x ∈ X₀ ∧ i < s(x) ∧ u ∈ U(x) ∧ p < 4 ⇒ " +
			"    κ(ρ(x, u), p) ≠ pair_swap(κ(ρ(x, fst(b(x, i))), snd(b(x, i)))))",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			windows Fact,
		) {
			window := func(p *Argument) any {
				return knit_window.DiskWindowDef.At(
					p.TermAs[Set[Nat]]("U(x)"),
					p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
					p.TermAs[Nat]("s(x)"),
					p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
					p.TermAs[Fun[Nat, A]]("ρ(x)"),
					κ)
			}
			a.Show(
				"the three clauses of the windows",
				SplitConjAll(
					Case(
						"a window of the port map, connected, on finitely many vertices",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							in := p.Assume()
							p.Show(
								"its window says so, and a port map lives on a finite set",
								By(in, windows.At(x), window(p), port_map.PortWindowDef, port_map.PortMapFinite))
						})),
					Case(
						"off its stubs a window joins its records along reversed sockets",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							p.FixAs[Prod[Nat, Nat]]("δ")
							given := p.Assume()
							p.Show(
								"its window says so",
								By(given, windows.At(x), window(p)))
						})),
					Case(
						"no port of a window carries the reverse of the socket of one of its stubs",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							p.FixAs[Nat]("i")
							p.FixAs[Nat]("u")
							p.FixAs[Nat]("p")
							given := p.Assume()
							p.Show(
								"its window says so",
								By(given, windows.At(x), window(p)))
						}))))
		}),
})}
