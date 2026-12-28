package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPairing — the stubs of the parts of every configuration of a deck cut into descriptors
// are paired with reversed sockets: for each configuration T at the input ι some map φ(T) sends
// every stub of a part of T to a stub of a part of T whose socket is the reverse of its own. The
// configuration is assembled from the windows of its parts (ConfigurationAssembly), and an
// assembly cut into windows pairs their stubs (AssemblyStubPairing); one pairing is chosen for
// every configuration.
var KitSlabPairing = kitSlabPairingThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPairing",
	Key:  "prop_1e6393e4e82bd6e8",
	Reading: "R, t, β and κ are the records of a deck with their terminals, bits and numeric " +
		"sockets, n the number of terminals, and X₀ its descriptors: U(x), τ(x), b(x, i) for i < s(x) " +
		"and ρ(x, u) are the window, the port map, the stubs and the rows of x, and P(T) are the parts " +
		"of a configuration T. The hypotheses are the clauses of the deck that the pairing reads. " +
		"«stubs»(s, G) are the pairs (x, i) of a descriptor x of G and the index i < s(x) of one of " +
		"its stubs, and «stub socket»(v) is the socket of the stub v; the input ι is any, bits or not.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀β:(A → num). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀δ:prod(num, num). " +
				"    x ∈ X₀ ∧ δ ∈ port_darts(U(x)) ∧ δ ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, δ))), snd(τ(x, δ))) = pair_swap(κ(ρ(x, fst(δ)), snd(δ)))",
			"∀x:C. ∀i u p:num. " +
				"    x ∈ X₀ ∧ i < s(x) ∧ u ∈ U(x) ∧ p < 4 ⇒ " +
				"    κ(ρ(x, u), p) ≠ pair_swap(κ(ρ(x, fst(b(x, i))), snd(b(x, i))))",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    ∀G:set(C). " +
				"        G ⊆ X₀ ∧ " +
				"        (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
				"        ⋃image(λx:C. image(ρ(x), U(x)), G) = T ⇔ " +
				"        G = P(T)",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ disk_configurations(R, n, t, β, κ, y) ⇒ T ⊆ R ∧ finite(P(T)) ∧ P(T) ⊆ X₀",
		},
		Conclusion: "∃φ:(set(A) → prod(C, num) → prod(C, num)). ∀T:set(A). ∀v:prod(C, num). " +
			"    T ∈ disk_configurations(R, n, t, β, κ, ι) ∧ v ∈ «stubs»(s, P(T)) ⇒ " +
			"    φ(T, v) ∈ «stubs»(s, P(T)) ∧ " +
			"    «stub socket»(κ, b, ρ, φ(T, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
		Abbrev: Abbrev{
			{Name: "stubs", Text: "λs:(C → num). λG:set(C). " +
				"    {v:prod(C, num) | fst(v) ∈ G ∧ snd(v) < s(fst(v))}"},
			{Name: "stub socket", Text: "λκ:(A → num → prod(num, num)). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λv:prod(C, num). " +
				"    κ(ρ(fst(v), fst(b(fst(v), snd(v)))), snd(b(fst(v), snd(v))))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			ι *Arrow[Nat, Nat],
			knit, descriptors, inside, unreversed, parts, sizes Fact,
		) {
			each := a.Have(
				"the stubs of the parts of a configuration are paired with reversed sockets",
				Statement{
					Binders:    "∀T:set(A).",
					Hypotheses: []string{"T ∈ disk_configurations(R, n, t, β, κ, ι)"},
					Conclusion: "∃ψ:(prod(C, num) → prod(C, num)). ∀v:prod(C, num). " +
						"    v ∈ «stubs»(s, P(T)) ⇒ " +
						"    ψ(v) ∈ «stubs»(s, P(T)) ∧ «stub socket»(κ, b, ρ, ψ(v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
				},
				Derive(func(p *Argument) {
					T := p.FixAs[Set[A]]("T")
					config := p.Assume()
					cut := p.TermAs[Set[C]]("P(T)")
					descriptorParts := p.Have(
						"the parts of T are descriptors",
						"P(T) ⊆ X₀",
						By(config, sizes.At(ι, T)))
					V, f, σ, q, π, assembly := p.Obtain5As[Set[Nat], Fun[Nat, A], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, C], Fun[Nat, Nat]](
						"T is assembled from the windows of its parts",
						"∃V:set(num). ∃f:(num → A). ∃σ:(prod(num, num) → prod(num, num)). ∃q:(num → C). ∃π:(num → num). "+
							"    disk_window_assembly(κ, U, τ, s, b, ρ, P(T), T, V, f, σ, q, π)",
						By(
							knit,
							descriptors,
							inside,
							unreversed,
							parts,
							sizes,
							config,
							At(ConfigurationAssembly, R, n, t, β, κ, X0, U, τ, s, b, ρ, P, ι, T)))
					windows := p.Have(
						"the stubs of a part are open darts of its window",
						"∀i:C. i ∈ P(T) ⇒ port_boundary(s(i), b(i)) ⊆ port_open(U(i), τ(i))",
						Derive(func(w *Argument) {
							i := w.FixAs[C]("i")
							in := w.Assume()
							descriptor := w.Have(
								"a part is a descriptor",
								"i ∈ X₀",
								BySets(in, descriptorParts))
							w.Show(
								"as its descriptor's window says",
								By(
									descriptor,
									descriptors.At(i),
									port_map.PortWindowDef.At(
										w.TermAs[Set[Nat]]("U(i)"),
										w.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)"),
										w.TermAs[Nat]("s(i)"),
										w.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(i)"))))
						}))
					p.Show(
						"an assembly cut into windows pairs their stubs",
						By(assembly, windows, At(AssemblyStubPairing, κ, U, τ, s, b, ρ, cut, T, V, f, σ, q, π)))
				}))
			a.Show(
				"choose a pairing for every configuration",
				By(each))
		}),
})}
