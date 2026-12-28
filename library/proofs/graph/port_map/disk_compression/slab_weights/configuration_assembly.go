package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationAssembly — a configuration of a deck cut into descriptors is assembled from the
// windows of its parts: some port map σ on a vertex set V listing the configuration T by f joins
// its records along reversed sockets that are one-to-one on the darts, and V is cut by q into the
// parts P(T), each laid out by π one-to-one onto its window, so that σ inside a part is the
// window's map and a dart leaves its part exactly when it lies over a stub. The parts of T are
// finitely many descriptors with disjoint records whose windows cover T, and the records of T
// balance with one root: WindowsAssembly at the parts of T.
var ConfigurationAssembly = configurationAssemblyThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationAssembly",
	Key:  "prop_2483393975ee9a90",
	Reading: "R, t, β and κ are the records of a deck with their terminals, bits and sockets, " +
		"n the number of terminals, and X₀ its descriptors: U(x), τ(x), b(x, i) for i < s(x) and " +
		"ρ(x, u) are the window, the port map, the stubs and the rows of x. P(Q) are the parts of " +
		"a configuration Q, the one set of descriptors with disjoint records whose windows cover " +
		"Q, and T is a configuration at the input ι. Of the assembly, f(v) is the record at the " +
		"vertex v, q(v) its part and π(v) the vertex of the window of that part that v is laid on.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀ι:(num → num). " +
			"∀T:set(A).",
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
			"∀y:(num → num). ∀Q:set(A). " +
				"    Q ∈ disk_configurations(R, n, t, β, κ, y) ⇒ " +
				"    ∀G:set(C). " +
				"        G ⊆ X₀ ∧ " +
				"        (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
				"        ⋃image(λx:C. image(ρ(x), U(x)), G) = Q ⇔ " +
				"        G = P(Q)",
			"∀y:(num → num). ∀Q:set(A). " +
				"    Q ∈ disk_configurations(R, n, t, β, κ, y) ⇒ Q ⊆ R ∧ finite(P(Q)) ∧ P(Q) ⊆ X₀",
			"T ∈ disk_configurations(R, n, t, β, κ, ι)",
		},
		Conclusion: "∃V:set(num). " +
			"∃f:(num → A). " +
			"∃σ:(prod(num, num) → prod(num, num)). " +
			"∃q:(num → C). " +
			"∃π:(num → num). " +
			"    disk_window_assembly(κ, U, τ, s, b, ρ, P(T), T, V, f, σ, q, π)",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			ι *Arrow[Nat, Nat],
			T *Expr[Set[A]],
			knit, descriptors, inside, unreversed, parts, sizes, config Fact,
		) {
			cut := a.TermAs[Set[C]]("P(T)")
			covering := a.Have(
				"the parts of T are descriptors with disjoint records whose windows cover T",
				"P(T) ⊆ X₀ ∧ "+
					"(∀x z:C. x ∈ P(T) ∧ z ∈ P(T) ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ "+
					"⋃image(λx:C. image(ρ(x), U(x)), P(T)) = T",
				By(config, parts.At(ι, T, cut)))
			finite := a.Have(
				"and they are finitely many",
				"finite(P(T))",
				By(config, sizes.At(ι, T)))
			balanced := a.Have(
				"the records of T balance, with one root",
				"disk_balanced(T, κ, λj:A. 1) ∧ card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
				BySets(config))
			a.Show(
				"so T is assembled from the windows of its parts",
				By(
					knit,
					descriptors,
					inside,
					unreversed,
					finite,
					covering,
					balanced,
					At(WindowsAssembly, R, n, t, κ, X0, U, τ, s, b, ρ, T, cut)))
		}),
})}
