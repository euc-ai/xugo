package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabConfigurationWeight — the weight of a configuration of a deck with its full records is
// a sum over the labellings of the stubs of its parts: when φ(T) pairs the stubs of the parts of
// every configuration T with reversed sockets, the sum, over the sets of full records lying one
// above each record of T whose sockets balance, of the products of their weights is the sum, over
// the labellings below 2^(wide·2w) of the stubs that agree across φ(T), of the products of the
// boundary values of the windows of the parts at the labels of their stubs. The configuration is
// assembled from the windows of its parts (ConfigurationAssembly), and StubLabelWeight reads its
// weight at that assembly: a full record lies above its first component, carries the labels ℓ,
// below 2^((K + 1)·2w) ≤ 2^(wide·2w), and weighs ω at its second component, the tables being the
// total weights of the full records.
var KitSlabConfigurationWeight = kitSlabConfigurationWeightThm{family.Add(registry.ProofEntry{
	Name: "KitSlabConfigurationWeight",
	Key:  "prop_97e30a300b3b8327",
	Reading: "R, t, β, κ and g are the records of a deck with their terminals, bits, numeric " +
		"sockets and tables, n the number of terminals, and X₀ its descriptors: U(x), τ(x), b(x, i) " +
		"for i < s(x) and ρ(x, u) are the window, the port map, the stubs and the rows of x, and P(Q) " +
		"are the parts of a configuration Q. F holds the full records, pairs of a record and a " +
		"number, with the label ℓ(q, p) at port p and the weight ω(snd(q)); the table g(r), read at a " +
		"word vanishing at the self-reversed ports of r, is the total weight of the full records over " +
		"r that carry the word at the other ports. «old above» are the sets of full records lying one " +
		"above each record of a set whose sockets, each beside its label, balance; «labels» are the " +
		"labellings below 2^(wide·2w) of the stubs of the parts that agree across the pairing φ(T), " +
		"and «value» is the boundary value of the window of a part at the labels of its stubs.",
	Build: family.Theorem(Statement{
		Binders: "∀K:num. " +
			"∀w:num. " +
			"∀n:num. " +
			"∀R:set(A). " +
			"∀t:(A → num). " +
			"∀β:(A → num). " +
			"∀κ:(A → num → prod(num, num)). " +
			"∀g:(A → (num → num) → int). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:(set(A) → set(C)). " +
			"∀F:set(prod(A, num)). " +
			"∀ℓ:(prod(A, num) → num → num). " +
			"∀ω:(num → int). " +
			"∀ι:(num → num). " +
			"∀φ:(set(A) → prod(C, num) → prod(C, num)). " +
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
			"finite(F)",
			"∀q:prod(A, num). ∀p:num. q ∈ F ∧ p < 4 ⇒ ℓ(q, p) < 2 ^ ((K + 1) * (2 * w))",
			"∀r:A. ∀y:(num → num). " +
				"    (∀p:num. p < 4 ∧ κ(r, p) = pair_swap(κ(r, p)) ⇒ y(p) = 0) ⇒ " +
				"    g(r, y) = " +
				"    Σ_{j∈{j:prod(A, num) | j ∈ F ∧ fst(j) = r ∧ (∀p:num. p < 4 ∧ ¬(κ(r, p) = pair_swap(κ(r, p))) ⇒ ℓ(j, p) = y(p))}} ω(snd(j))",
			"∀Q:set(A). ∀v:prod(C, num). " +
				"    Q ∈ disk_configurations(R, n, t, β, κ, ι) ∧ v ∈ «stubs»(s, P(Q)) ⇒ " +
				"    φ(Q, v) ∈ «stubs»(s, P(Q)) ∧ " +
				"    «stub socket»(κ, b, ρ, φ(Q, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
			"T ∈ disk_configurations(R, n, t, β, κ, ι)",
		},
		Conclusion: "Σ_{S∈«old above»(κ, F, ℓ, T)} (Π_{q∈S} ω(snd(q))) = " +
			"Σ_{ζ∈«labels»(K, w, s, P(T), φ(T))} Π_{x∈P(T)} «value»(K, w, U, τ, s, b, ρ, g, ζ, x)",
		Abbrev: Abbrev{
			{Name: "old above", Text: "λκ:(A → num → prod(num, num)). " +
				"λF:set(prod(A, num)). " +
				"λℓ:(prod(A, num) → num → num). " +
				"λT:set(A). " +
				"    disk_lifts(F, fst, λj:prod(A, num). λp:num. socket_label(κ(fst(j), p), ℓ(j, p)), T)"},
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
			{Name: "stub socket", Text: "λκ:(A → num → prod(num, num)). " +
				"λb:(C → num → prod(num, num)). " +
				"λρ:(C → num → A). " +
				"λv:prod(C, num). " +
				"    κ(ρ(fst(v), fst(b(fst(v), snd(v)))), snd(b(fst(v), snd(v))))"},
		},
	},
		func(
			a *Argument,
			K, w, n *Expr[Nat],
			R *Expr[Set[A]],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Arrow[Set[A], Set[C]],
			F *Expr[Set[Prod[A, Nat]]],
			ℓ *Arrow2[Prod[A, Nat], Nat, Nat],
			ω *Arrow[Nat, Int],
			ι *Arrow[Nat, Nat],
			φ *Arrow2[Set[A], Prod[C, Nat], Prod[C, Nat]],
			T *Expr[Set[A]],
			knit, descriptors, inside, unreversed, parts, sizes, finiteF, labelled, tables, pairing, config Fact,
		) {
			cut := a.TermAs[Set[C]]("P(T)")
			width := a.TermAs[Nat]("«wide»(K) * (2 * w)")
			descriptorParts := a.Have(
				"the parts of T are descriptors",
				"P(T) ⊆ X₀",
				By(config, sizes.At(ι, T)))
			V, f, σ, q, π, assembly := a.Obtain5As[Set[Nat], Fun[Nat, A], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, C], Fun[Nat, Nat]](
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
			wideLabels := a.Have(
				"a label of a full record is below 2^(wide·2w)",
				"∀j:prod(A, num). ∀p:num. j ∈ F ∧ p < 4 ⇒ ℓ(j, p) < 2 ^ («wide»(K) * (2 * w))",
				Derive(func(c *Argument) {
					j := c.FixAs[Prod[A, Nat]]("j")
					port := c.FixAs[Nat]("p")
					given := c.Assume()
					exponent := c.Have(
						"K + 1 is at most wide",
						"(K + 1) * (2 * w) ≤ «wide»(K) * (2 * w)",
						ByArith())
					power := c.Have(
						"so 2^((K + 1)·2w) is at most 2^(wide·2w)",
						"2 ^ ((K + 1) * (2 * w)) ≤ 2 ^ («wide»(K) * (2 * w))",
						By(exponent, nat_order.PowTwoMonotone.At(c.TermAs[Nat]("(K + 1) * (2 * w)"), width)))
					c.Show(
						"which bounds the label",
						ByArith(given, power, labelled.At(j, port)))
				}))
			tablesOnT := a.Have(
				"the table of a record of T is the total weight of the full records above it",
				Statement{
					Binders: "∀r:A. ∀y:(num → num).",
					Hypotheses: []string{
						"r ∈ T",
						"∀p:num. p < 4 ∧ κ(r, p) = pair_swap(κ(r, p)) ⇒ y(p) = 0",
					},
					Conclusion: "g(r, y) = " +
						"Σ_{j∈{j:prod(A, num) | j ∈ F ∧ fst(j) = r ∧ (∀p:num. p < 4 ∧ ¬(κ(r, p) = pair_swap(κ(r, p))) ⇒ ℓ(j, p) = y(p))}} ω(snd(j))",
				},
				Derive(func(c *Argument) {
					r := c.FixAs[A]("r")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					vanishing := c.Assume()
					c.Show(
						"as for every record",
						By(vanishing, tables.At(r, y)))
				}))
			windows := a.Have(
				"the stubs of a part are listed once among the open darts of its window",
				Statement{
					Binders:    "∀i:C.",
					Hypotheses: []string{"i ∈ P(T)"},
					Conclusion: "injective_on({k:num | k < s(i)}, b(i)) ∧ " +
						"port_boundary(s(i), b(i)) ⊆ port_open(U(i), τ(i))",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[C]("i")
					in := c.Assume()
					descriptor := c.Have(
						"a part is a descriptor",
						"i ∈ X₀",
						BySets(in, descriptorParts))
					c.Show(
						"as its descriptor's window says",
						By(
							descriptor,
							descriptors.At(i),
							port_map.PortWindowDef.At(
								c.TermAs[Set[Nat]]("U(i)"),
								c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)"),
								c.TermAs[Nat]("s(i)"),
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(i)"))))
				}))
			paired := a.Have(
				"φ(T) pairs the stubs of the parts of T with reversed sockets",
				Statement{
					Binders:    "∀v:prod(C, num).",
					Hypotheses: []string{"v ∈ «stubs»(s, P(T))"},
					Conclusion: "φ(T, v) ∈ «stubs»(s, P(T)) ∧ " +
						"«stub socket»(κ, b, ρ, φ(T, v)) = pair_swap(«stub socket»(κ, b, ρ, v))",
				},
				Derive(func(c *Argument) {
					v := c.FixAs[Prod[C, Nat]]("v")
					stub := c.Assume()
					c.Show(
						"T being a configuration",
						By(stub, config, pairing.At(T, v)))
				}))
			a.Show(
				"StubLabelWeight at the assembly, the full records F and the tables g",
				By(
					assembly,
					finiteF,
					wideLabels,
					tablesOnT,
					windows,
					paired,
					At(
						kit_deck.StubLabelWeight,
						κ,
						T,
						V,
						f,
						σ,
						F,
						a.TermAs[Fun[Prod[A, Nat], A]]("λq:prod(A, num). fst(q)"),
						ℓ,
						a.TermAs[Fun[Prod[A, Nat], Int]]("λq:prod(A, num). ω(snd(q))"),
						width,
						g,
						cut,
						q,
						π,
						U,
						τ,
						s,
						b,
						ρ,
						a.TermAs[Fun[Prod[C, Nat], Prod[C, Nat]]]("φ(T)"))))
		}),
})}
