package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckWeight — the weight of a structural configuration S: let the records f(v) at the vertices of V
// be the records of S, joined by the port map σ that pairs each dart with one carrying the reversed
// socket κ, the sockets being one-to-one on the darts. A full record j lies above the record π(j)
// and carries at each port p the socket of π(j) paired with a label ℓ(j, p) below m; above the
// vertex of an open dart d it carries the label x(d). Then the sum, over the sets T of full records
// lying one above each record of S whose sockets balance, of the product of their weights g is the
// contraction on (V, σ) of the tables giving, at a vertex v and labels y of its ports, the total
// weight of the full records above f(v) with those labels. Such sets T are the images of the choices
// of a full record above each vertex (LiftSections); the image of a choice balances exactly when its
// labels agree along σ (LiftBalance); and the choices that agree along σ sum to the contraction
// (ChoiceContraction).
var DeckWeight = deckWeightThm{family.Add(registry.ProofEntry{
	Name: "DeckWeight",
	Key:  "prop_b9a1e436cfafc89a",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀S:set(A). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀Q:set(C). " +
			"∀π:(C → A). " +
			"∀ℓ:(C → num → num). " +
			"∀τ:(C → num → prod(prod(B, num), prod(B, num))). " +
			"∀g:(C → int). " +
			"∀m:num. " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"image(f, V) = S",
			"sockets_joined(V, σ, f, κ)",
			"injective_on(port_darts(V), «socket»)",
			"finite(Q)",
			"∀j:C. ∀p:num. τ(j, p) = socket_label(κ(π(j), p), ℓ(j, p))",
			"∀j:C. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < m",
			"∀d:prod(num, num). ∀j:C. d ∈ port_open(V, σ) ∧ j ∈ Q ∧ π(j) = f(fst(d)) ⇒ ℓ(j, snd(d)) = x(d)",
		},
		Conclusion: "Σ_{T∈disk_lifts(Q, π, τ, S)} (Π_{j∈T} g(j)) = port_contract(V, σ, m, «table», x)",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "table", Text: "λv:num. λy:(num → num). " +
				"    Σ_{j∈{j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = y(p))}} g(j)"},
			{Name: "choices", Text: "indexed_functions(V, " +
				"    λv:num. εj:C. j ∈ Q, " +
				"    λv:num. {j:C | j ∈ Q ∧ π(j) = f(v)})"},
			{Name: "balancing", Text: "{H:num → C | H ∈ «choices» ∧ disk_balanced(image(H, V), τ, λj:C. 1)}"},
			{Name: "agreeing", Text: "{H:num → C | " +
				"    H ∈ «choices» ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)))}"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			S *Expr[Set[A]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			Q *Expr[Set[C]],
			π *Arrow[C, A],
			ℓ *Arrow2[C, Nat, Nat],
			τ *Arrow2[C, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]],
			g *Arrow[C, Int],
			m *Expr[Nat],
			x *Arrow[Prod[Nat, Nat], Nat],
			portMap, onto, joined, oneToOne, finiteQ, paired, below, opened Fact,
		) {
			// The value of a choice off V: any default serves, LiftSections and ChoiceContraction
			// holding at every one; this one is the default «choices» spells.
			somewhere := a.TermAs[Fun[Nat, C]]("λv:num. εj:C. j ∈ Q")
			balance := a.Have(
				"the records a choice puts at the vertices balance exactly when their labels agree along σ",
				Statement{
					Binders: "∀H:(num → C).",
					Hypotheses: []string{
						"H ∈ «choices»",
					},
					Conclusion: "disk_balanced(image(H, V), τ, λj:C. 1) ⇔ " +
						"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)))",
				},
				Derive(func(b *Argument) {
					H := b.FixAs[Fun[Nat, C]]("H")
					chosen := b.Assume()
					lies := b.Have(
						"H puts each vertex above its record",
						"∀v:num. v ∈ V ⇒ π(H(v)) = f(v)",
						By(chosen, indexed_functions.IndexedFunctionsCoordinate))
					b.Show(
						"the chosen records lie above the points of their vertices",
						By(portMap, joined, oneToOne, paired, lies, At(LiftBalance, κ, V, f, σ, π, ℓ, τ, H)))
				}))
			balancingAgree := a.Have(
				"the choices whose records balance are the choices that agree along σ",
				"«balancing» = «agreeing»",
				Derive(func(b *Argument) {
					members := b.Have(
						"a choice balances exactly when it agrees",
						"∀G:num → C. G ∈ «balancing» ⇔ G ∈ «agreeing»",
						b.ForEach(func(G *Expr[Fun[Nat, C]]) Action {
							return By(balance.At(G))
						}))
					b.Show(
						"so the two sets are one",
						By(
							members,
							set_basic.Extension.At(
								b.TermAs[Set[Fun[Nat, C]]]("«balancing»"),
								b.TermAs[Set[Fun[Nat, C]]]("«agreeing»"))))
				}))
			a.Show(
				"sum over the full records through the choices",
				onto.RwRev(),
				Unfold(DiskLiftsDef),
				CalcEq(
					Leg(
						a.TermAs[Int]("Σ_{H∈«balancing»} Π_{v∈V} g(H(v))"),
						"the sets lying one above each record of S are the images of the choices",
						By(
							oneToOne,
							At(SocketsApart, κ, V, f),
							At(
								LiftSections,
								Q,
								π,
								V,
								f,
								somewhere,
								a.TermAs[Fun[Set[C], Bool]]("λT:set(C). disk_balanced(T, τ, λj:C. 1)"),
								g))),
					Leg(
						a.TermAs[Int]("Σ_{H∈«agreeing»} Π_{v∈V} g(H(v))"),
						"the choices that balance are the choices that agree along σ",
						By(balancingAgree)),
					FinalLeg(
						"which sum to the contraction of the tables",
						By(portMap, finiteQ, below, opened, At(ChoiceContraction, V, σ, Q, π, f, ℓ, g, somewhere, m, x)))))
		}),
})}
