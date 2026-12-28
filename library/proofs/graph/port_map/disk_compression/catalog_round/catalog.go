package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CatalogRound — the catalog for a compression round: every descriptor of a deck that is ready at
// width w gets a set of alternatives (disk_alternatives_of) whose records carry sockets that knit
// them: the sockets reverse along the port map of an alternative off its stubs, the socket of an
// internal dart sits on no other port of any new record, and at the stubs an alternative carries the
// sockets of its descriptor's records. The alternatives of all descriptors are chosen at once
// (DeckAlternatives, which reads DescriptorAlternatives at each descriptor); the alternative j of x
// is tagged (x, j) and its vertex u is the record ((x, j), u), and one tagging keys every new window
// (CatalogKeys). A set of alternatives reads no socket, so the chosen ones, their sockets the keys,
// are still alternatives.
var CatalogRound = catalogRoundThm{family.Add(registry.ProofEntry{
	Name: "CatalogRound",
	Key:  "prop_be8a29012c0dfe28",
	Reading: "R is the set of records of the old deck, with terminal marks t (0 off the terminals), " +
		"observed bits β, socket keys κ, tables g and heats θ; a descriptor x of X₀ has the window U(x) " +
		"with port map τ(x) and stubs b(x, i), i < s(x), and its vertex u carries the record ρ(x, u). W " +
		"is a width from which the patch expands every part at the windows «low»(a, K, M) and «high»(a, " +
		"K, M), and M is the margin of that patch. Γ(x) holds the alternatives of x: their count, " +
		"windows, port maps, stubs and exponents, and at the vertex u of the alternative j the mark, " +
		"bit, heat, table and, at a port p, the socket Γ(x).socket(j, u, p) of the record ((x, j), u). " +
		"The sockets' clauses are those of disk_catalog in knit_catalog. The states of a table are the " +
		"labellings of its four ports, 0 elsewhere, where it does not vanish; the patch width is 2w.",
	Build: family.Theorem(Statement{
		Binders: "∀K M a W w:num. " +
			"∀R:set(A). " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(num, num)). " +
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
			"finite(X₀)",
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
		Conclusion: "∃Γ:(C → disk_alternatives(num)). " +
			"    (∀x:C. " +
			"        x ∈ X₀ ⇒ " +
			"        disk_alternatives_of(K, " +
			"            M, " +
			"            a, " +
			"            w, " +
			"            U(x), " +
			"            τ(x), " +
			"            s(x), " +
			"            b(x), " +
			"            λu:num. t(ρ(x, u)), " +
			"            λu:num. β(ρ(x, u)), " +
			"            λu:num. g(ρ(x, u)), " +
			"            λu:num. θ(ρ(x, u)), " +
			"            Γ(x))) ∧ " +
			"    (∀x:C. ∀j:num. ∀d:prod(num, num). " +
			"        x ∈ X₀ ∧ " +
			"        j < Γ(x).count ∧ " +
			"        d ∈ port_darts(Γ(x).window(j)) ∧ " +
			"        d ∉ port_boundary(s(x), Γ(x).stub(j)) ⇒ " +
			"        Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = " +
			"        pair_swap(Γ(x).socket(j, fst(d), snd(d)))) ∧ " +
			"    (∀x y:C. ∀j i v p:num. ∀d:prod(num, num). " +
			"        x ∈ X₀ ∧ " +
			"        j < Γ(x).count ∧ " +
			"        d ∈ port_darts(Γ(x).window(j)) ∧ " +
			"        d ∉ port_boundary(s(x), Γ(x).stub(j)) ∧ " +
			"        y ∈ X₀ ∧ " +
			"        i < Γ(y).count ∧ " +
			"        v ∈ Γ(y).window(i) ∧ " +
			"        p < 4 ∧ " +
			"        Γ(y).socket(i, v, p) = Γ(x).socket(j, fst(d), snd(d)) ⇒ " +
			"        y = x ∧ i = j ∧ v = fst(d) ∧ p = snd(d)) ∧ " +
			"    (∀x:C. ∀j i:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ∧ i < s(x) ⇒ " +
			"        Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) = " +
			"        κ(ρ(x, fst(b(x, i))), snd(b(x, i))))",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
		},
	},
		func(
			arg *Argument,
			K, M, a, W, w *Expr[Nat],
			R *Expr[Set[A]],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			θ *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			past, patch, finiteX, descriptors, small, stubUnlessTerminal, heats, bounded, vanishing, coldVanishing,
			states Fact,
		) {
			_, chosen := arg.UnpackAs[Fun[C, DiskAlternatives[Nat]]](
				GroupPremises(
					past,
					patch,
					descriptors,
					small,
					stubUnlessTerminal,
					heats,
					bounded,
					vanishing,
					coldVanishing,
					states,
					DeckAlternatives.At[A, C, Nat](K, M, a, W, w, R, t, β, g, θ, X0, U, τ, s, b, ρ)),
				"Γ₀")
			tagged := arg.Have(
				"the window of a tag (x, j) is the window of the alternative j of x, with the stubs of x",
				Statement{
					Binders:    "∀c:prod(C, num).",
					Hypotheses: []string{"c ∈ {c:prod(C, num) | fst(c) ∈ X₀ ∧ snd(c) < Γ₀(fst(c)).count}"},
					Conclusion: "port_window(Γ₀(fst(c)).window(snd(c)), " +
						"    Γ₀(fst(c)).map(snd(c)), " +
						"    s(fst(c)), " +
						"    Γ₀(fst(c)).stub(snd(c)))",
				},
				Derive(func(q *Argument) {
					q.FixAs[Prod[C, Nat]]("c")
					tag := q.Assume()
					place := q.Conjuncts(
						q.Have(
							"its descriptor is in the deck and its number below the descriptor's count",
							"fst(c) ∈ X₀ ∧ snd(c) < Γ₀(fst(c)).count",
							BySets(tag)),
						"its descriptor is in the deck",
						"and its number below the descriptor's count")
					clauses := q.Conjuncts(
						q.Unfolded(GroupPremises(place[0], chosen.At(q.TermAs[C]("fst(c)"))), DiskAlternativesOfDef),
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
					q.Show(
						"as an alternative of its descriptor",
						By(place[1], clauses[1]))
				}))
			U1 := arg.TermAs[Fun[Prod[C, Nat], Set[Nat]]]("λc:prod(C, num). Γ₀(fst(c)).window(snd(c))")
			τ1 := arg.TermAs[Fun2[Prod[C, Nat], Prod[Nat, Nat], Prod[Nat, Nat]]](
				"λc:prod(C, num). Γ₀(fst(c)).map(snd(c))")
			b1 := arg.TermAs[Fun2[Prod[C, Nat], Nat, Prod[Nat, Nat]]](
				"λc:prod(C, num). Γ₀(fst(c)).stub(snd(c))")
			_, keyed := arg.UnpackAs[Fun2[Prod[Prod[C, Nat], Nat], Nat, Prod[Nat, Nat]]](
				GroupPremises(
					finiteX,
					tagged,
					At(CatalogKeys, κ, X0, s, b, ρ, arg.TermAs[Fun[C, Nat]]("λx:C. Γ₀(x).count"), U1, τ1, b1)),
				"κ₁")
			keys := arg.Conjuncts(
				keyed,
				"the key at the partner of an internal dart is the key at the dart reversed",
				"no other port of a new record carries the key of an internal dart",
				"and a stub keeps the key of the stub of its descriptor")
			reversedKeys, loneKeys, stubKeys := keys[0], keys[1], keys[2]
			arg.Take(arg.TermAs[Fun[C, DiskAlternatives[Nat]]](
				"λx:C. " +
					"    disk_alternatives_pack(Γ₀(x).count, " +
					"        Γ₀(x).window, " +
					"        Γ₀(x).map, " +
					"        Γ₀(x).stub, " +
					"        Γ₀(x).exponent, " +
					"        Γ₀(x).terminal, " +
					"        Γ₀(x).bit, " +
					"        Γ₀(x).heat, " +
					"        Γ₀(x).table, " +
					"        λj:num. λu:num. λp:num. κ₁(((x, j), u), p))"))
			arg.Show(
				"the chosen alternatives, their records keyed by the tagging",
				Simp(append(alternativeFields, Fwd(pairs.Fst), Fwd(pairs.Snd))...),
				SplitConjAll(
					Case(
						"a set of alternatives reads no socket, so the keyed alternatives are alternatives",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							inX := q.Assume()
							q.Unfolded(GroupPremises(inX, chosen.At(x)), DiskAlternativesOfDef)
							q.Show(
								"the chosen alternatives of x, unfolded, with other sockets",
								Unfold(DiskAlternativesOfDef))
						})),
					Case(
						"the keys reverse along the port map inside a window",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							j := q.FixAs[Nat]("j")
							d := q.FixAs[Prod[Nat, Nat]]("d")
							given := q.Assume()
							q.Show(
								"as the tagging keys the window of the tag (x, j)",
								BySets(
									given,
									reversedKeys.At(q.TermAs[Prod[C, Nat]]("(x, j)"), d),
									pairs.Fst.At(x, j),
									pairs.Snd.At(x, j)))
						})),
					Case(
						"the key of an internal dart is carried by no other port",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							y := q.FixAs[C]("y")
							j := q.FixAs[Nat]("j")
							i := q.FixAs[Nat]("i")
							v := q.FixAs[Nat]("v")
							p := q.FixAs[Nat]("p")
							d := q.FixAs[Prod[Nat, Nat]]("d")
							given := q.Assume()
							same := q.Have(
								"the record ((y, i), v) at port p carries the key of d in the window of (x, j)",
								"((y, i), v) = ((x, j), fst(d)) ∧ p = snd(d)",
								BySets(
									given,
									loneKeys.At(
										q.TermAs[Prod[C, Nat]]("(x, j)"),
										d,
										q.TermAs[Prod[Prod[C, Nat], Nat]]("((y, i), v)"),
										p),
									pairs.Fst.At(x, j),
									pairs.Snd.At(x, j),
									pairs.Fst.At(q.TermAs[Prod[C, Nat]]("(y, i)"), v),
									pairs.Snd.At(q.TermAs[Prod[C, Nat]]("(y, i)"), v),
									pairs.Fst.At(y, i),
									pairs.Snd.At(y, i)))
							q.Show(
								"so it is the record of d, at its port",
								By(
									same,
									pairs.PairEq.At(
										q.TermAs[Prod[C, Nat]]("(y, i)"),
										v,
										q.TermAs[Prod[C, Nat]]("(x, j)"),
										q.TermAs[Nat]("fst(d)")),
									pairs.PairEq.At(y, i, x, j)))
						})),
					Case(
						"a stub keeps the key of the stub of its descriptor",
						Derive(func(q *Argument) {
							x := q.FixAs[C]("x")
							j := q.FixAs[Nat]("j")
							i := q.FixAs[Nat]("i")
							given := q.Assume()
							q.Show(
								"as the tagging keys the stubs of the tag (x, j)",
								BySets(
									given,
									stubKeys.At(q.TermAs[Prod[C, Nat]]("(x, j)"), i),
									pairs.Fst.At(x, j),
									pairs.Snd.At(x, j)))
						}))))
		}),
})}

// alternativeFields computes the fields of a packed set of alternatives: each projection of
// disk_alternatives_pack is its component.
var alternativeFields = []proof.SimpRule{
	Fwd(DiskAlternativesCountDef),
	Fwd(DiskAlternativesWindowDef),
	Fwd(DiskAlternativesMapDef),
	Fwd(DiskAlternativesStubDef),
	Fwd(DiskAlternativesExponentDef),
	Fwd(DiskAlternativesTerminalDef),
	Fwd(DiskAlternativesBitDef),
	Fwd(DiskAlternativesHeatDef),
	Fwd(DiskAlternativesTableDef),
	Fwd(DiskAlternativesSocketDef),
}
