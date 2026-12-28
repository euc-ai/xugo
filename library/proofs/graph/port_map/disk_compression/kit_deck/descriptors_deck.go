package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckLayouts — the parts of the configurations of a deck cut by a separator are finitely many sets
// of records, each laid out once and for all: there is a finite set X₀ of sets of records of R that
// holds every part of every set of records of R whose sockets balance, with one root, and every set
// of X₀ has its window, port map, stubs and listing, a layout as ConfigurationLayouts gives one.
// Take for X₀ the sets of records of R that have a layout: they are subsets of the finite R, so
// finitely many; a part of a configuration has a layout (ConfigurationLayouts) and holds records of
// R; and the layouts, one for each set of X₀, are functions of the set.
var DeckLayouts = deckLayoutsThm{family.Add(registry.ProofEntry{
	Name: "DeckLayouts",
	Key:  "prop_30e1393b67506705",
	Reading: "R is the set of records of the deck, with terminals t (0 for none) and sockets " +
		"κ(j, p) at the ports p < 4; n is its number of terminals, name and part are the name " +
		"and the part the separator gives a record, and peer reads the part of a record off the " +
		"first half of each of its sockets. disk_cut is the cut guarantee for every assembly of " +
		"records, at the rate a and the cluster bound K. disk_layout(K, t, κ, name, part, peer, " +
		"D, W, σ, k, c, f) says that the window W with port map σ and stubs c(i), i < k, lays " +
		"out the records D by f. X₀ are the descriptors, and U(x), τ(x), b(x, i) for i < s(x) " +
		"and ρ(x) are the window, the port map, the stubs and the listing of the descriptor x.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀N a K:num.",
		Hypotheses: []string{
			"finite(R)",
			"disk_knit(R, n, t, κ)",
			"∀j:A. ∀p:num. j ∈ R ∧ p < 4 ⇒ peer(fst(κ(j, p))) = part(j)",
			"disk_cut(R, t, κ, N, a, K, name, part)",
		},
		Conclusion: "∃X₀:set(set(A)). " +
			"    finite(X₀) ∧ " +
			"    (∀T:set(A). ∀r:A. " +
			"        T ⊆ R ∧ disk_balanced(T, κ, λj:A. 1) ∧ card({j:A | j ∈ T ∧ t(j) = 1}) = 1 ∧ r ∈ T ⇒ " +
			"        {j:A | j ∈ T ∧ part(j) = part(r)} ∈ X₀) ∧ " +
			"    (∃U:(set(A) → set(num)). " +
			"    ∃τ:(set(A) → prod(num, num) → prod(num, num)). " +
			"    ∃s:(set(A) → num). " +
			"    ∃b:(set(A) → num → prod(num, num)). " +
			"    ∃ρ:(set(A) → num → A). " +
			"    ∀x:set(A). " +
			"        x ∈ X₀ ⇒ x ⊆ R ∧ disk_layout(K, t, κ, name, part, peer, x, U(x), τ(x), s(x), b(x), ρ(x)))",
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		name, part *Arrow[A, Nat],
		peer *Arrow[B, Nat],
		N, a, K *Expr[Nat],
		finiteR, knit, own, guarantee Fact,
	) {
		X, isX := arg.LetAs[Set[Set[A]]](
			"X",
			"{D:set(A) | "+
				"    (∃W:set(num). "+
				"    ∃σ:(prod(num, num) → prod(num, num)). "+
				"    ∃k:num. "+
				"    ∃c:(num → prod(num, num)). "+
				"    ∃f:(num → A). "+
				"        disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f)) ∧ "+
				"    D ⊆ R}")
		finiteX := arg.Have(
			"the sets of records of R that have a layout are subsets of the finite R, so finitely many",
			"finite(X)",
			By(
				finiteR,
				isX,
				finite_set.FiniteRestrictedSubsets.At(
					arg.TermAs[Fun[Set[A], Bool]](
						"λD:set(A). "+
							"∃W:set(num). "+
							"∃σ:(prod(num, num) → prod(num, num)). "+
							"∃k:num. "+
							"∃c:(num → prod(num, num)). "+
							"∃f:(num → A). "+
							"    disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f)"),
					R)))
		member := arg.Have(
			"a set is one of them exactly when it has a layout and holds records of R",
			"∀D:set(A). "+
				"    D ∈ X ⇔ "+
				"    (∃W:set(num). "+
				"    ∃σ:(prod(num, num) → prod(num, num)). "+
				"    ∃k:num. "+
				"    ∃c:(num → prod(num, num)). "+
				"    ∃f:(num → A). "+
				"        disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f)) ∧ "+
				"    D ⊆ R",
			BySets(isX))
		laid := arg.Have(
			"so each of them holds records of R and has a "+
				"window, a port map, stubs and a listing laying it out",
			Statement{
				Binders:    "∀x:set(A).",
				Hypotheses: []string{"x ∈ X"},
				Conclusion: "∃W:set(num). " +
					"∃σ:(prod(num, num) → prod(num, num)). " +
					"∃k:num. " +
					"∃c:(num → prod(num, num)). " +
					"∃f:(num → A). " +
					"    x ⊆ R ∧ disk_layout(K, t, κ, name, part, peer, x, W, σ, k, c, f)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Set[A]]("x")
				inX := b.Assume()
				b.Show(
					"the layout x has, and x ⊆ R",
					By(inX, member.At(x)))
			}))
		arg.Take(X)
		arg.Show(
			"these sets are finitely many, hold the parts of "+
				"every configuration, and are laid out once and for all",
			SplitConjAll(
				Case(
					"they are finitely many",
					By(finiteX)),
				Case(
					"the part of a record r in a configuration T is one of them",
					Derive(func(b *Argument) {
						T := b.FixAs[Set[A]]("T")
						b.FixAs[A]("r")
						given := b.Conjuncts(
							b.Assume(),
							"T holds records of R",
							"its sockets balance",
							"it has one root",
							"and r is a record of T")
						inR, balanced, oneRoot, inT := given[0], given[1], given[2], given[3]
						layout := b.Have(
							"the part of r in T has a layout (ConfigurationLayouts)",
							"∃W:set(num). "+
								"∃σ:(prod(num, num) → prod(num, num)). "+
								"∃k:num. "+
								"∃c:(num → prod(num, num)). "+
								"∃f:(num → A). "+
								"    disk_layout(K, t, κ, name, part, peer, {j:A | j ∈ T ∧ part(j) = part(r)}, W, σ, k, c, f)",
							By(
								finiteR,
								knit,
								own,
								guarantee,
								inR,
								balanced,
								oneRoot,
								inT,
								At(ConfigurationLayouts, R, n, t, κ, name, part, peer, N, a, K, T)))
						b.Show(
							"and it holds records of T, hence of R",
							BySets(layout, inR, member.At(b.TermAs[Set[A]]("{j:A | j ∈ T ∧ part(j) = part(r)}"))))
					})),
				Case(
					"the layouts, one for each of the sets, are functions of the set",
					By(laid))))
	}),
})}
