package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// LayoutWindows — a layout is a window on the recoded sockets: when the records D of R are laid
// out by the window W with port map σ, stubs c(i), i < k, and listing f, and ν codes the sockets
// of R and their reverses one-to-one, W is a window of its records with each socket replaced by
// its code beside the code of its reverse. The layout makes W a window of its records on the
// sockets; the coded socket is the code of a socket beside the code of its reverse, so reversing
// the socket swaps the two codes, the reverse of a reverse being the socket; and a port whose
// coded socket were the reverse of a stub's would carry, the coding being one-to-one on the sockets
// of R and their reverses, the reverse of the stub's socket.
var LayoutWindows = layoutWindowsThm{family.Add(registry.ProofEntry{
	Name: "LayoutWindows",
	Key:  "prop_95126d168b016fe3",
	Reading: "R is the set of records, with terminals t and sockets κ(j, p) at the ports p < " +
		"4; name, part and peer are as in ConfigurationLayouts, and disk_layout is " +
		"knit_window's. D is a set of records, laid out on the window W with port map σ, stubs " +
		"c(i), i < k, and listing f. ν codes the sockets, and «coded» is the socket of KnitRecode.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀ν:(prod(B, B) → C). " +
			"∀K:num. " +
			"∀D:set(A). " +
			"∀W:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀k:num. " +
			"∀c:(num → prod(num, num)). " +
			"∀f:(num → A).",
		Hypotheses: []string{
			"D ⊆ R",
			"disk_layout(K, t, κ, name, part, peer, D, W, σ, k, c, f)",
			"injective_on(«sockets»(R), ν)",
		},
		Conclusion: "disk_window(W, σ, k, c, f, «coded»)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {κ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (ν(κ(j, p)), ν(pair_swap(κ(j, p))))"},
		},
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		name, part *Arrow[A, Nat],
		peer *Arrow[B, Nat],
		ν *Arrow[Prod[B, B], C],
		K *Expr[Nat],
		D *Expr[Set[A]],
		W *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		k *Expr[Nat],
		c *Arrow[Nat, Prod[Nat, Nat]],
		f *Arrow[Nat, A],
		inR, layout, coding Fact,
	) {
		window := arg.Have(
			"the window is a window of its records",
			"disk_window(W, σ, k, c, f, κ)",
			By(layout, knit_window.DiskLayoutWindow))
		listing := arg.Have(
			"which it lists one-to-one",
			"bijective_on(W, D, f)",
			By(layout, knit_window.DiskLayoutListing))
		clauses := arg.Conjuncts(
			arg.Unfolded(window, knit_window.DiskWindowDef),
			"it is a window of the port map σ with the stubs c",
			"connected",
			"a dart that is no stub is joined to one carrying the reversed socket",
			"no port carries the reverse of the socket of a stub",
			"and zero-sum lists lift along the stubs")
		portWindow, connected, joined, unreversed, lifts :=
			clauses[0], clauses[1], clauses[2], clauses[3], clauses[4]
		records := arg.Have(
			"the records the window lists are records of R",
			"∀u:num. u ∈ W ⇒ f(u) ∈ R",
			BySets(listing, functions.BijectiveOnDef, inR))
		arg.Show(
			"so it is a window of its records on the coded sockets, "+
				"the two clauses on the sockets read through the coding",
			Unfold(knit_window.DiskWindowDef),
			SplitConjAll(
				Case(
					"a window of the port map",
					By(portWindow)),
				Case(
					"connected",
					By(connected)),
				Case(
					"a dart that is no stub is joined to one carrying the reversed coded socket",
					Derive(func(g *Argument) {
						δ := g.FixAs[Prod[Nat, Nat]]("δ")
						offStub := g.Assume()
						reversed := g.Have(
							"the dart σ joins δ to carries the reversed socket",
							"κ(f(fst(σ(δ))), snd(σ(δ))) = pair_swap(κ(f(fst(δ)), snd(δ)))",
							By(joined.At(δ), offStub))
						g.Show(
							"so its coded socket is the code of the reversed socket "+
								"beside the code of the socket: the coded socket of δ, swapped",
							reversed.Rw(),
							Simp(Fwd(pairs.PairSwapSwap), Fwd(pairs.PairSwapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Basic())
					})),
				Case(
					"no port carries the reverse of the coded socket of a stub",
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						u := g.FixAs[Nat]("u")
						p := g.FixAs[Nat]("p")
						where := g.Conjuncts(
							g.Assume(),
							"i numbers a stub of the window",
							"u is a vertex of the window",
							"and p a port")
						isStub, isVertex, isPort := where[0], where[1], where[2]
						stub := g.Have(
							"the stub is an opening, so a port below 4 of a vertex of the window",
							"fst(c(i)) ∈ W ∧ snd(c(i)) < 4",
							BySets(
								isStub,
								portWindow,
								port_map.PortWindowDef,
								port_map.PortBoundaryDef.At(k, c),
								port_map.PortOpenDef.At(
									W,
									σ),
								port_map.PortDartMember))
						sockets := g.Have(
							"the socket at the port p of u and the reverse of the socket "+
								"of the stub are among the sockets of R and their reverses",
							"κ(f(u), p) ∈ «sockets»(R) ∧ pair_swap(κ(f(fst(c(i))), snd(c(i)))) ∈ «sockets»(R)",
							BySets(records, isVertex, isPort, stub))
						apart := g.Have(
							"they differ, the window carrying no stub's reversed socket",
							"κ(f(u), p) ≠ pair_swap(κ(f(fst(c(i))), snd(c(i))))",
							By(unreversed.At(i, u, p), isStub, isVertex, isPort))
						codes := g.Have(
							"so their codes differ, the coding being one-to-one",
							"ν(κ(f(u), p)) ≠ ν(pair_swap(κ(f(fst(c(i))), snd(c(i)))))",
							By(
								apart,
								sockets,
								coding,
								functions.InjectiveOnDef.At(g.TermAs[Set[Prod[B, B]]]("«sockets»(R)"), ν)))
						g.Show(
							"and these codes are the first halves of the coded socket "+
								"at the port and of the swapped coded socket of the stub",
							By(
								codes,
								pairs.PairEq,
								pairs.PairSwapDef.At(
									g.TermAs[Prod[C, C]](
										"(ν(κ(f(fst(c(i))), snd(c(i)))), ν(pair_swap(κ(f(fst(c(i))), snd(c(i))))))")),
								pairs.Fst,
								pairs.Snd))
					})),
				Case(
					"zero-sum lists lift along the stubs",
					By(lifts))))
	}),
})}
