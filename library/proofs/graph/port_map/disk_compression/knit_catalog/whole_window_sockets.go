package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// SocketCopies — a multiplicity on records whose sockets balance takes one value at two records
// whose ports carry reversed sockets, each carried at that port of that record only. Counted with
// multiplicity, a socket carried at one port of one record is carried as often as that record is
// taken; the two sockets are each other's reverse, so balance equates the two counts.
var SocketCopies = socketCopiesThm{family.Add(registry.ProofEntry{
	Name: "SocketCopies",
	Key:  "prop_bd8e0dedc5bd73cd",
	Build: family.Sections(Statement{
		Binders: "∀R:set(A). ∀κ:(A → num → prod(B, B)). ∀m:(A → num). ∀i j:A. ∀p q:num.",
		Hypotheses: []string{
			"i ∈ R",
			"p < 4",
			"j ∈ R",
			"q < 4",
			"κ(j, q) = pair_swap(κ(i, p))",
			"∀r:A. ∀o:num. r ∈ R ∧ o < 4 ∧ κ(r, o) = κ(i, p) ⇒ r = i ∧ o = p",
			"∀r:A. ∀o:num. r ∈ R ∧ o < 4 ∧ κ(r, o) = κ(j, q) ⇒ r = j ∧ o = q",
			"disk_balanced(R, κ, m)",
		},
		Conclusion: "m(i) = m(j)",
	}, socketCopiesSections),
})}

func socketCopiesSections(ctx *Script, headline string) *GoalStackNode {
	// A socket carried at one port of one record is counted as often as that record is taken.
	uniqueCount := ctx.Lemma(Statement{
		Binders: "∀R:set(A). ∀κ:(A → num → prod(B, B)). ∀m:(A → num). ∀j:A. ∀q:num.",
		Hypotheses: []string{
			"j ∈ R",
			"q < 4",
			"∀r:A. ∀p:num. r ∈ R ∧ p < 4 ∧ κ(r, p) = κ(j, q) ⇒ r = j ∧ p = q",
		},
		Conclusion: "Σ_{r∈R} m(r) * card({p:num | p < 4 ∧ κ(r, p) = κ(j, q)}) = m(j)",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			m *Arrow[A, Nat],
			j *Expr[A],
			q *Expr[Nat],
			inR, port, alone Fact,
		) {
			termwise := a.Have(
				"each record of R counts its copies at the one port "+
					"carrying the socket, if it is j, and nothing else",
				"∀r:A. r ∈ R ⇒ m(r) * card({p:num | p < 4 ∧ κ(r, p) = κ(j, q)}) = COND(r = j, m(r), 0)",
				Derive(func(b *Argument) {
					b.FixAs[A]("r")
					inRr := b.Assume()
					b.Cases(b.TermAs[Bool]("r = j"))
					b.When(
						"at j only the port q carries the socket",
						func(c *Argument, atJ Fact) {
							single := c.Have(
								"the ports of j carrying the socket are q alone",
								"{p:num | p < 4 ∧ κ(r, p) = κ(j, q)} = {q}",
								BySets(alone, port, atJ, inRr))
							c.Show(
								"so j is counted once per copy",
								ByArith(atJ, single, cardinality.CardSing.At(q)))
						})
					b.Otherwise(
						"no port of another record carries it",
						func(c *Argument, other Fact) {
							none := c.Have(
								"another record has no port carrying the socket",
								"{p:num | p < 4 ∧ κ(r, p) = κ(j, q)} = ∅",
								BySets(other, alone, inRr))
							c.Show(
								"so it is not counted",
								ByArith(other, none, cardinality.CardClauses))
						})
				}))
			picked := a.Have(
				"the sum picks out the copies of j",
				"Σ_{r∈R} COND(r = j, m(r), 0) = m(j)",
				By(
					inR,
					monoidal.Delta.Read(nat_sum.MonoidalNatAdd).At(R, m, j),
					nat_sum.NatSumDef,
					nat_sum.NeutralNatAdd))
			a.Show(
				"so the socket is counted as often as j is taken",
				By(
					termwise,
					picked,
					nat_sum.Congruence.At(
						R,
						a.TermAs[Fun[A, Nat]]("λr:A. m(r) * card({p:num | p < 4 ∧ κ(r, p) = κ(j, q)})"),
						a.TermAs[Fun[A, Nat]]("λr:A. COND(r = j, m(r), 0)"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		R *Expr[Set[A]],
		κ *Arrow2[A, Nat, Prod[B, B]],
		m *Arrow[A, Nat],
		i, j *Expr[A],
		p, q *Expr[Nat],
		inRi, portI, inRj, portJ, reversed, aloneI, aloneJ, balanced Fact,
	) {
		a.Show(
			"each socket is counted as often as its record is taken, and balance equates the two counts",
			By(
				reversed,
				a.Unfolded(balanced, disk_knit.DiskBalancedDef).At(a.TermAs[Prod[B, B]]("κ(i, p)")),
				GroupPremises(inRi, portI, aloneI, At(uniqueCount, R, κ, m, i, p)),
				GroupPremises(inRj, portJ, aloneJ, At(uniqueCount, R, κ, m, j, q))))
	})
}

// WindowCopies — the records of whole windows assemble only as whole windows: a multiplicity on
// the records whose sockets balance takes one value on each window. Window y is a connected window
// τ(y) on U(y) with open stubs b(y), its records the pairs (y, u) of y and a vertex u, and a dart
// off its stubs carries a socket that no other port of a record carries, joined to one carrying
// the reversed socket. Neighbours in a window are joined by a dart that τ(y) moves, which is no
// stub, the stubs being open; so SocketCopies equates their multiplicities, and connectedness
// carries the equation from v to w. The socket of the record (y, u) at port p is κ((y, u), p).
var WindowCopies = windowCopiesThm{family.Add(registry.ProofEntry{
	Name: "WindowCopies",
	Key:  "prop_cd4e19bf0e5e8d01",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(A). " +
			"∀U:(A → set(num)). " +
			"∀τ:(A → prod(num, num) → prod(num, num)). " +
			"∀s:(A → num). " +
			"∀b:(A → num → prod(num, num)). " +
			"∀κ:(prod(A, num) → num → prod(B, B)). " +
			"∀m:(prod(A, num) → num). " +
			"∀x:A. " +
			"∀v w:num.",
		Hypotheses: []string{
			"∀y:A. y ∈ X₀ ⇒ port_window(U(y), τ(y), s(y), b(y)) ∧ graph_connected(U(y), port_simple(τ(y)))",
			"∀y:A. ∀d:prod(num, num). " +
				"    y ∈ X₀ ∧ d ∈ port_darts(U(y)) ∧ d ∉ port_boundary(s(y), b(y)) ⇒ " +
				"    κ((y, fst(τ(y, d))), snd(τ(y, d))) = pair_swap(κ((y, fst(d)), snd(d)))",
			"∀y:A. ∀d:prod(num, num). ∀r:prod(A, num). ∀p:num. " +
				"    y ∈ X₀ ∧ " +
				"    d ∈ port_darts(U(y)) ∧ " +
				"    d ∉ port_boundary(s(y), b(y)) ∧ " +
				"    r ∈ «records» ∧ " +
				"    p < 4 ∧ " +
				"    κ(r, p) = κ((y, fst(d)), snd(d)) ⇒ " +
				"    r = (y, fst(d)) ∧ p = snd(d)",
			"disk_balanced(«records», κ, m)",
			"x ∈ X₀",
			"v ∈ U(x)",
			"w ∈ U(x)",
		},
		Conclusion: "m((x, v)) = m((x, w))",
		Abbrev: Abbrev{
			{Name: "records", Text: "{r:prod(A, num) | fst(r) ∈ X₀ ∧ snd(r) ∈ U(fst(r))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[A]],
			U *Arrow[A, Set[Nat]],
			τ *Arrow2[A, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[A, Nat],
			b *Arrow2[A, Nat, Prod[Nat, Nat]],
			κ *Arrow2[Prod[A, Nat], Nat, Prod[B, B]],
			m *Arrow[Prod[A, Nat], Nat],
			x *Expr[A],
			v, w *Expr[Nat],
			windows, inside, alone, balanced, inX, inV, inW Fact,
		) {
			window := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)")
			mapped := a.Have(
				"window x is a connected port map whose stubs are open darts",
				"port_map_on(U(x), τ(x)) ∧ "+
					"graph_connected(U(x), port_simple(τ(x))) ∧ "+
					"port_boundary(s(x), b(x)) ⊆ port_open(U(x), τ(x))",
				By(windows.At(x), inX, port_map.PortWindowDef))
			neighbours := a.Have(
				"neighbours in window x are taken equally often",
				"∀y z:num. y ∈ U(x) ∧ z ∈ U(x) ∧ port_simple(τ(x), y, z) ⇒ m((x, y)) = m((x, z))",
				Derive(func(c *Argument) {
					y := c.FixAs[Nat]("y")
					z := c.FixAs[Nat]("z")
					given := c.Conjuncts(
						c.Assume(),
						"y lies in U(x)",
						"so does z",
						"and they are neighbours")
					inUy, inUz, adjacent := given[0], given[1], given[2]
					d, joined := c.ObtainAs[Prod[Nat, Nat]](
						"a dart d at y leads to z",
						"∃d:prod(num, num). d ∈ port_darts(U(x)) ∧ fst(d) = y ∧ fst(τ(x, d)) = z ∧ y ≠ z",
						By(inUy, adjacent, port_map.PortSimpleDart.At(U.Apply(x), window, y, z)))
					dart := c.Conjuncts(
						joined,
						"d is a dart of U(x)",
						"at y",
						"whose mate is at z",
						"and z is not y")
					isDart, atY, mateAtZ, apart := dart[0], dart[1], dart[2], dart[3]
					mated := c.TermAs[Prod[Nat, Nat]]("τ(x, d)")
					mate := c.Have(
						"τ(x) moves d to a dart of U(x), which it moves back to d",
						"τ(x, d) ∈ port_darts(U(x)) ∧ τ(x, τ(x, d)) = d ∧ τ(x, d) ≠ d ∧ τ(x, τ(x, d)) ≠ τ(x, d)",
						By(Normalized, mapped, isDart, atY, mateAtZ, apart, port_map.PortMapOnDef.At(U.Apply(x), window)))
					offStubs := c.Have(
						"neither d nor its mate is a stub, the stubs being open darts",
						"d ∉ port_boundary(s(x), b(x)) ∧ τ(x, d) ∉ port_boundary(s(x), b(x))",
						BySets(mapped, mate, port_map.PortOpenDef))
					records := c.Have(
						"(x, y) and (x, z) are records, at the ports of d and of its mate",
						"(x, y) ∈ «records» ∧ (x, z) ∈ «records» ∧ snd(d) < 4 ∧ snd(τ(x, d)) < 4",
						By(Normalized, inX, inUy, inUz, isDart, mate, port_map.PortDartMember, pairs.Fst, pairs.Snd))
					reversed := c.Have(
						"the mate carries the reversed socket",
						"κ((x, z), snd(τ(x, d))) = pair_swap(κ((x, y), snd(d)))",
						By(inside.At(x, d), inX, isDart, atY, mateAtZ, offStubs))
					aloneAtY := c.Have(
						"no other port of a record carries the socket at d",
						Statement{
							Binders: "∀r:prod(A, num). ∀o:num.",
							Hypotheses: []string{
								"r ∈ «records»",
								"o < 4",
								"κ(r, o) = κ((x, y), snd(d))",
							},
							Conclusion: "r = (x, y) ∧ o = snd(d)",
						},
						By(alone.At(x, d), inX, isDart, atY, offStubs))
					aloneAtZ := c.Have(
						"nor the socket at its mate",
						Statement{
							Binders: "∀r:prod(A, num). ∀o:num.",
							Hypotheses: []string{
								"r ∈ «records»",
								"o < 4",
								"κ(r, o) = κ((x, z), snd(τ(x, d)))",
							},
							Conclusion: "r = (x, z) ∧ o = snd(τ(x, d))",
						},
						By(alone.At(x, mated), inX, mateAtZ, mate, offStubs))
					c.Show(
						"so y and z are taken equally often",
						By(
							records,
							reversed,
							aloneAtY,
							aloneAtZ,
							balanced,
							At(
								SocketCopies,
								c.TermAs[Set[Prod[A, Nat]]]("«records»"),
								κ,
								m,
								c.TermAs[Prod[A, Nat]]("(x, y)"),
								c.TermAs[Prod[A, Nat]]("(x, z)"),
								c.TermAs[Nat]("snd(d)"),
								c.TermAs[Nat]("snd(τ(x, d))"))))
				}))
			reachable := a.Have(
				"window x is connected, so v reaches w",
				"graph_reachable(U(x), port_simple(τ(x)), v, w)",
				By(mapped, inV, inW, simple_graph.ConnectedDef))
			carried := a.Have(
				"so the multiplicity at v is carried along every edge",
				Statement{
					Binders: "∀y z:num.",
					Hypotheses: []string{
						"y ∈ U(x)",
						"z ∈ U(x)",
						"port_simple(τ(x), y, z)",
						"m((x, y)) = m((x, v))",
					},
					Conclusion: "m((x, z)) = m((x, v))",
				},
				By(neighbours))
			a.Show(
				"and from v to w",
				By(
					carried,
					reachable,
					simple_graph.ReachablePreserves.At(
						U.Apply(x),
						a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ(x))"),
						a.TermAs[Fun[Nat, Bool]]("λy:num. m((x, y)) = m((x, v))"),
						v,
						w)))
		}),
})}

// WindowBalance — whole windows, window x taken c(x) times, carry each socket as often as its
// reverse exactly when their stubs do. Window x is a port map τ(x) on U(x) whose stubs b(x, i),
// i < s(x), are distinct open darts, and τ(x) joins every other dart to one carrying the reversed
// socket ζ. So the darts of a window off its stubs carry each socket as often as its reverse, τ(x)
// carrying the one set onto the other; the darts carrying a socket are those off the stubs and the
// stubs carrying it; and the weighted counts differ by the stubs alone. Here the socket is read on
// the darts of a window, ζ(x, d), not on the ports of its records, and the stubs are the listed set
// port_boundary(s(x), b(x)).
var WindowBalance = windowBalanceThm{family.Add(registry.ProofEntry{
	Name: "WindowBalance",
	Key:  "prop_137ab66cfee2f3f4",
	Build: family.Sections(Statement{
		Binders: "∀X₀:set(A). " +
			"∀U:(A → set(num)). " +
			"∀τ:(A → prod(num, num) → prod(num, num)). " +
			"∀s:(A → num). " +
			"∀b:(A → num → prod(num, num)). " +
			"∀ζ:(A → prod(num, num) → prod(B, B)). " +
			"∀c:(A → num).",
		Hypotheses: []string{
			"finite(X₀)",
			"∀x:A. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x))",
			"∀x:A. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    ζ(x, τ(x, d)) = pair_swap(ζ(x, d))",
		},
		Conclusion: "(∀k:prod(B, B). " +
			"    Σ_{x∈X₀} c(x) * «carried»(x, pair_swap(k)) = Σ_{x∈X₀} c(x) * «carried»(x, k)) ⇔ " +
			"(∀k:prod(B, B). Σ_{x∈X₀} c(x) * «stubbed»(x, pair_swap(k)) = Σ_{x∈X₀} c(x) * «stubbed»(x, k))",
		Abbrev: Abbrev{
			{Name: "carried", Text: "λx:A. λk:prod(B, B). " +
				"    card({d:prod(num, num) | d ∈ port_darts(U(x)) ∧ ζ(x, d) = k})"},
			{Name: "stubbed", Text: "λx:A. λk:prod(B, B). card({i:num | i < s(x) ∧ ζ(x, b(x, i)) = k})"},
			{Name: "inner", Text: "λx:A. λk:prod(B, B). " +
				"    card( " +
				"        {d:prod(num, num) | d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ∧ ζ(x, d) = k})"},
		},
	}, windowBalanceSections),
})}

func windowBalanceSections(ctx *Script, headline string) *GoalStackNode {
	// Inside one window: τ pairs the darts off the stubs among themselves, reversing their sockets.
	innerPairing := ctx.Lemma(Statement{
		Binders: "∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀s:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀ζ:(prod(num, num) → prod(B, B)). " +
			"∀k:prod(B, B).",
		Hypotheses: []string{
			"port_map_on(U, τ)",
			"port_boundary(s, b) ⊆ port_open(U, τ)",
			"∀d:prod(num, num). d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ⇒ ζ(τ(d)) = pair_swap(ζ(d))",
		},
		Conclusion: "card( " +
			"    {d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)}) = " +
			"card({d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = k})",
	},
		func(
			a *Argument,
			U *Expr[Set[Nat]],
			τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			ζ *Arrow[Prod[Nat, Nat], Prod[B, B]],
			k *Expr[Prod[B, B]],
			portMap, stubsOpen, inside Fact,
		) {
			reversed := a.TermAs[Set[Prod[Nat, Nat]]](
				"{d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)}")
			mates := a.Have(
				"τ pairs the darts off the stubs among themselves",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(U)",
						"d ∉ port_boundary(s, b)",
					},
					Conclusion: "τ(d) ∈ port_darts(U) ∧ τ(d) ∉ port_boundary(s, b) ∧ τ(τ(d)) = d",
				},
				BySets(
					portMap,
					stubsOpen,
					At(port_map.PortMateOffOpenings, U, τ, a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, b)"))))
			onto := a.Have(
				"so τ carries the darts carrying the reversed socket onto those carrying k",
				"image(τ, "+
					"    {d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)}) = "+
					"{d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = k}",
				BySets(inside, mates, pairs.PairSwapSwap))
			finiteDarts := a.Have(
				"U has finitely many darts",
				"finite(port_darts(U))",
				By(portMap, port_map.PortMapOnDef, port_map.PortDartsFinite))
			finiteReversed := a.Have(
				"so finitely many of them carry the reversed socket",
				"finite({d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)})",
				By(
					finiteDarts,
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(U)"),
						a.TermAs[Fun[Prod[Nat, Nat], Bool]](
							"λd:prod(num, num). d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)"))))
			oneToOne := a.Have(
				"and τ, undoing itself, tells them apart",
				"injective_on( "+
					"    {d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ ζ(d) = pair_swap(k)}, τ)",
				By(mates, functions.InjectiveOnDef))
			a.Show(
				"the two sets have one size",
				By(onto, finiteReversed, oneToOne, cardinality.CardImageInj.At(τ, reversed)))
		})

	// The darts carrying a property are those off the stubs with it and the stubs with it.
	stubSplit := ctx.Lemma(Statement{
		Binders: "∀U:set(num). ∀s:num. ∀b:(num → prod(num, num)). ∀P:(prod(num, num) → bool).",
		Hypotheses: []string{
			"finite(U)",
			"injective_on({i:num | i < s}, b)",
			"port_boundary(s, b) ⊆ port_darts(U)",
		},
		Conclusion: "card({d:prod(num, num) | d ∈ port_darts(U) ∧ P(d)}) = " +
			"card({d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ P(d)}) + " +
			"card({i:num | i < s ∧ P(b(i))})",
	},
		func(
			a *Argument,
			U *Expr[Set[Nat]],
			s *Expr[Nat],
			b *Arrow[Nat, Prod[Nat, Nat]],
			P *Arrow[Prod[Nat, Nat], Bool],
			finite, distinct, stubs Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < s ∧ P(b(i))}")
			parts := a.Have(
				"the darts with P are those off the stubs with P and the stubs with P, apart",
				"{d:prod(num, num) | d ∈ port_darts(U) ∧ P(d)} = "+
					"{d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ P(d)} ∪ "+
					"image(b, {i:num | i < s ∧ P(b(i))}) ∧ "+
					"{d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ P(d)} ∩ "+
					"image(b, {i:num | i < s ∧ P(b(i))}) = "+
					"∅",
				BySets(stubs, port_map.PortBoundaryMember))
			finiteIndices := a.Have(
				"the indices of the stubs with P are finitely many",
				"finite({i:num | i < s ∧ P(b(i))})",
				By(
					num_segment.FiniteBelowStrict,
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Nat]]("{i:num | i < s}"),
						a.TermAs[Fun[Nat, Bool]]("λi:num. P(b(i))"))))
			apart := a.Have(
				"and b tells them apart",
				"injective_on({i:num | i < s ∧ P(b(i))}, b)",
				By(distinct, functions.InjectiveOnDef))
			listed := a.Have(
				"so the stubs with P are as many as their indices",
				"card(image(b, {i:num | i < s ∧ P(b(i))})) = card({i:num | i < s ∧ P(b(i))})",
				By(finiteIndices, apart, cardinality.CardImageInj.At(b, indices)))
			a.Show(
				"the two parts count apart",
				By(
					finite,
					listed,
					parts,
					port_map.PortDartsFinite.At(U),
					finite_set.FiniteRestrict.At(a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(U)"), P),
					cardinality.CardOfDisjointParts.At(
						a.TermAs[Set[Prod[Nat, Nat]]](
							"{d:prod(num, num) | d ∈ port_darts(U) ∧ d ∉ port_boundary(s, b) ∧ P(d)}"),
						a.TermAs[Set[Prod[Nat, Nat]]]("image(b, {i:num | i < s ∧ P(b(i))})"),
						a.TermAs[Set[Prod[Nat, Nat]]]("{d:prod(num, num) | d ∈ port_darts(U) ∧ P(d)}"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		X0 *Expr[Set[A]],
		U *Arrow[A, Set[Nat]],
		τ *Arrow2[A, Prod[Nat, Nat], Prod[Nat, Nat]],
		s *Arrow[A, Nat],
		b *Arrow2[A, Nat, Prod[Nat, Nat]],
		ζ *Arrow2[A, Prod[Nat, Nat], Prod[B, B]],
		c *Arrow[A, Nat],
		finite, windows, inside Fact,
	) {
		mapped := a.Have(
			"each window is a port map whose stubs are distinct open darts",
			Statement{
				Binders: "∀x:A.",
				Hypotheses: []string{
					"x ∈ X₀",
				},
				Conclusion: "port_map_on(U(x), τ(x)) ∧ " +
					"injective_on({i:num | i < s(x)}, b(x)) ∧ " +
					"port_boundary(s(x), b(x)) ⊆ port_open(U(x), τ(x))",
			},
			Derive(func(p *Argument) {
				x := p.FixAs[A]("x")
				inX := p.Assume()
				p.Show(
					"window x is a window",
					By(
						GroupPremises(inX, windows.At(x)),
						port_map.PortWindowDef.At(
							U.Apply(x),
							p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
							s.Apply(x),
							p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"))))
			}))
		split := a.Have(
			"a window's darts carrying k are its darts off the stubs carrying k and its stubs carrying k",
			"∀x:A. ∀k:prod(B, B). x ∈ X₀ ⇒ «carried»(x, k) = «inner»(x, k) + «stubbed»(x, k)",
			Derive(func(p *Argument) {
				x := p.FixAs[A]("x")
				p.FixAs[Prod[B, B]]("k")
				inX := p.Assume()
				window := p.Have(
					"window x has finitely many vertices, and its stubs are distinct darts",
					"injective_on({i:num | i < s(x)}, b(x)) ∧ "+
						"finite(U(x)) ∧ "+
						"port_boundary(s(x), b(x)) ⊆ port_darts(U(x))",
					BySets(
						mapped.At(x),
						inX,
						port_map.PortMapOnDef.At(U.Apply(x), p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)")),
						port_map.PortOpenDef))
				p.Show(
					"count the stubs apart",
					By(
						window,
						At(
							stubSplit,
							U.Apply(x),
							s.Apply(x),
							p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
							p.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). ζ(x, d) = k"))))
			}))
		paired := a.Have(
			"inside a window the darts off the stubs carry each socket as often as its reverse",
			"∀x:A. ∀k:prod(B, B). x ∈ X₀ ⇒ «inner»(x, pair_swap(k)) = «inner»(x, k)",
			Derive(func(p *Argument) {
				x := p.FixAs[A]("x")
				k := p.FixAs[Prod[B, B]]("k")
				inX := p.Assume()
				p.Show(
					"τ(x) pairs them",
					By(
						inside.At(x),
						mapped.At(x),
						inX,
						At(
							innerPairing,
							U.Apply(x),
							p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
							s.Apply(x),
							p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
							p.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("ζ(x)"),
							k)))
			}))
		totals := a.Have(
			"so the weighted counts of a socket split the same way",
			"∀k:prod(B, B). "+
				"    Σ_{x∈X₀} c(x) * «carried»(x, k) = "+
				"    Σ_{x∈X₀} c(x) * «inner»(x, k) + Σ_{x∈X₀} c(x) * «stubbed»(x, k)",
			Derive(func(p *Argument) {
				p.FixAs[Prod[B, B]]("k")
				termwise := p.Have(
					"term by term",
					"∀x:A. x ∈ X₀ ⇒ c(x) * «carried»(x, k) = c(x) * «inner»(x, k) + c(x) * «stubbed»(x, k)",
					ByArith(split))
				p.Show(
					"sum the terms",
					By(
						finite,
						termwise,
						nat_sum.Congruence.At(
							X0,
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «carried»(x, k)"),
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «inner»(x, k) + c(x) * «stubbed»(x, k)")),
						nat_sum.Add.At(
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «inner»(x, k)"),
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «stubbed»(x, k)"),
							X0)))
			}))
		innerTotals := a.Have(
			"weighted, the darts off the stubs still carry each socket as often as its reverse",
			"∀k:prod(B, B). Σ_{x∈X₀} c(x) * «inner»(x, pair_swap(k)) = Σ_{x∈X₀} c(x) * «inner»(x, k)",
			Derive(func(p *Argument) {
				p.FixAs[Prod[B, B]]("k")
				termwise := p.Have(
					"term by term",
					"∀x:A. x ∈ X₀ ⇒ c(x) * «inner»(x, pair_swap(k)) = c(x) * «inner»(x, k)",
					By(paired))
				p.Show(
					"sum the terms",
					By(
						termwise,
						nat_sum.Congruence.At(
							X0,
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «inner»(x, pair_swap(k))"),
							p.TermAs[Fun[A, Nat]]("λx:A. c(x) * «inner»(x, k)"))))
			}))
		a.Iff()
		a.Forward(
			"balanced windows have balanced stubs",
			func(p *Argument, balanced Fact) {
				k := p.FixAs[Prod[B, B]]("k")
				reverse := p.TermAs[Prod[B, B]]("pair_swap(k)")
				p.Show(
					"take away the darts off the stubs",
					ByArith(balanced.At(k), totals.At(k), totals.At(reverse), innerTotals.At(k)))
			})
		a.Backward(
			"balanced stubs make balanced windows",
			func(p *Argument, balanced Fact) {
				k := p.FixAs[Prod[B, B]]("k")
				reverse := p.TermAs[Prod[B, B]]("pair_swap(k)")
				p.Show(
					"add the darts off the stubs",
					ByArith(balanced.At(k), totals.At(k), totals.At(reverse), innerTotals.At(k)))
			})
	})
}

// WindowSocketsDistinct — the records of whole windows carry one-to-one sockets once their stubs
// do: two ports of records carrying one socket are one port of one record. A dart of a window off
// its stubs carries a socket that no other port carries; two stubs carrying one socket are one stub
// of one window, and so one port of one record. The socket of the record (y, u) at port p is
// κ((y, u), p), and its dart (u, p) is off the stubs when it is not in port_boundary(s(y), b(y)).
var WindowSocketsDistinct = windowSocketsDistinctThm{family.Add(registry.ProofEntry{
	Name: "WindowSocketsDistinct",
	Key:  "prop_9f46bead3325238",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(A). " +
			"∀U:(A → set(num)). " +
			"∀s:(A → num). " +
			"∀b:(A → num → prod(num, num)). " +
			"∀κ:(prod(A, num) → num → prod(B, B)). " +
			"∀r₁ r₂:prod(A, num). " +
			"∀p₁ p₂:num.",
		Hypotheses: []string{
			"∀y:A. ∀d:prod(num, num). ∀r:prod(A, num). ∀p:num. " +
				"    y ∈ X₀ ∧ " +
				"    d ∈ port_darts(U(y)) ∧ " +
				"    d ∉ port_boundary(s(y), b(y)) ∧ " +
				"    r ∈ «records» ∧ " +
				"    p < 4 ∧ " +
				"    κ(r, p) = κ((y, fst(d)), snd(d)) ⇒ " +
				"    r = (y, fst(d)) ∧ p = snd(d)",
			"∀y z:A. ∀i j:num. " +
				"    y ∈ X₀ ∧ " +
				"    z ∈ X₀ ∧ " +
				"    i < s(y) ∧ " +
				"    j < s(z) ∧ " +
				"    κ((y, fst(b(y, i))), snd(b(y, i))) = κ((z, fst(b(z, j))), snd(b(z, j))) ⇒ " +
				"    y = z ∧ i = j",
			"r₁ ∈ «records»",
			"r₂ ∈ «records»",
			"p₁ < 4",
			"p₂ < 4",
			"κ(r₁, p₁) = κ(r₂, p₂)",
		},
		Conclusion: "r₁ = r₂ ∧ p₁ = p₂",
		Abbrev: Abbrev{
			{Name: "records", Text: "{r:prod(A, num) | fst(r) ∈ X₀ ∧ snd(r) ∈ U(fst(r))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[A]],
			U *Arrow[A, Set[Nat]],
			s *Arrow[A, Nat],
			b *Arrow2[A, Nat, Prod[Nat, Nat]],
			κ *Arrow2[Prod[A, Nat], Nat, Prod[B, B]],
			r1, r2 *Expr[Prod[A, Nat]],
			p1, p2 *Expr[Nat],
			alone, stubsApart, inR1, inR2, port1, port2, same Fact,
		) {
			offStubs := a.Have(
				"a port off the stubs carries its socket alone: a "+
					"port of a record carrying the same socket is that port",
				Statement{
					Binders: "∀x y:prod(A, num). ∀p q:num.",
					Hypotheses: []string{
						"x ∈ «records»",
						"y ∈ «records»",
						"p < 4",
						"q < 4",
						"κ(x, p) = κ(y, q)",
						"(snd(x), p) ∉ port_boundary(s(fst(x)), b(fst(x)))",
					},
					Conclusion: "x = y ∧ p = q",
				},
				Derive(func(c *Argument) {
					c.FixAs[Prod[A, Nat]]("x")
					y := c.FixAs[Prod[A, Nat]]("y")
					c.FixAs[Nat]("p")
					q := c.FixAs[Nat]("q")
					given := c.Assume()
					c.Show(
						"as the windows say of a dart off their stubs",
						By(
							given,
							alone.At(c.TermAs[A]("fst(x)"), c.TermAs[Prod[Nat, Nat]]("(snd(x), p)"), y, q),
							port_map.PortDartAt,
							pairs.Fst,
							pairs.Snd,
							pairs.PairEta))
				}))
			a.Cases(a.TermAs[Bool](
				"(snd(r₁), p₁) ∈ port_boundary(s(fst(r₁)), b(fst(r₁))) ∧ " +
					"(snd(r₂), p₂) ∈ port_boundary(s(fst(r₂)), b(fst(r₂)))"))
			a.When(
				"both ports are stubs",
				func(q *Argument, stubs Fact) {
					i, j, listed := q.Obtain2As[Nat, Nat](
						"the stubs are listed at i and at j",
						"∃i j:num. "+
							"    i < s(fst(r₁)) ∧ "+
							"    b(fst(r₁), i) = (snd(r₁), p₁) ∧ "+
							"    j < s(fst(r₂)) ∧ "+
							"    b(fst(r₂), j) = (snd(r₂), p₂)",
						By(stubs, port_map.PortBoundaryMember))
					at := q.Conjuncts(
						listed,
						"i lists a stub of window fst(r₁)",
						"the port of r₁",
						"j lists a stub of window fst(r₂)",
						"the port of r₂")
					stubAtPort1, stubAtPort2 := at[1], at[3]
					stubSockets := q.Have(
						"the two stubs carry one socket",
						"κ((fst(r₁), fst(b(fst(r₁), i))), snd(b(fst(r₁), i))) = "+
							"κ((fst(r₂), fst(b(fst(r₂), j))), snd(b(fst(r₂), j)))",
						Simp(Fwd(stubAtPort1), Fwd(stubAtPort2), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(same, pairs.PairEta))
					oneStub := q.Have(
						"so they are one stub of one window",
						"fst(r₁) = fst(r₂) ∧ i = j",
						By(
							stubsApart.At(q.TermAs[A]("fst(r₁)"), q.TermAs[A]("fst(r₂)"), i, j),
							stubSockets,
							inR1,
							inR2,
							listed))
					q.Show(
						"the port of one record",
						By(oneStub, listed, pairs.PairEq, pairs.PairEta))
				})
			a.Otherwise(
				"one of the ports is off its stubs, and carries its socket alone",
				func(q *Argument, off Fact) {
					q.Show(
						"so the two ports are one",
						By(off, inR1, inR2, port1, port2, same, offStubs.At(r1, r2, p1, p2), offStubs.At(r2, r1, p2, p1)))
				})
		}),
})}
