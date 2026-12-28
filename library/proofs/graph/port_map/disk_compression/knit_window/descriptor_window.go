package knit_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PartWindow — a part of an assembly whose sockets name the parts is a window of records: let σ
// join every dart of V to one carrying the reversed socket, let the own half of the socket at each
// dart name, through peer, the part q of its vertex, and let the part {v ∈ V | q(v) = i} be
// connected. Cut at the darts leaving it, the part is a window of records (disk_window): a
// connected port map whose stubs, the darts leaving it, are openings listed once each by c, a dart
// of the part that is no stub being joined inside it to one carrying its reversed socket, no port
// of the part carrying the reverse of the socket of a stub, and every pair of zero-sum lists
// lifting along c to two flows of the part whose total is the area of the lists; and a dart of the
// part is a stub exactly when its socket joins two parts. The port map and its connectivity are
// PortInternalMap and PortInternalConnected. OpenRouting lists the stubs, card(«cut») of them, so
// once each (ListingInjective), and lifts the lists. The socket at a dart of the part names the
// part of its vertex and, through the join, the part of the vertex across, so it joins two parts
// exactly when the dart leaves the part; the reverse of a stub's socket names another part at its
// own end, which no port of the part does.
var PartWindow = partWindowThm{family.Add(registry.ProofEntry{
	Name: "PartWindow",
	Key:  "prop_7dadf47b776a9fda",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀f:(num → A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀q:(num → C). " +
			"∀peer:(B → C). " +
			"∀i:C.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «socket»(σ(d)) = pair_swap(«socket»(d))",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ peer(fst(«socket»(d))) = q(fst(d))",
			"graph_connected(«part», port_simple(σ))",
		},
		Conclusion: "∃k:num. ∃c:(num → prod(num, num)). " +
			"    disk_window(«part», port_internal(«part», σ), k, c, f, κ) ∧ " +
			"    port_boundary(k, c) = «cut» ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(«part») ⇒ " +
			"        (peer(fst(«socket»(d))) ≠ peer(snd(«socket»(d))) ⇔ d ∈ port_boundary(k, c)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "part", Text: "{v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(«part») ∧ σ(d) ∉ port_darts(«part»)}"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			f *Arrow[Nat, A],
			κ *Arrow2[A, Nat, Prod[B, B]],
			q *Arrow[Nat, C],
			peer *Arrow[B, C],
			i *Expr[C],
			mapped, joined, own, connected Fact,
		) {
			part := a.TermAs[Set[Nat]]("«part»")
			inner := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part», σ)")
			cut := a.TermAs[Set[Prod[Nat, Nat]]]("«cut»")
			size := a.TermAs[Nat]("card(«cut»)")
			within := a.Have(
				"the part lies in V",
				"«part» ⊆ V",
				BySets())
			window := a.Have(
				"cut at the darts leaving it, the part is a connected port map in which those darts are openings",
				"port_map_on(«part», port_internal(«part», σ)) ∧ "+
					"graph_connected(«part», port_simple(port_internal(«part», σ))) ∧ "+
					"«cut» ⊆ port_open(«part», port_internal(«part», σ))",
				BySets(
					mapped,
					within,
					connected,
					port_map.PortInternalMap.At(V, part, σ),
					port_map.PortInternalConnected.At(V, part, σ),
					port_map.PortInternalDef,
					port_map.PortOpenDef))
			c, _, routing := a.Obtain2As[Fun[Nat, Prod[Nat, Nat]], Fun[Prod[Nat, Nat], Fun[Nat, Real]]](
				"OpenRouting lists the stubs as c and lifts every zero-sum list along c linearly by L",
				"∃c:(num → prod(num, num)). ∃L:(prod(num, num) → num → real). "+
					"    port_boundary(card(«cut»), c) = «cut» ∧ "+
					"    (∀x y:(num → real). "+
					"        Σ_{j<card(«cut»)} x(j) = &0 ∧ Σ_{j<card(«cut»)} y(j) = &0 ⇒ "+
					"        port_flow(«part», port_internal(«part», σ), «cut», port_lift(card(«cut»), L, x)) ∧ "+
					"        (∀j:num. j < card(«cut») ⇒ port_lift(card(«cut»), L, x, c(j)) = x(j)) ∧ "+
					"        port_total(«part», port_lift(card(«cut»), L, x), port_lift(card(«cut»), L, y)) = "+
					"        port_area(card(«cut»), x, y))",
				By(window, port_map.OpenRouting.At(part, inner, cut, size)))
			listed := a.Conjuncts(
				routing,
				"c lists the stubs",
				"L lifts along c")
			stubsListed, lifting := listed[0], listed[1]
			once := a.Have(
				"c lists the stubs once each, being card(«cut») entries for card(«cut») stubs",
				"injective_on({j:num | j < card(«cut»)}, c)",
				By(stubsListed, port_map.PortBoundaryDef.At(size, c), port_map.ListingInjective.At(cut, c)))
			inside := a.Have(
				"a dart of the part that is no stub is joined inside "+
					"the part as σ joins it, to the reversed socket",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«part»)", "d ∉ «cut»"},
					Conclusion: "«socket»(port_internal(«part», σ, d)) = pair_swap(«socket»(d))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					kept := b.Assume()
					b.Show(
						"port_internal keeps the pair of σ at d, both its darts lying over the part",
						BySets(
							kept,
							joined.At(d),
							port_map.PortDartsMonotone.At(part, V),
							port_map.PortInternalDef.At(part, σ, d)))
				}))
			crossing := a.Have(
				"the socket at a dart of the part joins two parts exactly when the dart is a stub",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«part»)"},
					Conclusion: "peer(fst(«socket»(d))) ≠ peer(snd(«socket»(d))) ⇔ d ∈ «cut»",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					over := b.Assume()
					darts := b.Have(
						"d and σ(d) are darts of V",
						"d ∈ port_darts(V) ∧ σ(d) ∈ port_darts(V)",
						BySets(over, mapped, port_map.PortMapOnDef, port_map.PortDartMember))
					ends := b.Have(
						"the socket at d names the part of the vertex of d "+
							"and, through the join, the part of the vertex of σ(d)",
						"peer(fst(«socket»(d))) = q(fst(d)) ∧ peer(snd(«socket»(d))) = q(fst(σ(d)))",
						By(own.At(d), own.At(σ.Apply(d)), joined.At(d), darts, pairs.PairSwapDef, pairs.Fst, pairs.Snd))
					b.Show(
						"so it joins two parts exactly when σ(d) lies outside the part",
						BySets(over, ends, darts, port_map.PortDartMember))
				}))
			unmatched := a.Have(
				"no port of the part carries the reverse of the socket of a stub",
				"∀j u p:num. j < card(«cut») ∧ u ∈ «part» ∧ p < 4 ⇒ κ(f(u), p) ≠ pair_swap(«socket»(c(j)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					u := b.FixAs[Nat]("u")
					p := b.FixAs[Nat]("p")
					given := b.Assume()
					stub := b.TermAs[Prod[Nat, Nat]]("c(j)")
					leaves := b.Have(
						"c(j) is a stub",
						"c(j) ∈ «cut»",
						By(
							given,
							stubsListed,
							port_map.PortBoundaryDef.At(size, c),
							set_basic.InImage.At(c, b.TermAs[Set[Nat]]("{j:num | j < card(«cut»)}"), stub)))
					sides := b.Have(
						"its socket names the part i at its own end and another part at the far end",
						"peer(fst(«socket»(c(j)))) = i ∧ peer(snd(«socket»(c(j)))) ≠ i",
						BySets(leaves, crossing.At(stub), own.At(stub), within, port_map.PortDartMember))
					home := b.Have(
						"the socket at port p of u names the part i at its own end",
						"peer(fst(κ(f(u), p))) = i",
						BySets(
							given,
							own.At(b.TermAs[Prod[Nat, Nat]]("(u, p)")),
							port_map.PortDartAt.At(V, u, p),
							pairs.Fst,
							pairs.Snd))
					b.Show(
						"so it is not the reverse of the stub's socket, whose far end names another part",
						By(sides, home, pairs.PairSwapDef, pairs.Fst, pairs.Snd))
				}))
			lifted := a.Have(
				"two zero-sum lists lift to two flows of the part, cut at its stubs, with the area of the lists",
				"port_lifts(«part», port_internal(«part», σ), «cut», card(«cut»), c)",
				Simp(Fwd(port_map.PortLiftsDef)),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Fun[Nat, Real]]("x"), b.FixAs[Fun[Nat, Real]]("y")
					zero := b.Assume()
					b.Take(b.TermAs[Fun[Prod[Nat, Nat], Real]]("port_lift(card(«cut»), L, x)"))
					b.Take(b.TermAs[Fun[Prod[Nat, Nat], Real]]("port_lift(card(«cut»), L, y)"))
					b.Show(
						"each lift is a flow with the listed values, and the two have the area of the lists",
						By(lifting.At(x, y), lifting.At(y, x), zero))
				}))
			a.Take(size)
			a.Take(c)
			a.Do(
				Simp(Fwd(DiskWindowDef), Fwd(port_map.PortWindowDef)),
				stubsListed.Rw())
			a.Show(
				"so k = card(«cut») and the listing c serve",
				By(window, once, inside, crossing, unmatched, lifted))
		}),
})}
