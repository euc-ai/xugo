package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogUnreversed — no port of an alternative's window carries the reverse of one of its stub
// sockets, when no port of a descriptor's window carries the reverse of one of the descriptor's stub
// sockets. A stub of the alternative carries the socket of the descriptor's stub with the same index,
// which no old stub socket reverses. A dart off the stubs is joined to a dart off the stubs carrying
// the reversed socket, which no other port carries, so no stub does.
var CatalogUnreversed = catalogUnreversedThm{family.Add(registry.ProofEntry{
	Name: "CatalogUnreversed",
	Key:  "prop_ae8a67a716fe69c1",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀x:C. " +
			"∀j i:num. " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"∀y:C. y ∈ X₀ ⇒ port_boundary(s(y), b(y)) ⊆ port_darts(U(y))",
			"∀y:C. ∀l u p:num. " +
				"    y ∈ X₀ ∧ l < s(y) ∧ u ∈ U(y) ∧ p < 4 ⇒ " +
				"    κ(ρ(y, u), p) ≠ pair_swap(κ(ρ(y, fst(b(y, l))), snd(b(y, l))))",
			"∀y:C. ∀k:num. " +
				"    y ∈ X₀ ∧ k < Γ(y).count ⇒ port_window(Γ(y).window(k), Γ(y).map(k), s(y), Γ(y).stub(k))",
			"∀y:C. ∀k:num. ∀e:prod(num, num). " +
				"    y ∈ X₀ ∧ " +
				"    k < Γ(y).count ∧ " +
				"    e ∈ port_darts(Γ(y).window(k)) ∧ " +
				"    e ∉ port_boundary(s(y), Γ(y).stub(k)) ⇒ " +
				"    Γ(y).socket(k, fst(Γ(y).map(k, e)), snd(Γ(y).map(k, e))) = " +
				"    pair_swap(Γ(y).socket(k, fst(e), snd(e)))",
			"∀y z:C. ∀k l v p:num. ∀e:prod(num, num). " +
				"    y ∈ X₀ ∧ " +
				"    k < Γ(y).count ∧ " +
				"    e ∈ port_darts(Γ(y).window(k)) ∧ " +
				"    e ∉ port_boundary(s(y), Γ(y).stub(k)) ∧ " +
				"    z ∈ X₀ ∧ " +
				"    l < Γ(z).count ∧ " +
				"    v ∈ Γ(z).window(l) ∧ " +
				"    p < 4 ∧ " +
				"    Γ(z).socket(l, v, p) = Γ(y).socket(k, fst(e), snd(e)) ⇒ " +
				"    z = y ∧ l = k ∧ v = fst(e) ∧ p = snd(e)",
			"∀y:C. ∀k l:num. " +
				"    y ∈ X₀ ∧ k < Γ(y).count ∧ l < s(y) ⇒ " +
				"    Γ(y).socket(k, fst(Γ(y).stub(k, l)), snd(Γ(y).stub(k, l))) = " +
				"    κ(ρ(y, fst(b(y, l))), snd(b(y, l)))",
			"x ∈ X₀",
			"j < Γ(x).count",
			"i < s(x)",
			"d ∈ port_darts(Γ(x).window(j))",
		},
		Conclusion: "Γ(x).socket(j, fst(d), snd(d)) ≠ " +
			"pair_swap(Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))))",
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, CatalogDart],
			ρ *Arrow2[C, Nat, A],
			Γ *Arrow[C, DiskAlternatives[B]],
			x *Expr[C],
			j, i *Expr[Nat],
			d *Expr[CatalogDart],
			oldStubs, unreversed, newWindows, newInside, alone, stubSockets, inX, alternative, index, dart Fact,
		) {
			window := a.TermAs[Set[Nat]]("Γ(x).window(j)")
			stubPair := a.TermAs[CatalogDart]("Γ(x).stub(j, i)")
			opened := a.Have(
				"the alternative is a port map whose stubs are open darts",
				"port_map_on(Γ(x).window(j), Γ(x).map(j)) ∧ "+
					"port_boundary(s(x), Γ(x).stub(j)) ⊆ port_open(Γ(x).window(j), Γ(x).map(j))",
				By(inX, alternative, newWindows.At(x, j), port_map.PortWindowDef))
			stub := a.Have(
				"stub i is a dart of the window in its boundary",
				"Γ(x).stub(j, i) ∈ port_darts(Γ(x).window(j)) ∧ "+
					"Γ(x).stub(j, i) ∈ port_boundary(s(x), Γ(x).stub(j))",
				BySets(index, opened, port_map.PortBoundaryDef, port_map.PortOpenDef))
			a.Cases(a.TermAs[Bool]("d ∈ port_boundary(s(x), Γ(x).stub(j))"))
			a.When(
				"another stub carries an old stub socket, which no old port reverses",
				func(c *Argument, onBoundary Fact) {
					q, at := c.ObtainAs[Nat](
						"d is stub q",
						"∃q:num. q < s(x) ∧ d = Γ(x).stub(j, q)",
						By(
							onBoundary,
							port_map.PortBoundaryMember.At(
								c.TermAs[Nat]("s(x)"), c.TermAs[Fun[Nat, CatalogDart]]("Γ(x).stub(j)"), d)))
					oldStub := c.TermAs[CatalogDart]("b(x, q)")
					oldDart := c.Have(
						"the old stub q is a dart of the old window",
						"b(x, q) ∈ port_darts(U(x))",
						BySets(at, inX, oldStubs.At(x), port_map.PortBoundaryDef))
					c.Show(
						"the two new stubs carry the sockets of the two old stubs",
						By(
							inX,
							alternative,
							index,
							at,
							oldDart,
							stubSockets.At(x, j, i),
							stubSockets.At(x, j, q),
							unreversed.At(x, i, c.TermAs[Nat]("fst(b(x, q))"), c.TermAs[Nat]("snd(b(x, q))")),
							port_map.PortDartMember.At(U.Apply(x), oldStub)))
				})
			a.Otherwise(
				"a dart off the stubs and its mate carry reversed sockets, carried by no stub",
				func(c *Argument, inner Fact) {
					mate := c.TermAs[CatalogDart]("Γ(x).map(j, d)")
					mateInner := c.Have(
						"the mate of d is a dart off the stubs",
						"Γ(x).map(j, d) ∈ port_darts(Γ(x).window(j)) ∧ Γ(x).map(j, d) ∉ port_boundary(s(x), Γ(x).stub(j))",
						BySets(
							dart,
							inner,
							opened,
							port_map.PortMapOnDef.At(window, c.TermAs[Fun[CatalogDart, CatalogDart]]("Γ(x).map(j)")),
							port_map.PortOpenDef))
					mateSocket := c.Have(
						"the mate carries the reverse of the socket of d",
						"Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = "+
							"pair_swap(Γ(x).socket(j, fst(d), snd(d)))",
						By(inX, alternative, dart, inner, newInside.At(x, j, d)))
					stubPort := c.Have(
						"the stub is a port of a vertex of the window",
						"fst(Γ(x).stub(j, i)) ∈ Γ(x).window(j) ∧ snd(Γ(x).stub(j, i)) < 4",
						BySets(stub, port_map.PortDartMember.At(window, stubPair)))
					stubApart := c.Have(
						"the socket of the mate is carried by no other port, so not by the stub",
						"Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) ≠ "+
							"Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d)))",
						By(
							inX,
							alternative,
							stub,
							stubPort,
							mateInner,
							alone.At(
								x,
								x,
								j,
								j,
								c.TermAs[Nat]("fst(Γ(x).stub(j, i))"),
								c.TermAs[Nat]("snd(Γ(x).stub(j, i))"),
								mate),
							pairs.PairEq,
							pairs.PairEta.At(stubPair),
							pairs.PairEta.At(mate)))
					c.Show(
						"so d does not carry the reverse of the stub's socket",
						By(mateSocket, stubApart, pairs.PairSwapSwap))
				})
		}),
})}
