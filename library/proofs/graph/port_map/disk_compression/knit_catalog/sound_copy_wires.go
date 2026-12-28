package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyWindowWires — windows copied apart, vertex u of window j as u·N + j, under a port map whose
// sockets are one-to-one and reversed along each of its pairs, are wired inside as the windows are
// and leave each window exactly at the copies of its stubs, once the sockets of a window reverse
// along its own pairs off its stubs and no port of a window carries the reverse of one of its stub
// sockets. A dart off the stubs and its mate in the window carry reversed sockets, as the dart and
// its mate under σ do, so the one-to-one sockets make the two mates one, and the dart stays in its
// window; a stub's mate under σ carries the reverse of the stub's socket, which no port of the
// window carries, so it lies outside the window.
var CopyWindowWires = copyWindowWiresThm{family.Add(registry.ProofEntry{
	Name: "CopyWindowWires",
	Key:  "prop_af9e2bc0d90f2450",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. " +
			"∀W:(num → set(num)). " +
			"∀T:(num → prod(num, num) → prod(num, num)). " +
			"∀k:(num → num). " +
			"∀c:(num → num → prod(num, num)). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀κ:(prod(num, num) → prod(B, B)).",
		Hypotheses: []string{
			"∀j:num. j < N ⇒ port_map_on(W(j), T(j)) ∧ port_boundary(k(j), c(j)) ⊆ port_darts(W(j))",
			"port_map_on(«copy»(N, W), σ)",
			"∀d:prod(num, num). d ∈ port_darts(«copy»(N, W)) ⇒ κ(σ(d)) = pair_swap(κ(d))",
			"injective_on(port_darts(«copy»(N, W)), κ)",
			"∀j:num. ∀d:prod(num, num). " +
				"    j < N ∧ d ∈ port_darts(W(j)) ∧ d ∉ port_boundary(k(j), c(j)) ⇒ " +
				"    κ(«copied»(N, j, T(j, d))) = pair_swap(κ(«copied»(N, j, d)))",
			"∀j i:num. ∀d:prod(num, num). " +
				"    j < N ∧ i < k(j) ∧ d ∈ port_darts(W(j)) ⇒ " +
				"    κ(«copied»(N, j, d)) ≠ pair_swap(κ(«copied»(N, j, c(j, i))))",
		},
		Conclusion: "(∀j:num. ∀d:prod(num, num). " +
			"    j < N ∧ d ∈ port_darts(W(j)) ∧ d ∉ port_boundary(k(j), c(j)) ⇒ " +
			"    σ(«copied»(N, j, d)) = «copied»(N, j, T(j, d))) ∧ " +
			"(∀j:num. j < N ⇒ port_boundary(k(j), λi:num. «copied»(N, j, c(j, i))) = «cut»(j))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λj:num. " +
				"    {d:prod(num, num) | " +
				"        d ∈ port_darts(«window»(N, W, j)) ∧ σ(d) ∉ port_darts(«window»(N, W, j))}"},
		},
	},
		func(
			a *Argument,
			N *Expr[Nat],
			W *Arrow[Nat, Set[Nat]],
			T *Arrow2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]],
			k *Arrow[Nat, Nat],
			c *Arrow2[Nat, Nat, Prod[Nat, Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			κ *Arrow[Prod[Nat, Nat], Prod[B, B]],
			windows, mapped, reversed, oneToOne, inside, unreversed Fact,
		) {
			copyVertices := a.TermAs[Set[Nat]]("«copy»(N, W)")
			// The darts of the copy of a window are the copies of the darts of the window.
			darts := a.Conjuncts(
				At(CopyWindowDarts, N, W),
				"a number is a copy when its remainder names a window holding its quotient",
				"division by N maps the copy of a window one-to-one onto the window",
				"a dart of window j is copied to a dart of the copy of window j",
				"a dart of the copy of window j is the copy of a dart of window j")
			copiedIn, decodedDart := darts[2], darts[3]
			inCopy := a.Have(
				"the copy of a window lies in the copy",
				"∀j:num. ∀e:prod(num, num). e ∈ port_darts(«window»(N, W, j)) ⇒ e ∈ port_darts(«copy»(N, W))",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					e := p.FixAs[Prod[Nat, Nat]]("e")
					dart := p.Assume()
					p.Show(
						"a vertex of the copy of a window is a copy",
						BySets(
							dart,
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("«window»(N, W, j)"), e),
							port_map.PortDartMember.At(copyVertices, e)))
				}))
			// Off the stubs, σ pairs the copies as T pairs the darts.
			wires := a.Have(
				"σ pairs the copy of a dart off the stubs with the copy of its mate",
				Statement{
					Binders:    "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < N", "d ∈ port_darts(W(j))", "d ∉ port_boundary(k(j), c(j))"},
					Conclusion: "σ(«copied»(N, j, d)) = «copied»(N, j, T(j, d))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					inner := p.Assume()
					mate := p.TermAs[Prod[Nat, Nat]]("T(j, d)")
					dart := p.TermAs[Prod[Nat, Nat]]("«copied»(N, j, d)")
					mateIn := p.Have(
						"the mate of d under T(j) is a dart of window j",
						"T(j, d) ∈ port_darts(W(j))",
						By(
							inner,
							windows.At(j),
							port_map.PortMapOnDef.At(
								p.TermAs[Set[Nat]]("W(j)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("T(j)"))))
					copies := p.Have(
						"the copies of d and of its mate are darts of the copy",
						"«copied»(N, j, d) ∈ port_darts(«copy»(N, W)) ∧ «copied»(N, j, T(j, d)) ∈ port_darts(«copy»(N, W))",
						By(
							inner,
							mateIn,
							copiedIn.At(j, d),
							copiedIn.At(j, mate),
							inCopy.At(j, dart),
							inCopy.At(j, p.TermAs[Prod[Nat, Nat]]("«copied»(N, j, T(j, d))"))))
					image := p.Have(
						"and so is the mate of the copy of d under σ",
						"σ(«copied»(N, j, d)) ∈ port_darts(«copy»(N, W))",
						By(mapped, copies, port_map.PortMapOnDef.At(copyVertices, σ)))
					p.Show(
						"both mates carry the reverse of the socket of the copy of d, and the sockets are one-to-one",
						By(
							inner,
							copies,
							image,
							reversed.At(dart),
							inside.At(j, d),
							oneToOne,
							functions.InjectiveOnDef.At(p.TermAs[Set[Prod[Nat, Nat]]]("port_darts(«copy»(N, W))"), κ)))
				}))
			// The stubs leave their windows, and only they do.
			leaves := a.Have(
				"the copy of a stub is a dart of the copy of its window that σ pairs outside it",
				Statement{
					Binders:    "∀j i:num.",
					Hypotheses: []string{"j < N", "i < k(j)"},
					Conclusion: "«copied»(N, j, c(j, i)) ∈ port_darts(«window»(N, W, j)) ∧ " +
						"σ(«copied»(N, j, c(j, i))) ∉ port_darts(«window»(N, W, j))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					i := p.FixAs[Nat]("i")
					stub := p.Assume()
					copiedStub := p.TermAs[Prod[Nat, Nat]]("«copied»(N, j, c(j, i))")
					stubDart := p.Have(
						"a stub is a dart of its window",
						"c(j, i) ∈ port_darts(W(j))",
						BySets(stub, windows.At(j), port_map.PortBoundaryDef))
					copiedDart := p.Have(
						"so its copy is a dart of the copy of the window, and of the copy",
						"«copied»(N, j, c(j, i)) ∈ port_darts(«window»(N, W, j)) ∧ "+
							"«copied»(N, j, c(j, i)) ∈ port_darts(«copy»(N, W))",
						By(stub, stubDart, copiedIn.At(j, p.TermAs[Prod[Nat, Nat]]("c(j, i)")), inCopy.At(j, copiedStub)))
					p.Show(
						"its mate carries the reverse of its socket, which no port of the window carries",
						By(
							stub,
							copiedDart,
							decodedDart.At(j, p.TermAs[Prod[Nat, Nat]]("σ(«copied»(N, j, c(j, i)))")),
							reversed.At(copiedStub),
							unreversed.At(
								j,
								i,
								p.TermAs[Prod[Nat, Nat]](
									"(div(fst(σ(«copied»(N, j, c(j, i)))), N), snd(σ(«copied»(N, j, c(j, i)))))"))))
				}))
			stubsOnly := a.Have(
				"a dart of the copy of a window that σ pairs outside it is the copy of a stub",
				Statement{
					Binders: "∀j:num. ∀e:prod(num, num).",
					Hypotheses: []string{
						"j < N",
						"e ∈ port_darts(«window»(N, W, j))",
						"σ(e) ∉ port_darts(«window»(N, W, j))",
					},
					Conclusion: "∃i:num. i < k(j) ∧ e = «copied»(N, j, c(j, i))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					e := p.FixAs[Prod[Nat, Nat]]("e")
					leaving := p.Assume()
					original := p.TermAs[Prod[Nat, Nat]]("(div(fst(e), N), snd(e))")
					dart := p.Have(
						"e is the copy of a dart of window j",
						"(div(fst(e), N), snd(e)) ∈ port_darts(W(j)) ∧ e = «copied»(N, j, (div(fst(e), N), snd(e)))",
						By(leaving, decodedDart.At(j, e)))
					stub := p.Have(
						"that dart is a stub, since σ keeps the copy of a dart off the stubs inside the window",
						"(div(fst(e), N), snd(e)) ∈ port_boundary(k(j), c(j))",
						By(
							leaving,
							dart,
							wires.At(j, original),
							windows.At(j),
							copiedIn.At(j, p.TermAs[Prod[Nat, Nat]]("T(j, (div(fst(e), N), snd(e)))")),
							port_map.PortMapOnDef.At(
								p.TermAs[Set[Nat]]("W(j)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("T(j)"))))
					p.Show(
						"so e is the copy of a stub",
						BySets(stub, dart, port_map.PortBoundaryDef))
				}))
			cutMembers := a.Have(
				"the copies of the stubs of window j are the darts σ pairs outside the copy of the window",
				Statement{
					Binders:    "∀j:num. ∀e:prod(num, num).",
					Hypotheses: []string{"j < N"},
					Conclusion: "e ∈ port_boundary(k(j), λi:num. «copied»(N, j, c(j, i))) ⇔ e ∈ «cut»(j)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					e := p.FixAs[Prod[Nat, Nat]]("e")
					below := p.Assume()
					listing := p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. «copied»(N, j, c(j, i))")
					stubs := p.TermAs[Set[Nat]]("{i:num | i < k(j)}")
					p.Iff()
					p.Forward(
						"the copy of a stub leaves its window",
						func(b *Argument, listed Fact) {
							i, stub := b.ObtainAs[Nat](
								"e is the copy of stub i",
								"∃i:num. i < k(j) ∧ e = «copied»(N, j, c(j, i))",
								By(
									listed,
									port_map.PortBoundaryDef.At(b.TermAs[Nat]("k(j)"), listing),
									set_basic.InImage.At(listing, stubs, e)))
							b.Show(
								"and leaves the copy of window j",
								By(below, stub, leaves.At(j, i)))
						})
					p.Backward(
						"a dart leaving the copy of its window is the copy of a stub",
						func(b *Argument, leaving Fact) {
							b.Show(
								"so it is listed",
								By(
									leaving,
									below,
									stubsOnly.At(j, e),
									port_map.PortBoundaryDef.At(b.TermAs[Nat]("k(j)"), listing),
									set_basic.InImage.At(listing, stubs, e)))
						})
				}))
			a.Show(
				"so σ is wired inside each window as the window is, and leaves it at the copies of its stubs",
				By(wires, cutMembers, set_basic.Extension))
		}),
})}
