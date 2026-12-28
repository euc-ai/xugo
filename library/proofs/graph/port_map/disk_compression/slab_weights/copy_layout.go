package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyWindowLayout — the wiring of windows copied apart, read at the remainder and the quotient
// of a copy: under the hypotheses of CopyWindowWires, a dart of the copy whose mate under σ lies
// in the same window is carried, read in its window, to its mate under the window's own map, and
// the mate of a dart lies in another window exactly when the dart, read in its window, is one of
// the window's stubs. A dart d of the copy is the copy, in the window its remainder names, of the
// dart it reads as (CopyWindowDarts). Off the stubs σ sends it to the copy in the same window of
// that dart's mate; over a stub it lies in the cut of its window (CopyWindowWires), so its mate, a
// dart of the copy, lies in the copy of another window.
var CopyWindowLayout = copyWindowLayoutThm{family.Add(registry.ProofEntry{
	Name: "CopyWindowLayout",
	Key:  "prop_d8f77ed3da800d1b",
	Reading: "W(j), T(j) and c(j, i) for i < k(j) are the window, the port map and the stubs " +
		"listed at j < N. «copy»(N, W) holds the copies u·N + j of the vertices u of the windows, " +
		"joined by the port map σ, and κ(d) is the socket of a dart d of the copy. «copied»(N, j, " +
		"d) is the copy in window j of a dart d of W(j), and «read»(e) is the dart that a dart e " +
		"of the copy copies, in the window that the remainder of fst(e) by N names.",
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
		Conclusion: "(∀d:prod(num, num). " +
			"    d ∈ port_darts(«copy»(N, W)) ∧ rem(fst(σ(d)), N) = rem(fst(d), N) ⇒ " +
			"    «read»(σ(d)) = T(rem(fst(d), N), «read»(d))) ∧ " +
			"(∀d:prod(num, num). " +
			"    d ∈ port_darts(«copy»(N, W)) ⇒ " +
			"    (rem(fst(σ(d)), N) ≠ rem(fst(d), N) ⇔ " +
			"        «read»(d) ∈ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N)))))",
		Abbrev: Abbrev{
			{Name: "read", Text: "λe:prod(num, num). (div(fst(e), N), snd(e))"},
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
			windows, mapped, reversed, oneToOne, reversedInside, unreversed Fact,
		) {
			copied := a.TermAs[Set[Nat]]("«copy»(N, W)")
			wired := a.Conjuncts(
				GroupPremises(
					windows,
					mapped,
					reversed,
					oneToOne,
					reversedInside,
					unreversed,
					At(knit_catalog.CopyWindowWires, N, W, T, k, c, σ, κ)),
				"σ wires the copy of a window inside as the window is wired",
				"and leaves it exactly at the copies of its stubs")
			wiredInside, cutAtStubs := wired[0], wired[1]
			darts := a.Conjuncts(
				At(knit_catalog.CopyWindowDarts, N, W),
				"a number is a copy when its remainder names a window holding its quotient",
				"division by N maps the copy of a window one-to-one onto the window",
				"a dart of window j is copied to a dart of the copy of window j",
				"a dart of the copy of window j is the copy of a dart of window j")
			copyMembers, copyDarts := darts[0], darts[3]
			decode := a.Have(
				"the copy in window j of a dart leaves j as its remainder and reads as the dart",
				Statement{
					Binders:    "∀j:num. ∀x:prod(num, num).",
					Hypotheses: []string{"j < N"},
					Conclusion: "rem(fst(«copied»(N, j, x)), N) = j ∧ «read»(«copied»(N, j, x)) = x",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					x := p.FixAs[Prod[Nat, Nat]]("x")
					smaller := p.Assume()
					p.Show(
						"j is the remainder and fst(x) the quotient of fst(x)·N + j by N",
						By(
							smaller,
							nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(x)")),
							pairs.Fst,
							pairs.Snd,
							pairs.PairEta.At(x)))
				}))
			home := a.Have(
				"a dart of the copy is a dart of the copy of the window its remainder names",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))"},
					Conclusion: "rem(fst(d), N) < N ∧ d ∈ port_darts(«window»(N, W, rem(fst(d), N)))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					p.Show(
						"its vertex is a copy, in the window of its remainder",
						By(
							dart,
							copyMembers,
							port_map.PortDartMember.At(copied, d),
							port_map.PortDartMember.At(
								p.TermAs[Set[Nat]]("«window»(N, W, rem(fst(d), N))"), d)))
				}))
			core := a.Have(
				"off the stubs the mate of a dart stays in its window and reads "+
					"as the window's mate, and over a stub it leaves the window",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))"},
					Conclusion: "(«read»(d) ∉ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N))) ⇒ " +
						"    rem(fst(σ(d)), N) = rem(fst(d), N) ∧ «read»(σ(d)) = T(rem(fst(d), N), «read»(d))) ∧ " +
						"(«read»(d) ∈ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N))) ⇒ " +
						"    rem(fst(σ(d)), N) ≠ rem(fst(d), N))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					j := p.TermAs[Nat]("rem(fst(d), N)")
					read := p.TermAs[Prod[Nat, Nat]]("«read»(d)")
					mate := p.TermAs[Prod[Nat, Nat]]("σ(d)")
					decoded := p.Have(
						"d is the copy, in the window its remainder names, of the dart it reads as",
						"rem(fst(d), N) < N ∧ "+
							"«read»(d) ∈ port_darts(W(rem(fst(d), N))) ∧ "+
							"d = «copied»(N, rem(fst(d), N), «read»(d))",
						By(dart, home.At(d), copyDarts.At(j, d)))
					mateHome := p.Have(
						"the mate of d is a dart of the copy, in the window its own remainder names",
						"σ(d) ∈ port_darts(«copy»(N, W)) ∧ σ(d) ∈ port_darts(«window»(N, W, rem(fst(σ(d)), N)))",
						By(dart, mapped, home.At(mate), port_map.PortMapOnDef.At(copied, σ)))
					p.Cases(p.TermAs[Bool]("«read»(d) ∈ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N)))"))
					p.When(
						"over a stub, d lies in the cut of its window",
						func(q *Argument, stub Fact) {
							count := q.TermAs[Nat]("k(rem(fst(d), N))")
							stubs := q.TermAs[Set[Nat]]("{i:num | i < k(rem(fst(d), N))}")
							window := q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c(rem(fst(d), N))")
							listing := q.TermAs[Fun[Nat, Prod[Nat, Nat]]](
								"λi:num. «copied»(N, rem(fst(d), N), c(rem(fst(d), N), i))")
							index := q.Have(
								"d reads as a stub of its window",
								"∃i:num. i < k(rem(fst(d), N)) ∧ «read»(d) = c(rem(fst(d), N), i)",
								By(stub, port_map.PortBoundaryDef.At(count, window), set_basic.InImage.At(window, stubs, read)))
							listed := q.Have(
								"so d is the copy of a stub",
								"d ∈ port_boundary(k(rem(fst(d), N)), λi:num. «copied»(N, rem(fst(d), N), c(rem(fst(d), N), i)))",
								By(
									index,
									decoded,
									port_map.PortBoundaryDef.At(count, listing),
									set_basic.InImage.At(listing, stubs, d)))
							outside := q.Have(
								"which σ pairs outside the copy of its window",
								"σ(d) ∉ port_darts(«window»(N, W, rem(fst(d), N)))",
								BySets(listed, decoded, cutAtStubs.At(j)))
							q.Show(
								"so the mate of d has another remainder",
								By(stub, outside, mateHome))
						})
					p.Otherwise(
						"off the stubs, σ carries d to the copy in its window of the window's mate",
						func(q *Argument, off Fact) {
							carried := q.Have(
								"the mate of d is the copy, in the window of d, of the mate of the dart d reads as",
								"σ(d) = «copied»(N, rem(fst(d), N), T(rem(fst(d), N), «read»(d)))",
								By(off, decoded, wiredInside.At(j, read)))
							q.Show(
								"which leaves the remainder of d and reads as that mate",
								By(off, carried, decoded, decode.At(j, q.TermAs[Prod[Nat, Nat]]("T(rem(fst(d), N), «read»(d))"))))
						})
				}))
			stays := a.Have(
				"a dart whose mate has its remainder reads, under σ, as the window's mate",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))", "rem(fst(σ(d)), N) = rem(fst(d), N)"},
					Conclusion: "«read»(σ(d)) = T(rem(fst(d), N), «read»(d))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					same := p.Assume()
					p.Show(
						"it is no stub, a stub's mate leaving the window",
						By(same, core.At(d)))
				}))
			leaves := a.Have(
				"the mate of a dart has another remainder exactly when the dart reads as a stub",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))"},
					Conclusion: "rem(fst(σ(d)), N) ≠ rem(fst(d), N) ⇔ " +
						"«read»(d) ∈ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N)))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					p.Show(
						"by the two cases",
						By(dart, core.At(d)))
				}))
			a.Show(
				"so σ is read in each window as the window's map, and leaves it exactly over its stubs",
				By(stays, leaves))
		}),
})}
