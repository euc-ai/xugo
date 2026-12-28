package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyWindowDarts — windows copied apart, vertex u of window j as u·N + j, are read back off the
// copies: a number is a copy exactly when its remainder by N names a window holding its quotient,
// division by N maps the copy of window j one-to-one onto the window, and the darts of the copy of
// window j are the copies of the darts of the window, a dart e of it the copy of (div(fst(e), N),
// snd(e)). Division by N is unique, so the copy u·N + j leaves j and u as its remainder and
// quotient.
var CopyWindowDarts = copyWindowDartsThm{family.Add(registry.ProofEntry{
	Name: "CopyWindowDarts",
	Key:  "prop_ebeea1d752ace529",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. ∀W:(num → set(num)).",
		Conclusion: "(∀v:num. v ∈ «copy»(N, W) ⇔ rem(v, N) < N ∧ div(v, N) ∈ W(rem(v, N))) ∧ " +
			"(∀j:num. " +
			"    j < N ⇒ " +
			"    injective_on(«window»(N, W, j), λv:num. div(v, N)) ∧ " +
			"    image(λv:num. div(v, N), «window»(N, W, j)) = W(j)) ∧ " +
			"(∀j:num. ∀d:prod(num, num). " +
			"    j < N ∧ d ∈ port_darts(W(j)) ⇒ «copied»(N, j, d) ∈ port_darts(«window»(N, W, j))) ∧ " +
			"(∀j:num. ∀e:prod(num, num). " +
			"    e ∈ port_darts(«window»(N, W, j)) ⇒ " +
			"    (div(fst(e), N), snd(e)) ∈ port_darts(W(j)) ∧ e = «copied»(N, j, (div(fst(e), N), snd(e))))",
	},
		func(a *Argument, N *Expr[Nat], W *Arrow[Nat, Set[Nat]]) {
			encoded := a.Have(
				"each vertex of each window has its copy",
				"∀j u:num. j < N ∧ u ∈ W(j) ⇒ u * N + j ∈ «copy»(N, W)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					p.FixAs[Nat]("u")
					vertex := p.Assume()
					p.Show(
						"the copy of a vertex is a copy",
						BySets(vertex))
				}))
			decoded := a.Have(
				"so a copy is the copy of vertex div(v, N) of window rem(v, N)",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ «copy»(N, W)",
					},
					Conclusion: "rem(v, N) < N ∧ div(v, N) ∈ W(rem(v, N)) ∧ v = div(v, N) * N + rem(v, N)",
				},
				Derive(func(p *Argument) {
					p.FixAs[Nat]("v")
					isCopy := p.Assume()
					p.Show(
						"read the window and the vertex off the copy",
						BySets(At(nat_div_mod.DivModMultAdd, N), isCopy))
				}))
			vertices := a.Have(
				"a number is a copy exactly when its remainder names a window holding its quotient",
				"∀v:num. v ∈ «copy»(N, W) ⇔ rem(v, N) < N ∧ div(v, N) ∈ W(rem(v, N))",
				Derive(func(p *Argument) {
					v := p.FixAs[Nat]("v")
					p.Iff()
					p.Forward(
						"a copy is read off by its remainder and quotient",
						func(b *Argument, isCopy Fact) {
							b.Show(
								"its remainder is below N and names a window holding its quotient",
								By(decoded.At(v), isCopy))
						})
					p.Backward(
						"a remainder naming a window that holds the quotient makes a copy",
						func(b *Argument, read Fact) {
							positive := b.Have(
								"a remainder below N leaves N nonzero",
								"N ≠ 0",
								ByArith(read))
							b.Show(
								"v is the copy of its quotient in the window of its remainder",
								By(
									read,
									positive,
									encoded.At(b.TermAs[Nat]("rem(v, N)"), b.TermAs[Nat]("div(v, N)")),
									nat_div_mod.Division.At(v, N)))
						})
				}))
			oneToOne := a.Have(
				"division by N is one-to-one on the copy of a window",
				"∀j:num. j < N ⇒ injective_on(«window»(N, W, j), λv:num. div(v, N))",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					p.Assume()
					sameQuotient := p.Have(
						"two copies in one window with one quotient are one",
						"∀v w:num. v ∈ «window»(N, W, j) ∧ w ∈ «window»(N, W, j) ∧ div(v, N) = div(w, N) ⇒ v = w",
						Derive(func(b *Argument) {
							v := b.FixAs[Nat]("v")
							w := b.FixAs[Nat]("w")
							given := b.Assume()
							b.Show(
								"each is its quotient times N plus j",
								BySets(given, decoded.At(v), decoded.At(w)))
						}))
					p.Show(
						"so division is one-to-one there",
						By(sameQuotient, functions.InjectiveOnDef))
				}))
			onto := a.Have(
				"and maps it onto the window",
				"∀j:num. j < N ⇒ image(λv:num. div(v, N), «window»(N, W, j)) = W(j)",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					below := p.Assume()
					quotient := p.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)")
					window := p.TermAs[Set[Nat]]("«window»(N, W, j)")
					members := p.Have(
						"the quotients of the copies in window j are the vertices of window j",
						"∀u:num. u ∈ image(λv:num. div(v, N), «window»(N, W, j)) ⇔ u ∈ W(j)",
						Derive(func(b *Argument) {
							u := b.FixAs[Nat]("u")
							b.Iff()
							b.Forward(
								"a quotient of a copy in window j is a vertex of window j",
								func(c *Argument, image Fact) {
									v, preimage := c.ObtainAs[Nat](
										"u is the quotient of a copy v in window j",
										"∃v:num. u = div(v, N) ∧ v ∈ «window»(N, W, j)",
										By(image, set_basic.InImage.At(quotient, window, u)))
									c.Show(
										"read off the copy",
										BySets(preimage, decoded.At(v)))
								})
							b.Backward(
								"a vertex of window j is the quotient of its copy",
								func(c *Argument, vertex Fact) {
									c.Show(
										"its copy lies in window j",
										By(
											vertex,
											below,
											encoded.At(j, u),
											nat_div_mod.DivModMultAdd.At(N, j, u),
											set_basic.InImage.At(quotient, window, u)))
								})
						}))
					p.Show(
						"so the image is the window",
						By(members, set_basic.Extension))
				}))
			// The darts of the copy of a window are the copies of the darts of the window.
			copiedIn := a.Have(
				"a dart of window j is copied to a dart of the copy of window j",
				Statement{
					Binders:    "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < N", "d ∈ port_darts(W(j))"},
					Conclusion: "«copied»(N, j, d) ∈ port_darts(«window»(N, W, j))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					vertex := p.TermAs[Nat]("fst(d)")
					p.Show(
						"its vertex is copied into the window, its port kept",
						By(
							dart,
							encoded.At(j, vertex),
							nat_div_mod.DivModMultAdd.At(N, j, vertex),
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("W(j)"), d),
							port_map.PortDartAt.At(
								p.TermAs[Set[Nat]]("«window»(N, W, j)"),
								p.TermAs[Nat]("fst(d) * N + j"),
								p.TermAs[Nat]("snd(d)"))))
				}))
			decodedDart := a.Have(
				"a dart e of the copy of window j is the copy of the dart (div(fst(e), N), snd(e)) of window j",
				Statement{
					Binders:    "∀j:num. ∀e:prod(num, num).",
					Hypotheses: []string{"e ∈ port_darts(«window»(N, W, j))"},
					Conclusion: "(div(fst(e), N), snd(e)) ∈ port_darts(W(j)) ∧ " +
						"e = «copied»(N, j, (div(fst(e), N), snd(e)))",
				},
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					e := p.FixAs[Prod[Nat, Nat]]("e")
					dart := p.Assume()
					inWindow := p.Have(
						"its vertex is a copy with remainder j, and its port is below 4",
						"fst(e) ∈ «copy»(N, W) ∧ rem(fst(e), N) = j ∧ snd(e) < 4",
						BySets(dart, port_map.PortDartMember.At(p.TermAs[Set[Nat]]("«window»(N, W, j)"), e)))
					vertex := p.TermAs[Nat]("fst(e)")
					inside := p.Have(
						"so the quotient is a vertex of window j",
						"(div(fst(e), N), snd(e)) ∈ port_darts(W(j))",
						By(
							inWindow,
							decoded.At(vertex),
							port_map.PortDartAt.At(
								p.TermAs[Set[Nat]]("W(j)"),
								p.TermAs[Nat]("div(fst(e), N)"),
								p.TermAs[Nat]("snd(e)"))))
					p.Show(
						"and e is its copy",
						By(inside, inWindow, decoded.At(vertex), pairs.PairEta.At(e), pairs.Fst, pairs.Snd))
				}))
			a.Show(
				"so the copies are read back as their windows",
				By(vertices, oneToOne, onto, copiedIn, decodedDart))
		}),
})}
