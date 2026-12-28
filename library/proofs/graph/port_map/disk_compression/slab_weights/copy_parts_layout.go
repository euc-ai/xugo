package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CopyPartsLayout — windows listed one-to-one and copied apart, joined by a port map along the
// reversed one-to-one sockets of their records, are an assembly cut into those windows: the
// copies list exactly the records of the windows, their parts are the listed ones, each part is
// laid out by the quotient one-to-one onto its window, σ inside a part is the window's map, and a
// dart leaves its part exactly when it reads as a stub of its window. The copy of a dart of
// window j carries the record of the dart's vertex, so the sockets of the copies reverse inside a
// window and no port carries the reverse of a stub's socket, which is what CopyWindowLayout asks;
// a part is named by a remainder, the listing being one-to-one, and a copy names its window and
// its vertex as its remainder and quotient (CopyWindowDarts).
var CopyPartsLayout = copyPartsLayoutThm{family.Add(registry.ProofEntry{
	Name: "CopyPartsLayout",
	Key:  "prop_33fde822d6b63e62",
	Reading: "W(j), T(j) and c(j, i) for i < k(j) are the window, the port map and the stubs " +
		"listed at j < N, r(j, u) is the record at the vertex u of window j and κ(a, p) the socket " +
		"of port p of a record a; y(j) names the part listed at j. «copy»(N, W) holds the copies u·N " +
		"+ j of the vertices, joined by the port map σ; «record»(v) and «part»(v) are the record and " +
		"the part of a copy v, read at its remainder and quotient by N, and port_dart_map(λv:num. " +
		"div(v, N), e) is the dart of its window that a dart e of the copy copies.",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. " +
			"∀W:(num → set(num)). " +
			"∀T:(num → prod(num, num) → prod(num, num)). " +
			"∀k:(num → num). " +
			"∀c:(num → num → prod(num, num)). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀r:(num → num → A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀y:(num → C).",
		Hypotheses: []string{
			"∀j:num. j < N ⇒ W(j) ≠ ∅ ∧ port_map_on(W(j), T(j)) ∧ port_boundary(k(j), c(j)) ⊆ port_darts(W(j))",
			"port_map_on(«copy»(N, W), σ)",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(«copy»(N, W)) ⇒ " +
				"    κ(«record»(fst(σ(d))), snd(σ(d))) = pair_swap(κ(«record»(fst(d)), snd(d)))",
			"injective_on(port_darts(«copy»(N, W)), λd:prod(num, num). κ(«record»(fst(d)), snd(d)))",
			"∀j:num. ∀d:prod(num, num). " +
				"    j < N ∧ d ∈ port_darts(W(j)) ∧ d ∉ port_boundary(k(j), c(j)) ⇒ " +
				"    κ(r(j, fst(T(j, d))), snd(T(j, d))) = pair_swap(κ(r(j, fst(d)), snd(d)))",
			"∀j i:num. ∀d:prod(num, num). " +
				"    j < N ∧ i < k(j) ∧ d ∈ port_darts(W(j)) ⇒ " +
				"    κ(r(j, fst(d)), snd(d)) ≠ pair_swap(κ(r(j, fst(c(j, i))), snd(c(j, i))))",
			"∀g h:num. g < N ∧ h < N ∧ y(g) = y(h) ⇒ g = h",
		},
		Conclusion: "image(«record», «copy»(N, W)) = " +
			"⋃image(λj:num. image(r(j), W(j)), {j:num | j < N}) ∧ " +
			"image(«part», «copy»(N, W)) = image(y, {j:num | j < N}) ∧ " +
			"(∀j:num. ∀x:C. " +
			"    j < N ∧ y(j) = x ⇒ " +
			"    bijective_on({v:num | v ∈ «copy»(N, W) ∧ «part»(v) = x}, W(j), λv:num. div(v, N))) ∧ " +
			"(∀d:prod(num, num). " +
			"    d ∈ port_darts(«copy»(N, W)) ∧ «part»(fst(σ(d))) = «part»(fst(d)) ⇒ " +
			"    port_dart_map(λv:num. div(v, N), σ(d)) = " +
			"    T(rem(fst(d), N), port_dart_map(λv:num. div(v, N), d))) ∧ " +
			"(∀d:prod(num, num). " +
			"    d ∈ port_darts(«copy»(N, W)) ⇒ " +
			"    («part»(fst(σ(d))) ≠ «part»(fst(d)) ⇔ " +
			"        port_dart_map(λv:num. div(v, N), d) ∈ " +
			"        port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N)))))",
		Abbrev: Abbrev{
			{Name: "record", Text: "λv:num. r(rem(v, N), div(v, N))"},
			{Name: "part", Text: "λv:num. y(rem(v, N))"},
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
			r *Arrow2[Nat, Nat, A],
			κ *Arrow2[A, Nat, Prod[B, B]],
			y *Arrow[Nat, C],
			windows, mapped, reversed, oneToOne, inside, unreversed, listedOnce Fact,
		) {
			copy := a.TermAs[Set[Nat]]("«copy»(N, W)")
			record := a.TermAs[Fun[Nat, A]]("«record»")
			part := a.TermAs[Fun[Nat, C]]("«part»")
			below := a.TermAs[Set[Nat]]("{j:num | j < N}")
			decode := a.Have(
				"the copy of vertex u of window j leaves j and u as its remainder and quotient",
				"∀j u:num. j < N ⇒ rem(u * N + j, N) = j ∧ div(u * N + j, N) = u",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					u := p.FixAs[Nat]("u")
					smaller := p.Assume()
					p.Show(
						"j and u are the remainder and the quotient of u·N + j by N",
						By(smaller, nat_div_mod.DivModMultAdd.At(N, j, u)))
				}))
			recordAt := a.Have(
				"the copy of a dart of window j carries the record of the dart's vertex",
				Statement{
					Binders:    "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < N"},
					Conclusion: "«record»(fst(«copied»(N, j, d))) = r(j, fst(d)) ∧ snd(«copied»(N, j, d)) = snd(d)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[Prod[Nat, Nat]]("d")
					smaller := p.Assume()
					p.Show(
						"the copy leaves j and the vertex",
						By(smaller, decode.At(j, p.TermAs[Nat]("fst(d)")), pairs.Fst, pairs.Snd))
				}))
			maps := a.Have(
				"the windows are port maps with their stubs among their darts",
				"∀j:num. j < N ⇒ port_map_on(W(j), T(j)) ∧ port_boundary(k(j), c(j)) ⊆ port_darts(W(j))",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"as assumed",
						By(smaller, windows.At(j)))
				}))
			insideCopied := a.Have(
				"inside a window the copies carry reversed sockets along its pairs",
				Statement{
					Binders:    "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < N", "d ∈ port_darts(W(j))", "d ∉ port_boundary(k(j), c(j))"},
					Conclusion: "κ(«record»(fst(«copied»(N, j, T(j, d)))), snd(«copied»(N, j, T(j, d)))) = " +
						"pair_swap(κ(«record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					inner := p.Assume()
					p.Show(
						"as in the window",
						By(inner, inside.At(j, d), recordAt.At(j, d), recordAt.At(j, p.TermAs[Prod[Nat, Nat]]("T(j, d)"))))
				}))
			stubsCopied := a.Have(
				"no port of the copy of a window carries the reverse of one of its stub sockets",
				Statement{
					Binders:    "∀j i:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < N", "i < k(j)", "d ∈ port_darts(W(j))"},
					Conclusion: "κ(«record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))) ≠ " +
						"pair_swap(κ(«record»(fst(«copied»(N, j, c(j, i)))), snd(«copied»(N, j, c(j, i)))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					i := p.FixAs[Nat]("i")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					p.Show(
						"as in the window",
						By(
							given,
							unreversed.At(j, i, d),
							recordAt.At(j, d),
							recordAt.At(j, p.TermAs[Prod[Nat, Nat]]("c(j, i)"))))
				}))
			layout := a.Conjuncts(
				GroupPremises(
					maps,
					mapped,
					reversed,
					oneToOne,
					insideCopied,
					stubsCopied,
					At(
						CopyWindowLayout,
						N,
						W,
						T,
						k,
						c,
						σ,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("λd:prod(num, num). κ(«record»(fst(d)), snd(d))"))),
				"a dart whose mate has its remainder reads, under σ, as its window's mate",
				"the mate of a dart has another remainder exactly when the dart reads as a stub of its window")
			stays, crosses := layout[0], layout[1]
			darts := a.Conjuncts(
				At(knit_catalog.CopyWindowDarts, N, W),
				"a number is a copy when its remainder names a window holding its quotient",
				"division by N maps the copy of a window one-to-one onto the window",
				"a dart of window j is copied to a dart of the copy of window j",
				"a dart of the copy of window j is the copy of a dart of window j")
			copyMembers, windowCopies := darts[0], darts[1]
			remainders := a.Have(
				"the remainders of a dart of the copy and of its mate name windows",
				"∀d:prod(num, num). d ∈ port_darts(«copy»(N, W)) ⇒ rem(fst(d), N) < N ∧ rem(fst(σ(d)), N) < N",
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					mate := p.TermAs[Prod[Nat, Nat]]("σ(d)")
					p.Show(
						"both are darts of the copy, σ being a port map",
						By(
							dart,
							mapped,
							copyMembers.At(p.TermAs[Nat]("fst(d)")),
							copyMembers.At(p.TermAs[Nat]("fst(σ(d))")),
							port_map.PortDartMember.At(copy, d),
							port_map.PortDartMember.At(copy, mate),
							port_map.PortMapOnDef.At(copy, σ)))
				}))
			samePart := a.Have(
				"the mate of a dart lies in the same part exactly when it has the same remainder",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))"},
					Conclusion: "«part»(fst(σ(d))) = «part»(fst(d)) ⇔ rem(fst(σ(d)), N) = rem(fst(d), N)",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					p.Show(
						"the listing being one-to-one",
						By(
							dart,
							remainders.At(d),
							listedOnce.At(p.TermAs[Nat]("rem(fst(σ(d)), N)"), p.TermAs[Nat]("rem(fst(d), N)"))))
				}))
			wiredInside := a.Have(
				"inside a part σ is the map of the part's window",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))", "«part»(fst(σ(d))) = «part»(fst(d))"},
					Conclusion: "port_dart_map(λv:num. div(v, N), σ(d)) = " +
						"T(rem(fst(d), N), port_dart_map(λv:num. div(v, N), d))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					same := p.Assume()
					p.Show(
						"the mate has the remainder of the dart",
						By(
							same,
							samePart.At(d),
							stays.At(d),
							port_map.PortDartMapDef.At(p.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)"), d),
							port_map.PortDartMapDef.At(
								p.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)"), p.TermAs[Prod[Nat, Nat]]("σ(d)"))))
				}))
			leaves := a.Have(
				"a dart leaves its part exactly when it reads as a stub of its window",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«copy»(N, W))"},
					Conclusion: "«part»(fst(σ(d))) ≠ «part»(fst(d)) ⇔ " +
						"port_dart_map(λv:num. div(v, N), d) ∈ port_boundary(k(rem(fst(d), N)), c(rem(fst(d), N)))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					p.Show(
						"its mate having another remainder",
						BySets(
							dart,
							samePart.At(d),
							crosses.At(d),
							port_map.PortDartMapDef.At(p.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)"), d)))
				}))
			copyOf := a.Have(
				"the copy of a vertex of a window is a vertex of the copy naming its window and vertex",
				Statement{
					Binders:    "∀j u:num.",
					Hypotheses: []string{"j < N", "u ∈ W(j)"},
					Conclusion: "u * N + j ∈ «copy»(N, W) ∧ rem(u * N + j, N) = j ∧ div(u * N + j, N) = u",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					u := p.FixAs[Nat]("u")
					given := p.Assume()
					p.Show(
						"its remainder names the window holding its quotient",
						By(given, decode.At(j, u), copyMembers.At(p.TermAs[Nat]("u * N + j"))))
				}))
			partMembers := a.Have(
				"the parts of the vertices are the listed parts",
				"∀x:C. x ∈ image(«part», «copy»(N, W)) ⇔ x ∈ image(y, {j:num | j < N})",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					p.Iff()
					p.Forward(
						"the part of a vertex is listed at its remainder",
						func(e *Argument, in Fact) {
							v, at := e.ObtainAs[Nat](
								"x is the part of a vertex v",
								"∃v:num. x = «part»(v) ∧ v ∈ «copy»(N, W)",
								By(in, set_basic.InImage.At(part, copy, x)))
							e.Show(
								"which names a window",
								BySets(at, copyMembers.At(v), set_image.FunInImage.At(y, below, e.TermAs[Nat]("rem(v, N)"))))
						})
					p.Backward(
						"a listed part is the part of the copy of a vertex of its window",
						func(e *Argument, in Fact) {
							j, atJ := e.ObtainAs[Nat](
								"x is listed at j",
								"∃j:num. x = y(j) ∧ j ∈ {j:num | j < N}",
								By(in, set_basic.InImage.At(y, below, x)))
							smaller := e.Have(
								"below N",
								"j < N",
								BySets(atJ))
							u, atU := e.ObtainAs[Nat](
								"its window holds a vertex u",
								"∃u:num. u ∈ W(j)",
								BySets(smaller, windows.At(j)))
							e.Show(
								"whose copy is a vertex of the part x",
								By(
									atJ,
									smaller,
									atU,
									copyOf.At(j, u),
									set_image.FunInImage.At(part, copy, e.TermAs[Nat]("u * N + j"))))
						})
				}))
			partsOnto := a.Have(
				"so the vertices are cut into the listed parts",
				"image(«part», «copy»(N, W)) = image(y, {j:num | j < N})",
				By(partMembers, set_basic.Extension))
			rowMembers := a.Have(
				"a record of the windows lies in one of them",
				"∀a:A. "+
					"    a ∈ ⋃image(λj:num. image(r(j), W(j)), {j:num | j < N}) ⇔ "+
					"    ∃j:num. j < N ∧ a ∈ image(r(j), W(j))",
				BySets())
			recordMembers := a.Have(
				"the records of the vertices are the records of the windows",
				"∀a:A. a ∈ image(«record», «copy»(N, W)) ⇔ a ∈ ⋃image(λj:num. image(r(j), W(j)), {j:num | j < N})",
				Derive(func(p *Argument) {
					row := p.FixAs[A]("a")
					p.Iff()
					p.Forward(
						"the record of a vertex lies in the window its remainder names",
						func(e *Argument, in Fact) {
							v, at := e.ObtainAs[Nat](
								"a is the record of a vertex v",
								"∃v:num. a = «record»(v) ∧ v ∈ «copy»(N, W)",
								By(in, set_basic.InImage.At(record, copy, row)))
							e.Show(
								"at its quotient",
								By(
									at,
									copyMembers.At(v),
									rowMembers.At(row),
									set_image.FunInImage.At(
										e.TermAs[Fun[Nat, A]]("r(rem(v, N))"),
										e.TermAs[Set[Nat]]("W(rem(v, N))"),
										e.TermAs[Nat]("div(v, N)"))))
						})
					p.Backward(
						"a record of a window is the record of a copy",
						func(e *Argument, in Fact) {
							j, atJ := e.ObtainAs[Nat](
								"a lies in window j",
								"∃j:num. j < N ∧ a ∈ image(r(j), W(j))",
								By(in, rowMembers.At(row)))
							u, atU := e.ObtainAs[Nat](
								"at a vertex u",
								"∃u:num. a = r(j, u) ∧ u ∈ W(j)",
								By(atJ, set_basic.InImage.At(e.TermAs[Fun[Nat, A]]("r(j)"), e.TermAs[Set[Nat]]("W(j)"), row)))
							e.Show(
								"whose copy carries a",
								By(atJ, atU, copyOf.At(j, u), set_image.FunInImage.At(record, copy, e.TermAs[Nat]("u * N + j"))))
						})
				}))
			recordsOnto := a.Have(
				"so the copies list exactly the records of the windows",
				"image(«record», «copy»(N, W)) = ⋃image(λj:num. image(r(j), W(j)), {j:num | j < N})",
				By(recordMembers, set_basic.Extension))
			laidOut := a.Have(
				"the part listed at j is laid out one-to-one onto window j",
				Statement{
					Binders:    "∀j:num. ∀x:C.",
					Hypotheses: []string{"j < N", "y(j) = x"},
					Conclusion: "bijective_on({v:num | v ∈ «copy»(N, W) ∧ «part»(v) = x}, W(j), λv:num. div(v, N))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[C]("x")
					atJ := p.Assume()
					pointwise := p.Have(
						"a vertex lies in the part exactly when its remainder is j",
						"∀v:num. v ∈ «copy»(N, W) ⇒ («part»(v) = x ⇔ rem(v, N) = j)",
						Derive(func(q *Argument) {
							v := q.FixAs[Nat]("v")
							vertex := q.Assume()
							q.Show(
								"the listing being one-to-one",
								By(vertex, atJ, copyMembers.At(v), listedOnce.At(q.TermAs[Nat]("rem(v, N)"), j)))
						}))
					same := p.Have(
						"so the part is the copy of window j",
						"{v:num | v ∈ «copy»(N, W) ∧ «part»(v) = x} = {v:num | v ∈ «copy»(N, W) ∧ rem(v, N) = j}",
						BySets(pointwise))
					p.Show(
						"which division by N maps one-to-one onto the window",
						By(
							same,
							atJ,
							windowCopies.At(j),
							functions.BijectiveOnDef.At(
								p.TermAs[Set[Nat]]("{v:num | v ∈ «copy»(N, W) ∧ «part»(v) = x}"),
								p.TermAs[Set[Nat]]("W(j)"),
								p.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)"))))
				}))
			a.Show(
				"so the copies are cut into their parts, laid out on the windows and wired as they are",
				By(recordsOnto, partsOnto, laidOut, wiredInside, leaves))
		}),
})}
