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

// CopySubstitution — windows copied apart, vertex u of window j as u·N + j, can be replaced inside
// the copy. The old windows W₀(j), wired by σ, form a disk patch whose terminals avoid the windows
// of J; the new windows W₁(j), with as many stubs, wired by μ, are the old ones off J and disks on
// J. Each copy is wired inside as its windows are and leaves each window exactly at the copies of
// its stubs, μ joins the copies of two new stubs where σ joins the copies of the old ones, and an
// old window of J lifts zero-sum lists along its stubs. Then the new copy is a disk patch with the
// same terminals. The windows are the classes of the remainder by N (WindowSubstitution): σ pairs
// the copy of an old stub with the copy of a stub of another window, since its mate leaves the
// window and is paired back into it, so off J the wires of the two copies agree, and the windows
// of J are copies of their windows (PortLiftCopy, PortDiskIsomorphic), read off by the quotient.
var CopySubstitution = copySubstitutionThm{family.Add(registry.ProofEntry{
	Name: "CopySubstitution",
	Key:  "prop_bddb08781e4bf505",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. " +
			"∀k:(num → num). " +
			"∀W₀ W₁:(num → set(num)). " +
			"∀T₀ T₁:(num → prod(num, num) → prod(num, num)). " +
			"∀c₀ c₁:(num → num → prod(num, num)). " +
			"∀J:set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀e:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀j:num. j < N ∧ j ∉ J ⇒ W₁(j) = W₀(j) ∧ T₁(j) = T₀(j) ∧ c₁(j) = c₀(j)",
			"∀j:num. j ∈ J ⇒ j < N",
			"port_patch(«copy»(N, W₀), σ, n, e)",
			"port_disk(«copy»(N, W₀), σ, n, e)",
			"∀i:num. i < n ⇒ rem(fst(e(i)), N) ∉ J",
			"port_map_on(«copy»(N, W₁), μ)",
			"∀j:num. ∀d:prod(num, num). " +
				"    j < N ∧ d ∈ port_darts(W₀(j)) ∧ d ∉ port_boundary(k(j), c₀(j)) ⇒ " +
				"    σ(«copied»(N, j, d)) = «copied»(N, j, T₀(j, d))",
			"∀j:num. j < N ⇒ port_boundary(k(j), λi:num. «copied»(N, j, c₀(j, i))) = «old cut»(j)",
			"∀j:num. ∀d:prod(num, num). " +
				"    j < N ∧ d ∈ port_darts(W₁(j)) ∧ d ∉ port_boundary(k(j), c₁(j)) ⇒ " +
				"    μ(«copied»(N, j, d)) = «copied»(N, j, T₁(j, d))",
			"∀j:num. j < N ⇒ port_boundary(k(j), λi:num. «copied»(N, j, c₁(j, i))) = «new cut»(j)",
			"∀j l i m:num. " +
				"    j < N ∧ " +
				"    l < N ∧ " +
				"    i < k(j) ∧ " +
				"    m < k(l) ∧ " +
				"    σ(«copied»(N, j, c₀(j, i))) = «copied»(N, l, c₀(l, m)) ⇒ " +
				"    μ(«copied»(N, j, c₁(j, i))) = «copied»(N, l, c₁(l, m))",
			"∀j:num. j ∈ J ⇒ port_lifts(W₀(j), T₀(j), port_boundary(k(j), c₀(j)), k(j), c₀(j))",
			"∀j:num. j ∈ J ⇒ port_patch(W₁(j), T₁(j), k(j), c₁(j)) ∧ port_disk(W₁(j), T₁(j), k(j), c₁(j))",
		},
		Conclusion: "port_patch(«copy»(N, W₁), μ, n, e) ∧ port_disk(«copy»(N, W₁), μ, n, e)",
		Abbrev: Abbrev{
			{Name: "old cut", Text: "λj:num. " +
				"    {d:prod(num, num) | " +
				"        d ∈ port_darts(«window»(N, W₀, j)) ∧ σ(d) ∉ port_darts(«window»(N, W₀, j))}"},
			{Name: "new cut", Text: "λj:num. " +
				"    {d:prod(num, num) | " +
				"        d ∈ port_darts(«window»(N, W₁, j)) ∧ μ(d) ∉ port_darts(«window»(N, W₁, j))}"},
			{Name: "kept", Text: "{v:num | v ∈ «copy»(N, W₀) ∧ rem(v, N) ∉ J}"},
			{Name: "partner", Text: "λj i:num. rem(fst(σ(«copied»(N, j, c₀(j, i)))), N)"},
		},
	},
		func(
			a *Argument,
			N *Expr[Nat],
			k *Arrow[Nat, Nat],
			W0, W1 *Arrow[Nat, Set[Nat]],
			T0, T1 *Arrow2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]],
			c0, c1 *Arrow2[Nat, Nat, Prod[Nat, Nat]],
			J *Expr[Set[Nat]],
			σ, μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n *Expr[Nat],
			e *Arrow[Nat, Prod[Nat, Nat]],
			keptWindows, replaced, patch, disk, terminals, newMapped, oldWires, oldCuts, newWires, newCuts, stubWires,
			oldLifts, newDisks Fact,
		) {
			oldCopy := a.TermAs[Set[Nat]]("«copy»(N, W₀)")
			newCopy := a.TermAs[Set[Nat]]("«copy»(N, W₁)")
			kept := a.TermAs[Set[Nat]]("«kept»")
			quotient := a.TermAs[Fun[Nat, Nat]]("λv:num. div(v, N)")
			old := a.Conjuncts(
				At(CopyWindowDarts, N, W0),
				"a number is an old copy when its remainder names an old window holding its quotient",
				"division by N maps the copy of an old window one-to-one onto it",
				"a dart of an old window is copied to a dart of the copy of the window",
				"a dart of the copy of an old window is the copy of a dart of the window")
			oldVertices, oldQuotient, _, oldRead := old[0], old[1], old[2], old[3]
			fresh := a.Conjuncts(
				At(CopyWindowDarts, N, W1),
				"a number is a new copy when its remainder names a new window holding its quotient",
				"division by N maps the copy of a new window one-to-one onto it",
				"a dart of a new window is copied to a dart of the copy of the window",
				"a dart of the copy of a new window is the copy of a dart of the window")
			newVertices, newQuotient, newCopiedIn, newRead := fresh[0], fresh[1], fresh[2], fresh[3]
			readBack := a.Have(
				"the quotient reads the copy of a dart of window j back as the dart",
				"∀j:num. ∀d:prod(num, num). j < N ⇒ port_dart_map(λv:num. div(v, N), «copied»(N, j, d)) = d",
				Simp(Fwd(port_map.PortDartMapDef)),
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					below := p.Assume()
					p.Show(
						"division by N is unique",
						By(
							below,
							nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(d)")),
							pairs.Fst,
							pairs.Snd,
							pairs.PairEta.At(d)))
				}))
			oldMapped := a.Have(
				"σ is a port map on the old copy",
				"port_map_on(«copy»(N, W₀), σ)",
				By(patch, port_map.PortPatchDef))
			replacedWindows := a.Have(
				"a replaced new window, a disk patch, is a port map with open stubs",
				"∀j:num. j ∈ J ⇒ port_map_on(W₁(j), T₁(j)) ∧ port_boundary(k(j), c₁(j)) ⊆ port_open(W₁(j), T₁(j))",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					member := p.Assume()
					p.Show(
						"as every disk patch is",
						By(member, newDisks.At(j), port_map.PortPatchDef))
				}))
			insideReplaced := a.Have(
				"off its stubs μ pairs a dart of the copy of a replaced "+
					"new window with the copy of its mate, a dart of that copy",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j ∈ J",
						"d ∈ port_darts(«window»(N, W₁, j))",
						"(div(fst(d), N), snd(d)) ∉ port_boundary(k(j), c₁(j))",
					},
					Conclusion: "μ(d) = «copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∧ " +
						"«copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∈ port_darts(«window»(N, W₁, j))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					below := p.Have(
						"a replaced window is a window",
						"j < N",
						By(given, replaced.At(j)))
					original := p.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
					mate := p.TermAs[Prod[Nat, Nat]]("T₁(j, (div(fst(d), N), snd(d)))")
					decoded := p.Have(
						"d is the copy of a dart of window j",
						"(div(fst(d), N), snd(d)) ∈ port_darts(W₁(j)) ∧ d = «copied»(N, j, (div(fst(d), N), snd(d)))",
						By(given, newRead.At(j, d)))
					p.Show(
						"the window pairs that dart with its mate, and the copy is wired as the window",
						By(
							given,
							below,
							decoded,
							newWires.At(j, original),
							replacedWindows.At(j),
							newCopiedIn.At(j, mate),
							port_map.PortMapOnDef.At(
								p.TermAs[Set[Nat]]("W₁(j)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("T₁(j)"))))
				}))
			// σ pairs each old stub with a stub of another window.
			partner := a.Have(
				"σ pairs the copy of an old stub with the copy of a stub of another window",
				Statement{
					Binders:    "∀j i:num.",
					Hypotheses: []string{"j < N", "i < k(j)"},
					Conclusion: "∃l m:num. " +
						"    l < N ∧ l ≠ j ∧ m < k(l) ∧ σ(«copied»(N, j, c₀(j, i))) = «copied»(N, l, c₀(l, m))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[Nat]("i")
					stub := p.Assume()
					stubCopy := p.TermAs[Prod[Nat, Nat]]("«copied»(N, j, c₀(j, i))")
					mate := p.TermAs[Prod[Nat, Nat]]("σ(«copied»(N, j, c₀(j, i)))")
					listing := p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λs:num. «copied»(N, j, c₀(j, s))")
					stubCut := p.Have(
						"the copy of the stub leaves the copy of its window",
						"«copied»(N, j, c₀(j, i)) ∈ «old cut»(j)",
						By(stub, oldCuts.At(j), port_map.PortBoundaryMember.At(p.TermAs[Nat]("k(j)"), listing, stubCopy)))
					oldWindow := p.TermAs[Set[Nat]]("«window»(N, W₀, j)")
					leaving := p.Have(
						"so its mate is a dart of the old copy outside the copy of the window",
						"σ(«copied»(N, j, c₀(j, i))) ∈ port_darts(«copy»(N, W₀)) ∧ "+
							"σ(«copied»(N, j, c₀(j, i))) ∉ port_darts(«window»(N, W₀, j))",
						BySets(
							stubCut,
							oldMapped,
							port_map.PortMapOnDef.At(oldCopy, σ),
							port_map.PortDartMember.At(oldWindow, stubCopy),
							port_map.PortDartMember.At(oldCopy, stubCopy)))
					stubIn := p.Have(
						"the copy of the stub is a dart of the old copy",
						"«copied»(N, j, c₀(j, i)) ∈ port_darts(«copy»(N, W₀))",
						BySets(
							stubCut,
							port_map.PortDartMember.At(oldWindow, stubCopy),
							port_map.PortDartMember.At(oldCopy, stubCopy)))
					l := p.TermAs[Nat]("«partner»(j, i)")
					mateWindow := p.TermAs[Set[Nat]]("«window»(N, W₀, «partner»(j, i))")
					there := p.Have(
						"the mate lies in the copy of the window its remainder names",
						"«partner»(j, i) < N ∧ σ(«copied»(N, j, c₀(j, i))) ∈ port_darts(«window»(N, W₀, «partner»(j, i)))",
						BySets(
							leaving,
							oldVertices.At(p.TermAs[Nat]("fst(σ(«copied»(N, j, c₀(j, i))))")),
							port_map.PortDartMember.At(mateWindow, mate),
							port_map.PortDartMember.At(oldCopy, mate)))
					back := p.Have(
						"σ pairs the mate back with the copy of the stub",
						"σ(σ(«copied»(N, j, c₀(j, i)))) = «copied»(N, j, c₀(j, i))",
						By(stubIn, oldMapped, port_map.PortMapOnDef.At(oldCopy, σ)))
					elsewhere := p.Have(
						"which lies in the window of j, not in the window of the mate",
						"«copied»(N, j, c₀(j, i)) ∉ port_darts(«window»(N, W₀, «partner»(j, i)))",
						By(
							stubCut,
							there,
							port_map.PortDartMember.At(oldWindow, stubCopy),
							port_map.PortDartMember.At(mateWindow, stubCopy),
							port_map.PortDartMember.At(mateWindow, mate),
							port_map.PortDartMember.At(oldWindow, mate)))
					mateCut := p.Have(
						"so the mate leaves the copy of its own window",
						"σ(«copied»(N, j, c₀(j, i))) ∈ «old cut»(«partner»(j, i))",
						By(there, back, elsewhere))
					mateListed := p.Have(
						"and is the copy of a stub there",
						"σ(«copied»(N, j, c₀(j, i))) ∈ "+
							"port_boundary(k(«partner»(j, i)), λs:num. «copied»(N, «partner»(j, i), c₀(«partner»(j, i), s)))",
						By(mateCut, there, oldCuts.At(l)))
					mateListing := p.TermAs[Fun[Nat, Prod[Nat, Nat]]](
						"λs:num. «copied»(N, «partner»(j, i), c₀(«partner»(j, i), s))")
					m, mateStub := p.ObtainAs[Nat](
						"the mate is the copy of stub m of its window",
						"∃m:num. "+
							"    m < k(«partner»(j, i)) ∧ "+
							"    σ(«copied»(N, j, c₀(j, i))) = «copied»(N, «partner»(j, i), c₀(«partner»(j, i), m))",
						By(
							mateListed,
							port_map.PortBoundaryMember.At(
								p.TermAs[Nat]("k(«partner»(j, i))"), mateListing, mate)))
					p.Take(l)
					p.Take(m)
					p.Show(
						"another window, since the mate leaves the window of j",
						By(there, leaving, mateStub))
				}))
			// The hypotheses of WindowSubstitution at the windows of the remainder by N.
			cutsReplaced := a.Have(
				"a replaced old window leaves itself at the copies of its stubs",
				"∀j:num. j ∈ J ⇒ port_boundary(k(j), λi:num. «copied»(N, j, c₀(j, i))) = «old cut»(j)",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					member := p.Assume()
					p.Show(
						"as every window does",
						By(member, replaced.At(j), oldCuts.At(j)))
				}))
			stubsReplaced := a.Have(
				"μ joins the stubs of two replaced windows where σ does",
				Statement{
					Binders: "∀j l i m:num.",
					Hypotheses: []string{
						"j ∈ J",
						"l ∈ J",
						"i < k(j)",
						"m < k(l)",
						"σ(«copied»(N, j, c₀(j, i))) = «copied»(N, l, c₀(l, m))",
					},
					Conclusion: "μ(«copied»(N, j, c₁(j, i))) = «copied»(N, l, c₁(l, m))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					l := p.FixAs[Nat]("l")
					i := p.FixAs[Nat]("i")
					m := p.FixAs[Nat]("m")
					joined := p.Assume()
					p.Show(
						"as for any two windows",
						By(joined, replaced.At(j), replaced.At(l), stubWires.At(j, l, i, m)))
				}))
			keptSame := a.Have(
				"off J the two copies have the same vertices",
				"∀v:num. rem(v, N) ∉ J ⇒ (v ∈ «copy»(N, W₁) ⇔ v ∈ «copy»(N, W₀))",
				Derive(func(p *Argument) {
					v := p.FixAs[Nat]("v")
					off := p.Assume()
					p.Show(
						"a kept window is its old window",
						By(off, oldVertices.At(v), newVertices.At(v), keptWindows.At(p.TermAs[Nat]("rem(v, N)"))))
				}))
			stubsKept := a.Have(
				"μ joins the stub of a replaced window to a kept dart where σ does",
				Statement{
					Binders:    "∀j i:num.",
					Hypotheses: []string{"j ∈ J", "i < k(j)", "σ(«copied»(N, j, c₀(j, i))) ∈ port_darts(«kept»)"},
					Conclusion: "μ(«copied»(N, j, c₁(j, i))) = σ(«copied»(N, j, c₀(j, i)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					i := p.FixAs[Nat]("i")
					given := p.Assume()
					below := p.Have(
						"a replaced window is a window",
						"j < N",
						By(given, replaced.At(j)))
					l, m, mateStub := p.Obtain2As[Nat, Nat](
						"σ pairs the copy of the stub with the copy of stub m of another window l",
						"∃l m:num. l < N ∧ l ≠ j ∧ m < k(l) ∧ σ(«copied»(N, j, c₀(j, i))) = «copied»(N, l, c₀(l, m))",
						By(given, below, partner.At(j, i)))
					mate := p.TermAs[Prod[Nat, Nat]]("σ(«copied»(N, j, c₀(j, i)))")
					mateKeptRem := p.Have(
						"the mate lies in a kept window",
						"«partner»(j, i) ∉ J",
						BySets(given, port_map.PortDartMember.At(kept, mate)))
					mateRem := p.Have(
						"which is l",
						"«partner»(j, i) = l",
						By(mateStub, nat_div_mod.DivModMultAdd.At(N, l, p.TermAs[Nat]("fst(c₀(l, m))")), pairs.Fst))
					lKept := p.Have(
						"so l is kept",
						"l ∉ J",
						By(Normalized, mateKeptRem, mateRem))
					p.Show(
						"μ joins the new stub to the copy of stub m of l, which is its old stub",
						By(mateStub, lKept, given, below, stubWires.At(j, l, i, m), keptWindows.At(l)))
				}))
			wiresKept := a.Have(
				"on kept darts σ wires as μ does",
				"∀d:prod(num, num). d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ⇒ μ(d) = σ(d)",
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					keptDart := p.Assume()
					j := p.TermAs[Nat]("rem(fst(d), N)")
					original := p.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
					window := p.Have(
						"d is a dart of the copy of a kept window j",
						"rem(fst(d), N) < N ∧ rem(fst(d), N) ∉ J ∧ d ∈ port_darts(«window»(N, W₀, rem(fst(d), N)))",
						BySets(
							keptDart,
							oldVertices.At(p.TermAs[Nat]("fst(d)")),
							port_map.PortDartMember.At(kept, d),
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("«window»(N, W₀, rem(fst(d), N))"), d)))
					decoded := p.Have(
						"so d is the copy of a dart of window j",
						"(div(fst(d), N), snd(d)) ∈ port_darts(W₀(rem(fst(d), N))) ∧ "+
							"d = «copied»(N, rem(fst(d), N), (div(fst(d), N), snd(d)))",
						By(window, oldRead.At(j, d)))
					same := p.Have(
						"and window j is kept",
						"W₁(rem(fst(d), N)) = W₀(rem(fst(d), N)) ∧ "+
							"T₁(rem(fst(d), N)) = T₀(rem(fst(d), N)) ∧ "+
							"c₁(rem(fst(d), N)) = c₀(rem(fst(d), N))",
						By(window, keptWindows.At(j)))
					p.Cases(
						p.TermAs[Bool]("(div(fst(d), N), snd(d)) ∈ port_boundary(k(rem(fst(d), N)), c₀(rem(fst(d), N)))"))
					p.When(
						"a stub of window j is joined to a stub of another window, by σ as by μ",
						func(b *Argument, stub Fact) {
							i, at := b.ObtainAs[Nat](
								"d is the copy of stub i of window j",
								"∃i:num. i < k(rem(fst(d), N)) ∧ (div(fst(d), N), snd(d)) = c₀(rem(fst(d), N), i)",
								By(
									stub,
									port_map.PortBoundaryMember.At(
										b.TermAs[Nat]("k(rem(fst(d), N))"),
										b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₀(rem(fst(d), N))"),
										original)))
							l, m, mateStub := b.Obtain2As[Nat, Nat](
								"σ pairs it with the copy of stub m of another window l",
								"∃l m:num. "+
									"    l < N ∧ "+
									"    l ≠ rem(fst(d), N) ∧ "+
									"    m < k(l) ∧ "+
									"    σ(«copied»(N, rem(fst(d), N), c₀(rem(fst(d), N), i))) = «copied»(N, l, c₀(l, m))",
								By(window, at, partner.At(j, i)))
							stubCopy := b.Have(
								"d is the copy of that stub",
								"d = «copied»(N, rem(fst(d), N), c₀(rem(fst(d), N), i))",
								By(Normalized, decoded, at))
							mateCopy := b.Have(
								"so its mate is the copy of stub m of l",
								"σ(d) = «copied»(N, l, c₀(l, m))",
								By(Normalized, stubCopy, mateStub))
							mateKeptRem := b.Have(
								"the mate lies in a kept window",
								"rem(fst(σ(d)), N) ∉ J",
								BySets(keptDart, port_map.PortDartMember.At(kept, b.TermAs[Prod[Nat, Nat]]("σ(d)"))))
							lKept := b.Have(
								"which is l",
								"l ∉ J",
								By(
									mateKeptRem,
									mateCopy,
									mateStub,
									nat_div_mod.DivModMultAdd.At(N, l, b.TermAs[Nat]("fst(c₀(l, m))")),
									pairs.Fst))
							b.Show(
								"μ joins the two stubs as σ does, both windows being kept",
								By(
									stubCopy,
									mateCopy,
									lKept,
									mateStub,
									same,
									window,
									at,
									stubWires.At(j, l, i, m),
									keptWindows.At(l)))
						})
					p.Otherwise(
						"a dart of window j off its stubs is wired as in the window, by σ as by μ",
						func(b *Argument, inner Fact) {
							b.Show(
								"both copies pair it with the copy of its mate in window j",
								By(inner, window, decoded, same, oldWires.At(j, original), newWires.At(j, original)))
						})
				}))
			wiresReplaced := a.Have(
				"μ wires a replaced window inside as it wires its copy",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j ∈ J",
						"d ∈ port_darts(«window»(N, W₁, j))",
						"d ∉ port_boundary(k(j), λi:num. «copied»(N, j, c₁(j, i)))",
					},
					Conclusion: "μ(d) = port_internal(«window»(N, W₁, j), μ, d)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					original := p.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
					decoded := p.Have(
						"d is the copy of a dart of window j",
						"(div(fst(d), N), snd(d)) ∈ port_darts(W₁(j)) ∧ d = «copied»(N, j, (div(fst(d), N), snd(d)))",
						By(given, newRead.At(j, d)))
					listing := p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. «copied»(N, j, c₁(j, i))")
					inner := p.Have(
						"off the copies of the stubs, it copies no stub",
						"(div(fst(d), N), snd(d)) ∉ port_boundary(k(j), c₁(j))",
						By(
							given,
							decoded,
							port_map.PortBoundaryMember.At(
								p.TermAs[Nat]("k(j)"), p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₁(j)"), original),
							port_map.PortBoundaryMember.At(p.TermAs[Nat]("k(j)"), listing, d)))
					inside := p.Have(
						"so μ pairs it with the copy of its mate, inside the copy of the window",
						"μ(d) = «copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∧ "+
							"«copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∈ port_darts(«window»(N, W₁, j))",
						By(given, inner, insideReplaced.At(j, d)))
					p.Show(
						"where μ and its restriction to the window agree",
						By(given, inside, port_map.PortInternalDef.At(p.TermAs[Set[Nat]]("«window»(N, W₁, j)"), μ, d)))
				}))
			liftsReplaced := a.Have(
				"the copy of a replaced old window lifts zero-sum lists along the copies of its stubs",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ J",
					},
					Conclusion: "port_lifts(«window»(N, W₀, j), " +
						"    port_internal(«window»(N, W₀, j), σ), " +
						"    «old cut»(j), " +
						"    k(j), " +
						"    λi:num. «copied»(N, j, c₀(j, i)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					given := p.Assume()
					below := p.Have(
						"a replaced window is a window",
						"j < N",
						By(given, replaced.At(j)))
					listed := p.Have(
						"the quotient reads the copy of a stub back as the stub",
						"∀i:num. i < k(j) ⇒ port_dart_map(λv:num. div(v, N), «copied»(N, j, c₀(j, i))) = c₀(j, i)",
						By(below, readBack))
					window := p.TermAs[Set[Nat]]("«window»(N, W₀, j)")
					listing := p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. «copied»(N, j, c₀(j, i))")
					cutIff := p.Have(
						"a dart of the copy of window j leaves it exactly when it copies a stub",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ port_darts(«window»(N, W₀, j))"},
							Conclusion: "d ∈ «old cut»(j) ⇔ port_dart_map(λv:num. div(v, N), d) ∈ port_boundary(k(j), c₀(j))",
						},
						Simp(Fwd(port_map.PortDartMapDef)),
						Derive(func(b *Argument) {
							d := b.FixAs[Prod[Nat, Nat]]("d")
							dart := b.Assume()
							original := b.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
							decoded := b.Have(
								"d is the copy of a dart of window j",
								"(div(fst(d), N), snd(d)) ∈ port_darts(W₀(j)) ∧ d = «copied»(N, j, (div(fst(d), N), snd(d)))",
								By(dart, oldRead.At(j, d)))
							cut := b.Have(
								"it leaves the window exactly when it copies a stub",
								"d ∈ «old cut»(j) ⇔ d ∈ port_boundary(k(j), λi:num. «copied»(N, j, c₀(j, i)))",
								By(
									below,
									oldCuts.At(j),
									set_basic.Extension.At(
										b.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(k(j), λi:num. «copied»(N, j, c₀(j, i)))"),
										b.TermAs[Set[Prod[Nat, Nat]]]("«old cut»(j)"))))
							stubList := b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₀(j)")
							b.Iff()
							b.Forward(
								"a dart leaving the copy of the window copies a stub",
								func(c *Argument, leaving Fact) {
									i, at := c.ObtainAs[Nat](
										"d is the copy of stub i",
										"∃i:num. i < k(j) ∧ d = «copied»(N, j, c₀(j, i))",
										By(leaving, cut, port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), listing, d)))
									c.Show(
										"whose quotient reads back as the stub",
										By(
											at,
											listed.At(i),
											port_map.PortDartMapDef,
											port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), stubList, original)))
								})
							b.Backward(
								"the copy of a stub leaves the copy of the window",
								func(c *Argument, stub Fact) {
									_, at := c.ObtainAs[Nat](
										"d copies stub i",
										"∃i:num. i < k(j) ∧ (div(fst(d), N), snd(d)) = c₀(j, i)",
										By(stub, port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), stubList, original)))
									c.Show(
										"so it is listed among the copies of the stubs",
										By(at, decoded, cut, port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), listing, d)))
								})
						}))
					pairing := p.Have(
						"inside, σ pairs the copies as T₀(j) pairs the darts",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ port_darts(«window»(N, W₀, j))", "d ∉ «old cut»(j)"},
							Conclusion: "port_dart_map(λv:num. div(v, N), port_internal(«window»(N, W₀, j), σ, d)) = " +
								"T₀(j, port_dart_map(λv:num. div(v, N), d))",
						},
						Simp(Fwd(port_map.PortDartMapDef)),
						Derive(func(b *Argument) {
							d := b.FixAs[Prod[Nat, Nat]]("d")
							inside := b.Assume()
							original := b.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
							mate := b.TermAs[Prod[Nat, Nat]]("T₀(j, (div(fst(d), N), snd(d)))")
							internal := b.Have(
								"σ keeps d inside the copy of the window, and d copies a dart off the stubs",
								"port_internal(«window»(N, W₀, j), σ, d) = σ(d) ∧ "+
									"(div(fst(d), N), snd(d)) ∉ port_boundary(k(j), c₀(j)) ∧ "+
									"(div(fst(d), N), snd(d)) ∈ port_darts(W₀(j)) ∧ "+
									"d = «copied»(N, j, (div(fst(d), N), snd(d)))",
								By(
									inside,
									b.Simplified(GroupPremises(inside, cutIff.At(d)), Fwd(port_map.PortDartMapDef)),
									oldRead.At(j, d),
									port_map.PortInternalDef.At(window, σ, d)))
							copied := b.Have(
								"so σ pairs it with the copy of its mate",
								"σ(d) = «copied»(N, j, T₀(j, (div(fst(d), N), snd(d))))",
								By(below, internal, oldWires.At(j, original)))
							b.Show(
								"which the quotient reads back as the mate",
								By(below, internal, copied, readBack.At(j, mate), port_map.PortDartMapDef))
						}))
					bijection := p.Have(
						"the quotient maps the copy of window j one-to-one onto the window",
						"bijective_on(«window»(N, W₀, j), W₀(j), λv:num. div(v, N))",
						By(below, oldQuotient.At(j), functions.BijectiveOnDef))
					p.Show(
						"the copy lifts as the window does",
						By(
							given,
							bijection,
							cutIff,
							pairing,
							listed,
							oldLifts.At(j),
							At(
								port_map.PortLiftCopy,
								p.TermAs[Set[Nat]]("W₀(j)"),
								window,
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("T₀(j)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«window»(N, W₀, j), σ)"),
								quotient,
								p.TermAs[Set[Prod[Nat, Nat]]]("«old cut»(j)"),
								p.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(k(j), c₀(j))"),
								p.TermAs[Nat]("k(j)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₀(j)"),
								listing)))
				}))
			disksReplaced := a.Have(
				"the copy of a replaced new window is a disk along the copies of its stubs",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ J",
					},
					Conclusion: "port_patch(«window»(N, W₁, j), " +
						"    port_internal(«window»(N, W₁, j), μ), " +
						"    k(j), " +
						"    λi:num. «copied»(N, j, c₁(j, i))) ∧ " +
						"port_disk(«window»(N, W₁, j), " +
						"    port_internal(«window»(N, W₁, j), μ), " +
						"    k(j), " +
						"    λi:num. «copied»(N, j, c₁(j, i)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					member := p.Assume()
					below := p.Have(
						"a replaced window is a window",
						"j < N",
						By(member, replaced.At(j)))
					window := p.TermAs[Set[Nat]]("«window»(N, W₁, j)")
					inCopy := p.Have(
						"the copy of window j lies in the new copy",
						"«window»(N, W₁, j) ⊆ «copy»(N, W₁)",
						BySets())
					patched := p.Have(
						"window j, a disk patch, is a port map with open stubs",
						"port_map_on(W₁(j), T₁(j)) ∧ port_boundary(k(j), c₁(j)) ⊆ port_open(W₁(j), T₁(j))",
						By(member, replacedWindows.At(j)))
					mapped := p.Have(
						"μ restricted to the copy of window j is a port map there",
						"port_map_on(«window»(N, W₁, j), port_internal(«window»(N, W₁, j), μ))",
						By(newMapped, inCopy, port_map.PortInternalMap.At(newCopy, window, μ)))
					stubs := p.Have(
						"the copies of its stubs lie in it, read back as the stubs",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < k(j)",
							},
							Conclusion: "fst(«copied»(N, j, c₁(j, i))) ∈ «window»(N, W₁, j) ∧ " +
								"port_dart_map(λv:num. div(v, N), «copied»(N, j, c₁(j, i))) = c₁(j, i)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							stub := b.Assume()
							stubDart := b.Have(
								"a stub is an open dart of window j",
								"c₁(j, i) ∈ port_darts(W₁(j))",
								BySets(stub, patched, port_map.PortBoundaryDef, port_map.PortOpenDef))
							stubCopy := b.Have(
								"so its copy is a dart of the copy of window j",
								"«copied»(N, j, c₁(j, i)) ∈ port_darts(«window»(N, W₁, j))",
								By(below, stubDart, newCopiedIn.At(j, b.TermAs[Prod[Nat, Nat]]("c₁(j, i)"))))
							b.Show(
								"whose quotient reads back as the stub",
								By(
									below,
									stubCopy,
									readBack.At(j, b.TermAs[Prod[Nat, Nat]]("c₁(j, i)")),
									port_map.PortDartMember.At(window, b.TermAs[Prod[Nat, Nat]]("«copied»(N, j, c₁(j, i))"))))
						}))
					paired := p.Have(
						"the restriction of μ pairs the copies as T₁(j) pairs the darts",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ port_darts(«window»(N, W₁, j))"},
							Conclusion: "port_dart_map(λv:num. div(v, N), port_internal(«window»(N, W₁, j), μ, d)) = " +
								"T₁(j, port_dart_map(λv:num. div(v, N), d))",
						},
						Simp(Fwd(port_map.PortDartMapDef)),
						Derive(func(b *Argument) {
							d := b.FixAs[Prod[Nat, Nat]]("d")
							dart := b.Assume()
							original := b.TermAs[Prod[Nat, Nat]]("(div(fst(d), N), snd(d))")
							mate := b.TermAs[Prod[Nat, Nat]]("T₁(j, (div(fst(d), N), snd(d)))")
							decoded := b.Have(
								"d is the copy of a dart of window j",
								"(div(fst(d), N), snd(d)) ∈ port_darts(W₁(j)) ∧ d = «copied»(N, j, (div(fst(d), N), snd(d)))",
								By(dart, newRead.At(j, d)))
							b.Cases(b.TermAs[Bool]("(div(fst(d), N), snd(d)) ∈ port_boundary(k(j), c₁(j))"))
							b.When(
								"a stub: μ pairs its copy outside the window, and T₁(j) keeps it",
								func(c *Argument, stub Fact) {
									listing := c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. «copied»(N, j, c₁(j, i))")
									stubList := c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₁(j)")
									leaves := c.Have(
										"the copy of the stub leaves the copy of window j",
										"d ∈ «new cut»(j)",
										By(
											below,
											stub,
											decoded,
											newCuts.At(j),
											port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), stubList, original),
											port_map.PortBoundaryMember.At(c.TermAs[Nat]("k(j)"), listing, d)))
									fixed := c.Have(
										"a stub is an open dart, which T₁(j) fixes",
										"T₁(j, (div(fst(d), N), snd(d))) = (div(fst(d), N), snd(d))",
										BySets(stub, patched, port_map.PortOpenDef))
									c.Show(
										"so the restriction keeps d",
										By(leaves, fixed, port_map.PortInternalDef.At(window, μ, d)))
								})
							b.Otherwise(
								"off the stubs: μ pairs its copy with the copy of its mate, inside the window",
								func(c *Argument, inner Fact) {
									inside := c.Have(
										"μ pairs d with the copy of its mate, a dart of the copy of window j",
										"μ(d) = «copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∧ "+
											"«copied»(N, j, T₁(j, (div(fst(d), N), snd(d)))) ∈ port_darts(«window»(N, W₁, j))",
										By(member, dart, inner, insideReplaced.At(j, d)))
									c.Show(
										"which the quotient reads back as the mate",
										By(
											dart,
											inside,
											below,
											readBack.At(j, mate),
											port_map.PortInternalDef.At(window, μ, d),
											port_map.PortDartMapDef))
								})
						}))
					bijection := p.Have(
						"the quotient maps the copy of window j one-to-one onto the window",
						"bijective_on(«window»(N, W₁, j), W₁(j), λv:num. div(v, N))",
						By(below, newQuotient.At(j), functions.BijectiveOnDef))
					iso := p.Have(
						"and pairs the copies as T₁(j) pairs the darts: it is an isomorphism of the copy onto the window",
						"port_isomorphism(«window»(N, W₁, j), "+
							"    port_internal(«window»(N, W₁, j), μ), "+
							"    W₁(j), "+
							"    T₁(j), "+
							"    λv:num. div(v, N))",
						Unfold(port_map.PortIsomorphismDef),
						By(bijection, paired))
					p.Show(
						"so the copy is a disk as the window is (PortDiskIsomorphic)",
						By(
							newDisks.At(j),
							member,
							mapped,
							iso,
							stubs,
							At(
								port_map.PortDiskIsomorphic,
								p.TermAs[Set[Nat]]("W₁(j)"),
								window,
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("T₁(j)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«window»(N, W₁, j), μ)"),
								quotient,
								p.TermAs[Nat]("k(j)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("c₁(j)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. «copied»(N, j, c₁(j, i))"))))
				}))
			a.Show(
				"so substituting the new windows for the windows of J leaves a disk patch (WindowSubstitution)",
				By(
					patch,
					disk,
					terminals,
					cutsReplaced,
					liftsReplaced,
					disksReplaced,
					newMapped,
					keptSame,
					wiresKept,
					wiresReplaced,
					stubsKept,
					stubsReplaced,
					At(
						port_map.WindowSubstitution,
						oldCopy,
						newCopy,
						σ,
						μ,
						n,
						e,
						a.TermAs[Fun[Nat, Nat]]("λv:num. rem(v, N)"),
						J,
						k,
						a.TermAs[Fun2[Nat, Nat, Prod[Nat, Nat]]]("λj:num. λi:num. «copied»(N, j, c₀(j, i))"),
						a.TermAs[Fun2[Nat, Nat, Prod[Nat, Nat]]]("λj:num. λi:num. «copied»(N, j, c₁(j, i))"),
						a.TermAs[Fun2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]]](
							"λj:num. port_internal(«window»(N, W₁, j), μ)"))))
		}),
})}
