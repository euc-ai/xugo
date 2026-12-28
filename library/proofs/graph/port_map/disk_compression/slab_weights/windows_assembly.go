package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowsAssembly — a set of records cut into the windows of finitely many descriptors with
// disjoint records is assembled from its windows (disk_window_assembly): when the records of T
// balance with one root, some port map σ on a vertex set V listing T by f joins the records along
// reversed sockets that are one-to-one on the darts, and V is cut by q into the parts P, each laid
// out by π one-to-one onto its window, so that σ inside a part is the window's map and a dart
// leaves its part exactly when it lies over a stub. The parts are listed one-to-one below their
// number N (PartsListing), and vertex u of the window listed at j is copied as u·N + j: the copies
// are a disk of the knit under a port map joining reversed sockets (ListedWindowsDisk), and copies
// so joined are cut into their parts, laid out on the windows and wired as they are
// (CopyPartsLayout).
var WindowsAssembly = windowsAssemblyThm{family.Add(registry.ProofEntry{
	Name: "WindowsAssembly",
	Key:  "prop_bbc349895fc5dec6",
	Reading: "R, t and κ are the records of a knit with their terminals and sockets, n the " +
		"number of terminals, and X₀ the descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, u) " +
		"are the window, the port map, the stubs and the rows of x. P is a finite set of descriptors " +
		"with disjoint records whose windows cover T. Of the assembly, f(v) is the record at the " +
		"vertex v, q(v) its part and π(v) the vertex of the window of that part that v is laid on.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀T:set(A). " +
			"∀P:set(C).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀δ:prod(num, num). " +
				"    x ∈ X₀ ∧ δ ∈ port_darts(U(x)) ∧ δ ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, δ))), snd(τ(x, δ))) = pair_swap(κ(ρ(x, fst(δ)), snd(δ)))",
			"∀x:C. ∀i u p:num. " +
				"    x ∈ X₀ ∧ i < s(x) ∧ u ∈ U(x) ∧ p < 4 ⇒ " +
				"    κ(ρ(x, u), p) ≠ pair_swap(κ(ρ(x, fst(b(x, i))), snd(b(x, i))))",
			"finite(P)",
			"P ⊆ X₀",
			"∀x z:C. x ∈ P ∧ z ∈ P ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))",
			"⋃image(λx:C. image(ρ(x), U(x)), P) = T",
			"disk_balanced(T, κ, λj:A. 1)",
			"card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
		},
		Conclusion: "∃V:set(num). " +
			"∃f:(num → A). " +
			"∃σ:(prod(num, num) → prod(num, num)). " +
			"∃q:(num → C). " +
			"∃π:(num → num). " +
			"    disk_window_assembly(κ, U, τ, s, b, ρ, P, T, V, f, σ, q, π)",
		Abbrev: Abbrev{
			{Name: "record", Text: "λN:num. λy:(num → C). λv:num. ρ(y(rem(v, N)), div(v, N))"},
			{Name: "rows", Text: "λN:num. λy:(num → C). " +
				"    ⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < N})"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			T *Expr[Set[A]],
			P *Expr[Set[C]],
			knit, descriptors, inside, unreversed, finiteP, sub, apart, union, balanced, oneRoot Fact,
		) {
			count := a.TermAs[Nat]("card(P)")
			y, listing := a.ObtainAs[Fun[Nat, C]](
				"the parts are listed one-to-one below their positive number, the listed windows holding T",
				"∃y:(num → C). "+
					"    0 < card(P) ∧ "+
					"    (∀i:num. i < card(P) ⇒ y(i) ∈ P) ∧ "+
					"    (∀x:C. x ∈ P ⇒ ∃i:num. i < card(P) ∧ y(i) = x) ∧ "+
					"    (∀g h:num. g < card(P) ∧ h < card(P) ∧ y(g) = y(h) ⇒ g = h) ∧ "+
					"    «rows»(card(P), y) = T",
				By(finiteP, union, oneRoot, At(PartsListing, t, U, ρ, T, P)))
			list := a.Conjuncts(
				listing,
				"the number of parts is positive",
				"y lists parts",
				"every part is listed",
				"once",
				"the listed windows hold exactly the records of T")
			positive, listed, everyListed := list[0], list[1], list[2]
			yInjective, rowsAreT := list[3], list[4]
			copy := a.TermAs[Set[Nat]]("«copy»(card(P), λj:num. U(y(j)))")
			record := a.TermAs[Fun[Nat, A]]("«record»(card(P), y)")
			part := a.TermAs[Fun[Nat, C]]("λv:num. y(rem(v, card(P)))")
			quotient := a.TermAs[Fun[Nat, Nat]]("λv:num. div(v, card(P))")
			finiteWindows := a.Have(
				"a window is a nonempty finite set listing its records one-to-one",
				"∀x:C. x ∈ X₀ ⇒ U(x) ≠ ∅ ∧ finite(U(x)) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					in := p.Assume()
					window := p.TermAs[Set[Nat]]("U(x)")
					mapOf := p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)")
					p.Show(
						"a port map lives on a finite set",
						By(
							in,
							descriptors.At(x),
							port_map.PortWindowDef.At(
								window, mapOf, p.TermAs[Nat]("s(x)"), p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)")),
							port_map.PortMapFinite.At(window, mapOf)))
				}))
			listedIn := a.Have(
				"the listed parts are descriptors",
				"∀j:num. j < card(P) ⇒ y(j) ∈ X₀",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"as P lies in X₀",
						BySets(smaller, listed.At(j), sub))
				}))
			apartListed := a.Have(
				"distinct listed parts hold disjoint records",
				Statement{
					Binders:    "∀j l:num.",
					Hypotheses: []string{"j < card(P)", "l < card(P)", "j ≠ l"},
					Conclusion: "disjoint(image(ρ(y(j)), U(y(j))), image(ρ(y(l)), U(y(l))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					l := p.FixAs[Nat]("l")
					given := p.Assume()
					distinct := p.Have(
						"they are distinct parts",
						"y(j) ∈ P ∧ y(l) ∈ P ∧ y(j) ≠ y(l)",
						By(given, listed.At(j), listed.At(l), yInjective.At(j, l)))
					p.Show(
						"which hold disjoint records",
						By(distinct, apart.At(p.TermAs[C]("y(j)"), p.TermAs[C]("y(l)"))))
				}))
			balancedRows := a.Have(
				"their records balance",
				"disk_balanced(«rows»(card(P), y), κ, λj:A. 1)",
				By(rowsAreT, balanced))
			fewRoots := a.Have(
				"with at most one root",
				"card({r:A | r ∈ «rows»(card(P), y) ∧ t(r) = 1}) ≤ 1",
				ByArith(rowsAreT, oneRoot))
			listedWindows := a.Have(
				"the listed windows are nonempty finite sets listing their records one-to-one",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < card(P)"},
					Conclusion: "U(y(j)) ≠ ∅ ∧ " +
						"finite(U(y(j))) ∧ " +
						"injective_on(U(y(j)), ρ(y(j))) ∧ " +
						"image(ρ(y(j)), U(y(j))) ⊆ R",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"as the windows of descriptors",
						By(smaller, listedIn.At(j), finiteWindows.At(p.TermAs[C]("y(j)"))))
				}))
			σ, disk := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the listed windows copied apart are a disk of the knit under a port map σ",
				"∃σ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(«copy»(card(P), λj:num. U(y(j))), σ) ∧ "+
					"    sockets_joined(«copy»(card(P), λj:num. U(y(j))), σ, «record»(card(P), y), κ) ∧ "+
					"    knit_disk(n, t, κ, «copy»(card(P), λj:num. U(y(j))), «record»(card(P), y), σ)",
				By(
					knit,
					positive,
					listedWindows,
					apartListed,
					balancedRows,
					fewRoots,
					At(
						disk_knit.ListedWindowsDisk,
						R,
						n,
						t,
						κ,
						count,
						a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(y(j))"),
						a.TermAs[Fun2[Nat, Nat, A]]("λj:num. ρ(y(j))"))))
			joined := a.Conjuncts(
				disk,
				"σ is a port map on the copy",
				"joining reversed sockets",
				"under which the copy is a disk of the knit")
			portMap, joinedSockets, knitDisk := joined[0], joined[1], joined[2]
			reversed := a.Unfolded(joinedSockets, disk_knit.SocketsJoinedDef)
			diskClauses := a.Conjuncts(
				a.Unfolded(knitDisk, disk_knit.KnitDiskDef),
				"the sockets of the copy are one-to-one on its darts",
				"and it is a panel")
			oneToOne := diskClauses[0]
			windowsListed := a.Have(
				"the listed windows are nonempty port maps with open stubs",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < card(P)"},
					Conclusion: "U(y(j)) ≠ ∅ ∧ " +
						"port_map_on(U(y(j)), τ(y(j))) ∧ " +
						"port_boundary(s(y(j)), b(y(j))) ⊆ port_darts(U(y(j)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"as their descriptors say, an open dart being a dart",
						BySets(
							smaller,
							listedIn.At(j),
							descriptors.At(p.TermAs[C]("y(j)")),
							port_map.PortWindowDef,
							port_map.PortOpenDef))
				}))
			insideListed := a.Have(
				"inside a listed window the records carry reversed sockets along its pairs",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j < card(P)",
						"d ∈ port_darts(U(y(j)))",
						"d ∉ port_boundary(s(y(j)), b(y(j)))",
					},
					Conclusion: "κ(ρ(y(j), fst(τ(y(j), d))), snd(τ(y(j), d))) = pair_swap(κ(ρ(y(j), fst(d)), snd(d)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					inner := p.Assume()
					p.Show(
						"as in the window",
						By(inner, listedIn.At(j), inside.At(p.TermAs[C]("y(j)"), d)))
				}))
			unreversedListed := a.Have(
				"no port of a listed window carries the reverse of one of its stub sockets",
				Statement{
					Binders:    "∀j i:num. ∀d:prod(num, num).",
					Hypotheses: []string{"j < card(P)", "i < s(y(j))", "d ∈ port_darts(U(y(j)))"},
					Conclusion: "κ(ρ(y(j), fst(d)), snd(d)) ≠ pair_swap(κ(ρ(y(j), fst(b(y(j), i))), snd(b(y(j), i))))",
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
							listedIn.At(j),
							unreversed.At(p.TermAs[C]("y(j)"), i, p.TermAs[Nat]("fst(d)"), p.TermAs[Nat]("snd(d)")),
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("U(y(j))"), d)))
				}))
			layout := a.Conjuncts(
				GroupPremises(
					windowsListed,
					portMap,
					reversed,
					oneToOne,
					insideListed,
					unreversedListed,
					yInjective,
					At(
						CopyPartsLayout,
						count,
						a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(y(j))"),
						a.TermAs[Fun2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]]]("λj:num. τ(y(j))"),
						a.TermAs[Fun[Nat, Nat]]("λj:num. s(y(j))"),
						a.TermAs[Fun2[Nat, Nat, Prod[Nat, Nat]]]("λj:num. b(y(j))"),
						σ,
						a.TermAs[Fun2[Nat, Nat, A]]("λj:num. ρ(y(j))"),
						κ,
						y)),
				"the copies list exactly the records of the listed windows",
				"the parts of the copies are the listed parts",
				"the part listed at j is laid out by the quotient one-to-one onto its window",
				"inside a part σ is the map of the part's window",
				"a dart leaves its part exactly when it lies over a stub")
			recordsListed, partsListed, laidOutListed := layout[0], layout[1], layout[2]
			wiredInside, leaves := layout[3], layout[4]
			recordsOnto := a.Have(
				"so the copy lists T",
				"image(«record»(card(P), y), «copy»(card(P), λj:num. U(y(j)))) = T",
				By(recordsListed, rowsAreT))
			listedOnto := a.Have(
				"the listed parts are the parts of P",
				"image(y, {j:num | j < card(P)}) = P",
				BySets(listed, everyListed))
			partsOnto := a.Have(
				"so the vertices are cut into the parts of P",
				"image(λv:num. y(rem(v, card(P))), «copy»(card(P), λj:num. U(y(j)))) = P",
				By(partsListed, listedOnto))
			laidOut := a.Have(
				"each part is laid out one-to-one onto its window",
				Statement{
					Binders:    "∀i:C.",
					Hypotheses: []string{"i ∈ P"},
					Conclusion: "bijective_on( " +
						"    {v:num | v ∈ «copy»(card(P), λj:num. U(y(j))) ∧ y(rem(v, card(P))) = i}, " +
						"    U(i), " +
						"    λv:num. div(v, card(P)))",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[C]("i")
					in := p.Assume()
					j, atJ := p.ObtainAs[Nat](
						"the part is listed at j",
						"∃j:num. j < card(P) ∧ y(j) = i",
						By(in, everyListed.At(i)))
					p.Show(
						"where the quotient lays it out on its window",
						By(atJ, laidOutListed.At(j, i)))
				}))
			a.Take(copy)
			a.Take(record)
			a.Take(σ)
			a.Take(part)
			a.Take(quotient)
			a.Show(
				"the copies of the listed windows, joined by σ, assemble T",
				Unfold(disk_knit.DiskWindowAssemblyDef),
				By(portMap, recordsOnto, joinedSockets, oneToOne, partsOnto, laidOut, wiredInside, leaves))
		}),
})}
