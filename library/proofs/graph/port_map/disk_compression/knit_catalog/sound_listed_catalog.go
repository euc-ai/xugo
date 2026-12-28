package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogDart is a dart: a vertex with one of its four ports.
type CatalogDart = Prod[Nat, Nat]

// CatalogTag is a tag of the catalog: a descriptor with the index of one of its alternatives.
type CatalogTag = Prod[C, Nat]

// CatalogRecord is a record of the new knit: a tag with a vertex of its window.
type CatalogRecord = Prod[Prod[C, Nat], Nat]

// ListedCatalogDisk — the new windows of distinct tags ℓ(0), …, ℓ(N − 1) whose descriptors hold
// disjoint sets of old records, copied apart, are a disk of the new knit once the old records of
// the tags balance with at most one root and the new records of the tags balance: vertex u of the
// window of ℓ(j) is copied as u·N + j, carrying the record (ℓ(j), u), and some port map joins the
// copies along reversed sockets, which the new knit makes a disk (knit_disk). The old windows,
// copied the same way, are a disk of the old knit (ListedWindowsDisk), wired inside as the windows
// are and leaving each window at the copies of its stubs (CopyWindowWires); so is the new copy,
// joined by a port map of the listed records (ListedWindowsPortMap), whose sockets are one-to-one since
// its stubs carry the sockets of the old stubs (WindowSocketsDistinct). The new copy joins two
// stubs where the old copy does, the old sockets being one-to-one, and replacing the windows that
// are not kept by their disks leaves a disk (CopySubstitution), whose terminals lie in kept
// windows.
var ListedCatalogDisk = listedCatalogDiskThm{family.Add(registry.ProofEntry{
	Name: "ListedCatalogDisk",
	Key:  "prop_9dd02c2a3d2f011a",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀N:num. " +
			"∀ℓ:(num → prod(C, num)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    «kept»(x, j) ∨ " +
				"    ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ∧ " +
				"        (∀u:num. u ∈ Γ(x).window(j) ⇒ Γ(x).terminal(j, u) = 0) ∧ " +
				"        port_patch(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
				"        port_disk(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)))",
			"0 < N",
			"∀j:num. j < N ⇒ ℓ(j) ∈ disk_catalog_tags(X₀, Γ)",
			"injective_on({j:num | j < N}, ℓ)",
			"∀j l:num. " +
				"    j < N ∧ l < N ∧ j ≠ l ⇒ " +
				"    disjoint(image(ρ(fst(ℓ(j))), U(fst(ℓ(j)))), image(ρ(fst(ℓ(l))), U(fst(ℓ(l)))))",
			"disk_balanced(«old rows», κ, λa:A. 1)",
			"card({a:A | a ∈ «old rows» ∧ t(a) = 1}) ≤ 1",
			"disk_balanced(«new rows», «new socket», λr:prod(prod(C, num), num). 1)",
		},
		Conclusion: "∃μ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(«new copy», μ) ∧ " +
			"    sockets_joined(«new copy», μ, «new record», «new socket») ∧ " +
			"    knit_disk(n, «new terminal», «new socket», «new copy», «new record», μ)",
		Abbrev: Abbrev{
			{Name: "old rows", Text: "⋃image(λj:num. image(ρ(fst(ℓ(j))), U(fst(ℓ(j)))), {j:num | j < N})"},
			{Name: "new rows", Text: "{r:prod(prod(C, num), num) | " +
				"    r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(ℓ, {j:num | j < N})}"},
			{Name: "new copy", Text: "«copy»(N, λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j))))"},
			{Name: "old record", Text: "λv:num. ρ(fst(ℓ(rem(v, N))), div(v, N))"},
			{Name: "new record", Text: "λv:num. (ℓ(rem(v, N)), div(v, N))"},
			{Name: "kept", Text: "λx:C. λj:num. " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u)))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, CatalogDart, CatalogDart],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, CatalogDart],
			ρ *Arrow2[C, Nat, A],
			Γ *Arrow[C, DiskAlternatives[B]],
			N *Expr[Nat],
			ℓ *Arrow[Nat, CatalogTag],
			knit, descriptors, catalog, replaced, positive, listed, oneToOne, apart, oldBalanced, fewRoots, newBalanced Fact,
		) {
			old := readOldWindows(a, descriptors)
			layouts, oldInside, unreversed, lifts := old.laid, old.inside, old.unreversed, old.lifts
			newWindows := readWindows(a, Read(DiskCatalogWindows, catalog))
			newInside := readJoined(a, Read(DiskCatalogJoined, catalog))
			alone := readAlone(a, Read(DiskCatalogUnique, catalog))
			stubSockets := readStubs(a, Read(DiskCatalogStubs, catalog))
			U1 := a.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). Γ(fst(w)).window(snd(w))")
			b1 := a.TermAs[Fun2[CatalogTag, Nat, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).stub(snd(w))")
			κ1 := a.TermAs[Fun2[CatalogRecord, Nat, Prod[B, B]]]("«new socket»")
			oldCopy := a.TermAs[Set[Nat]]("«copy»(N, λj:num. U(fst(ℓ(j))))")
			newCopy := a.TermAs[Set[Nat]]("«new copy»")
			newRecord := a.TermAs[Fun[Nat, CatalogRecord]]("«new record»")
			below := a.TermAs[Set[Nat]]("{j:num | j < N}")
			listedTags := a.TermAs[Set[CatalogTag]]("image(ℓ, {j:num | j < N})")
			oldSocket := a.TermAs[Fun[CatalogDart, Prod[B, B]]](
				"λd:prod(num, num). κ(«old record»(fst(d)), snd(d))")
			newSocket := a.TermAs[Fun[CatalogDart, Prod[B, B]]](
				"λd:prod(num, num). «new socket»(«new record»(fst(d)), snd(d))")
			oldDarts := a.Conjuncts(
				At(CopyWindowDarts, N, a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(fst(ℓ(j)))")),
				"a number is an old copy when its remainder names a window holding its quotient",
				"division by N maps the copy of an old window one-to-one onto it",
				"a dart of an old window is copied to a dart of its copy",
				"a dart of the copy of an old window is the copy of a dart of the window")
			newDarts := a.Conjuncts(
				At(CopyWindowDarts, N, a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))")),
				"a number is a new copy when its remainder names a window holding its quotient",
				"division by N maps the copy of a new window one-to-one onto it",
				"a dart of a new window is copied to a dart of its copy",
				"a dart of the copy of a new window is the copy of a dart of the window")
			oldVertices, newVertices := oldDarts[0], newDarts[0]
			listedIn := a.Have(
				"the listed tags are tags of descriptors of X₀",
				"∀j:num. j < N ⇒ fst(ℓ(j)) ∈ X₀",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"a tag names a descriptor of X₀",
						BySets(smaller, listed.At(j)))
				}))
			oldListing := a.Have(
				"each listed old window is a nonempty finite set listing its records one-to-one",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < N",
					},
					Conclusion: "U(fst(ℓ(j))) ≠ ∅ ∧ " +
						"finite(U(fst(ℓ(j)))) ∧ " +
						"injective_on(U(fst(ℓ(j))), ρ(fst(ℓ(j)))) ∧ " +
						"image(ρ(fst(ℓ(j))), U(fst(ℓ(j)))) ⊆ R",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(
							smaller,
							listedIn.At(j),
							layouts.At(p.TermAs[C]("fst(ℓ(j))")),
							port_map.PortMapFinite.At(
								p.TermAs[Set[Nat]]("U(fst(ℓ(j)))"), p.TermAs[Fun[CatalogDart, CatalogDart]]("τ(fst(ℓ(j)))"))))
				}))
			σ, oldDisk := a.UnpackAs[Fun[CatalogDart, CatalogDart]](
				GroupPremises(
					knit,
					positive,
					oldListing,
					apart,
					oldBalanced,
					fewRoots,
					At(
						disk_knit.ListedWindowsDisk,
						R,
						n,
						t,
						κ,
						N,
						a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(fst(ℓ(j)))"),
						a.TermAs[Fun2[Nat, Nat, A]]("λj:num. ρ(fst(ℓ(j)))"))),
				"σ")
			oldParts := a.Conjuncts(
				oldDisk,
				"the old windows, copied apart, are a disk of the old knit: σ is a port map on the old copy",
				"joining reversed sockets",
				"which the old knit makes a disk")
			oldMapped := oldParts[0]
			oldJoined := a.Unfolded(oldParts[1], disk_knit.SocketsJoinedDef)
			oldDiskParts := a.Conjuncts(
				a.Unfolded(oldParts[2], disk_knit.KnitDiskDef),
				"its sockets are one-to-one",
				"and it is a panel")
			oldOneToOne := oldDiskParts[0]
			e, oldPanel := a.UnpackAs[Fun[Nat, CatalogDart]](
				a.Unfolded(oldDiskParts[1], panel_certificate.PortPanelDef), "e")
			oldPanelParts := a.Conjuncts(
				oldPanel,
				"e marks the terminals of the old copy",
				"the old copy is a disk patch along e",
				"and a disk")
			oldPatch, oldIsDisk := oldPanelParts[1], oldPanelParts[2]
			oldMarks := a.Conjuncts(
				a.Unfolded(oldPanelParts[0], panel_certificate.PortMarkedDef),
				"e lists the terminals at port 0 of the old copies with their labels",
				"every terminal label of the old copy is listed")
			oldTerminals, oldLabelled := oldMarks[0], oldMarks[1]
			newListed := a.Have(
				"a listed new window is finite and gives its vertex u "+
					"the record (ℓ(j), u), distinct vertices distinct records",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < N",
					},
					Conclusion: "finite(Γ(fst(ℓ(j))).window(snd(ℓ(j)))) ∧ " +
						"injective_on(Γ(fst(ℓ(j))).window(snd(ℓ(j))), λu:num. (ℓ(j), u))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					finiteWindow := p.Have(
						"a port map lives on a finite set",
						"finite(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
						By(
							smaller,
							listed.At(j),
							newWindows.At(ℓ.Apply(j)),
							port_map.PortMapOnDef.At(
								p.TermAs[Set[Nat]]("Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
								p.TermAs[Fun[CatalogDart, CatalogDart]]("Γ(fst(ℓ(j))).map(snd(ℓ(j)))"))))
					p.Show(
						"and a record names its vertex",
						By(
							finiteWindow,
							functions.InjectiveOnDef.At(
								p.TermAs[Set[Nat]]("Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
								p.TermAs[Fun[Nat, CatalogRecord]]("λu:num. (ℓ(j), u)")),
							pairs.PairEq))
				}))
			newApart := a.Have(
				"the windows of distinct listed tags hold distinct records",
				Statement{
					Binders: "∀j l:num.",
					Hypotheses: []string{
						"j < N",
						"l < N",
						"j ≠ l",
					},
					Conclusion: "disjoint(image(λu:num. (ℓ(j), u), Γ(fst(ℓ(j))).window(snd(ℓ(j)))), " +
						"    image(λu:num. (ℓ(l), u), Γ(fst(ℓ(l))).window(snd(ℓ(l)))))",
				},
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					p.FixAs[Nat]("l")
					distinct := p.Assume()
					tags := p.Have(
						"their tags are distinct, ℓ being one-to-one",
						"ℓ(j) ≠ ℓ(l)",
						By(distinct, oneToOne, functions.InjectiveOnDef.At(below, ℓ)))
					p.Show(
						"and a record names its tag",
						BySets(tags, pairs.PairEq))
				}))
			newRowsListed := a.Have(
				"the new records of the tags are the records of the listed windows",
				"«new rows» = "+
					"⋃image(λj:num. image(λu:num. (ℓ(j), u), Γ(fst(ℓ(j))).window(snd(ℓ(j)))), {j:num | j < N})",
				BySets(listed, pairs.PairEta, pairs.Fst, pairs.Snd))
			newRowsBalanced := a.Have(
				"so the records of the listed windows balance",
				"disk_balanced( "+
					"    ⋃image(λj:num. image(λu:num. (ℓ(j), u), Γ(fst(ℓ(j))).window(snd(ℓ(j)))), {j:num | j < N}), "+
					"    «new socket», "+
					"    λr:prod(prod(C, num), num). 1)",
				newRowsListed.RwRev(),
				By(newBalanced))
			newListing := a.Conjuncts(
				GroupPremises(
					positive,
					newListed,
					newApart,
					newRowsBalanced,
					At(
						disk_knit.ListedWindowsPortMap,
						N,
						a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
						a.TermAs[Fun2[Nat, Nat, CatalogRecord]]("λj:num. λu:num. (ℓ(j), u)"),
						κ1)),
				"the new windows, copied apart, are finitely many copies",
				"listing the new records of the tags one-to-one",
				"and a port map joins them along reversed sockets")
			recordsListing, newJoins := newListing[1], newListing[2]
			recordsOneToOne := a.Conjuncts(
				a.Unfolded(recordsListing, functions.BijectiveOnDef),
				"distinct new copies carry distinct records",
				"the records of the listed windows")[0]
			μ, newMap := a.UnpackAs[Fun[CatalogDart, CatalogDart]](newJoins, "μ")
			mapped := a.Conjuncts(
				newMap,
				"μ is a port map on the new copy",
				"joining reversed sockets")
			newMapped := mapped[0]
			newJoined := a.Unfolded(mapped[1], disk_knit.SocketsJoinedDef)
			oldStubDarts := a.Have(
				"the copy of an old stub is a dart of the old copy carrying the record of the stub's vertex",
				Statement{
					Binders:    "∀j i:num.",
					Hypotheses: []string{"j < N", "i < s(fst(ℓ(j)))"},
					Conclusion: "«copied»(N, j, b(fst(ℓ(j)), i)) ∈ port_darts(«copy»(N, λj:num. U(fst(ℓ(j))))) ∧ " +
						"«old record»(fst(«copied»(N, j, b(fst(ℓ(j)), i)))) = ρ(fst(ℓ(j)), fst(b(fst(ℓ(j)), i)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[Nat]("i")
					stub := p.Assume()
					x := p.TermAs[C]("fst(ℓ(j))")
					stubPair := p.TermAs[CatalogDart]("b(fst(ℓ(j)), i)")
					stubDart := p.Have(
						"an old stub is an open dart of its window",
						"b(fst(ℓ(j)), i) ∈ port_darts(U(fst(ℓ(j))))",
						BySets(stub, listedIn.At(j), layouts.At(x), port_map.PortBoundaryDef, port_map.PortOpenDef))
					vertex := p.TermAs[Nat]("fst(b(fst(ℓ(j)), i)) * N + j")
					copied := p.Have(
						"its vertex is copied into the old copy, leaving j and the vertex",
						"fst(b(fst(ℓ(j)), i)) * N + j ∈ «copy»(N, λj:num. U(fst(ℓ(j)))) ∧ "+
							"rem(fst(b(fst(ℓ(j)), i)) * N + j, N) = j ∧ "+
							"div(fst(b(fst(ℓ(j)), i)) * N + j, N) = fst(b(fst(ℓ(j)), i))",
						By(
							stub,
							stubDart,
							oldVertices.At(vertex),
							nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(b(fst(ℓ(j)), i))")),
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("U(fst(ℓ(j)))"), stubPair)))
					p.Show(
						"so its copy is a dart of the old copy with the record of the vertex",
						By(
							stubDart,
							copied,
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("U(fst(ℓ(j)))"), stubPair),
							port_map.PortDartAt.At(oldCopy, vertex, p.TermAs[Nat]("snd(b(fst(ℓ(j)), i))")),
							pairs.Fst))
				}))
			socketsOneToOne := a.Have(
				"the sockets of the new copy are one-to-one",
				"injective_on(port_darts(«new copy»), "+
					"    λd:prod(num, num). «new socket»(«new record»(fst(d)), snd(d)))",
				Derive(func(sub *Argument) {
					stubsApart := sub.Have(
						"the stubs of the new windows of the tags carry distinct sockets",
						Statement{
							Binders: "∀j l i q:num.",
							Hypotheses: []string{
								"j < N",
								"l < N",
								"i < s(fst(ℓ(j)))",
								"q < s(fst(ℓ(l)))",
								"«new socket»((ℓ(j), fst(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))), " +
									"    snd(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))) = " +
									"«new socket»((ℓ(l), fst(Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q))), snd(Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q)))",
							},
							Conclusion: "j = l ∧ i = q",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							l := p.FixAs[Nat]("l")
							i := p.FixAs[Nat]("i")
							q := p.FixAs[Nat]("q")
							given := p.Assume()
							sameSocket := p.Have(
								"they carry the sockets of the old stubs, so the copies of the old stubs carry one socket",
								"κ(«old record»(fst(«copied»(N, j, b(fst(ℓ(j)), i)))), snd(«copied»(N, j, b(fst(ℓ(j)), i)))) = "+
									"κ(«old record»(fst(«copied»(N, l, b(fst(ℓ(l)), q)))), snd(«copied»(N, l, b(fst(ℓ(l)), q))))",
								By(
									given,
									listed.At(j),
									listed.At(l),
									stubSockets.At(ℓ.Apply(j), i),
									stubSockets.At(ℓ.Apply(l), q),
									oldStubDarts.At(j, i),
									oldStubDarts.At(l, q),
									pairs.Snd))
							sameDart := p.Have(
								"the old sockets are one-to-one, so the two copies are one dart",
								"«copied»(N, j, b(fst(ℓ(j)), i)) = «copied»(N, l, b(fst(ℓ(l)), q))",
								By(
									sameSocket,
									oldStubDarts.At(j, i),
									oldStubDarts.At(l, q),
									given,
									oldOneToOne,
									functions.InjectiveOnDef.At(
										p.TermAs[Set[CatalogDart]]("port_darts(«copy»(N, λj:num. U(fst(ℓ(j)))))"), oldSocket)))
							first := p.TermAs[CatalogDart]("b(fst(ℓ(j)), i)")
							second := p.TermAs[CatalogDart]("b(fst(ℓ(l)), q)")
							sameStub := p.Have(
								"so they copy one stub of one window",
								"j = l ∧ b(fst(ℓ(j)), i) = b(fst(ℓ(l)), q)",
								By(
									given,
									sameDart,
									nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(b(fst(ℓ(j)), i))")),
									nat_div_mod.DivModMultAdd.At(N, l, p.TermAs[Nat]("fst(b(fst(ℓ(l)), q))")),
									pairs.PairEq,
									pairs.PairEta.At(first),
									pairs.PairEta.At(second)))
							x := p.TermAs[C]("fst(ℓ(j))")
							p.Show(
								"and the stubs of a window are distinct",
								By(
									given,
									sameStub,
									listedIn.At(j),
									layouts.At(x),
									functions.InjectiveOnDef.At(
										p.TermAs[Set[Nat]]("{i:num | i < s(fst(ℓ(j)))}"), p.TermAs[Fun[Nat, CatalogDart]]("b(fst(ℓ(j)))"))))
						}))
					tagsListed := sub.Have(
						"a listed tag is a tag",
						"∀w:prod(C, num). w ∈ image(ℓ, {j:num | j < N}) ⇒ w ∈ disk_catalog_tags(X₀, Γ)",
						Derive(func(p *Argument) {
							w := p.FixAs[CatalogTag]("w")
							in := p.Assume()
							p.Show(
								"as ℓ lists tags",
								By(in, listed, set_basic.InImage.At(ℓ, below, w)))
						}))
					aloneListed := sub.Have(
						"the sockets of the darts of the listed windows off their stubs are carried by no other port",
						Statement{
							Binders: "∀y:prod(C, num). ∀d:prod(num, num). ∀r:prod(prod(C, num), num). ∀p:num.",
							Hypotheses: []string{
								"y ∈ image(ℓ, {j:num | j < N})",
								"d ∈ port_darts(Γ(fst(y)).window(snd(y)))",
								"d ∉ port_boundary(s(fst(y)), Γ(fst(y)).stub(snd(y)))",
								"r ∈ " +
									"{r:prod(prod(C, num), num) | " +
									"    fst(r) ∈ image(ℓ, {j:num | j < N}) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
								"p < 4",
								"«new socket»(r, p) = «new socket»((y, fst(d)), snd(d))",
							},
							Conclusion: "r = (y, fst(d)) ∧ p = snd(d)",
						},
						Derive(func(p *Argument) {
							y := p.FixAs[CatalogTag]("y")
							d := p.FixAs[CatalogDart]("d")
							r := p.FixAs[CatalogRecord]("r")
							port := p.FixAs[Nat]("p")
							given := p.Assume()
							p.Show(
								"a listed tag is a tag, and its records are records",
								BySets(
									given,
									tagsListed.At(y),
									tagsListed.At(p.TermAs[CatalogTag]("fst(r)")),
									alone.At(y, d, r, port)))
						}))
					stubsListed := sub.Have(
						"the stubs of the listed windows carry distinct sockets",
						Statement{
							Binders: "∀y z:prod(C, num). ∀i j:num.",
							Hypotheses: []string{
								"y ∈ image(ℓ, {j:num | j < N})",
								"z ∈ image(ℓ, {j:num | j < N})",
								"i < s(fst(y))",
								"j < s(fst(z))",
								"«new socket»((y, fst(Γ(fst(y)).stub(snd(y), i))), snd(Γ(fst(y)).stub(snd(y), i))) = " +
									"«new socket»((z, fst(Γ(fst(z)).stub(snd(z), j))), snd(Γ(fst(z)).stub(snd(z), j)))",
							},
							Conclusion: "y = z ∧ i = j",
						},
						Derive(func(p *Argument) {
							y := p.FixAs[CatalogTag]("y")
							z := p.FixAs[CatalogTag]("z")
							i := p.FixAs[Nat]("i")
							j := p.FixAs[Nat]("j")
							given := p.Assume()
							g, atY := p.ObtainAs[Nat](
								"y is ℓ(g)",
								"∃g:num. g < N ∧ y = ℓ(g)",
								By(given, set_basic.InImage.At(ℓ, below, y)))
							h, atZ := p.ObtainAs[Nat](
								"z is ℓ(h)",
								"∃h:num. h < N ∧ z = ℓ(h)",
								By(given, set_basic.InImage.At(ℓ, below, z)))
							p.Show(
								"so the indices are one",
								By(given, atY, atZ, stubsApart.At(g, h, i, j)))
						}))
					recordsListed := sub.Have(
						"the record of a new copy is a record of a listed tag",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v ∈ «new copy»",
							},
							Conclusion: "«new record»(v) ∈ " +
								"{r:prod(prod(C, num), num) | " +
								"    fst(r) ∈ image(ℓ, {j:num | j < N}) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
						},
						Derive(func(p *Argument) {
							v := p.FixAs[Nat]("v")
							isCopy := p.Assume()
							p.Show(
								"its tag is listed by its remainder",
								BySets(
									isCopy,
									newVertices.At(v),
									set_basic.InImage.At(ℓ, below, p.TermAs[CatalogTag]("ℓ(rem(v, N))")),
									pairs.Fst,
									pairs.Snd))
						}))
					sub.Show(
						"two darts of the new copy carrying one socket are one port of one record, so one dart",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(p *Argument) {
							d := p.FixAs[CatalogDart]("d")
							g := p.FixAs[CatalogDart]("g")
							same := p.Assume()
							ends := p.Have(
								"both are darts of the new copy",
								"fst(d) ∈ «new copy» ∧ snd(d) < 4 ∧ fst(g) ∈ «new copy» ∧ snd(g) < 4",
								By(same, port_map.PortDartMember.At(newCopy, d), port_map.PortDartMember.At(newCopy, g)))
							first := p.TermAs[CatalogRecord]("«new record»(fst(d))")
							second := p.TermAs[CatalogRecord]("«new record»(fst(g))")
							records := p.Have(
								"their records are records of listed tags",
								"«new record»(fst(d)) ∈ "+
									"{r:prod(prod(C, num), num) | "+
									"    fst(r) ∈ image(ℓ, {j:num | j < N}) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))} ∧ "+
									"«new record»(fst(g)) ∈ "+
									"{r:prod(prod(C, num), num) | "+
									"    fst(r) ∈ image(ℓ, {j:num | j < N}) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
								By(ends, recordsListed.At(p.TermAs[Nat]("fst(d)")), recordsListed.At(p.TermAs[Nat]("fst(g)"))))
							samePort := p.Have(
								"the records of whole windows carry one-to-one sockets, so d and g are one port of one record",
								"«new record»(fst(d)) = «new record»(fst(g)) ∧ snd(d) = snd(g)",
								By(
									records,
									ends,
									same,
									aloneListed,
									stubsListed,
									At(
										WindowSocketsDistinct,
										listedTags,
										U1,
										p.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). s(fst(w))"),
										b1,
										κ1,
										first,
										second,
										p.TermAs[Nat]("snd(d)"),
										p.TermAs[Nat]("snd(g)"))))
							vertex := p.Have(
								"distinct copies carry distinct records",
								"fst(d) = fst(g)",
								By(ends, samePort, recordsOneToOne, functions.InjectiveOnDef.At(newCopy, newRecord)))
							p.Show(
								"so d is g",
								By(vertex, samePort, pairs.PairEta.At(d), pairs.PairEta.At(g)))
						}))
				}))
			oldRecordAt := a.Have(
				"the copy of a dart of old window j carries the record of the dart's vertex",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j < N",
					},
					Conclusion: "«old record»(fst(«copied»(N, j, d))) = ρ(fst(ℓ(j)), fst(d)) ∧ " +
						"snd(«copied»(N, j, d)) = snd(d)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[CatalogDart]("d")
					smaller := p.Assume()
					p.Show(
						"the copy leaves j and the vertex",
						By(smaller, nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(d)")), pairs.Fst, pairs.Snd))
				}))
			newRecordAt := a.Have(
				"the copy of a dart of new window j carries the record (ℓ(j), vertex)",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j < N",
					},
					Conclusion: "«new record»(fst(«copied»(N, j, d))) = (ℓ(j), fst(d)) ∧ " +
						"snd(«copied»(N, j, d)) = snd(d)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[CatalogDart]("d")
					smaller := p.Assume()
					p.Show(
						"the copy leaves j and the vertex",
						By(smaller, nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(d)")), pairs.Fst, pairs.Snd))
				}))
			oldWired := a.Have(
				"σ wires the copy of an old window inside as the window "+
					"is wired, and leaves it exactly at the copies of its stubs",
				"(∀j:num. ∀d:prod(num, num). "+
					"    j < N ∧ d ∈ port_darts(U(fst(ℓ(j)))) ∧ d ∉ port_boundary(s(fst(ℓ(j))), b(fst(ℓ(j)))) ⇒ "+
					"    σ(«copied»(N, j, d)) = «copied»(N, j, τ(fst(ℓ(j)), d))) ∧ "+
					"(∀j:num. "+
					"    j < N ⇒ "+
					"    port_boundary(s(fst(ℓ(j))), λi:num. «copied»(N, j, b(fst(ℓ(j)), i))) = "+
					"    {d:prod(num, num) | "+
					"        d ∈ port_darts(«window»(N, λi:num. U(fst(ℓ(i))), j)) ∧ "+
					"        σ(d) ∉ port_darts(«window»(N, λi:num. U(fst(ℓ(i))), j))})",
				Derive(func(sub *Argument) {
					oldMaps := sub.Have(
						"the old windows of the tags are port maps whose stubs are darts",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < N",
							},
							Conclusion: "port_map_on(U(fst(ℓ(j))), τ(fst(ℓ(j)))) ∧ " +
								"port_boundary(s(fst(ℓ(j))), b(fst(ℓ(j)))) ⊆ port_darts(U(fst(ℓ(j))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							smaller := p.Assume()
							p.Show(
								"as their descriptors say",
								BySets(smaller, listedIn.At(j), layouts.At(p.TermAs[C]("fst(ℓ(j))")), port_map.PortOpenDef))
						}))
					oldInsideCopied := sub.Have(
						"inside an old window the copies carry reversed sockets along its pairs",
						Statement{
							Binders: "∀j:num. ∀d:prod(num, num).",
							Hypotheses: []string{
								"j < N",
								"d ∈ port_darts(U(fst(ℓ(j))))",
								"d ∉ port_boundary(s(fst(ℓ(j))), b(fst(ℓ(j))))",
							},
							Conclusion: "κ(«old record»(fst(«copied»(N, j, τ(fst(ℓ(j)), d)))), " +
								"    snd(«copied»(N, j, τ(fst(ℓ(j)), d)))) = " +
								"pair_swap(κ(«old record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							d := p.FixAs[CatalogDart]("d")
							inner := p.Assume()
							p.Show(
								"as in the window",
								By(
									inner,
									listedIn.At(j),
									oldInside.At(p.TermAs[C]("fst(ℓ(j))"), d),
									oldRecordAt.At(j, d),
									oldRecordAt.At(j, p.TermAs[CatalogDart]("τ(fst(ℓ(j)), d)"))))
						}))
					oldStubsCopied := sub.Have(
						"no port of the copy of an old window carries the reverse of one of its stub sockets",
						Statement{
							Binders:    "∀j i:num. ∀d:prod(num, num).",
							Hypotheses: []string{"j < N", "i < s(fst(ℓ(j)))", "d ∈ port_darts(U(fst(ℓ(j))))"},
							Conclusion: "κ(«old record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))) ≠ " +
								"pair_swap( " +
								"    κ(«old record»(fst(«copied»(N, j, b(fst(ℓ(j)), i)))), snd(«copied»(N, j, b(fst(ℓ(j)), i)))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							i := p.FixAs[Nat]("i")
							d := p.FixAs[CatalogDart]("d")
							given := p.Assume()
							x := p.TermAs[C]("fst(ℓ(j))")
							p.Show(
								"as in the window",
								By(
									given,
									listedIn.At(j),
									unreversed.At(x, i, p.TermAs[Nat]("fst(d)"), p.TermAs[Nat]("snd(d)")),
									oldRecordAt.At(j, d),
									oldRecordAt.At(j, p.TermAs[CatalogDart]("b(fst(ℓ(j)), i)")),
									port_map.PortDartMember.At(p.TermAs[Set[Nat]]("U(fst(ℓ(j)))"), d)))
						}))
					sub.Show(
						"σ has one-to-one sockets reversed along its pairs, as the old windows do inside (CopyWindowWires)",
						By(
							GroupPremises(
								oldMaps,
								oldMapped,
								oldJoined,
								oldOneToOne,
								oldInsideCopied,
								oldStubsCopied,
								At(
									CopyWindowWires,
									N,
									sub.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(fst(ℓ(j)))"),
									sub.TermAs[Fun2[Nat, CatalogDart, CatalogDart]]("λj:num. τ(fst(ℓ(j)))"),
									sub.TermAs[Fun[Nat, Nat]]("λj:num. s(fst(ℓ(j)))"),
									sub.TermAs[Fun2[Nat, Nat, CatalogDart]]("λj:num. b(fst(ℓ(j)))"),
									σ,
									oldSocket))))
				}))
			oldWires := a.Conjuncts(
				oldWired,
				"σ wires the copy of an old window inside as the window is wired",
				"and leaves it exactly at the copies of its stubs")
			oldWiredInside, oldLeaves := oldWires[0], oldWires[1]
			newWired := a.Have(
				"μ wires the copy of a new window inside as the window is "+
					"wired, and leaves it exactly at the copies of its stubs",
				"(∀j:num. ∀d:prod(num, num). "+
					"    j < N ∧ "+
					"    d ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j)))) ∧ "+
					"    d ∉ port_boundary(s(fst(ℓ(j))), Γ(fst(ℓ(j))).stub(snd(ℓ(j)))) ⇒ "+
					"    μ(«copied»(N, j, d)) = «copied»(N, j, Γ(fst(ℓ(j))).map(snd(ℓ(j)), d))) ∧ "+
					"(∀j:num. "+
					"    j < N ⇒ "+
					"    port_boundary(s(fst(ℓ(j))), λi:num. «copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))) = "+
					"    {d:prod(num, num) | "+
					"        d ∈ port_darts(«window»(N, λi:num. Γ(fst(ℓ(i))).window(snd(ℓ(i))), j)) ∧ "+
					"        μ(d) ∉ port_darts(«window»(N, λi:num. Γ(fst(ℓ(i))).window(snd(ℓ(i))), j))})",
				Derive(func(sub *Argument) {
					newMaps := sub.Have(
						"and so are the new windows",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < N",
							},
							Conclusion: "port_map_on(Γ(fst(ℓ(j))).window(snd(ℓ(j))), Γ(fst(ℓ(j))).map(snd(ℓ(j)))) ∧ " +
								"port_boundary(s(fst(ℓ(j))), Γ(fst(ℓ(j))).stub(snd(ℓ(j)))) ⊆ " +
								"port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							smaller := p.Assume()
							p.Show(
								"as the tags say",
								BySets(smaller, listed.At(j), newWindows.At(ℓ.Apply(j)), port_map.PortOpenDef))
						}))
					oldStubsIn := sub.Have(
						"the stubs of an old window are darts of it",
						"∀x:C. x ∈ X₀ ⇒ port_boundary(s(x), b(x)) ⊆ port_darts(U(x))",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							in := p.Assume()
							p.Show(
								"being open darts",
								BySets(in, layouts.At(x), port_map.PortOpenDef))
						}))
					alternatives := sub.Have(
						"the alternatives are windows",
						Statement{
							Binders: "∀x:C. ∀j:num.",
							Hypotheses: []string{
								"x ∈ X₀",
								"j < Γ(x).count",
							},
							Conclusion: "port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j))",
						},
						By(Read(DiskCatalogWindows, catalog)))
					newUnreversed := sub.Have(
						"no port of a new window carries the reverse of one of its stub sockets (CatalogUnreversed)",
						Statement{
							Binders: "∀w:prod(C, num). ∀i:num. ∀d:prod(num, num).",
							Hypotheses: []string{
								"w ∈ disk_catalog_tags(X₀, Γ)",
								"i < s(fst(w))",
								"d ∈ port_darts(Γ(fst(w)).window(snd(w)))",
							},
							Conclusion: "«new socket»((w, fst(d)), snd(d)) ≠ " +
								"pair_swap(«new socket»((w, fst(Γ(fst(w)).stub(snd(w), i))), snd(Γ(fst(w)).stub(snd(w), i))))",
						},
						Derive(func(p *Argument) {
							p.FixAs[CatalogTag]("w")
							i := p.FixAs[Nat]("i")
							d := p.FixAs[CatalogDart]("d")
							given := p.Assume()
							p.Show(
								"the stub sockets of the old windows being unreversed",
								By(
									given,
									oldStubsIn,
									unreversed,
									alternatives,
									Read(DiskCatalogJoined, catalog),
									Read(DiskCatalogUnique, catalog),
									Read(DiskCatalogStubs, catalog),
									pairs.Fst,
									pairs.Snd,
									At(
										CatalogUnreversed,
										κ,
										X0,
										U,
										s,
										b,
										ρ,
										Γ,
										p.TermAs[C]("fst(w)"),
										p.TermAs[Nat]("snd(w)"),
										i,
										d)))
						}))
					newInsideCopied := sub.Have(
						"inside a new window the copies carry reversed sockets along its pairs",
						Statement{
							Binders: "∀j:num. ∀d:prod(num, num).",
							Hypotheses: []string{
								"j < N",
								"d ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
								"d ∉ port_boundary(s(fst(ℓ(j))), Γ(fst(ℓ(j))).stub(snd(ℓ(j))))",
							},
							Conclusion: "«new socket»(«new record»(fst(«copied»(N, j, Γ(fst(ℓ(j))).map(snd(ℓ(j)), d)))), " +
								"    snd(«copied»(N, j, Γ(fst(ℓ(j))).map(snd(ℓ(j)), d)))) = " +
								"pair_swap(«new socket»(«new record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							d := p.FixAs[CatalogDart]("d")
							inner := p.Assume()
							p.Show(
								"as in the window",
								By(
									inner,
									listed.At(j),
									newInside.At(ℓ.Apply(j), d),
									newRecordAt.At(j, d),
									newRecordAt.At(j, p.TermAs[CatalogDart]("Γ(fst(ℓ(j))).map(snd(ℓ(j)), d)"))))
						}))
					newStubsCopied := sub.Have(
						"no port of the copy of a new window carries the reverse of one of its stub sockets",
						Statement{
							Binders:    "∀j i:num. ∀d:prod(num, num).",
							Hypotheses: []string{"j < N", "i < s(fst(ℓ(j)))", "d ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))"},
							Conclusion: "«new socket»(«new record»(fst(«copied»(N, j, d))), snd(«copied»(N, j, d))) ≠ " +
								"pair_swap(«new socket»(«new record»(fst(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)))), " +
								"        snd(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							i := p.FixAs[Nat]("i")
							d := p.FixAs[CatalogDart]("d")
							given := p.Assume()
							p.Show(
								"as in the window",
								By(
									given,
									listed.At(j),
									newUnreversed.At(ℓ.Apply(j), i, d),
									newRecordAt.At(j, d),
									newRecordAt.At(j, p.TermAs[CatalogDart]("Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)"))))
						}))
					sub.Show(
						"μ has one-to-one sockets reversed along its pairs, as the new windows do inside (CopyWindowWires)",
						By(
							GroupPremises(
								newMaps,
								newMapped,
								newJoined,
								socketsOneToOne,
								newInsideCopied,
								newStubsCopied,
								At(
									CopyWindowWires,
									N,
									sub.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
									sub.TermAs[Fun2[Nat, CatalogDart, CatalogDart]]("λj:num. Γ(fst(ℓ(j))).map(snd(ℓ(j)))"),
									sub.TermAs[Fun[Nat, Nat]]("λj:num. s(fst(ℓ(j)))"),
									sub.TermAs[Fun2[Nat, Nat, CatalogDart]]("λj:num. Γ(fst(ℓ(j))).stub(snd(ℓ(j)))"),
									μ,
									newSocket))))
				}))
			newWires := a.Conjuncts(
				newWired,
				"μ wires the copy of a new window inside as the window is wired",
				"and leaves it exactly at the copies of its stubs")
			newWiredInside, newLeaves := newWires[0], newWires[1]
			newStubDarts := a.Have(
				"the copy of a new stub is a dart of the new copy",
				Statement{
					Binders: "∀j i:num.",
					Hypotheses: []string{
						"j < N",
						"i < s(fst(ℓ(j)))",
					},
					Conclusion: "«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)) ∈ port_darts(«new copy»)",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					p.FixAs[Nat]("i")
					stub := p.Assume()
					w := ℓ.Apply(j)
					stubPair := p.TermAs[CatalogDart]("Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)")
					stubDart := p.Have(
						"a new stub is an open dart of its window",
						"Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i) ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
						BySets(stub, listed.At(j), newWindows.At(w), port_map.PortBoundaryDef, port_map.PortOpenDef))
					vertex := p.TermAs[Nat]("fst(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)) * N + j")
					copied := p.Have(
						"its vertex is copied into the new copy",
						"fst(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)) * N + j ∈ «new copy»",
						By(
							stub,
							stubDart,
							newVertices.At(vertex),
							nat_div_mod.DivModMultAdd.At(N, j, p.TermAs[Nat]("fst(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))")),
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("Γ(fst(ℓ(j))).window(snd(ℓ(j)))"), stubPair)))
					p.Show(
						"so its copy is a dart of the new copy",
						By(
							stubDart,
							copied,
							port_map.PortDartMember.At(p.TermAs[Set[Nat]]("Γ(fst(ℓ(j))).window(snd(ℓ(j)))"), stubPair),
							port_map.PortDartAt.At(newCopy, vertex, p.TermAs[Nat]("snd(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))"))))
				}))
			stubWires := a.Have(
				"μ joins the copies of two new stubs where σ joins the copies of the old ones",
				Statement{
					Binders: "∀j l i q:num.",
					Hypotheses: []string{
						"j < N",
						"l < N",
						"i < s(fst(ℓ(j)))",
						"q < s(fst(ℓ(l)))",
						"σ(«copied»(N, j, b(fst(ℓ(j)), i))) = «copied»(N, l, b(fst(ℓ(l)), q))",
					},
					Conclusion: "μ(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))) = " +
						"«copied»(N, l, Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					l := p.FixAs[Nat]("l")
					i := p.FixAs[Nat]("i")
					q := p.FixAs[Nat]("q")
					joined := p.Assume()
					source := p.TermAs[CatalogDart]("«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))")
					mateDart := p.Have(
						"the mate under μ of the first new stub is a dart of the new copy",
						"μ(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))) ∈ port_darts(«new copy»)",
						By(joined, newStubDarts.At(j, i), newMapped, port_map.PortMapOnDef.At(newCopy, μ)))
					targetDart := p.Have(
						"so is the copy of the second new stub",
						"«copied»(N, l, Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q)) ∈ port_darts(«new copy»)",
						By(joined, newStubDarts.At(l, q)))
					sameSocket := p.Have(
						"both carry the reverse of the socket of the first new stub, which is the old one",
						"«new socket»(«new record»(fst(μ(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))))), "+
							"    snd(μ(«copied»(N, j, Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))))) = "+
							"«new socket»(«new record»(fst(«copied»(N, l, Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q)))), "+
							"    snd(«copied»(N, l, Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q))))",
						By(
							joined,
							listed.At(j),
							listed.At(l),
							stubSockets.At(ℓ.Apply(j), i),
							stubSockets.At(ℓ.Apply(l), q),
							oldStubDarts.At(j, i),
							newStubDarts.At(j, i),
							oldRecordAt.At(j, p.TermAs[CatalogDart]("b(fst(ℓ(j)), i)")),
							oldRecordAt.At(l, p.TermAs[CatalogDart]("b(fst(ℓ(l)), q)")),
							newRecordAt.At(j, p.TermAs[CatalogDart]("Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i)")),
							newRecordAt.At(l, p.TermAs[CatalogDart]("Γ(fst(ℓ(l))).stub(snd(ℓ(l)), q)")),
							oldJoined.At(p.TermAs[CatalogDart]("«copied»(N, j, b(fst(ℓ(j)), i))")),
							newJoined.At(source)))
					p.Show(
						"the new sockets are one-to-one",
						By(
							mateDart,
							targetDart,
							sameSocket,
							socketsOneToOne,
							functions.InjectiveOnDef.At(p.TermAs[Set[CatalogDart]]("port_darts(«new copy»)"), newSocket)))
				}))
			J, JDef := a.LetAs[Set[Nat]]("J", "{j:num | j < N ∧ ¬«kept»(fst(ℓ(j)), snd(ℓ(j)))}")
			keptOff := a.Have(
				"a listed window outside J is kept",
				"∀j:num. j < N ∧ j ∉ J ⇒ «kept»(fst(ℓ(j)), snd(ℓ(j)))",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					off := p.Assume()
					p.Show(
						"as J names the others",
						BySets(off, JDef))
				}))
			replacedOn := a.Have(
				"a window of J is replaced",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ J",
					},
					Conclusion: "j < N ∧ " +
						"(∀u:num. u ∈ U(fst(ℓ(j))) ⇒ t(ρ(fst(ℓ(j)), u)) = 0) ∧ " +
						"(∀u:num. u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j))) ⇒ Γ(fst(ℓ(j))).terminal(snd(ℓ(j)), u) = 0) ∧ " +
						"port_patch(Γ(fst(ℓ(j))).window(snd(ℓ(j))), " +
						"    Γ(fst(ℓ(j))).map(snd(ℓ(j))), " +
						"    s(fst(ℓ(j))), " +
						"    Γ(fst(ℓ(j))).stub(snd(ℓ(j)))) ∧ " +
						"port_disk(Γ(fst(ℓ(j))).window(snd(ℓ(j))), " +
						"    Γ(fst(ℓ(j))).map(snd(ℓ(j))), " +
						"    s(fst(ℓ(j))), " +
						"    Γ(fst(ℓ(j))).stub(snd(ℓ(j))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					member := p.Assume()
					p.Show(
						"a tag that is not kept is replaced",
						BySets(
							member,
							JDef,
							listed.At(j),
							replaced.At(p.TermAs[C]("fst(ℓ(j))"), p.TermAs[Nat]("snd(ℓ(j))"))))
				}))
			terminalsKept := a.Have(
				"the terminals of the old copy lie in kept windows",
				"∀i:num. i < n ⇒ rem(fst(e(i)), N) ∉ J",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					smaller := p.Assume()
					v := p.TermAs[Nat]("fst(e(i))")
					terminal := p.Have(
						"terminal i lies at a vertex of a window holding the label i + 1",
						"rem(fst(e(i)), N) < N ∧ "+
							"div(fst(e(i)), N) ∈ U(fst(ℓ(rem(fst(e(i)), N)))) ∧ "+
							"t(ρ(fst(ℓ(rem(fst(e(i)), N))), div(fst(e(i)), N))) = i + 1",
						By(smaller, oldTerminals.At(i), oldVertices.At(v)))
					blank := p.Have(
						"a replaced window holds no terminal",
						"rem(fst(e(i)), N) ∈ J ⇒ t(ρ(fst(ℓ(rem(fst(e(i)), N))), div(fst(e(i)), N))) = 0",
						By(terminal, replacedOn.At(p.TermAs[Nat]("rem(fst(e(i)), N)"))))
					p.Show(
						"so terminal i is not in J",
						ByArith(terminal, blank))
				}))
			substituted := a.Have(
				"replacing the windows of J by their disks leaves a disk patch (CopySubstitution)",
				"port_patch(«new copy», μ, n, e) ∧ port_disk(«new copy», μ, n, e)",
				Derive(func(sub *Argument) {
					keptWindows := sub.Have(
						"a kept window has the same vertices, pairs and stubs",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < N",
								"j ∉ J",
							},
							Conclusion: "Γ(fst(ℓ(j))).window(snd(ℓ(j))) = U(fst(ℓ(j))) ∧ " +
								"Γ(fst(ℓ(j))).map(snd(ℓ(j))) = τ(fst(ℓ(j))) ∧ " +
								"Γ(fst(ℓ(j))).stub(snd(ℓ(j))) = b(fst(ℓ(j)))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							off := p.Assume()
							p.Show(
								"as it is kept",
								By(off, keptOff.At(j)))
						}))
					replacedBelow := sub.Have(
						"J lists windows",
						"∀j:num. j ∈ J ⇒ j < N",
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							member := p.Assume()
							p.Show(
								"as J lists windows",
								By(member, replacedOn.At(j)))
						}))
					newDisks := sub.Have(
						"a replaced new window is a disk",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ J",
							},
							Conclusion: "port_patch(Γ(fst(ℓ(j))).window(snd(ℓ(j))), " +
								"    Γ(fst(ℓ(j))).map(snd(ℓ(j))), " +
								"    s(fst(ℓ(j))), " +
								"    Γ(fst(ℓ(j))).stub(snd(ℓ(j)))) ∧ " +
								"port_disk(Γ(fst(ℓ(j))).window(snd(ℓ(j))), " +
								"    Γ(fst(ℓ(j))).map(snd(ℓ(j))), " +
								"    s(fst(ℓ(j))), " +
								"    Γ(fst(ℓ(j))).stub(snd(ℓ(j))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							member := p.Assume()
							p.Show(
								"as it is replaced",
								By(member, replacedOn.At(j)))
						}))
					oldLifts := sub.Have(
						"a replaced old window lifts zero-sum lists along its stubs",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ J",
							},
							Conclusion: "port_lifts(U(fst(ℓ(j))), " +
								"    τ(fst(ℓ(j))), " +
								"    port_boundary(s(fst(ℓ(j))), b(fst(ℓ(j)))), " +
								"    s(fst(ℓ(j))), " +
								"    b(fst(ℓ(j))))",
						},
						Derive(func(p *Argument) {
							j := p.FixAs[Nat]("j")
							given := p.Assume()
							p.Show(
								"as every old window does",
								By(given, replacedOn.At(j), listedIn.At(j), lifts.At(p.TermAs[C]("fst(ℓ(j))"))))
						}))
					sub.Show(
						"the windows off J are kept, and those of J are disks lifting as the old ones do",
						By(
							keptWindows,
							replacedBelow,
							oldPatch,
							oldIsDisk,
							terminalsKept,
							newMapped,
							oldWiredInside,
							oldLeaves,
							newWiredInside,
							newLeaves,
							stubWires,
							oldLifts,
							newDisks,
							At(
								CopySubstitution,
								N,
								a.TermAs[Fun[Nat, Nat]]("λj:num. s(fst(ℓ(j)))"),
								a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. U(fst(ℓ(j)))"),
								a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
								a.TermAs[Fun2[Nat, CatalogDart, CatalogDart]]("λj:num. τ(fst(ℓ(j)))"),
								a.TermAs[Fun2[Nat, CatalogDart, CatalogDart]]("λj:num. Γ(fst(ℓ(j))).map(snd(ℓ(j)))"),
								a.TermAs[Fun2[Nat, Nat, CatalogDart]]("λj:num. b(fst(ℓ(j)))"),
								a.TermAs[Fun2[Nat, Nat, CatalogDart]]("λj:num. Γ(fst(ℓ(j))).stub(snd(ℓ(j)))"),
								J,
								σ,
								μ,
								n,
								e)))
				}))
			marked := a.Have(
				"e marks the terminals of the new copy",
				"port_marked(«new copy», n, λv:num. «new terminal»(«new record»(v)), e)",
				Simp(Fwd(panel_certificate.PortMarkedDef)),
				Derive(func(sub *Argument) {
					newTerminals := sub.Have(
						"the terminals of the old copy are terminals of the new copy",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < n",
							},
							Conclusion: "fst(e(i)) ∈ «new copy» ∧ " +
								"«new terminal»(«new record»(fst(e(i)))) = i + 1 ∧ " +
								"snd(e(i)) = 0",
						},
						Derive(func(p *Argument) {
							i := p.FixAs[Nat]("i")
							smaller := p.Assume()
							v := p.TermAs[Nat]("fst(e(i))")
							kept := p.Have(
								"terminal i lies at a vertex of a kept window",
								"rem(fst(e(i)), N) < N ∧ div(fst(e(i)), N) ∈ U(fst(ℓ(rem(fst(e(i)), N)))) ∧ rem(fst(e(i)), N) ∉ J",
								By(smaller, oldTerminals.At(i), terminalsKept.At(i), oldVertices.At(v)))
							p.Show(
								"where the new record carries the old label",
								By(
									smaller,
									kept,
									oldTerminals.At(i),
									keptOff.At(p.TermAs[Nat]("rem(fst(e(i)), N)")),
									newVertices.At(v),
									pairs.Fst,
									pairs.Snd))
						}))
					newTerminalsOnly := sub.Have(
						"every terminal label of the new copy is listed",
						"∀v:num. v ∈ «new copy» ∧ «new terminal»(«new record»(v)) ≠ 0 ⇒ ∃i:num. i < n ∧ e(i) = (v, 0)",
						Derive(func(p *Argument) {
							v := p.FixAs[Nat]("v")
							labelled := p.Assume()
							vertex := p.Have(
								"v copies a vertex of a new window",
								"rem(v, N) < N ∧ div(v, N) ∈ Γ(fst(ℓ(rem(v, N)))).window(snd(ℓ(rem(v, N))))",
								By(labelled, newVertices.At(v)))
							blank := p.Have(
								"a replaced window carries no label",
								"rem(v, N) ∈ J ⇒ «new terminal»(«new record»(v)) = 0",
								By(vertex, replacedOn.At(p.TermAs[Nat]("rem(v, N)")), pairs.Fst, pairs.Snd))
							kept := p.Have(
								"so the window of v is kept",
								"rem(v, N) ∉ J",
								By(labelled, blank))
							p.Show(
								"and v is a vertex of the old copy carrying the same label",
								By(
									vertex,
									kept,
									labelled,
									keptOff.At(p.TermAs[Nat]("rem(v, N)")),
									oldVertices.At(v),
									oldLabelled.At(v),
									pairs.Fst,
									pairs.Snd))
						}))
					sub.Show(
						"the terminals of the two copies agree",
						By(newTerminals, newTerminalsOnly))
				}))
			panelled := a.Have(
				"so the new copy is a panel with n terminals",
				"port_panel(«new copy», μ, n, λv:num. «new terminal»(«new record»(v)))",
				Simp(Fwd(panel_certificate.PortPanelDef)),
				Witness(e),
				By(marked, substituted))
			diskNew := a.Have(
				"and, its sockets being one-to-one, a disk of the new knit",
				"knit_disk(n, «new terminal», «new socket», «new copy», «new record», μ)",
				Simp(Fwd(disk_knit.KnitDiskDef)),
				By(socketsOneToOne, panelled))
			a.Take(μ)
			a.Show(
				"so μ makes the new copy a disk of the new knit",
				By(newMapped, mapped[1], diskNew))
		}),
})}
