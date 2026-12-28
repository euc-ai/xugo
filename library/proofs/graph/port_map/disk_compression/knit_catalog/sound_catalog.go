package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogSound — the records of a catalog form a knit. Over a finite knit, each descriptor of a
// finite set lays a window of records out one-to-one on old records (disk_window): a connected
// port map with distinct open stubs whose darts off the stubs are joined along reversed sockets,
// no port of which carries the reverse of a stub socket, and which lifts zero-sum lists along its
// stubs. The catalog Γ gives each descriptor its alternatives (disk_catalog), and an alternative
// either keeps the window of its descriptor with its terminal labels, or both windows are
// terminal-free and the new one is a disk patch on its stubs. Then the new records, a tag with a
// vertex of its window, form a knit. An assembly of new records places each record once, and they
// balance with one root (CatalogAssembly); so it takes whole windows of distinct tags whose
// descriptors hold disjoint old records, which balance with one root (CatalogBackBalance). Listing
// its windows, the new windows copied apart are a disk of the new knit (ListedCatalogDisk); the
// assembly is a copy of that disk, vertex v sent to the copy of its record, which carries the
// record's sockets, so the pairings correspond (SocketMatchTransfer), and the assembly is a disk
// with one-to-one sockets (PortDiskIsomorphic) whose terminals are the preimages of the terminals
// of the copy.
var CatalogSound = catalogSoundThm{family.Add(registry.ProofEntry{
	Name: "CatalogSound",
	Key:  "prop_3a6e42a6aec30d9e",
	Build: family.Sections(Statement{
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
			"∀Γ:(C → disk_alternatives(B)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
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
		},
		Conclusion: "disk_knit(disk_catalog_records(X₀, Γ), n, «new terminal», «new socket»)",
		Abbrev: Abbrev{
			{Name: "kept", Text: "λx:C. λj:num. " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u)))"},
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "back", Text: "λQ:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(fst(fst(r))), Q)"},
		},
	}, catalogSoundSections),
})}

func catalogSoundSections(ctx *Script, headline string) *GoalStackNode {
	// A copy of a disk of a knit is such a disk: when π maps V one-to-one onto a disk U whose
	// vertices carry the records g, joined along reversed one-to-one sockets, and each vertex v of
	// V carries the record of π(v), a port map on V joining reversed sockets is carried by π to the
	// port map of U, so V is a disk whose terminals are the preimages of the terminals of U, and
	// its sockets are one-to-one.
	copyOfDisk := ctx.Lemma(Statement{
		Binders: "∀V U:set(num). " +
			"∀f g:(num → prod(prod(C, num), num)). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀n:num. " +
			"∀t:(prod(prod(C, num), num) → num). " +
			"∀κ:(prod(prod(C, num), num) → num → prod(B, B)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, f, κ)",
			"bijective_on(V, U, π)",
			"∀v:num. v ∈ V ⇒ g(π(v)) = f(v)",
			"port_map_on(U, μ)",
			"sockets_joined(U, μ, g, κ)",
			"knit_disk(n, t, κ, U, g, μ)",
		},
		Conclusion: "knit_disk(n, t, κ, V, f, σ)",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(g(fst(d)), snd(d))"},
		},
	},
		func(
			a *Argument,
			V, U *Expr[Set[Nat]],
			f, g *Arrow[Nat, CatalogRecord],
			σ, μ *Arrow[CatalogDart, CatalogDart],
			π *Arrow[Nat, Nat],
			n *Expr[Nat],
			t *Arrow[CatalogRecord, Nat],
			κ *Arrow2[CatalogRecord, Nat, Prod[B, B]],
			mapV, joinedV, bijection, carries, mapU, joinedU, diskU Fact,
		) {
			joinsV := a.Unfolded(joinedV, disk_knit.SocketsJoinedDef)
			joinsU := a.Unfolded(joinedU, disk_knit.SocketsJoinedDef)
			listing := a.Conjuncts(
				a.Unfolded(bijection, functions.BijectiveOnDef),
				"π is one-to-one on V",
				"and maps V onto U")
			oneToOne, onto := listing[0], listing[1]
			diskParts := a.Conjuncts(
				a.Unfolded(diskU, disk_knit.KnitDiskDef),
				"the sockets of U are one-to-one",
				"and U is a panel")
			socketsU := diskParts[0]
			e, panelU := a.UnpackAs[Fun[Nat, CatalogDart]](
				a.Unfolded(diskParts[1], panel_certificate.PortPanelDef), "e")
			panelParts := a.Conjuncts(
				panelU,
				"e marks the terminals of U",
				"U is a disk patch along e",
				"and a disk")
			patchU, isDiskU := panelParts[1], panelParts[2]
			marks := a.Conjuncts(
				a.Unfolded(panelParts[0], panel_certificate.PortMarkedDef),
				"terminal i of U sits at port 0 of a vertex labelled i + 1",
				"every labelled vertex of U carries a terminal")
			terminalsU, labelledU := marks[0], marks[1]
			socket := a.TermAs[Fun[CatalogDart, Prod[B, B]]]("λd:prod(num, num). κ(g(fst(d)), snd(d))")
			into := a.Have(
				"π maps V into U",
				"image(π, V) ⊆ U",
				BySets(onto))
			lands := a.Have(
				"the image of a vertex of V is a vertex of U",
				"∀v:num. v ∈ V ⇒ π(v) ∈ U",
				BySets(onto))
			darts := a.Have(
				"so π carries the darts of V to darts of U",
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ port_dart_map(π, d) ∈ port_darts(U)",
				BySets(
					into,
					port_map.PortDartMember,
					port_map.PortDartMapDef,
					set_basic.InImage,
					pairs.Fst,
					pairs.Snd))
			// The pairings correspond.
			reversed := a.Have(
				"σ joins the images of two darts along reversed sockets",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "«socket»(port_dart_map(π, σ(d))) = pair_swap(«socket»(port_dart_map(π, d)))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[CatalogDart]("d")
					dart := p.Assume()
					ends := p.Have(
						"d and its mate lie at vertices of V",
						"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
						By(
							dart,
							mapV,
							port_map.PortMapOnDef.At(V, σ),
							port_map.PortDartMember.At(V, d),
							port_map.PortDartMember.At(V, p.TermAs[CatalogDart]("σ(d)"))))
					p.Show(
						"the images carry the records, which σ joins along reversed sockets",
						By(
							dart,
							ends,
							joinsV.At(d),
							carries.At(p.TermAs[Nat]("fst(d)")),
							carries.At(p.TermAs[Nat]("fst(σ(d))")),
							port_map.PortDartMapDef,
							pairs.Fst,
							pairs.Snd))
				}))
			matched := a.Have(
				"μ pairs the images as σ pairs the darts",
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ port_dart_map(π, σ(d)) = μ(port_dart_map(π, d))",
				Derive(func(p *Argument) {
					d := p.FixAs[CatalogDart]("d")
					dart := p.Assume()
					p.Show(
						"both carry the reversed socket, which one dart of U alone carries (SocketMatchTransfer)",
						By(GroupPremises(
							mapU,
							mapV,
							into,
							socketsU,
							joinsU,
							reversed,
							dart,
							port_map.SocketMatchTransfer.At(U, V, μ, σ, π, socket, d))))
				}))
			iso := a.Have(
				"so π is an isomorphism of σ on V onto μ on U",
				"port_isomorphism(V, σ, U, μ, π)",
				Unfold(port_map.PortIsomorphismDef),
				By(bijection, matched))
			// The terminals of V are the preimages of the terminals of U.
			terminalsBack := a.Have(
				"terminal i of U is the image of a vertex of V",
				"∀i:num. i < n ⇒ inverse_on(V, π, fst(e(i))) ∈ V ∧ (π(inverse_on(V, π, fst(e(i)))), 0) = e(i)",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					smaller := p.Assume()
					terminal := p.TermAs[Nat]("fst(e(i))")
					inside := p.Have(
						"the terminal lies at an image, at port 0",
						"fst(e(i)) ∈ image(π, V) ∧ snd(e(i)) = 0",
						BySets(smaller, terminalsU.At(i), onto))
					p.Show(
						"so it is the image of its preimage",
						By(
							Normalized,
							inside,
							functions.InverseOnIn.At(V, π, terminal),
							functions.InverseOnRight.At(V, π, terminal),
							pairs.PairEta.At(p.TermAs[CatalogDart]("e(i)"))))
				}))
			preimage := a.TermAs[Fun[Nat, CatalogDart]]("λi:num. (inverse_on(V, π, fst(e(i))), 0)")
			terminalsRead := a.Have(
				"the same of the preimage at port 0, read off as a dart",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "fst((inverse_on(V, π, fst(e(i))), 0)) ∈ V ∧ " +
						"port_dart_map(π, (inverse_on(V, π, fst(e(i))), 0)) = e(i)",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					smaller := p.Assume()
					p.Show(
						"a pair's components",
						By(smaller, terminalsBack.At(i), port_map.PortDartMapDef, pairs.Fst, pairs.Snd))
				}))
			disk := a.Have(
				"so V, a copy of the disk U, is a disk with these terminals (PortDiskIsomorphic)",
				"port_patch(V, σ, n, λi:num. (inverse_on(V, π, fst(e(i))), 0)) ∧ "+
					"port_disk(V, σ, n, λi:num. (inverse_on(V, π, fst(e(i))), 0))",
				By(
					patchU,
					isDiskU,
					mapV,
					iso,
					terminalsRead,
					At(port_map.PortDiskIsomorphic, U, V, μ, σ, π, n, e, preimage)))
			socketsOneToOne := a.Have(
				"the sockets of V are one-to-one",
				"injective_on(port_darts(V), λd:prod(num, num). κ(f(fst(d)), snd(d)))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(p *Argument) {
					d := p.FixAs[CatalogDart]("d")
					h := p.FixAs[CatalogDart]("h")
					same := p.Assume()
					ends := p.Have(
						"both lie at vertices of V",
						"fst(d) ∈ V ∧ snd(d) < 4 ∧ fst(h) ∈ V ∧ snd(h) < 4",
						By(same, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, h)))
					movedDarts := p.Have(
						"their images are darts of U",
						"(π(fst(d)), snd(d)) ∈ port_darts(U) ∧ (π(fst(h)), snd(h)) ∈ port_darts(U)",
						By(same, darts.At(d), darts.At(h), port_map.PortDartMapDef))
					sameSocket := p.Have(
						"carrying the sockets of d and h, which are one",
						"κ(g(π(fst(d))), snd(d)) = κ(g(π(fst(h))), snd(h))",
						By(
							Normalized,
							ends,
							same,
							carries.At(p.TermAs[Nat]("fst(d)")),
							carries.At(p.TermAs[Nat]("fst(h)"))))
					sameMoved := p.Have(
						"the sockets of U are one-to-one, so the images are one",
						"(π(fst(d)), snd(d)) = (π(fst(h)), snd(h))",
						By(
							movedDarts,
							sameSocket,
							socketsU,
							functions.InjectiveOnDef.At(p.TermAs[Set[CatalogDart]]("port_darts(U)"), socket),
							pairs.Fst,
							pairs.Snd))
					p.Show(
						"and so are d and h",
						By(
							ends,
							sameMoved,
							oneToOne,
							functions.InjectiveOnDef.At(V, π),
							pairs.PairEq,
							pairs.PairEta.At(d),
							pairs.PairEta.At(h)))
				}))
			terminals := a.Have(
				"the preimage of terminal i is a vertex labelled i + 1, at port 0",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "fst((inverse_on(V, π, fst(e(i))), 0)) ∈ V ∧ " +
						"t(f(fst((inverse_on(V, π, fst(e(i))), 0)))) = i + 1 ∧ " +
						"snd((inverse_on(V, π, fst(e(i))), 0)) = 0",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					smaller := p.Assume()
					vertex := p.TermAs[Nat]("inverse_on(V, π, fst(e(i)))")
					readBack := p.Have(
						"its image is the vertex of U holding terminal i",
						"inverse_on(V, π, fst(e(i))) ∈ V ∧ π(inverse_on(V, π, fst(e(i)))) = fst(e(i))",
						By(smaller, terminalsBack.At(i), pairs.Fst))
					labelled := p.Have(
						"which carries the record of the preimage, labelled i + 1",
						"inverse_on(V, π, fst(e(i))) ∈ V ∧ t(f(inverse_on(V, π, fst(e(i))))) = i + 1",
						By(smaller, readBack, carries.At(vertex), terminalsU.At(i)))
					p.Show(
						"at port 0",
						By(labelled, pairs.Fst, pairs.Snd))
				}))
			terminalsOnly := a.Have(
				"every labelled vertex of V is the preimage of a terminal",
				"∀v:num. v ∈ V ∧ t(f(v)) ≠ 0 ⇒ ∃i:num. i < n ∧ (inverse_on(V, π, fst(e(i))), 0) = (v, 0)",
				Derive(func(p *Argument) {
					v := p.FixAs[Nat]("v")
					labelled := p.Assume()
					i, listed := p.ObtainAs[Nat](
						"the image of v carries its label, so it holds terminal i",
						"∃i:num. i < n ∧ e(i) = (π(v), 0)",
						By(labelled, lands.At(v), carries.At(v), labelledU.At(π.Apply(v))))
					p.Take(i)
					p.Show(
						"whose preimage is v",
						By(labelled, listed, oneToOne, functions.InverseOnLeft.At(V, π, v), pairs.Fst))
				}))
			marked := a.Have(
				"the preimages mark the terminals of V",
				"port_marked(V, n, λv:num. t(f(v)), λi:num. (inverse_on(V, π, fst(e(i))), 0))",
				Simp(Fwd(panel_certificate.PortMarkedDef)),
				By(terminals, terminalsOnly))
			panel := a.Have(
				"so V is a panel",
				"port_panel(V, σ, n, λv:num. t(f(v)))",
				Simp(Fwd(panel_certificate.PortPanelDef)),
				Witness(preimage),
				By(marked, disk))
			a.Show(
				"so V has one-to-one sockets and is a disk: a disk of the knit",
				Simp(Fwd(disk_knit.KnitDiskDef)),
				By(socketsOneToOne, panel))
		})

	return ctx.Theorem(headline, func(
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
		knit, finiteR, finiteX, descriptors, catalog, replaced Fact,
	) {
		old := readOldWindows(a, descriptors)
		oldInside := old.inside
		t1 := a.TermAs[Fun[CatalogRecord, Nat]]("«new terminal»")
		κ1 := a.TermAs[Fun2[CatalogRecord, Nat, Prod[B, B]]]("«new socket»")
		laidOut := a.Have(
			"a descriptor's window is a nonempty window laid out on old records",
			"∀x:C. x ∈ X₀ ⇒ U(x) ≠ ∅ ∧ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			Derive(func(p *Argument) {
				x := p.FixAs[C]("x")
				inX := p.Assume()
				p.Show(
					"as a window of records is",
					By(inX, old.laid.At(x), port_map.PortWindowDef))
			}))
		laidOnce := a.Have(
			"laid out one-to-one",
			Statement{
				Binders: "∀x:C.",
				Hypotheses: []string{
					"x ∈ X₀",
				},
				Conclusion: "port_window(U(x), τ(x), s(x), b(x)) ∧ " +
					"injective_on(U(x), ρ(x)) ∧ " +
					"image(ρ(x), U(x)) ⊆ R",
			},
			Derive(func(p *Argument) {
				x := p.FixAs[C]("x")
				inX := p.Assume()
				p.Show(
					"as a window of records is",
					By(inX, old.laid.At(x), port_map.PortWindowDef))
			}))
		// Every assembly of the new records is a disk with one-to-one sockets.
		assemblies := a.Have(
			"every assembly of the new records is a disk of the new knit",
			Statement{
				Binders: "∀V:set(num). " +
					"∀f:(num → prod(prod(C, num), num)). " +
					"∀σ:(prod(num, num) → prod(num, num)).",
				Hypotheses: []string{
					"knit_assembly(disk_catalog_records(X₀, Γ), «new terminal», «new socket», V, f, σ)",
				},
				Conclusion: "knit_disk(n, «new terminal», «new socket», V, f, σ)",
			},
			Derive(func(p *Argument) {
				V := p.FixAs[Set[Nat]]("V")
				f := p.FixAs[Fun[Nat, CatalogRecord]]("f")
				σ := p.FixAs[Fun[CatalogDart, CatalogDart]]("σ")
				assemblyFact := p.Assume()
				assembly := p.Conjuncts(
					p.Unfolded(assemblyFact, disk_knit.KnitAssemblyDef),
					"V is finite",
					"and nonempty",
					"f places records of the windows of the tags",
					"σ is a port map on V",
					"joining reversed sockets",
					"with at most one root")
				finiteV, someV, places, mapV, joinedV :=
					assembly[0], assembly[1], assembly[2], assembly[3], assembly[4]
				S := p.TermAs[Set[CatalogRecord]]("image(f, V)")
				// The assembly takes whole windows of distinct tags with disjoint old records.
				assembled := p.Conjuncts(
					GroupPremises(
						knit,
						finiteR,
						finiteX,
						laidOut,
						oldInside,
						catalog,
						assemblyFact,
						At(CatalogAssembly, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, V, f, σ)),
					"f places each record once",
					"the records it places balance",
					"and have one root")
				placesOnce, balanced, oneRoot := assembled[0], assembled[1], assembled[2]
				backed := p.Conjuncts(
					GroupPremises(
						knit,
						finiteR,
						finiteX,
						laidOnce,
						oldInside,
						catalog,
						places,
						balanced,
						oneRoot,
						At(CatalogBackBalance, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, S)),
					"the old records of its windows are old records",
					"they balance",
					"and have one root",
					"distinct windows of it hold disjoint sets of old records",
					"and it takes whole windows")
				backBalanced, backRoots, disjointRows, wholeWindows := backed[1], backed[2], backed[3], backed[4]
				// List the windows of the assembly.
				windows := p.TermAs[Set[CatalogTag]]("image(fst, image(f, V))")
				windowsFinite := p.Have(
					"the assembly has finitely many windows, and some",
					"finite(image(fst, image(f, V))) ∧ image(fst, image(f, V)) ≠ ∅",
					BySets(
						finiteV,
						someV,
						finite_set.FiniteImage.At(f, V),
						finite_set.FiniteImage.At(p.TermAs[Fun[CatalogRecord, CatalogTag]]("fst"), S)))
				N, ℓ, listing := p.Obtain2As[Nat, Fun[Nat, CatalogTag]](
					"list its N windows one-to-one as ℓ(0), …, ℓ(N − 1)",
					"∃N:num. ∃ℓ:(num → prod(C, num)). "+
						"    0 < N ∧ "+
						"    (∀j:num. j < N ⇒ ℓ(j) ∈ image(fst, image(f, V))) ∧ "+
						"    (∀w:prod(C, num). w ∈ image(fst, image(f, V)) ⇒ ∃j:num. j < N ∧ ℓ(j) = w) ∧ "+
						"    injective_on({j:num | j < N}, ℓ)",
					Derive(func(c *Argument) {
						count := c.TermAs[Nat]("card(image(fst, image(f, V)))")
						positive := c.Have(
							"a finite nonempty set has a positive number of elements",
							"0 < card(image(fst, image(f, V)))",
							ByArith(windowsFinite, cardinality.CardEqZero.At(windows)))
						enumeration, listed := c.ObtainAs[Fun[Nat, CatalogTag]](
							"a finite set is listed one-to-one by the numbers below its size",
							"∃ℓ:(num → prod(C, num)). "+
								"    (∀i:num. i < card(image(fst, image(f, V))) ⇒ ℓ(i) ∈ image(fst, image(f, V))) ∧ "+
								"    (∀x:prod(C, num). "+
								"        x ∈ image(fst, image(f, V)) ⇒ ∃i:num. i < card(image(fst, image(f, V))) ∧ ℓ(i) = x) ∧ "+
								"    injective_on({i:num | i < card(image(fst, image(f, V)))}, ℓ)",
							By(windowsFinite, num_segment.FiniteEnumeration.At(windows)))
						c.Take(count)
						c.Take(enumeration)
						c.Show(
							"take the size and the listing",
							By(positive, listed))
					}))
				list := p.Conjuncts(
					listing,
					"there is a window",
					"ℓ lists windows",
					"every window is listed",
					"once")
				someWindow, lists, listsAll, listsOnce := list[0], list[1], list[2], list[3]
				below := p.TermAs[Set[Nat]]("{j:num | j < N}")
				listedTags := p.Have(
					"the listed windows are tags",
					"∀j:num. j < N ⇒ ℓ(j) ∈ disk_catalog_tags(X₀, Γ)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						smaller := c.Assume()
						c.Show(
							"a window of a record of the assembly is a tag",
							BySets(smaller, lists.At(j), places))
					}))
				listedAll := p.Have(
					"the listing names every window",
					"image(ℓ, {j:num | j < N}) = image(fst, image(f, V))",
					BySets(lists, listsAll))
				apart := p.Have(
					"distinct listed windows hold disjoint sets of old records",
					"∀j l:num. j < N ∧ l < N ∧ j ≠ l ⇒ disjoint(«rows»(fst(ℓ(j))), «rows»(fst(ℓ(l))))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						l := c.FixAs[Nat]("l")
						given := c.Assume()
						distinct := c.Have(
							"they are distinct windows of the assembly",
							"ℓ(j) ∈ image(fst, image(f, V)) ∧ ℓ(l) ∈ image(fst, image(f, V)) ∧ ℓ(j) ≠ ℓ(l)",
							By(given, lists.At(j), lists.At(l), listsOnce, functions.InjectiveOnDef.At(below, ℓ)))
						c.Show(
							"which hold disjoint old records",
							By(distinct, disjointRows.At(c.TermAs[CatalogTag]("ℓ(j)"), c.TermAs[CatalogTag]("ℓ(l)"))))
					}))
				sameRows := p.Have(
					"the old records of the listed windows are those of the assembly",
					"⋃image(λj:num. «rows»(fst(ℓ(j))), {j:num | j < N}) = «back»(image(f, V))",
					Derive(func(c *Argument) {
						rowMembers := c.Have(
							"an old record of the listed windows is one a listed window holds",
							"∀a:A. "+
								"    a ∈ ⋃image(λj:num. «rows»(fst(ℓ(j))), {j:num | j < N}) ⇔ "+
								"    ∃j:num. j < N ∧ a ∈ «rows»(fst(ℓ(j)))",
							BySets())
						backMembers := c.Have(
							"an old record of the assembly is one a window of it holds",
							"∀a:A. a ∈ «back»(image(f, V)) ⇔ ∃w:prod(C, num). w ∈ image(fst, image(f, V)) ∧ a ∈ «rows»(fst(w))",
							BySets())
						members := c.Have(
							"the listed windows are the windows of the assembly",
							"∀a:A. a ∈ ⋃image(λj:num. «rows»(fst(ℓ(j))), {j:num | j < N}) ⇔ a ∈ «back»(image(f, V))",
							Derive(func(d *Argument) {
								x := d.FixAs[A]("a")
								d.Iff()
								d.Forward(
									"a record of a listed window is a record of a window of the assembly",
									func(e *Argument, row Fact) {
										_, at := e.ObtainAs[Nat](
											"it lies in the window ℓ(j)",
											"∃j:num. j < N ∧ a ∈ «rows»(fst(ℓ(j)))",
											By(row, rowMembers.At(x)))
										e.Show(
											"ℓ(j) is a window of the assembly",
											By(at, backMembers.At(x), lists))
									})
								d.Backward(
									"a record of a window of the assembly is a record of a listed window",
									func(e *Argument, held Fact) {
										_, at := e.ObtainAs[CatalogTag](
											"it lies in a window w of the assembly",
											"∃w:prod(C, num). w ∈ image(fst, image(f, V)) ∧ a ∈ «rows»(fst(w))",
											By(held, backMembers.At(x)))
										e.Show(
											"w is listed",
											By(at, rowMembers.At(x), listsAll))
									})
							}))
						c.Show(
							"so the two sets of old records are one",
							By(members, set_basic.Extension))
					}))
				rowsBalance := p.Have(
					"so the old records of the listed windows balance",
					"disk_balanced(⋃image(λj:num. «rows»(fst(ℓ(j))), {j:num | j < N}), κ, λa:A. 1)",
					sameRows.Rw(),
					By(backBalanced))
				rowsFewRoots := p.Have(
					"with one root",
					"card({a:A | a ∈ ⋃image(λj:num. «rows»(fst(ℓ(j))), {j:num | j < N}) ∧ t(a) = 1}) ≤ 1",
					sameRows.Rw(),
					ByArith(backRoots))
				newRowsS := p.Have(
					"the new records of the listed windows are the records of the assembly",
					"{r:prod(prod(C, num), num) | "+
						"    r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(ℓ, {j:num | j < N})} = "+
						"image(f, V)",
					BySets(listedAll, wholeWindows, places))
				newBalanced := p.Have(
					"so they balance",
					"disk_balanced({r:prod(prod(C, num), num) | "+
						"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(ℓ, {j:num | j < N})}, "+
						"    «new socket», "+
						"    λr:prod(prod(C, num), num). 1)",
					newRowsS.Rw(),
					By(balanced))
				// The new windows of the listing, copied apart, are a disk.
				μ, newDisk := p.UnpackAs[Fun[CatalogDart, CatalogDart]](
					GroupPremises(
						knit,
						descriptors,
						catalog,
						replaced,
						someWindow,
						listedTags,
						listsOnce,
						apart,
						rowsBalance,
						rowsFewRoots,
						newBalanced,
						At(ListedCatalogDisk, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, N, ℓ)),
					"μ")
				copied := p.Conjuncts(
					newDisk,
					"μ is a port map on the new copy",
					"joining reversed sockets",
					"which the new knit makes a disk")
				copyMap, copyJoins, copyDisk := copied[0], copied[1], copied[2]
				copySockets := p.Conjuncts(
					p.Unfolded(copyDisk, disk_knit.KnitDiskDef),
					"the sockets of the new copy are one-to-one",
					"and it is a panel")[0]
				// The assembly is a copy of the new copy: v goes to the copy of its record.
				newCopy := p.TermAs[Set[Nat]](
					"{u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}")
				π := p.TermAs[Fun[Nat, Nat]]("λv:num. snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v)))")
				piAt := p.Have(
					"v goes to the copy of its record, which carries the record",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ V"},
						Conclusion: "snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))) ∈ " +
							"{u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))} ∧ " +
							"(ℓ(rem(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N)), " +
							"    div(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N)) = " +
							"f(v)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("v")
						in := c.Assume()
						record := c.Have(
							"f(v) is a record",
							"f(v) ∈ disk_catalog_records(X₀, Γ)",
							BySets(in, places))
						tag := c.TermAs[CatalogTag]("fst(f(v))")
						listedTag := c.Have(
							"its tag is listed",
							"fst(f(v)) ∈ image(ℓ, {j:num | j < N})",
							BySets(in, listedAll))
						index := c.TermAs[Nat]("inverse_on({j:num | j < N}, ℓ, fst(f(v)))")
						indexed := c.Have(
							"at an index below N",
							"inverse_on({j:num | j < N}, ℓ, fst(f(v))) < N ∧ "+
								"ℓ(inverse_on({j:num | j < N}, ℓ, fst(f(v)))) = fst(f(v))",
							By(listedTag, functions.InverseOnIn.At(below, ℓ, tag), functions.InverseOnRight.At(below, ℓ, tag)))
						image := c.TermAs[Nat]("snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v)))")
						decoded := c.Have(
							"the copy leaves the index and the vertex as its remainder and quotient",
							"rem(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N) = "+
								"inverse_on({j:num | j < N}, ℓ, fst(f(v))) ∧ "+
								"div(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N) = snd(f(v))",
							By(indexed, nat_div_mod.DivModUniq.At(image, N, c.TermAs[Nat]("snd(f(v))"), index)))
						c.Show(
							"so it is a copy carrying f(v)",
							BySets(record, indexed, decoded, pairs.PairEta.At(c.TermAs[CatalogRecord]("f(v)"))))
					}))
				newVertices := p.Conjuncts(
					At(CopyWindowDarts, N, p.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))")),
					"a number is a new copy when its remainder names a window holding its quotient",
					"division by N maps the copy of a new window one-to-one onto it",
					"a dart of a new window is copied to a dart of its copy",
					"a dart of the copy of a new window is the copy of a dart of the window")[0]
				recordsOneToOne := p.Have(
					"distinct copies carry distinct records, their ports 0 carrying distinct sockets",
					Statement{
						Binders: "∀u w:num.",
						Hypotheses: []string{
							"u ∈ {u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}",
							"w ∈ {u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}",
							"(ℓ(rem(u, N)), div(u, N)) = (ℓ(rem(w, N)), div(w, N))",
						},
						Conclusion: "u = w",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Nat]("u")
						w := c.FixAs[Nat]("w")
						same := c.Assume()
						zero := c.TermAs[Nat]("0")
						ports := c.Have(
							"their ports 0 are darts of the new copy",
							"(u, 0) ∈ port_darts({u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}) ∧ "+
								"(w, 0) ∈ port_darts({u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))})",
							By(same, port_map.PortDartAt.At(newCopy, u, zero), port_map.PortDartAt.At(newCopy, w, zero)))
						sameSocket := c.Have(
							"their ports 0 carry one socket, the records being one",
							"Γ(fst(ℓ(rem(u, N)))).socket(snd(ℓ(rem(u, N))), div(u, N), 0) = "+
								"Γ(fst(ℓ(rem(w, N)))).socket(snd(ℓ(rem(w, N))), div(w, N), 0)",
							By(
								c.Conjuncts(
									same,
									"u is a new copy",
									"so is w",
									"and they carry one record")[2],
								pairs.PairEq))
						samePort := c.Have(
							"so they are one dart",
							"(u, 0) = (w, 0)",
							By(
								ports,
								sameSocket,
								c.Simplified(
									c.Unfolded(copySockets, functions.InjectiveOnDef).At(
										c.TermAs[CatalogDart]("(u, 0)"), c.TermAs[CatalogDart]("(w, 0)")),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd))))
						c.Show(
							"so they are one",
							By(samePort, pairs.PairEq))
					}))
				piOneToOne := p.Have(
					"distinct vertices go to distinct copies",
					"injective_on(V, λv:num. snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))))",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(c *Argument) {
						v := c.FixAs[Nat]("v")
						w := c.FixAs[Nat]("w")
						same := c.Assume()
						c.Show(
							"their copies carry their records, and f is one-to-one",
							By(same, piAt.At(v), piAt.At(w), placesOnce, functions.InjectiveOnDef.At(V, f)))
					}))
				piOnto := p.Have(
					"every copy is the image of a vertex",
					"image(λv:num. snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), V) = "+
						"{u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}",
					Derive(func(c *Argument) {
						members := c.Have(
							"the images of the vertices are the copies",
							"∀u:num. "+
								"    u ∈ image(λv:num. snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), V) ⇔ "+
								"    u ∈ {u * N + j | j:num, u:num | j < N ∧ u ∈ Γ(fst(ℓ(j))).window(snd(ℓ(j)))}",
							Derive(func(d *Argument) {
								u := d.FixAs[Nat]("u")
								d.Iff()
								d.Forward(
									"the image of a vertex is a copy",
									func(g *Argument, image Fact) {
										v, at := g.ObtainAs[Nat](
											"u is the image of v",
											"∃v:num. u = snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))) ∧ v ∈ V",
											By(image, set_basic.InImage.At(π, V, u)))
										g.Show(
											"which is a copy",
											By(at, piAt.At(v)))
									})
								d.Backward(
									"a copy carries a record the assembly takes, and is the image of its vertex",
									func(g *Argument, isCopy Fact) {
										record := g.TermAs[CatalogRecord]("(ℓ(rem(u, N)), div(u, N))")
										taken := g.Have(
											"the record of u is a record of a listed window, so the assembly takes it",
											"rem(u, N) < N ∧ "+
												"div(u, N) ∈ Γ(fst(ℓ(rem(u, N)))).window(snd(ℓ(rem(u, N)))) ∧ "+
												"(ℓ(rem(u, N)), div(u, N)) ∈ image(f, V)",
											By(
												isCopy,
												newVertices.At(u),
												listedTags.At(g.TermAs[Nat]("rem(u, N)")),
												lists,
												wholeWindows.At(record),
												pairs.Fst,
												pairs.Snd))
										v, source := g.ObtainAs[Nat](
											"at a vertex v",
											"∃v:num. (ℓ(rem(u, N)), div(u, N)) = f(v) ∧ v ∈ V",
											By(taken, set_basic.InImage.At(f, V, record)))
										g.Show(
											"whose image carries the same record, so is u",
											By(
												isCopy,
												source,
												piAt.At(v),
												recordsOneToOne.At(g.TermAs[Nat]("snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v)))"), u),
												set_basic.InImage.At(π, V, u)))
									})
							}))
						c.Show(
							"so the images are the copies",
							By(members, set_basic.Extension))
					}))
				bijection := p.Have(
					"so π maps V one-to-one onto the new copy",
					"bijective_on(V, "+
						"    «copy»(N, λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))), "+
						"    λv:num. snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))))",
					By(piOneToOne, piOnto, functions.BijectiveOnDef))
				carried := p.Have(
					"the copy of a vertex carries its record",
					Statement{
						Binders:    "∀v:num.",
						Hypotheses: []string{"v ∈ V"},
						Conclusion: "(ℓ(rem(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N)), " +
							"    div(snd(f(v)) * N + inverse_on({j:num | j < N}, ℓ, fst(f(v))), N)) = " +
							"f(v)",
					},
					By(piAt))
				p.Show(
					"so the assembly, a copy of a disk of the new knit, is one (copyOfDisk)",
					By(GroupPremises(
						mapV,
						joinedV,
						bijection,
						carried,
						copyMap,
						copyJoins,
						copyDisk,
						At(
							copyOfDisk,
							V,
							newCopy,
							f,
							p.TermAs[Fun[Nat, CatalogRecord]]("λu:num. (ℓ(rem(u, N)), div(u, N))"),
							σ,
							μ,
							π,
							n,
							t1,
							κ1))))
			}))
		a.Show(
			"so every assembly of the new knit is a disk: the knit is sound",
			Simp(Fwd(disk_knit.DiskKnitDef)),
			By(assemblies))
	})
}
