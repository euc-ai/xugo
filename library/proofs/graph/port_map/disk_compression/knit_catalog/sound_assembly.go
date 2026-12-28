package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogAssembly — an assembly of new records places each record once, and the records it places
// balance and have one root. Its sockets balance, so it takes the vertices of a window equally
// (WindowCopies), window w «taken»(w) times; the old records the windows place then balance with
// as many roots (CatalogTagsBalance). A balanced count of the old records with at most one root
// that counts some record has one root and counts each record at most once (KnitCountHasRoot); so
// each window is taken at most once, and each new record.
var CatalogAssembly = catalogAssemblyThm{family.Add(registry.ProofEntry{
	Name: "CatalogAssembly",
	Key:  "prop_d224d0bd679ff029",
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
			"∀V:set(num). " +
			"∀f:(num → prod(prod(C, num), num)). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. x ∈ X₀ ⇒ U(x) ≠ ∅ ∧ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"knit_assembly(disk_catalog_records(X₀, Γ), «new terminal», «new socket», V, f, σ)",
		},
		Conclusion: "injective_on(V, f) ∧ " +
			"disk_balanced(image(f, V), «new socket», λr:prod(prod(C, num), num). 1) ∧ " +
			"card({r:prod(prod(C, num), num) | r ∈ image(f, V) ∧ «new terminal»(r) = 1}) = 1",
		Abbrev: Abbrev{
			{Name: "count", Text: "λr:prod(prod(C, num), num). card({v:num | v ∈ V ∧ f(v) = r})"},
			{Name: "taken", Text: "λw:prod(C, num). «count»((w, εu:num. u ∈ Γ(fst(w)).window(snd(w))))"},
			{Name: "placed", Text: "λa:A. " +
				"    Σ_{w∈disk_catalog_tags(X₀, Γ)} «taken»(w) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"},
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
			V *Expr[Set[Nat]],
			f *Arrow[Nat, CatalogRecord],
			σ *Arrow[CatalogDart, CatalogDart],
			knit, finiteR, finiteX, descriptors, oldInside, catalog, assembly Fact,
		) {
			assemblyParts := a.Conjuncts(
				a.Unfolded(assembly, disk_knit.KnitAssemblyDef),
				"V is finite",
				"and nonempty",
				"f places records of the windows of the tags",
				"σ is a port map on V",
				"joining reversed sockets",
				"with at most one root")
			finiteV, nonempty, onRecords, mapped, fewRoots :=
				assemblyParts[0], assemblyParts[1], assemblyParts[2], assemblyParts[3], assemblyParts[5]
			joined := a.Unfolded(assemblyParts[4], disk_knit.SocketsJoinedDef)
			newInside := readJoined(a, Read(DiskCatalogJoined, catalog))
			alone := readAlone(a, Read(DiskCatalogUnique, catalog))
			socket := a.TermAs[Fun2[CatalogRecord, Nat, Prod[B, B]]]("«new socket»")
			tags := a.TermAs[Set[Prod[C, Nat]]]("disk_catalog_tags(X₀, Γ)")
			records := a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("disk_catalog_records(X₀, Γ)")
			copies := a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]]("«count»")
			placed := a.TermAs[Fun[A, Nat]]("«placed»")
			alternatives := a.Have(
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
			finiteAlternatives := a.Have(
				"so the window of each alternative is finite",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					j := p.FixAs[Nat]("j")
					given := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(given, alternatives.At(x, j), port_map.PortWindowDef, port_map.PortMapFinite))
				}))
			recordsListed := a.Have(
				"the records of the catalog are the records of the windows of its tags",
				"disk_catalog_records(X₀, Γ) = "+
					"{r:prod(prod(C, num), num) | "+
					"    fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
				Cite(DiskCatalogRecordsDef))
			finite := a.Conjuncts(
				GroupPremises(finiteX, finiteAlternatives, At(CatalogRecordsFinite, X0, Γ)),
				"there are finitely many tags",
				"and finitely many records")
			finiteTags := finite[0]
			countsBalanced := a.Have(
				"the assembly takes each new record «count»(r) times, and so counted the new records balance",
				"disk_balanced(disk_catalog_records(X₀, Γ), «new socket», «count»)",
				Derive(func(sub *Argument) {
					realized := sub.Have(
						"σ is a port map on V joining each dart to one carrying the reversed socket",
						"∃μ:(prod(num, num) → prod(num, num)). "+
							"    port_map_on(V, μ) ∧ "+
							"    (∀d:prod(num, num). "+
							"        d ∈ port_darts(V) ⇒ "+
							"        «new socket»(f(fst(μ(d))), snd(μ(d))) = pair_swap(«new socket»(f(fst(d)), snd(d))))",
						Witness(σ),
						By(mapped, joined))
					dartsBalanced := sub.Have(
						"σ pairs the darts carrying a socket with those carrying its reverse",
						"∀k:prod(B, B). "+
							"    card({d:prod(num, num) | "+
							"            d ∈ port_darts(V) ∧ «new socket»(f(fst(d)), snd(d)) = pair_swap(k)}) = "+
							"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «new socket»(f(fst(d)), snd(d)) = k})",
						By(
							finiteV,
							pairs.PairSwapSwap,
							realized,
							At(
								disk_knit.SocketPortMap,
								V,
								sub.TermAs[Fun[CatalogDart, Prod[B, B]]]("λd:prod(num, num). «new socket»(f(fst(d)), snd(d))"),
								sub.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). pair_swap(k)"))))
					byRecords := sub.Have(
						"grouped by records, the darts carrying a socket are the copies of the ports carrying it",
						"∀k:prod(B, B). "+
							"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «new socket»(f(fst(d)), snd(d)) = k}) = "+
							"    Σ_{r∈disk_catalog_records(X₀, Γ)} «count»(r) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
						Derive(func(p *Argument) {
							p.FixAs[Prod[B, B]]("k")
							p.Show(
								"count the darts record by record",
								By(
									finiteV,
									onRecords,
									At(
										disk_knit.RecordDartCount,
										V,
										records,
										f,
										copies,
										p.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Nat, Bool]](
											"λr:prod(prod(C, num), num). λp:num. «new socket»(r, p) = k"))))
						}))
					sub.Show(
						"the darts carrying a socket balance against those carrying its reverse, record by record",
						Simp(Fwd(disk_knit.DiskBalancedDef)),
						Derive(func(p *Argument) {
							k := p.FixAs[Prod[B, B]]("k")
							p.Show(
								"as the darts do",
								By(dartsBalanced.At(k), byRecords.At(k), byRecords.At(p.TermAs[Prod[B, B]]("pair_swap(k)"))))
						}))
				}))
			windowCount := a.Have(
				"the assembly takes whole windows: it takes a record as often as its window",
				"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ⇒ «count»(r) = «taken»(fst(r))",
				Derive(func(sub *Argument) {
					countsOnTags := sub.Have(
						"so do the copies of the records of the windows of the tags",
						"disk_balanced({r:prod(prod(C, num), num) | "+
							"        fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}, "+
							"    «new socket», "+
							"    «count»)",
						recordsListed.RwRev(),
						By(countsBalanced))
					tagWindows := sub.Have(
						"the window of a tag is a connected port map with distinct open stubs",
						Statement{
							Binders:    "∀w:prod(C, num).",
							Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)"},
							Conclusion: "port_window(Γ(fst(w)).window(snd(w)), " +
								"    Γ(fst(w)).map(snd(w)), " +
								"    s(fst(w)), " +
								"    Γ(fst(w)).stub(snd(w))) ∧ " +
								"graph_connected(Γ(fst(w)).window(snd(w)), port_simple(Γ(fst(w)).map(snd(w))))",
						},
						Derive(func(p *Argument) {
							p.FixAs[CatalogTag]("w")
							tag := p.Assume()
							p.Show(
								"as the window of alternative snd(w) of fst(w) is",
								By(tag, At(Read(DiskCatalogWindows, catalog), p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"))))
						}))
					windowConstant := sub.Have(
						"the assembly takes the vertices of one window equally often",
						Statement{
							Binders: "∀w:prod(C, num). ∀u v:num.",
							Hypotheses: []string{
								"w ∈ disk_catalog_tags(X₀, Γ)",
								"u ∈ Γ(fst(w)).window(snd(w))",
								"v ∈ Γ(fst(w)).window(snd(w))",
							},
							Conclusion: "«count»((w, u)) = «count»((w, v))",
						},
						Derive(func(p *Argument) {
							w := p.FixAs[Prod[C, Nat]]("w")
							u := p.FixAs[Nat]("u")
							v := p.FixAs[Nat]("v")
							placedIn := p.Assume()
							p.Show(
								"balanced copies of whole windows are constant on a window",
								By(
									tagWindows,
									newInside,
									alone,
									countsOnTags,
									placedIn,
									At(
										WindowCopies,
										tags,
										p.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). Γ(fst(w)).window(snd(w))"),
										p.TermAs[Fun2[CatalogTag, CatalogDart, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).map(snd(w))"),
										p.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). s(fst(w))"),
										p.TermAs[Fun2[CatalogTag, Nat, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).stub(snd(w))"),
										socket,
										copies,
										w,
										u,
										v)))
						}))
					sub.Show(
						"its vertex and the chosen vertex of its window are taken equally often",
						Derive(func(p *Argument) {
							r := p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
							inRecords := p.Assume()
							placedAt := p.Have(
								"the window of r is a tag holding the vertex of r",
								"fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))",
								BySets(inRecords))
							chosen := p.Have(
								"the window of r is not empty, so its chosen vertex is one of its vertices",
								"(εu:num. u ∈ Γ(fst(fst(r))).window(snd(fst(r)))) ∈ Γ(fst(fst(r))).window(snd(fst(r)))",
								BySets(
									At(Read(DiskCatalogWindows, catalog), p.TermAs[C]("fst(fst(r))"), p.TermAs[Nat]("snd(fst(r))")),
									placedAt))
							p.Show(
								"the vertex of r and the chosen vertex are taken equally often",
								By(
									windowConstant.At(
										p.TermAs[Prod[C, Nat]]("fst(r)"),
										p.TermAs[Nat]("snd(r)"),
										p.TermAs[Nat]("εu:num. u ∈ Γ(fst(fst(r))).window(snd(fst(r)))")),
									placedAt,
									chosen,
									pairs.PairEta.At(r)))
						}))
				}))
			windowsBalanced := a.Have(
				"taking each window as often as the assembly does, the new records balance",
				"disk_balanced(disk_catalog_records(X₀, Γ), "+
					"    «new socket», "+
					"    λr:prod(prod(C, num), num). «taken»(fst(r)))",
				Simp(Fwd(disk_knit.DiskBalancedDef)),
				Derive(func(p *Argument) {
					k := p.FixAs[Prod[B, B]]("k")
					reversedTerms := p.Have(
						"record by record, at the reversed socket",
						Statement{
							Binders: "∀r:prod(prod(C, num), num).",
							Hypotheses: []string{
								"r ∈ disk_catalog_records(X₀, Γ)",
							},
							Conclusion: "«count»(r) * card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)}) = " +
								"«taken»(fst(r)) * card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)})",
						},
						By(windowCount))
					terms := p.Have(
						"and at the socket",
						Statement{
							Binders: "∀r:prod(prod(C, num), num).",
							Hypotheses: []string{
								"r ∈ disk_catalog_records(X₀, Γ)",
							},
							Conclusion: "«count»(r) * card({p:num | p < 4 ∧ «new socket»(r, p) = k}) = " +
								"«taken»(fst(r)) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
						},
						By(windowCount))
					p.Show(
						"the sums are those of the copies",
						By(
							p.Unfolded(countsBalanced, disk_knit.DiskBalancedDef).At(k),
							reversedTerms,
							terms,
							nat_sum.Congruence.At(
								records,
								p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
									"λr:prod(prod(C, num), num). "+
										"    «count»(r) * card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)})"),
								p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
									"λr:prod(prod(C, num), num). "+
										"    «taken»(fst(r)) * card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)})")),
							nat_sum.Congruence.At(
								records,
								p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
									"λr:prod(prod(C, num), num). «count»(r) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})"),
								p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
									"λr:prod(prod(C, num), num). «taken»(fst(r)) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})"))))
				}))
			oldTagWindows := a.Have(
				"a tag carries the old layout of its descriptor",
				Statement{
					Binders:    "∀w:prod(C, num).",
					Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)"},
					Conclusion: "port_window(U(fst(w)), τ(fst(w)), s(fst(w)), b(fst(w))) ∧ " +
						"image(ρ(fst(w)), U(fst(w))) ⊆ R",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					tag := p.Assume()
					p.Show(
						"as its descriptor does",
						By(tag, descriptors.At(p.TermAs[C]("fst(w)"))))
				}))
			placedBalance := a.Have(
				"taking each window as often as the assembly does, the old records "+
					"the windows place balance, with as many roots as the assembly",
				"disk_balanced(R, κ, «placed») ∧ "+
					"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «placed»(a) = card({v:num | v ∈ V ∧ «new terminal»(f(v)) = 1})",
				Derive(func(sub *Argument) {
					layouts := sub.Have(
						"a descriptor's window is a window laid out on old records",
						"∀x:C. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
						By(descriptors))
					balance := sub.Conjuncts(
						GroupPremises(
							finiteR,
							finiteX,
							layouts,
							oldInside,
							alternatives,
							Read(DiskCatalogJoined, catalog),
							Read(DiskCatalogStubs, catalog),
							Read(DiskCatalogRoots, catalog),
							At(CatalogTagsBalance, R, κ, t, X0, U, τ, s, b, ρ, Γ, sub.TermAs[Fun[CatalogTag, Nat]]("«taken»"))),
						"taking each window as often as the assembly does, the new "+
							"records balance exactly when the old records the windows place do",
						"and the new records the windows place have as many roots as the old records")
					balances, rootsMoved := balance[0], balance[1]
					oldBalanced := sub.Have(
						"so the old records, counted as often as the windows place them, balance",
						"disk_balanced(R, κ, «placed»)",
						By(balances, windowsBalanced))
					rootsCounted := sub.Have(
						"the roots of the assembly are the copies of the new roots",
						"card({v:num | v ∈ V ∧ «new terminal»(f(v)) = 1}) = "+
							"Σ_{r∈{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}} «taken»(fst(r))",
						Derive(func(p *Argument) {
							rootTerms := p.Have(
								"a root is taken as often as its window",
								Statement{
									Binders: "∀r:prod(prod(C, num), num).",
									Hypotheses: []string{
										"r ∈ {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}",
									},
									Conclusion: "«count»(r) = «taken»(fst(r))",
								},
								Derive(func(q *Argument) {
									q.FixAs[Prod[Prod[C, Nat], Nat]]("r")
									root := q.Assume()
									q.Show(
										"a root is a record",
										BySets(windowCount, root))
								}))
							p.Show(
								"count the roots record by record",
								By(
									finiteV,
									onRecords,
									rootTerms,
									At(
										disk_knit.RecordVertexCount,
										V,
										records,
										f,
										copies,
										p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Bool]]("λr:prod(prod(C, num), num). «new terminal»(r) = 1")),
									nat_sum.Congruence.At(
										p.TermAs[Set[Prod[Prod[C, Nat], Nat]]](
											"{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}"),
										copies,
										p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]]("λr:prod(prod(C, num), num). «taken»(fst(r))"))))
						}))
					sub.Show(
						"the new roots, counted with the windows, are the old ones (CatalogTagsBalance)",
						By(oldBalanced, rootsCounted, rootsMoved))
				}))
			placedParts := a.Conjuncts(
				placedBalance,
				"the old records the windows place balance",
				"with as many roots as the assembly")
			oldBalanced, rootsPlaced := placedParts[0], placedParts[1]
			placedBelow := a.Have(
				"a window places each of its old records at least as often as the assembly takes it",
				Statement{
					Binders: "∀w:prod(C, num). ∀a:A.",
					Hypotheses: []string{
						"w ∈ disk_catalog_tags(X₀, Γ)",
						"a ∈ image(ρ(fst(w)), U(fst(w)))",
					},
					Conclusion: "«taken»(w) ≤ «placed»(a)",
				},
				Derive(func(p *Argument) {
					w := p.FixAs[Prod[C, Nat]]("w")
					p.FixAs[A]("a")
					given := p.Assume()
					finiteWindow := p.Have(
						"the old window of w is finite",
						"finite(U(fst(w)))",
						By(oldTagWindows.At(w), given, port_map.PortWindowDef, port_map.PortMapFinite))
					fibre := p.TermAs[Set[Nat]]("{u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a}")
					held := p.Have(
						"some vertex of the old window of w carries a",
						"{u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a} ≠ ∅",
						BySets(given))
					once := p.Have(
						"so the window holds a at least once",
						"1 ≤ card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})",
						ByArith(
							finiteWindow,
							held,
							finite_set.FiniteRestrict.At(
								p.TermAs[Set[Nat]]("U(fst(w))"),
								p.TermAs[Fun[Nat, Bool]]("λu:num. ρ(fst(w), u) = a")),
							cardinality.CardEqZero.At(fibre)))
					p.Show(
						"the term of w is part of the sum",
						ByArith(
							once,
							given,
							finiteTags,
							nat_sum.TermLeSum.At(
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λy:prod(C, num). «taken»(y) * card({u:num | u ∈ U(fst(y)) ∧ ρ(fst(y), u) = a})"),
								tags,
								w)))
				}))
			someCopy := a.Have(
				"the windows the assembly takes place some old record",
				"∃a:A. a ∈ R ∧ 1 ≤ «placed»(a)",
				Derive(func(p *Argument) {
					_, inV := p.ObtainAs[Nat](
						"V has a vertex v",
						"∃v:num. v ∈ V",
						BySets(nonempty))
					record := p.Have(
						"its record lies in a window of a tag",
						"fst(f(v)) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(f(v)) ∈ Γ(fst(fst(f(v)))).window(snd(fst(f(v))))",
						BySets(onRecords, inV))
					fibre := p.TermAs[Set[Nat]]("{x:num | x ∈ V ∧ f(x) = f(v)}")
					taken := p.Have(
						"the record of v is taken",
						"{x:num | x ∈ V ∧ f(x) = f(v)} ≠ ∅",
						BySets(inV))
					once := p.Have(
						"so at least once",
						"1 ≤ «count»(f(v))",
						ByArith(
							finiteV,
							taken,
							finite_set.FiniteRestrict.At(V, p.TermAs[Fun[Nat, Bool]]("λx:num. f(x) = f(v)")),
							cardinality.CardEqZero.At(fibre)))
					descriptor := p.Have(
						"the descriptor of that window is in X₀",
						"fst(fst(f(v))) ∈ X₀",
						BySets(record))
					_, inU := p.ObtainAs[Nat](
						"its old window has a vertex u",
						"∃u:num. u ∈ U(fst(fst(f(v))))",
						BySets(descriptors.At(p.TermAs[C]("fst(fst(f(v)))")), descriptor))
					p.Take(p.TermAs[A]("ρ(fst(fst(f(v))), u)"))
					laid := p.Have(
						"the record at u is held by the window and is an old record",
						"ρ(fst(fst(f(v))), u) ∈ image(ρ(fst(fst(f(v)))), U(fst(fst(f(v))))) ∧ ρ(fst(fst(f(v))), u) ∈ R",
						BySets(oldTagWindows.At(p.TermAs[Prod[C, Nat]]("fst(f(v))")), record, inU))
					p.Show(
						"the window places it as often as the assembly takes the window, at least once",
						ByArith(
							laid,
							record,
							placedBelow.At(p.TermAs[Prod[C, Nat]]("fst(f(v))"), p.TermAs[A]("ρ(fst(fst(f(v))), u)")),
							windowCount.At(p.TermAs[Prod[Prod[C, Nat], Nat]]("f(v)")),
							once,
							record,
							pairs.PairEta.At(p.TermAs[Prod[Prod[C, Nat], Nat]]("f(v)"))))
				}))
			fewPlaced := a.Have(
				"so the old records the windows place have at most one root",
				"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «placed»(a) ≤ 1",
				ByArith(rootsPlaced, fewRoots))
			rootedParts := a.Conjuncts(
				GroupPremises(
					knit,
					finiteR,
					oldBalanced,
					fewPlaced,
					someCopy,
					At(disk_knit.KnitCountHasRoot, R, n, t, κ, placed)),
				"so they have one root",
				"and the old knit takes no old record twice")
			oneRoot, placedAtMostOnce := rootedParts[0], rootedParts[1]
			oneToOne := a.Have(
				"so the assembly places distinct records at distinct vertices",
				"injective_on(V, f)",
				Derive(func(sub *Argument) {
					takenOnce := sub.Have(
						"so the assembly takes each window at most once",
						"∀w:prod(C, num). w ∈ disk_catalog_tags(X₀, Γ) ⇒ «taken»(w) ≤ 1",
						Derive(func(p *Argument) {
							w := p.FixAs[Prod[C, Nat]]("w")
							inTags := p.Assume()
							descriptor := p.Have(
								"its descriptor is in X₀",
								"fst(w) ∈ X₀",
								BySets(inTags))
							_, inU := p.ObtainAs[Nat](
								"its old window has a vertex u",
								"∃u:num. u ∈ U(fst(w))",
								BySets(descriptors.At(p.TermAs[C]("fst(w)")), descriptor))
							laid := p.Have(
								"the record at u is held by the window and is an old record",
								"ρ(fst(w), u) ∈ image(ρ(fst(w)), U(fst(w))) ∧ ρ(fst(w), u) ∈ R",
								BySets(oldTagWindows.At(w), inTags, inU))
							p.Show(
								"the window is taken no more often than its record at u is placed",
								ByArith(
									laid,
									inTags,
									placedBelow.At(w, p.TermAs[A]("ρ(fst(w), u)")),
									placedAtMostOnce.At(p.TermAs[A]("ρ(fst(w), u)"))))
						}))
					recordOnce := sub.Have(
						"and each new record at most once",
						"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ⇒ «count»(r) ≤ 1",
						Derive(func(p *Argument) {
							r := p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
							inRecords := p.Assume()
							tagged := p.Have(
								"its window is a tag",
								"fst(r) ∈ disk_catalog_tags(X₀, Γ)",
								BySets(inRecords))
							p.Show(
								"as its window",
								ByArith(windowCount.At(r), inRecords, takenOnce.At(p.TermAs[Prod[C, Nat]]("fst(r)")), tagged))
						}))
					sub.Show(
						"each new record is placed at most once, at one vertex",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(p *Argument) {
							p.FixAs[Nat]("x")
							p.FixAs[Nat]("y")
							given := p.Assume()
							record := p.Have(
								"the record of x is a new record",
								"f(x) ∈ disk_catalog_records(X₀, Γ)",
								BySets(onRecords, given))
							fibre := p.TermAs[Set[Nat]]("{z:num | z ∈ V ∧ f(z) = f(x)}")
							_, single := p.ObtainAs[Nat](
								"the vertices carrying it are at most one vertex e",
								"∃e:num. {z:num | z ∈ V ∧ f(z) = f(x)} ⊆ {e}",
								By(
									finiteV,
									recordOnce.At(p.TermAs[Prod[Prod[C, Nat], Nat]]("f(x)")),
									record,
									finite_set.FiniteRestrict.At(V, p.TermAs[Fun[Nat, Bool]]("λz:num. f(z) = f(x)")),
									cardinality.AtMostOneIffInSingleton.At(fibre)))
							p.Show(
								"x and y both carry it, so both are e",
								BySets(single, given))
						}))
				}))
			listing := a.Have(
				"so it lists the records it places one-to-one",
				"bijective_on(V, image(f, V), f)",
				By(oneToOne, functions.BijectiveOnDef))
			joinedOnce := a.Have(
				"and σ joins them",
				"∃μ:(prod(num, num) → prod(num, num)). port_map_on(V, μ) ∧ sockets_joined(V, μ, f, «new socket»)",
				Witness(σ),
				By(mapped, assemblyParts[4]))
			balanced := a.Have(
				"the records it places, each once, balance (ListedPortMap)",
				"disk_balanced(image(f, V), «new socket», λr:prod(prod(C, num), num). 1)",
				By(
					finiteV,
					listing,
					joinedOnce,
					At(disk_knit.ListedPortMap, V, f, socket, a.TermAs[Set[CatalogRecord]]("image(f, V)"))))
			rooted := a.Have(
				"and have the one root of the assembly",
				"card({r:prod(prod(C, num), num) | r ∈ image(f, V) ∧ «new terminal»(r) = 1}) = 1",
				ByArith(
					finiteV,
					listing,
					rootsPlaced,
					oneRoot,
					At(
						disk_knit.ListedCount,
						V,
						f,
						a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("image(f, V)"),
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Bool]]("λr:prod(prod(C, num), num). «new terminal»(r) = 1"))))
			a.Show(
				"the assembly places each record once, and its records balance with one root",
				By(oneToOne, balanced, rooted))
		}),
})}
