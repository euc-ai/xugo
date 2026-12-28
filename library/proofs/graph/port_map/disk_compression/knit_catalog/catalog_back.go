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
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogBackBalance — a balanced set S of new records with one root takes whole windows of distinct
// tags whose descriptors hold disjoint sets of old records, and the old records it covers balance and
// have one root. S balances, so it takes the vertices of a window it meets equally (WindowCopies): it
// takes whole windows. Taking each window of S once, the old records the windows place balance and
// have one root as S does (CatalogTagsBalance), so the old knit places each of them at most once
// (KnitNodup): distinct windows of S hold disjoint sets of records, which they place by the indicator
// of the records they hold, and those balance and have one root as S does (CatalogPlacementBalance).
var CatalogBackBalance = catalogBackBalanceThm{family.Add(registry.ProofEntry{
	Name: "CatalogBackBalance",
	Key:  "prop_a0fd041ecc40f291",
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
			"∀S:set(prod(prod(C, num), num)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"S ⊆ disk_catalog_records(X₀, Γ)",
			"disk_balanced(S, «new socket», λr:prod(prod(C, num), num). 1)",
			"card({r:prod(prod(C, num), num) | r ∈ S ∧ «new terminal»(r) = 1}) = 1",
		},
		Conclusion: "«back»(S) ⊆ R ∧ " +
			"disk_balanced(«back»(S), κ, λa:A. 1) ∧ " +
			"card({a:A | a ∈ «back»(S) ∧ t(a) = 1}) = 1 ∧ " +
			"(∀w₁ w₂:prod(C, num). " +
			"    w₁ ∈ image(fst, S) ∧ w₂ ∈ image(fst, S) ∧ w₁ ≠ w₂ ⇒ " +
			"    disjoint(image(ρ(fst(w₁)), U(fst(w₁))), image(ρ(fst(w₂)), U(fst(w₂))))) ∧ " +
			"(∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S) ⇒ r ∈ S)",
		Abbrev: Abbrev{
			{Name: "placed", Text: "λa:A. " +
				"    Σ_{w∈disk_catalog_tags(X₀, Γ)} COND(w ∈ image(fst, S), 1, 0) * " +
				"    card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"},
			{Name: "back", Text: "λQ:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). image(ρ(fst(fst(r))), U(fst(fst(r)))), Q)"},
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
			S *Expr[Set[CatalogRecord]],
			knit, finiteR, finiteX, descriptors, oldInside, catalog, inRecords, balancedS, oneRootS Fact,
		) {
			newInside := readJoined(a, Read(DiskCatalogJoined, catalog))
			alone := readAlone(a, Read(DiskCatalogUnique, catalog))
			tags := a.TermAs[Set[CatalogTag]]("disk_catalog_tags(X₀, Γ)")
			records := a.TermAs[Set[CatalogRecord]]("disk_catalog_records(X₀, Γ)")
			windows := a.TermAs[Set[CatalogTag]]("image(fst, S)")
			socket := a.TermAs[Fun2[CatalogRecord, Nat, Prod[B, B]]]("«new socket»")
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
			finite := a.Conjuncts(
				GroupPremises(finiteX, finiteAlternatives, At(CatalogRecordsFinite, X0, Γ)),
				"there are finitely many tags",
				"and finitely many records")
			finiteTags, finiteRecords := finite[0], finite[1]
			recordsListed := a.Have(
				"the records of the catalog are the records of the windows of its tags",
				"disk_catalog_records(X₀, Γ) = "+
					"{r:prod(prod(C, num), num) | "+
					"    fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
				Cite(DiskCatalogRecordsDef))
			// S takes whole windows.
			balancedRecords := a.Have(
				"S balances, so the records balance at the indicator of S (DiskBalancedIndicator)",
				"disk_balanced(disk_catalog_records(X₀, Γ), "+
					"    «new socket», "+
					"    λq:prod(prod(C, num), num). COND(q ∈ S, 1, 0))",
				By(balancedS, inRecords, disk_knit.DiskBalancedIndicator.At(records, S, socket)))
			balancedTagRecords := a.Have(
				"so do the records of the windows of the tags",
				"disk_balanced({r:prod(prod(C, num), num) | "+
					"        fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}, "+
					"    «new socket», "+
					"    λq:prod(prod(C, num), num). COND(q ∈ S, 1, 0))",
				recordsListed.RwRev(),
				By(balancedRecords))
			tagWindows := a.Have(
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
			whole := a.Have(
				"S takes every record of a window it meets",
				"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S) ⇒ r ∈ S",
				Derive(func(p *Argument) {
					p.FixAs[CatalogRecord]("r")
					given := p.Assume()
					_, met := p.ObtainAs[CatalogRecord](
						"S takes a record q of the window of r",
						"∃q:prod(prod(C, num), num). q ∈ S ∧ fst(q) = fst(r)",
						BySets(given))
					placed := p.Have(
						"the window of r is a tag, holding the vertices of q and of r",
						"fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ "+
							"snd(q) ∈ Γ(fst(fst(r))).window(snd(fst(r))) ∧ "+
							"snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))",
						BySets(inRecords, met, given))
					same := p.Have(
						"S takes the vertices of one window equally often (WindowCopies)",
						"COND((fst(r), snd(q)) ∈ S, 1, 0) = COND((fst(r), snd(r)) ∈ S, 1, 0)",
						By(
							tagWindows,
							newInside,
							alone,
							balancedTagRecords,
							placed,
							At(
								WindowCopies,
								tags,
								p.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). Γ(fst(w)).window(snd(w))"),
								p.TermAs[Fun2[CatalogTag, CatalogDart, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).map(snd(w))"),
								p.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). s(fst(w))"),
								p.TermAs[Fun2[CatalogTag, Nat, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).stub(snd(w))"),
								socket,
								p.TermAs[Fun[CatalogRecord, Nat]]("λq:prod(prod(C, num), num). COND(q ∈ S, 1, 0)"),
								p.TermAs[CatalogTag]("fst(r)"),
								p.TermAs[Nat]("snd(q)"),
								p.TermAs[Nat]("snd(r)"))))
					p.Show(
						"S takes q, so it takes r",
						ByArith(same, met, pairs.PairEta))
				}))
			windowOfRecord := a.Have(
				"a record is in S exactly when its window is a window of S",
				Statement{
					Binders: "∀r:prod(prod(C, num), num).",
					Hypotheses: []string{
						"r ∈ disk_catalog_records(X₀, Γ)",
					},
					Conclusion: "COND(fst(r) ∈ image(fst, S), 1, 0) = COND(r ∈ S, 1, 0)",
				},
				Derive(func(p *Argument) {
					r := p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					inRecords := p.Assume()
					p.Show(
						"S takes whole windows",
						By(
							whole.At(r),
							inRecords,
							set_image.FunInImage.At(
								p.TermAs[Fun[Prod[Prod[C, Nat], Nat], Prod[C, Nat]]]("λq:prod(prod(C, num), num). fst(q)"),
								S,
								r)))
				}))
			// The old records the windows of S place.
			placedOnce := a.Have(
				"a descriptor's layout places each of its records at one vertex",
				"∀x:C. ∀a:A. x ∈ X₀ ⇒ card({u:num | u ∈ U(x) ∧ ρ(x, u) = a}) = COND(a ∈ image(ρ(x), U(x)), 1, 0)",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					p.FixAs[A]("a")
					inX := p.Assume()
					p.Cases(p.TermAs[Bool]("a ∈ image(ρ(x), U(x))"))
					p.When(
						"a is a record of x",
						func(e *Argument, hit Fact) {
							v, at := e.ObtainAs[Nat](
								"a sits at a vertex v of x",
								"∃v:num. v ∈ U(x) ∧ ρ(x, v) = a",
								BySets(hit))
							oneToOne := e.Have(
								"the layout of x is one-to-one",
								"injective_on(U(x), ρ(x))",
								By(descriptors.At(x), inX))
							single := e.Have(
								"so v is the one vertex placing a",
								"{u:num | u ∈ U(x) ∧ ρ(x, u) = a} = {v}",
								BySets(oneToOne, at, functions.InjectiveOnDef))
							e.Show(
								"a is placed once",
								ByArith(single, hit, cardinality.CardSing.At(v)))
						})
					p.Otherwise(
						"a is not a record of x",
						func(e *Argument, miss Fact) {
							none := e.Have(
								"no vertex places a",
								"{u:num | u ∈ U(x) ∧ ρ(x, u) = a} = ∅",
								BySets(miss))
							e.Show(
								"a is not placed",
								ByArith(miss, none, cardinality.CardClauses))
						})
				}))
			copiesCount := a.Have(
				"the windows of S place an old record as often as they hold it",
				"∀a:A. "+
					"    Σ_{w∈disk_catalog_tags(X₀, Γ)} COND(w ∈ image(fst, S), 1, 0) * "+
					"    card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a}) = "+
					"    card({w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))})",
				Derive(func(p *Argument) {
					p.FixAs[A]("a")
					termwise := p.Have(
						"tag by tag",
						Statement{
							Binders: "∀w:prod(C, num).",
							Hypotheses: []string{
								"w ∈ disk_catalog_tags(X₀, Γ)",
							},
							Conclusion: "COND(w ∈ image(fst, S), 1, 0) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a}) = " +
								"COND(w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w))), 1, 0)",
						},
						Derive(func(q *Argument) {
							q.FixAs[Prod[C, Nat]]("w")
							inTags := q.Assume()
							descriptor := q.Have(
								"the descriptor of a tag is in X₀",
								"fst(w) ∈ X₀",
								BySets(inTags))
							q.Show(
								"its layout places a once if it holds it",
								ByArith(placedOnce.At(q.TermAs[C]("fst(w)"), q.TermAs[A]("a")), descriptor))
						}))
					counted := p.Have(
						"so the sum counts the tags holding a",
						"Σ_{w∈disk_catalog_tags(X₀, Γ)} COND(w ∈ image(fst, S), 1, 0) * "+
							"card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a}) = "+
							"card({w:prod(C, num) | "+
							"        w ∈ disk_catalog_tags(X₀, Γ) ∧ (w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w))))})",
						By(
							finiteTags,
							termwise,
							nat_sum.Congruence.At(
								tags,
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λw:prod(C, num). "+
										"    COND(w ∈ image(fst, S), 1, 0) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"),
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λw:prod(C, num). COND(w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w))), 1, 0)")),
							nat_sum.CountByIndicator.At(
								tags,
								p.TermAs[Fun[Prod[C, Nat], Bool]](
									"λw:prod(C, num). w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))"))))
					same := p.Have(
						"the windows of S are tags",
						"{w:prod(C, num) | "+
							"    w ∈ disk_catalog_tags(X₀, Γ) ∧ (w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w))))} = "+
							"{w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))}",
						BySets(inRecords))
					p.Show(
						"counted among the windows of S",
						By(same, counted))
				}))
			// The catalog balance at the windows of S.
			oldTagWindows := a.Have(
				"a tag lays out the old records of its descriptor",
				"∀w:prod(C, num). w ∈ disk_catalog_tags(X₀, Γ) ⇒ image(ρ(fst(w)), U(fst(w))) ⊆ R",
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					tag := p.Assume()
					p.Show(
						"as its descriptor does",
						By(tag, descriptors.At(p.TermAs[C]("fst(w)"))))
				}))
			layouts := a.Have(
				"a descriptor's window is a window laid out on old records",
				"∀x:C. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
				By(descriptors))
			balance := a.Conjuncts(
				GroupPremises(
					finiteR,
					finiteX,
					layouts,
					oldInside,
					alternatives,
					Read(DiskCatalogJoined, catalog),
					Read(DiskCatalogStubs, catalog),
					Read(DiskCatalogRoots, catalog),
					At(
						CatalogTagsBalance,
						R,
						κ,
						t,
						X0,
						U,
						τ,
						s,
						b,
						ρ,
						Γ,
						a.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). COND(w ∈ image(fst, S), 1, 0)"))),
				"taking the windows of S once each, the new records "+
					"balance exactly when the old records they place do",
				"and they have as many roots")
			balances, sameRoots := balance[0], balance[1]
			balancedSums := a.Unfolded(balancedRecords, disk_knit.DiskBalancedDef)
			windowSums := a.Have(
				"summed with the windows of S, the records sum as with S",
				"∀k:prod(B, B). "+
					"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ image(fst, S), 1, 0) * "+
					"    card({p:num | p < 4 ∧ «new socket»(r, p) = k}) = "+
					"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(r ∈ S, 1, 0) * "+
					"    card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					p.Show(
						"record by record",
						By(
							windowOfRecord,
							nat_sum.Congruence.At(
								records,
								p.TermAs[Fun[CatalogRecord, Nat]](
									"λr:prod(prod(C, num), num). "+
										"    COND(fst(r) ∈ image(fst, S), 1, 0) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})"),
								p.TermAs[Fun[CatalogRecord, Nat]](
									"λr:prod(prod(C, num), num). COND(r ∈ S, 1, 0) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})"))))
				}))
			newBalanced := a.Have(
				"so the windows of S balance in the new sockets",
				"disk_balanced(disk_catalog_records(X₀, Γ), "+
					"    «new socket», "+
					"    λr:prod(prod(C, num), num). COND(fst(r) ∈ image(fst, S), 1, 0))",
				Simp(Fwd(disk_knit.DiskBalancedDef)),
				Derive(func(p *Argument) {
					k := p.FixAs[Prod[B, B]]("k")
					p.Show(
						"as S does",
						By(windowSums.At(k), windowSums.At(p.TermAs[Prod[B, B]]("pair_swap(k)")), balancedSums.At(k)))
				}))
			oldBalanced := a.Have(
				"so the old records they place balance in the old sockets",
				"disk_balanced(R, κ, «placed»)",
				By(balances, newBalanced))
			rootRecords := a.Have(
				"the roots of the windows of S are counted among the roots of S",
				"Σ_{r∈{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}} COND(fst(r) ∈ image(fst, S), 1, 0) = "+
					"card({x:prod(prod(C, num), num) | "+
					"        x ∈ "+
					"        {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1} ∧ "+
					"        x ∈ S})",
				By(
					finiteRecords,
					windowOfRecord,
					finite_set.FiniteRestrict.At(
						records,
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Bool]]("λr:prod(prod(C, num), num). «new terminal»(r) = 1")),
					nat_sum.Congruence.At(
						a.TermAs[Set[Prod[Prod[C, Nat], Nat]]](
							"{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}"),
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]](
							"λr:prod(prod(C, num), num). COND(fst(r) ∈ image(fst, S), 1, 0)"),
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Nat]]("λr:prod(prod(C, num), num). COND(r ∈ S, 1, 0)")),
					nat_sum.CountByIndicator.At(
						a.TermAs[Set[Prod[Prod[C, Nat], Nat]]](
							"{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}"),
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Bool]]("λr:prod(prod(C, num), num). r ∈ S"))))
			rootSet := a.Have(
				"those are the roots of S",
				"{x:prod(prod(C, num), num) | "+
					"    x ∈ {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1} ∧ "+
					"    x ∈ S} = "+
					"{r:prod(prod(C, num), num) | r ∈ S ∧ «new terminal»(r) = 1}",
				BySets(inRecords))
			oldRoots := a.Have(
				"so the old records they place have one root",
				"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «placed»(a) = 1",
				By(rootSet, oneRootS, rootRecords, sameRoots))
			placedOnceOld := a.Have(
				"the old knit places each old record at most once under the windows of S",
				"∀a:A. a ∈ R ⇒ «placed»(a) ≤ 1",
				Derive(func(p *Argument) {
					oldRecord := p.FixAs[A]("a")
					inR := p.Assume()
					p.Show(
						"a balanced multiplicity with one root takes no record twice",
						By(
							knit,
							finiteR,
							oldBalanced,
							oldRoots,
							inR,
							At(disk_knit.KnitNodup, R, n, t, κ, p.TermAs[Fun[A, Nat]]("«placed»"), oldRecord)))
				}))
			atMostOne := a.Have(
				"so at most one window of S holds an old record",
				"∀a:A. a ∈ R ⇒ card({w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))}) ≤ 1",
				By(copiesCount, placedOnceOld))
			finiteWindowsOfS := a.Have(
				"S, and so its windows, are finitely many",
				"finite(image(fst, S))",
				By(
					finiteRecords,
					inRecords,
					finite_set.FiniteSubset.At(S, records),
					finite_set.FiniteImage.At(
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Prod[C, Nat]]]("λr:prod(prod(C, num), num). fst(r)"),
						S)))
			sharedOne := a.Have(
				"two windows of S holding one old record are one window",
				Statement{
					Binders: "∀v₁ v₂:prod(C, num). ∀a:A.",
					Hypotheses: []string{
						"v₁ ∈ image(fst, S)",
						"v₂ ∈ image(fst, S)",
						"a ∈ image(ρ(fst(v₁)), U(fst(v₁)))",
						"a ∈ image(ρ(fst(v₂)), U(fst(v₂)))",
					},
					Conclusion: "v₁ = v₂",
				},
				Derive(func(p *Argument) {
					v1 := p.FixAs[Prod[C, Nat]]("v₁")
					p.FixAs[Prod[C, Nat]]("v₂")
					oldRecord := p.FixAs[A]("a")
					given := p.Assume()
					inR := p.Have(
						"the record is an old record",
						"a ∈ R",
						BySets(oldTagWindows.At(v1), inRecords, given))
					holding := p.TermAs[Set[Prod[C, Nat]]](
						"{w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))}")
					_, only := p.ObtainAs[Prod[C, Nat]](
						"the windows of S holding it are one window e",
						"∃e:prod(C, num). {w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))} ⊆ {e}",
						By(
							finiteWindowsOfS,
							atMostOne.At(oldRecord),
							inR,
							finite_set.FiniteRestrict.At(
								windows,
								p.TermAs[Fun[Prod[C, Nat], Bool]]("λw:prod(C, num). a ∈ image(ρ(fst(w)), U(fst(w)))")),
							cardinality.AtMostOneIffInSingleton.At(holding)))
					p.Show(
						"both are e",
						BySets(only, given))
				}))
			disjointWindows := a.Have(
				"distinct windows of S hold disjoint sets of old records",
				Statement{
					Binders: "∀w₁ w₂:prod(C, num).",
					Hypotheses: []string{
						"w₁ ∈ image(fst, S)",
						"w₂ ∈ image(fst, S)",
						"w₁ ≠ w₂",
					},
					Conclusion: "disjoint(image(ρ(fst(w₁)), U(fst(w₁))), image(ρ(fst(w₂)), U(fst(w₂))))",
				},
				Derive(func(p *Argument) {
					p.FixAs[Prod[C, Nat]]("w₁")
					p.FixAs[Prod[C, Nat]]("w₂")
					given := p.Assume()
					p.Show(
						"a record both held would make them one",
						Simp(Fwd(set_algebra.InDisjoint)),
						By(sharedOne, given))
				}))
			// The old records of the windows of S.
			backIndicator := a.Have(
				"the windows of S place an old record once if it is theirs, and never otherwise",
				"∀a:A. a ∈ R ⇒ «placed»(a) = COND(a ∈ «back»(S), 1, 0)",
				Derive(func(p *Argument) {
					oldRecord := p.FixAs[A]("a")
					inR := p.Assume()
					holding := p.TermAs[Set[Prod[C, Nat]]](
						"{w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))}")
					empty := p.Have(
						"no window of S holds it exactly when it is not theirs",
						"{w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))} = ∅ ⇔ a ∉ «back»(S)",
						BySets())
					zero := p.Have(
						"so they hold it zero times exactly then",
						"card({w:prod(C, num) | w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))}) = 0 ⇔ a ∉ «back»(S)",
						By(
							finiteWindowsOfS,
							empty,
							finite_set.FiniteRestrict.At(
								windows,
								p.TermAs[Fun[Prod[C, Nat], Bool]]("λw:prod(C, num). a ∈ image(ρ(fst(w)), U(fst(w)))")),
							cardinality.CardEqZero.At(holding)))
					p.Cases(p.TermAs[Bool]("a ∈ «back»(S)"))
					p.When(
						"a is an old record of S's windows",
						func(e *Argument, held Fact) {
							e.Show(
								"one window holds it",
								ByArith(copiesCount.At(oldRecord), atMostOne.At(oldRecord), zero, held, inR))
						})
					p.Otherwise(
						"a is not",
						func(e *Argument, missed Fact) {
							e.Show(
								"no window holds it",
								ByArith(copiesCount.At(oldRecord), zero, missed))
						})
				}))
			backInR := a.Have(
				"they are old records",
				"«back»(S) ⊆ R",
				BySets(oldTagWindows, inRecords))
			wholeS := a.Have(
				"S is the records of its windows",
				"{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S)} = S",
				BySets(whole, inRecords))
			placed := a.Conjuncts(
				GroupPremises(
					finiteR,
					finiteX,
					layouts,
					oldInside,
					alternatives,
					Read(DiskCatalogJoined, catalog),
					Read(DiskCatalogStubs, catalog),
					Read(DiskCatalogRoots, catalog),
					backInR,
					backIndicator,
					At(CatalogPlacementBalance, R, κ, t, X0, U, τ, s, b, ρ, Γ, windows, a.TermAs[Set[A]]("«back»(S)"))),
				"the records of the windows of S balance exactly when the old records of the windows do",
				"and have as many roots")
			placedBalance, placedRoots := placed[0], placed[1]
			windowsBalanced := a.Have(
				"the records of the windows of S, being S, balance",
				"disk_balanced( "+
					"    {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S)}, "+
					"    «new socket», "+
					"    λr:prod(prod(C, num), num). 1)",
				wholeS.Rw(),
				By(balancedS))
			windowsRooted := a.Have(
				"and have the one root of S",
				"card({r:prod(prod(C, num), num) | "+
					"        r ∈ "+
					"        {r:prod(prod(C, num), num) | "+
					"            r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S)} ∧ "+
					"        «new terminal»(r) = 1}) = "+
					"1",
				wholeS.Rw(),
				By(oneRootS))
			backBalanced := a.Have(
				"so the old records of S's windows balance",
				"disk_balanced(«back»(S), κ, λa:A. 1)",
				By(placedBalance, windowsBalanced))
			backRoots := a.Have(
				"and have one root",
				"card({a:A | a ∈ «back»(S) ∧ t(a) = 1}) = 1",
				By(placedRoots, windowsRooted))
			a.Show(
				"S takes whole windows of distinct, disjoint descriptors, whose old records balance with one root",
				By(backInR, backBalanced, backRoots, disjointWindows, whole))
		}),
})}

// CatalogBack — a configuration of the new knit is made of whole windows of distinct tags whose
// descriptors hold disjoint sets of old records, and the old records it covers form a
// configuration of the old knit. A new configuration balances with one root, so it takes whole
// windows of distinct tags with disjoint descriptors, whose old records balance with one root
// (CatalogBackBalance); they show what S shows, the alternatives carrying the terminals and bits
// of their descriptors.
var CatalogBack = catalogBackThm{family.Add(registry.ProofEntry{
	Name: "CatalogBack",
	Key:  "prop_e6c054c086a637fa",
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
			"∀y:(num → num). " +
			"∀S:set(prod(prod(C, num), num)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"S ∈ " +
				"disk_configurations(disk_catalog_records(X₀, Γ), n, «new terminal», «new bit», «new socket», y)",
		},
		Conclusion: "«back»(S) ∈ disk_configurations(R, n, t, β, κ, y) ∧ " +
			"(∀w₁ w₂:prod(C, num). " +
			"    w₁ ∈ image(fst, S) ∧ w₂ ∈ image(fst, S) ∧ w₁ ≠ w₂ ⇒ " +
			"    disjoint(image(ρ(fst(w₁)), U(fst(w₁))), image(ρ(fst(w₂)), U(fst(w₂))))) ∧ " +
			"(∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(fst, S) ⇒ r ∈ S)",
		Abbrev: Abbrev{
			{Name: "back", Text: "λQ:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). image(ρ(fst(fst(r))), U(fst(fst(r)))), Q)"},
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
			y *Arrow[Nat, Nat],
			S *Expr[Set[CatalogRecord]],
			knit, finiteR, finiteX, descriptors, oldInside, catalog, configured Fact,
		) {
			observed := readObserved(a, Read(DiskCatalogTerminals, catalog))
			config := a.Conjuncts(
				a.Unfolded(configured, disk_knit.DiskConfigurationsDef),
				"S takes new records",
				"its sockets balance",
				"it has one root",
				"and it shows the input bits")
			inRecords, balancedS, oneRootS, showsS := config[0], config[1], config[2], config[3]
			core := a.Conjuncts(
				GroupPremises(
					knit,
					finiteR,
					finiteX,
					descriptors,
					oldInside,
					catalog,
					inRecords,
					balancedS,
					oneRootS,
					At(CatalogBackBalance, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, S)),
				"the old records of S's windows are old records",
				"they balance",
				"and have one root",
				"distinct windows of S hold disjoint sets of old records",
				"and S takes whole windows")
			backInR, backBalanced, backRoots, disjointWindows, whole :=
				core[0], core[1], core[2], core[3], core[4]
			backMembers := a.Have(
				"an old record of S's windows is one a window of S holds",
				"∀a:A. a ∈ «back»(S) ⇔ (∃w:prod(C, num). w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w))))",
				BySets())
			backShows := a.Have(
				"and shows the input bits",
				"∀a:A. ∀z:num. a ∈ «back»(S) ∧ z < n ∧ t(a) = z + 1 ⇒ β(a) = y(z)",
				Derive(func(p *Argument) {
					oldRecord := p.FixAs[A]("a")
					z := p.FixAs[Nat]("z")
					given := p.Assume()
					w, held := p.ObtainAs[Prod[C, Nat]](
						"a window w of S holds a",
						"∃w:prod(C, num). w ∈ image(fst, S) ∧ a ∈ image(ρ(fst(w)), U(fst(w)))",
						By(backMembers.At(oldRecord), given))
					inTags := p.Have(
						"w is a tag",
						"w ∈ disk_catalog_tags(X₀, Γ)",
						BySets(inRecords, held))
					_, placed := p.ObtainAs[Nat](
						"its old layout places a at a vertex u",
						"∃u:num. u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a",
						BySets(held))
					labelled := p.Have(
						"a carries a terminal label",
						"t(a) ≠ 0",
						ByArith(given))
					oldSeen := p.Have(
						"so the old window of w shows (t(a), β(a))",
						"(t(a), β(a)) ∈ {(t(ρ(fst(w), u)), β(ρ(fst(w), u))) | u:num | u ∈ U(fst(w)) ∧ t(ρ(fst(w), u)) ≠ 0}",
						BySets(labelled, placed))
					newSeen := p.Have(
						"and so does the new window of w",
						"(t(a), β(a)) ∈ "+
							"{(«new terminal»((w, u)), «new bit»((w, u))) | "+
							"    u:num | "+
							"    u ∈ Γ(fst(w)).window(snd(w)) ∧ «new terminal»((w, u)) ≠ 0}",
						By(observed.At(w), inTags, oldSeen))
					_, shown := p.ObtainAs[Nat](
						"at a vertex v",
						"∃v:num. "+
							"    v ∈ Γ(fst(w)).window(snd(w)) ∧ "+
							"    «new terminal»((w, v)) ≠ 0 ∧ "+
							"    (t(a), β(a)) = («new terminal»((w, v)), «new bit»((w, v)))",
						BySets(newSeen))
					same := p.Have(
						"v carries the label and the bit of a",
						"«new terminal»((w, v)) = t(a) ∧ «new bit»((w, v)) = β(a)",
						By(
							shown,
							pairs.PairEq.At(
								p.TermAs[Nat]("t(a)"),
								p.TermAs[Nat]("β(a)"),
								p.TermAs[Nat]("«new terminal»((w, v))"),
								p.TermAs[Nat]("«new bit»((w, v))"))))
					record := p.Have(
						"(w, v) is a record",
						"(w, v) ∈ disk_catalog_records(X₀, Γ)",
						BySets(inRecords, held, shown, pairs.Fst, pairs.Snd))
					takenRecord := p.Have(
						"which S takes, w being one of its windows",
						"(w, v) ∈ S",
						By(whole.At(p.TermAs[Prod[Prod[C, Nat], Nat]]("(w, v)")), record, held, pairs.Fst))
					p.Show(
						"S shows the input bit there",
						By(showsS.At(p.TermAs[Prod[Prod[C, Nat], Nat]]("(w, v)"), z), takenRecord, given, same))
				}))
			backOld := a.Have(
				"the old records of S's windows are an old configuration",
				"«back»(S) ∈ disk_configurations(R, n, t, β, κ, y)",
				BySets(backShows, backBalanced, backRoots, backInR))
			a.Show(
				"S is whole windows of distinct, disjoint descriptors over an old configuration",
				By(backOld, disjointWindows, whole))
		}),
})}
