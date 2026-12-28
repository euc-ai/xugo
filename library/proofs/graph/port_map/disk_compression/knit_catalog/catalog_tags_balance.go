package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogTagsBalance — the balance of a catalog, read at its tags: taking the window of each tag w
// c(w) times, the new records balance exactly when the old records balance, each counted as often
// as the windows of the descriptors of the tags place it, and the two have as many roots. It is
// CatalogBalance at the tags, each tag laid out twice: on the old records by the layout of its
// descriptor, and as the window of its alternative.
var CatalogTagsBalance = catalogTagsBalanceThm{family.Add(registry.ProofEntry{
	Name: "CatalogTagsBalance",
	Key:  "prop_d0dcd349f215fb55",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀t:(A → num). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀c:(prod(C, num) → num).",
		Hypotheses: []string{
			"finite(R)",
			"finite(X₀)",
			"∀x:C. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j))",
			"∀x:C. ∀j:num. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ " +
				"    j < Γ(x).count ∧ " +
				"    d ∈ port_darts(Γ(x).window(j)) ∧ " +
				"    d ∉ port_boundary(s(x), Γ(x).stub(j)) ⇒ " +
				"    Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = " +
				"    pair_swap(Γ(x).socket(j, fst(d), snd(d)))",
			"∀x:C. ∀j i:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ∧ i < s(x) ⇒ " +
				"    Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) = " +
				"    κ(ρ(x, fst(b(x, i))), snd(b(x, i)))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    card({u:num | u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) = 1}) = " +
				"    card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) = 1})",
		},
		Conclusion: "(disk_balanced(disk_catalog_records(X₀, Γ), " +
			"        «new socket», " +
			"        λr:prod(prod(C, num), num). c(fst(r))) ⇔ " +
			"    disk_balanced(R, κ, «placed»)) ∧ " +
			"Σ_{r∈{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}} c(fst(r)) = " +
			"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «placed»(a)",
		Abbrev: Abbrev{
			{Name: "placed", Text: "λa:A. " +
				"    Σ_{w∈disk_catalog_tags(X₀, Γ)} c(w) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			t *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, CatalogDart, CatalogDart],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, CatalogDart],
			ρ *Arrow2[C, Nat, A],
			Γ *Arrow[C, DiskAlternatives[B]],
			c *Arrow[CatalogTag, Nat],
			finiteR, finiteX, layouts, oldInside, windows, joined, stubs, roots Fact,
		) {
			tags := a.TermAs[Set[CatalogTag]]("disk_catalog_tags(X₀, Γ)")
			tagWindows := a.Have(
				"the window of a tag is a port map with distinct open stubs",
				Statement{
					Binders:    "∀w:prod(C, num).",
					Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)"},
					Conclusion: "port_window(Γ(fst(w)).window(snd(w)), " +
						"    Γ(fst(w)).map(snd(w)), " +
						"    s(fst(w)), " +
						"    Γ(fst(w)).stub(snd(w)))",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					tag := p.Assume()
					p.Show(
						"the window of alternative snd(w) of fst(w)",
						By(tag, windows.At(p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"))))
				}))
			finiteWindows := a.Have(
				"the window of each alternative is finite",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					j := p.FixAs[Nat]("j")
					given := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(given, windows.At(x, j), port_map.PortWindowDef, port_map.PortMapFinite))
				}))
			finiteTags := a.Conjuncts(
				GroupPremises(finiteX, finiteWindows, At(CatalogRecordsFinite, X0, Γ)),
				"there are finitely many tags",
				"and finitely many records")[0]
			tagJoined := a.Have(
				"the records of a tag's window are joined along its port map off its stubs",
				Statement{
					Binders: "∀w:prod(C, num). ∀d:prod(num, num).",
					Hypotheses: []string{
						"w ∈ disk_catalog_tags(X₀, Γ)",
						"d ∈ port_darts(Γ(fst(w)).window(snd(w)))",
						"d ∉ port_boundary(s(fst(w)), Γ(fst(w)).stub(snd(w)))",
					},
					Conclusion: "«new socket»((w, fst(Γ(fst(w)).map(snd(w), d))), snd(Γ(fst(w)).map(snd(w), d))) = " +
						"pair_swap(«new socket»((w, fst(d)), snd(d)))",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					d := p.FixAs[CatalogDart]("d")
					given := p.Assume()
					p.Show(
						"as alternative snd(w) of fst(w) is joined",
						By(given, joined.At(p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"), d), pairs.Fst, pairs.Snd))
				}))
			tagStubs := a.Have(
				"the stubs of a tag carry the sockets of its descriptor's stubs",
				Statement{
					Binders:    "∀w:prod(C, num). ∀i:num.",
					Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)", "i < s(fst(w))"},
					Conclusion: "«new socket»((w, fst(Γ(fst(w)).stub(snd(w), i))), snd(Γ(fst(w)).stub(snd(w), i))) = " +
						"κ(ρ(fst(w), fst(b(fst(w), i))), snd(b(fst(w), i)))",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					i := p.FixAs[Nat]("i")
					given := p.Assume()
					p.Show(
						"as alternative snd(w) of fst(w) does",
						By(given, stubs.At(p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"), i), pairs.Fst, pairs.Snd))
				}))
			tagRoots := a.Have(
				"a tag has as many roots as its descriptor",
				Statement{
					Binders:    "∀w:prod(C, num).",
					Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)"},
					Conclusion: "card({u:num | u ∈ Γ(fst(w)).window(snd(w)) ∧ «new terminal»((w, u)) = 1}) = " +
						"card({u:num | u ∈ U(fst(w)) ∧ t(ρ(fst(w), u)) = 1})",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					given := p.Assume()
					p.Show(
						"as alternative snd(w) of fst(w) has",
						By(given, roots.At(p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)")), pairs.Fst, pairs.Snd))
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
						"its descriptor is laid out",
						By(tag, layouts.At(p.TermAs[C]("fst(w)"))))
				}))
			oldTagInside := a.Have(
				"and its old layout pairs the darts off the stubs with reversed old sockets",
				Statement{
					Binders: "∀w:prod(C, num). ∀d:prod(num, num).",
					Hypotheses: []string{
						"w ∈ disk_catalog_tags(X₀, Γ)",
						"d ∈ port_darts(U(fst(w)))",
						"d ∉ port_boundary(s(fst(w)), b(fst(w)))",
					},
					Conclusion: "κ(ρ(fst(w), fst(τ(fst(w), d))), snd(τ(fst(w), d))) = " +
						"pair_swap(κ(ρ(fst(w), fst(d)), snd(d)))",
				},
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					d := p.FixAs[CatalogDart]("d")
					given := p.Assume()
					p.Show(
						"as the descriptor's layout does",
						By(given, oldInside.At(p.TermAs[C]("fst(w)"), d)))
				}))
			recordsListed := a.Have(
				"the records of the catalog are the records of the windows of its tags",
				"disk_catalog_records(X₀, Γ) = "+
					"{r:prod(prod(C, num), num) | "+
					"    fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
				Cite(DiskCatalogRecordsDef))
			a.Show(
				"so the tags are windows laid out twice, and their "+
					"balance is that of such windows (CatalogBalance)",
				recordsListed.Rw(),
				By(GroupPremises(
					finiteR,
					finiteTags,
					oldTagWindows,
					oldTagInside,
					tagWindows,
					tagJoined,
					tagStubs,
					tagRoots,
					At(
						CatalogBalance,
						R,
						κ,
						t,
						tags,
						a.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). U(fst(w))"),
						a.TermAs[Fun2[CatalogTag, CatalogDart, CatalogDart]]("λw:prod(C, num). τ(fst(w))"),
						a.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). s(fst(w))"),
						a.TermAs[Fun2[CatalogTag, Nat, CatalogDart]]("λw:prod(C, num). b(fst(w))"),
						a.TermAs[Fun2[CatalogTag, Nat, A]]("λw:prod(C, num). ρ(fst(w))"),
						a.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). Γ(fst(w)).window(snd(w))"),
						a.TermAs[Fun2[CatalogTag, CatalogDart, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).map(snd(w))"),
						a.TermAs[Fun2[CatalogTag, Nat, CatalogDart]]("λw:prod(C, num). Γ(fst(w)).stub(snd(w))"),
						a.TermAs[Fun2[CatalogRecord, Nat, Prod[B, B]]]("«new socket»"),
						a.TermAs[Fun[CatalogRecord, Nat]]("«new terminal»"),
						c))))
		}),
})}
