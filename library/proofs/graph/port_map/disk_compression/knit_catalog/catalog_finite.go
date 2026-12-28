package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogRecordsFinite — a catalog of finitely many descriptors whose alternatives have finite
// windows has finitely many tags and finitely many records. The tags are the pairs of a descriptor
// x and the number of one of its Γ(x).count alternatives, and the records the pairs of a tag and a
// vertex of its window: finitely many finite fibres over a finite set, twice.
var CatalogRecordsFinite = catalogRecordsFiniteThm{family.Add(registry.ProofEntry{
	Name: "CatalogRecordsFinite",
	Key:  "prop_cef573a6d4d0708",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). ∀Γ:(C → disk_alternatives(B)).",
		Hypotheses: []string{
			"finite(X₀)",
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
		},
		Conclusion: "finite(disk_catalog_tags(X₀, Γ)) ∧ finite(disk_catalog_records(X₀, Γ))",
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			Γ *Arrow[C, DiskAlternatives[B]],
			finiteX, finiteAlternatives Fact,
		) {
			tags := a.TermAs[Set[CatalogTag]]("disk_catalog_tags(X₀, Γ)")
			tagsListed := a.Have(
				"a tag is a descriptor of X₀ with the number of one of its alternatives",
				"disk_catalog_tags(X₀, Γ) = {(x, i) | x:C, i:num | x ∈ X₀ ∧ i ∈ {j:num | j < Γ(x).count}}",
				BySets(pairs.PairEta, pairs.Fst, pairs.Snd))
			finiteTags := a.Have(
				"finitely many descriptors have finitely many tags",
				"finite(disk_catalog_tags(X₀, Γ))",
				By(
					finiteX,
					tagsListed,
					num_segment.FiniteBelowStrict,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[C, Nat, CatalogTag]]("λx:C. λi:num. (x, i)"),
						X0,
						a.TermAs[Fun[C, Set[Nat]]]("λx:C. {j:num | j < Γ(x).count}"))))
			finiteWindows := a.Have(
				"the window of a tag is finite",
				"∀w:prod(C, num). w ∈ disk_catalog_tags(X₀, Γ) ⇒ finite(Γ(fst(w)).window(snd(w)))",
				Derive(func(p *Argument) {
					p.FixAs[CatalogTag]("w")
					tag := p.Assume()
					p.Show(
						"the window of alternative snd(w) of fst(w)",
						By(tag, finiteAlternatives.At(p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"))))
				}))
			recordsListed := a.Have(
				"a record is a tag with a vertex of its window",
				"disk_catalog_records(X₀, Γ) = "+
					"{(w, u) | w:prod(C, num), u:num | w ∈ disk_catalog_tags(X₀, Γ) ∧ u ∈ Γ(fst(w)).window(snd(w))}",
				BySets(
					pairs.PairEta.Inst(TypeBinder.BindA[CatalogTag](), TypeBinder.BindB[Nat]()),
					pairs.Fst.Inst(TypeBinder.BindA[CatalogTag](), TypeBinder.BindB[Nat]()),
					pairs.Snd.Inst(TypeBinder.BindA[CatalogTag](), TypeBinder.BindB[Nat]())))
			finiteRecords := a.Have(
				"so there are finitely many records",
				"finite(disk_catalog_records(X₀, Γ))",
				By(
					finiteTags,
					finiteWindows,
					recordsListed,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[CatalogTag, Nat, CatalogRecord]]("λw:prod(C, num). λu:num. (w, u)"),
						tags,
						a.TermAs[Fun[CatalogTag, Set[Nat]]]("λw:prod(C, num). Γ(fst(w)).window(snd(w))"))))
			a.Show(
				"both are finite",
				By(finiteTags, finiteRecords))
		}),
})}
