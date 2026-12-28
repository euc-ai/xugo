package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// NewFullRecordsFinite — the full records of a catalog are finitely many: when the descriptors
// are finitely many, every window of an alternative is finite and every table of a new record has
// finitely many states, the pairs of a new record and a state of its table vanishing at its
// self-reversed ports form a finite set. The tags and the new records of the catalog are finitely
// many (CatalogRecordsFinite), and the full records lie among the pairs of a new record and a
// vanishing state of its table, a dependent product of finite sets.
var NewFullRecordsFinite = newFullRecordsFiniteThm{family.Add(registry.ProofEntry{
	Name: "NewFullRecordsFinite",
	Key:  "prop_7eb88f77e07e8d00",
	Reading: "X₀ are the descriptors and Γ(x) the alternatives of x, the new records the " +
		"vertices of their windows, with sockets «new socket» and tables «new table». " +
		"«states»(f) are the words that are 0 from port 4 on at which the table f does not " +
		"vanish, «vanishing»(r) those of them that are 0 at the self-reversed ports of the " +
		"new record r, and «new full» the pairs of a new record and such a state of its table.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). ∀Γ:(C → disk_alternatives(num)).",
		Hypotheses: []string{
			"finite(X₀)",
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
			"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ⇒ finite(«states»(«new table»(r)))",
		},
		Conclusion: "finite(«new full»)",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "vanishing", Text: "λr:prod(prod(C, num), num). " +
				"    {y:num → num | " +
				"        y ∈ «states»(«new table»(r)) ∧ " +
				"        (∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0)}"},
			{Name: "new full", Text: "{q:prod(prod(prod(C, num), num), num → num) | " +
				"    fst(q) ∈ disk_catalog_records(X₀, Γ) ∧ snd(q) ∈ «vanishing»(fst(q))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			Γ Term,
			finiteX, windows, states Fact,
		) {
			records := a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("disk_catalog_records(X₀, Γ)")
			full := a.TermAs[Set[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]]("«new full»")
			statePairs := a.TermAs[Set[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]](
				"{(r, y) | " +
					"    r:prod(prod(C, num), num), " +
					"    y:(num → num) | " +
					"    r ∈ disk_catalog_records(X₀, Γ) ∧ y ∈ «vanishing»(r)}")
			finiteCatalog := a.Conjuncts(
				GroupPremises(finiteX, windows, At(knit_catalog.CatalogRecordsFinite, X0, Γ)),
				"the tags of the catalog are finitely many",
				"and so are its new records")
			finiteRecords := finiteCatalog[1]
			finiteVanishing := a.Have(
				"the vanishing states of a record's table are finitely many, being states",
				"∀r:prod(prod(C, num), num). r ∈ disk_catalog_records(X₀, Γ) ⇒ finite(«vanishing»(r))",
				Derive(func(p *Argument) {
					r := p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					record := p.Assume()
					p.Show(
						"a finite set restricted by a condition is finite",
						By(
							record,
							states.At(r),
							finite_set.FiniteRestrict.At(
								p.TermAs[Set[Fun[Nat, Nat]]]("«states»(«new table»(r))"),
								p.TermAs[Fun[Fun[Nat, Nat], Bool]](
									"λy:(num → num). ∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0"))))
				}))
			paired := a.Have(
				"a full record is the pair of a record and a vanishing state of its table",
				Statement{
					Binders:    "∀q:prod(prod(prod(C, num), num), num → num).",
					Hypotheses: []string{"q ∈ «new full»"},
					Conclusion: "q ∈ " +
						"{(r, y) | " +
						"    r:prod(prod(C, num), num), " +
						"    y:(num → num) | " +
						"    r ∈ disk_catalog_records(X₀, Γ) ∧ y ∈ «vanishing»(r)}",
				},
				Derive(func(p *Argument) {
					q := p.FixAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("q")
					isFull := p.Assume()
					p.Show(
						"it is the pair of its components",
						By(isFull, pairs.PairEta.At(q)))
				}))
			among := a.Have(
				"so the full records lie among those pairs",
				"«new full» ⊆ "+
					"{(r, y) | "+
					"    r:prod(prod(C, num), num), "+
					"    y:(num → num) | "+
					"    r ∈ disk_catalog_records(X₀, Γ) ∧ y ∈ «vanishing»(r)}",
				By(paired, set_basic.SubsetDef.At(full, statePairs)))
			finitePairs := a.Have(
				"which are finitely many",
				"finite({(r, y) | "+
					"        r:prod(prod(C, num), num), "+
					"        y:(num → num) | "+
					"        r ∈ disk_catalog_records(X₀, Γ) ∧ y ∈ «vanishing»(r)})",
				By(
					finiteRecords,
					finiteVanishing,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat], Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]](
							"λr:prod(prod(C, num), num). λy:(num → num). (r, y)"),
						records,
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Set[Fun[Nat, Nat]]]](
							"λr:prod(prod(C, num), num). «vanishing»(r)"))))
			a.Show(
				"a subset of a finite set is finite",
				By(finitePairs, among, finite_set.FiniteSubset.At(full, statePairs)))
		}),
})}
