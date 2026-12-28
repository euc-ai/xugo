package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskTablesWithinWiden — tables within a width are within every larger one: 2^h ≤ 2^k, so a bound
// by 2^h is a bound by 2^k, and a label from 2^k on is a label from 2^h on.
var DiskTablesWithinWiden = diskTablesWithinWidenThm{family.Add(registry.ProofEntry{
	Name: "DiskTablesWithinWiden",
	Key:  "prop_b1e3655b5578102d",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀h k:num. ∀g:(num → (num → num) → int).",
		Hypotheses: []string{
			"h ≤ k",
			"disk_tables_within(V, h, g)",
		},
		Conclusion: "disk_tables_within(V, k, g)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		h, k *Expr[Nat],
		g *Arrow2[Nat, Fun[Nat, Nat], Int],
		wider, within Fact,
	) {
		tables := a.Conjuncts(
			a.Simplified(within, Fwd(DiskTablesWithinDef)),
			"the tables are bounded by 2^h on V",
			"and vanish on V at a label from 2^h on")
		bounded, vanishing := tables[0], tables[1]
		powers := a.Have(
			"2^h is at most 2^k",
			"2 ^ h ≤ 2 ^ k",
			By(wider, nat_order.PowTwoMonotone.At(h, k)))
		a.Show(
			"a bound by 2^h is a bound by 2^k, and a label from 2^k on is one from 2^h on",
			Simp(Fwd(DiskTablesWithinDef)),
			SplitConj(
				Case(
					"every table is bounded by 2^k",
					Derive(func(b *Argument) {
						v := b.FixAs[Nat]("v")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						vertex := b.Assume()
						b.Show(
							"as it is by 2^h",
							ByArith(bounded.At(v, y), vertex, powers))
					})),
				Case(
					"every table vanishes at a label from 2^k on",
					Derive(func(b *Argument) {
						v := b.FixAs[Nat]("v")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						p := b.FixAs[Nat]("p")
						given := b.Assume()
						from := b.Have(
							"the label at p is from 2^h on",
							"2 ^ h ≤ y(p)",
							ByArith(given, powers))
						b.Show(
							"so the table vanishes",
							By(vanishing.At(v, y, p), given, from))
					}))))
	}),
})}

// IndicatorTableWithin — tables within width h on V stay within h on {c} ∪ V when c takes the indicator
// of a condition P on its labels below 2^h: the indicator is 1 or 0, at most 2^h either way, and it
// is 0 once a label reaches 2^h; at the other vertices the tables are the old ones.
var IndicatorTableWithin = indicatorTableWithinThm{family.Add(registry.ProofEntry{
	Name: "IndicatorTableWithin",
	Key:  "prop_6a26890e1cb9e75a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀c h:num. ∀g:(num → (num → num) → int). ∀P:((num → num) → bool).",
		Hypotheses: []string{
			"disk_tables_within(V, h, g)",
		},
		Conclusion: "disk_tables_within({c} ∪ V, " +
			"    h, " +
			"    λv:num. λy:(num → num). " +
			"        COND(v = c, " +
			"            COND((∀p:num. p < 4 ⇒ y(p) < 2 ^ h) ∧ P(y), int_of_num(1), int_of_num(0)), " +
			"            g(v, y)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		c, h *Expr[Nat],
		g *Arrow2[Nat, Fun[Nat, Nat], Int],
		P *Expr[Fun[Fun[Nat, Nat], Bool]],
		within Fact,
	) {
		tables := a.Conjuncts(
			a.Simplified(within, Fwd(DiskTablesWithinDef)),
			"the tables are bounded by 2^h on V",
			"and vanish on V at a label from 2^h on")
		bounded, vanishing := tables[0], tables[1]
		a.Show(
			"the indicator at c is bounded by 2^h and vanishes "+
				"from 2^h on, and elsewhere the tables are the old ones",
			Simp(Fwd(DiskTablesWithinDef)),
			SplitConj(
				Case(
					"every table is bounded by 2^h",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("v")
						b.FixAs[Fun[Nat, Nat]]("y")
						vertex := b.Assume()
						b.Cases(b.TermAs[Bool]("v = c"))
						b.When(
							"at c the table is the indicator",
							func(d *Argument, atC Fact) {
								d.Cases(d.TermAs[Bool]("(∀p:num. p < 4 ⇒ y(p) < 2 ^ h) ∧ P(y)"))
								d.When(
									"where the labels lie below 2^h and meet the condition the indicator is 1, and 1 = 2^0 ≤ 2^h",
									func(e *Argument, holds Fact) {
										e.Show(
											"so it is at most 2^h",
											ByArith(atC, holds, nat_order.PowTwoMonotone.At(e.TermAs[Nat]("0"), h)))
									})
								d.Otherwise(
									"elsewhere the indicator is 0",
									func(e *Argument, fails Fact) {
										zero := e.Have(
											"it reads 0",
											"COND((∀p:num. p < 4 ⇒ y(p) < 2 ^ h) ∧ P(y), int_of_num(1), int_of_num(0)) = int_of_num(0)",
											By(fails))
										e.Show(
											"so it is at most 2^h",
											ByArith(zero, atC))
									})
							})
						b.Otherwise(
							"elsewhere the table is the old one at a vertex of V",
							func(d *Argument, offC Fact) {
								d.Show(
									"which is bounded by 2^h",
									BySets(offC, bounded, vertex))
							})
					})),
				Case(
					"every table vanishes at a label from 2^h on",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("v")
						b.FixAs[Fun[Nat, Nat]]("y")
						b.FixAs[Nat]("p")
						given := b.Assume()
						b.Cases(b.TermAs[Bool]("v = c"))
						b.When(
							"at c the label at p is not below 2^h, so the condition of the indicator fails",
							func(d *Argument, atC Fact) {
								tooLarge := d.Have(
									"the label at p is not below 2^h",
									"¬(y(p) < 2 ^ h)",
									ByArith(given))
								d.Show(
									"so the indicator is 0",
									By(tooLarge, atC, given))
							})
						b.Otherwise(
							"elsewhere the table is the old one at a vertex of V",
							func(d *Argument, offC Fact) {
								d.Show(
									"which vanishes there",
									BySets(offC, vanishing, given))
							})
					}))))
	}),
})}
