package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotRecord — a record of a quantile round laid out as nine header fields
// and 1024 slots of seven: field j < 9 is the header A(j), and field
// 9 + 7s + t is the place t of slot s. When every header and every place fits
// in w bits, the packed record fits in 7177 fields and reads them back
// (PackedFields): the field of index 9 + 7s + t is found by dividing its
// offset 7s + t by 7.
var SlotRecord = slotRecordThm{family.Add(registry.ProofEntry{
	Name: "SlotRecord",
	Key:  "prop_6dbf73f4d1b011b8",
	Build: family.Theorem(Statement{
		Binders: "∀w:num. ∀A:(num → num). ∀H:(num → num → num).",
		Hypotheses: []string{
			"∀j:num. j < 9 ⇒ A(j) < 2 ^ w",
			"∀s t:num. s < 1024 ∧ t < 7 ⇒ H(s, t) < 2 ^ w",
		},
		Conclusion: "«slot record» < 2 ^ (w * 7177) ∧ " +
			"(∀j:num. j < 9 ⇒ «entry»(«slot record», j) = A(j)) ∧ " +
			"(∀s:num. " +
			"    s < 1024 ⇒ " +
			"    «entry»(«slot record», 9 + 7 * s) = H(s, 0) ∧ " +
			"    «entry»(«slot record», 10 + 7 * s) = H(s, 1) ∧ " +
			"    «entry»(«slot record», 11 + 7 * s) = H(s, 2) ∧ " +
			"    «entry»(«slot record», 12 + 7 * s) = H(s, 3) ∧ " +
			"    «entry»(«slot record», 13 + 7 * s) = H(s, 4) ∧ " +
			"    «entry»(«slot record», 14 + 7 * s) = H(s, 5) ∧ " +
			"    «entry»(«slot record», 15 + 7 * s) = H(s, 6))",
		Abbrev: Abbrev{
			{Name: "slot place", Text: "λj:num. COND(j < 9, A(j), H(div(j - 9, 7), rem(j - 9, 7)))"},
			{Name: "slot record", Text: "sum({j:num | j < 7177}, λj:num. 2 ^ (w * j) * «slot place»(j))"},
		},
	}, func(
		a *Argument,
		w *Expr[Nat],
		A *Arrow[Nat, Nat],
		H *Arrow2[Nat, Nat, Nat],
		headers, places Fact,
	) {
		fits := a.Have(
			"every field fits in w bits",
			"∀j:num. j < 7177 ⇒ «slot place»(j) < 2 ^ w",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Cases(b.TermAs[Bool]("j < 9"))
				b.When(
					"a header",
					func(c *Argument, header Fact) {
						c.Show(
							"it fits",
							By(header, headers.At(j)))
					})
				b.Otherwise(
					"a place of the slot div(j − 9, 7)",
					func(c *Argument, slot Fact) {
						offset := c.TermAs[Nat]("j - 9")
						division := c.Conjuncts(
							nat_div_mod.Division.At(offset, c.TermAs[Nat]("7")),
							"the offset is quotient times 7 plus remainder",
							"the remainder is below 7")
						below := c.Have(
							"the slot is one of the 1024",
							"div(j - 9, 7) < 1024",
							ByArith(inside, slot, division[0], division[1]))
						c.Show(
							"it fits",
							By(
								slot,
								below,
								division[1],
								places.At(c.TermAs[Nat]("div(j - 9, 7)"), c.TermAs[Nat]("rem(j - 9, 7)"))))
					})
			}))
		packed := a.Conjuncts(
			GroupPremises(
				fits, PackedFields.At(w, a.TermAs[Fun[Nat, Nat]]("«slot place»"), a.TermAs[Nat]("7177"))),
			"the record fits",
			"its fields read back")
		atPlace := a.Have(
			"the field 9 + 7s + t is the place t of slot s",
			"∀s t:num. s < 1024 ∧ t < 7 ⇒ «entry»(«slot record», 9 + 7 * s + t) = H(s, t)",
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				t := b.FixAs[Nat]("t")
				given := b.Assume()
				offset := b.Have(
					"its offset is 7s + t",
					"9 + 7 * s + t - 9 = s * 7 + t",
					ByArith())
				quotient := b.Conjuncts(
					GroupPremises(
						offset,
						given,
						nat_div_mod.DivModUniq.At(b.TermAs[Nat]("9 + 7 * s + t - 9"), b.TermAs[Nat]("7"), s, t)),
					"the slot is s",
					"the place is t")
				index := b.Have(
					"it is a field of the record past the headers",
					"9 + 7 * s + t < 7177 ∧ ¬(9 + 7 * s + t < 9)",
					ByArith(given))
				b.Show(
					"read it back",
					By(index, quotient[0], quotient[1], packed[1].At(b.TermAs[Nat]("9 + 7 * s + t"))))
			}))
		a.Show(
			"the record fits and reads back",
			SplitConjAll(
				Case(
					"it fits",
					By(packed[0])),
				Case(
					"the headers",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						header := b.Assume()
						inside := b.Have(
							"a header is a field",
							"j < 7177",
							ByArith(header))
						b.Show(
							"read it back",
							By(header, inside, packed[1].At(j)))
					})),
				Case(
					"the seven places of each slot",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						slot := b.Assume()
						indices := b.Have(
							"the seven indices",
							"9 + 7 * s = 9 + 7 * s + 0 ∧ "+
								"10 + 7 * s = 9 + 7 * s + 1 ∧ "+
								"11 + 7 * s = 9 + 7 * s + 2 ∧ "+
								"12 + 7 * s = 9 + 7 * s + 3 ∧ "+
								"13 + 7 * s = 9 + 7 * s + 4 ∧ "+
								"14 + 7 * s = 9 + 7 * s + 5 ∧ "+
								"15 + 7 * s = 9 + 7 * s + 6",
							ByArith())
						seven := b.Have(
							"the seven places",
							"0 < 7 ∧ 1 < 7 ∧ 2 < 7 ∧ 3 < 7 ∧ 4 < 7 ∧ 5 < 7 ∧ 6 < 7",
							ByArith())
						b.Show(
							"read each place back",
							By(
								slot,
								seven,
								indices,
								atPlace.At(s, b.TermAs[Nat]("0")),
								atPlace.At(s, b.TermAs[Nat]("1")),
								atPlace.At(s, b.TermAs[Nat]("2")),
								atPlace.At(s, b.TermAs[Nat]("3")),
								atPlace.At(s, b.TermAs[Nat]("4")),
								atPlace.At(s, b.TermAs[Nat]("5")),
								atPlace.At(s, b.TermAs[Nat]("6"))))
					}))))
	}),
})}
