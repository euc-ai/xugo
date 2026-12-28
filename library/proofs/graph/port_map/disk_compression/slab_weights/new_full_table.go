package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// NewFullTable — the table of a new record, read at a word cut at its four ports, is the total
// weight of the full records above it: when the word z vanishes at the self-reversed ports of the
// record a, the value of the table of a at z cut at four ports is the sum of the weights
// «new table»(fst(j), snd(j)) of the full records j above a that carry z at the other ports. Such a full
// record is the pair of a and the cut word, port by port: its word is a state, vanishing from
// port 4 on and at the self-reversed ports. Where the table vanishes at the cut word every weight
// in the sum is 0; elsewhere the cut word is a state and the pair is the one full record of the
// sum.
var NewFullTable = newFullTableThm{family.Add(registry.ProofEntry{
	Name: "NewFullTable",
	Key:  "prop_f2ec062f624ea5e6",
	Reading: "The tags, the records and the full records «new full» of a catalog " +
		"are those of NewFullRecordsFinite; a is a record and z a word. «cut word» " +
		"is z below port 4 and 0 from port 4 on, and «above» holds the full records " +
		"over a whose word is z at the ports of a that are not self-reversed.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀a:prod(prod(C, num), num). " +
			"∀z:(num → num).",
		Hypotheses: []string{
			"a ∈ disk_catalog_records(X₀, Γ)",
			"∀p:num. p < 4 ∧ «new socket»(a, p) = pair_swap(«new socket»(a, p)) ⇒ z(p) = 0",
		},
		Conclusion: "«new table»(a, «cut word») = Σ_{j∈«above»} «new table»(fst(j), snd(j))",
		Abbrev: Abbrev{
			{Name: "states", Text: "λf:((num → num) → int). " +
				"    {y:num → num | (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ∧ f(y) ≠ 0}"},
			{Name: "vanishing", Text: "λr:prod(prod(C, num), num). " +
				"    {y:num → num | " +
				"        y ∈ «states»(«new table»(r)) ∧ " +
				"        (∀p:num. p < 4 ∧ «new socket»(r, p) = pair_swap(«new socket»(r, p)) ⇒ y(p) = 0)}"},
			{Name: "new full", Text: "{q:prod(prod(prod(C, num), num), num → num) | " +
				"    fst(q) ∈ disk_catalog_records(X₀, Γ) ∧ snd(q) ∈ «vanishing»(fst(q))}"},
			{Name: "cut word", Text: "λi:num. COND(i < 4, z(i), 0)"},
			{Name: "above", Text: "{j:prod(prod(prod(C, num), num), num → num) | " +
				"    j ∈ «new full» ∧ " +
				"    fst(j) = a ∧ " +
				"    (∀p:num. p < 4 ∧ ¬(«new socket»(a, p) = pair_swap(«new socket»(a, p))) ⇒ snd(j)(p) = z(p))}"},
		},
	},
		func(
			arg *Argument,
			X0 *Expr[Set[C]],
			Γ Term,
			a *Expr[Prod[Prod[C, Nat], Nat]],
			z *Arrow[Nat, Nat],
			isRecord, vanishes Fact,
		) {
			word := arg.TermAs[Fun[Nat, Nat]]("«cut word»")
			above := arg.TermAs[Set[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]]("«above»")
			weight := arg.TermAs[Fun[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]], Int]](
				"λj:prod(prod(prod(C, num), num), num → num). «new table»(fst(j), snd(j))")
			pair := arg.TermAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("(a, «cut word»)")
			carries := arg.Have(
				"a full record above a that carries z is the pair of a and the cut word",
				"∀j:prod(prod(prod(C, num), num), num → num). j ∈ «above» ⇒ fst(j) = a ∧ snd(j) = «cut word»",
				Derive(func(p *Argument) {
					p.FixAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("j")
					in := p.Assume()
					ports := p.Have(
						"its word vanishes from port 4 on and at the self-reversed ports, and is z at the others",
						"fst(j) = a ∧ "+
							"(∀i:num. ¬(i < 4) ⇒ snd(j)(i) = 0) ∧ "+
							"(∀p:num. p < 4 ∧ «new socket»(a, p) = pair_swap(«new socket»(a, p)) ⇒ snd(j)(p) = 0) ∧ "+
							"(∀p:num. p < 4 ∧ ¬(«new socket»(a, p) = pair_swap(«new socket»(a, p))) ⇒ snd(j)(p) = z(p))",
						BySets(in))
					same := p.Have(
						"so it is the cut word, port by port",
						"snd(j) = «cut word»",
						Funext(),
						p.ForEach(func(_ *Expr[Nat]) Action {
							return By(ports, vanishes)
						}))
					p.Show(
						"over the record a",
						By(ports, same))
				}))
			arg.Cases(arg.TermAs[Bool]("«new table»(a, «cut word») = 0"))
			arg.When(
				"where the table vanishes at the cut word, every weight in the sum is 0",
				func(c *Argument, zero Fact) {
					weights := c.Have(
						"a full record of the sum weighs the table's value at the cut word",
						"∀j:prod(prod(prod(C, num), num), num → num). j ∈ «above» ⇒ «new table»(fst(j), snd(j)) = 0",
						Derive(func(p *Argument) {
							j := p.FixAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("j")
							in := p.Assume()
							p.Show(
								"which is 0",
								By(in, carries.At(j), zero))
						}))
					c.Show(
						"a sum of zeros",
						By(weights, zero, int_sum.Vanish.At(above, weight)))
				})
			arg.Otherwise(
				"elsewhere the cut word is a state and the pair is the one full record of the sum",
				func(c *Argument, nonzero Fact) {
					projections := c.Have(
						"the pair names the record and the cut word",
						"fst((a, «cut word»)) = a ∧ snd((a, «cut word»)) = «cut word»",
						By(pairs.Fst.At(a, word), pairs.Snd.At(a, word)))
					values := c.Have(
						"the cut word vanishes from port 4 on and is z below it",
						"∀i:num. (¬(i < 4) ⇒ «cut word»(i) = 0) ∧ (i < 4 ⇒ «cut word»(i) = z(i))",
						Derive(func(p *Argument) {
							p.FixAs[Nat]("i")
							p.Do(Basic())
						}))
					state := c.Have(
						"so it is a state of the table of a",
						"«cut word» ∈ «states»(«new table»(a))",
						BySets(nonzero))
					vanishing := c.Have(
						"vanishing at the self-reversed ports, as z does",
						"«cut word» ∈ «vanishing»(a)",
						BySets(state, values, vanishes))
					full := c.Have(
						"so the pair is a full record",
						"(a, «cut word») ∈ «new full»",
						BySets(vanishing, isRecord, projections))
					member := c.Have(
						"above a, carrying z at the other ports",
						"(a, «cut word») ∈ «above»",
						BySets(full, projections))
					only := c.Have(
						"and the only one",
						"∀j:prod(prod(prod(C, num), num), num → num). j ∈ «above» ⇔ j = (a, «cut word»)",
						Derive(func(p *Argument) {
							j := p.FixAs[Prod[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat]]]("j")
							p.Iff()
							p.Forward(
								"a full record of the sum is the pair of its components",
								func(e *Argument, in Fact) {
									e.Show(
										"which are a and the cut word",
										By(in, carries.At(j), pairs.PairEta.At(j)))
								})
							p.Backward(
								"and the pair is one",
								func(e *Argument, is Fact) {
									e.Show(
										"as shown",
										By(Normalized, is, member))
								})
						}))
					single := c.Have(
						"so the sum runs over the pair alone",
						"«above» = {(a, «cut word»)}",
						BySets(only))
					c.Show(
						"and is its weight, the value of the table at the cut word",
						By(single, projections, int_sum.Sing.At(weight, pair)))
				})
		}),
})}
