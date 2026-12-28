package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// IndicatorRow — the row m below r that is the indicator of a set S of records below r weighs,
// counts and multiplies over the records as S does: a weighted sum over the row is the sum over S,
// in ℕ and in ℤ, the product of powers g(j)^m(j) is the product over S, and the row summed over the
// records with a property P counts the members of S with P. Off S the row is 0, so each term is the
// term of S where the indicator is 1 and the neutral element elsewhere, and S ⊆ {j | j < r} lets the
// fold over the records shrink to S.
var IndicatorRow = indicatorRowThm{family.Add(registry.ProofEntry{
	Name: "IndicatorRow",
	Key:  "prop_182de15c725b93be",
	Build: family.Theorem(Statement{
		Binders: "∀r:num. ∀S:set(num). ∀m:(num → num).",
		Hypotheses: []string{
			"S ⊆ {j:num | j < r}",
			"∀j:num. j < r ⇒ m(j) = bit_value(j ∈ S)",
		},
		Conclusion: "(∀f:(num → num). Σ_{j<r} m(j) * f(j) = Σ_{j∈S} f(j)) ∧ " +
			"(∀f:(num → int). Σ_{j<r} int_of_num(m(j)) * f(j) = Σ_{j∈S} f(j)) ∧ " +
			"(∀g:(num → int). Π_{j<r} g(j) ^ m(j) = Π_{j∈S} g(j)) ∧ " +
			"(∀P:(num → bool). Σ_{j∈{j:num | j < r ∧ P(j)}} m(j) = card({j:num | j ∈ S ∧ P(j)}))",
	},
		func(a *Argument, r *Expr[Nat], S *Expr[Set[Nat]], m *Arrow[Nat, Nat], inside, indicator Fact) {
			records := a.TermAs[Set[Nat]]("{j:num | j < r}")
			finite := num_segment.FiniteBelowStrict.At(r)
			finiteS := a.Have(
				"S is finite",
				"finite(S)",
				By(inside, finite, finite_set.FiniteSubset))
			// A term of the row is read by whether its record lies in S: there the row is 1, off S it is 0.
			byMembership := func(c *Argument, j *Expr[Nat], record Fact) {
				c.Cases(c.TermAs[Bool]("j ∈ S"))
				c.When(
					"a member of S is taken once",
					func(d *Argument, member Fact) {
						d.Show(
							"its term is kept",
							ByArith(record, member, indicator.At(j), machine_word.BitValueDef))
					})
				c.Otherwise(
					"a record off S is not taken",
					func(d *Argument, outside Fact) {
						d.Show(
							"its term is the neutral one",
							ByArith(record, outside, indicator.At(j), machine_word.BitValueDef))
					})
			}
			naturals := a.Have(
				"a weighted sum over the row is the sum over S",
				"∀f:(num → num). Σ_{j<r} m(j) * f(j) = Σ_{j∈S} f(j)",
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[Nat, Nat]]("f")
					kept := b.TermAs[Fun[Nat, Nat]]("λj:num. COND(j ∈ S, f(j), 0)")
					pointwise := b.Have(
						"on the records each term is f where the indicator is 1 and 0 elsewhere",
						"∀j:num. j < r ⇒ m(j) * f(j) = COND(j ∈ S, f(j), 0)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							record := c.Assume()
							byMembership(c, j, record)
						}))
					b.Show(
						"the fold over the records shrinks to S",
						CalcEq(
							Leg(
								b.TermAs[Nat]("Σ_{j<r} COND(j ∈ S, f(j), 0)"),
								"read each term",
								By(pointwise, nat_sum.Congruence)),
							Leg(
								b.TermAs[Nat]("Σ_{j∈S} COND(j ∈ S, f(j), 0)"),
								"off S the terms vanish",
								BySets(inside, nat_sum.Superset.At(S, records, kept))),
							FinalLeg(
								"and on S they are f",
								By(nat_sum.Congruence.At(S, kept, f)))))
				}))
			integers := a.Have(
				"so is a weighted sum read in ℤ",
				"∀f:(num → int). Σ_{j<r} int_of_num(m(j)) * f(j) = Σ_{j∈S} f(j)",
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[Nat, Int]]("f")
					kept := b.TermAs[Fun[Nat, Int]]("λj:num. COND(j ∈ S, f(j), int_of_num(0))")
					pointwise := b.Have(
						"on the records each term is f where the indicator is 1 and 0 elsewhere",
						"∀j:num. j < r ⇒ int_of_num(m(j)) * f(j) = COND(j ∈ S, f(j), int_of_num(0))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							record := c.Assume()
							byMembership(c, j, record)
						}))
					b.Show(
						"the fold over the records shrinks to S",
						CalcEq(
							Leg(
								b.TermAs[Int]("Σ_{j<r} COND(j ∈ S, f(j), int_of_num(0))"),
								"read each term",
								By(pointwise, int_sum.Congruence)),
							Leg(
								b.TermAs[Int]("Σ_{j∈S} COND(j ∈ S, f(j), int_of_num(0))"),
								"off S the terms vanish",
								BySets(inside, int_sum.Superset.At(S, records, kept))),
							FinalLeg(
								"and on S they are f",
								By(int_sum.Congruence.At(S, kept, f)))))
				}))
			powers := a.Have(
				"a product of powers over the row is the product over S",
				"∀g:(num → int). Π_{j<r} g(j) ^ m(j) = Π_{j∈S} g(j)",
				Derive(func(b *Argument) {
					g := b.FixAs[Fun[Nat, Int]]("g")
					kept := b.TermAs[Fun[Nat, Int]]("λj:num. COND(j ∈ S, g(j), int_of_num(1))")
					multiply := b.TermAs[Op[Int]]("int_mul")
					pointwise := b.Have(
						"on the records each factor is g where the indicator is 1 and 1 elsewhere",
						"∀j:num. j < r ⇒ g(j) ^ m(j) = COND(j ∈ S, g(j), int_of_num(1))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							record := c.Assume()
							byMembership(c, j, record)
						}))
					b.Show(
						"the product over the records shrinks to S",
						CalcEq(
							Leg(
								b.TermAs[Int]("Π_{j<r} COND(j ∈ S, g(j), int_of_num(1))"),
								"read each factor",
								By(
									pointwise,
									monoidal.Congruence.At(
										multiply,
										records,
										b.TermAs[Fun[Nat, Int]]("λj:num. g(j) ^ m(j)"),
										kept),
									int_ring.MonoidalMul,
									int_product.IntProductDef)),
							Leg(
								b.TermAs[Int]("Π_{j∈S} COND(j ∈ S, g(j), int_of_num(1))"),
								"off S the factors are 1",
								BySets(inside, int_product.IntProductSuperset.At(S, records, kept))),
							FinalLeg(
								"and on S they are g",
								By(monoidal.Congruence.At(multiply, S, kept, g), int_ring.MonoidalMul, int_product.IntProductDef))))
				}))
			counts := a.Have(
				"the row summed over the records with P counts the members of S with P",
				"∀P:(num → bool). Σ_{j∈{j:num | j < r ∧ P(j)}} m(j) = card({j:num | j ∈ S ∧ P(j)})",
				Derive(func(b *Argument) {
					P := b.FixAs[Fun[Nat, Bool]]("P")
					weighted := b.Have(
						"keeping the row where P holds weighs it by the indicator of P",
						"∀j:num. COND(P(j), m(j), 0) = m(j) * bit_value(P(j))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Cases(c.TermAs[Bool]("P(j)"))
							c.When(
								"where P holds the indicator is 1",
								func(d *Argument, holds Fact) {
									d.Show(
										"so the row is kept",
										ByArith(holds, machine_word.BitValueDef))
								})
							c.Otherwise(
								"elsewhere it is 0",
								func(d *Argument, fails Fact) {
									d.Show(
										"so the row is dropped",
										ByArith(fails, machine_word.BitValueDef))
								})
						}))
					b.Show(
						"restrict the row to P, then count S by the indicator of P",
						CalcEq(
							Leg(
								b.TermAs[Nat]("Σ_{j<r} COND(P(j), m(j), 0)"),
								"keep the row where P holds",
								BySets(nat_sum.Restrict.At(records, P, m))),
							Leg(
								b.TermAs[Nat]("Σ_{j<r} m(j) * bit_value(P(j))"),
								"weigh it by the indicator of P",
								By(weighted, nat_sum.Congruence)),
							Leg(
								b.TermAs[Nat]("Σ_{j∈S} bit_value(P(j))"),
								"which is the sum of the indicator over S",
								By(naturals.At(b.TermAs[Fun[Nat, Nat]]("λj:num. bit_value(P(j))")))),
							FinalLeg(
								"and counts the members of S with P",
								Simp(Fwd(machine_word.BitValueDef)),
								By(finiteS, nat_sum.CountByIndicator.At(S, P)))))
				}))
			a.Show(
				"all four together",
				By(naturals, integers, powers, counts))
		}),
})}
