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
	"github.com/euc-ai/xugo/library/registry"
)

// ConfigurationRows — a tuple of sets C(i) of records below r(a(i)), one for each occurrence i of
// J, read as the rows of indicators: their record sums are the sums over the sets, their products
// of powers are the products over the sets, and the rows add up to the sizes of the sets. Row by
// row this is IndicatorRow, and the occurrences are summed or multiplied pointwise.
var ConfigurationRows = configurationRowsThm{family.Add(registry.ProofEntry{
	Name: "ConfigurationRows",
	Key:  "prop_55d92067b42aaa03",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). ∀r a:(num → num). ∀C:(num → set(num)).",
		Hypotheses: []string{
			"∀i:num. i ∈ J ⇒ C(i) ⊆ {j:num | j < r(a(i))}",
		},
		Conclusion: "(∀f:(num → num → int). " +
			"    disk_record_sum(J, a, r, λi:num. λj:num. bit_value(j ∈ C(i)), f) = " +
			"    Σ_{i∈J} Σ_{j∈C(i)} f(a(i), j)) ∧ " +
			"(∀g:(num → num → int). " +
			"    Π_{i∈J} Π_{j<r(a(i))} g(a(i), j) ^ bit_value(j ∈ C(i)) = Π_{i∈J} Π_{j∈C(i)} g(a(i), j)) ∧ " +
			"Σ_{i∈J} Σ_{j<r(a(i))} bit_value(j ∈ C(i)) = Σ_{i∈J} card(C(i))",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			r, a *Arrow[Nat, Nat],
			C *Arrow[Nat, Set[Nat]],
			inside Fact,
		) {
			rows := arg.Have(
				"the row of each occurrence weighs, multiplies and counts as its set",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "(∀f:(num → num). Σ_{j<r(a(i))} bit_value(j ∈ C(i)) * f(j) = Σ_{j∈C(i)} f(j)) ∧ " +
						"(∀f:(num → int). Σ_{j<r(a(i))} int_of_num(bit_value(j ∈ C(i))) * f(j) = Σ_{j∈C(i)} f(j)) ∧ " +
						"(∀g:(num → int). Π_{j<r(a(i))} g(j) ^ bit_value(j ∈ C(i)) = Π_{j∈C(i)} g(j)) ∧ " +
						"(∀P:(num → bool). " +
						"    Σ_{j∈{j:num | j < r(a(i)) ∧ P(j)}} bit_value(j ∈ C(i)) = card({j:num | j ∈ C(i) ∧ P(j)}))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					occurs := b.Assume()
					b.Show(
						"the indicator row of C(i)",
						By(
							GroupPremises(occurs, inside.At(i)),
							At(
								IndicatorRow,
								b.TermAs[Nat]("r(a(i))"),
								b.TermAs[Set[Nat]]("C(i)"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. bit_value(j ∈ C(i))"))))
				}))
			row := func(d *Argument, i *Expr[Nat], occurs Fact) []Fact {
				return d.Conjuncts(
					GroupPremises(occurs, rows.At(i)),
					"the row weighs as C(i) does",
					"in ℤ too",
					"its powers multiply as C(i) does",
					"and counts as C(i) does")
			}
			sums := arg.Have(
				"a record sum over the rows is the sum over the sets",
				"∀f:(num → num → int). "+
					"    disk_record_sum(J, a, r, λi:num. λj:num. bit_value(j ∈ C(i)), f) = "+
					"    Σ_{i∈J} Σ_{j∈C(i)} f(a(i), j)",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Int]]("f")
					b.Do(Unfold(DiskRecordSumDef))
					pointwise := b.Have(
						"each occurrence's row sums to its set",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "Σ_{j<r(a(i))} int_of_num(bit_value(j ∈ C(i))) * f(a(i), j) = Σ_{j∈C(i)} f(a(i), j)",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							occurs := d.Assume()
							d.Show(
								"by its indicator row",
								By(row(d, i, occurs)[1].At(d.TermAs[Fun[Nat, Int]]("λj:num. f(a(i), j)"))))
						}))
					b.Show(
						"sum over the occurrences",
						By(pointwise, int_sum.Congruence))
				}))
			products := arg.Have(
				"a product of powers over the rows is the product over the sets",
				"∀g:(num → num → int). "+
					"    Π_{i∈J} Π_{j<r(a(i))} g(a(i), j) ^ bit_value(j ∈ C(i)) = Π_{i∈J} Π_{j∈C(i)} g(a(i), j)",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Int]]("g")
					pointwise := b.Have(
						"each occurrence's row multiplies to its set",
						"∀i:num. i ∈ J ⇒ Π_{j<r(a(i))} g(a(i), j) ^ bit_value(j ∈ C(i)) = Π_{j∈C(i)} g(a(i), j)",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							occurs := d.Assume()
							d.Show(
								"by its indicator row",
								By(row(d, i, occurs)[2].At(d.TermAs[Fun[Nat, Int]]("λj:num. g(a(i), j)"))))
						}))
					b.Show(
						"multiply over the occurrences",
						By(
							pointwise,
							monoidal.Congruence.At(
								b.TermAs[Op[Int]]("int_mul"),
								J,
								b.TermAs[Fun[Nat, Int]]("λi:num. Π_{j<r(a(i))} g(a(i), j) ^ bit_value(j ∈ C(i))"),
								b.TermAs[Fun[Nat, Int]]("λi:num. Π_{j∈C(i)} g(a(i), j)")),
							int_ring.MonoidalMul,
							int_product.IntProductDef))
				}))
			sizes := arg.Have(
				"each occurrence's row adds up to the size of its set",
				"∀i:num. i ∈ J ⇒ Σ_{j<r(a(i))} bit_value(j ∈ C(i)) = card(C(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					occurs := b.Assume()
					finite := b.Have(
						"C(i) is finite",
						"finite(C(i))",
						By(
							GroupPremises(occurs, inside.At(i)),
							num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("r(a(i))")),
							finite_set.FiniteSubset))
					unit := b.Have(
						"a term of the row is itself times one",
						"∀j:num. bit_value(j ∈ C(i)) * 1 = bit_value(j ∈ C(i))",
						b.ForEach(func(j *Expr[Nat]) Action { return ByArith() }))
					b.Show(
						"count the ones of the row",
						By(
							finite,
							unit,
							nat_sum.SumOfOnes.At(b.TermAs[Set[Nat]]("C(i)")),
							row(b, i, occurs)[0].At(b.TermAs[Fun[Nat, Nat]]("λj:num. 1")),
							nat_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{j:num | j < r(a(i))}"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. bit_value(j ∈ C(i)) * 1"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. bit_value(j ∈ C(i))"))))
				}))
			arg.Show(
				"sums, products and sizes",
				By(sums, products, sizes, nat_sum.Congruence))
		}),
})}
