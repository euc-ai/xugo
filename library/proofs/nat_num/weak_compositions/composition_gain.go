package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CompositionMinGain bounds the mean excess of the smaller block sum over B.
// Translate the second block to the first, apply the first-column estimate,
// and use column symmetry to average over the whole table.
var CompositionMinGain = compositionMinGainThm{family.Add(registry.ProofEntry{
	Name: "CompositionMinGain",
	Key:  "prop_aa09df0e707843d5",
	Build: family.Theorem(Statement{
		Binders: "∀n k M B:num. ∀m:(num → num).",
		Hypotheses: []string{
			"0 < n",
			"0 < k",
			"∀i:num. i < 2 * k ⇒ M ≤ m(i)",
		},
		Conclusion: "&M * (&k * (&1 - &binomial(2 * k, k) / &4 ^ k)) / (&n + &k) - &k - &B ≤ " +
			"(Σ_{w∈«tables»} Σ_{c<n} «reward»(λi:num. w(i, c))) / (&n * &card(«tables»))",
		Abbrev: Abbrev{
			{Name: "I", Text: "{i:num | i < k}"},
			{Name: "D", Text: "image(λi:num. k + i, «I»)"},
			{Name: "tables", Text: "«rowTables»(«convVars», m)"},
			{Name: "reward", Text: "λv:(num → num). &«convGain»(v)"},
		},
	}, func(a *Argument, n, k, M, B *Expr[Nat], m *Arrow[Nat, Nat], columns, width, totals Fact) {
		I := a.TermAs[Set[Nat]]("«I»")
		D := a.TermAs[Set[Nat]]("«D»")
		shift := a.TermAs[Fun[Nat, Nat]]("λi:num. k + i")
		reward := a.TermAs[Fun[Fun[Nat, Nat], Real]]("«reward»")
		upper := a.Have(
			"The translated indices are exactly the upper half of the rows",
			"∀i:num. i ∈ «D» ⇔ k ≤ i ∧ i < 2 * k",
			Simp(Fwd(set_basic.InImage)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Iff()
				b.Forward(
					"Translate an index from the first block",
					func(c *Argument, image Fact) {
						c.Show(
							"The translated index lies between k and 2k",
							ByArith(image))
					})
				b.Backward(
					"Recover an index of the first block",
					func(c *Argument, bounds Fact) {
						c.Show(
							"Subtract k to get a preimage",
							Witness(c.TermAs[Nat]("i - k")),
							ByArith(bounds))
					})
			}))
		cover := a.Have(
			"The two blocks cover every row",
			"«I» ∪ «D» = «convVars»",
			Simp(Fwd(set_basic.Extension), Fwd(set_basic.InUnion)),
			ByArith(upper))
		apart := a.Have(
			"No row occurs in both blocks",
			"disjoint(«I», «D»)",
			Simp(Fwd(set_algebra.InDisjoint)),
			ByArith(upper))
		injective := a.Have(
			"Translation preserves distinct indices",
			"injective_on(«I», λi:num. k + i)",
			Simp(Fwd(functions.InjectiveOnDef)),
			ByArith())
		sizes := a.Have(
			"Each block consists of k rows",
			"finite(«I») ∧ finite(«D») ∧ card(«I») = k ∧ card(«D») = k",
			By(
				injective,
				num_segment.CardBelowStrict,
				num_segment.FiniteBelowStrict,
				finite_set.FiniteImage.At(shift, I),
				cardinality.CardImageInj.At(shift, I)))
		pointwise := a.Have(
			"The gain dominates the smaller block sum minus the threshold",
			"∀v:(num → num). -&B + min(Σ_{i∈«I»} &v(i), Σ_{i∈«D»} &v(i)) ≤ «reward»(v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Nat]]("v")
				translated := b.Have(
					"Read the second block in the order of the first",
					"v ∘ (λi:num. k + i) = λi:num. v(k + i)",
					Funext(),
					Simp(Fwd(functions.ComposeApply)),
					Basic())
				minimum := b.Have(
					"Reindex the second sum and take the minimum before embedding in the reals",
					"min(Σ_{i∈«I»} &v(i), Σ_{i∈«D»} &v(i)) = &min(Σ_{i∈«I»} v(i), Σ_{i∈«I»} v(k + i))",
					By(
						translated,
						injective,
						sizes,
						nat_sum.Image.At(I, shift, v),
						real_sum.RealOfNatSum.At(I, v),
						real_sum.RealOfNatSum.At(D, v),
						real_sup_inf.OfNumMin))
				truncation := b.Have(
					"Truncation at zero can only increase a difference",
					"∀s:num. &s ≤ &(s - B) + &B",
					Simp(Rev(real_construction.OfNumAdd), Fwd(real_construction.OfNumLessEq)),
					ByArith())
				b.Show(
					"Subtract the threshold from the smaller sum",
					ByArith(truncation, minimum))
			}))
		first := a.Have(
			"Apply the minimum estimate to the first column",
			"-&B + &M * «waitMin»(k, k) / (&n + &k) - &k ≤ «columnMean»(«convVars», m, «reward»)",
			Derive(func(b *Argument) {
				rightBound := b.Have(
					"The second block meets the size bound",
					"card(«D») ≤ k",
					ByArith(sizes))
				floor := b.Have(
					"Every row in the union has total at least M",
					"∀i:num. i ∈ «I» ∪ «D» ⇒ M ≤ m(i)",
					BySets(totals, cover))
				b.Show(
					"Use the offset given by the threshold",
					By(
						columns,
						sizes,
						apart,
						rightBound,
						floor,
						pointwise,
						cover,
						CompositionMinimumLowerBound.At(n, k, M, I, D, m, reward, b.TermAs[Real]("-&B"))))
			}))
		factor := a.Have(
			"For equal blocks the waiting time reduces to the central binomial coefficient",
			"«waitMin»(k, k) = &k * (&1 - &binomial(2 * k, k) / &4 ^ k)",
			ByArith(width, ExponentialMinSumBinomial.At(k)))
		cancel := a.Have(
			"The positive column count cancels in the mean",
			"∀x y:real. &n * x / (&n * y) = x / y",
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				y := b.FixAs[Real]("y")
				b.Show(
					"Factor the reciprocal of the denominator",
					Simp(Fwd(real_field.RealDivDef)),
					ByArith(columns, field.InvMul.Read(real_field.Field).At(b.TermAs[Real]("&n"), y)))
			}))
		mean := a.Have(
			"Averaging all columns gives the same mean as the first",
			"(Σ_{w∈«tables»} Σ_{c<n} «reward»(λi:num. w(i, c))) / (&n * &card(«tables»)) = "+
				"«columnMean»(«convVars», m, «reward»)",
			By(
				cancel.At(
					a.TermAs[Real]("Σ_{w∈«tables»} «reward»(λi:num. w(i, 0))"), a.TermAs[Real]("&card(«tables»)")),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 * k")),
				CompositionColumnsSum.At(n, a.TermAs[Set[Nat]]("«convVars»"), m, reward)))
		a.Show(
			"Insert the equal-block value in the column bound",
			ByArith(mean, factor, first))
	}),
})}
