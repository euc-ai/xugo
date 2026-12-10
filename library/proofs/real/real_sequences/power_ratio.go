// power_ratio.go — the powers of k/(k + 1) fall below any positive
// bound, with no limit taken.
//
// Write a = 1/(k + 1), so that the ratio q = k/(k + 1) is 1 − a. Its
// powers fall at least as fast as 1/(1 + m·a): the product
// (1 + m·a)·qᵐ never exceeds 1. One more factor of q costs the linear
// term no more than it gains, since (1 + (m + 1)·a)·q = 1 + m·a −
// (m + 1)·a², so the bound passes from each exponent to the next. Read
// beside the Archimedean property, the bound puts any multiple D·qᵐ
// below any positive δ, at an m whose multiple of δ exceeds (k + 1)·D.

package real_sequences

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerRatioBound — the m-th power of k/(k + 1), scaled up by the linear
// term 1 + m/(k + 1), is at most 1: by induction on m, one more factor of
// k/(k + 1) taking from the linear term no more than the 1/(k + 1) it
// adds. At k = 0 the power is 0ᵐ, and the bound reads 1 ≤ 1 at m = 0 and
// 0 ≤ 1 after.
var PowerRatioBound = powerRatioBoundThm{family.Add(registry.ProofEntry{
	Name: "PowerRatioBound",
	Key:  "prop_65ac1dd47d6301cf",
	Build: family.Theorem("∀k m:num. (&1 + &m / (&k + &1)) * (&k / (&k + &1)) ^ m ≤ &1",
		func(a *Argument, k, m *Expr[Nat]) {
			a.Induct(m)
			a.Base(
				"at m = 0 the linear term is 1 and the power the empty product",
				ByArith())
			a.Step(
				"m → m + 1: one more factor of k/(k + 1) costs the linear term no more than it gains",
				func(b *Argument, ih Fact) {
					b.Show(
						"so the bound at m carries to m + 1, scaled by the power, which is nonnegative",
						Simp(Fwd(real_pow.PowExpSucClause)),
						ByArith(ih, real_pow.PowNonneg.At(b.TermAs[Real]("&k / (&k + &1)"), m)))
				})
		}),
})}

// PowerRatioSmall — a real multiple D of the powers of q = k/(k + 1)
// falls below any positive δ at some exponent m: the Archimedean property
// gives an m with (k + 1)·D < m·δ. Where D ≤ 0 the product is never
// positive. Where D > 0, PowerRatioBound scaled by (k + 1)·D gives
// (k + 1 + m)·D·qᵐ ≤ (k + 1)·D, which is below m·δ and so below
// (k + 1 + m)·δ.
var PowerRatioSmall = powerRatioSmallThm{family.Add(registry.ProofEntry{
	Name: "PowerRatioSmall",
	Key:  "prop_57e738a102adb72c",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀D δ:real.",
		Hypotheses: []string{
			"&0 < δ",
		},
		Conclusion: "∃m:num. D * (&k / (&k + &1)) ^ m < δ",
	}, func(arg *Argument, k *Expr[Nat], D, δ *Expr[Real], positive Fact) {
		m, beyond := arg.ObtainAs[Nat](
			"by the Archimedean property some multiple of δ exceeds (k + 1)·D",
			"∃m:num. (&k + &1) * D < &m * δ",
			By(positive, real_archimedean.Archimedean.At(δ, arg.TermAs[Real]("(&k + &1) * D"))))
		arg.Take(m)
		arg.Cases(arg.Term("&0 < D"))
		arg.When(
			"for D > 0, the bound on the powers, scaled by D, meets the multiple of δ that exceeds (k + 1)·D",
			func(b *Argument, positiveD Fact) {
				spread := b.Have(
					"the factor k + 1 + m is positive",
					"&0 < &k + &1 + &m",
					ByArith())
				b.Show(
					"so D·qᵐ is below δ once the positive factor k + 1 + m is divided out",
					ByArith(positiveD, positive, spread, beyond, PowerRatioBound.At(k, m)))
			})
		arg.Otherwise(
			"for D ≤ 0 the product is never positive, the power being nonnegative",
			func(b *Argument, nonpositive Fact) {
				b.Show(
					"so it is below δ",
					ByArith(nonpositive, positive, real_pow.PowNonneg.At(b.TermAs[Real]("&k / (&k + &1)"), m)))
			})
	}),
})}
