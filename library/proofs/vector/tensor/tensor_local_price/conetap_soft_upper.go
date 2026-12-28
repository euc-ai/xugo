// conetap_soft_upper.go — the soft maximum against the maximum.

package tensor_local_price

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalTensorSoftUpper — at a width w ≥ 0 the soft maximum of x and y is at most their maximum
// plus w log 2. At w = 0 it is the maximum. Otherwise each of exp(x / w) and exp(y / w) is at most
// exp(m / w), m the maximum, so their sum is at most twice that, whose logarithm is log 2 + m / w;
// times w this is m + w log 2.
var LocalTensorSoftUpper = localTensorSoftUpperThm{family.Add(registry.ProofEntry{
	Name: "LocalTensorSoftUpper",
	Key:  "prop_ca52a308f96cbae0",
	Build: family.Theorem(Statement{
		Binders:    "∀w x y:real.",
		Hypotheses: []string{"&0 ≤ w"},
		Conclusion: "local_tensor_soft(w, x, y) ≤ max(x, y) + w * log(&2)",
	}, func(a *Argument, w, x, y *Expr[Real], nonneg Fact) {
		soft := LocalTensorSoftDef.At(w, x, y)
		a.Cases(a.TermAs[Bool]("w = &0"))
		a.When(
			"at the width zero the soft maximum is the maximum",
			func(b *Argument, zero Fact) {
				b.Show(
					"and w log 2 vanishes",
					ByArith(zero, soft))
			})
		a.Otherwise(
			"at a positive width the sum of the exponentials is at most twice the larger",
			func(b *Argument, nonzero Fact) {
				top := b.TermAs[Real]("max(x, y) / w")
				left := b.TermAs[Real]("x / w")
				right := b.TermAs[Real]("y / w")
				positive := b.Have(
					"the width is positive",
					"&0 < w",
					ByArith(nonzero, nonneg))
				ratios := b.Have(
					"x / w and y / w are at most m / w, m the maximum of x and y",
					"x / w ≤ max(x, y) / w ∧ y / w ≤ max(x, y) / w",
					ByArith(positive))
				exponentials := b.Have(
					"the exponential is increasing",
					"exp(x / w) ≤ exp(max(x, y) / w) ∧ exp(y / w) ≤ exp(max(x, y) / w)",
					ByArith(ratios, real_exp_log.ExpLessIff.At(top, left), real_exp_log.ExpLessIff.At(top, right)))
				logs := b.Have(
					"so is the logarithm, on the positive numbers",
					"log(exp(x / w) + exp(y / w)) ≤ log(&2 * exp(max(x, y) / w))",
					ByArith(
						exponentials,
						real_exp_log.ExpPositive.At(left),
						real_exp_log.ExpPositive.At(right),
						real_exp_log.ExpPositive.At(top),
						real_exp_log.LogLessIff.At(
							b.TermAs[Real]("&2 * exp(max(x, y) / w)"), b.TermAs[Real]("exp(x / w) + exp(y / w)"))))
				twice := b.Have(
					"and the logarithm of twice exp(m / w) is log 2 + m / w",
					"log(&2 * exp(max(x, y) / w)) = log(&2) + max(x, y) / w",
					ByArith(
						real_exp_log.ExpPositive.At(top),
						real_exp_log.LogMul.At(b.TermAs[Real]("&2"), b.TermAs[Real]("exp(max(x, y) / w)")),
						real_exp_log.LogExp.At(top)))
				b.Show(
					"w times that is m + w log 2",
					ByArith(nonzero, positive, logs, twice, soft))
			})
	}),
})}
