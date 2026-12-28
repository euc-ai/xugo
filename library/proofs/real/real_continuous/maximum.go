// maximum.go — the pointwise maximum of two functions continuous on a set is continuous there.

package real_continuous

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ContinuousOnMax — the larger of two functions continuous on I is continuous on I: it is half the
// sum of the two plus the absolute value of their difference, and sums, differences, absolute
// values and products of continuous functions are continuous.
var ContinuousOnMax = continuousOnMaxThm{family.Add(registry.ProofEntry{
	Name: "ContinuousOnMax",
	Key:  "prop_b836d1be83c7519e",
	Build: family.Theorem(Statement{
		Binders: "∀f g:(real → real). ∀I:set(real).",
		Hypotheses: []string{
			"real_continuous_on(I, f)",
			"real_continuous_on(I, g)",
		},
		Conclusion: "real_continuous_on(I, λt:real. max(f(t), g(t)))",
	}, func(a *Argument, f, g *Arrow[Real, Real], I *Expr[Set[Real]], continuous Fact) {
		difference := a.TermAs[Fun[Real, Real]]("λt:real. f(t) - g(t)")
		sum := a.TermAs[Fun[Real, Real]]("λt:real. f(t) + g(t)")
		absolute := a.TermAs[Fun[Real, Real]]("λt:real. |f(t) - g(t)|")
		total := a.TermAs[Fun[Real, Real]]("λt:real. f(t) + g(t) + |f(t) - g(t)|")
		half := a.TermAs[Real]("&1 / &2")
		halfConstant := a.TermAs[Fun[Real, Real]]("λt:real. &1 / &2")
		halfTotal := a.TermAs[Fun[Real, Real]]("λt:real. (f(t) + g(t) + |f(t) - g(t)|) * (&1 / &2)")
		larger := a.TermAs[Fun[Real, Real]]("λt:real. max(f(t), g(t))")
		formula := a.Have(
			"the larger value is half the sum plus the absolute difference",
			"∀t:real. t ∈ I ⇒ (f(t) + g(t) + |f(t) - g(t)|) * (&1 / &2) = max(f(t), g(t))",
			Derive(func(c *Argument) {
				c.FixAs[Real]("t")
				c.Assume()
				c.Show(
					"by the sign of the difference: the maximum is one of the two values, "+
						"and the absolute value is their difference taken the positive way",
					ByArith())
			}))
		differenceContinuous := a.Have(
			"the difference of the two functions is continuous",
			"real_continuous_on(I, λt:real. f(t) - g(t))",
			By(continuous, ContinuousOnSub.At(f, g, I)))
		totalContinuous := a.Have(
			"the sum with the absolute difference is continuous",
			"real_continuous_on(I, λt:real. f(t) + g(t) + |f(t) - g(t)|)",
			By(
				continuous,
				differenceContinuous,
				ContinuousOnAdd.At(f, g, I),
				ContinuousOnAdd.At(sum, absolute, I),
				ContinuousOnAbs.At(difference, I)))
		halfContinuous := a.Have(
			"multiplication by one half preserves continuity",
			"real_continuous_on(I, λt:real. (f(t) + g(t) + |f(t) - g(t)|) * (&1 / &2))",
			By(totalContinuous, ContinuousOnMul.At(total, halfConstant, I), ContinuousOnConst.At(half, I)))
		a.Show(
			"and half of it is the maximum at each point, so the maximum is continuous",
			By(halfContinuous, formula, ContinuousOnCongruence.At(I, halfTotal, larger)))
	}),
})}
