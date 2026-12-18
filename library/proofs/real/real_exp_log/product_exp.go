package real_exp_log

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductExp — a finite product of exponentials is the exponential of the
// sum of their exponents: the product is positive and its logarithm is the
// sum of the logarithms of the factors (LogProduct), which are the
// exponents, and a positive real is the exponential of its logarithm.
var ProductExp = productExpThm{family.Add(registry.ProofEntry{
	Name: "ProductExp",
	Key:  "prop_79ab433be6750833",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀g:(A → real).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Π_{i∈s} exp(g(i)) = exp(Σ_{i∈s} g(i))",
	}, func(a *Argument, s *Expr[Set[A]], g *Arrow[A, Real], finite Fact) {
		logs := a.Have(
			"the product of the positive exponentials is positive, "+
				"with the sum of their logarithms as its logarithm",
			"&0 < Π_{i∈s} exp(g(i)) ∧ log(Π_{i∈s} exp(g(i))) = Σ_{i∈s} log(exp(g(i)))",
			By(finite, At(LogProduct.Inst[A](), s, a.TermAs[Fun[A, Real]]("λi:A. exp(g(i))")), ExpPositive))
		a.Show(
			"each logarithm is its exponent, and the product is the exponential of its logarithm",
			By(Normalized, a.Simplified(logs, Fwd(LogExp)), ExpLog.At(a.TermAs[Real]("Π_{i∈s} exp(g(i))"))))
	}),
})}
