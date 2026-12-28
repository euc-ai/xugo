// closure.go — one more closure property of the integers inside ℝ: a finite sum of integers is
// an integer.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerClosedUnderSum — a finite sum of integers is an integer: each term is the image of its
// integer part, so the sum is the image of the integer sum of those parts.
var IntegerClosedUnderSum = integerClosedUnderSumThm{family.Add(registry.ProofEntry{
	Name: "IntegerClosedUnderSum",
	Key:  "prop_6bd0cd9912640b5f",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀f:(A → real).",
		Hypotheses: []string{
			"finite(s)",
			"∀x:A. x ∈ s ⇒ integer(f(x))",
		},
		Conclusion: "integer(Σ_{x∈s} f(x))",
	},
		func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Real], finite, integers Fact) {
			parts := a.Have(
				"each term is the image of its integer part",
				"∀x:A. x ∈ s ⇒ real_of_int(int_of_real(f(x))) = f(x)",
				By(integers, IntOfRealMembership))
			a.Show(
				"so the sum is the image of the integer sum of the integer parts",
				By(
					Normalized,
					finite,
					parts,
					real_sum.Congruence.At(s, a.TermAs[Fun[A, Real]]("λx:A. real_of_int(int_of_real(f(x)))"), f),
					IntSumBridge.At(s, a.TermAs[Fun[A, Int]]("λx:A. int_of_real(f(x))")),
					RepresentativeIsInteger.At(a.TermAs[Int]("Σ_{x∈s} int_of_real(f(x))"))))
		}),
})}
