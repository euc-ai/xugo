// number_label_injective.go — the label of a number determines the number.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// NumberLabelInjective — the label of a number reads the number at the index 0, so two numbers with
// one label are equal.
var NumberLabelInjective = numberLabelInjectiveThm{family.Add(registry.ProofEntry{
	Name: "NumberLabelInjective",
	Key:  "prop_9ad5c8a3b89df1d9",
	Build: family.Theorem(Statement{
		Binders: "∀a b:num.",
		Hypotheses: []string{
			"number_label(a) = number_label(b)",
		},
		Conclusion: "a = b",
	}, func(arg *Argument, a, b *Expr[Nat], sameLabel Fact) {
		atZero := arg.Have(
			"the two labels agree at the index 0",
			"number_label(a, 0) = number_label(b, 0)",
			By(Normalized, sameLabel))
		arg.Show(
			"where they read a and b",
			By(Normalized, atZero, NumberLabelDef))
	}),
})}
