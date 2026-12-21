package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var RecordArithmetic = recordArithmeticThm{family.Add(registry.ProofEntry{
	Name: "RecordArithmetic",
	Key:  "prop_f345c2a510fe1b26",
	Reading: "Fixed-width fields, array folds, population counts and indexed record " +
		"selection have explicit evaluation and gate bounds in the finite gate language.",
	Deps: []registry.EntryLike{
		DiagonalScale,
		BitwiseArithmeticGates,
	},
	Build: family.Card(Statement{
		Binders: "∀w b:num.",
		Hypotheses: []string{
			"0 < w",
		},
		Conclusion: "diag_program(b + w * 2 ^ b, " +
			"    w, " +
			"    (2 ^ b - 1) * (256 * (w + 1)), " +
			"    λx:num. rem(div(x, 2 ^ (b + w * rem(x, 2 ^ b))), 2 ^ w)) ∧ " +
			"(∀m:num. " +
			"    m < 2 ^ w ∧ 0 < m ⇒ " +
			"    diag_program(m, w, m * 256 * (w + 1), λx:num. card({i:num | i < m ∧ word_bit(i, x)})))",
	},
		"Slice consecutive fields by wiring. Induct on prefix length for folds and "+
			"on address bits for selection. Combine the BitwiseArithmeticGates costs. "+
			"Verify the empty array, unused addresses and signed ranges separately."),
})}
