package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var BitwiseArithmeticGates = bitwiseArithmeticGatesThm{family.Add(registry.ProofEntry{
	Name: "BitwiseArithmeticGates",
	Key:  "prop_b701f987dd496efa",
	Reading: "Fixed-width addition, subtraction, comparison, equality, selection " +
		"and conjunction each fit within 256(w+1) binary Boolean gates at width w.",
	Deps: []registry.EntryLike{
		DiagonalScale,
	},
	Build: family.Card(Statement{
		Binders: "∀w:num.",
		Hypotheses: []string{
			"0 < w",
		},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. bit_value(rem(x, 2 ^ w) < div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. bit_value(rem(x, 2 ^ w) = div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. word_and(rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w + 1, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. COND(word_bit(2 * w, x), rem(x, 2 ^ w), rem(div(x, 2 ^ w), 2 ^ w)))",
	},
		"Propagate carries and borrows bit by bit. Use the final borrow for comparison and flip "+
			"the sign bit first for signed inputs. Reduce exclusive-or differences for equality. "+
			"Translate the basic gates into DiagonalScale and check ranges at each application."),
})}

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
