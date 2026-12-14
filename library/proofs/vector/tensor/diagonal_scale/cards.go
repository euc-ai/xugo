package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/dag"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalScale = diagonalScaleThm{family.Add(registry.ProofEntry{
	Name: "DiagonalScale",
	Key:  "prop_77bffa01dc376146",
	Reading: "The diagonal construction has a common scale and well-founded finite " +
		"gate evaluation. For fixed inputs the gate table has a unique output trace.",
	Deps: []registry.EntryLike{
		dag.DagWellfounded,
		dag.DagSinkExists,
		dag.DagSubrelation,
		dag.AncestorsClosed,
		dag.DagOn,
	},
	Build: family.Card(Statement{
		Binders: "∀m n:num. ∀l r:(num → num). ∀g:(num → bool → bool → bool). ∀x:(num → bool).",
		Hypotheses: []string{
			"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i",
		},
		Conclusion: "dag_on({i:num | i < m + n}, " +
			"    λi:num. λj:num. m ≤ j ∧ j < m + n ∧ (l(j) = i ∨ r(j) = i)) ∧ " +
			"(∃y:(num → bool). " +
			"    diag_gates(m, n, l, r, g, x, y) ∧ " +
			"    (∀z:(num → bool). diag_gates(m, n, l, r, g, x, z) ⇒ y = z)) ∧ " +
			"(∀a:num. " +
			"    10 ^ 5000 ≤ a ⇒ ∃M:num. ∀T:num. M ≤ T ⇒ ∃k L N D:num. diagonal_scale_at(a, T, k, L, N, D))",
	},
		"A59 · §4 · Tensor/Diagonal/Scale. Fix far ≥ 10^5000 and take T > far with T^far < B(1). Set "+
			"B(i) = 2^(iT), n = B(10^1000), L = B(10^6), N = 2^L and D = N². Use n slots per cable and T "+
			"rounds. Orient gates toward their users and induct over predecessors. Use A53 for contractions."),
})}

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
		"A80 · §4 · Tensor/Diagonal/HostCodec. Propagate carries and borrows bit "+
			"by bit. Use the final borrow for comparison and flip the sign bit first "+
			"for signed inputs. Reduce exclusive-or differences for equality. "+
			"Translate the basic gates into A59 and check ranges at each application."),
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
		"A90 · §4 · Tensor/Diagonal/HostCodec. Slice consecutive fields by wiring. Induct "+
			"on prefix length for folds and on address bits for selection. Combine the A80 "+
			"costs. Verify the empty array, unused addresses and signed ranges separately."),
})}
