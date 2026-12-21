package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_scale"
	"github.com/euc-ai/xugo/library/registry"
)

var GrowingTables = growingTablesThm{family.Add(registry.ProofEntry{
	Name: "GrowingTables",
	Key:  "prop_2e2ffc68ba7b76e2",
	Reading: "Growing separator tables admit explicit contraction and round " +
		"parameters, representative keys and bounded fields for local tests.",
	Deps: []registry.EntryLike{
		CertifiedSeparator,
		SeparatorRound,
		diagonal_scale.DiagonalScale,
		HeavyStarChoice,
		SeparatorProgress,
	},
	Build: family.Card(Statement{
		Binders: "∀a Q b:num.",
		Hypotheses: []string{
			"0 < Q",
			"2 * a ≤ Q",
			"4 * Q ≤ 2 ^ b",
		},
		Conclusion: "∃e:num. " +
			"∀M:num. " +
			"∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"    port_scheme(a, 1025 ^ (4096 * b) * (4 * Q + 1), M, (M + 2) ^ e, t, r)",
	},
		"Retain the defect Kk in each round. Count the 3074 quantile, load and key statistics "+
			"from SeparatorRound and multiply by the number of rounds, table length and encoding "+
			"cost. Check the range of intermediate accumulators before compiling lookups."),
})}

var FastSeparator = fastSeparatorThm{family.Add(registry.ProofEntry{
	Name: "FastSeparator",
	Key:  "prop_92be681840f7ec43",
	Reading: "The second-stage separator, representative key and radius-one check have " +
		"uniform encodings of width at most B(1000) and evaluation cost at most B(10^100).",
	Deps: []registry.EntryLike{
		GrowingTables,
		diagonal_scale.BitwiseArithmeticGates,
		diagonal_scale.DiagonalScale,
		diagonal_scale.RecordArithmetic,
	},
	Build: family.Card(
		"∃N:num. ∀T M:num. "+
			"    N ≤ T ∧ 0 < M ∧ M ≤ 2 ^ diag_budget(T, 1) ⇒ "+
			"    ∃d K:num. ∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃r:(num → num). "+
			"        0 < d ∧ "+
			"        M ≤ 2 ^ d ∧ "+
			"        10 * d + 8 ≤ diag_budget(T, 1000) ∧ "+
			"        K ≤ diag_budget(T, 10 ^ 8) ∧ "+
			"        port_scheme(diag_budget(T, 1), K, M, 2 ^ d, t, r) ∧ "+
			"        diag_program(d, d, diag_budget(T, 10 ^ 100), r) ∧ "+
			"        (∃g:(num → num). "+
			"            diag_program(10 * d + 8, 1, diag_budget(T, 10 ^ 100), g) ∧ "+
			"            (∀p z:num. ∀u v w:(num → num). "+
			"                p < M ∧ "+
			"                z < 2 ^ d ∧ "+
			"                (∀i:num. i < 4 ⇒ u(i) < 4 ∧ v(i) < M ∧ w(i) < 2 ^ d) ∧ "+
			"                (∀i:num. 4 ≤ i ⇒ u(i) = 0 ∧ v(i) = 0 ∧ w(i) = 0) ⇒ "+
			"                g(port_test_input(d, p, z, u, v, w)) = bit_value(t(p, z, u, v, w))))",
		"Compile the fields of GrowingTables into key extraction, comparisons, accumulation and tests. "+
			"Multiply BitwiseArithmeticGates costs by the operation counts. Include decoding, counting and "+
			"selection via RecordArithmetic. Verify that the local bit table agrees with every integer test."),
})}
