package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/registry"
)

// QuantileSeparator — ExplicitSeparator with the test and the key reader written
// out: for 2a ≤ Q and 4Q ≤ 2^b, 4096·b quantile rounds in fields of w bits give
// the separator of compression factor a with clusters of at most
// K = 1025^(4096b)(4Q + 1) vertices. QuantileRounds at 4096·b rounds certifies
// the clusters, and their invariants give the scheme (SchemeFromRounds).
var QuantileSeparator = quantileSeparatorThm{family.Add(registry.ProofEntry{
	Name: "QuantileSeparator",
	Key:  "prop_397a68c3511686dc",
	Reading: "For 2a ≤ Q and 4Q ≤ 2^b, 4096·b quantile rounds in fields of w bits give the separator " +
		"with clusters of at most K = 1025^(4096b)(4Q + 1) vertices, its test and key reader explicit.",
	Build: family.Theorem(Statement{
		Binders: "∀a Q b w M:num.",
		Hypotheses: []string{
			"0 < b",
			"2 * a ≤ Q",
			"4 * Q ≤ 2 ^ b",
			"4 * (M + 2) * «K» ≤ 2 ^ w",
		},
		Conclusion: "port_scheme(a, " +
			"    «K», " +
			"    M, " +
			"    2 ^ (7177 * w * (4096 * b)), " +
			"    port_rounds_test(Q, w, 4096 * b), " +
			"    port_rounds_key(w, 4096 * b))",
	}, func(arg *Argument, a, Q, b, w, M *Expr[Nat], positive, half, room, fits Fact) {
		n := arg.TermAs[Nat]("4096 * b")
		rounds := arg.Have(
			"4096·b is positive, and fields of w bits hold the loads up to K = 1025^(4096b)(1 + 4Q)",
			"0 < 4096 * b ∧ 4 * (M + 2) * (1025 ^ (4096 * b) * (1 + 4 * Q)) ≤ 2 ^ w",
			ByArith(positive, fits))
		arg.Show(
			"QuantileRounds at 4096·b rounds certifies the invariants, which give the scheme",
			By(
				half,
				room,
				rounds,
				At(QuantileRounds, Q, w, n, M),
				certified_separator.SchemeFromRounds.At(
					a,
					Q,
					b,
					M,
					arg.TermAs[Nat]("2 ^ (7177 * w * (4096 * b))"),
					arg.TermAs[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]](
						"port_rounds_test(Q, w, 4096 * b)"),
					arg.TermAs[Fun[Nat, Nat]]("port_rounds_key(w, 4096 * b)"))))
	}),
})}
