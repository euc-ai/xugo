package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTapSystem — at a fixed place and scale a single member of the
// comparison population reads every admissible body of taps and masks
// over the chosen slopes. In particular, moving the masks to the floor
// does not require choosing another system.
var WindowTapSystem = windowTapSystemThm{family.Add(registry.ProofEntry{
	Name: "WindowTapSystem",
	Key:  "prop_3fe9b4fb54f6622c",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ Θ₀:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀p:num. " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"Θ₀ ⊆ Θ",
			"countable(Θ₀)",
			"&0 < κ",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "∃Z:(num → window_system(num)). " +
			"    rescaled_limit_system(H, p, λb:num. κ / &b, V, Z) ∧ " +
			"    window_system_induces(K, P, rescaled_system(V, Z)) ∧ " +
			"    (∀T:window_test. " +
			"        window_test_on(K, Θ₀, T) ∧ T.windows = 0 ⇒ window_test_value(V, Z, T) = C(T))",
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ, Θ0 *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			κ *Expr[Real],
			p *Expr[Nat],
			P *Expr[Set[Complex]],
			cost, subset, countable, positive, prime, above Fact,
		) {
			_, _, comparison := a.Obtain2(
				"compare the given cost at scale κ on the chosen slopes",
				"∃Ω:(set(complex) → set(num → window_system(num))). "+
					"∃E:(set(complex) → ((num → window_system(num)) → real) → real). "+
					"    window_comparison(H, K, Θ₀, V, C, κ, Ω, E)",
				By(WindowZeroCostComparison.At(H, K, Θ, Θ0, V, C), cost, subset, countable, positive))
			laws := a.Conjuncts(
				a.Unfolded(comparison, WindowComparisonDef),
				"the population at each prime and the tests its members read",
				"the bound on weighted loss across primes")
			atPlace := laws[0].At(p, P)
			inhabited := a.Have(
				"the comparison population above p at P is nonempty",
				"Ω(P) ≠ ∅",
				By(atPlace, prime, above))
			Z, member := a.Obtain(
				"choose one system before specifying the test",
				"∃Z:(num → window_system(num)). Z ∈ Ω(P)",
				BySets(inhabited))
			a.Show(
				"every member induces P and reads every test without windows at its cost",
				Witness(Z),
				By(atPlace, prime, above, member))
		}),
})}
