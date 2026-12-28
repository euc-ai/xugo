package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestBareValue reduces a test without masks or windows to its body.
var WindowTestBareValue = windowTestBareValueThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBareValue",
	Key:  "prop_ff9782d557711542",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test.",
		Hypotheses: []string{
			"T.masks = 0",
			"T.windows = 0",
		},
		Conclusion: "window_test_values(V, Z, T) = " +
			"λz:prod(num, D). " +
			"    cone_value(window_field(rescaled_system(V, Z), z), " +
			"        window_price(rescaled_system(V, Z), z), " +
			"        window_test_body(window_field(rescaled_system(V, Z), z), T))",
	},
		func(
			a *Argument,
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[D]],
			T *Expr[WindowTest],
			masks, windows Fact,
		) {
			length := a.Have(
				"There are no reading probes",
				"T.masks + T.windows = 0",
				ByArith(masks, windows))
			a.Do(Simp(
				Fwd(window_product_formula.WindowTestValuesDef),
				Fwd(length),
				Fwd(probe_lattice.ProbeListCostDef),
				Fwd(probe_lattice.ProbeListAttachDef),
				Fwd(real_sum.BelowClauses)))
			a.Show(
				"The value of the initial context cancels in the empty list cost",
				ByArith())
		}),
})}

// WindowZeroCostRealization chooses one system over two for all admissible tests.
// Its limit order therefore compares readings on any of the frames together.
var WindowZeroCostRealization = windowZeroCostRealizationThm{family.Add(registry.ProofEntry{
	Name: "WindowZeroCostRealization",
	Key:  "prop_a7d3a05e227cc3cb",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
		},
		Conclusion: "∃t:(num → real). ∃Z:(num → window_system(num)). " +
			"    rescaled_limit_system(H, 2, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    probe_limit_system(rescaled_system(V, Z).filter, " +
			"        window_field(rescaled_system(V, Z)), " +
			"        window_valuation(rescaled_system(V, Z)), " +
			"        window_price(rescaled_system(V, Z))) ∧ " +
			"    (∀T:window_test. " +
			"        window_test_on(K, Θ, T) ⇒ " +
			"        ultra_equal(rescaled_system(V, Z).filter, " +
			"            window_test_values(V, Z, T), " +
			"            λz:prod(num, num). C(T)))",
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			cost Fact,
		) {
			conditions := a.Conjuncts(
				a.Unfolded(cost, window_product_formula.WindowZeroCostDef),
				"Adelic comparison",
				"Homogeneity",
				"The host field",
				"Realization at every prime",
				"Scaling",
				"Geometric approximation")
			two := a.TermAs[Nat]("2")
			P, above := a.ObtainAs[Set[Complex]](
				"Choose a prime above two",
				"∃P:set(complex). P ∈ nf_above(K, 2)",
				BySets(conditions[2], nat_prime.PrimeTwo, number_field_places.PrimesAboveNonempty.At(K, two)))
			t, Z, system := a.Obtain2As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]]](
				"Take one system realizing the costs of all tests",
				"∃t:(num → real). ∃Z:(num → window_system(num)). "+
					"    rescaled_limit_system(H, 2, t, V, Z) ∧ "+
					"    rescaled_scale(V, t, &0) ∧ "+
					"    window_system_induces(K, P₀, rescaled_system(V, Z)) ∧ "+
					"    (∀T:window_test. "+
					"        window_test_on(K, Θ, T) ⇒ "+
					"        ultra_equal(rescaled_system(V, Z).filter, "+
					"            window_test_values(V, Z, T), "+
					"            λz:prod(num, num). C(T)))",

				By(conditions[3].At(two, P), above, nat_prime.PrimeTwo))

			S := a.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z₀)")
			on := a.Have(
				"Rescaling gives a window system",
				"window_system_on(H, 2, rescaled_system(V, Z₀))",
				By(system, tensor_window.RescaledSystemOn.At(H, two, t, V, Z)))
			a.Show(
				"The same system realizes the costs in the order on probe values",
				Witness(t),
				Witness(Z),
				By(system, on, tensor_window.WindowSystemLimit.At(H, two, S)))
		}),
})}
