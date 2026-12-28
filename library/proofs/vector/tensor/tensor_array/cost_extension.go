package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestOnOfUniformBound — a uniform upper bound on the charge of T
// relative to a distinct test U forces T to be admissible.
// Otherwise change the cost at that test alone to exceed the bound by one.
var WindowTestOnOfUniformBound = windowTestOnOfUniformBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowTestOnOfUniformBound",
	Key:  "prop_4448ef8ac05c64bf",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T U:window_test. " +
			"∀y:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"U ≠ T",
			"∀D:(window_test → real). window_zero_cost(H, K, Θ, V, D) ⇒ D(T) - D(U) ≤ y",
		},
		Conclusion: "window_test_on(K, Θ, T)",
		Abbrev: Abbrev{
			{Name: "excess", Text: "C(U) + y + &1"},
			{Name: "change", Text: "λX:window_test. COND(X = T, «excess», C(X))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		extension := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀C D:(window_test → real).",
			Hypotheses: []string{
				"window_zero_cost(H, K, Θ, V, C)",
				"∀T:window_test. window_test_on(K, Θ, T) ⇒ D(T) = C(T)",
			},
			Conclusion: "window_zero_cost(H, K, Θ, V, D)",
		}, func(
			a *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C, D *Arrow[WindowTest, Real],
			cost, agree Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(cost, window_product_formula.WindowZeroCostDef),
				"adelic comparison",
				"homogeneity of the price",
				"the host field",
				"realization at every prime",
				"the cost scales with the test",
				"geometric approximation by sensors")
			a.Show(
				"every clause reads the cost only on admissible tests",
				Unfold(window_product_formula.WindowZeroCostDef),
				SplitConjAll(
					Case(
						"keep the adelic comparison",
						By(laws[0])),
					Case(
						"the price remains homogeneous",
						By(laws[1])),
					Case(
						"the field is unchanged",
						By(laws[2])),
					Case(
						"the same systems realize the new cost",
						By(laws[3], agree)),
					Case(
						"scaled tests are admissible too",
						By(laws[4], agree, window_product_formula.WindowTestScaleOn)),
					Case(
						"the same sensors approximate the new cost",
						Derive(func(b *Argument) {
							b.FixAs[WindowTest]("T")
							b.Do(StripQuant())
							inputs := b.Assume()
							equal := b.Have(
								"both costs agree on the test of these sensors",
								"D(T) = C(T)",
								By(agree, inputs))
							b.Show(
								"retain the threshold of the original approximation",
								equal.Rw(),
								By(laws[5], inputs))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			T, U *Expr[WindowTest],
			y *Expr[Real],
			cost, distinct, bound Fact,
		) {
			outside := a.SupposeNot()
			agree := a.Have(
				"changing the charge of T leaves all admissible tests alone",
				"∀X:window_test. window_test_on(K, Θ, X) ⇒ «change»(X) = C(X)",
				By(outside))
			replacement := a.TermAs[Fun[WindowTest, Real]]("«change»")
			valid := a.Have(
				"the modified function is another zero-scale cost",
				"window_zero_cost(H, K, Θ, V, «change»)",
				By(cost, agree, At(extension, H, K, Θ, V, C, replacement)))
			a.Show(
				"the new charge exceeds the bound by one",
				ByArith(distinct, valid, bound.At(replacement)))
		})
	}),
})}
