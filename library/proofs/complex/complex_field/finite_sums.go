// finite_sums.go — products of finite complex sums: the product of two sums
// is the sum, over the pairs of indices, of the products of their terms.

package complex_field

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SumTimesSum — the product of two finite sums of complex numbers is the sum,
// over the pairs of indices, of the products of their terms.
var SumTimesSum = sumTimesSumThm{family.Add(registry.ProofEntry{
	Name: "SumTimesSum",
	Key:  "prop_4d07995a4f12d6ab",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀f:(A → complex). ∀g:(B → complex).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
		},
		Conclusion: "module_sum(complex_add, &0, S, f) * module_sum(complex_add, &0, T, g) = " +
			"module_sum(complex_add, &0, set_cross(S, T), λp:prod(A, B). f(fst(p)) * g(snd(p)))",
	},
		func(
			a *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			f *Arrow[A, Complex],
			g *Arrow[B, Complex],
			finiteS, finiteT Fact,
		) {
			complexRing := comm_ring.RingOn.Read(CommRingOn)
			outer := a.Have(
				"the second sum comes into the first",
				"module_sum(complex_add, &0, S, f) * module_sum(complex_add, &0, T, g) = "+
					"module_sum(complex_add, &0, S, λx:A. f(x) * module_sum(complex_add, &0, T, g))",
				By(
					finiteS,
					ring.RightDistribSumOn.Read(complexRing).AsFact().At(
						S,
						a.TermAs[Complex]("module_sum(complex_add, &0, T, g)"),
						f),
					set_basic.InUniv),
			)
			inner := a.Have(
				"and each term f(x) into the second",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ S",
					},
					Conclusion: "(λx:A. f(x) * module_sum(complex_add, &0, T, g))(x) = " +
						"(λx:A. module_sum(complex_add, &0, T, λy:B. f(x) * g(y)))(x)",
				},
				By(finiteT, set_basic.InUniv, Where(ring.LeftDistribSumOn.Read(complexRing), "F", g).Where("s", T)),
			)
			double := a.Have(
				"so the product is a double sum",
				"module_sum(complex_add, &0, S, λx:A. f(x) * module_sum(complex_add, &0, T, g)) = "+
					"module_sum(complex_add, &0, S, λx:A. module_sum(complex_add, &0, T, λy:B. f(x) * g(y)))",
				By(
					inner,
					Where(finite_sum.ModuleSumCongruence, "s", S).Where(
						"F",
						a.TermAs[Fun[A, Complex]]("λx:A. f(x) * module_sum(complex_add, &0, T, g)")).Where(
						"G",
						a.TermAs[Fun[A, Complex]]("λx:A. module_sum(complex_add, &0, T, λy:B. f(x) * g(y))"))),
			)
			pairs := a.Have(
				"and a double sum is a sum over pairs",
				"module_sum(complex_add, &0, S, λx:A. module_sum(complex_add, &0, T, λy:B. f(x) * g(y))) = "+
					"module_sum(complex_add, &0, set_cross(S, T), λp:prod(A, B). f(fst(p)) * g(snd(p)))",
				BySets(
					Normalized,
					finiteS,
					finiteT,
					At(
						finite_sum.ModuleSumCross.Read(comm_ring.AddMonoidOn.Read(CommRingOn)),
						S,
						T,
						a.TermAs[Fun2[A, B, Complex]]("λx:A. λy:B. f(x) * g(y)"))),
			)
			a.Show(
				"chain the three equations",
				By(outer, double, pairs),
			)
		}),
})}
