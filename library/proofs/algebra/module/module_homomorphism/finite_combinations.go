// finite_combinations.go — a finite combination of homomorphisms with
// scalar coefficients is a homomorphism.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// HomFiniteCombination — a finite combination Σ w(i)·f(i) of linear maps
// with scalar coefficients is linear: each term is a scalar multiple of a
// linear map (HomScalarMultiple) and a finite sum of linear maps is linear
// (HomFiniteSum).
var HomFiniteCombination = homFiniteCombinationThm{family.Add(registry.ProofEntry{
	Name: "HomFiniteCombination",
	Key:  "prop_3419cec49b04d3fc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀S:module_ops(B,D). " +
			"∀T:module_ops(B,E). " +
			"∀J:set(I). " +
			"∀w:(I→B). " +
			"∀f:(I→D→E).",
		Hypotheses: []string{
			"module_on(R,S)",
			"module_on(R,T)",
			"finite(J)",
			"∀i:I. i∈J ⇒ w(i)∈R.carrier ∧ module_homomorphism(R,S,T,f(i))",
		},
		Conclusion: "module_homomorphism(R,S,T,«combination»)",
		Abbrev: Abbrev{
			{Name: "term", Text: "λi:I. λx:D. T.smul(w(i),f(i,x))"},
			{Name: "row", Text: "λx:D. λi:I. «term»(i,x)"},
			{Name: "combination", Text: "λx:D. module_sum(T.add,T.zero,J,«row»(x))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		S *Expr[ModuleOps[B, D]],
		T *Expr[ModuleOps[B, E]],
		J *Expr[Set[I]],
		w *Arrow[I, B],
		f *Arrow2[I, D, E],
		source, target, finite, terms Fact,
	) {
		scaled := b.Have(
			"each term is a scalar multiple of a linear map",
			"∀i:I. i∈J ⇒ module_homomorphism(R,S,T,«term»(i))",
			Derive(func(c *Argument) {
				i := c.FixAs[I]("i")
				c.Show(
					"a scalar multiple of a linear map is linear",
					By(c.Assume(), terms.At(i), HomScalarMultiple.At(R, S, T, c.TermAs[Fun[D, E]]("f(i)"), w.Apply(i))))
			}))
		b.Show(
			"a finite sum of linear maps is linear",
			By(source, target, finite, scaled, HomFiniteSum.At(R, S, T, J, b.TermAs[Fun2[I, D, E]]("«term»"))))
	}),
})}
