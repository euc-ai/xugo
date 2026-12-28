// scaling.go — a nonnegative multiple of the logarithm of a
// non-archimedean absolute value is again one.

package ultrametric_log_abs

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// LogAbsScale — for t ≥ 0, t·ν is again the logarithm of a non-archimedean absolute value on the
// field, that of the t-th power of the absolute value: t·ν adds on products as ν does, and scaling
// by t ≥ 0 keeps the bound by the larger of two values.
var LogAbsScale = logAbsScaleThm{family.Add(registry.ProofEntry{
	Name: "LogAbsScale",
	Key:  "prop_41e5678c936d0951",
	Build: UltrametricLogAbs.Law(Statement{
		Binders: "∀t:real.",
		Hypotheses: []string{
			"&0 ≤ t",
		},
		Conclusion: "ultrametric_log_abs(K, λx:A. t * ν(x))",
	},
		func(a *Argument, logAbs UltrametricLogAbsFact[on.K], t *Expr[Real], nonnegative Fact) {
			a.Show(
				"t·ν lives on the field of ν, adds on products and keeps the ultrametric bound",
				UltrametricLogAbs.Intro(
					Case(
						"K is a field",
						By(LogAbsField.Read(logAbs))),
					Case(
						"t·ν adds on products, as ν does",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							given := b.Assume()
							b.Show(
								"t·ν(x·y) = t·(ν(x) + ν(y))",
								ByArith(LogAbsProduct.Read(logAbs).AsFact().At(x, y), given))
						})),
					Case(
						"and t·ν keeps the bound by the larger value, t being nonnegative",
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							y := b.FixAs[A]("y")
							given := b.Assume()
							bound := b.Have(
								"ν(x + y) is at most the larger of ν(x) and ν(y)",
								"ν(x + y) ≤ max(ν(x), ν(y))",
								By(LogAbsUltrametric.Read(logAbs).AsFact().At(x, y), given))
							b.Show(
								"so t·ν(x + y) is at most t times the larger value, which is the larger of t·ν(x) and t·ν(y)",
								ByArith(
									nonnegative,
									bound,
									real_order_ring.LessEqMulLeft.At(
										t,
										b.TermAs[Real]("ν(x + y)"),
										b.TermAs[Real]("max(ν(x), ν(y))"))))
						}))))
		}),
})}
