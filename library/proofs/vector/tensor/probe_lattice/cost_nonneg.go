// cost_nonneg.go — the cost of a reading is at least zero.
//
// Every context supplies every probe at a constant argument.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeCostNonneg — the cost of a reading is at least zero. Moving the probe by (0, t), the cost
// is a convex function of t (ProbeTranslateCostConvex) that vanishes at and below some height a
// (ProbeLowCostZero). Where a is at least 0 the cost vanishes at 0; where a lies below 0 the cost
// vanishes at a − 1 and at a, and a convex function does not fall after a rise
// (ConvexNoFallAfterRise), so it is at least zero at 0. At t = 0 the moved probe is the probe itself.
var ProbeCostNonneg = probeCostNonnegThm{family.Add(registry.ProofEntry{
	Name:    "ProbeCostNonneg",
	Key:     "prop_f6e2825de6ff0c5a",
	Reading: "The cost of a reading in a context is at least zero.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "&0 ≤ probe_cost(K, p, C, F, f)",
		Abbrev: Abbrev{
			// The cost of the reading at the probe moved by (0, t), as a function of t.
			{Name: "cost", Text: "λt:real. probe_cost(K, p, C, probe_translate(F, depth_site(t)), f)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument Fact,
	) {
		a, zeroBelow := arg.UnpackAs[Real](
			GroupPremises(functional, context, probe, argument, At(ProbeLowCostZero, K, ν, p, X, I, C, F, f)),
			"a")
		convex := arg.Have(
			"the cost at the probe moved by (0, t) is a convex function of t",
			"real_convex_on(𝕌, «cost»)",
			By(functional, context, probe, argument, At(ProbeTranslateCostConvex, K, ν, p, X, I, C, F, f)))
		atOrigin := arg.Have(
			"the cost at the probe moved by (0, 0) is at least zero",
			"&0 ≤ probe_cost(K, p, C, probe_translate(F, depth_site(&0)), f)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("a < &0"))
				b.When(
					"a lies below 0: the cost vanishes at a − 1 and at a, and does not fall after",
					func(c *Argument, below Fact) {
						before := c.TermAs[Real]("a - &1")
						origin := c.TermAs[Real]("&0")
						c.Show(
							"so the cost at 0 is at least the cost at a, which is zero",
							ByArith(
								below,
								zeroBelow.At(before),
								zeroBelow.At(a),
								convex,
								set_basic.InUniv.At(before),
								set_basic.InUniv.At(origin),
								real_convex.ConvexNoFallAfterRise.At(
									c.TermAs[Fun[Real, Real]]("«cost»"),
									c.TermAs[Set[Real]]("𝕌"),
									before,
									a,
									origin)))
					})
				b.Otherwise(
					"a is at least 0: the cost vanishes at 0",
					func(c *Argument, notBelow Fact) {
						c.Show(
							"0 lies at or below a",
							ByArith(notBelow, zeroBelow.At(c.TermAs[Real]("&0"))))
					})
			}))
		arg.Show(
			"and the probe moved by (0, 0) is the probe itself",
			By(Normalized, atOrigin, At(ProbeTranslateOrigin, F)))
	}),
})}

// ProbeConstantSupplied — every context supplies every probe at a constant argument c, a letter of the
// port's group: an extension E of the context is a context, in which the reading at the constant
// costs nothing (cone_probe.ProbeConstantCost).
var ProbeConstantSupplied = probeConstantSuppliedThm{family.Add(registry.ProofEntry{
	Name:    "ProbeConstantSupplied",
	Key:     "prop_7f10a73880ac55b2",
	Reading: "Every context supplies every probe at a constant argument.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀c:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"c ∈ X.carrier",
		},
		Conclusion: "probe_supplied(K, ν, p, C, F, λx:(num → num). c)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		c *Expr[Nat],
		functional, probe, letter Fact,
	) {
		a.Do(Unfold(ProbeSuppliedDef))
		E := a.FixAs[ConeContext[A]]("E")
		a.FixAs[Fun[Nat, Nat]]("u")
		extension := a.Assume()
		extended := a.Have(
			"an extension of C is a context",
			"cone_context_on(K, ν, E)",
			By(extension, cone_context.ConeExtensionContext))
		a.Show(
			"where the reading at the constant costs nothing",
			By(functional, extended, probe, letter, At(cone_probe.ProbeConstantCost, K, ν, p, X, I, E, F, c)))
	}),
})}
