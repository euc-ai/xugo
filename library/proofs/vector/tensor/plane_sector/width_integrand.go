// width_integrand.go — the integrand of the width: for a finite nonempty set it is continuous in
// the slope, and two sets with one support at every slope of a sector have one width there.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// SectorWidthIntegrandContinuous — the integrand of the width of a finite nonempty set S, its
// support at the slope direction (s, 1) over the denominator 2(1 + s²)√(1 + s²) of the angular mass,
// is continuous in the slope s on the whole line. The support at (s, 1) of a single point is linear
// in s, that of a set with one more point the larger of two continuous functions; the denominator is
// a product of continuous functions and positive, so the quotient is continuous.
var SectorWidthIntegrandContinuous = sectorWidthIntegrandContinuousThm{family.Add(registry.ProofEntry{
	Name: "SectorWidthIntegrandContinuous",
	Key:  "prop_75eac304d8b241d1",
	Build: family.Sections(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "real_continuous_on(𝕌, " +
			"    λs:real. plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The denominator of the angular mass is positive and continuous on the line.
		denominator := ctx.Lemma(
			"(∀s:real. &0 < &2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)) ∧ "+
				"real_continuous_on(𝕌, λs:real. &2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))",
			func(a *Argument) {
				line := a.TermAs[Set[Real]]("𝕌")
				identity := a.TermAs[Fun[Real, Real]]("λx:real. x")
				positive := a.Have(
					"1 + s² is positive",
					"∀s:real. &0 < &1 + s ^ 2",
					Derive(func(b *Argument) {
						b.FixAs[Real]("s")
						b.Show(
							"a square is not negative",
							ByArith())
					}))
				square := a.Have(
					"s ↦ 1 + s² is continuous on the line, a constant plus the identity times itself",
					"real_continuous_on(𝕌, λs:real. &1 + s ^ 2)",
					ByArith(
						real_continuous.ContinuousOnId.At(line),
						real_continuous.ContinuousOnMul.At(identity, identity, line),
						real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&1"), line),
						real_continuous.ContinuousOnAdd.At(
							a.TermAs[Fun[Real, Real]]("λx:real. &1"),
							a.TermAs[Fun[Real, Real]]("λx:real. x * x"),
							line),
						real_continuous.ContinuousOnCongruence.At(
							line,
							a.TermAs[Fun[Real, Real]]("λx:real. &1 + x * x"),
							a.TermAs[Fun[Real, Real]]("λx:real. &1 + x ^ 2"))))
				root := a.Have(
					"the square root is continuous on the positive half-line, where it has a derivative",
					"real_continuous_on({x:real | &0 < x}, real_sqrt)",
					By(
						real_rpow.SqrtDerivative,
						real_derivative.DerivativeContinuousOn.At(
							a.TermAs[Fun[Real, Real]]("real_sqrt"),
							a.TermAs[Fun[Real, Real]]("λx:real. &1 / (&2 * real_sqrt(x))"),
							a.TermAs[Set[Real]]("{x:real | &0 < x}"))))
				rootSquare := a.Have(
					"so s ↦ √(1 + s²) is continuous on the line",
					"real_continuous_on(𝕌, λs:real. real_sqrt(&1 + s ^ 2))",
					By(
						positive,
						square,
						root,
						real_continuous.ContinuousOnCompose.At(
							a.TermAs[Fun[Real, Real]]("real_sqrt"),
							a.TermAs[Fun[Real, Real]]("λs:real. &1 + s ^ 2"),
							line,
							a.TermAs[Set[Real]]("{y:real | &0 < y}")),
						functions.ComposeApply))
				a.Show(
					"the product of 2, 1 + s² and its root is positive and continuous",
					SplitConj(
						Case(
							"each factor is positive",
							Derive(func(b *Argument) {
								s := b.FixAs[Real]("s")
								b.Show(
									"1 + s² and its root are positive",
									ByArith(positive.At(s), real_sqrt.SqrtPos.At(b.TermAs[Real]("&1 + s ^ 2"))))
							})),
						Case(
							"each factor is continuous",
							By(
								rootSquare,
								square,
								real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&2"), line),
								real_continuous.ContinuousOnMul.At(
									a.TermAs[Fun[Real, Real]]("λx:real. &2"),
									a.TermAs[Fun[Real, Real]]("λx:real. &1 + x ^ 2"),
									line),
								real_continuous.ContinuousOnMul.At(
									a.TermAs[Fun[Real, Real]]("λx:real. &2 * (&1 + x ^ 2)"),
									a.TermAs[Fun[Real, Real]]("λx:real. real_sqrt(&1 + x ^ 2)"),
									line)))))
			})
		// The support of a finite nonempty set at the slope direction (s, 1) is continuous in s.
		support := ctx.Lemma(Statement{
			Binders:    "∀S:set(num → real).",
			Hypotheses: []string{"finite(S)", "S ≠ ∅"},
			Conclusion: "real_continuous_on(𝕌, λs:real. plane_support(S, slope_direction(s)))",
		}, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], finite, inhabited Fact) {
			line := a.TermAs[Set[Real]]("𝕌")
			identity := a.TermAs[Fun[Real, Real]]("λx:real. x")
			point := a.Have(
				"the support of a point u at (s, 1) is u(0)·s + u(1), continuous in s",
				"∀u:(num → real). "+
					"    (∀s:real. plane_support({u}, slope_direction(s)) = u(0) * s + u(1)) ∧ "+
					"    real_continuous_on(𝕌, λs:real. plane_support({u}, slope_direction(s)))",
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					temperature := b.Have(
						"at the slope s the support of u is its inner product with (s, 1)",
						"∀s:real. plane_support({u}, slope_direction(s)) = u(0) * s + u(1)",
						Derive(func(c *Argument) {
							c.FixAs[Real]("s")
							direction := c.TermAs[Fun[Nat, Real]]("slope_direction(s)")
							c.Show(
								"the inner product with (s, 1)",
								ByArith(
									At(finite_polyhedra.PointSupport, u, direction),
									finite_polyhedra.PlaneDotCoordinates.At(u, direction),
									SlopeDirectionDef))
						}))
					linear := b.Have(
						"u(0)·s + u(1) is continuous in s",
						"real_continuous_on(𝕌, λs:real. u(0) * s + u(1))",
						By(
							real_continuous.ContinuousOnConst.At(b.TermAs[Real]("u(0)"), line),
							real_continuous.ContinuousOnConst.At(b.TermAs[Real]("u(1)"), line),
							real_continuous.ContinuousOnId.At(line),
							real_continuous.ContinuousOnMul.At(b.TermAs[Fun[Real, Real]]("λx:real. u(0)"), identity, line),
							real_continuous.ContinuousOnAdd.At(
								b.TermAs[Fun[Real, Real]]("λx:real. u(0) * x"),
								b.TermAs[Fun[Real, Real]]("λx:real. u(1)"),
								line)))
					b.Show(
						"so the support of u is continuous in the slope",
						SplitConj(
							Case(
								"its value at each slope",
								By(temperature)),
							Case(
								"is the linear function",
								By(
									temperature,
									linear,
									real_continuous.ContinuousOnCongruence.At(
										line,
										b.TermAs[Fun[Real, Real]]("λs:real. u(0) * s + u(1)"),
										b.TermAs[Fun[Real, Real]]("λs:real. plane_support({u}, slope_direction(s))"))))))
				}))
			property := a.TermAs[Set[Set[Fun[Nat, Real]]]](
				"λU:set(num → real). U ≠ ∅ ⇒ real_continuous_on(𝕌, λs:real. plane_support(U, slope_direction(s)))")
			a.Show(
				"by induction on the finite set, one point added at a time",
				ByInduction(At(finite_set.FiniteInductStrong.Inst[Fun[Nat, Real]](), property), finite, inhabited,
					Case(
						"for the empty set there is nothing to show",
						Basic()),
					Case(
						"with one more point the support is a single point's or the larger of two",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							s := b.FixAs[Set[Fun[Nat, Real]]]("s")
							previous := b.Assume()
							b.Assume()
							next := b.TermAs[Fun[Real, Real]]("λt:real. plane_support(insert(x, s), slope_direction(t))")
							b.Cases(b.TermAs[Bool]("s = ∅"))
							b.When(
								"onto the empty set the new set is the single point x",
								func(c *Argument, empty Fact) {
									single := c.Have(
										"insert(x, s) is {x}",
										"insert(x, s) = {x}",
										BySets(empty))
									c.Show(
										"whose support is continuous",
										Simp(Fwd(single)),
										By(point.At(x)))
								})
							b.Otherwise(
								"onto a nonempty set the support is the larger of the two supports",
								func(c *Argument, nonempty Fact) {
									parts := c.Have(
										"the single point is a finite nonempty set, and the new set is its union with s",
										"finite({x}) ∧ {x} ≠ ∅ ∧ insert(x, s) = {x} ∪ s ∧ finite(s)",
										BySets(previous, finite_set.FiniteSing.At(x)))
									agrees := c.Have(
										"at each slope the new support is the larger of the two",
										Statement{
											Binders:    "∀t:real.",
											Hypotheses: []string{"t ∈ 𝕌"},
											Conclusion: "max(plane_support({x}, slope_direction(t)), plane_support(s, slope_direction(t))) = " +
												"plane_support(insert(x, s), slope_direction(t))",
										},
										Derive(func(d *Argument) {
											d.FixAs[Real]("t")
											d.Assume()
											d.Show(
												"the support of a union is the larger of the two supports",
												By(
													parts,
													nonempty,
													tensor_mean_width.PlaneSupportUnion.At(
														d.TermAs[Set[Fun[Nat, Real]]]("{x}"),
														s,
														d.TermAs[Fun[Nat, Real]]("slope_direction(t)"))))
										}))
									old := c.TermAs[Fun[Real, Real]]("λt:real. plane_support(s, slope_direction(t))")
									single := c.TermAs[Fun[Real, Real]]("λt:real. plane_support({x}, slope_direction(t))")
									larger := c.TermAs[Fun[Real, Real]](
										"λt:real. max(plane_support({x}, slope_direction(t)), plane_support(s, slope_direction(t)))")
									maxContinuous := c.Have(
										"the larger of the two continuous supports is continuous",
										"real_continuous_on(𝕌, "+
											"    λt:real. max(plane_support({x}, slope_direction(t)), plane_support(s, slope_direction(t))))",
										By(nonempty, previous, point.At(x), At(real_continuous.ContinuousOnMax, single, old, line)))
									c.Show(
										"and the new support is that maximum at each slope",
										By(maxContinuous, agrees, real_continuous.ContinuousOnCongruence.At(line, larger, next)))
								})
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[Set[Fun[Nat, Real]]],
			finite, inhabited Fact,
		) {
			line := a.TermAs[Set[Real]]("𝕌")
			mass := a.Conjuncts(
				denominator,
				"the denominator is positive",
				"and continuous")
			positive, continuous := mass[0], mass[1]
			nonzero := a.Have(
				"so it does not vanish",
				"∀s:real. s ∈ 𝕌 ⇒ &2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2) ≠ &0",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					b.Assume()
					b.Show(
						"a positive number is not zero",
						ByArith(positive.At(s)))
				}))
			a.Show(
				"the quotient of the continuous support by the continuous nonzero denominator is continuous",
				By(
					nonzero,
					continuous,
					At(support, S),
					finite,
					inhabited,
					real_continuous.ContinuousOnDiv.At(
						a.TermAs[Fun[Real, Real]]("λs:real. plane_support(S, slope_direction(s))"),
						a.TermAs[Fun[Real, Real]]("λs:real. &2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)"),
						line)))
		})
	}),
})}

// SectorWidthCongruence — two sets whose supports agree at every slope of the sector I have one
// width in I: the two integrands agree at every slope of I, so their integrals agree
// (IntegralCongruence).
var SectorWidthCongruence = sectorWidthCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SectorWidthCongruence",
	Key:  "prop_360fab3f7e5e96e5",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀S T:set(num → real).",
		Hypotheses: []string{
			"∀s:real. " +
				"    min(fst(I), snd(I)) ≤ s ∧ s ≤ max(fst(I), snd(I)) ⇒ " +
				"    plane_support(S, slope_direction(s)) = plane_support(T, slope_direction(s))",
		},
		Conclusion: "sector_width(I, S) = sector_width(I, T)",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], S, T *Expr[Set[Fun[Nat, Real]]], agree Fact) {
		integrands := a.Have(
			"the integrands of the two widths agree across I",
			Statement{
				Binders:    "∀s:real.",
				Hypotheses: []string{"min(fst(I), snd(I)) ≤ s ∧ s ≤ max(fst(I), snd(I))"},
				Conclusion: "plane_support(S, slope_direction(s)) / " +
					"(&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)) = " +
					"plane_support(T, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				between := b.Assume()
				b.Show(
					"the supports agree at the slope s",
					By(between, agree.At(s)))
			}))
		a.Show(
			"so do the integrals of the two widths",
			Unfold(SectorWidthDef),
			By(
				integrands,
				real_integral.IntegralCongruence.At(
					a.TermAs[Fun[Real, Real]](
						"λs:real. plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))"),
					a.TermAs[Fun[Real, Real]](
						"λs:real. plane_support(T, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2))"),
					a.TermAs[Real]("fst(I)"),
					a.TermAs[Real]("snd(I)"))))
	}),
})}
