package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// The limit: the integral A of the level weight over the half-line, and the two rates
// it gives the state count, log D(h) ≤ 2√A·√h + log 2 above and (2 − 6ε)·√A·√h below,
// which together are EnergyRates. The partition-function bounds they rest on are in
// energy_rates.go.

// LevelIntegralMonotone — the integral of the level weight log(1 + exp(−t)) from 0 grows
// with its upper end: the weight is continuous and positive.
var LevelIntegralMonotone = levelIntegralMonotoneThm{family.Add(registry.ProofEntry{
	Name: "LevelIntegralMonotone",
	Key:  "prop_c74644ca597f7dfd",
	Build: family.Theorem(Statement{
		Binders:    "∀x y:real.",
		Hypotheses: []string{"&0 ≤ x", "x ≤ y"},
		Conclusion: "real_integral(λt:real. log(&1 + exp(-t)), &0, x) ≤ " +
			"real_integral(λt:real. log(&1 + exp(-t)), &0, y)",
	}, func(a *Argument, x, y *Expr[Real], start, ordered Fact) {
		levels := a.Conjuncts(
			LevelWeight,
			"the level weight is continuous",
			"the level weight decreases",
			"the level weight lies between 0 and exp(−x)")
		continuous, bounded := levels[0], levels[2]
		a.Show(
			"the weight is continuous from 0 to y and positive beyond x",
			By(
				start,
				ordered,
				a.Have(
					"the weight is continuous from 0 to y",
					"real_continuous_on(⟦&0, y⟧, λt:real. log(&1 + exp(-t)))",
					BySets(
						continuous,
						At(
							real_continuous.ContinuousOnSubset,
							a.TermAs[Fun[Real, Real]]("λt:real. log(&1 + exp(-t))"),
							a.TermAs[Set[Real]]("𝕌"),
							a.TermAs[Set[Real]]("⟦&0, y⟧")))),
				a.Have(
					"the weight is positive between x and y",
					"∀t:real. x ≤ t ∧ t ≤ y ⇒ &0 ≤ log(&1 + exp(-t))",
					Derive(func(d *Argument) {
						t := d.FixAs[Real]("t")
						d.Assume()
						d.Show(
							"the weight is positive",
							ByArith(bounded.At(t)))
					})),
				At(
					real_integral.IntegralUpperEndMonotone,
					a.TermAs[Fun[Real, Real]]("λt:real. log(&1 + exp(-t))"),
					a.TermAs[Real]("&0"),
					x,
					y)))
	}),
})}

// LevelIntegralLimit — the integrals of the level weight log(1 + exp(−x)) from 0 to n
// tend to A, its integral over the positive half-line, and every integral from 0 to
// x ≥ 0 is at most A. Cut off at n the weight is continuous on [0, n] and zero off it,
// so its Lebesgue integral is the Riemann integral to n; the cut-offs increase to the
// weight on the half-line and are dominated by 4/(1 + x²), since exp(x) ≥ (1 + x/2)²,
// so dominated convergence moves the limit inside. The integrals grow with their upper
// end, so the limit bounds each of them.
var LevelIntegralLimit = levelIntegralLimitThm{family.Add(registry.ProofEntry{
	Name: "LevelIntegralLimit",
	Key:  "prop_554e091b61a76e6",
	Build: family.Theorem(Statement{
		Conclusion: "(λn:num. real_integral(λx:real. log(&1 + exp(-x)), &0, &n)) ⟶ «A» ∧ " +
			"(∀x:real. &0 ≤ x ⇒ real_integral(λt:real. log(&1 + exp(-t)), &0, x) ≤ «A»)",
		Abbrev: Abbrev{
			{Name: "A", Text: "lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))"},
			{Name: "cut", Text: "λn:num. λx:real. COND(&0 ≤ x ∧ x ≤ &n, log(&1 + exp(-x)), &0)"},
			{Name: "half", Text: "λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0)"},
			{Name: "lebesgueSets", Text: "{s:set(real) | lebesgue_measurable(s)}"},
		},
	}, func(a *Argument) {
		weight := a.TermAs[Fun[Real, Real]]("λx:real. log(&1 + exp(-x))")
		levels := a.Conjuncts(
			LevelWeight,
			"the level weight is continuous",
			"the level weight decreases",
			"the level weight lies between 0 and exp(−x)")
		continuous, bounded := levels[0], levels[2]
		cutIntegrals := a.Have(
			"cut off at n, the weight has Lebesgue integral its Riemann integral to n",
			"∀n:num. "+
				"    lebesgue_integrable(«cut»(n)) ∧ "+
				"    lebesgue_integral(«cut»(n)) = real_integral(λx:real. log(&1 + exp(-x)), &0, &n)",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				interval := d.TermAs[Set[Real]]("⟦&0, &n⟧")
				onInterval := d.Have(
					"the weight is continuous on [0, n]",
					"real_continuous_on(⟦&0, &n⟧, λx:real. log(&1 + exp(-x)))",
					BySets(
						continuous,
						At(real_continuous.ContinuousOnSubset, weight, d.TermAs[Set[Real]]("𝕌"), interval)))
				cutContinuous := d.Have(
					"so is the cut-off, which agrees with it there",
					"real_continuous_on(⟦&0, &n⟧, «cut»(n))",
					By(
						d.Have(
							"on [0, n] the cut-off is the weight",
							"∀x:real. x ∈ ⟦&0, &n⟧ ⇒ log(&1 + exp(-x)) = «cut»(n, x)",
							BySets()),
						onInterval,
						At(
							real_continuous.ContinuousOnCongruence, interval, weight, d.TermAs[Fun[Real, Real]]("«cut»(n)"))))
				d.Show(
					"a continuous function on [0, n], zero off it, and the weight cut off at n",
					By(
						d.Have(
							"off [0, n] the cut-off vanishes",
							"∀x:real. x ∉ ⟦&0, &n⟧ ⇒ «cut»(n, x) = &0",
							BySets()),
						onInterval,
						cutContinuous,
						At(real_order_ring.NumNonneg, n),
						At(
							lebesgue_riemann.LebesgueIntegralInterval,
							d.TermAs[Fun[Real, Real]]("«cut»(n)"),
							d.TermAs[Real]("&0"),
							d.TermAs[Real]("&n")),
						At(lebesgue_riemann.LebesgueIntegralCutOff, weight, d.TermAs[Real]("&n"))))
			}))
		pointwise := a.Have(
			"at each x the cut-offs are eventually the weight on the half-line",
			"∀x:real. x ∈ 𝕌 ⇒ (λn:num. «cut»(n, x)) ⟶ «half»(x)",
			Derive(func(d *Argument) {
				x := d.FixAs[Real]("x")
				d.Assume()
				N, above := d.UnpackAs[Nat](At(real_archimedean.ExistsNumAbove, x), "N")
				half := d.TermAs[Real]("«half»(x)")
				d.Show(
					"from N on the sequence is constant",
					By(
						d.Have(
							"past N the cut-off at x is the weight on the half-line",
							"∀n:num. N ≤ n ⇒ «half»(x) = «cut»(n, x)",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("n")
								past := e.Assume()
								e.Show(
									"x ≤ N ≤ n",
									ByArith(past, above))
							})),
						At(real_sequences.LimitConst, half),
						At(real_sequences.LimitEventuallyEqual,
							d.TermAs[Fun[Nat, Real]]("λn:num. «half»(x)"),
							d.TermAs[Fun[Nat, Real]]("λn:num. «cut»(n, x)"),
							half,
							N)))
			}))
		growth := a.Have(
			"exp(x) ≥ (1 + x/2)², so 1 + x² ≤ 4·exp(x) for x ≥ 0",
			"∀x:real. &0 ≤ x ⇒ &1 + x ^ 2 ≤ &4 * exp(x)",
			Derive(func(d *Argument) {
				d.FixAs[Real]("x")
				nonneg := d.Assume()
				half, grown := d.TermAs[Real]("x / &2"), d.TermAs[Real]("&1 + x / &2")
				d.Show(
					"square 1 + x/2 ≤ exp(x/2)",
					ByArith(
						nonneg,
						At(real_exp_log.ExpAdd, half, half),
						At(real_exp_log.ExpLowerBound, half),
						At(
							real_order_ring.LessEqMul2,
							grown,
							d.TermAs[Real]("exp(x / &2)"),
							grown,
							d.TermAs[Real]("exp(x / &2)"))))
			}))
		dominated := a.Have(
			"the cut-offs are dominated by 4/(1 + x²)",
			"∀n:num. ∀x:real. x ∈ 𝕌 ⇒ |«cut»(n, x)| ≤ &4 * (&1 / (&1 + x ^ 2))",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("n")
				x := d.FixAs[Real]("x")
				d.Assume()
				square := At(real_order_ring.SquareNonneg, x)
				d.Cases(d.Term("&0 ≤ x"))
				d.When(
					"on the half-line the weight times 1 + x² is at most exp(−x)(1 + x²) ≤ 4",
					func(e *Argument, nonneg Fact) {
						scaled := e.Have(
							"log(1 + exp(−x))·(1 + x²) ≤ 4",
							"log(&1 + exp(-x)) * (&1 + x ^ 2) ≤ &4",
							ByArith(
								nonneg,
								growth.At(x),
								bounded.At(x),
								At(real_exp_log.ExpAdd, e.TermAs[Real]("-x"), x),
								real_exp_log.ExpZero,
								At(real_exp_log.ExpPositive, e.TermAs[Real]("-x")),
								square,
								At(real_order_ring.LessEqMulLeft,
									e.TermAs[Real]("exp(-x)"),
									e.TermAs[Real]("&1 + x ^ 2"),
									e.TermAs[Real]("&4 * exp(x)")),
								At(real_order_ring.LessEqMulRight,
									e.TermAs[Real]("log(&1 + exp(-x))"),
									e.TermAs[Real]("exp(-x)"),
									e.TermAs[Real]("&1 + x ^ 2"))))
						e.Show(
							"divide by 1 + x²",
							ByArith(nonneg, scaled, bounded.At(x), square))
					})
				d.Otherwise(
					"off the half-line the cut-off is 0",
					func(e *Argument, negative Fact) {
						e.Show(
							"and the bound is positive",
							ByArith(negative, square))
					})
			}))
		measurable := a.Have(
			"the cut-offs are measurable, being integrable",
			"∀n:num. real_measurable(𝕌, «lebesgueSets», «cut»(n))",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				cut := d.TermAs[Fun[Real, Real]]("«cut»(n)")
				d.Show(
					"integrable functions are measurable",
					By(
						cutIntegrals.At(n),
						At(lebesgue_integral.LebesgueIntegrableIff, cut),
						At(measure_integral.RealIntegrableDef,
							d.TermAs[Set[Real]]("𝕌"),
							d.TermAs[Set[Set[Real]]]("«lebesgueSets»"),
							d.Term("lebesgue_outer_measure"),
							cut)))
			}))
		lebesgueSets := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		outer := a.Term("lebesgue_outer_measure")
		line := a.TermAs[Set[Real]]("𝕌")
		converge := a.Have(
			"dominated convergence moves the limit inside the integral",
			"(λn:num. measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «cut»(n))) ⟶ "+
				"measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «half»)",
			By(
				dominated,
				measurable,
				pointwise,
				lebesgue_measure.LebesgueMeasureOn,
				At(lebesgue_riemann.ArctanIntegralScale, a.TermAs[Real]("&4")),
				At(integral_convergence.DominatedConvergence,
					line,
					lebesgueSets,
					outer,
					a.TermAs[Fun[Nat, Fun[Real, Real]]]("«cut»"),
					a.TermAs[Fun[Real, Real]]("«half»"),
					a.TermAs[Fun[Real, Real]]("λt:real. &4 * (&1 / (&1 + t ^ 2))"))))
		limit := a.Have(
			"the integrals of the cut-offs are the integrals to n",
			"(λn:num. real_integral(λx:real. log(&1 + exp(-x)), &0, &n)) ⟶ «A»",
			By(
				a.Have(
					"the general integral of a cut-off is its Riemann integral to n",
					"∀n:num. "+
						"    measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «cut»(n)) = "+
						"    real_integral(λx:real. log(&1 + exp(-x)), &0, &n)",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						d.Show(
							"the Lebesgue integral is the general one",
							By(
								cutIntegrals.At(n),
								At(lebesgue_integral.LebesgueIntegralEq, d.TermAs[Fun[Real, Real]]("«cut»(n)"))))
					})),
				converge,
				At(lebesgue_integral.LebesgueIntegralEq, a.TermAs[Fun[Real, Real]]("«half»")),
				At(real_sequences.LimitEventuallyEqual,
					a.TermAs[Fun[Nat, Real]](
						"λn:num. measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «cut»(n))"),
					a.TermAs[Fun[Nat, Real]]("λn:num. real_integral(λx:real. log(&1 + exp(-x)), &0, &n)"),
					a.TermAs[Real]("measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «half»)"),
					a.TermAs[Nat]("0"))))
		below := a.Have(
			"each integral from 0 is at most the limit of the increasing integrals to n",
			"∀x:real. &0 ≤ x ⇒ real_integral(λt:real. log(&1 + exp(-t)), &0, x) ≤ «A»",
			Derive(func(d *Argument) {
				x := d.FixAs[Real]("x")
				start := d.Assume()
				N, above := d.UnpackAs[Nat](At(real_archimedean.ExistsNumAbove, x), "N")
				upTo := d.TermAs[Real]("real_integral(λt:real. log(&1 + exp(-t)), &0, x)")
				d.Show(
					"past N the integral to n is at least the integral to x",
					By(
						d.Have(
							"from N on the integral to n exceeds the integral to x",
							Statement{
								Binders:    "∀n:num.",
								Hypotheses: []string{"N ≤ n"},
								Conclusion: "real_integral(λt:real. log(&1 + exp(-t)), &0, x) ≤ " +
									"real_integral(λx:real. log(&1 + exp(-x)), &0, &n)",
							},
							Derive(func(e *Argument) {
								e.FixAs[Nat]("n")
								past := e.Assume()
								e.Show(
									"x ≤ N ≤ n",
									By(
										start,
										e.Have(
											"x lies below n",
											"x ≤ &n",
											ByArith(past, above)),
										At(LevelIntegralMonotone, x, e.TermAs[Real]("&n"))))
							})),
						limit,
						At(real_sequences.LimitConst, upTo),
						At(real_sequences.LimitLessEq,
							d.TermAs[Fun[Nat, Real]]("λn:num. real_integral(λt:real. log(&1 + exp(-t)), &0, x)"),
							d.TermAs[Fun[Nat, Real]]("λn:num. real_integral(λx:real. log(&1 + exp(-x)), &0, &n)"),
							upTo,
							d.TermAs[Real]("«A»"),
							N)))
			}))
		a.Show(
			"both",
			By(limit, below))
	}),
})}

// LevelIntegralPositive — the integral A of the level weight log(1 + exp(−x)) over the
// positive half-line is positive. The integral test on the single piece from 0 to 1
// puts the weight at 1, which is positive, below the integral from 0 to 1, and that
// integral is at most A.
var LevelIntegralPositive = levelIntegralPositiveThm{family.Add(registry.ProofEntry{
	Name: "LevelIntegralPositive",
	Key:  "prop_3f888c678f7464f8",
	Build: family.Theorem(Statement{
		Conclusion: "&0 < «A»",
		Abbrev: Abbrev{
			{Name: "A", Text: "lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))"},
		},
	}, func(a *Argument) {
		weight := a.TermAs[Fun[Real, Real]]("λx:real. log(&1 + exp(-x))")
		levels := a.Conjuncts(
			LevelWeight,
			"the level weight is continuous",
			"the level weight decreases",
			"the level weight lies between 0 and exp(−x)")
		continuous, decreasing, bounded := levels[0], levels[1], levels[2]
		limits := a.Conjuncts(
			LevelIntegralLimit,
			"the integrals to n tend to A",
			"every integral from 0 is at most A")
		piece := a.Have(
			"the integral test on the single piece from 0 to 1",
			"&1 * Σ_{i<1} log(&1 + exp(-(&1 * &(i + 1)))) ≤ "+
				"real_integral(λx:real. log(&1 + exp(-x)), &0, &1 * &1)",
			By(
				continuous,
				decreasing,
				DecreasingIntegralTest.At(weight, a.TermAs[Real]("&1"), a.TermAs[Nat]("1"))))
		a.Show(
			"the sum is the weight at 1, which is positive, and the integral to 1 is at most A",
			ByArith(
				piece,
				limits[1].At(a.TermAs[Real]("&1 * &1")),
				bounded.At(a.TermAs[Real]("&1 * &(0 + 1)")),
				real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. log(&1 + exp(-(&1 * &(i + 1))))"))))
	}),
})}

// OccupationUpperRate — the number D(h) of states of energy at most h > 0 satisfies
// log D(h) ≤ 2√A·√h + log 2. Rankin's bound at b = √A/√h and a cutoff n ≥ h gives
// log D(h) ≤ b·h + log Z(n, b); the partition function's free energy b·log Z(n, b) is
// at most the integral of the level weight to b·n, at most A, plus b·log 2; and b·h and
// A/b are both √A·√h.
var OccupationUpperRate = occupationUpperRateThm{family.Add(registry.ProofEntry{
	Name: "OccupationUpperRate",
	Key:  "prop_b13027b44f6c94e2",
	Build: family.Theorem(Statement{
		Binders:    "∀h:real.",
		Hypotheses: []string{"&0 < h"},
		Conclusion: "log(&occupation_count(h)) ≤ &2 * real_sqrt(«A») * real_sqrt(h) + log(&2)",
		Abbrev: Abbrev{
			{Name: "A", Text: "lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))"},
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(a *Argument, h *Expr[Real], positive Fact) {
		area := a.TermAs[Real]("«A»")
		_, rDef := a.LetAs[Real]("r", "real_sqrt(«A»)")
		_, sDef := a.LetAs[Real]("s", "real_sqrt(h)")
		roots := a.Have(
			"r and s are the positive roots of A and h",
			"&0 < r ∧ r * r = «A» ∧ &0 < s ∧ s * s = h",
			ByArith(
				rDef,
				sDef,
				positive,
				LevelIntegralPositive,
				real_sqrt.SqrtPos.At(area),
				real_sqrt.SqrtPowTwo.At(area),
				real_sqrt.SqrtPos.At(h),
				real_sqrt.SqrtPowTwo.At(h)))
		n, cut := a.UnpackAs[Nat](real_archimedean.ExistsNumAbove.At(h), "n")
		q, qDef := a.LetAs[Real]("q", "r / s")
		scale := a.Have(
			"the inverse temperature q = r/s is positive, q·h = r·s and q·r·s = A",
			"&0 < q ∧ q * h = r * s ∧ q * (r * s) = «A»",
			ByArith(qDef, roots))
		occupied := a.TermAs[Set[Set[Nat]]]("occupation_states(h)")
		empty := a.TermAs[Set[Nat]]("∅")
		atLeastOne := a.Have(
			"the empty state has energy 0 ≤ h, so there is at least one state",
			"1 ≤ occupation_count(h)",
			By(
				Normalized,
				a.Have(
					"the empty state is a state of energy at most h",
					"{∅} ⊆ occupation_states(h)",
					BySets(a.Have(
						"it is finite and its energy is 0",
						"∅ ∈ occupation_states(h)",
						ByArith(
							positive,
							real_sum.Clauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindC[Nat]()),
							finite_set.FiniteRules.Inst[Nat]())))),
				OccupationCountDef.At(h),
				fock_space.OccupationFinite.At(h),
				cardinality.CardSing.At(empty),
				cardinality.CardSubset.At(a.TermAs[Set[Set[Nat]]]("{∅}"), occupied)))
		partition := a.TermAs[Real]("«Z»(n, q)")
		heat := a.TermAs[Real]("q * h")
		boltzmann := a.TermAs[Real]("exp(q * h)")
		rankin := a.Have(
			"Rankin's bound at q, in logarithms",
			"log(&occupation_count(h)) ≤ q * h + log(«Z»(n, q))",
			ByArith(
				atLeastOne,
				cut,
				scale,
				OccupationPartitionPositive.At(q, n),
				OccupationRankin.At(h, q, n),
				real_exp_log.ExpPositive.At(heat),
				real_exp_log.LogMul.At(boltzmann, partition),
				real_exp_log.LogExp.At(heat),
				real_exp_log.LogLessIff.At(
					a.TermAs[Real]("exp(q * h) * «Z»(n, q)"),
					a.TermAs[Real]("&occupation_count(h)"))))
		limits := a.Conjuncts(
			LevelIntegralLimit,
			"the integrals to n tend to A",
			"every integral from 0 is at most A")
		a.Show(
			"q·log Z(n, q) is at most A + q·log 2, so log D(h) ≤ q·h + A/q + log 2 = 2·r·s + log 2",
			ByArith(rankin, scale, limits[1].At(a.TermAs[Real]("q * &n")), LogPartitionBounds.At(q, n)))
	}),
})}

// OccupationLowerRate — for 0 < ε ≤ 1/8 the number D(h) of states of energy at most h
// eventually satisfies log D(h) ≥ (2 − 6ε)·√A·√h. With r = √A, s = √h, p = r·s and
// q = r/s, the tilt to b = (1 + ε)q of the states below a cutoff n ≥ h, with the tails
// tilted to q and to (1 + 2ε)q and the window from (1 − 4ε)h to h, leaves at least half
// of Z(n, b) in the window once both tails are below a quarter of it. The free energy
// log Z(n, βq) is at most A/(βq) + log 2 = p/β + log 2, and at b at least (1 − ε³)p/(1 + ε)
// − log 2 once p is large, the integral then within ε³A of A; so each tail is at most
// exp(2·log 2 − (ε² − 2ε³)p) times Z(n, b), a quarter of it once (ε² − 2ε³)p ≥ 4·log 2,
// and the window gives log D(h) ≥ (2 − 4ε − 3ε² − 2ε³)p − 2·log 2 ≥ (2 − 6ε)p.
var OccupationLowerRate = occupationLowerRateThm{family.Add(registry.ProofEntry{
	Name: "OccupationLowerRate",
	Key:  "prop_4cf15665cddbcd3d",
	Build: family.Sections(Statement{
		Binders:    "∀ε:real.",
		Hypotheses: []string{"&0 < ε", "ε ≤ &1 / &8"},
		Conclusion: "∃M:real. ∀h:real. " +
			"    M < h ⇒ (&2 - &6 * ε) * real_sqrt(«A») * real_sqrt(h) ≤ log(&occupation_count(h))",
		Abbrev: Abbrev{
			{Name: "A", Text: "lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))"},
			{Name: "Z", Text: "λn:num. λb:real. Σ_{S∈fock_cut(n)} exp(-b * Σ_{i∈S} (&i + &1 / &2))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		window := ctx.Lemma(Statement{
			Binders: "∀l h b b₁ b₂:real. ∀n:num.",
			Hypotheses: []string{
				"&0 ≤ b",
				"b₁ ≤ b",
				"b ≤ b₂",
				"(b₂ - b) * l + log(«Z»(n, b₂)) + log(&4) ≤ log(«Z»(n, b))",
				"(b₁ - b) * h + log(«Z»(n, b₁)) + log(&4) ≤ log(«Z»(n, b))",
			},
			Conclusion: "b * l + log(«Z»(n, b)) - log(&2) ≤ log(&occupation_count(h))",
		}, func(
			arg *Argument,
			l, h, b, b1, b2 *Expr[Real],
			n *Expr[Nat],
			nonneg, lower, upper, belowTail, aboveTail Fact,
		) {
			partition := arg.TermAs[Real]("«Z»(n, b)")
			four := arg.TermAs[Real]("&4")
			quarter := arg.Have(
				"a tilted total whose logarithm lies log 4 below log Z(n, b) is at most a quarter of Z(n, b)",
				"∀x c:real. x + log(«Z»(n, c)) + log(&4) ≤ log(«Z»(n, b)) ⇒ &4 * (exp(x) * «Z»(n, c)) ≤ «Z»(n, b)",
				Derive(func(d *Argument) {
					x := d.FixAs[Real]("x")
					c := d.FixAs[Real]("c")
					gap := d.Assume()
					tilted := d.TermAs[Real]("«Z»(n, c)")
					logTilted := d.TermAs[Real]("log(«Z»(n, c))")
					d.Show(
						"exp turns the logarithms back into the totals",
						ByArith(
							gap,
							OccupationPartitionPositive.At(c, n),
							OccupationPartitionPositive.At(b, n),
							real_exp_log.ExpAdd.At(x, logTilted),
							real_exp_log.ExpAdd.At(d.TermAs[Real]("x + log(«Z»(n, c))"), d.TermAs[Real]("log(&4)")),
							real_exp_log.ExpLog.At(tilted),
							real_exp_log.ExpLog.At(partition),
							real_exp_log.ExpLog.At(four),
							real_exp_log.ExpLessIff.At(
								d.TermAs[Real]("log(«Z»(n, b))"),
								d.TermAs[Real]("x + log(«Z»(n, c)) + log(&4)"))))
				}))
			halved := arg.Have(
				"both tails are at most a quarter of Z(n, b), so the window holds at least half of it",
				"«Z»(n, b) ≤ &2 * (exp(-b * l) * &occupation_count(h))",
				ByArith(
					quarter.At(arg.TermAs[Real]("(b₂ - b) * l"), b2),
					belowTail,
					quarter.At(arg.TermAs[Real]("(b₁ - b) * h"), b1),
					aboveTail,
					nonneg,
					lower,
					upper,
					OccupationTilt.At(l, h, b, b1, b2, n)))
			cooled := arg.TermAs[Real]("-b * l")
			weight := arg.TermAs[Real]("exp(-b * l)")
			count := arg.TermAs[Real]("&occupation_count(h)")
			occupied := arg.Have(
				"so some state has energy at most h",
				"&0 < &occupation_count(h)",
				ByArith(halved, OccupationPartitionPositive.At(b, n), real_exp_log.ExpPositive.At(cooled)))
			arg.Show(
				"take logarithms",
				ByArith(
					halved,
					occupied,
					OccupationPartitionPositive.At(b, n),
					real_exp_log.ExpPositive.At(cooled),
					real_exp_log.LogMul.At(
						arg.TermAs[Real]("&2"), arg.TermAs[Real]("exp(-b * l) * &occupation_count(h)")),
					real_exp_log.LogMul.At(weight, count),
					real_exp_log.LogExp.At(cooled),
					real_exp_log.LogLessIff.At(
						arg.TermAs[Real]("&2 * (exp(-b * l) * &occupation_count(h))"), partition)))
		})
		approach := ctx.Lemma(Statement{
			Binders:    "∀δ:real.",
			Hypotheses: []string{"&0 < δ"},
			Conclusion: "∃X:real. ∀x:real. X ≤ x ⇒ «A» - δ ≤ real_integral(λt:real. log(&1 + exp(-t)), &0, x)",
		}, func(arg *Argument, δ *Expr[Real], positive Fact) {
			limits := arg.Conjuncts(
				LevelIntegralLimit,
				"the integrals to n tend to A",
				"every integral from 0 is at most A")
			near := arg.Unfolded(limits[0], real_sequences.RealConvergesToDef)
			N, close := arg.UnpackAs[Nat](GroupPremises(positive, near.At(δ)), "N")
			arg.Take(arg.TermAs[Real]("&N"))
			x := arg.FixAs[Real]("x")
			past := arg.Assume()
			arg.Show(
				"the integral to x is at least the integral to N, which is within δ of A",
				ByArith(close.At(N), past, LevelIntegralMonotone.At(arg.TermAs[Real]("&N"), x)))
		})
		return ctx.Theorem(headline, func(a *Argument, eps *Expr[Real], positive, small Fact) {
			area := a.TermAs[Real]("«A»")
			_, rDef := a.LetAs[Real]("r", "real_sqrt(«A»)")
			constants := a.Have(
				"r is the positive root of A, and log 2 is positive",
				"&0 < r ∧ r * r = «A» ∧ &0 < log(&2)",
				ByArith(
					rDef,
					LevelIntegralPositive,
					real_sqrt.SqrtPos.At(area),
					real_sqrt.SqrtPowTwo.At(area),
					real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
			_, tail := a.ObtainAs[Real](
				"past some X the integrals from 0 are within ε³·A of A",
				"∃X:real. ∀x:real. "+
					"    X ≤ x ⇒ «A» - ε * ε * ε * «A» ≤ real_integral(λt:real. log(&1 + exp(-t)), &0, x)",
				By(
					At(approach, a.TermAs[Real]("ε * ε * ε * «A»")),
					a.Have(
						"ε³·A is positive",
						"&0 < ε * ε * ε * «A»",
						ByArith(positive, LevelIntegralPositive))),
				Named("X"))
			_, kDef := a.LetAs[Real]("K", "(|X| + &6 * log(&2) / (ε * ε)) / r")
			a.Take(a.TermAs[Real]("K * K"))
			h := a.FixAs[Real]("h")
			beyond := a.Assume()
			_, sDef := a.LetAs[Real]("s", "real_sqrt(h)")
			root := a.Have(
				"s is the positive root of h",
				"&0 < s ∧ s * s = h",
				ByArith(
					sDef,
					a.Have(
						"h exceeds the square K², so it is positive",
						"&0 < h",
						ByArith(beyond)),
					real_sqrt.SqrtPos.At(h),
					real_sqrt.SqrtPowTwo.At(h)))
			_, pDef := a.LetAs[Real]("p", "r * s")
			large := a.Have(
				"s exceeds K, so p = r·s exceeds |X| + 6·log 2/ε²",
				"|X| + &6 * log(&2) / (ε * ε) < p",
				ByArith(
					a.Have(
						"s exceeds K, their squares being ordered",
						"K < s",
						ByArith(beyond, root)),
					kDef,
					pDef,
					constants))
			bounds := a.Have(
				"so p is past X, and ε²·p is at least 6·log 2",
				"X ≤ p ∧ &6 * log(&2) ≤ ε * ε * p",
				ByArith(
					large,
					positive,
					constants,
					a.Have(
						"6·log 2/ε² is below p",
						"&6 * log(&2) / (ε * ε) ≤ p",
						ByArith(large))))
			n, cut := a.UnpackAs[Nat](real_archimedean.ExistsNumAbove.At(h), "n")
			_, qDef := a.LetAs[Real]("q", "r / s")
			scale := a.Have(
				"q = r/s is positive, q·h = p and q·p = A",
				"&0 < q ∧ &0 < p ∧ q * h = p ∧ q * p = «A»",
				ByArith(qDef, pDef, root, constants))
			limits := a.Conjuncts(
				LevelIntegralLimit,
				"the integrals to n tend to A",
				"every integral from 0 is at most A")
			low := a.TermAs[Real]("q")
			mid := a.TermAs[Real]("(&1 + ε) * q")
			high := a.TermAs[Real]("(&1 + &2 * ε) * q")
			lowBound := a.Have(
				"at q the free energy is at most A/q + log 2 = p + log 2",
				"log(«Z»(n, q)) ≤ p + log(&2)",
				ByArith(limits[1].At(a.TermAs[Real]("q * &n")), scale, LogPartitionBounds.At(low, n)))
			highScaled := a.Have(
				"at (1 + 2ε)q the free energy times 1 + 2ε is at most A/q + (1 + 2ε)·log 2",
				"(&1 + &2 * ε) * log(«Z»(n, (&1 + &2 * ε) * q)) ≤ p + (&1 + &2 * ε) * log(&2)",
				ByArith(
					limits[1].At(a.TermAs[Real]("(&1 + &2 * ε) * q * &n")),
					scale,
					positive,
					LogPartitionBounds.At(high, n)))
			highBound := a.Have(
				"so it is at most (1 − 2ε + 4ε²)p + log 2, as (1 − 2ε + 4ε²)(1 + 2ε) = 1 + 8ε³",
				"log(«Z»(n, (&1 + &2 * ε) * q)) ≤ (&1 - &2 * ε + &4 * ε * ε) * p + log(&2)",
				ByArith(highScaled, positive, scale))
			reach := a.Have(
				"the integral at (1 + ε)q runs to (1 + ε)q·n ≥ q·h = p, past X",
				"X ≤ (&1 + ε) * q * &n",
				ByArith(cut, positive, scale, bounds))
			midScaled := a.Have(
				"at (1 + ε)q the integral to (1 + ε)q·n is within ε³A of A, so it bounds the free energy below",
				"«A» - ε * ε * ε * «A» - (&1 + ε) * q * log(&2) ≤ (&1 + ε) * q * log(«Z»(n, (&1 + ε) * q))",
				ByArith(
					tail.At(a.TermAs[Real]("(&1 + ε) * q * &n")),
					reach,
					scale,
					positive,
					LogPartitionBounds.At(mid, n)))
			midBound := a.Have(
				"so the free energy at (1 + ε)q is at least (1 − ε + ε² − 2ε³)p − log 2",
				"(&1 - ε + ε * ε - &2 * ε * ε * ε) * p - log(&2) ≤ log(«Z»(n, (&1 + ε) * q))",
				ByArith(
					a.Have(
						"divided by q, with A = q·p",
						"(&1 - ε * ε * ε) * p - (&1 + ε) * log(&2) ≤ (&1 + ε) * log(«Z»(n, (&1 + ε) * q))",
						ByArith(midScaled, scale)),
					positive,
					scale))
			margin := a.Have(
				"the margin (ε² − 2ε³)p is at least 4·log 2, and log 4 = 2·log 2",
				"&4 * log(&2) ≤ (ε * ε - &2 * ε * ε * ε) * p ∧ log(&4) = &2 * log(&2)",
				ByArith(
					bounds,
					positive,
					small,
					scale,
					constants,
					a.Have(
						"ε²·p is positive",
						"&0 < ε * ε * p",
						ByArith(positive, scale)),
					real_exp_log.LogMul.At(a.TermAs[Real]("&2"), a.TermAs[Real]("&2"))))
			lowTail := a.Have(
				"the states above h, tilted to q, weigh at most a quarter of Z(n, (1 + ε)q)",
				"(q - (&1 + ε) * q) * h + log(«Z»(n, q)) + log(&4) ≤ log(«Z»(n, (&1 + ε) * q))",
				ByArith(lowBound, midBound, margin, scale))
			highTail := a.Have(
				"the states below (1 − 4ε)h, tilted to (1 + 2ε)q, weigh at most a quarter of it",
				"((&1 + &2 * ε) * q - (&1 + ε) * q) * ((&1 - &4 * ε) * h) + "+
					"log(«Z»(n, (&1 + &2 * ε) * q)) + "+
					"log(&4) ≤ "+
					"log(«Z»(n, (&1 + ε) * q))",
				ByArith(highBound, midBound, margin, scale))
			ordered := a.Have(
				"the three inverse temperatures are ordered",
				"&0 ≤ (&1 + ε) * q ∧ q ≤ (&1 + ε) * q ∧ (&1 + ε) * q ≤ (&1 + &2 * ε) * q",
				ByArith(scale, positive))
			windowed := a.Have(
				"the window from (1 − 4ε)h to h holds at least half of Z(n, (1 + ε)q)",
				"(&1 + ε) * q * ((&1 - &4 * ε) * h) + log(«Z»(n, (&1 + ε) * q)) - log(&2) ≤ "+
					"log(&occupation_count(h))",
				By(
					At(window, a.TermAs[Real]("(&1 - &4 * ε) * h"), h, mid, low, high, n),
					ordered,
					highTail,
					lowTail))
			estimate := a.Have(
				"so log D(h) ≥ ((1 + ε)(1 − 4ε) + 1 − ε + ε² − 2ε³)p − 2·log 2, as q·h = p",
				"(&2 - &4 * ε - &3 * ε * ε - &2 * ε * ε * ε) * p - &2 * log(&2) ≤ log(&occupation_count(h))",
				ByArith(windowed, midBound, scale))
			a.Show(
				"for ε ≤ 1/8 the loss 3ε² + 2ε³ and 2·log 2 are covered by 2ε·p",
				ByArith(
					estimate,
					margin,
					scale,
					positive,
					pDef,
					a.Have(
						"ε ≤ 1/8 bounds the higher powers of ε",
						"ε * ε * p ≤ ε * p / &8 ∧ ε * ε * ε * p ≤ ε * p / &64",
						ByArith(
							scale,
							positive,
							small,
							real_order_ring.LessEqMulRight.At(eps, a.TermAs[Real]("&1 / &8"), a.TermAs[Real]("ε * p")),
							real_order_ring.LessEqMulRight.At(
								eps,
								a.TermAs[Real]("&1 / &8"),
								a.TermAs[Real]("ε * ε * p"))))))
		})
	}),
})}

// EnergyRates — for singly occupied levels i + 1/2 the number D(h) of states of energy at
// most h satisfies log D(h)/√h → 2√A, where A is the integral of log(1 + exp(−x)) over
// the positive half-line. Given ε, the lower rate at δ = ε/(8ε + 12√A) ≤ 1/8 puts
// log D(h)/√h above 2√A − 6δ√A ≥ 2√A − ε/2 eventually, and the upper rate puts it below
// 2√A + log 2/√h, within ε of 2√A once √h passes log 2/ε.
var EnergyRates = energyRatesThm{family.Add(registry.ProofEntry{
	Name: "EnergyRates",
	Key:  "prop_11d85e9ee7a86b9b",
	Reading: "For singly occupied levels i+1/2 the cumulative state count D(H) satisfies log " +
		"D(H)/√H → 2√A, where A is the integral of log(1+exp(−x)) over the positive half-line.",
	Build: family.Theorem(
		"real_limit_at_pos_infinity(λh:real. log(&occupation_count(h)) / real_sqrt(h), "+
			"    &2 * real_sqrt(lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))))",
		func(a *Argument) {
			a.Do(Unfold(real_function_limits.RealLimitAtPosInfinityDef))
			a.FixAs[Real]("ε")
			positive := a.Assume()
			area := a.TermAs[Real]("lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0))")
			_, rDef := a.LetAs[Real](
				"r", "real_sqrt(lebesgue_integral(λx:real. COND(&0 ≤ x, log(&1 + exp(-x)), &0)))")
			root := a.Have(
				"r is the positive root of A",
				"&0 < r",
				By(rDef, LevelIntegralPositive, real_sqrt.SqrtPos.At(area)))
			delta, deltaDef := a.LetAs[Real]("δ", "ε / (&8 * ε + &12 * r)")
			chosen := a.Have(
				"δ lies in (0, 1/8] and 12·δ·r ≤ ε",
				"&0 < δ ∧ δ ≤ &1 / &8 ∧ &12 * δ * r ≤ ε",
				ByArith(deltaDef, root, positive))
			_, lower := a.ObtainAs[Real](
				"the lower rate at δ holds past some M",
				"∃M:real. ∀h:real. M < h ⇒ (&2 - &6 * δ) * r * real_sqrt(h) ≤ log(&occupation_count(h))",
				// Normalized: r's definition rewrites the lower rate into the claim, no refutation.
				By(Normalized, rDef, chosen, OccupationLowerRate.At(delta)),
				Named("M"))
			a.Take(a.TermAs[Real]("|M| + log(&2) / ε * (log(&2) / ε) + &1"))
			h := a.FixAs[Real]("h")
			beyond := a.Assume()
			_, sDef := a.LetAs[Real]("s", "real_sqrt(h)")
			past := a.Have(
				"h is positive and past M",
				"&0 < h ∧ M < h",
				ByArith(beyond))
			rootH := a.Have(
				"s is the positive root of h",
				"&0 < s ∧ s * s = h",
				ByArith(sDef, past, real_sqrt.SqrtPos.At(h), real_sqrt.SqrtPowTwo.At(h)))
			margins := a.Have(
				"so log 2 < ε·s, and 12·δ·r·s ≤ ε·s",
				"log(&2) < ε * s ∧ &12 * δ * r * s ≤ ε * s",
				ByArith(
					a.Have(
						"s passes log 2/ε, its square h passing (log 2/ε)²",
						"log(&2) / ε < s",
						ByArith(beyond, rootH)),
					rootH,
					positive,
					chosen))
			bounds := a.Have(
				"so log D(h)/s lies within ε of 2r",
				"log(&occupation_count(h)) / s - &2 * r < ε ∧ -ε < log(&occupation_count(h)) / s - &2 * r",
				ByArith(lower.At(h), past, OccupationUpperRate.At(h), rDef, sDef, margins, rootH, positive))
			a.Show(
				"|log D(h)/s − 2r| < ε",
				ByArith(bounds))
		}),
})}
