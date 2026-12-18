package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/registry"
)

// HalfOpenIntervalBorel — a half-open interval [a, b) is a Borel set of the
// line: it is the line with the open ray below a and the closed ray from b
// removed, the closed ray being the complement of an open one.
var HalfOpenIntervalBorel = halfOpenIntervalBorelThm{family.Add(registry.ProofEntry{
	Name: "HalfOpenIntervalBorel",
	Key:  "prop_7af9179095d2fc21",
	Build: family.Theorem("∀a b:real. ⟦a, b⟭ ∈ borel_sets(real_topology)",
		func(arg *Argument, a, b *Expr[Real]) {
			line := arg.TermAs[Set[Real]]("𝕌")
			borel := arg.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			middle := arg.Have(
				"the interval excludes the two outer rays",
				"⟦a, b⟭ = 𝕌 ∖ ({x:real | x < a} ∪ {x:real | b ≤ x})",
				Simp(Fwd(real_topology.ClosedOpenIntervalMembership), Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[Real]("x")
					c.Show(
						"both interval bounds are required",
						BySets(real_order_ring.NotLessThan.At(x, a), real_order_ring.NotLessThan.At(x, b)))
				}))
			open := arg.Have(
				"both open lower rays are Borel",
				"{x:real | x < a} ∈ borel_sets(real_topology) ∧ {x:real | x < b} ∈ borel_sets(real_topology)",
				BySets(
					borel_space.BorelSigmaAlgebra.At(arg.TermAs[Set[Set[Real]]]("real_topology")),
					real_topology.RayBelowOpen.At(a),
					real_topology.RayBelowOpen.At(b)))
			upper := arg.Have(
				"the closed upper ray is the complement of the open lower ray",
				"{x:real | b ≤ x} = 𝕌 ∖ {x:real | x < b}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[Real]("x")
					c.Show(
						"a point lies in exactly one of the two rays",
						BySets(real_order_ring.NotLessThan.At(x, b)))
				}))
			arg.Show(
				"Borel sets are closed under unions and complements",
				By(
					upper,
					middle,
					open,
					borel_function.LineBorelSigmaAlgebra,
					sigma_algebra.SigmaFiniteOperations.At(line, borel),
					sigma_algebra.SigmaAlgebraOnDef.At(line, borel)))
		}),
})}

// HalfOpenIntervalLength — a half-open interval [c, d) with c ≤ d has
// Lebesgue measure d − c: it lies between the open and the closed interval
// on the same ends, both of length d − c.
var HalfOpenIntervalLength = halfOpenIntervalLengthThm{family.Add(registry.ProofEntry{
	Name: "HalfOpenIntervalLength",
	Key:  "prop_fb1062e5522f9a82",
	Build: family.Theorem(Statement{
		Binders:    "∀c d:real.",
		Hypotheses: []string{"c ≤ d"},
		Conclusion: "lebesgue_outer_measure(⟦c, d⟭) = extended_of_real(d - c)",
	}, func(a *Argument, c, d *Expr[Real], ordered Fact) {
		open := a.TermAs[Set[Real]]("⟬c, d⟭")
		halfOpen := a.TermAs[Set[Real]]("⟦c, d⟭")
		closed := a.TermAs[Set[Real]]("⟦c, d⟧")
		inside := a.Have(
			"the open interval lies in the half-open interval",
			"⟬c, d⟭ ⊆ ⟦c, d⟭",
			Simp(
				Fwd(set_basic.SubsetDef),
				Fwd(real_topology.OpenIntervalMembership),
				Fwd(real_topology.ClosedOpenIntervalMembership)),
			ByArith())
		outside := a.Have(
			"the half-open interval lies in the closed interval",
			"⟦c, d⟭ ⊆ ⟦c, d⟧",
			Simp(
				Fwd(set_basic.SubsetDef),
				Fwd(real_topology.ClosedIntervalMembership),
				Fwd(real_topology.ClosedOpenIntervalMembership)),
			ByArith())
		a.Show(
			"the bounding intervals both have length d − c",
			By(
				ordered,
				outside,
				inside,
				extended_nonneg_real.LeAntisym.At(
					a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(⟦c, d⟭)"),
					a.TermAs[ExtendedNonnegReal]("extended_of_real(d - c)")),
				lebesgue_measure.OuterMeasureMono.At(open, halfOpen),
				lebesgue_measure.OuterMeasureMono.At(halfOpen, closed),
				lebesgue_measure.OuterMeasureOpenInterval.At(c, d),
				lebesgue_measure.OuterMeasureClosedInterval.At(c, d)))
	}),
})}

// HalfOpenIntervalMeasurable — a half-open interval [c, d) is Lebesgue
// measurable: it is the meet of the measurable half-lines x ≥ c and x < d.
var HalfOpenIntervalMeasurable = halfOpenIntervalMeasurableThm{family.Add(registry.ProofEntry{
	Name: "HalfOpenIntervalMeasurable",
	Key:  "prop_28d8e3a873b257f",
	Build: family.Theorem("∀c d:real. lebesgue_measurable(⟦c, d⟭)",
		func(a *Argument, c, d *Expr[Real]) {
			intersection := a.Have(
				"the interval is the intersection of two half-lines",
				"⟦c, d⟭ = {x:real | c ≤ x} ∩ {x:real | x < d}",
				Simp(Fwd(real_topology.ClosedOpenIntervalMembership), Fwd(set_basic.Extension)),
				SetTac())
			a.Show(
				"both half-lines are Lebesgue measurable",
				By(
					intersection,
					lebesgue_measure.LebesgueSigmaAlgebra,
					sigma_algebra.SigmaFiniteOperations.At(
						a.TermAs[Set[Real]]("𝕌"), a.TermAs[Set[Set[Real]]]("{s:set(real) | lebesgue_measurable(s)}")),
					lebesgue_measure.MeasurableAtLeast.At(c),
					lebesgue_measure.MeasurableBelow.At(d)))
		}),
})}

// BorelLebesgueMeasure — Lebesgue measure restricted to the Borel sets of the
// line is a measure: every Borel set is Lebesgue measurable.
var BorelLebesgueMeasure = borelLebesgueMeasureThm{family.Add(registry.ProofEntry{
	Name: "BorelLebesgueMeasure",
	Key:  "prop_177ea69eaa2e4a40",
	Build: family.Theorem("measure_on(𝕌, borel_sets(real_topology), lebesgue_outer_measure)",
		func(a *Argument) {
			lebesgue := a.TermAs[Set[Set[Real]]]("{s:set(real) | lebesgue_measurable(s)}")
			inside := a.Have(
				"Borel events are Lebesgue measurable",
				"borel_sets(real_topology) ⊆ {s:set(real) | lebesgue_measurable(s)}",
				BySets(lebesgue_measure.MeasurableBorel))
			a.Show(
				"Lebesgue measure restricts to the Borel σ-algebra",
				By(
					inside,
					lebesgue_measure.LebesgueMeasureOn,
					borel_function.LineBorelSigmaAlgebra,
					measure_space.SubSigmaMeasure.At(a.TermAs[Set[Real]]("𝕌"), lebesgue,
						a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure"),
						a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"))))
		}),
})}

// BorelLebesgueSigmaFinite — Lebesgue measure on the Borel sets of the line is
// σ-finite: the closed intervals [−n, n] are Borel, of length 2n, and cover
// the line.
var BorelLebesgueSigmaFinite = borelLebesgueSigmaFiniteThm{family.Add(registry.ProofEntry{
	Name: "BorelLebesgueSigmaFinite",
	Key:  "prop_c50f09f06db85ddf",
	Build: family.Theorem("sigma_finite_on(𝕌, borel_sets(real_topology), lebesgue_outer_measure)",
		func(a *Argument) {
			a.Show(
				"closed intervals of finite length exhaust the Borel line",
				Unfold(measure_space.SigmaFiniteDef),
				SplitConj(
					Case(
						"Lebesgue measure restricts to the Borel σ-algebra",
						By(BorelLebesgueMeasure)),
					Case(
						"take the closed intervals from −n to n",
						Derive(func(b *Argument) {
							b.Take(b.TermAs[Fun[Nat, Set[Real]]]("λn:num. ⟦-&n, &n⟧"))
							b.Show(
								"these intervals form the required cover",
								SplitConj(
									Case(
										"each interval is Borel and has finite length",
										Derive(func(c *Argument) {
											c.FixAs[Nat]("n")
											lower, upper := c.TermAs[Real]("-&n"), c.TermAs[Real]("&n")
											ordered := c.Have(
												"the endpoints are ordered",
												"-&n ≤ &n",
												ByArith())
											c.Show(
												"the interval mass is the embedded real length",
												By(
													Normalized,
													ordered,
													borel_function.ClosedIntervalBorel.At(lower, upper),
													lebesgue_measure.OuterMeasureClosedInterval.At(lower, upper),
													extended_nonneg_real.OfRealNotInfinity.At(c.TermAs[Real]("&n - -&n"))))
										})),
									Case(
										"the Archimedean bounds cover every real",
										BySets(real_archimedean.ExistsNumBounds))))
						}))))
		}),
})}
