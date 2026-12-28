// representation.go — L is integration against its outer measure μ, and
// μ is the only positive Radon measure that is. A test with values in
// [0, 1] that vanishes off a compact set C and is 1 on a compact set D has
// its value and its integral both between μ(D) and μ(C). A nonnegative
// test bounded by N·δ is cut into N layers, the clamps of f/δ, f/δ − 1, …
// to [0, 1], each between the compact set where f reaches its level and
// the next, so L(f) and its integral differ by at most δ times the measure
// of the set off which f vanishes; δ being arbitrary they agree, and a
// signed test is |f| less the nonnegative |f| − f. A positive Radon
// measure is determined by its integrals of the tests: a cutoff between a
// compact set K and an open set V around it bounds the measure of K by
// its integral, which bounds the other measure of V, and inner regularity
// by compact sets carries the agreement to every Borel set. The
// Riesz–Markov theorem gathers the two.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// TestIntegral — on a locally compact metrizable space, every test f is
// integrable against the outer measure μ of L, and its integral is L(f);
// μ is a measure on the Borel sets, finite on compact sets, with no
// countability asked of the space. A test with values in [0, 1] that
// vanishes off a compact set C and is 1 on a compact set D has its value
// under L and its integral both between μ(D) and μ(C) (TestBelowOuter,
// OuterBelowTest). A nonnegative test bounded by N·δ that vanishes off a
// compact set C is cut into N such layers, so L and the integral differ on
// it by at most δ·μ(C). On a nonnegative test L is therefore integration:
// for every n ≥ 1 the test is within μ(K)/n of its integral, K being a
// compact set off which it vanishes. And f is |f| less |f| − f, two
// nonnegative tests, while both L and the integral are linear.
var TestIntegral = testIntegralThm{family.Add(registry.ProofEntry{
	Name: "TestIntegral",
	Key:  "prop_4ffc20327c5d48b9",
	Build: family.Sections(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f:(A → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"f ∈ radon_tests(T)",
		},
		Conclusion: "real_integrable(⋃T, borel_sets(T), radon_outer(T, L), f) ∧ «integral»(f) = L(f)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Every test is integrable against the outer measure μ of L, a
		// measure on the Borel sets (BorelMeasure) that is finite on compact
		// sets (CompactOuterFinite): that is what the integrability of a test
		// asks of a measure (TestIntegrable).
		integrableTest := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f:(A → real).",
			Hypotheses: []string{
				"metrizable_space(T)",
				"locally_compact_space(T)",
				"positive_functional(T, L)",
				"f ∈ radon_tests(T)",
			},
			Conclusion: "real_integrable(⋃T, borel_sets(T), radon_outer(T, L), f)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			L *Arrow[Fun[A, Real], Real],
			f *Arrow[A, Real],
			metrizable, locallyCompact, functional, test Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			hausdorff := a.Have(
				"and Hausdorff",
				"hausdorff(T)",
				By(metrizable, metric_space.MetrizableHausdorff))
			measure := a.Have(
				"the outer measure μ of L is a measure on the Borel sets",
				"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
				By(metrizable, locallyCompact, functional, BorelMeasure))
			finite := a.Have(
				"and finite on compact sets",
				"∀K:set(A). compact_in(T, K) ⇒ radon_outer(T, L, K) ≠ extended_infinity",
				By(metrizable, locallyCompact, functional, CompactOuterFinite))
			mu := a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)")
			a.Show(
				"so the test f is integrable for μ",
				By(top, hausdorff, measure, finite, test, TestIntegrable.At(T, mu, f)))
		})
		// A test φ with values in [0, 1] that vanishes off a compact set C
		// and is 1 on a compact set D has its value under L and its
		// integral against the outer measure μ of L both between μ(D) and
		// μ(C). For L(φ) these are the two comparisons of a test with the
		// outer measure (TestBelowOuter, OuterBelowTest), μ being finite on
		// compact sets (CompactOuterFinite); for the integral, φ lies
		// between the indicators of D and C.
		betweenMeasures := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀φ:(A → real). ∀C D:set(A).",
			Hypotheses: []string{
				"metrizable_space(T)",
				"locally_compact_space(T)",
				"positive_functional(T, L)",
				"φ ∈ radon_tests(T)",
				"∀x:A. &0 ≤ φ(x) ∧ φ(x) ≤ &1",
				"compact_in(T, C)",
				"∀x:A. x ∉ C ⇒ φ(x) = &0",
				"compact_in(T, D)",
				"∀x:A. x ∈ D ⇒ φ(x) = &1",
			},
			Conclusion: "extended_to_real(radon_outer(T, L, D)) ≤ L(φ) ∧ " +
				"L(φ) ≤ extended_to_real(radon_outer(T, L, C)) ∧ " +
				"extended_to_real(radon_outer(T, L, D)) ≤ «integral»(φ) ∧ " +
				"«integral»(φ) ≤ extended_to_real(radon_outer(T, L, C))",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			L *Arrow[Fun[A, Real], Real],
			φ *Arrow[A, Real],
			C, D *Expr[Set[A]],
			metrizable, locallyCompact, functional, test, bounded, compactC, offC, compactD, onD Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			hausdorff := a.Have(
				"and Hausdorff",
				"hausdorff(T)",
				By(metrizable, metric_space.MetrizableHausdorff))
			measure := a.Have(
				"the outer measure μ of L is a measure on the Borel sets",
				"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
				By(metrizable, locallyCompact, functional, BorelMeasure))
			finiteC := a.Have(
				"μ(C) is finite, C being compact",
				"radon_outer(T, L, C) ≠ extended_infinity",
				By(metrizable, locallyCompact, functional, compactC, CompactOuterFinite))
			finiteD := a.Have(
				"and so is μ(D)",
				"radon_outer(T, L, D) ≠ extended_infinity",
				By(metrizable, locallyCompact, functional, compactD, CompactOuterFinite))
			nonnegative := a.Have(
				"φ is a nonnegative test, so L(φ) ≥ 0",
				"&0 ≤ L(φ)",
				By(functional, test, bounded, At(PositiveFunctionalNonneg, T, L, φ)))
			closedC := a.Have(
				"C is closed, a compact set of a Hausdorff space",
				"closed_in(T, C)",
				By(top, hausdorff, compactC, compact.CompactClosed))
			aboveL := a.Have(
				"μ(C) is at least L(φ)",
				"extended_of_real(L(φ)) ≤ radon_outer(T, L, C)",
				By(closedC, test, bounded, offC, TestBelowOuter))
			inSpace := a.Have(
				"D lies in the space",
				"D ⊆ ⋃T",
				By(compactD, compact.CompactInDef))
			nonnegativeφ := a.Have(
				"φ is nonnegative",
				"∀x:A. &0 ≤ φ(x)",
				By(bounded))
			atLeastOne := a.Have(
				"and at least 1 on D",
				"∀x:A. x ∈ D ⇒ &1 ≤ φ(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inD := b.Assume()
					b.Show(
						"φ is 1 there",
						ByArith(GroupPremises(inD, onD.At(x))))
				}))
			belowL := a.Have(
				"μ(D) is at most L(φ)",
				"radon_outer(T, L, D) ≤ extended_of_real(L(φ))",
				By(top, functional, test, nonnegativeφ, inSpace, atLeastOne, OuterBelowTest))
			valueφ := a.TermAs[Real]("L(φ)")
			upperL := a.Have(
				"so L(φ) ≤ μ(C), μ(C) being finite",
				"L(φ) ≤ extended_to_real(radon_outer(T, L, C))",
				By(
					aboveL,
					nonnegative,
					finiteC,
					extended_nonneg_real.ExtendedLeDef.At(
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(φ))"),
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C)")),
					extended_nonneg_real.ToRealOfReal.At(valueφ)))
			lowerL := a.Have(
				"and μ(D) ≤ L(φ)",
				"extended_to_real(radon_outer(T, L, D)) ≤ L(φ)",
				By(
					belowL,
					nonnegative,
					extended_nonneg_real.LeOfRealFinite.At(
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, D)"), valueφ)))
			integrable := a.Have(
				"φ is integrable for μ",
				"real_integrable(⋃T, borel_sets(T), radon_outer(T, L), φ)",
				By(metrizable, locallyCompact, functional, test, At(integrableTest, T, L, φ)))
			borelC := a.Have(
				"C is Borel",
				"C ∈ borel_sets(T)",
				By(top, hausdorff, compactC, borel_space.CompactBorel))
			borelD := a.Have(
				"and so is D",
				"D ∈ borel_sets(T)",
				By(top, hausdorff, compactD, borel_space.CompactBorel))
			belowC := a.Have(
				"φ lies below the indicator of C",
				"∀x:A. x ∈ ⋃T ⇒ φ(x) ≤ COND(x ∈ C, &1, &0)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Assume()
					b.Show(
						"φ ≤ 1, and φ vanishes off C",
						ByArith(offC.At(x), bounded.At(x)))
				}))
			aboveD := a.Have(
				"and above the indicator of D",
				"∀x:A. x ∈ ⋃T ⇒ COND(x ∈ D, &1, &0) ≤ φ(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Assume()
					b.Show(
						"φ ≥ 0, and φ is 1 on D",
						ByArith(onD.At(x), bounded.At(x)))
				}))
			space := a.TermAs[Set[A]]("⋃T")
			borel := a.TermAs[Set[Set[A]]]("borel_sets(T)")
			mu := a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)")
			one := a.TermAs[Real]("&1")
			indicatorC := a.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ C, &1, &0)")
			indicatorD := a.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ D, &1, &0)")
			upperIntegral := a.Have(
				"so the integral of φ is at most that of the indicator of C, which is μ(C)",
				"«integral»(φ) ≤ extended_to_real(radon_outer(T, L, C))",
				ByArith(
					measure,
					borelC,
					finiteC,
					integrable,
					belowC,
					measure_integral.IntegrableIndicator.At(space, borel, mu, C, one),
					measure_integral.IntegralIndicator.At(space, borel, mu, C, one),
					measure_integral.IntegralMono.At(space, borel, mu, φ, indicatorC)))
			lowerIntegral := a.Have(
				"and at least that of the indicator of D, which is μ(D)",
				"extended_to_real(radon_outer(T, L, D)) ≤ «integral»(φ)",
				ByArith(
					measure,
					borelD,
					finiteD,
					integrable,
					aboveD,
					measure_integral.IntegrableIndicator.At(space, borel, mu, D, one),
					measure_integral.IntegralIndicator.At(space, borel, mu, D, one),
					measure_integral.IntegralMono.At(space, borel, mu, indicatorD, φ)))
			a.Show(
				"the four bounds",
				By(lowerL, upperL, lowerIntegral, upperIntegral))
		})
		// For a test f and δ > 0, the clamp of f/δ to [0, 1] is a test: it
		// is the clamp, a continuous map of the line, after the continuous
		// f/δ, and it vanishes where f does.
		clampIsTest := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀f:(A → real). ∀δ:real.",
			Hypotheses: []string{
				"is_topology(T)",
				"f ∈ radon_tests(T)",
				"&0 < δ",
			},
			Conclusion: "(λx:A. max(&0, min(&1, f(x) / δ))) ∈ radon_tests(T)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			f *Arrow[A, Real],
			δ *Expr[Real],
			top, test, positiveδ Fact,
		) {
			fParts := a.Conjuncts(
				a.Unfolded(test, RadonTestsDef),
				"f is continuous",
				"f vanishes off a compact set")
			_, vanishing := a.UnpackAs[Set[A]](fParts[1], "K")
			kParts := a.Conjuncts(
				vanishing,
				"K is compact",
				"f vanishes off K")
			quotient := a.Have(
				"f/δ is continuous, δ being positive",
				"continuous_map(T, real_topology, λx:A. f(x) / δ)",
				By(
					top,
					positiveδ,
					fParts[0],
					real_valued.ContinuousRealConstant.At(T, δ),
					real_valued.ContinuousRealDiv.At(T, f, a.TermAs[Fun[A, Real]]("λx:A. δ"))))
			composite := a.Have(
				"so is the clamp to [0, 1] after it",
				"continuous_map(T, real_topology, (λz:real. max(&0, min(&1, z))) ∘ (λx:A. f(x) / δ))",
				By(
					continuous.Compose.Read(quotient),
					real_continuous.ClampContinuous.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"))))
			clamp := a.Simplified(composite, Fwd(functions.ComposeApply))
			vanishes := a.Have(
				"the clamp vanishes off K, where f does",
				"∀x:A. x ∉ K ⇒ max(&0, min(&1, f(x) / δ)) = &0",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					outside := b.Assume()
					b.Show(
						"f(x) = 0 there",
						ByArith(GroupPremises(outside, kParts[1].At(x))))
				}))
			a.Show(
				"so the clamp is a test",
				Unfold(RadonTestsDef),
				By(clamp, kParts[0], vanishes))
		})
		// For δ > 0, a nonnegative test f bounded by N·δ that vanishes off
		// a compact set C has L(f) within δ·μ(C) of its integral against
		// the outer measure μ of L. By induction on N. The first layer φ,
		// the clamp of f/δ to [0, 1], vanishes off C and is 1 on the
		// compact set D where f reaches δ, so L(φ) and its integral both
		// lie between μ(D) and μ(C). The rest r = f − δ·φ is bounded by N·δ
		// when f is by (N + 1)·δ and vanishes off D, so by induction L(r)
		// and its integral are within δ·μ(D). L and the integral being
		// linear, the two errors add to at most δ·μ(C).
		layerEstimate := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀δ:real. ∀N:num. ∀f:(A → real). ∀C:set(A).",
			Hypotheses: []string{
				"metrizable_space(T)",
				"locally_compact_space(T)",
				"positive_functional(T, L)",
				"&0 < δ",
				"f ∈ radon_tests(T)",
				"∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &N * δ",
				"compact_in(T, C)",
				"∀x:A. x ∉ C ⇒ f(x) = &0",
			},
			Conclusion: "|L(f) - «integral»(f)| ≤ δ * extended_to_real(radon_outer(T, L, C))",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			L *Arrow[Fun[A, Real], Real],
			δ *Expr[Real],
			metrizable, locallyCompact, functional, positiveδ Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			hausdorff := a.Have(
				"and Hausdorff",
				"hausdorff(T)",
				By(metrizable, metric_space.MetrizableHausdorff))
			measure := a.Have(
				"the outer measure μ of L is a measure on the Borel sets",
				"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
				By(metrizable, locallyCompact, functional, BorelMeasure))
			space := a.TermAs[Set[A]]("⋃T")
			borel := a.TermAs[Set[Set[A]]]("borel_sets(T)")
			mu := a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)")
			a.Induct("N")
			a.Base(
				"with N = 0, f vanishes, and so do L(f) and its integral",
				func(b *Argument) {
					f := b.FixAs[Fun[A, Real]]("f")
					b.FixAs[Set[A]]("C")
					parts := b.Conjuncts(
						b.Assume(),
						"f is a test",
						"between 0 and 0·δ",
						"C is compact",
						"f vanishes off C")
					zero := b.Have(
						"f vanishes everywhere",
						"∀x:A. f(x) = &0",
						b.ForEach(func(x *Expr[A]) Action { return ByArith(parts[1].At(x)) }))
					minusTwo := b.TermAs[Real]("-&2")
					negated := b.Have(
						"−2·f + f, which is −f, is a test",
						"(λx:A. -&2 * f(x) + f(x)) ∈ radon_tests(T)",
						By(top, parts[0], TestCombination.At(T, f, f, minusTwo)))
					negatedNonnegative := b.Have(
						"and nonnegative, f being 0",
						"∀x:A. &0 ≤ -&2 * f(x) + f(x)",
						b.ForEach(func(x *Expr[A]) Action { return ByArith(zero.At(x)) }))
					value := b.Have(
						"so L(f) = 0, both L(f) and L(−f) = −L(f) being nonnegative",
						"L(f) = &0",
						ByArith(
							functional,
							parts[0],
							parts[1],
							At(PositiveFunctionalLinear, T, L, f, f, minusTwo),
							At(PositiveFunctionalNonneg, T, L, f),
							GroupPremises(
								functional,
								negated,
								negatedNonnegative,
								At(PositiveFunctionalNonneg, T, L, b.TermAs[Fun[A, Real]]("λx:A. -&2 * f(x) + f(x)")))))
					integral := b.Have(
						"and the integral of the zero function vanishes",
						"«integral»(f) = &0",
						By(Normalized, zero, measure_integral.IntegralZero.At(space, borel, mu)))
					b.Show(
						"so L(f) and its integral agree",
						ByArith(
							value,
							integral,
							positiveδ,
							extended_nonneg_real.ToRealNonneg.At(
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C)"))))
				})
			a.Step(
				"one level more: the first layer of f and the rest",
				func(b *Argument, induction Fact) {
					f := b.FixAs[Fun[A, Real]]("f")
					C := b.FixAs[Set[A]]("C")
					parts := b.Conjuncts(
						b.Assume(),
						"f is a test",
						"between 0 and (N + 1)·δ",
						"C is compact",
						"f vanishes off C")
					fParts := b.Conjuncts(
						b.Unfolded(parts[0], RadonTestsDef),
						"f is continuous",
						"f vanishes off a compact set")
					φ, φDef := b.LetAs[Fun[A, Real]]("φ", "λx:A. max(&0, min(&1, f(x) / δ))")
					φTest := b.Have(
						"the first layer φ, the clamp of f/δ to [0, 1], is a test",
						"φ ∈ radon_tests(T)",
						φDef.Rw(),
						By(top, parts[0], positiveδ, At(clampIsTest, T, f, δ)))
					φBounds := b.Have(
						"with values in [0, 1]",
						"∀x:A. &0 ≤ φ(x) ∧ φ(x) ≤ &1",
						b.ForEach(func(x *Expr[A]) Action { return ByArith(φDef) }))
					φOff := b.Have(
						"vanishing off C",
						"∀x:A. x ∉ C ⇒ φ(x) = &0",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							outside := c.Assume()
							c.Show(
								"f vanishes there",
								ByArith(φDef, GroupPremises(outside, parts[3].At(x))))
						}))
					D, dDef := b.LetAs[Set[A]]("D", "C ∩ {x:A | x ∈ ⋃T ∧ δ ≤ f(x)}")
					level := b.Have(
						"the points where f reaches δ form a closed set",
						"closed_in(T, {x:A | x ∈ ⋃T ∧ δ ≤ f(x)})",
						By(
							top,
							fParts[0],
							real_valued.ContinuousRealConstant.At(T, δ),
							real_valued.ClosedWhereLessEq.At(T, b.TermAs[Fun[A, Real]]("λx:A. δ"), f)))
					closedC := b.Have(
						"C is closed, a compact set of a Hausdorff space",
						"closed_in(T, C)",
						By(top, hausdorff, parts[2], compact.CompactClosed))
					insideC := b.Have(
						"the part of C where f reaches δ lies in C",
						"C ∩ {x:A | x ∈ ⋃T ∧ δ ≤ f(x)} ⊆ C",
						BySets())
					compactD := b.Have(
						"so D, a closed subset of the compact C, is compact",
						"compact_in(T, D)",
						dDef.Rw(),
						By(
							closedC,
							level,
							parts[2],
							insideC,
							topological_space.InterClosed.Read(top),
							compact.ClosedSubsetCompact))
					reaches := b.Have(
						"f reaches δ on D",
						"∀x:A. x ∈ D ⇒ δ ≤ f(x)",
						BySets(dDef))
					φOnD := b.Have(
						"so φ is 1 on D",
						"∀x:A. x ∈ D ⇒ φ(x) = &1",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							inD := c.Assume()
							c.Show(
								"f/δ is at least 1 there",
								ByArith(φDef, positiveδ, GroupPremises(inD, reaches.At(x))))
						}))
					between := b.Have(
						"L(φ) and the integral of φ both lie between μ(D) and μ(C)",
						"extended_to_real(radon_outer(T, L, D)) ≤ L(φ) ∧ "+
							"L(φ) ≤ extended_to_real(radon_outer(T, L, C)) ∧ "+
							"extended_to_real(radon_outer(T, L, D)) ≤ «integral»(φ) ∧ "+
							"«integral»(φ) ≤ extended_to_real(radon_outer(T, L, C))",
						By(
							metrizable,
							locallyCompact,
							functional,
							φTest,
							φBounds,
							parts[2],
							φOff,
							compactD,
							φOnD,
							At(betweenMeasures, T, L, φ, C, D)))
					minusδ := b.TermAs[Real]("-δ")
					r, rDef := b.LetAs[Fun[A, Real]]("r", "λx:A. -δ * φ(x) + f(x)")
					rTest := b.Have(
						"the rest r = f − δ·φ is a test",
						"r ∈ radon_tests(T)",
						rDef.Rw(),
						By(top, φTest, parts[0], TestCombination.At(T, φ, f, minusδ)))
					rBounds := b.Have(
						"between 0 and N·δ",
						"∀x:A. &0 ≤ r(x) ∧ r(x) ≤ &N * δ",
						b.ForEach(func(x *Expr[A]) Action {
							return ByArith(rDef, φDef, positiveδ, parts[1].At(x))
						}))
					inSpace := b.Have(
						"C lies in the space",
						"C ⊆ ⋃T",
						By(parts[2], compact.CompactInDef))
					offD := b.Have(
						"off D, a point lies off C or f is below δ there",
						"∀x:A. x ∉ D ⇒ x ∉ C ∨ ¬(δ ≤ f(x))",
						BySets(dDef, inSpace))
					rOff := b.Have(
						"so r vanishes off D",
						"∀x:A. x ∉ D ⇒ r(x) = &0",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							outside := c.Assume()
							c.Cases(c.Term("x ∈ C"))
							c.When(
								"in C, f is below δ, so φ is f/δ and r vanishes",
								func(d *Argument, inC Fact) {
									d.Show(
										"r(x) = f(x) − δ·(f(x)/δ)",
										ByArith(inC, GroupPremises(outside, offD.At(x)), parts[1].At(x), rDef, φDef, positiveδ))
								})
							c.Otherwise(
								"off C, f and so φ and r vanish",
								func(d *Argument, outC Fact) {
									d.Show(
										"f(x) = 0",
										ByArith(GroupPremises(outC, parts[3].At(x)), rDef, φDef, positiveδ))
								})
						}))
					rest := b.Have(
						"by induction, L(r) is within δ·μ(D) of its integral",
						"|L(r) - «integral»(r)| ≤ δ * extended_to_real(radon_outer(T, L, D))",
						By(induction.At(r, D), rTest, rBounds, compactD, rOff))
					valueR := b.Have(
						"L(r) = −δ·L(φ) + L(f), L being linear",
						"L(r) = -δ * L(φ) + L(f)",
						ByArith(rDef, functional, φTest, parts[0], At(PositiveFunctionalLinear, T, L, φ, f, minusδ)))
					integrableφ := b.Have(
						"φ is integrable",
						"real_integrable(⋃T, borel_sets(T), radon_outer(T, L), φ)",
						By(metrizable, locallyCompact, functional, φTest, At(integrableTest, T, L, φ)))
					integrableF := b.Have(
						"and so is f",
						"real_integrable(⋃T, borel_sets(T), radon_outer(T, L), f)",
						By(metrizable, locallyCompact, functional, parts[0], At(integrableTest, T, L, f)))
					integralR := b.Have(
						"likewise for the integral",
						"«integral»(r) = -δ * «integral»(φ) + «integral»(f)",
						ByArith(
							rDef,
							measure,
							integrableφ,
							integrableF,
							measure_integral.IntegrableScale.At(space, borel, mu, φ, minusδ),
							measure_integral.IntegralScale.At(space, borel, mu, φ, minusδ),
							measure_integral.IntegralAdd.At(space, borel, mu, b.TermAs[Fun[A, Real]]("λx:A. -δ * φ(x)"), f)))
					b.Show(
						"the error at f is the error at r plus δ times the error at φ, at most δ·μ(D) + δ·(μ(C) − μ(D))",
						ByArith(valueR, integralR, rest, positiveδ, between))
				})
		})
		// On the nonnegative tests L is integration against its outer
		// measure μ. A nonnegative test f vanishes off a compact set K and
		// is bounded by some M; for n ≥ 1 it is bounded by N/n for some N,
		// so L(f) is within μ(K)/n of its integral by the layer estimate,
		// and n times the error is at most μ(K) for every n, which leaves
		// no room for a positive error.
		onNonnegative := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f:(A → real).",
			Hypotheses: []string{
				"metrizable_space(T)",
				"locally_compact_space(T)",
				"positive_functional(T, L)",
				"f ∈ radon_tests(T)",
				"∀x:A. &0 ≤ f(x)",
			},
			Conclusion: "«integral»(f) = L(f)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			L *Arrow[Fun[A, Real], Real],
			f *Arrow[A, Real],
			metrizable, locallyCompact, functional, test, nonnegative Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			fParts := a.Conjuncts(
				a.Unfolded(test, RadonTestsDef),
				"f is continuous",
				"f vanishes off a compact set")
			K, vanishing := a.UnpackAs[Set[A]](fParts[1], "K")
			kParts := a.Conjuncts(
				vanishing,
				"K is compact",
				"f vanishes off K")
			M, bound := a.UnpackAs[Real](GroupPremises(top, test, At(TestBounded, T, f)), "M")
			multiples := a.Have(
				"for n ≥ 1, n times the error is at most μ(K)",
				"∀n:num. 1 ≤ n ⇒ &n * |L(f) - «integral»(f)| ≤ extended_to_real(radon_outer(T, L, K))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					large := b.Assume()
					δ := b.TermAs[Real]("real_inv(&n)")
					positiveδ := b.Have(
						"1/n is positive",
						"&0 < real_inv(&n)",
						ByArith(large))
					N, above := b.UnpackAs[Nat](
						GroupPremises(positiveδ, real_archimedean.Archimedean.At(δ, M)),
						"N")
					layers := b.Have(
						"f lies between 0 and N/n",
						"∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &N * real_inv(&n)",
						b.ForEach(func(x *Expr[A]) Action { return ByArith(nonnegative.At(x), bound.At(x), above) }))
					estimate := b.Have(
						"so L(f) is within μ(K)/n of its integral",
						"|L(f) - «integral»(f)| ≤ real_inv(&n) * extended_to_real(radon_outer(T, L, K))",
						By(
							GroupPremises(
								metrizable,
								locallyCompact,
								functional,
								positiveδ,
								test,
								layers,
								kParts[0],
								kParts[1],
								At(layerEstimate, T, L, δ, N, f, K))))
					b.Show(
						"multiplying by n",
						ByArith(large, estimate))
				}))
			vanishes := a.Have(
				"so the error vanishes",
				"|L(f) - «integral»(f)| ≤ &0",
				By(
					multiples,
					real_archimedean.NonposOfBoundedMultiples.At(
						a.TermAs[Real]("|L(f) - «integral»(f)|"),
						a.TermAs[Real]("extended_to_real(radon_outer(T, L, K))"))))
			a.Show(
				"and L(f) is the integral",
				ByArith(vanishes))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			L *Arrow[Fun[A, Real], Real],
			f *Arrow[A, Real],
			metrizable, locallyCompact, functional, test Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			measure := a.Have(
				"the outer measure μ of L is a measure on the Borel sets",
				"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
				By(metrizable, locallyCompact, functional, BorelMeasure))
			fParts := a.Conjuncts(
				a.Unfolded(test, RadonTestsDef),
				"f is continuous",
				"f vanishes off a compact set")
			_, vanishing := a.UnpackAs[Set[A]](fParts[1], "K")
			kParts := a.Conjuncts(
				vanishing,
				"K is compact",
				"f vanishes off K")
			sizeOff := a.Have(
				"|f| vanishes off K",
				"∀x:A. x ∉ K ⇒ |f(x)| = &0",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					outside := b.Assume()
					b.Show(
						"f does",
						ByArith(GroupPremises(outside, kParts[1].At(x))))
				}))
			sizeContinuous := a.Have(
				"and is continuous",
				"continuous_map(T, real_topology, λx:A. |f(x)|)",
				By(top, fParts[0], real_valued.ContinuousRealAbs))
			sizeTest := a.Have(
				"so |f| is a test",
				"(λx:A. |f(x)|) ∈ radon_tests(T)",
				Unfold(RadonTestsDef),
				By(sizeContinuous, kParts[0], sizeOff))
			size := a.TermAs[Fun[A, Real]]("λx:A. |f(x)|")
			minusOne := a.TermAs[Real]("-&1")
			excessTest := a.Have(
				"and so is |f| − f",
				"(λx:A. -&1 * f(x) + |f(x)|) ∈ radon_tests(T)",
				By(top, test, sizeTest, TestCombination.At(T, f, size, minusOne)))
			sizeNonnegative := a.Have(
				"|f| is nonnegative",
				"∀x:A. &0 ≤ |f(x)|",
				a.ForEach(func(x *Expr[A]) Action { return ByArith() }))
			excessNonnegative := a.Have(
				"and so is |f| − f",
				"∀x:A. &0 ≤ -&1 * f(x) + |f(x)|",
				a.ForEach(func(x *Expr[A]) Action { return ByArith() }))
			sizeIntegral := a.Have(
				"on |f|, L is integration",
				"«integral»(λx:A. |f(x)|) = L(λx:A. |f(x)|)",
				By(
					metrizable,
					locallyCompact,
					functional,
					sizeTest,
					sizeNonnegative,
					At(onNonnegative, T, L, size)))
			excessIntegral := a.Have(
				"and on |f| − f",
				"«integral»(λx:A. -&1 * f(x) + |f(x)|) = L(λx:A. -&1 * f(x) + |f(x)|)",
				By(
					metrizable,
					locallyCompact,
					functional,
					excessTest,
					excessNonnegative,
					At(onNonnegative, T, L, a.TermAs[Fun[A, Real]]("λx:A. -&1 * f(x) + |f(x)|"))))
			integrable := a.Have(
				"f is integrable",
				"real_integrable(⋃T, borel_sets(T), radon_outer(T, L), f)",
				By(metrizable, locallyCompact, functional, test, At(integrableTest, T, L, f)))
			sizeIntegrable := a.Have(
				"and so is |f|",
				"real_integrable(⋃T, borel_sets(T), radon_outer(T, L), λx:A. |f(x)|)",
				By(metrizable, locallyCompact, functional, sizeTest, At(integrableTest, T, L, size)))
			space := a.TermAs[Set[A]]("⋃T")
			borel := a.TermAs[Set[Set[A]]]("borel_sets(T)")
			mu := a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)")
			a.Show(
				"L and the integral are linear, and agree on |f| and on |f| − f",
				ByArith(
					functional,
					test,
					sizeTest,
					At(PositiveFunctionalLinear, T, L, f, size, minusOne),
					sizeIntegral,
					excessIntegral,
					measure,
					integrable,
					sizeIntegrable,
					measure_integral.IntegrableScale.At(space, borel, mu, f, minusOne),
					measure_integral.IntegralScale.At(space, borel, mu, f, minusOne),
					measure_integral.IntegralAdd.At(
						space, borel, mu, a.TermAs[Fun[A, Real]]("λx:A. -&1 * f(x)"), size)))
		})
	}),
})}

// RadonUnique — two positive Radon measures on a locally compact
// metrizable space that integrate every test alike agree on the Borel
// sets. Of two such measures m and n, n gives a compact set K at most the
// measure m gives it: for an open V around K a cutoff f is 1 on K, takes
// values in [0, 1] and vanishes off a compact C inside V, so
// n(K) ≤ ∫f dn = ∫f dm ≤ m(C) ≤ m(V), and m(K) is the infimum of m(V)
// over those V. So the two agree on compact sets, and each measure of a
// Borel set is the supremum of its measures of the compact subsets.
var RadonUnique = radonUniqueThm{family.Add(registry.ProofEntry{
	Name: "RadonUnique",
	Key:  "prop_202bdd754d842958",
	Build: family.Sections(Statement{
		Binders: "∀T:set(set(A)). ∀m n:(set(A) → extended_nonneg_real). ∀B:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_radon(T, m)",
			"positive_radon(T, n)",
			"∀f:(A → real). " +
				"    f ∈ radon_tests(T) ⇒ " +
				"    measure_integral(⋃T, borel_sets(T), m, f) = measure_integral(⋃T, borel_sets(T), n, f)",
			"B ∈ borel_sets(T)",
		},
		Conclusion: "m(B) = n(B)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// On a compact set, one measure is at most the other.
		compactBelow := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀m n:(set(A) → extended_nonneg_real). ∀K:set(A).",
			Hypotheses: []string{
				"metrizable_space(T)",
				"locally_compact_space(T)",
				"positive_radon(T, m)",
				"positive_radon(T, n)",
				"∀f:(A → real). " +
					"    f ∈ radon_tests(T) ⇒ " +
					"    measure_integral(⋃T, borel_sets(T), m, f) = measure_integral(⋃T, borel_sets(T), n, f)",
				"compact_in(T, K)",
			},
			Conclusion: "n(K) ≤ m(K)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			m, n *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
			K *Expr[Set[A]],
			metrizable, locallyCompact, radonM, radonN, agree, compactK Fact,
		) {
			top := a.Have(
				"a metrizable space is a topology",
				"is_topology(T)",
				By(metrizable, metric_space.MetrizableTopology))
			hausdorff := a.Have(
				"and Hausdorff",
				"hausdorff(T)",
				By(metrizable, metric_space.MetrizableHausdorff))
			_, _, metric := a.Unpack2(a.Unfolded(metrizable, metric_space.MetrizableSpaceDef), "M", "d")
			normal := a.Have(
				"and normal, the topology of a distance d on M",
				"normal_space(T)",
				By(Normalized, metric, real_valued.MetricNormal))
			mParts := a.Conjuncts(
				a.Unfolded(radonM, PositiveRadonDef),
				"m is a measure on the Borel sets",
				"finite on compact sets",
				"and regular")
			nParts := a.Conjuncts(
				a.Unfolded(radonN, PositiveRadonDef),
				"n is a measure on the Borel sets",
				"finite on compact sets",
				"and regular")
			borelK := a.Have(
				"K is Borel, a compact set of a Hausdorff space",
				"K ∈ borel_sets(T)",
				By(top, hausdorff, compactK, borel_space.CompactBorel))
			space := a.TermAs[Set[A]]("⋃T")
			borel := a.TermAs[Set[Set[A]]]("borel_sets(T)")
			one := a.TermAs[Real]("&1")
			below := a.Have(
				"n(K) is at most m(V) for every open V around K",
				"∀V:set(A). V ∈ T ∧ K ⊆ V ⇒ n(K) ≤ m(V)",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					vParts := b.Conjuncts(
						b.Assume(),
						"V is open",
						"and holds K")
					f, C, cutoff := b.Unpack2As[Fun[A, Real], Set[A]](
						GroupPremises(
							top,
							normal,
							hausdorff,
							locallyCompact,
							compactK,
							vParts[0],
							vParts[1],
							At(CutoffFunction, T, K, V)),
						"f", "C")
					fParts := b.Conjuncts(
						cutoff,
						"f is continuous",
						"C is compact",
						"C lies in V",
						"f takes values in [0, 1]",
						"f is 1 on K",
						"f vanishes off C")
					test := b.Have(
						"the cutoff f is a test",
						"f ∈ radon_tests(T)",
						Unfold(RadonTestsDef),
						By(fParts[0], fParts[1], fParts[5]))
					aboveK := b.Have(
						"f lies above the indicator of K",
						"∀x:A. x ∈ ⋃T ⇒ COND(x ∈ K, &1, &0) ≤ f(x)",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							c.Assume()
							c.Show(
								"f ≥ 0, and f is 1 on K",
								ByArith(fParts[4].At(x), fParts[3].At(x)))
						}))
					belowC := b.Have(
						"and below the indicator of C",
						"∀x:A. x ∈ ⋃T ⇒ f(x) ≤ COND(x ∈ C, &1, &0)",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							c.Assume()
							c.Show(
								"f ≤ 1, and f vanishes off C",
								ByArith(fParts[5].At(x), fParts[3].At(x)))
						}))
					borelC := b.Have(
						"C is Borel",
						"C ∈ borel_sets(T)",
						By(top, hausdorff, fParts[1], borel_space.CompactBorel))
					indicatorK := b.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ K, &1, &0)")
					indicatorC := b.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ C, &1, &0)")
					lower := b.Have(
						"so n(K), the n-integral of the indicator of K, is at most the n-integral of f",
						"extended_to_real(n(K)) ≤ measure_integral(⋃T, borel_sets(T), n, f)",
						ByArith(
							nParts[0],
							borelK,
							GroupPremises(compactK, nParts[1].At(K)),
							GroupPremises(top, hausdorff, nParts[0], nParts[1], test, TestIntegrable.At(T, n, f)),
							aboveK,
							measure_integral.IntegrableIndicator.At(space, borel, n, K, one),
							measure_integral.IntegralIndicator.At(space, borel, n, K, one),
							measure_integral.IntegralMono.At(space, borel, n, indicatorK, f)))
					upper := b.Have(
						"and the m-integral of f is at most m(C)",
						"measure_integral(⋃T, borel_sets(T), m, f) ≤ extended_to_real(m(C))",
						ByArith(
							mParts[0],
							borelC,
							GroupPremises(fParts[1], mParts[1].At(C)),
							GroupPremises(top, hausdorff, mParts[0], mParts[1], test, TestIntegrable.At(T, m, f)),
							belowC,
							measure_integral.IntegrableIndicator.At(space, borel, m, C, one),
							measure_integral.IntegralIndicator.At(space, borel, m, C, one),
							measure_integral.IntegralMono.At(space, borel, m, f, indicatorC)))
					asReals := b.Have(
						"the two integrals of f agree, so n(K) ≤ m(C) as real numbers",
						"extended_to_real(n(K)) ≤ extended_to_real(m(C))",
						ByArith(lower, upper, GroupPremises(test, agree.At(f))))
					compared := b.Have(
						"both being finite, n(K) ≤ m(C)",
						"n(K) ≤ m(C)",
						By(
							asReals,
							GroupPremises(fParts[1], mParts[1].At(C)),
							GroupPremises(compactK, nParts[1].At(K)),
							extended_nonneg_real.ExtendedLeDef.At(
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("n(K)"),
								b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("m(C)"))))
					borelV := b.Have(
						"V is Borel, being open",
						"V ∈ borel_sets(T)",
						BySets(vParts[0], borel_space.BorelSigmaAlgebra.At(T)))
					b.Show(
						"and m(C) ≤ m(V)",
						By(
							compared,
							GroupPremises(
								mParts[0], borelC, borelV, fParts[2], measure_space.MeasureMono.At(space, borel, m, C, V)),
							extended_nonneg_real.LeTrans))
				}))
			a.Show(
				"m(K) is the infimum of m(V) over the open V around K",
				By(
					GroupPremises(borelK, mParts[2].At(K)),
					below,
					extended_nonneg_real.InfGreatest.At(
						a.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]]("{m(U) | U:set(A) | U ∈ T ∧ K ⊆ U}"),
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("n(K)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			m, n *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
			B *Expr[Set[A]],
			metrizable, locallyCompact, radonM, radonN, agree, borelB Fact,
		) {
			compacts := a.Have(
				"m and n agree on compact sets",
				"∀K:set(A). compact_in(T, K) ⇒ m(K) = n(K)",
				Derive(func(b *Argument) {
					K := b.FixAs[Set[A]]("K")
					compactK := b.Assume()
					b.Show(
						"each measure of K is at most the other",
						By(
							metrizable,
							locallyCompact,
							radonM,
							radonN,
							agree,
							compactK,
							At(compactBelow, T, m, n, K),
							At(compactBelow, T, n, m, K),
							extended_nonneg_real.LeAntisym))
				}))
			mParts := a.Conjuncts(
				a.Unfolded(radonM, PositiveRadonDef),
				"m is a measure on the Borel sets",
				"finite on compact sets",
				"and regular")
			nParts := a.Conjuncts(
				a.Unfolded(radonN, PositiveRadonDef),
				"n is a measure on the Borel sets",
				"finite on compact sets",
				"and regular")
			values := a.Have(
				"so m and n give the compact subsets of B the same measures",
				"{m(K) | K:set(A) | compact_in(T, K) ∧ K ⊆ B} = {n(K) | K:set(A) | compact_in(T, K) ∧ K ⊆ B}",
				BySets(compacts))
			a.Show(
				"each measure of B is the supremum of those",
				By(GroupPremises(borelB, mParts[2].At(B)), GroupPremises(borelB, nParts[2].At(B)), values))
		})
	}),
})}

// RadonRepresentation — the Riesz–Markov theorem: a positive linear
// functional L on the test functions of a second-countable, locally compact
// metrizable space is integration against a unique positive Radon measure.
// The measure is the outer measure μ of L, a positive Radon measure
// (RadonRegularity); every test is μ-integrable with integral L(f)
// (TestIntegral); and a positive Radon measure integrating every test to
// its value under L integrates the tests as μ does, so it is μ on the
// Borel sets (RadonUnique).
var RadonRepresentation = radonRepresentationThm{family.Add(registry.ProofEntry{
	Name: "RadonRepresentation",
	Key:  "prop_318bd562eb7c4e82",
	Reading: "Every positive linear functional on the compactly supported continuous " +
		"functions of a second-countable locally compact metrizable space is integration against " +
		"a positive Radon measure, a Borel measure that is finite on compact sets, outer regular " +
		"and inner regular by compact sets; and two such measures agree on every Borel set.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "∃m:(set(A) → extended_nonneg_real). " +
			"    positive_radon(T, m) ∧ " +
			"    (∀f:(A → real). " +
			"        f ∈ radon_tests(T) ⇒ " +
			"        real_integrable(⋃T, borel_sets(T), m, f) ∧ " +
			"        measure_integral(⋃T, borel_sets(T), m, f) = L(f)) ∧ " +
			"    (∀n:(set(A) → extended_nonneg_real). " +
			"        positive_radon(T, n) ∧ " +
			"        (∀f:(A → real). " +
			"            f ∈ radon_tests(T) ⇒ measure_integral(⋃T, borel_sets(T), n, f) = L(f)) ⇒ " +
			"        ∀B:set(A). B ∈ borel_sets(T) ⇒ n(B) = m(B))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, secondCountable, functional Fact,
	) {
		mu := a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)")
		a.Take(mu)
		radon := a.Have(
			"the outer measure μ of L is a positive Radon measure",
			"positive_radon(T, radon_outer(T, L))",
			By(metrizable, locallyCompact, secondCountable, functional, RadonRegularity))
		integrals := a.Have(
			"every test is μ-integrable, with integral its value under L",
			Statement{
				Binders:    "∀f:(A → real).",
				Hypotheses: []string{"f ∈ radon_tests(T)"},
				Conclusion: "real_integrable(⋃T, borel_sets(T), radon_outer(T, L), f) ∧ «integral»(f) = L(f)",
			},
			By(metrizable, locallyCompact, functional, TestIntegral))
		unique := a.Have(
			"a positive Radon measure integrating every test to its value under L is μ on the Borel sets",
			Statement{
				Binders: "∀n:(set(A) → extended_nonneg_real).",
				Hypotheses: []string{
					"positive_radon(T, n)",
					"∀f:(A → real). f ∈ radon_tests(T) ⇒ measure_integral(⋃T, borel_sets(T), n, f) = L(f)",
				},
				Conclusion: "∀B:set(A). B ∈ borel_sets(T) ⇒ n(B) = radon_outer(T, L, B)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("n")
				nParts := b.Conjuncts(
					b.Assume(),
					"n is a positive Radon measure",
					"integrating each test to its value under L")
				B := b.FixAs[Set[A]]("B")
				borelB := b.Assume()
				agree := b.Have(
					"so n and μ integrate every test alike",
					"∀f:(A → real). f ∈ radon_tests(T) ⇒ measure_integral(⋃T, borel_sets(T), n, f) = «integral»(f)",
					Derive(func(c *Argument) {
						f := c.FixAs[Fun[A, Real]]("f")
						test := c.Assume()
						c.Show(
							"both integrals are L(f)",
							By(GroupPremises(test, nParts[1].At(f)), GroupPremises(test, integrals.At(f))))
					}))
				b.Show(
					"so n is μ on B, two positive Radon measures integrating the tests alike being equal",
					By(metrizable, locallyCompact, nParts[0], radon, agree, borelB, At(RadonUnique, T, n, mu, B)))
			}))
		a.Show(
			"μ is the measure",
			By(radon, integrals, unique))
	}),
})}
