// test_functions.go — the test functions of a space form a space of real
// functions, each with a compact support in a Hausdorff space. A test is
// bounded, and integrable for every measure on the Borel sets that is
// finite on compact sets. A positive functional is linear on the tests and
// nonnegative at a nonnegative one, so it is monotone; and two tests
// subordinate to one set that are never both nonzero have values adding to
// at most its mass.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// TestCombination — a linear combination c·f + g of two test functions is
// a test function: it is continuous, and it vanishes off the union of the
// two compact sets off which f and g vanish.
var TestCombination = testCombinationThm{family.Add(registry.ProofEntry{
	Name: "TestCombination",
	Key:  "prop_308af7faa172ab37",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real). ∀c:real.",
		Hypotheses: []string{
			"is_topology(T)",
			"f ∈ radon_tests(T)",
			"g ∈ radon_tests(T)",
		},
		Conclusion: "(λx:A. c * f(x) + g(x)) ∈ radon_tests(T)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		c *Expr[Real],
		top, fTest, gTest Fact,
	) {
		fParts := a.Conjuncts(
			a.Unfolded(fTest, RadonTestsDef),
			"f is continuous",
			"f vanishes off a compact set")
		_, fVanishing := a.UnpackAs[Set[A]](fParts[1], "K")
		fOff := a.Conjuncts(
			fVanishing,
			"K is compact",
			"f vanishes off K")
		gParts := a.Conjuncts(
			a.Unfolded(gTest, RadonTestsDef),
			"g is continuous",
			"g vanishes off a compact set")
		_, gVanishing := a.UnpackAs[Set[A]](gParts[1], "C")
		gOff := a.Conjuncts(
			gVanishing,
			"C is compact",
			"g vanishes off C")
		continuous := a.Have(
			"c·f + g is continuous",
			"continuous_map(T, real_topology, λx:A. c * f(x) + g(x))",
			By(
				top,
				fParts[0],
				gParts[0],
				real_valued.ContinuousRealConstant,
				real_valued.ContinuousRealMul,
				real_valued.ContinuousRealAdd))
		compactBoth := a.Have(
			"K ∪ C is compact",
			"compact_in(T, K ∪ C)",
			By(fOff[0], gOff[0], compact.CompactUnion))
		vanishes := a.Have(
			"c·f + g vanishes off K ∪ C",
			"∀x:A. x ∉ K ∪ C ⇒ c * f(x) + g(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Have(
					"x lies outside K and outside C",
					"x ∉ K ∧ x ∉ C",
					BySets(b.Assume()))
				b.Show(
					"so f and g both vanish at x",
					ByArith(GroupPremises(outside, fOff[1].At(x)), GroupPremises(outside, gOff[1].At(x))))
			}))
		a.Show(
			"so c·f + g is a test",
			Unfold(RadonTestsDef),
			By(continuous, compactBoth, vanishes))
	}),
})}

// TestSum — the sum f + g of two test functions is a test function: it is
// the combination 1·f + g.
var TestSum = testSumThm{family.Add(registry.ProofEntry{
	Name: "TestSum",
	Key:  "prop_213927b1c1b800bd",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"f ∈ radon_tests(T)",
			"g ∈ radon_tests(T)",
		},
		Conclusion: "(λx:A. f(x) + g(x)) ∈ radon_tests(T)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f, g *Arrow[A, Real], top, fTest, gTest Fact) {
		combination := a.Have(
			"the combination 1·f + g is a test",
			"(λx:A. &1 * f(x) + g(x)) ∈ radon_tests(T)",
			By(top, fTest, gTest, At(TestCombination, T, f, g, a.TermAs[Real]("&1"))))
		a.Show(
			"and 1·f(x) is f(x)",
			By(a.Simplified(combination, Fwd(real_construction.MulLeftId))))
	}),
})}

// TestSupportCompact — the support of a test function, the closure of the
// set where it is nonzero, is compact: the function vanishes off a compact
// set K, closed in a Hausdorff space, so the support lies in K and is a
// closed subset of a compact set.
var TestSupportCompact = testSupportCompactThm{family.Add(registry.ProofEntry{
	Name: "TestSupportCompact",
	Key:  "prop_6a4446e0ce28b958",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(T)",
			"f ∈ radon_tests(T)",
		},
		Conclusion: "compact_in(T, «support»(f))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], top, hausdorff, test Fact) {
		parts := a.Conjuncts(
			a.Unfolded(test, RadonTestsDef),
			"f is continuous",
			"f vanishes off a compact set")
		_, vanishing := a.UnpackAs[Set[A]](parts[1], "K")
		facts := a.Conjuncts(
			vanishing,
			"K is compact",
			"f vanishes off K")
		nonzero := a.Have(
			"f is nonzero only on K",
			"{x:A | f(x) ≠ &0} ⊆ K",
			BySets(facts[1]))
		closedK := a.Have(
			"K is closed, a compact set of a Hausdorff space",
			"closed_in(T, K)",
			By(hausdorff, top, facts[0], compact.CompactClosed))
		inside := a.Have(
			"so the support of f lies in K",
			"«support»(f) ⊆ K",
			By(closedK, nonzero, topological_space.ClosureMinimal))
		inSpace := a.Have(
			"K lies in the space",
			"K ⊆ ⋃T",
			By(facts[0], compact.CompactInDef))
		nonzeroInSpace := a.Have(
			"so does the nonzero set of f",
			"{x:A | f(x) ≠ &0} ⊆ ⋃T",
			BySets(nonzero, inSpace))
		closedSupport := a.Have(
			"the support is closed",
			"closed_in(T, «support»(f))",
			By(top, nonzeroInSpace, topological_space.ClosureClosed))
		a.Show(
			"a closed subset of a compact set is compact",
			By(closedSupport, facts[0], inside, compact.ClosedSubsetCompact))
	}),
})}

// TestBounded — a test function is bounded: it vanishes off a compact set
// K, and on K, when K is not empty, its absolute value, a continuous
// function, attains a largest value.
var TestBounded = testBoundedThm{family.Add(registry.ProofEntry{
	Name: "TestBounded",
	Key:  "prop_9495ad446be554",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀f:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"f ∈ radon_tests(T)",
		},
		Conclusion: "∃M:real. ∀x:A. |f(x)| ≤ M",
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], top, test Fact) {
		fParts := a.Conjuncts(
			a.Unfolded(test, RadonTestsDef),
			"f is continuous",
			"f vanishes off a compact set")
		K, vanishing := a.UnpackAs[Set[A]](fParts[1], "K")
		kParts := a.Conjuncts(
			vanishing,
			"K is compact",
			"f vanishes off K")
		size := a.Have(
			"|f| is continuous",
			"continuous_map(T, real_topology, λx:A. |f(x)|)",
			By(top, fParts[0], real_valued.ContinuousRealAbs))
		a.Cases(a.Term("K = ∅"))
		a.When(
			"with K empty, f vanishes everywhere and 0 bounds it",
			func(b *Argument, empty Fact) {
				zero := b.Have(
					"f vanishes everywhere",
					"∀x:A. f(x) = &0",
					BySets(kParts[1], empty))
				b.Take(b.TermAs[Real]("&0"))
				b.Show(
					"so |f| ≤ 0",
					b.ForEach(func(x *Expr[A]) Action { return ByArith(zero.At(x)) }))
			})
		a.Otherwise(
			"otherwise |f| attains a largest value on K, which bounds it everywhere",
			func(b *Argument, nonempty Fact) {
				_, largest := b.UnpackAs[A](
					GroupPremises(
						size,
						kParts[0],
						nonempty,
						real_valued.ContinuousCompactMaximum.At(T, b.TermAs[Fun[A, Real]]("λx:A. |f(x)|"), K)),
					"u")
				uParts := b.Conjuncts(
					largest,
					"u lies in K",
					"|f| is largest at u on K")
				b.Take(b.TermAs[Real]("|f(u)|"))
				x := b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ K"))
				b.When(
					"on K, |f(x)| ≤ |f(u)|",
					func(c *Argument, inK Fact) {
						c.Show(
							"u is a largest point",
							By(inK, uParts[1].At(x)))
					})
				b.Otherwise(
					"off K, f(x) = 0",
					func(c *Argument, outside Fact) {
						c.Show(
							"so |f(x)| = 0",
							ByArith(GroupPremises(outside, kParts[1].At(x))))
					})
			})
	}),
})}

// TestIntegrable — a test function is integrable for a measure μ on the
// Borel sets of a Hausdorff space that is finite on compact sets: it is
// continuous, so a Borel map into the line and Borel measurable, and it is
// bounded by M and vanishes off a compact set K, so |f| lies below M times
// the indicator of K, integrable since K is Borel and of finite measure.
var TestIntegrable = testIntegrableThm{family.Add(registry.ProofEntry{
	Name: "TestIntegrable",
	Key:  "prop_971cacd6e4230aa6",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(T)",
			"measure_on(⋃T, borel_sets(T), μ)",
			"∀K:set(A). compact_in(T, K) ⇒ μ(K) ≠ extended_infinity",
			"f ∈ radon_tests(T)",
		},
		Conclusion: "real_integrable(⋃T, borel_sets(T), μ, f)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], extended_nonneg_real.ExtendedNonnegReal],
		f *Arrow[A, Real],
		top, hausdorff, measure, finite, test Fact,
	) {
		fParts := a.Conjuncts(
			a.Unfolded(test, RadonTestsDef),
			"f is continuous",
			"f vanishes off a compact set")
		K, vanishing := a.UnpackAs[Set[A]](fParts[1], "K")
		kParts := a.Conjuncts(
			vanishing,
			"K is compact",
			"f vanishes off K")
		_, bound := a.UnpackAs[Real](GroupPremises(top, test, At(TestBounded, T, f)), "M")
		borelMap := a.Have(
			"f is continuous, so a Borel map into the line",
			"borel_map(T, real_topology, f)",
			By(top, real_topology.RealTopology, fParts[0], borel_space.ContinuousMapBorel))
		space := a.TermAs[Set[A]]("⋃T")
		borel := a.TermAs[Set[Set[A]]]("borel_sets(T)")
		measurable := a.Have(
			"so f is Borel measurable, the line being the whole space of its topology",
			"real_measurable(⋃T, borel_sets(T), f)",
			By(
				Normalized,
				borelMap,
				borel_space.BorelMapDef.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), f),
				real_topology.RealSpace,
				measurable_function.RealMeasurableDef.At(space, borel, f)))
		borelK := a.Have(
			"K is Borel, a compact set of a Hausdorff space",
			"K ∈ borel_sets(T)",
			By(top, hausdorff, kParts[0], borel_space.CompactBorel))
		dominating := a.Have(
			"M times the indicator of K is integrable, K having finite measure",
			"real_integrable(⋃T, borel_sets(T), μ, λx:A. COND(x ∈ K, M, &0))",
			By(measure, borelK, GroupPremises(kParts[0], finite.At(K)), measure_integral.IntegrableIndicator))
		dominated := a.Have(
			"|f| lies below M on K and vanishes off K",
			"∀x:A. x ∈ ⋃T ⇒ |f(x)| ≤ COND(x ∈ K, M, &0)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Assume()
				b.Cases(b.Term("x ∈ K"))
				b.When(
					"on K, |f(x)| ≤ M",
					func(c *Argument, inK Fact) {
						c.Show(
							"M bounds f",
							ByArith(inK, bound.At(x)))
					})
				b.Otherwise(
					"off K, f(x) = 0",
					func(c *Argument, outside Fact) {
						c.Show(
							"so |f(x)| = 0",
							ByArith(GroupPremises(outside, kParts[1].At(x))))
					})
			}))
		a.Show(
			"a measurable function dominated by an integrable one is integrable",
			By(measurable, dominated, dominating, measure_integral.IntegrableDominated))
	}),
})}

// PositiveFunctionalLinear — a positive functional is linear on the tests:
// its value at c·f + g is c·L(f) + L(g).
var PositiveFunctionalLinear = positiveFunctionalLinearThm{family.Add(registry.ProofEntry{
	Name: "PositiveFunctionalLinear",
	Key:  "prop_a77e85c0a71a2f1e",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f g:(A → real). ∀c:real.",
		Hypotheses: []string{
			"positive_functional(T, L)",
			"f ∈ radon_tests(T)",
			"g ∈ radon_tests(T)",
		},
		Conclusion: "L(λx:A. c * f(x) + g(x)) = c * L(f) + L(g)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		f, g *Arrow[A, Real],
		c *Expr[Real],
		functional, fTest, gTest Fact,
	) {
		linear := a.Have(
			"L is linear on the tests",
			"test_linear(radon_tests(T), L)",
			By(functional, At(PositiveFunctionalDef, T, L)))
		a.Show(
			"read at f, g and c",
			By(fTest, gTest, a.Unfolded(linear, TestLinearDef).At(f, g, c)))
	}),
})}

// PositiveFunctionalNonneg — a positive functional is nonnegative at a
// nonnegative test.
var PositiveFunctionalNonneg = positiveFunctionalNonnegThm{family.Add(registry.ProofEntry{
	Name: "PositiveFunctionalNonneg",
	Key:  "prop_c68ed480dbd664a0",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f:(A → real).",
		Hypotheses: []string{
			"positive_functional(T, L)",
			"f ∈ radon_tests(T)",
			"∀x:A. &0 ≤ f(x)",
		},
		Conclusion: "&0 ≤ L(f)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		f *Arrow[A, Real],
		functional, test, nonnegative Fact,
	) {
		a.Show(
			"L is nonnegative at the nonnegative test f",
			By(functional, test, nonnegative, At(PositiveFunctionalDef, T, L)))
	}),
})}

// TestMonotone — a positive linear functional on the tests is monotone:
// for tests g ≤ f, the test f − g, written −1·g + f, is nonnegative, so
// L(f) − L(g) = L(−1·g + f) ≥ 0.
var TestMonotone = testMonotoneThm{family.Add(registry.ProofEntry{
	Name: "TestMonotone",
	Key:  "prop_a3bf858bd54c6c7c",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀f g:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"positive_functional(T, L)",
			"f ∈ radon_tests(T)",
			"g ∈ radon_tests(T)",
			"∀x:A. g(x) ≤ f(x)",
		},
		Conclusion: "L(g) ≤ L(f)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		f, g *Arrow[A, Real],
		top, functional, fTest, gTest, below Fact,
	) {
		minusOne := a.TermAs[Real]("-&1")
		difference := a.Have(
			"f − g is a test",
			"(λx:A. -&1 * g(x) + f(x)) ∈ radon_tests(T)",
			By(top, gTest, fTest, At(TestCombination, T, g, f, minusOne)))
		nonnegative := a.Have(
			"f − g is nonnegative",
			"∀x:A. &0 ≤ -&1 * g(x) + f(x)",
			a.ForEach(func(x *Expr[A]) Action { return ByArith(below.At(x)) }))
		a.Show(
			"so L(f) − L(g) = L(f − g) ≥ 0",
			ByArith(
				functional,
				gTest,
				fTest,
				At(PositiveFunctionalLinear, T, L, g, f, minusOne),
				GroupPremises(
					functional,
					difference,
					nonnegative,
					At(PositiveFunctionalNonneg, T, L, a.TermAs[Fun[A, Real]]("λx:A. -&1 * g(x) + f(x)")))))
	}),
})}

// DisjointTestsBelowMass — in a Hausdorff space, two tests subordinate to
// W that are never both nonzero have values adding to at most the mass of
// W: their sum is a test with values in [0, 1] and support in the union of
// their supports, so it is subordinate to W, and L is additive.
var DisjointTestsBelowMass = disjointTestsBelowMassThm{family.Add(registry.ProofEntry{
	Name: "DisjointTestsBelowMass",
	Key:  "prop_ed431007f7fcb037",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀W:set(A). ∀g h:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(T)",
			"positive_functional(T, L)",
			"«subordinate»(W, g)",
			"«subordinate»(W, h)",
			"∀x:A. g(x) = &0 ∨ h(x) = &0",
		},
		Conclusion: "extended_of_real(L(g)) + extended_of_real(L(h)) ≤ «mass»(W)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		W *Expr[Set[A]],
		g, h *Arrow[A, Real],
		top, hausdorff, functional, gBelow, hBelow, never Fact,
	) {
		gParts := a.Conjuncts(
			gBelow,
			"g is a test",
			"the support of g lies in W",
			"g takes values in [0, 1]")
		hParts := a.Conjuncts(
			hBelow,
			"h is a test",
			"the support of h lies in W",
			"h takes values in [0, 1]")
		sumTest := a.Have(
			"g + h is a test",
			"(λx:A. g(x) + h(x)) ∈ radon_tests(T)",
			By(top, gParts[0], hParts[0], At(TestSum, T, g, h)))
		compactG := a.Have(
			"the support of g is compact",
			"compact_in(T, «support»(g))",
			By(top, hausdorff, gParts[0], TestSupportCompact))
		compactH := a.Have(
			"so is the support of h",
			"compact_in(T, «support»(h))",
			By(top, hausdorff, hParts[0], TestSupportCompact))
		closedBoth := a.Have(
			"the union of the supports is closed, each being compact",
			"closed_in(T, «support»(g) ∪ «support»(h))",
			By(
				top,
				GroupPremises(
					hausdorff, top, compactG, compact.CompactClosed.At(T, a.TermAs[Set[A]]("«support»(g)"))),
				GroupPremises(
					hausdorff, top, compactH, compact.CompactClosed.At(T, a.TermAs[Set[A]]("«support»(h)"))),
				topological_space.UnionClosed))
		offG := a.Have(
			"g vanishes off its support",
			"∀x:A. x ∉ «support»(g) ⇒ g(x) = &0",
			BySets(topological_space.SubsetClosure.At(T, a.TermAs[Set[A]]("{x:A | g(x) ≠ &0}"))))
		offH := a.Have(
			"and h off its own",
			"∀x:A. x ∉ «support»(h) ⇒ h(x) = &0",
			BySets(topological_space.SubsetClosure.At(T, a.TermAs[Set[A]]("{x:A | h(x) ≠ &0}"))))
		vanishes := a.Have(
			"g + h vanishes off the union of the supports",
			"∀x:A. x ∉ «support»(g) ∪ «support»(h) ⇒ g(x) + h(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Have(
					"x lies outside both supports",
					"x ∉ «support»(g) ∧ x ∉ «support»(h)",
					BySets(b.Assume()))
				b.Show(
					"so g and h both vanish at x",
					ByArith(GroupPremises(outside, offG.At(x)), GroupPremises(outside, offH.At(x))))
			}))
		nonzero := a.Have(
			"so the nonzero set of g + h lies in the union of the supports",
			"{x:A | g(x) + h(x) ≠ &0} ⊆ «support»(g) ∪ «support»(h)",
			BySets(vanishes))
		inBoth := a.Have(
			"and so does its support, the union being closed",
			"«support»(λx:A. g(x) + h(x)) ⊆ «support»(g) ∪ «support»(h)",
			By(closedBoth, nonzero, topological_space.ClosureMinimal))
		inside := a.Have(
			"which lies in W",
			"«support»(λx:A. g(x) + h(x)) ⊆ W",
			BySets(inBoth, gParts[1], hParts[1]))
		bounded := a.Have(
			"g + h takes values in [0, 1], one of g and h vanishing at each point",
			"∀x:A. &0 ≤ g(x) + h(x) ∧ g(x) + h(x) ≤ &1",
			a.ForEach(func(x *Expr[A]) Action {
				return ByArith(never.At(x), gParts[2].At(x), hParts[2].At(x))
			}))
		sumBelow := a.Have(
			"so g + h is subordinate to W",
			"«subordinate»(W, λx:A. g(x) + h(x))",
			By(sumTest, inside, bounded))
		value := a.Have(
			"L is additive",
			"L(λx:A. g(x) + h(x)) = L(g) + L(h)",
			ByArith(
				functional,
				gParts[0],
				hParts[0],
				At(PositiveFunctionalLinear, T, L, g, h, a.TermAs[Real]("&1"))))
		nonnegativeG := a.Have(
			"g is a nonnegative test, so L(g) ≥ 0",
			"&0 ≤ L(g)",
			By(functional, gParts[0], gParts[2], At(PositiveFunctionalNonneg, T, L, g)))
		nonnegativeH := a.Have(
			"likewise L(h) ≥ 0",
			"&0 ≤ L(h)",
			By(functional, hParts[0], hParts[2], At(PositiveFunctionalNonneg, T, L, h)))
		sum := a.Have(
			"so the two values add to the value at g + h in ⟦0, ∞⟧",
			"extended_of_real(L(g)) + extended_of_real(L(h)) = extended_of_real(L(λx:A. g(x) + h(x)))",
			By(
				Normalized,
				value,
				nonnegativeG,
				nonnegativeH,
				extended_nonneg_real.OfRealAdd.At(a.TermAs[Real]("L(g)"), a.TermAs[Real]("L(h)"))))
		a.Show(
			"which lies below «mass»(W)",
			sum.Rw(),
			By(GroupPremises(sumBelow, At(MassUpper, T, L, W, a.TermAs[Fun[A, Real]]("λx:A. g(x) + h(x)")))))
	}),
})}
