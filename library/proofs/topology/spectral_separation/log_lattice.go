package spectral_separation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	continuouspkg "github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

// LogLatticeSeparation — on a compact space, let C be a set of continuous
// positive real functions that holds the constant 1, is closed under sums
// and products and separates points; then every continuous real function is
// uniformly approximated by a normalized log difference (log g − log h)/m
// with g, h in C and m a positive natural. At two points, products of powers
// of a separating c in C and of the constant 2 = 1 + 1 meet any two
// prescribed values within the tolerance over a common denominator. Swapping
// g and h negates an approximant, and the logarithm of a power sum gᵏ + hᵏ,
// divided by k, exceeds the larger of log g and log h by at most log(2)/k, so
// two approximants have an approximant just above their maximum. Two finite
// subcover arguments then join the two-point approximants into a uniform one.
var LogLatticeSeparation = logLatticeSeparationThm{family.Add(registry.ProofEntry{
	Name: "LogLatticeSeparation",
	Key:  "prop_e6cee786091eaf94",
	Reading: "No separation axiom is assumed of the space: compactness " +
		"of the carrier and the coordinates' separation of points are what " +
		"the approximation uses. On an empty carrier the estimate is vacuous.",
	Build: family.Sections(Statement{
		Binders: "∀T:set(set(A)). ∀C:set(A → real). ∀f:(A → real). ∀e:real.",
		Hypotheses: []string{
			"is_topology(T)",
			"compact_in(T, ⋃T)",
			"(λx:A. real_of_num(1)) ∈ C",
			"∀g:(A → real). g ∈ C ⇒ continuous_map(T, real_topology, g) ∧ (∀x:A. x ∈ ⋃T ⇒ &0 < g(x))",
			"∀g h:(A → real). g ∈ C ∧ h ∈ C ⇒ (λx:A. g(x) + h(x)) ∈ C ∧ (λx:A. g(x) * h(x)) ∈ C",
			"∀x y:A. x ∈ ⋃T ∧ y ∈ ⋃T ∧ x ≠ y ⇒ ∃g:(A → real). g ∈ C ∧ g(x) ≠ g(y)",
			"continuous_map(T, real_topology, f)",
			"&0 < e",
		},
		Conclusion: "∃m:num. ∃g h:(A → real). " +
			"    0 < m ∧ g ∈ C ∧ h ∈ C ∧ (∀x:A. x ∈ ⋃T ⇒ |f(x) - (log(g(x)) - log(h(x))) / &m| < e)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		powers := logCoordinatePowers(ctx)
		logContinuous := logPositiveCoordinate(ctx)
		rounded := logSignedRounding(ctx)
		scaled := logScaledRounding(ctx)
		common := logCommonRounding(ctx, rounded, scaled)
		affine := logAffineInterpolation(ctx)
		rationalAffine := logRationalInterpolation(ctx, affine, common)
		powerProduct := logPowerProduct(ctx)
		pair := logApproximatePair(ctx, rationalAffine, powerProduct)
		monotone := logMonotoneOnPositive(ctx)
		ordered := logOrderedPowerSum(ctx, monotone)
		normalized := logNormalizedOrder(ctx)
		orderedMaximum := logOrderedScalarMaximum(ctx, monotone, ordered, normalized)
		scalarMaximum := logScalarMaximum(ctx, orderedMaximum)
		cancel := logScaleRatio(ctx)
		maximum := logFunctionMaximum(ctx, powerProduct, scalarMaximum, cancel)
		finiteJoin := logFiniteCover(ctx)
		compactJoin := logCompactCover(ctx, finiteJoin)
		uniform := logTwoCovers(ctx)
		return ctx.Theorem(headline, func(a *Argument, T *Expr[Set[Set[A]]], C *Expr[Set[Fun[A, Real]]],
			f *Arrow[A, Real], e *Expr[Real], topology, compactness, oneIn, coordinates, combinations,
			separates, continuousF, epsilon Fact) {
			one := a.TermAs[Fun[A, Real]]("λx:A. &1")
			a.Cases(a.TermAs[Bool]("⋃T = ∅"))
			a.When(
				"Use constant coordinates on the empty carrier",
				func(b *Argument, empty Fact) {
					positive := b.Have(
						"The unit denominator is positive",
						"0 < suc(0)",
						ByArith())
					errorBound := b.Have(
						"The error bound is vacuous on the empty carrier",
						"∀x:A. x ∈ ⋃T ⇒ |f(x) - (log(&1) - log(&1)) / &1| < e",
						BySets(empty))
					b.Show(
						"Use the unit scale and two unit coordinates",
						Witness(b.TermAs[Nat]("1")),
						Witness(one),
						Witness(one),
						By(positive, oneIn, errorBound))
				})
			a.Otherwise(
				"Approximate on the nonempty carrier",
				func(b *Argument, nonempty Fact) {
					carrier := b.TermAs[Set[A]]("⋃T")
					D, representation := b.LetAs[Set[Fun[A, Real]]]("D",
						"{v:A → real | "+
							"    ∃m:num. ∃g h:(A → real). "+
							"        0 < m ∧ g ∈ C ∧ h ∈ C ∧ (∀x:A. x ∈ ⋃T ⇒ v(x) = (log(g(x)) - log(h(x))) / &m)}")
					represented := b.Have(
						"A function of D is a normalized log difference of two coordinates on the carrier",
						Statement{
							Binders:    "∀v:(A → real).",
							Hypotheses: []string{"v ∈ D"},
							Conclusion: "∃m:num. ∃g h:(A → real). " +
								"    0 < m ∧ g ∈ C ∧ h ∈ C ∧ (∀x:A. x ∈ ⋃T ⇒ v(x) = (log(g(x)) - log(h(x))) / &m)",
						},
						BySets(representation))
					represent := b.Have(
						"A normalized log difference of two coordinates on the carrier is a function of D",
						Statement{
							Binders: "∀v:(A → real). ∀m:num. ∀g h:(A → real).",
							Hypotheses: []string{
								"0 < m",
								"g ∈ C",
								"h ∈ C",
								"∀x:A. x ∈ ⋃T ⇒ v(x) = (log(g(x)) - log(h(x))) / &m",
							},
							Conclusion: "v ∈ D",
						},
						representation.Rw(),
						BySets())
					twoIn := b.Have(
						"Add the unit coordinate to itself",
						"(λx:A. &2) ∈ C",
						ByArith(oneIn, combinations.At(one, one)))
					power := b.Have(
						"Every natural power of a coordinate is in C",
						"∀g:(A → real). g ∈ C ⇒ ∀n:num. (λx:A. g(x) ^ n) ∈ C",
						Derive(func(c *Argument) {
							g := c.FixAs[Fun[A, Real]]("g")
							gIn := c.Assume()
							c.Show(
								"Apply closure under successive products",
								By(oneIn, combinations, gIn, At(powers, C, g)))
						}))
					negative := b.Have(
						"Swap numerator and denominator to negate an approximant",
						"∀v:(A → real). v ∈ D ⇒ (λx:A. -v(x)) ∈ D",
						Derive(func(c *Argument) {
							v := c.FixAs[Fun[A, Real]]("v")
							vIn := c.Assume()
							m, g, h, represents := c.Unpack3As[Nat, Fun[A, Real], Fun[A, Real]](
								GroupPremises(vIn, represented.At(v)))
							parts := c.Conjuncts(
								represents,
								"The scale is positive",
								"The numerator is in C",
								"The denominator is in C",
								"The formula holds on the carrier")
							negated := c.Have(
								"Reversing the log difference negates each value",
								"∀x:A. x ∈ ⋃T ⇒ -v(x) = (log(h(x)) - log(g(x))) / &m",
								Derive(func(d *Argument) {
									x := d.FixAs[A]("x")
									onCarrier := d.Assume()
									d.Show(
										"Reverse the difference at the positive scale",
										ByArith(onCarrier, parts[3].At(x)))
								}))
							c.Show(
								"Use the same scale with the coordinates exchanged",
								By(
									parts[0],
									parts[1],
									parts[2],
									negated,
									represent.At(c.TermAs[Fun[A, Real]]("λx:A. -v(x)"), m, h, g)))
						}))
					d, budget := b.LetAs[Real]("d", "e / &3")
					dPositive := b.Have(
						"The tolerance for the compactness argument is positive",
						"&0 < d",
						ByArith(epsilon, budget))
					total := b.Have(
						"Three tolerances make the requested error",
						"&3 * d = e",
						ByArith(budget))
					pairD := b.Have(
						"The represented functions approximate the target at any two points",
						"∀x y:A. x ∈ ⋃T ∧ y ∈ ⋃T ⇒ ∃v:(A → real). v ∈ D ∧ |f(x) - v(x)| < d ∧ |f(y) - v(y)| < d",
						Derive(func(c *Argument) {
							x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
							inCarrier := c.Assume()
							m, g, h, approximates := c.Obtain3As[Nat, Fun[A, Real], Fun[A, Real]](
								"Choose the two-point logarithmic approximant",
								"∃m:num. ∃g h:(A → real). "+
									"    0 < m ∧ "+
									"    g ∈ C ∧ "+
									"    h ∈ C ∧ "+
									"    |f(x) - (log(g(x)) - log(h(x))) / &m| < d ∧ "+
									"    |f(y) - (log(g(y)) - log(h(y))) / &m| < d",
								By(
									oneIn,
									twoIn,
									coordinates,
									combinations,
									power,
									separates,
									dPositive,
									inCarrier,
									At(pair, carrier, C, f, d, x, y)))
							w := c.TermAs[Fun[A, Real]]("λz:A. (log(g(z)) - log(h(z))) / &m")
							c.Show(
								"The two-point approximant belongs to D and keeps both error estimates",
								Witness(w),
								By(approximates, represent.At(w, m, g, h)))
						}))
					maxD := logRepresentedMaximum(
						b, carrier, C, represented, represent, coordinates, combinations, power, maximum)
					continuousD := logRepresentedContinuous(
						b, T, topology, represented, coordinates, logContinuous)
					patch := b.Have(
						"Compactness joins a family of local lower estimates",
						Statement{
							Binders: "∀V:set(A). ∀a b:(A → real).",
							Hypotheses: []string{
								"continuous_map(T, real_topology, a)",
								"∀x:A. x ∈ ⋃T ⇒ ∃g:(A → real). g ∈ D ∧ a(x) < g(x) ∧ (∀y:A. y ∈ ⋃T ∧ y ∈ V ⇒ g(y) < b(y))",
							},
							Conclusion: "∃r:(A → real). " +
								"    r ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ a(x) < r(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ r(x) < b(x) + d)",
						},
						Derive(func(c *Argument) {
							V := c.FixAs[Set[A]]("V")
							lower, upper := c.FixAs[Fun[A, Real]]("a"), c.FixAs[Fun[A, Real]]("b")
							patches := c.Assume()
							c.Show(
								"Take a finite subcover and join its local functions",
								By(
									topology,
									compactness,
									nonempty,
									continuousD,
									maxD,
									dPositive,
									patches,
									At(compactJoin, T, D, V, lower, upper, d)))
						}))
					v, approximation := b.ObtainAs[Fun[A, Real]](
						"Use the two compactness passes to approximate uniformly",
						"∃v:(A → real). v ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ |f(x) - v(x)| < &3 * d)",
						By(topology, continuousF, dPositive, negative, pairD, patch, At(uniform, T, D, f, d)))
					approximates := b.Conjuncts(
						approximation,
						"The uniform approximant belongs to D",
						"It satisfies the uniform estimate")
					m, g, h, repr := b.Unpack3As[Nat, Fun[A, Real], Fun[A, Real]](
						GroupPremises(approximates[0], represented.At(v)))
					parts := b.Conjuncts(
						repr,
						"The scale is positive",
						"The numerator is in C",
						"The denominator is in C",
						"The formula holds on the carrier")
					errorBound := b.Have(
						"Read the uniform estimate in the original logarithmic coordinates",
						"∀x:A. x ∈ ⋃T ⇒ |f(x) - (log(g(x)) - log(h(x))) / &m| < e",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							onCarrier := c.Assume()
							c.Show(
								"Spend the full requested tolerance",
								ByArith(onCarrier, total, approximates[1].At(x), parts[3].At(x)))
						}))
					b.Show(
						"Use the representation from the uniform approximation",
						Witness(m),
						Witness(g),
						Witness(h),
						By(parts[0], parts[1], parts[2], errorBound))
				})
		})
	}),
})}

func logRepresentedMaximum(a *Argument, carrier *Expr[Set[A]], C *Expr[Set[Fun[A, Real]]],
	represented, represent, coordinates, combinations, power Fact, maximum *GoalStackNode) Fact {
	return a.Have(
		"Represent an arbitrarily close upper approximation to the pointwise maximum",
		Statement{
			Binders:    "∀u v:(A → real). ∀r:real.",
			Hypotheses: []string{"u ∈ D", "v ∈ D", "&0 < r"},
			Conclusion: "∃w:(A → real). " +
				"    w ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ u(x) ≤ w(x) ∧ v(x) ≤ w(x) ∧ w(x) ≤ max(u(x), v(x)) + r)",
		},
		Derive(func(b *Argument) {
			u, v, r := b.FixAs[Fun[A, Real]]("u"), b.FixAs[Fun[A, Real]]("v"), b.FixAs[Real]("r")
			inputs := b.Assume()
			m, g, h, left := b.Unpack3As[Nat, Fun[A, Real], Fun[A, Real]](
				GroupPremises(inputs, represented.At(u)))
			n, j, k, right := b.Unpack3As[Nat, Fun[A, Real], Fun[A, Real]](
				GroupPremises(inputs, represented.At(v)), "n", "j", "k")
			leftParts := b.Conjuncts(
				left,
				"The first scale is positive",
				"The first numerator is in C",
				"The first denominator is in C",
				"The first input has its stated representation")
			rightParts := b.Conjuncts(
				right,
				"The second scale is positive",
				"The second numerator is in C",
				"The second denominator is in C",
				"The second input has its stated representation")
			p, aP, bP, estimate := b.Obtain3As[Nat, Fun[A, Real], Fun[A, Real]](
				"Use a power sum to dominate both inputs with the allowed excess",
				"∃p:num. ∃a b:(A → real). "+
					"    0 < p ∧ "+
					"    a ∈ C ∧ "+
					"    b ∈ C ∧ "+
					"    (∀x:A. "+
					"        x ∈ ⋃T ⇒ "+
					"        (log(g(x)) - log(h(x))) / &m ≤ (log(a(x)) - log(b(x))) / &p ∧ "+
					"        (log(j(x)) - log(k(x))) / &n ≤ (log(a(x)) - log(b(x))) / &p ∧ "+
					"        (log(a(x)) - log(b(x))) / &p ≤ "+
					"        max((log(g(x)) - log(h(x))) / &m, (log(j(x)) - log(k(x))) / &n) + r)",
				By(
					coordinates,
					combinations,
					power,
					inputs,
					leftParts[0],
					leftParts[1],
					leftParts[2],
					rightParts[0],
					rightParts[1],
					rightParts[2],
					At(maximum, carrier, C, g, h, j, k, m, n, r)))
			newParts := b.Conjuncts(
				estimate,
				"The joined scale is positive",
				"The joined numerator is in C",
				"The joined denominator is in C",
				"Both maximum bounds hold on the carrier")
			w := b.TermAs[Fun[A, Real]]("λx:A. (log(a(x)) - log(b(x))) / &p")
			pointwise := b.Have(
				"Read the maximum bounds in terms of the input functions",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ ⋃T"},
					Conclusion: "u(x) ≤ (log(a(x)) - log(b(x))) / &p ∧ " +
						"v(x) ≤ (log(a(x)) - log(b(x))) / &p ∧ " +
						"(log(a(x)) - log(b(x))) / &p ≤ max(u(x), v(x)) + r",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					inCarrier := c.Assume()
					c.Show(
						"Substitute the two input representations",
						By(inCarrier, leftParts[3].At(x), rightParts[3].At(x), newParts[3].At(x)))
				}))
			b.Show(
				"The power sum's normalized log difference belongs to D and bounds the maximum",
				Witness(w),
				By(newParts[0], newParts[1], newParts[2], pointwise, represent.At(w, p, aP, bP)))
		}))
}

func logRepresentedContinuous(
	a *Argument,
	T *Expr[Set[Set[A]]],
	topology, represented, coordinates Fact,
	logContinuous *GoalStackNode,
) Fact {
	return a.Have(
		"Every represented function is continuous",
		"∀v:(A → real). v ∈ D ⇒ continuous_map(T, real_topology, v)",
		Derive(func(b *Argument) {
			v := b.FixAs[Fun[A, Real]]("v")
			vIn := b.Assume()
			m, g, h, repr := b.Unpack3As[Nat, Fun[A, Real], Fun[A, Real]](GroupPremises(vIn, represented.At(v)))
			parts := b.Conjuncts(
				repr,
				"The scale is positive",
				"The numerator belongs to C",
				"The denominator belongs to C",
				"The formula holds on the carrier")
			gContinuous := b.Have(
				"The numerator logarithm is continuous on the carrier",
				"continuous_map(T, real_topology, λx:A. log(g(x)))",
				By(parts[1], coordinates.At(g), At(logContinuous, T, g)))
			hContinuous := b.Have(
				"The denominator logarithm is continuous on the carrier",
				"continuous_map(T, real_topology, λx:A. log(h(x)))",
				By(parts[2], coordinates.At(h), At(logContinuous, T, h)))
			diff := b.TermAs[Fun[A, Real]]("λx:A. log(g(x)) - log(h(x))")
			mReal := b.TermAs[Real]("&m")
			scale := b.TermAs[Fun[A, Real]]("λx:A. &m")
			diffContinuous := b.Have(
				"Taking the difference preserves continuity",
				"continuous_map(T, real_topology, λx:A. log(g(x)) - log(h(x)))",
				By(
					topology,
					gContinuous,
					hContinuous,
					real_valued.ContinuousRealSub.At(
						T, b.TermAs[Fun[A, Real]]("λx:A. log(g(x))"), b.TermAs[Fun[A, Real]]("λx:A. log(h(x))"))))
			scaleContinuous := b.Have(
				"The normalization is a constant continuous function",
				"continuous_map(T, real_topology, λx:A. &m)",
				By(topology, real_valued.ContinuousRealConstant.At(T, mReal)))
			scalePositive := b.Have(
				"The normalization is positive throughout the carrier",
				"∀x:A. x ∈ ⋃T ⇒ &0 < &m",
				By(parts[0], real_order_ring.OfNumLessThan.At(b.TermAs[Nat]("0"), m)))
			w := b.TermAs[Fun[A, Real]]("λx:A. (log(g(x)) - log(h(x))) / &m")
			formulaContinuous := b.Have(
				"Divide the continuous difference by the positive scale",
				"continuous_map(T, real_topology, λx:A. (log(g(x)) - log(h(x))) / &m)",
				By(
					topology,
					diffContinuous,
					scaleContinuous,
					scalePositive,
					real_valued.ContinuousRealDiv.At(T, diff, scale)))
			equal := b.Have(
				"The continuous formula equals the represented function on the carrier",
				"∀x:A. x ∈ ⋃T ⇒ (log(g(x)) - log(h(x))) / &m = v(x)",
				By(parts[3]))
			b.Show(
				"Transfer continuity along the carrier equality",
				By(
					equal,
					formulaContinuous,
					continuouspkg.Eq.At(T, b.TermAs[Set[Set[Real]]]("real_topology"), w, v)))
		}))
}

func logCoordinatePowers(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀C:set(A → real). ∀g:(A → real).",
		Hypotheses: []string{
			"(λx:A. &1) ∈ C",
			"∀g h:(A → real). g ∈ C ∧ h ∈ C ⇒ (λx:A. g(x) * h(x)) ∈ C",
			"g ∈ C",
		},
		Conclusion: "∀n:num. (λx:A. g(x) ^ n) ∈ C",
	}, func(a *Argument, C *Expr[Set[Fun[A, Real]]], g *Arrow[A, Real], one, mul, gIn Fact) {
		a.Show(
			"Build powers by successive multiplication",
			ByInduction(peano.Induction,
				Case(
					"The zeroth power is the constant one",
					Simp(Fwd(real_pow.PowExpZeroClause)),
					By(one)),
				Case(
					"Multiply the previous power by the coordinate",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						previous := b.Assume()
						b.Show(
							"The product represents the successor power",
							Simp(Fwd(real_pow.PowExpSucClause)),
							By(gIn, previous, mul.At(g, b.TermAs[Fun[A, Real]]("λx:A. g(x) ^ n"))))
					})),
			))
	})
}

func logPositiveCoordinate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀T:set(set(A)). ∀g:(A → real).",
		Hypotheses: []string{
			"continuous_map(T, real_topology, g)",
			"∀x:A. x ∈ ⋃T ⇒ &0 < g(x)",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. log(g(x)))",
	}, func(a *Argument, T *Expr[Set[Set[A]]], g *Arrow[A, Real], continuous, positive Fact) {
		P, positiveRay := a.LetAs[Set[Real]]("P", "{v:real | &0 < v}")
		log := a.TermAs[Fun[Real, Real]]("real_log")
		pointwise := a.Have(
			"The logarithm is continuous at every point of the positive ray",
			"∀r:real. r ∈ P ⇒ real_continuous_at(log, r)",
			BySets(positiveRay, real_exp_log.LogContinuous))
		onRay := a.Have(
			"Restrict the logarithm to the ray",
			"real_continuous_on(P, log)",
			By(pointwise, At(real_continuous.ContinuousAtOn, log, P)))
		logMap := a.Have(
			"Read continuity with the subspace topology",
			"continuous_map(subtopology(real_topology, P), real_topology, log)",
			By(onRay, At(real_continuous.ContinuousOnIffMap, log, P)))
		rangeIn := a.Have(
			"The coordinate takes values in the positive ray",
			"∀x:A. x ∈ ⋃T ⇒ g(x) ∈ P",
			BySets(positive, positiveRay))
		realTopology := a.TermAs[Set[Set[Real]]]("real_topology")
		subspace := a.TermAs[Set[Set[Real]]]("subtopology(real_topology, P)")
		coordinateMap := a.Have(
			"Give the coordinate the positive ray as codomain",
			"continuous_map(T, subtopology(real_topology, P), g)",
			By(rangeIn, continuous, At(continuouspkg.IntoSubtopology, T, realTopology, g, P)))
		composition := a.Have(
			"Compose the two continuous maps",
			"continuous_map(T, real_topology, real_log ∘ g)",
			By(coordinateMap, logMap, At(continuouspkg.Compose, T, subspace, g, realTopology, log)))
		a.Show(
			"Read the composition pointwise",
			By(Normalized, composition, At(functions.ComposeApply, log, g)))
	})
}

func logSignedRounding(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀x:real. ∃p q:num. |x - (&p - &q)| ≤ &1",
		func(a *Argument, x *Expr[Real]) {
			b, nearest := a.ObtainAs[Real](
				"Choose a nearest integer",
				"∃b:real. integer(b) ∧ |x - b| ≤ &1 / &2",
				By(rational.NearestInteger.At(x)))
			parts := a.Conjuncts(
				nearest,
				"The nearest point is an integer",
				"The rounding error is at most a half")
			integer, distance := parts[0], parts[1]
			k, signed := a.ObtainAs[Nat](
				"Write the integer as a signed natural",
				"∃k:num. b = &k ∨ b = -&k",
				By(integer, real_int.IntegerIffPlusMinusNat.At(b)))
			zero := a.TermAs[Nat]("0")
			a.Show(
				"Use the zero and the absolute magnitude in sign order",
				signed.SplitDisj(
					LeftHolds(
						"Use magnitude minus zero",
						Given(func(b *Argument, nonnegative Fact) {
							b.Show(
								"Use the rounding bound",
								Witness(k),
								Witness(zero),
								ByArith(distance, nonnegative))
						})),
					RightHolds(
						"Use zero minus magnitude",
						Given(func(b *Argument, nonpositive Fact) {
							b.Show(
								"Use the rounding bound",
								Witness(zero),
								Witness(k),
								ByArith(distance, nonpositive))
						}))))
		})
}

func logCommonRounding(ctx *Script, rounded, scaled *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀x y d:real.",
		Hypotheses: []string{"&0 < d"},
		Conclusion: "∃m p q r t:num. 0 < m ∧ |x - (&p - &q) / &m| < d ∧ |y - (&r - &t) / &m| < d",
	}, func(a *Argument, x, y, d *Expr[Real], positive Fact) {
		n, large := a.ObtainAs[Nat](
			"Choose a common denominator for both errors",
			"∃n:num. &1 < &n * d",
			By(positive, real_archimedean.Archimedean.At(d, a.TermAs[Real]("&1"))))
		p, q, xRounded := a.Obtain2As[Nat, Nat](
			"Round the first scaled coefficient",
			"∃p q:num. |&n * x - (&p - &q)| ≤ &1",
			By(At(rounded, a.TermAs[Real]("&n * x"))))
		r, t, yRounded := a.Obtain2As[Nat, Nat](
			"Round the second scaled coefficient",
			"∃r t:num. |&n * y - (&r - &t)| ≤ &1",
			By(At(rounded, a.TermAs[Real]("&n * y"))))
		nRealPositive := a.Have(
			"The real denominator is positive",
			"&0 < &n",
			ByArith(positive, large))
		nPositive := a.Have(
			"The natural denominator is positive",
			"0 < n",
			By(nRealPositive, real_order_ring.OfNumLessThan.At(a.TermAs[Nat]("0"), n)))
		a.Show(
			"Divide both rounded coefficients by the same denominator",
			Witness(n),
			Witness(p),
			Witness(q),
			Witness(r),
			Witness(t),
			By(
				nPositive,
				nRealPositive,
				large,
				xRounded,
				yRounded,
				At(scaled, x, a.TermAs[Real]("&p - &q"), d, n),
				At(scaled, y, a.TermAs[Real]("&r - &t"), d, n)))
	})
}

func logScaledRounding(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀a v d:real. ∀m:num.",
		Hypotheses: []string{"&0 < &m", "|&m * a - v| ≤ &1", "&1 < &m * d"},
		Conclusion: "|a - v / &m| < d",
	}, func(arg *Argument, a, v, d *Expr[Real], m *Expr[Nat], positive, rounding, large Fact) {
		clear := arg.Have(
			"Clear the denominator of the rounded coefficient",
			"v / &m * &m = v",
			ByArith(positive))
		scale := arg.Have(
			"Scale the absolute error",
			"|a - v / &m| * &m = |&m * a - v|",
			ByArith(positive, clear))
		arg.Show(
			"Divide the error bound by the positive denominator",
			ByArith(
				positive,
				rounding,
				large,
				scale,
				real_order_field.LessThanDivMulRight.At(
					arg.TermAs[Real]("|a - v / &m|"), d, arg.TermAs[Real]("&m"))))
	})
}

func logAffineInterpolation(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀u v a b:real.",
		Hypotheses: []string{"u ≠ v ∨ a = b"},
		Conclusion: "∃α β:real. a = α * u + β ∧ b = α * v + β",
	}, func(arg *Argument, u, v, a, b *Expr[Real], alternatives Fact) {
		slope := arg.TermAs[Real]("(b - a) / (v - u)")
		intercept := arg.TermAs[Real]("a - ((b - a) / (v - u)) * u")
		zero := arg.TermAs[Real]("&0")
		arg.Show(
			"Choose an affine map through the two values",
			alternatives.SplitDisj(
				LeftHolds(
					"Use the secant slope at distinct arguments",
					Given(func(b *Argument, distinct Fact) {
						b.Show(
							"The secant takes both prescribed values",
							Witness(slope),
							Witness(intercept),
							ByArith(distinct))
					})),
				RightHolds(
					"Use the constant map for equal values",
					Given(func(b *Argument, equal Fact) {
						b.Show(
							"The constant takes both prescribed values",
							Witness(zero),
							Witness(a),
							ByArith(equal))
					}))))
	})
}

func logRationalInterpolation(ctx *Script, affine, common *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀u v a b e L:real.",
		Hypotheses: []string{"&0 < e", "&0 < L", "u ≠ v ∨ a = b"},
		Conclusion: "∃m p q r t:num. " +
			"    0 < m ∧ " +
			"    |a - ((&p - &q) * u + (&r - &t) * L) / &m| < e ∧ " +
			"    |b - ((&p - &q) * v + (&r - &t) * L) / &m| < e",
	}, func(
		arg *Argument,
		u, v, a, b, e, L *Expr[Real],
		errorPositive, unitPositive, compatible Fact,
	) {
		alpha, _, affineValues := arg.Obtain2As[Real, Real](
			"Interpolate the two values by an affine map",
			"∃α β:real. a = α * u + β ∧ b = α * v + β",
			By(compatible, At(affine, u, v, a, b)))
		d, budgetDef := arg.LetAs[Real]("δ", "e / (|u| + |v| + L + &1)")
		budget := arg.Have(
			"The coefficient error budget is positive",
			"&0 < δ",
			ByArith(errorPositive, unitPositive, budgetDef))
		coefficientBound := arg.Have(
			"The budget covers the slope and the intercept errors",
			"δ * (|u| + |v| + L + &1) = e",
			ByArith(unitPositive, budgetDef))
		n, i, j, k, l, rounding := arg.Obtain5As[Nat, Nat, Nat, Nat, Nat](
			"Round slope and scaled intercept together",
			"∃n i j k l:num. 0 < n ∧ |α - (&i - &j) / &n| < δ ∧ |β / L - (&k - &l) / &n| < δ",
			By(budget, At(common, alpha, arg.TermAs[Real]("β / L"), d)))
		nPositive := arg.Have(
			"The common denominator is positive as a real",
			"&0 < &n",
			By(rounding, real_order_ring.OfNumLessThan.At(arg.TermAs[Nat]("0"), n)))
		betaScale := arg.Have(
			"Recover the intercept from its units of logarithm",
			"β / L * L = β",
			ByArith(unitPositive))
		betaError := arg.Have(
			"Rescale the rounded intercept error",
			"β - (&k - &l) / &n * L = (β / L - (&k - &l) / &n) * L",
			ByArith(betaScale))
		interceptBound := arg.Have(
			"The intercept error costs at most δ times the unit",
			"|β - (&k - &l) / &n * L| ≤ δ * L",
			ByArith(
				rounding,
				betaError,
				unitPositive,
				real_sgn_abs.AbsMul.At(arg.TermAs[Real]("β / L - (&k - &l) / &n"), L)))
		uError := arg.Have(
			"Separate the slope and intercept errors at the first argument",
			"a - ((&i - &j) * u + (&k - &l) * L) / &n = (α - (&i - &j) / &n) * u + (β - (&k - &l) / &n * L)",
			ByArith(nPositive, affineValues))
		uSlope := arg.Have(
			"The slope error costs at most δ times |u|",
			"|(α - (&i - &j) / &n) * u| ≤ δ * |u|",
			ByArith(
				rounding,
				real_sgn_abs.AbsMul.At(arg.TermAs[Real]("α - (&i - &j) / &n"), u),
				real_order_ring.LessEqMulRight.At(
					arg.TermAs[Real]("|α - (&i - &j) / &n|"), d, arg.TermAs[Real]("|u|"))))
		uBound := arg.Have(
			"Bound the first error by the triangle inequality",
			"|a - ((&i - &j) * u + (&k - &l) * L) / &n| ≤ δ * (|u| + L)",
			ByArith(
				uError,
				real_sgn_abs.AbsTriangle.At(
					arg.TermAs[Real]("(α - (&i - &j) / &n) * u"), arg.TermAs[Real]("β - (&k - &l) / &n * L")),
				uSlope,
				interceptBound))
		nearU := arg.Have(
			"Spend the coefficient budget at the first argument",
			"|a - ((&i - &j) * u + (&k - &l) * L) / &n| < e",
			ByArith(uBound, coefficientBound, budget))
		vError := arg.Have(
			"Separate the slope and intercept errors at the second argument",
			"b - ((&i - &j) * v + (&k - &l) * L) / &n = (α - (&i - &j) / &n) * v + (β - (&k - &l) / &n * L)",
			ByArith(nPositive, affineValues))
		vSlope := arg.Have(
			"The slope error costs at most δ times |v|",
			"|(α - (&i - &j) / &n) * v| ≤ δ * |v|",
			ByArith(
				rounding,
				real_sgn_abs.AbsMul.At(arg.TermAs[Real]("α - (&i - &j) / &n"), v),
				real_order_ring.LessEqMulRight.At(
					arg.TermAs[Real]("|α - (&i - &j) / &n|"), d, arg.TermAs[Real]("|v|"))))
		vBound := arg.Have(
			"Bound the second error by the triangle inequality",
			"|b - ((&i - &j) * v + (&k - &l) * L) / &n| ≤ δ * (|v| + L)",
			ByArith(
				vError,
				real_sgn_abs.AbsTriangle.At(
					arg.TermAs[Real]("(α - (&i - &j) / &n) * v"), arg.TermAs[Real]("β - (&k - &l) / &n * L")),
				vSlope,
				interceptBound))
		nearV := arg.Have(
			"Spend the same budget at the second argument",
			"|b - ((&i - &j) * v + (&k - &l) * L) / &n| < e",
			ByArith(vBound, coefficientBound, budget))
		arg.Show(
			"Both affine approximations use one denominator",
			Witness(n),
			Witness(i),
			Witness(j),
			Witness(k),
			Witness(l),
			By(rounding, nearU, nearV))
	})
}

func logMonotoneOnPositive(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀u v:real.",
		Hypotheses: []string{"&0 < u", "&0 < v"},
		Conclusion: "(log(u) ≤ log(v) ⇔ u ≤ v)",
	},
		func(a *Argument, u, v *Expr[Real], uPositive, vPositive Fact) {
			a.Show(
				"Reverse the strict inequality on both sides",
				ByArith(Normalized, uPositive, vPositive, real_exp_log.LogLessIff.At(v, u)))
		})
}

func logPowerProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀u v:real. ∀p q:num.",
		Hypotheses: []string{"&0 < u", "&0 < v"},
		Conclusion: "log(u ^ p * v ^ q) = &p * log(u) + &q * log(v)",
	},
		func(a *Argument, u, v *Expr[Real], p, q *Expr[Nat], uPositive, vPositive Fact) {
			uPower := a.Have(
				"The first power stays positive",
				"&0 < u ^ p",
				By(uPositive, real_pow.PowPos.At(u, p)))
			vPower := a.Have(
				"The second power stays positive",
				"&0 < v ^ q",
				By(vPositive, real_pow.PowPos.At(v, q)))
			a.Show(
				"Read the product and then the powers under the logarithm",
				By(
					uPositive,
					vPositive,
					uPower,
					vPower,
					real_exp_log.LogPow.At(u, p),
					real_exp_log.LogPow.At(v, q),
					real_exp_log.LogMul.At(a.TermAs[Real]("u ^ p"), a.TermAs[Real]("v ^ q"))))
		})
}

func logOrderedPowerSum(ctx *Script, monotone *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀u v:real. ∀k:num.",
		Hypotheses: []string{"&0 < u", "&0 < v", "v ≤ u"},
		Conclusion: "&k * log(u) ≤ log(u ^ k + v ^ k) ∧ log(u ^ k + v ^ k) ≤ &k * log(u) + log(&2)",
	}, func(a *Argument, u, v *Expr[Real], k *Expr[Nat], uPos, vPos, order Fact) {
		powerU := a.TermAs[Real]("u ^ k")
		sum, twice := a.TermAs[Real]("u ^ k + v ^ k"), a.TermAs[Real]("&2 * u ^ k")
		positiveU := a.Have(
			"The larger power is positive",
			"&0 < u ^ k",
			By(uPos, real_pow.PowPos.At(u, k)))
		positiveV := a.Have(
			"The smaller power is positive",
			"&0 < v ^ k",
			By(vPos, real_pow.PowPos.At(v, k)))
		powerOrder := a.Have(
			"Raising both bases to the same power preserves order",
			"v ^ k ≤ u ^ k",
			ByArith(vPos, order, real_pow.PowMonoBase.At(v, u, k)))
		sumPositive := a.Have(
			"The sum is positive",
			"&0 < u ^ k + v ^ k",
			ByArith(positiveU, positiveV))
		twicePositive := a.Have(
			"Twice the larger power is positive",
			"&0 < &2 * u ^ k",
			ByArith(positiveU))
		sumLower := a.Have(
			"The sum dominates the larger power",
			"u ^ k ≤ u ^ k + v ^ k",
			ByArith(positiveV))
		sumUpper := a.Have(
			"The sum is at most twice the larger power",
			"u ^ k + v ^ k ≤ &2 * u ^ k",
			ByArith(powerOrder))
		lower := a.Have(
			"Take logarithms of the lower bound",
			"log(u ^ k) ≤ log(u ^ k + v ^ k)",
			By(positiveU, sumPositive, sumLower, At(monotone, powerU, sum)))
		upper := a.Have(
			"Take logarithms of the upper bound",
			"log(u ^ k + v ^ k) ≤ log(&2 * u ^ k)",
			By(sumPositive, twicePositive, sumUpper, At(monotone, sum, twice)))
		expansion := a.Have(
			"The factor two contributes log two",
			"log(&2 * u ^ k) = log(&2) + log(u ^ k)",
			ByArith(positiveU, real_exp_log.LogMul.At(a.TermAs[Real]("&2"), powerU)))
		a.Show(
			"The logarithm changes the larger power into a weighted logarithm",
			ByArith(uPos, lower, upper, expansion, real_exp_log.LogPow.At(u, k)))
	})
}

func logNormalizedOrder(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀p q h w n k d:real.",
		Hypotheses: []string{"&0 < n", "&0 < k", "p ≤ q", "k * q ≤ w", "w ≤ k * q + n * k * d"},
		Conclusion: "(p - h) / n ≤ (w - k * h) / (n * k) ∧ " +
			"(q - h) / n ≤ (w - k * h) / (n * k) ∧ " +
			"(w - k * h) / (n * k) ≤ (q - h) / n + d",
	}, func(a *Argument, p, q, h, w, n, k, d *Expr[Real], nPos, kPos, inputOrder, lower, upper Fact) {
		a.Show(
			"Translate by the common denominator logarithm and divide by the positive scale",
			ByArith(nPos, kPos, inputOrder, lower, upper))
	})
}

func logOrderedScalarMaximum(
	ctx *Script,
	monotone, ordered, normalized *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀a b h d:real. ∀m k:num.",
		Hypotheses: []string{
			"&0 < a",
			"&0 < b",
			"&0 < h",
			"0 < m",
			"0 < k",
			"log(&2) < &(m * k) * d",
			"b ≤ a",
		},
		Conclusion: "(log(a) - log(h)) / &m ≤ (log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k) ∧ " +
			"(log(b) - log(h)) / &m ≤ (log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k) ∧ " +
			"(log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k) ≤ (log(a) - log(h)) / &m + d",
	}, func(
		arg *Argument,
		a, b, h, d *Expr[Real],
		m, k *Expr[Nat],
		aPositive, bPositive, hPositive, mPositive, kPositive, budget, order Fact,
	) {
		scales := arg.Have(
			"Both factors of the scale are positive",
			"&0 < &m ∧ &0 < &k",
			ByArith(mPositive, kPositive, real_order_ring.OfNumLessThan))
		scale := arg.Have(
			"Read the natural product as a real product",
			"&(m * k) = &m * &k",
			By(real_construction.OfNumMul.At(m, k)))
		denominator := arg.Have(
			"Pull the power out of the denominator logarithm",
			"log(h ^ k) = &k * log(h)",
			By(hPositive, real_exp_log.LogPow.At(h, k)))
		logOrder := arg.Have(
			"The logarithms preserve the base order",
			"log(b) ≤ log(a)",
			By(aPositive, bPositive, order, At(monotone, b, a)))
		raw := arg.Have(
			"Bound the sum by the larger power times two",
			"&k * log(a) ≤ log(a ^ k + b ^ k) ∧ log(a ^ k + b ^ k) ≤ &k * log(a) + log(&2)",
			By(aPositive, bPositive, order, At(ordered, a, b, k)))
		gap := arg.Have(
			"Spend the logarithmic gap using the chosen scale",
			"&k * log(a) ≤ log(a ^ k + b ^ k) ∧ log(a ^ k + b ^ k) ≤ &k * log(a) + &m * &k * d",
			ByArith(raw, budget, scale))
		sandwich := arg.Have(
			"Subtract the denominator logarithm and divide by the scale",
			"(log(b) - log(h)) / &m ≤ (log(a ^ k + b ^ k) - &k * log(h)) / (&m * &k) ∧ "+
				"(log(a) - log(h)) / &m ≤ (log(a ^ k + b ^ k) - &k * log(h)) / (&m * &k) ∧ "+
				"(log(a ^ k + b ^ k) - &k * log(h)) / (&m * &k) ≤ (log(a) - log(h)) / &m + d",
			By(
				scales,
				logOrder,
				gap,
				At(
					normalized,
					arg.TermAs[Real]("log(b)"),
					arg.TermAs[Real]("log(a)"),
					arg.TermAs[Real]("log(h)"),
					arg.TermAs[Real]("log(a ^ k + b ^ k)"),
					arg.TermAs[Real]("&m"),
					arg.TermAs[Real]("&k"),
					d)))
		arg.Show(
			"Read the scale and the denominator logarithm back",
			ByArith(scale, denominator, sandwich))
	})
}

func logScalarMaximum(ctx *Script, orderedMaximum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀a b h d:real. ∀m k:num.",
		Hypotheses: []string{"&0 < a", "&0 < b", "&0 < h", "0 < m", "0 < k", "log(&2) < &(m * k) * d"},
		Conclusion: "∃r:real. " +
			"    r = (log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k) ∧ " +
			"    (log(a) - log(h)) / &m ≤ r ∧ " +
			"    (log(b) - log(h)) / &m ≤ r ∧ " +
			"    r ≤ max((log(a) - log(h)) / &m, (log(b) - log(h)) / &m) + d",
	}, func(
		arg *Argument,
		a, b, h, d *Expr[Real],
		m, k *Expr[Nat],
		aPositive, bPositive, hPositive, mPositive, kPositive, budget Fact,
	) {
		first, second :=
			arg.TermAs[Real]("(log(a) - log(h)) / &m"), arg.TermAs[Real]("(log(b) - log(h)) / &m")
		arg.Take(arg.TermAs[Real]("(log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k)"))
		arg.Cases(arg.TermAs[Bool]("a ≤ b"))
		arg.When(
			"The second base is the larger",
			func(branch *Argument, order Fact) {
				squeezed := branch.Have(
					"The ordered bound at (b, a) puts the sum between the second input and that input plus d",
					"(log(b) - log(h)) / &m ≤ (log(b ^ k + a ^ k) - log(h ^ k)) / &(m * k) ∧ "+
						"(log(a) - log(h)) / &m ≤ (log(b ^ k + a ^ k) - log(h ^ k)) / &(m * k) ∧ "+
						"(log(b ^ k + a ^ k) - log(h ^ k)) / &(m * k) ≤ (log(b) - log(h)) / &m + d",
					By(
						aPositive,
						bPositive,
						hPositive,
						mPositive,
						kPositive,
						budget,
						order,
						At(orderedMaximum, b, a, h, d, m, k)))
				sameSum := branch.Have(
					"The two powers add in either order, so the middle term is the witness",
					"(log(b ^ k + a ^ k) - log(h ^ k)) / &(m * k) = (log(a ^ k + b ^ k) - log(h ^ k)) / &(m * k)",
					ByArith())
				branch.Show(
					"Bound the sum by the second base, the larger normalized input",
					ByArith(squeezed, sameSum, real_sup_inf.MaxUpperBound.At(first, second)))
			})
		arg.Otherwise(
			"The first base is the larger",
			func(branch *Argument, reverse Fact) {
				branch.Show(
					"Bound the sum by the first base, the larger normalized input",
					ByArith(
						aPositive,
						bPositive,
						hPositive,
						mPositive,
						kPositive,
						budget,
						reverse,
						At(orderedMaximum, a, b, h, d, m, k),
						real_sup_inf.MaxUpperBound.At(first, second)))
			})
	})
}

func logApproximatePair(ctx *Script, affine, powerProduct *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀C:set(A → real). ∀f:(A → real). ∀e:real.",
		Hypotheses: []string{
			"(λx:A. &1) ∈ C",
			"(λx:A. &2) ∈ C",
			"∀g:(A → real). g ∈ C ⇒ (∀x:A. x ∈ S ⇒ &0 < g(x))",
			"∀g h:(A → real). g ∈ C ∧ h ∈ C ⇒ (λx:A. g(x) * h(x)) ∈ C",
			"∀g:(A → real). g ∈ C ⇒ ∀n:num. (λx:A. g(x) ^ n) ∈ C",
			"∀x y:A. x ∈ S ∧ y ∈ S ∧ x ≠ y ⇒ ∃g:(A → real). g ∈ C ∧ g(x) ≠ g(y)",
			"&0 < e",
		},
		Conclusion: "∀x y:A. " +
			"    x ∈ S ∧ y ∈ S ⇒ " +
			"    ∃m:num. ∃g h:(A → real). " +
			"        0 < m ∧ " +
			"        g ∈ C ∧ " +
			"        h ∈ C ∧ " +
			"        |f(x) - (log(g(x)) - log(h(x))) / &m| < e ∧ " +
			"        |f(y) - (log(g(y)) - log(h(y))) / &m| < e",
	}, func(a *Argument, S *Expr[Set[A]], C *Expr[Set[Fun[A, Real]]], f *Arrow[A, Real], e *Expr[Real],
		oneIn, twoIn, positivity, products, powers, separates, epsilon Fact) {
		x, y := a.FixAs[A]("x"), a.FixAs[A]("y")
		points := a.Assume()
		one, two := a.TermAs[Fun[A, Real]]("λz:A. &1"), a.TermAs[Fun[A, Real]]("λz:A. &2")
		c, coordinate := a.ObtainAs[Fun[A, Real]](
			"Choose a coordinate separating distinct points",
			"∃c:(A → real). c ∈ C ∧ (c(x) ≠ c(y) ∨ f(x) = f(y))",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("x = y"))
				b.When(
					"Use one when the two points coincide",
					func(b *Argument, equal Fact) {
						b.Show(
							"The target takes the same value at the coincident points",
							Witness(one),
							By(Normalized, equal, oneIn))
					})
				b.Otherwise(
					"Use a separating coordinate at distinct points",
					func(b *Argument, distinct Fact) {
						c, separating := b.ObtainAs[Fun[A, Real]](
							"Obtain distinct coordinate values",
							"∃c:(A → real). c ∈ C ∧ c(x) ≠ c(y)",
							By(points, distinct, separates.At(x, y)))
						b.Show(
							"Use this coordinate for interpolation",
							Witness(c),
							By(separating))
					})
			}))
		chosen := a.Conjuncts(
			coordinate,
			"The coordinate belongs to C",
			"Separate the coordinate values or use equal target values")
		inC, distinguishes := chosen[0], chosen[1]
		cx, cy := a.TermAs[Real]("c(x)"), a.TermAs[Real]("c(y)")
		cxPositive := a.Have(
			"The coordinate is positive at the first point",
			"&0 < c(x)",
			By(inC, points, positivity.At(c, x)))
		cyPositive := a.Have(
			"The coordinate is positive at the second point",
			"&0 < c(y)",
			By(inC, points, positivity.At(c, y)))
		logDistinct := a.Have(
			"Positive distinct coordinate values have distinct logarithms",
			"log(c(x)) ≠ log(c(y)) ∨ f(x) = f(y)",
			By(cxPositive, cyPositive, distinguishes, real_exp_log.ExpLog.At(cx), real_exp_log.ExpLog.At(cy)))
		unit := a.Have(
			"Log two is a positive intercept unit",
			"&0 < log(&2)",
			ByArith(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		n, i, j, k, l, near := a.Obtain5As[Nat, Nat, Nat, Nat, Nat](
			"Approximate the two target values with one denominator",
			"∃n i j k l:num. "+
				"    0 < n ∧ "+
				"    |f(x) - ((&i - &j) * log(c(x)) + (&k - &l) * log(&2)) / &n| < e ∧ "+
				"    |f(y) - ((&i - &j) * log(c(y)) + (&k - &l) * log(&2)) / &n| < e",
			By(
				epsilon,
				unit,
				logDistinct,
				At(affine, a.TermAs[Real]("log(c(x))"), a.TermAs[Real]("log(c(y))"),
					f.Apply(x), f.Apply(y), e, a.TermAs[Real]("log(&2)"))))
		P, PDef := a.LetAs[Fun[A, Real]]("P", "λz:A. c(z) ^ i * &2 ^ k")
		Q, QDef := a.LetAs[Fun[A, Real]]("Q", "λz:A. c(z) ^ j * &2 ^ l")
		PIn := a.Have(
			"Put the positive signed powers in a coordinate product",
			"P ∈ C",
			By(
				PDef,
				inC,
				twoIn,
				powers.At(c, i),
				powers.At(two, k),
				products.At(a.TermAs[Fun[A, Real]]("λz:A. c(z) ^ i"), a.TermAs[Fun[A, Real]]("λz:A. &2 ^ k"))))
		QIn := a.Have(
			"Put the negative signed powers in the denominator product",
			"Q ∈ C",
			By(
				QDef,
				inC,
				twoIn,
				powers.At(c, j),
				powers.At(two, l),
				products.At(a.TermAs[Fun[A, Real]]("λz:A. c(z) ^ j"), a.TermAs[Fun[A, Real]]("λz:A. &2 ^ l"))))
		twoReal := a.TermAs[Real]("&2")
		logPX := a.Have(
			"Expand the numerator at the first point",
			"log(P(x)) = &i * log(c(x)) + &k * log(&2)",
			ByArith(PDef, cxPositive, At(powerProduct, cx, twoReal, i, k)))
		logQX := a.Have(
			"Expand the denominator at the first point",
			"log(Q(x)) = &j * log(c(x)) + &l * log(&2)",
			ByArith(QDef, cxPositive, At(powerProduct, cx, twoReal, j, l)))
		logPY := a.Have(
			"Expand the numerator at the second point",
			"log(P(y)) = &i * log(c(y)) + &k * log(&2)",
			ByArith(PDef, cyPositive, At(powerProduct, cy, twoReal, i, k)))
		logQY := a.Have(
			"Expand the denominator at the second point",
			"log(Q(y)) = &j * log(c(y)) + &l * log(&2)",
			ByArith(QDef, cyPositive, At(powerProduct, cy, twoReal, j, l)))
		xValue := a.Have(
			"The log difference realizes the first affine expression",
			"log(P(x)) - log(Q(x)) = (&i - &j) * log(c(x)) + (&k - &l) * log(&2)",
			ByArith(logPX, logQX))
		yValue := a.Have(
			"The log difference realizes the second affine expression",
			"log(P(y)) - log(Q(y)) = (&i - &j) * log(c(y)) + (&k - &l) * log(&2)",
			ByArith(logPY, logQY))
		a.Show(
			"The logarithmic difference meets both error bounds",
			Witness(n),
			Witness(P),
			Witness(Q),
			By(near, PIn, QIn, xValue, yValue))
	})
}

func logScaleRatio(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀x m n:real.",
		Hypotheses: []string{"&0 < m", "&0 < n"},
		Conclusion: "(x * n) / (m * n) = x / m",
	},
		func(a *Argument, x, m, n *Expr[Real], mPos, nPos Fact) {
			a.Show(
				"Cancel the positive scale shared with the denominator",
				ByArith(mPos, nPos))
		})
}

func logFunctionMaximum(
	ctx *Script,
	powerProduct, scalarMaximum, cancel *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀C:set(A → real). ∀g h u v:(A → real). ∀m n:num. ∀d:real.",
		Hypotheses: []string{
			"∀a:(A → real). a ∈ C ⇒ (∀x:A. x ∈ S ⇒ &0 < a(x))",
			"∀a b:(A → real). a ∈ C ∧ b ∈ C ⇒ (λx:A. a(x) + b(x)) ∈ C ∧ (λx:A. a(x) * b(x)) ∈ C",
			"∀a:(A → real). a ∈ C ⇒ ∀k:num. (λx:A. a(x) ^ k) ∈ C",
			"g ∈ C", "h ∈ C", "u ∈ C", "v ∈ C", "0 < m", "0 < n", "&0 < d",
		},
		Conclusion: "∃p:num. ∃a b:(A → real). " +
			"    0 < p ∧ " +
			"    a ∈ C ∧ " +
			"    b ∈ C ∧ " +
			"    (∀x:A. " +
			"        x ∈ S ⇒ " +
			"        (log(g(x)) - log(h(x))) / &m ≤ (log(a(x)) - log(b(x))) / &p ∧ " +
			"        (log(u(x)) - log(v(x))) / &n ≤ (log(a(x)) - log(b(x))) / &p ∧ " +
			"        (log(a(x)) - log(b(x))) / &p ≤ " +
			"        max((log(g(x)) - log(h(x))) / &m, (log(u(x)) - log(v(x))) / &n) + d)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		C *Expr[Set[Fun[A, Real]]],
		g, h, u, v *Arrow[A, Real],
		m, n *Expr[Nat],
		d *Expr[Real],
		positive, combine, power, gIn, hIn, uIn, vIn, mPositive, nPositive, dPositive Fact,
	) {
		M, commonScale := a.LetAs[Nat]("M", "m * n")
		mReal, nReal := a.TermAs[Real]("&m"), a.TermAs[Real]("&n")
		rM := a.Have(
			"The common scale is positive",
			"0 < M",
			ByArith(commonScale, mPositive, nPositive))
		realM := a.Have(
			"Realize the common scale in the reals",
			"&0 < &M",
			By(rM, real_order_ring.OfNumLessThan.At(a.TermAs[Nat]("0"), M)))
		mnPos := a.Have(
			"Both input scales are positive in the reals",
			"&0 < &m ∧ &0 < &n",
			ByArith(mPositive, nPositive, real_order_ring.OfNumLessThan))
		stepSize := a.Have(
			"The unpowered error budget is positive",
			"&0 < &M * d",
			ByArith(realM, dPositive))
		k, large := a.ObtainAs[Nat](
			"Take enough powers to make the logarithmic loss small",
			"∃k:num. log(&2) < &k * (&M * d)",
			By(stepSize, real_archimedean.Archimedean.At(a.TermAs[Real]("&M * d"), a.TermAs[Real]("log(&2)"))))
		logTwo := a.Have(
			"Log two is positive",
			"&0 < log(&2)",
			ByArith(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		kPositive := a.Have(
			"The power is positive",
			"0 < k",
			ByArith(stepSize, logTwo, large))
		scalePositive := a.Have(
			"The final scale is positive",
			"0 < M * k",
			ByArith(rM, kPositive))
		budget := a.Have(
			"The final scale absorbs the log two loss",
			"log(&2) < &(M * k) * d",
			ByArith(large, real_construction.OfNumMul.At(M, k)))
		P, pDef := a.LetAs[Fun[A, Real]]("P", "λx:A. g(x) ^ n * v(x) ^ m")
		Q, qDef := a.LetAs[Fun[A, Real]]("Q", "λx:A. u(x) ^ m * h(x) ^ n")
		H, hDef := a.LetAs[Fun[A, Real]]("H", "λx:A. h(x) ^ n * v(x) ^ m")
		gPower, hPower := a.TermAs[Fun[A, Real]]("λx:A. g(x) ^ n"), a.TermAs[Fun[A, Real]]("λx:A. h(x) ^ n")
		uPower, vPower := a.TermAs[Fun[A, Real]]("λx:A. u(x) ^ m"), a.TermAs[Fun[A, Real]]("λx:A. v(x) ^ m")
		pIn := a.Have(
			"Clear the first numerator to the common denominator",
			"P ∈ C",
			By(pDef, gIn, vIn, power.At(g, n), power.At(v, m), combine.At(gPower, vPower)))
		qIn := a.Have(
			"Clear the second numerator to the common denominator",
			"Q ∈ C",
			By(qDef, uIn, hIn, power.At(u, m), power.At(h, n), combine.At(uPower, hPower)))
		HIn := a.Have(
			"Multiply the powered denominators",
			"H ∈ C",
			By(hDef, hIn, vIn, power.At(h, n), power.At(v, m), combine.At(hPower, vPower)))
		pPower, qPower := a.TermAs[Fun[A, Real]]("λx:A. P(x) ^ k"), a.TermAs[Fun[A, Real]]("λx:A. Q(x) ^ k")
		sumIn := a.Have(
			"Use the sum of the powered numerators",
			"(λx:A. P(x) ^ k + Q(x) ^ k) ∈ C",
			By(pIn, qIn, power.At(P, k), power.At(Q, k), combine.At(pPower, qPower)))
		denIn := a.Have(
			"Raise the common denominator to the same power",
			"(λx:A. H(x) ^ k) ∈ C",
			By(HIn, power.At(H, k)))
		scale := a.TermAs[Nat]("M * k")
		sum := a.TermAs[Fun[A, Real]]("λx:A. P(x) ^ k + Q(x) ^ k")
		den := a.TermAs[Fun[A, Real]]("λx:A. H(x) ^ k")
		pointwise := a.Have(
			"The logarithmic estimate holds at every carrier point",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ S"},
				Conclusion: "(log(g(x)) - log(h(x))) / &m ≤ " +
					"(log(P(x) ^ k + Q(x) ^ k) - log(H(x) ^ k)) / &(M * k) ∧ " +
					"(log(u(x)) - log(v(x))) / &n ≤ (log(P(x) ^ k + Q(x) ^ k) - log(H(x) ^ k)) / &(M * k) ∧ " +
					"(log(P(x) ^ k + Q(x) ^ k) - log(H(x) ^ k)) / &(M * k) ≤ " +
					"max((log(g(x)) - log(h(x))) / &m, (log(u(x)) - log(v(x))) / &n) + d",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inS := b.Assume()
				pAt := b.Have(
					"The first scaled numerator is positive",
					"&0 < P(x)",
					By(inS, pIn, positive.At(P, x)))
				qAt := b.Have(
					"The second scaled numerator is positive",
					"&0 < Q(x)",
					By(inS, qIn, positive.At(Q, x)))
				HAt := b.Have(
					"The common denominator is positive",
					"&0 < H(x)",
					By(inS, HIn, positive.At(H, x)))
				gAt := b.Have(
					"The original first numerator is positive",
					"&0 < g(x)",
					By(inS, gIn, positive.At(g, x)))
				hAt := b.Have(
					"The original first denominator is positive",
					"&0 < h(x)",
					By(inS, hIn, positive.At(h, x)))
				uAt := b.Have(
					"The original second numerator is positive",
					"&0 < u(x)",
					By(inS, uIn, positive.At(u, x)))
				vAt := b.Have(
					"The original second denominator is positive",
					"&0 < v(x)",
					By(inS, vIn, positive.At(v, x)))
				logP := b.Have(
					"Expand the first scaled numerator",
					"log(P(x)) = &n * log(g(x)) + &m * log(v(x))",
					By(pDef, gAt, vAt, At(powerProduct, b.TermAs[Real]("g(x)"), b.TermAs[Real]("v(x)"), n, m)))
				logQ := b.Have(
					"Expand the second scaled numerator",
					"log(Q(x)) = &m * log(u(x)) + &n * log(h(x))",
					By(qDef, uAt, hAt, At(powerProduct, b.TermAs[Real]("u(x)"), b.TermAs[Real]("h(x)"), m, n)))
				logH := b.Have(
					"Expand the common denominator",
					"log(H(x)) = &n * log(h(x)) + &m * log(v(x))",
					By(hDef, hAt, vAt, At(powerProduct, b.TermAs[Real]("h(x)"), b.TermAs[Real]("v(x)"), n, m)))
				mFirst := b.Have(
					"Read the common scale as the product of the two scales",
					"&M = &m * &n",
					ByArith(commonScale, real_construction.OfNumMul.At(m, n)))
				nFirst := b.Have(
					"Commute the two scales in the denominator",
					"&M = &n * &m",
					ByArith(mFirst))
				pDiff := b.Have(
					"The first logarithmic difference gains a factor n",
					"log(P(x)) - log(H(x)) = (log(g(x)) - log(h(x))) * &n",
					ByArith(logP, logH))
				qDiff := b.Have(
					"The second logarithmic difference gains a factor m",
					"log(Q(x)) - log(H(x)) = (log(u(x)) - log(v(x))) * &m",
					ByArith(logQ, logH))
				pRatio := b.Have(
					"Cancel n to recover the first input",
					"(log(P(x)) - log(H(x))) / &M = (log(g(x)) - log(h(x))) / &m",
					ByArith(pDiff, mFirst, mnPos, At(cancel, b.TermAs[Real]("log(g(x)) - log(h(x))"), mReal, nReal)))
				qRatio := b.Have(
					"Cancel m to recover the second input",
					"(log(Q(x)) - log(H(x))) / &M = (log(u(x)) - log(v(x))) / &n",
					ByArith(qDiff, nFirst, mnPos, At(cancel, b.TermAs[Real]("log(u(x)) - log(v(x))"), nReal, mReal)))
				_, bounds := b.ObtainAs[Real](
					"Apply the scalar sum-of-powers bound",
					"∃r:real. "+
						"    r = (log(P(x) ^ k + Q(x) ^ k) - log(H(x) ^ k)) / &(M * k) ∧ "+
						"    (log(P(x)) - log(H(x))) / &M ≤ r ∧ "+
						"    (log(Q(x)) - log(H(x))) / &M ≤ r ∧ "+
						"    r ≤ max((log(P(x)) - log(H(x))) / &M, (log(Q(x)) - log(H(x))) / &M) + d",
					By(
						pAt,
						qAt,
						HAt,
						rM,
						kPositive,
						budget,
						At(scalarMaximum, b.TermAs[Real]("P(x)"), b.TermAs[Real]("Q(x)"), b.TermAs[Real]("H(x)"), d, M, k)))
				b.Show(
					"Express both scalar inputs in their original representation",
					By(bounds, pRatio, qRatio))
			}))
		a.Show(
			"The sum of powers lies between the maximum and the allowed excess",
			Witness(scale),
			Witness(sum),
			Witness(den),
			By(scalePositive, sumIn, denIn, pointwise))
	})
}

func logFiniteCover(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀D:set(A → real). ∀S V:set(A). ∀f b:(A → real). ∀F:set(set(A)).",
		Hypotheses: []string{
			"∃g:(A → real). g ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x))",
			"∀g h:(A → real). ∀d:real. " +
				"    g ∈ D ∧ h ∈ D ∧ &0 < d ⇒ " +
				"    ∃r:(A → real). r ∈ D ∧ (∀x:A. x ∈ S ⇒ g(x) ≤ r(x) ∧ h(x) ≤ r(x) ∧ r(x) ≤ max(g(x), h(x)) + d)",
			"finite(F)",
			"∀U:set(A). " +
				"    U ∈ F ⇒ " +
				"    ∃g:(A → real). " +
				"        g ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ U ⇒ f(x) < g(x)) ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x))",
		},
		Conclusion: "∀e:real. " +
			"    &0 < e ⇒ " +
			"    ∃r:(A → real). " +
			"        r ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ ⋃F ⇒ f(x) < r(x)) ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ r(x) < b(x) + e)",
	}, func(a *Argument, D *Expr[Set[Fun[A, Real]]], S, V *Expr[Set[A]], f, b *Arrow[A, Real],
		F *Expr[Set[Set[A]]], seed, join, finite, pieces Fact) {
		induction := a.TermAs[Fun[Set[Set[A]], Bool]](
			"λJ:set(set(A)). " +
				"    (∀U:set(A). " +
				"        U ∈ J ⇒ " +
				"        ∃g:(A → real). " +
				"            g ∈ D ∧ " +
				"            (∀x:A. x ∈ S ∧ x ∈ U ⇒ f(x) < g(x)) ∧ " +
				"            (∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x))) ⇒ " +
				"    ∀e:real. " +
				"        &0 < e ⇒ " +
				"        ∃r:(A → real). " +
				"            r ∈ D ∧ " +
				"            (∀x:A. x ∈ S ∧ x ∈ ⋃J ⇒ f(x) < r(x)) ∧ " +
				"            (∀x:A. x ∈ S ∧ x ∈ V ⇒ r(x) < b(x) + e)")
		a.Show(
			"Join local lower bounds along a finite family",
			ByInduction(
				At(finite_set.FiniteInduct.Inst[Set[A]](), induction), finite, pieces,
				Case(
					"Use the initial upper-bounded function for the empty family",
					Derive(func(b *Argument) {
						b.Assume()
						b.FixAs[Real]("e")
						errorPositive := b.Assume()
						g, initial := b.UnpackAs[Fun[A, Real]](seed, "g")
						bounds := b.Conjuncts(
							initial,
							"The initial function belongs to the class",
							"It lies below the upper bound")
						empty := b.Have(
							"The union of the empty family contains no points",
							"∀x:A. x ∉ ⋃∅⟨A:A → bool⟩",
							BySets())
						upperRelaxed := b.Have(
							"Allow the error in the upper bound",
							"∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x) + e",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inBoth := c.Assume()
								under := c.Have(
									"The initial function lies below the bound at this point",
									"g(x) < b(x)",
									By(inBoth, bounds[1].At(x)))
								c.Show(
									"Relax the bound by the positive error",
									ByArith(under, errorPositive))
							}))
						b.Show(
							"There are no lower bounds to enforce yet",
							Witness(g),
							By(bounds[0], empty, upperRelaxed))
					})),
				Case(
					"Join the old approximant with the new local lower bound",
					Derive(func(b *Argument) {
						U := b.FixAs[Set[A]]("U")
						b.FixAs[Set[Set[A]]]("J")
						previous := b.Assume()
						inserted := b.Assume()
						b.FixAs[Real]("e")
						errorPositive := b.Assume()
						half := b.TermAs[Real]("e / &2")
						halfPositive := b.Have(
							"Allocate half of the tolerance to the earlier union",
							"&0 < e / &2",
							ByArith(errorPositive))
						before := b.Have(
							"The earlier pieces retain their local lower bounds",
							Statement{
								Binders:    "∀W:set(A).",
								Hypotheses: []string{"W ∈ J"},
								Conclusion: "∃g:(A → real). " +
									"    g ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ W ⇒ f(x) < g(x)) ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x))",
							},
							BySets(inserted))
						g, gBounds := b.ObtainAs[Fun[A, Real]](
							"Join the earlier pieces with half the tolerance",
							"∃g:(A → real). "+
								"    g ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ ⋃J ⇒ f(x) < g(x)) ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ g(x) < b(x) + e / &2)",
							By(before, halfPositive, previous.At(half)))
						gParts := b.Conjuncts(
							gBounds,
							"The earlier approximant belongs to D",
							"It dominates the target on the earlier union",
							"It respects the relaxed upper bound")
						newPiece := b.Have(
							"The inserted piece belongs to the enlarged family",
							"U ∈ insert(U, J)",
							BySets())
						h, hBounds := b.ObtainAs[Fun[A, Real]](
							"Take the local lower bound for the inserted piece",
							"∃h:(A → real). h ∈ D ∧ (∀x:A. x ∈ S ∧ x ∈ U ⇒ f(x) < h(x)) ∧ (∀x:A. x ∈ S ∧ x ∈ V ⇒ h(x) < b(x))",
							By(newPiece, inserted.At(U)))
						hParts := b.Conjuncts(
							hBounds,
							"The new local approximant belongs to D",
							"It dominates the target on the new piece",
							"It lies below the upper bound")
						r, rBounds := b.ObtainAs[Fun[A, Real]](
							"Use the remaining half of the tolerance to join the two functions",
							"∃r:(A → real). "+
								"    r ∈ D ∧ (∀x:A. x ∈ S ⇒ g(x) ≤ r(x) ∧ h(x) ≤ r(x) ∧ r(x) ≤ max(g(x), h(x)) + e / &2)",
							By(gParts[0], hParts[0], halfPositive, join.At(g, h, half)))
						rParts := b.Conjuncts(
							rBounds,
							"The join belongs to D",
							"The join dominates both inputs with a bounded excess")
						lower := b.Have(
							"The join dominates the target on the whole enlarged union",
							"∀y:A. y ∈ S ∧ y ∈ ⋃insert(U, J) ⇒ f(y) < r(y)",
							Derive(func(c *Argument) {
								y := c.FixAs[A]("y")
								onUnion := c.Assume()
								either := c.Have(
									"The point lies in the new piece or earlier union",
									"y ∈ U ∨ y ∈ ⋃J",
									BySets(onUnion))
								dominates := c.Have(
									"The join dominates both inputs at the point",
									"g(y) ≤ r(y) ∧ h(y) ≤ r(y)",
									By(onUnion, rParts[1].At(y)))
								c.Show(
									"The applicable local lower bound gives the result",
									ByArith(onUnion, either, dominates, gParts[1].At(y), hParts[1].At(y)))
							}))
						bounded := b.Have(
							"The join respects the upper bound with the full tolerance",
							"∀x:A. x ∈ S ∧ x ∈ V ⇒ r(x) < b(x) + e",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inBoth := c.Assume()
								gUpper := c.Have(
									"The previous approximation uses half the tolerance",
									"g(x) < b(x) + e / &2",
									By(inBoth, gParts[2].At(x)))
								hUpper := c.Have(
									"The inserted local function uses no tolerance",
									"h(x) < b(x)",
									By(inBoth, hParts[2].At(x)))
								joinUpper := c.Have(
									"The join adds no more than the second half",
									"r(x) ≤ max(g(x), h(x)) + e / &2",
									By(inBoth, rParts[1].At(x)))
								maxUpper := c.Have(
									"Both inputs lie below the half-relaxed bound",
									"max(g(x), h(x)) < b(x) + e / &2",
									ByArith(
										gUpper,
										hUpper,
										errorPositive,
										real_sup_inf.MaxLessThan.At(
											c.TermAs[Real]("g(x)"), c.TermAs[Real]("h(x)"), c.TermAs[Real]("b(x) + e / &2"))))
								c.Show(
									"Add the two halves",
									ByArith(joinUpper, maxUpper))
							}))
						b.Show(
							"The join satisfies both estimates",
							Witness(r),
							By(rParts[0], lower, bounded))
					})),
			))
	})
}

func logCompactCover(ctx *Script, finiteJoin *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀T:set(set(A)). ∀D:set(A → real). ∀V:set(A). ∀f b:(A → real). ∀e:real.",
		Hypotheses: []string{
			"is_topology(T)", "compact_in(T, ⋃T)", "⋃T ≠ ∅", "continuous_map(T, real_topology, f)",
			"∀g:(A → real). g ∈ D ⇒ continuous_map(T, real_topology, g)",
			"∀g h:(A → real). ∀d:real. " +
				"    g ∈ D ∧ h ∈ D ∧ &0 < d ⇒ " +
				"    ∃r:(A → real). " +
				"        r ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ g(x) ≤ r(x) ∧ h(x) ≤ r(x) ∧ r(x) ≤ max(g(x), h(x)) + d)",
			"&0 < e",
			"∀x:A. x ∈ ⋃T ⇒ ∃g:(A → real). g ∈ D ∧ f(x) < g(x) ∧ (∀y:A. y ∈ ⋃T ∧ y ∈ V ⇒ g(y) < b(y))",
		},
		Conclusion: "∃r:(A → real). " +
			"    r ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ f(x) < r(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ r(x) < b(x) + e)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		D *Expr[Set[Fun[A, Real]]],
		V *Expr[Set[A]],
		f, b *Arrow[A, Real],
		e *Expr[Real],
		topology, compactness, nonempty, continuousF, continuousD, join, errorPositive, local Fact,
	) {
		carrier := a.TermAs[Set[A]]("⋃T")
		O, coverDef := a.LetAs[Set[Set[A]]]("O",
			"{U:set(A) | "+
				"    U ∈ T ∧ "+
				"    (∃g:(A → real). "+
				"        g ∈ D ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ U ⇒ f(x) < g(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ g(x) < b(x)))}")
		open := a.Have(
			"Every admissible neighborhood is open",
			"O ⊆ T",
			BySets(coverDef))
		cover := a.Have(
			"The admissible neighborhoods cover the carrier",
			"⋃T ⊆ ⋃O",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				x := c.FixAs[A]("x")
				inCarrier := c.Assume()
				g, support := c.ObtainAs[Fun[A, Real]](
					"Choose a function strictly above the target at this point",
					"∃g:(A → real). g ∈ D ∧ f(x) < g(x) ∧ (∀y:A. y ∈ ⋃T ∧ y ∈ V ⇒ g(y) < b(y))",
					By(inCarrier, local.At(x)))
				bounds := c.Conjuncts(
					support,
					"The local function belongs to D",
					"It exceeds the target at the chosen point",
					"It respects the upper bound on V")
				continuousG := c.Have(
					"The local function is continuous",
					"continuous_map(T, real_topology, g)",
					By(bounds[0], continuousD.At(g)))
				difference := c.TermAs[Fun[A, Real]]("λy:A. f(y) - g(y)")
				continuousDifference := c.Have(
					"The difference with the target is continuous",
					"continuous_map(T, real_topology, λy:A. f(y) - g(y))",
					By(topology, continuousF, continuousG, real_valued.ContinuousRealSub.At(T, f, g)))
				_, sublevel := c.LetAs[Set[A]]("U", "{y:A | y ∈ ⋃T ∧ f(y) - g(y) < &0}")
				rays := c.Have(
					"Strict real sublevels and superlevels are open",
					"∀t:real. {y:A | y ∈ ⋃T ∧ f(y) - g(y) < t} ∈ T ∧ {y:A | y ∈ ⋃T ∧ t < f(y) - g(y)} ∈ T",
					By(Normalized, topology, continuousDifference, real_valued.ContinuousIntoRealIff.At(T, difference)))
				UOpen := c.Have(
					"Use the open strict sublevel at zero",
					"U ∈ T",
					By(sublevel, rays.At(c.TermAs[Real]("&0"))))
				strict := c.Have(
					"The point satisfies the strict sublevel inequality",
					"f(x) - g(x) < &0",
					ByArith(bounds[1]))
				inU := c.Have(
					"The chosen point lies in its open neighborhood",
					"x ∈ U",
					BySets(inCarrier, strict, sublevel))
				dominates := c.Have(
					"Throughout the neighborhood the local function exceeds the target",
					"∀z:A. z ∈ ⋃T ∧ z ∈ U ⇒ f(z) < g(z)",
					Derive(func(d *Argument) {
						d.FixAs[A]("z")
						inNeighborhood := d.Assume()
						strict := d.Have(
							"Read the neighborhood’s strict defining inequality",
							"f(z) - g(z) < &0",
							BySets(inNeighborhood, sublevel))
						d.Show(
							"Move the local function to the right",
							ByArith(strict))
					}))
				witness := c.Have(
					"The neighborhood has an admissible comparison function",
					"∃w:(A → real). "+
						"    w ∈ D ∧ (∀z:A. z ∈ ⋃T ∧ z ∈ U ⇒ f(z) < w(z)) ∧ (∀z:A. z ∈ ⋃T ∧ z ∈ V ⇒ w(z) < b(z))",
					Witness(g),
					By(bounds[0], dominates, bounds[2]))
				inCover := c.Have(
					"The neighborhood is an admissible member of the cover",
					"U ∈ O",
					coverDef.Rw(),
					By(UOpen, witness))
				c.Show(
					"The point lies in the union of the cover",
					By(inCover, inU, set_basic.InUnions.At(O, x)))
			}))
		finiteCover := a.Have(
			"Read the finite subcover property of compactness",
			"∀c:set(set(A)). c ⊆ T ∧ ⋃T ⊆ ⋃c ⇒ ∃F:set(set(A)). F ⊆ c ∧ finite(F) ∧ ⋃T ⊆ ⋃F",
			By(compactness, compact.CompactInDef.At(T, carrier)))
		F, subcover := a.ObtainAs[Set[Set[A]]](
			"Choose a finite subcover",
			"∃F:set(set(A)). F ⊆ O ∧ finite(F) ∧ ⋃T ⊆ ⋃F",
			By(open, cover, finiteCover.At(O)))
		sub := a.Conjuncts(
			subcover,
			"The selected neighborhoods are admissible",
			"The selected family is finite",
			"The selected family covers the carrier")
		x, point := a.ObtainAs[A](
			"Take a point to obtain an initial function",
			"∃x:A. x ∈ ⋃T",
			BySets(nonempty))
		g, initial := a.ObtainAs[Fun[A, Real]](
			"Take the local function at this point",
			"∃g:(A → real). g ∈ D ∧ f(x) < g(x) ∧ (∀y:A. y ∈ ⋃T ∧ y ∈ V ⇒ g(y) < b(y))",
			By(point, local.At(x)))
		seed := a.Have(
			"An initial function already respects the upper bound",
			"∃g:(A → real). g ∈ D ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ g(x) < b(x))",
			Witness(g),
			By(initial))
		patches := a.Have(
			"Every selected neighborhood has its local function",
			Statement{
				Binders:    "∀U:set(A).",
				Hypotheses: []string{"U ∈ F"},
				Conclusion: "∃g:(A → real). " +
					"    g ∈ D ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ U ⇒ f(x) < g(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ g(x) < b(x))",
			},
			BySets(sub[0], coverDef))
		r, joined := a.ObtainAs[Fun[A, Real]](
			"Join the finitely many local functions with the prescribed excess",
			"∃r:(A → real). "+
				"    r ∈ D ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ ⋃F ⇒ f(x) < r(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ r(x) < b(x) + e)",
			By(seed, join, sub[1], patches, errorPositive, At(finiteJoin, D, carrier, V, f, b, F, e)))
		a.Show(
			"The joined lower bound holds on the whole carrier",
			Witness(r),
			BySets(sub[2], joined))
	})
}

func logTwoCovers(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀T:set(set(A)). ∀D:set(A → real). ∀f:(A → real). ∀d:real.",
		Hypotheses: []string{
			"is_topology(T)", "continuous_map(T, real_topology, f)", "&0 < d",
			"∀g:(A → real). g ∈ D ⇒ (λx:A. -g(x)) ∈ D",
			"∀x y:A. x ∈ ⋃T ∧ y ∈ ⋃T ⇒ ∃g:(A → real). g ∈ D ∧ |f(x) - g(x)| < d ∧ |f(y) - g(y)| < d",
			"∀V:set(A). ∀a b:(A → real). " +
				"    continuous_map(T, real_topology, a) ∧ " +
				"    (∀x:A. " +
				"        x ∈ ⋃T ⇒ ∃g:(A → real). g ∈ D ∧ a(x) < g(x) ∧ (∀y:A. y ∈ ⋃T ∧ y ∈ V ⇒ g(y) < b(y))) ⇒ " +
				"    ∃r:(A → real). " +
				"        r ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ a(x) < r(x)) ∧ (∀x:A. x ∈ ⋃T ∧ x ∈ V ⇒ r(x) < b(x) + d)",
		},
		Conclusion: "∃r:(A → real). r ∈ D ∧ (∀x:A. x ∈ ⋃T ⇒ |f(x) - r(x)| < &3 * d)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		D *Expr[Set[Fun[A, Real]]],
		f *Arrow[A, Real],
		d *Expr[Real],
		topology, continuousF, dPositive, negation, pair, compactJoin Fact,
	) {
		lower, lowerDef := a.LetAs[Fun[A, Real]]("lower", "λx:A. -f(x) - d")
		shiftedTarget, shiftedTargetDef := a.LetAs[Fun[A, Real]]("shiftedTarget", "λx:A. f(x) - &2 * d")
		negative := a.TermAs[Fun[A, Real]]("λx:A. -f(x)")
		constantD := a.TermAs[Fun[A, Real]]("λx:A. d")
		doubleD := a.TermAs[Fun[A, Real]]("λx:A. &2 * d")
		negContinuous := a.Have(
			"The negative of the target is continuous",
			"continuous_map(T, real_topology, λx:A. -f(x))",
			By(topology, continuousF, real_valued.ContinuousRealNeg.At(T, f)))
		dContinuous := a.Have(
			"The constant tolerance is continuous",
			"continuous_map(T, real_topology, λx:A. d)",
			By(topology, real_valued.ContinuousRealConstant.At(T, d)))
		lowerContinuous := a.Have(
			"Shift the negative target down by the tolerance",
			"continuous_map(T, real_topology, lower)",
			By(
				Normalized,
				lowerDef,
				topology,
				negContinuous,
				dContinuous,
				real_valued.ContinuousRealSub.At(T, negative, constantD)))
		doubleContinuous := a.Have(
			"Twice the tolerance is also continuous",
			"continuous_map(T, real_topology, λx:A. &2 * d)",
			By(topology, real_valued.ContinuousRealConstant.At(T, a.TermAs[Real]("&2 * d"))))
		shiftedTargetContinuous := a.Have(
			"Shift the target down by twice the tolerance",
			"continuous_map(T, real_topology, shiftedTarget)",
			By(
				shiftedTargetDef,
				topology,
				continuousF,
				doubleContinuous,
				real_valued.ContinuousRealSub.At(T, f, doubleD)))
		nearEach := a.Have(
			"At each point build an approximant bounded above everywhere",
			"∀x:A. x ∈ ⋃T ⇒ ∃w:(A → real). w ∈ D ∧ shiftedTarget(x) < w(x) ∧ (∀y:A. y ∈ ⋃T ⇒ w(y) < f(y) + d)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				V, singleton := b.LetAs[Set[A]]("V", "{x}")
				bound, boundDef := b.LetAs[Fun[A, Real]]("bound", "λz:A. -f(x) + d")
				negativePatches := b.Have(
					"Negate the two-point approximants to obtain one-sided bounds",
					"∀y:A. y ∈ ⋃T ⇒ ∃v:(A → real). v ∈ D ∧ lower(y) < v(y) ∧ (∀z:A. z ∈ ⋃T ∧ z ∈ V ⇒ v(z) < bound(z))",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						yIn := c.Assume()
						u, approximates := c.ObtainAs[Fun[A, Real]](
							"Approximate the target at both points",
							"∃u:(A → real). u ∈ D ∧ |f(x) - u(x)| < d ∧ |f(y) - u(y)| < d",
							By(xIn, yIn, pair.At(x, y)))
						input := c.Conjuncts(
							approximates,
							"The pair approximant belongs to D",
							"It is close at the fixed point",
							"It is close at the covered point")
						negativeIn := c.Have(
							"The negative pair approximant belongs to D",
							"(λz:A. -u(z)) ∈ D",
							By(input[0], negation.At(u)))
						lowerAt := c.Have(
							"The negative approximant exceeds the shifted negative target at y",
							"lower(y) < -u(y)",
							ByArith(lowerDef, input[2]))
						upperAt := c.Have(
							"It lies below the constant bound at x",
							"-u(x) < bound(x)",
							ByArith(boundDef, input[1]))
						upperOn := c.Have(
							"The upper bound is required only at the fixed point",
							"∀z:A. z ∈ ⋃T ∧ z ∈ V ⇒ -u(z) < bound(z)",
							BySets(singleton, upperAt))
						c.Show(
							"Use the negative pair approximant on this patch",
							Witness(c.TermAs[Fun[A, Real]]("λz:A. -u(z)")),
							By(negativeIn, lowerAt, upperOn))
					}))
				v, nearNegative := b.ObtainAs[Fun[A, Real]](
					"Use a finite cover to join the negative lower bounds",
					"∃v:(A → real). "+
						"    v ∈ D ∧ (∀y:A. y ∈ ⋃T ⇒ lower(y) < v(y)) ∧ (∀z:A. z ∈ ⋃T ∧ z ∈ V ⇒ v(z) < bound(z) + d)",
					By(lowerContinuous, negativePatches, compactJoin.At(V, lower, bound)))
				parts := b.Conjuncts(
					nearNegative,
					"The joined function belongs to D",
					"It exceeds the shifted negative target everywhere",
					"It respects the bound on the singleton")
				negativeIn := b.Have(
					"Negate back to get an upper approximant",
					"(λz:A. -v(z)) ∈ D",
					By(parts[0], negation.At(v)))
				inSingleton := b.Have(
					"The fixed point belongs to its singleton",
					"x ∈ V",
					BySets(singleton))
				upperAt := b.Have(
					"The joined negative function is bounded above at the fixed point",
					"v(x) < bound(x) + d",
					By(xIn, inSingleton, parts[2].At(x)))
				lowerAt := b.Have(
					"At the fixed point the approximant exceeds the shifted target",
					"shiftedTarget(x) < -v(x)",
					ByArith(upperAt, boundDef, shiftedTargetDef))
				upperEverywhere := b.Have(
					"Negating gives the global upper estimate",
					"∀y:A. y ∈ ⋃T ⇒ -v(y) < f(y) + d",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						yIn := c.Assume()
						c.Show(
							"Reverse the pointwise negative lower bound",
							ByArith(lowerDef, yIn, parts[1].At(y)))
					}))
				b.Show(
					"Use this upper approximant at the fixed point",
					Witness(b.TermAs[Fun[A, Real]]("λz:A. -v(z)")),
					By(negativeIn, lowerAt, upperEverywhere))
			}))
		raisedTarget, raisedTargetDef := a.LetAs[Fun[A, Real]]("raisedTarget", "λy:A. f(y) + d")
		r, both := a.ObtainAs[Fun[A, Real]](
			"Use a second finite cover to enforce the lower bound everywhere",
			"∃r:(A → real). "+
				"    r ∈ D ∧ "+
				"    (∀y:A. y ∈ ⋃T ⇒ shiftedTarget(y) < r(y)) ∧ "+
				"    (∀z:A. z ∈ ⋃T ⇒ r(z) < raisedTarget(z) + d)",
			By(
				shiftedTargetContinuous,
				nearEach,
				compactJoin.At(a.TermAs[Set[A]]("⋃T"), shiftedTarget, raisedTarget)))
		bounds := a.Conjuncts(
			both,
			"The uniform approximant belongs to D",
			"It lies above the lowered target everywhere",
			"It lies below the raised target everywhere")
		uniform := a.Have(
			"Combine the two one-sided estimates into a uniform error",
			"∀x:A. x ∈ ⋃T ⇒ |f(x) - r(x)| < &3 * d",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"The two-sided gap is less than three tolerances",
					ByArith(xIn, raisedTargetDef, shiftedTargetDef, dPositive, bounds[1].At(x), bounds[2].At(x)))
			}))
		a.Show(
			"Use the function from the second cover",
			Witness(r),
			By(bounds[0], uniform))
	})
}
