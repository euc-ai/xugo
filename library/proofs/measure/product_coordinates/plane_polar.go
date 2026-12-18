package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_integral"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

// The pairs of reals the polar chart reads, and the vectors of the plane.
type polarPair = Prod[Real, Real]
type polarVector = Fun[Nat, Real]

// PlanePolar — the planar polar-coordinate formula: the integral of an
// integrable f over the plane is the integral over r > 0 of r times the
// integral of f(r cos a, r sin a) over a ∈ [0, 2π]. The plane is read as pairs
// (x, y); the shear y = xu carries weight |x|; the slope u = tan a has density
// 1/(1 + u²), so on the open half-circle chart −π/2 < a < π/2 the signed radius
// r = x/cos a carries weight |r|, the cos² of the shear and the slope density
// cancelling; negative radii fold onto positive ones by a half turn, and the
// two half-circles join by the 2π-periodicity of cos and sin into one turn.
var PlanePolar = planePolarThm{family.Add(registry.ProofEntry{
	Name: "PlanePolar",
	Key:  "prop_4d6c670d0457cc5c",
	Reading: "The integral of a planar integrable function equals its iterated " +
		"integral over the positive radius and one full turn, weighted by the radius.",
	Build: family.Sections(Statement{
		Binders: "∀f:((num → real) → real).",
		Hypotheses: []string{
			"real_integrable(vec_plane, " +
				"    borel_sets(euclidean_topology(2)), " +
				"    product_lebesgue(2), " +
				"    λx:(num → real). f(x))",
		},
		Conclusion: "measure_integral(vec_plane, " +
			"    borel_sets(euclidean_topology(2)), " +
			"    product_lebesgue(2), " +
			"    λx:(num → real). f(x)) = " +
			"lebesgue_integral(λr:real. " +
			"        COND(&0 < r, " +
			"            r * " +
			"            lebesgue_integral( " +
			"                λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, f(λi:num. r * polar_direction(a, i)), &0)), " +
			"            &0))",
		Abbrev: Abbrev{
			{Name: "planarSpace", Text: "{x:num → real | vec⟨2⟩(real_of_num(0), x)}"},
			{Name: "planarEvents", Text: "borel_sets(euclidean_topology(2))"},
			{Name: "embed", Text: "λp:prod(real, real). λi:num. COND(i = 0, fst(p), COND(i = 1, snd(p), &0))"},
			{Name: "lebesgueSets", Text: "{E:set(real) | lebesgue_measurable(E)}"},
			{Name: "slopeWeight", Text: "λt:real. &1 / (&1 + t ^ 2)"},
			{Name: "slopeDensity", Text: "λt:real. extended_of_real(«slopeWeight»(t))"},
			{Name: "slopeMass", Text: "density_measure(𝕌, " +
				"    borel_sets(real_topology), " +
				"    lebesgue_outer_measure, " +
				"    «slopeDensity»)"},
			{Name: "arctanRange", Text: "⟬-(π / &2), π / &2⟭"},
			{Name: "cutTangent", Text: "λa:real. COND(a ∈ «arctanRange», tan(a), &0)"},
			{Name: "cutAngularMass", Text: "restricted_measure(lebesgue_outer_measure, «arctanRange»)"},
			{Name: "slopePush", Text: "pushforward_measure(𝕌, «cutAngularMass», «cutTangent»)"},
			{Name: "lineIntervals", Text: "{E:set(real) | ∃l u:real. E = ⟦l, u⟧}"},
			{Name: "lineWindows", Text: "λn:num. ⟦-&n, &n⟧"},
			{Name: "pairEvents", Text: "product_sigma(𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology), " +
				"    𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology))"},
			{Name: "pairMass", Text: "product_measure(𝕌⟨A:real⟩, " +
				"    borel_sets(real_topology), " +
				"    lebesgue_outer_measure, " +
				"    lebesgue_outer_measure)"},
			{Name: "lineIntegral", Text: "λh:(real → extended_nonneg_real). " +
				"    nonneg_integral(𝕌, borel_sets(real_topology), lebesgue_outer_measure, h)"},
			{Name: "lineSigned", Text: "λh:(real → real). " +
				"    measure_integral(𝕌, borel_sets(real_topology), lebesgue_outer_measure, h)"},
			{Name: "pairIntegral", Text: "λh:(prod(real, real) → extended_nonneg_real). " +
				"    nonneg_integral(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «pairMass», h)"},
			{Name: "pairSigned", Text: "λh:(prod(real, real) → real). " +
				"    measure_integral(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «pairMass», h)"},
			{Name: "polarArgument", Text: "λp:prod(real, real). (fst(p) * cos(snd(p)), fst(p) * sin(snd(p)))"},
			{Name: "angularRestriction", Text: "λf:(prod(real, real) → real). λr a:real. " +
				"    COND(a ∈ ⟦&0, &2 * π⟧, f(«polarArgument»((r, a))), &0)"},
			{Name: "weightedPolar", Text: "λf:(prod(real, real) → real). λp:prod(real, real). " +
				"    COND(&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧, fst(p) * f(«polarArgument»(p)), &0)"},
			{Name: "radialIntegral", Text: "λf:(prod(real, real) → real). λr:real. " +
				"    COND(&0 < r, r * lebesgue_integral(«angularRestriction»(f, r)), &0)"},
			{Name: "positiveSection", Text: "λg:(prod(real, real) → real). λr:real. " +
				"    «lineIntegral»(λa:real. extended_of_real(g((r, a))))"},
			{Name: "negativeSection", Text: "λg:(prod(real, real) → real). λr:real. " +
				"    «lineIntegral»(λa:real. extended_of_real(-g((r, a))))"},
			{Name: "affine", Text: "λq p x:real. q * x + p"},
			{Name: "constantDensity", Text: "λc x:real. extended_of_real(c)"},
			{Name: "affineMass", Text: "λq:real. " +
				"    density_measure(𝕌, " +
				"        borel_sets(real_topology), " +
				"        lebesgue_outer_measure, " +
				"        «constantDensity»(|q|))"},
			{Name: "cutNonnegative", Text: "λE:set(real). λh:(real → extended_nonneg_real). λx:real. " +
				"    COND(x ∈ E, h(x), &0)"},
			{Name: "cutIntegral", Text: "λE:set(real). λh:(real → extended_nonneg_real). " +
				"    «lineIntegral»(«cutNonnegative»(E, h))"},
			{Name: "indicatorDensity", Text: "λE:set(real). " +
				"    density_measure(𝕌, " +
				"        borel_sets(real_topology), " +
				"        lebesgue_outer_measure, " +
				"        «cutNonnegative»(E, «constantDensity»(&1)))"},
			{Name: "firstIntegral", Text: "λk:(prod(real, real) → extended_nonneg_real). λx:real. " +
				"    «lineIntegral»(λy:real. k((x, y)))"},
			{Name: "secondIntegral", Text: "λk:(prod(real, real) → extended_nonneg_real). λy:real. " +
				"    «lineIntegral»(λx:real. k((x, y)))"},
			{Name: "embedPositive", Text: "λg:(prod(real, real) → real). λp:prod(real, real). " +
				"    extended_of_real(g(p))"},
			{Name: "cartesianShear", Text: "λp:prod(real, real). (fst(p), fst(p) * snd(p))"},
			{Name: "shearWeight", Text: "λf:(prod(real, real) → real). λp:prod(real, real). " +
				"    |fst(p)| * f(«cartesianShear»(p))"},
			{Name: "slopeArgument", Text: "λp:prod(real, real). " +
				"    (fst(p) * cos(arctan(snd(p))), fst(p) * sin(arctan(snd(p))))"},
			{Name: "radialSlopeWeight", Text: "λf:(prod(real, real) → real). λp:prod(real, real). " +
				"    |fst(p)| * (cos(arctan(snd(p))) * cos(arctan(snd(p)))) * f(«slopeArgument»(p))"},
			{Name: "signedPolarWeight", Text: "λf:(prod(real, real) → real). λp:prod(real, real). " +
				"    |fst(p)| * f(«polarArgument»(p))"},
			{Name: "shearedKernel", Text: "λf:(prod(real, real) → real). «embedPositive»(«shearWeight»(f))"},
			{Name: "slopeKernel", Text: "λf:(prod(real, real) → real). " +
				"    «embedPositive»(«radialSlopeWeight»(f))"},
			{Name: "signedPolarKernel", Text: "λf:(prod(real, real) → real). " +
				"    «embedPositive»(«signedPolarWeight»(f))"},
			{Name: "openChartKernel", Text: "λf:(prod(real, real) → real). λp:prod(real, real). " +
				"    COND(snd(p) ∈ «arctanRange», «signedPolarKernel»(f, p), &0)"},
			{Name: "pairReal", Text: "λh:(prod(real, real) → real). " +
				"    real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», h)"},
			{Name: "pairExtended", Text: "λh:(prod(real, real) → extended_nonneg_real). " +
				"    extended_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», h)"},
			{Name: "pairMap", Text: "λh:(prod(real, real) → prod(real, real)). " +
				"    measurable_map(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
				"        «pairEvents», " +
				"        set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
				"        «pairEvents», " +
				"        h)"},
			{Name: "positiveRadii", Text: "{r:real | &0 < r}"},
			{Name: "negativeRadii", Text: "{r:real | r < &0}"},
			{Name: "reflectedRadius", Text: "λh:(real → extended_nonneg_real). λr:real. h(-r)"},
			{Name: "angularSlice", Text: "λk:(prod(real, real) → extended_nonneg_real). λr a:real. k((r, a))"},
			{Name: "halfChart", Text: "λk:(prod(real, real) → extended_nonneg_real). λp:prod(real, real). " +
				"    COND(snd(p) ∈ «arctanRange», k(p), &0)"},
			{Name: "fullChart", Text: "λk:(prod(real, real) → extended_nonneg_real). λp:prod(real, real). " +
				"    COND(&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧, k(p), &0)"},
		},
	}, buildPlanePolar),
})}

func buildPlanePolar(ctx *Script, headline string) *GoalStackNode {
	lineMeasure := BorelLebesgueMeasure.AsFact()
	lineFinite := BorelLebesgueSigmaFinite.AsFact()
	slope := polarSlopeLemmas(ctx)
	pairMeasure, pairSigma := polarPairMeasure(ctx, lineMeasure, lineFinite)
	pairSigmaFact := pairSigma.AsFact()
	lineCompose, lineAffineMap, lineConstant := polarLineFunctions(ctx)
	affine := polarAffineSubstitution(ctx, lineMeasure, lineCompose, lineAffineMap, lineConstant)
	unitAffine := polarUnitAffineIntegral(ctx, affine)
	tangent, angularBorel, tangentInverse, intervalPreimage := polarAngleChart(ctx, slope)
	slopeOn, angleOn, tangentMap, transport := polarTangentMeasure(
		ctx, slope, tangent, angularBorel, intervalPreimage)
	restriction := polarRestrictionIntegral(ctx, lineMeasure, lineConstant)
	slopeSubstitute := polarSlopeSubstitution(
		ctx,
		slope,
		angularBorel,
		tangentInverse,
		slopeOn,
		angleOn,
		tangentMap,
		transport,
		restriction,
		lineCompose)
	tonelli := polarTonelli(ctx, lineFinite)
	measurablePair := polarMeasurablePair(ctx)
	sliceMaps, sectionMaps := polarSliceMaps(ctx, measurablePair)
	projections, lift, pairing := polarMeasurableProductMaps(ctx, pairSigmaFact, measurablePair)
	trigonometric := polarTrigonometricMeasurability(ctx, slope)
	coordinates := polarCoordinateReadings(
		ctx, pairSigmaFact, projections, lift, pairing, trigonometric)
	weights := polarChartWeights(ctx, pairSigmaFact, projections, lift, trigonometric, coordinates)
	rectangle := polarRectangleMeasurable(ctx)
	kernelMeasurable, weightedPolarMeasurable := polarKernelMeasurability(
		ctx, pairSigmaFact, angularBorel, weights, rectangle)
	singletonBorel := ctx.Lemma("∀r:real. {r} ∈ borel_sets(real_topology)", func(
		a *Argument,
		r *Expr[Real],
	) {
		closed := a.Have(
			"a singleton is the closed degenerate interval",
			"{r} = ⟦r, r⟧",
			Simp(Fwd(set_basic.Extension), Fwd(real_topology.ClosedIntervalMembership)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				equality := b.Have(
					"two reversed nonstrict inequalities give equality",
					"x = r ⇔ r ≤ x ∧ x ≤ r",
					ByArith())
				b.Show(
					"read singleton membership",
					BySets(equality))
			}))
		a.Show(
			"every closed interval is Borel",
			By(Normalized, closed, borel_function.ClosedIntervalBorel.At(r, r)))
	})
	ignore := polarIgnoreOnePoint(ctx, lineMeasure, singletonBorel.AsFact())
	shear := polarShearSection(ctx, affine)
	radial := polarSlopeRadialSection(ctx, slope, affine)
	angular := polarSlopeAngleSection(ctx, slope, slopeSubstitute)
	chart := polarOpenChart(ctx, tonelli, sectionMaps, shear, radial, angular, ignore, kernelMeasurable)
	addition, partition := polarAdjacentCuts(ctx, lineMeasure)
	angleMerge := periodicHalfCircleMerge(ctx, ignore, unitAffine, addition, partition)
	rays := polarRadialRays(ctx)
	reflect := polarRadialReflection(ctx, lineMeasure, rays, ignore, unitAffine)
	merge := polarJoinAngles(ctx, sectionMaps, angleMerge)
	fold := polarFoldRadii(ctx, lineMeasure, rays, reflect, merge, tonelli, lineCompose, lineAffineMap)
	computation := polarWeightCommutation(ctx)
	positive := polarPositiveRadiusWeight(ctx, computation)
	symmetry := polarSignedRadiusSymmetry(ctx)
	nonnegative := polarNonnegative(
		ctx,
		pairSigmaFact,
		chart,
		kernelMeasurable,
		weightedPolarMeasurable,
		tonelli,
		fold,
		symmetry,
		positive)
	signed := polarSignedPair(ctx, pairSigmaFact, computation, weightedPolarMeasurable, nonnegative)
	borelIntegral := polarBorelIntegral(ctx, slope.borelInsideLebesgue.AsFact())
	sectionMeasurable := polarSectionMeasurable(ctx, pairSigmaFact, tonelli)
	radialSection := polarRadialSection(ctx, lineMeasure, borelIntegral, sliceMaps, coordinates)
	signedIteration := polarSignedIteration(
		ctx, lineFinite, signed, borelIntegral, sectionMeasurable, radialSection)
	planeTransfer := polarPlaneIntegralTransfer(ctx, pairMeasure.AsFact())
	return polarHeadline(ctx, headline, planeTransfer, signedIteration, polarVectorReading(ctx))
}

type polarSlopeFacts struct {
	weightNonnegative, weightMeasurable                                    *GoalStackNode
	borelInsideLebesgue, intervalMass                                      *GoalStackNode
	arctanOrder, sineSlope, positiveCosine, cosineWeight, arctanContinuous *GoalStackNode
	arctanMeasurable                                                       *GoalStackNode
}

func polarSlopeLemmas(ctx *Script) polarSlopeFacts {
	weightNonnegative := ctx.Lemma("∀x:real. &0 ≤ «slopeWeight»(x)",
		func(a *Argument, x *Expr[Real]) {
			a.Show(
				"the denominator is positive",
				ByArith())
		})

	weightContinuous := ctx.Lemma("∀S:set(real). real_continuous_on(S, «slopeWeight»)",
		func(a *Argument, S *Expr[Set[Real]]) {
			one := a.TermAs[Fun[Real, Real]]("λt:real. &1")
			identity := a.TermAs[Fun[Real, Real]]("λt:real. t")
			square := a.TermAs[Fun[Real, Real]]("λt:real. t ^ 2")
			denominator := a.TermAs[Fun[Real, Real]]("λt:real. &1 + t ^ 2")
			a.Show(
				"a positive polynomial denominator gives a continuous reciprocal",
				ByArith(
					real_pow.PowTwo,
					real_continuous.ContinuousOnId.At(S),
					real_continuous.ContinuousOnMul.At(identity, identity, S),
					real_continuous.ContinuousOnConst.At(a.TermAs[Real]("&1"), S),
					real_continuous.ContinuousOnAdd.At(one, square, S),
					real_continuous.ContinuousOnDiv.At(one, denominator, S)))
		})

	arctanDerivative := ctx.Lemma("∀x:real. real_derivative_at(arctan, x, «slopeWeight»(x))",
		func(a *Argument, x *Expr[Real]) {
			a.Show(
				"the derivative of arctangent is the slope density",
				ByArith(real_inverse_trigonometry.ArctanDerivative))
		})
	arctanContinuous := ctx.Lemma("∀S:set(real). real_continuous_on(S, real_arctan)",
		func(a *Argument, S *Expr[Set[Real]]) {
			a.Show(
				"arctangent is differentiable everywhere",
				By(
					arctanDerivative,
					real_derivative.DerivativeContinuousOn.At(
						a.TermAs[Fun[Real, Real]]("real_arctan"), a.TermAs[Fun[Real, Real]]("«slopeWeight»"), S)))
		})
	arctanMeasurable := ctx.Lemma(
		"measurable_map(𝕌, borel_sets(real_topology), 𝕌, borel_sets(real_topology), real_arctan)",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			atan := a.TermAs[Fun[Real, Real]]("real_arctan")
			a.Show(
				"a continuous function of the line is Borel measurable",
				By(
					At(arctanContinuous, line),
					borel_function.ContinuousBorelMeasurable.At(atan),
					measurable_function.RealMeasurableDef.At(
						line, a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)"), atan)))
		})
	arctanIncreasing := ctx.Lemma(Statement{
		Binders:    "∀x y:real.",
		Hypotheses: []string{"x < y"},
		Conclusion: "arctan(x) < arctan(y)",
	}, func(a *Argument, x, y *Expr[Real], ordered Fact) {
		a.Show(
			"the derivative is strictly positive throughout the interval",
			ByArith(
				ordered,
				arctanDerivative,
				At(arctanContinuous, a.TermAs[Set[Real]]("⟦x, y⟧")),
				real_derivative.DerivativePositiveStrictlyIncreasing.At(
					a.TermAs[Fun[Real, Real]]("real_arctan"), a.TermAs[Fun[Real, Real]]("«slopeWeight»"), x, y, x, y)))
	})
	arctanReflectsOrder := ctx.Lemma(Statement{
		Binders:    "∀x y:real.",
		Hypotheses: []string{"arctan(x) < arctan(y)"},
		Conclusion: "x < y",
	}, func(a *Argument, x, y *Expr[Real], imagesOrdered Fact) {
		ax, ay := a.TermAs[Real]("arctan(x)"), a.TermAs[Real]("arctan(y)")
		a.Show(
			"equal or reversed inputs cannot have strictly increasing images",
			By(
				imagesOrdered,
				At(arctanIncreasing, y, x),
				real_order_ring.LessThanTrichotomy.At(x, y),
				real_order_ring.LessThanAsym.At(ax, ay),
				real_order_ring.LessThanIrrefl.At(ax)))
	})
	arctanOrder := ctx.Lemma("∀x y:real. "+
		"    (arctan(x) ≤ arctan(y) ⇔ x ≤ y) ∧ (arctan(x) < arctan(y) ⇔ x < y)",
		func(a *Argument, x, y *Expr[Real]) {
			ax, ay := a.TermAs[Real]("arctan(x)"), a.TermAs[Real]("arctan(y)")
			a.Show(
				"arctangent preserves and reflects the order",
				SplitConj(
					Case(
						"compare the reverse strict inequalities",
						By(
							Normalized,
							At(arctanIncreasing, y, x),
							At(arctanReflectsOrder, y, x),
							real_order_ring.NotLessThan.At(y, x),
							real_order_ring.NotLessThan.At(ay, ax))),
					Case(
						"compare the strict inequalities",
						By(Normalized, At(arctanIncreasing, x, y), At(arctanReflectsOrder, x, y)))))
		})

	borelInsideLebesgue := ctx.Lemma("borel_sets(real_topology) ⊆ «lebesgueSets»", func(a *Argument) {
		a.Show(
			"Borel events are Lebesgue measurable",
			BySets(lebesgue_measure.MeasurableBorel))
	})
	weightMeasurable := ctx.Lemma("extended_measurable(𝕌, "+
		"    borel_sets(real_topology), "+
		"    «slopeDensity»)", func(a *Argument) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		weight := a.TermAs[Fun[Real, Real]]("«slopeWeight»")
		a.Show(
			"embedding the continuous slope weight gives a measurable density",
			By(
				borel_function.LineBorelSigmaAlgebra,
				At(weightContinuous, line),
				borel_function.ContinuousBorelMeasurable.At(weight),
				measurable_function.ExtendedMeasurableOfReal.At(line, borel, weight)))
	})
	cutEmbedding := ctx.Lemma("∀E:set(real). ∀f:(real → real). "+
		"    (λt:real. extended_of_real(COND(t ∈ E, f(t), &0))) = "+
		"    λt:real. COND(t ∈ E, extended_of_real(f(t)), &0)",
		func(a *Argument, E *Expr[Set[Real]], f *Arrow[Real, Real]) {
			a.Show(
				"embedding commutes with cutting to an event",
				By(extended_nonneg_real.OfRealNeg.At(a.TermAs[Real]("&0"))))
		})
	windowIntegral := ctx.Lemma(Statement{
		Binders:    "∀l u:real.",
		Hypotheses: []string{"l ≤ u"},
		Conclusion: "real_integral(«slopeWeight», l, u) = arctan(u) - arctan(l)",
	}, func(a *Argument, l, u *Expr[Real], ordered Fact) {
		interval := a.TermAs[Set[Real]]("⟦l, u⟧")
		weight := a.TermAs[Fun[Real, Real]]("«slopeWeight»")
		angle := a.TermAs[Fun[Real, Real]]("real_arctan")
		primitive := a.Have(
			"the integral of the derivative is the difference of the arctangents",
			"real_has_integral(«slopeWeight», l, u, arctan(u) - arctan(l))",
			ByArith(
				ordered,
				At(weightContinuous, interval),
				arctanDerivative,
				real_derivative.DerivativeContinuousOn.At(angle, weight, interval),
				real_integral.NewtonLeibnizContinuous.At(angle, weight, l, u)))
		a.Show(
			"evaluate the Riemann integral",
			By(primitive, real_integral.HasIntegralValue))
	})
	intervalMass := ctx.Lemma(Statement{
		Binders:    "∀l u:real.",
		Hypotheses: []string{"l ≤ u"},
		Conclusion: "«slopeMass»(⟦l, u⟧) = extended_of_real(arctan(u) - arctan(l))",
	}, func(a *Argument, l, u *Expr[Real], ordered Fact) {
		window := a.TermAs[Set[Real]]("⟦l, u⟧")
		weight := a.TermAs[Fun[Real, Real]]("«slopeWeight»")
		cutMeasurable := a.Have(
			"the density cut to the closed interval is Borel measurable",
			"extended_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    λt:real. COND(t ∈ ⟦l, u⟧, «slopeDensity»(t), &0))",
			By(
				borel_function.LineBorelSigmaAlgebra,
				borel_function.ClosedIntervalBorel.At(l, u),
				weightMeasurable,
				measurable_function.ExtendedMeasurableOnEvent))
		borelIntegral := a.Have(
			"the Borel integral of this cut is its Lebesgue integral",
			"nonneg_integral(𝕌, "+
				"    borel_sets(real_topology), "+
				"    lebesgue_outer_measure, "+
				"    λt:real. COND(t ∈ ⟦l, u⟧, «slopeDensity»(t), &0)) = "+
				"nonneg_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λt:real. COND(t ∈ ⟦l, u⟧, «slopeDensity»(t), &0))",
			By(
				cutMeasurable,
				lebesgue_measure.LebesgueMeasureOn,
				borel_function.LineBorelSigmaAlgebra,
				borelInsideLebesgue,
				nonneg_integral.SubSigmaIntegral))
		windowValue := a.Have(
			"integrating the continuous density over the closed interval gives the Riemann integral",
			"nonneg_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λt:real. extended_of_real(COND(t ∈ ⟦l, u⟧, «slopeWeight»(t), &0))) = "+
				"extended_of_real(real_integral(«slopeWeight», l, u))",
			By(
				ordered,
				At(weightContinuous, window),
				weightNonnegative,
				lebesgue_riemann.LebesgueNonnegIntegralOnInterval.At(weight, l, u)))
		cutValue := a.Have(
			"moving the embedding through the cut preserves the integral",
			"nonneg_integral(𝕌, "+
				"    «lebesgueSets», "+
				"    lebesgue_outer_measure, "+
				"    λt:real. COND(t ∈ ⟦l, u⟧, «slopeDensity»(t), &0)) = "+
				"extended_of_real(real_integral(«slopeWeight», l, u))",
			By(windowValue, At(cutEmbedding, window, weight)))
		a.Show(
			"the slope measure of the interval is the corresponding angular length",
			Simp(Fwd(density_measure.DensityMeasureDef)),
			By(borelIntegral, cutValue, ordered, At(windowIntegral, l, u)))
	})

	positiveCosine := ctx.Lemma("∀u:real. &0 < cos(arctan(u))",
		func(a *Argument, u *Expr[Real]) {
			a.Show(
				"the arctangent lies strictly in its half-circle",
				ByArith(real_inverse_trigonometry.ArctanBounds.At(u), real_trigonometry.CosPositiveHalfPi))
		})
	sineSlope := ctx.Lemma("∀u:real. sin(arctan(u)) = u * cos(arctan(u))",
		func(a *Argument, u *Expr[Real]) {
			a.Show(
				"multiply the tangent equation by the positive cosine",
				ByArith(
					At(positiveCosine, u),
					real_inverse_trigonometry.TanArctan.At(u),
					real_inverse_trigonometry.RealTanDef.At(a.TermAs[Real]("arctan(u)"))))
		})
	cosineWeight := ctx.Lemma("∀u:real. cos(arctan(u)) * cos(arctan(u)) = «slopeWeight»(u)",
		func(a *Argument, u *Expr[Real]) {
			unit := a.Have(
				"the sine-square term is the square of slope times cosine",
				"(u * cos(arctan(u))) ^ 2 + cos(arctan(u)) ^ 2 = &1",
				By(
					Normalized,
					At(sineSlope, u),
					real_trigonometry.SinSquareAddCosSquare.At(a.TermAs[Real]("arctan(u)"))))
			product := a.Have(
				"factor the common square of the cosine",
				"(cos(arctan(u)) * cos(arctan(u))) * (&1 + u ^ 2) = &1",
				ByArith(unit))
			positive := a.Have(
				"the slope denominator is positive",
				"&0 < &1 + u ^ 2",
				ByArith())
			a.Show(
				"divide by the slope denominator",
				By(product, positive, real_order_field.EqDivMulLeft))
		})
	return polarSlopeFacts{
		weightNonnegative,
		weightMeasurable,
		borelInsideLebesgue,
		intervalMass,
		arctanOrder,
		sineSlope,
		positiveCosine,
		cosineWeight,
		arctanContinuous,
		arctanMeasurable,
	}
}

func polarAngleChart(
	ctx *Script,
	slope polarSlopeFacts,
) (tangentMeasurable, angularBorel, tangentInverse, intervalPreimage *GoalStackNode) {
	angularBorel = ctx.Lemma("«arctanRange» ∈ borel_sets(real_topology)", func(a *Argument) {
		a.Show(
			"the angular interval is open",
			BySets(real_topology.OpenIntervalOpen, borel_space.BorelSigmaAlgebra))
	})
	tangentInverse = ctx.Lemma(Statement{
		Binders:    "∀a:real.",
		Hypotheses: []string{"a ∈ «arctanRange»"},
		Conclusion: "arctan(tan(a)) = a",
	}, func(arg *Argument, a *Expr[Real], inRange Fact) {
		arg.Show(
			"arctangent inverts tangent within the angular interval",
			By(inRange, real_topology.OpenIntervalMembership, real_inverse_trigonometry.ArctanTan))
	})
	tangentOrder := ctx.Lemma(Statement{
		Binders:    "∀a b:real.",
		Hypotheses: []string{"a ∈ «arctanRange»"},
		Conclusion: "(tan(a) ≤ b ⇔ a ≤ arctan(b)) ∧ " +
			"(b ≤ tan(a) ⇔ arctan(b) ≤ a) ∧ " +
			"(b < tan(a) ⇔ arctan(b) < a)",
	}, func(arg *Argument, a, b *Expr[Real], inRange Fact) {
		t := arg.TermAs[Real]("tan(a)")
		arg.Show(
			"compare the arctangents on both sides",
			By(
				Normalized,
				inRange,
				At(tangentInverse, a),
				At(slope.arctanOrder, t, b),
				At(slope.arctanOrder, b, t)))
	})
	intervalInside := ctx.Lemma(Statement{
		Binders:    "∀l u t:real.",
		Hypotheses: []string{"t ∈ ⟦arctan(l), arctan(u)⟧"},
		Conclusion: "t ∈ «arctanRange»",
	}, func(a *Argument, l, u, t *Expr[Real], between Fact) {
		a.Show(
			"both angular endpoints lie strictly within the range",
			ByArith(
				between,
				real_topology.ClosedIntervalMembership.At(
					t, a.TermAs[Real]("arctan(l)"), a.TermAs[Real]("arctan(u)")),
				real_topology.OpenIntervalMembership,
				real_inverse_trigonometry.ArctanBounds.At(l),
				real_inverse_trigonometry.ArctanBounds.At(u)))
	})
	intervalPreimage = ctx.Lemma("∀l u:real. "+
		"    preimage_on(𝕌, «cutTangent», ⟦l, u⟧) ∩ «arctanRange» = ⟦arctan(l), arctan(u)⟧",
		func(a *Argument, l, u *Expr[Real]) {
			a.Show(
				"take the tangent preimage within the angular interval",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Iff()
					b.Forward(
						"the slope bounds give the angular bounds",
						func(c *Argument, inPreimage Fact) {
							c.Show(
								"apply the two tangent comparisons",
								BySets(inPreimage, At(tangentOrder, t, l), At(tangentOrder, t, u)))
						})
					b.Backward(
						"the angular bounds give the slope bounds",
						func(c *Argument, inInterval Fact) {
							inRange := c.Have(
								"the angle lies in the chart",
								"t ∈ «arctanRange»",
								By(inInterval, At(intervalInside, l, u, t)))
							c.Show(
								"apply the two tangent comparisons",
								BySets(inInterval, inRange, At(tangentOrder, t, l), At(tangentOrder, t, u)))
						})
				}))
		})
	rayPreimage := ctx.Lemma("∀b:real. "+
		"    {a:real | a ∈ 𝕌 ∧ b < «cutTangent»(a)} = "+
		"    («arctanRange» ∩ {a:real | arctan(b) < a}) ∪ {a:real | a ∉ «arctanRange» ∧ b < &0}",
		func(arg *Argument, b *Expr[Real]) {
			arg.Show(
				"inside the chart use the order inverse, and outside it use the zero extension",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(c *Argument) {
					x := c.FixAs[Real]("x")
					c.Show(
						"read membership at the angle",
						BySets(At(tangentOrder, x, b)))
				}))
		})
	tangentMeasurable = ctx.Lemma("real_measurable(𝕌, borel_sets(real_topology), «cutTangent»)",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			rays := a.Have(
				"each upper level set is Borel",
				"∀b:real. {a:real | a ∈ 𝕌 ∧ b < «cutTangent»(a)} ∈ borel_sets(real_topology)",
				Derive(func(b *Argument) {
					bound := b.FixAs[Real]("b")
					inChart := b.Have(
						"within the chart the level set is a Borel intersection",
						"«arctanRange» ∩ {a:real | arctan(b) < a} ∈ borel_sets(real_topology)",
						By(
							angularBorel,
							borel_function.RaysBorel.At(b.TermAs[Real]("arctan(b)")),
							borel_function.LineBorelSigmaAlgebra,
							sigma_algebra.SigmaFiniteOperations.At(line, borel)))
					outside := b.Have(
						"the portion outside the chart is Borel",
						"{a:real | a ∉ «arctanRange» ∧ b < &0} ∈ borel_sets(real_topology)",
						Derive(func(c *Argument) {
							c.Cases(c.Term("b < &0"))
							c.When(
								"the zero extension exceeds the threshold",
								func(d *Argument, negative Fact) {
									complement := d.Have(
										"the portion is the complement of the chart",
										"{a:real | a ∉ «arctanRange» ∧ b < &0} = 𝕌 ∖ «arctanRange»",
										BySets(negative))
									d.Show(
										"the Borel sets contain the chart complement",
										By(
											complement,
											angularBorel,
											borel_function.LineBorelSigmaAlgebra,
											sigma_algebra.SigmaAlgebraOnDef.At(line, borel)))
								})
							c.Otherwise(
								"zero does not exceed the threshold",
								func(d *Argument, nonnegative Fact) {
									d.Show(
										"the portion is empty",
										BySets(
											nonnegative,
											borel_function.LineBorelSigmaAlgebra,
											sigma_algebra.SigmaFiniteOperations.At(line, borel)))
								})
						}))
					b.Show(
						"unite the portions",
						By(
							outside,
							inChart,
							At(rayPreimage, bound),
							borel_function.LineBorelSigmaAlgebra,
							sigma_algebra.SigmaFiniteOperations.At(line, borel)))
				}))
			a.Show(
				"the upper rays test real measurability",
				By(rays, borel_function.LineBorelSigmaAlgebra, measurable_function.RealMeasurableIffRay))
		})
	return
}

// polarLineIntervals supplies the generating intervals and their exhaustion
// of the Borel line.
func polarLineIntervals(ctx *Script) (intervalPi, generate, windowIncreasing, windowCover *GoalStackNode) {
	intervalsInside := ctx.Lemma("«lineIntervals» ⊆ {E:set(real) | E ⊆ 𝕌}", func(a *Argument) {
		a.Show(
			"every interval lies on the line",
			BySets())
	})
	meet := ctx.Lemma("∀a b c d:real. ⟦a, b⟧ ∩ ⟦c, d⟧ = ⟦max(a, c), min(b, d)⟧",
		func(arg *Argument, a, b, c, d *Expr[Real]) {
			arg.Show(
				"the intersection takes the larger lower bound and smaller upper bound",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					bounds := b.Have(
						"the two pairs of bounds combine by maximum and minimum",
						"(a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d) ⇔ max(a, c) ≤ x ∧ x ≤ min(b, d)",
						ByArith())
					b.Show(
						"read membership of each interval",
						BySets(bounds))
				}))
		})
	intervalPi = ctx.Lemma("pi_system_on(𝕌, «lineIntervals»)", func(a *Argument) {
		a.Show(
			"closed intervals form a pi-system",
			Simp(Fwd(sigma_algebra.PiSystemDef)),
			SplitConj(
				Case(
					"the intervals lie on the line",
					Cite(intervalsInside)),
				Case(
					"intersections are intervals",
					Derive(func(b *Argument) {
						b.FixAs[Set[Real]]("s")
						b.FixAs[Set[Real]]("t")
						intervals := b.Assume()
						l, u, v, w, endpoints := b.Obtain4As[Real, Real, Real, Real](
							"choose the endpoints of the two intervals",
							"∃l u v w:real. s = ⟦l, u⟧ ∧ t = ⟦v, w⟧",
							BySets(intervals))
						intersection := b.Have(
							"the larger lower bound and smaller upper bound describe the intersection",
							"∃a b:real. s ∩ t = ⟦a, b⟧",
							Witness(b.TermAs[Real]("max(l, v)")),
							Witness(b.TermAs[Real]("min(u, w)")),
							By(Normalized, endpoints, At(meet, l, u, v, w)))
						b.Show(
							"the intersection belongs to the generating family",
							BySets(intersection))
					}))))
	})
	windowIncreasing = ctx.Lemma("∀n:num. «lineWindows»(n) ⊆ «lineWindows»(n + 1)", func(
		a *Argument,
		n *Expr[Nat],
	) {
		a.Show(
			"the centered windows increase with their radius",
			Simp(Fwd(set_basic.SubsetDef), Fwd(real_topology.ClosedIntervalMembership)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				inside := b.Assume()
				b.Show(
					"each bound widens by one",
					ByArith(inside))
			}))
	})
	windowCover = ctx.Lemma("⋃image(«lineWindows», 𝕌) = 𝕌", func(a *Argument) {
		a.Show(
			"every real fits between two opposite natural bounds",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				b.Iff()
				b.Forward(
					"each window lies on the line",
					func(c *Argument, inUnion Fact) {
						c.Show(
							"every window point is real",
							BySets())
					})
				b.Backward(
					"the centered windows cover the line",
					func(c *Argument, inLine Fact) {
						c.Show(
							"take a natural radius bounding the point",
							BySets(real_archimedean.ExistsNumBounds.At(x)))
					})
			}))
	})
	intervalsBorel := ctx.Lemma("«lineIntervals» ⊆ borel_sets(real_topology)", func(a *Argument) {
		a.Show(
			"every interval in the family is Borel",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Set[Real]]("E")
				inFamily := b.Assume()
				l, u, endpoints := b.Obtain2As[Real, Real](
					"read the interval endpoints",
					"∃l u:real. E = ⟦l, u⟧",
					By(inFamily, set_basic.ComprehensionSpecDef))
				b.Show(
					"the interval is Borel",
					By(Normalized, endpoints, borel_function.ClosedIntervalBorel.At(l, u)))
			}))
	})
	lowerRay := ctx.Lemma("∀b:real. {x:real | x ≤ b} = ⋃image(λn:num. ⟦-&n, b⟧, 𝕌)",
		func(arg *Argument, b *Expr[Real]) {
			arg.Show(
				"a lower ray is the union of the intervals with increasing left extent",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					b.Show(
						"put a natural lower bound below the given point",
						BySets(real_archimedean.ExistsNumBounds.At(x)))
				}))
		})
	generate = ctx.Lemma("borel_sets(real_topology) = "+
		"generated_sigma(𝕌, «lineIntervals»)", func(a *Argument) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		intervals := a.TermAs[Set[Set[Real]]]("«lineIntervals»")
		generated := a.TermAs[Set[Set[Real]]]("generated_sigma(𝕌, «lineIntervals»)")
		generation := a.Conjuncts(
			GroupPremises(intervalsInside, sigma_algebra.GeneratedSigmaAlgebra.At(line, intervals)),
			"the generated sets form a sigma algebra",
			"the generated sigma algebra contains the intervals")
		closed := a.Conjuncts(
			a.Unfolded(generation[0], sigma_algebra.SigmaAlgebraOnDef),
			"the generated sets lie on the line",
			"the line is generated",
			"complements are generated",
			"countable unions are generated")
		intervalsGenerated := a.Simplified(generation[1], Fwd(set_basic.SubsetDef))
		rays := a.Have(
			"the generated sigma algebra contains all upper rays",
			"∀b:real. {x:real | x ∈ 𝕌 ∧ b < x} ∈ generated_sigma(𝕌, «lineIntervals»)",
			Derive(func(b *Argument) {
				bound := b.FixAs[Real]("b")
				windows := b.Have(
					"each interval making up the lower ray belongs to the generated sigma algebra",
					"∀n:num. ⟦-&n, b⟧ ∈ generated_sigma(𝕌, «lineIntervals»)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("n")
						inIntervals := c.Have(
							"the truncated ray is a closed interval",
							"⟦-&n, b⟧ ∈ «lineIntervals»",
							BySets())
						c.Show(
							"the generated family contains every generator",
							By(inIntervals, intervalsGenerated))
					}))
				lower := b.Have(
					"the lower ray is generated as a countable union",
					"{x:real | x ≤ b} ∈ generated_sigma(𝕌, «lineIntervals»)",
					By(windows, closed[3].At(b.TermAs[Fun[Nat, Set[Real]]]("λn:num. ⟦-&n, b⟧")), At(lowerRay, bound)))
				complement := b.Have(
					"the upper ray complements the lower ray",
					"{x:real | x ∈ 𝕌 ∧ b < x} = 𝕌 ∖ {x:real | x ≤ b}",
					BySets(real_order_ring.NotLessThan))
				b.Show(
					"the generated sigma algebra contains the complement",
					By(complement, lower, closed[2].At(b.TermAs[Set[Real]]("{x:real | x ≤ b}"))))
			}))
		identity := a.TermAs[Fun[Real, Real]]("λx:real. x")
		identityMeasurable := a.Have(
			"the identity is measurable from the generated sigma algebra to the Borel line",
			"measurable_map(𝕌, generated_sigma(𝕌, «lineIntervals»), 𝕌, borel_sets(real_topology), λx:real. x)",
			By(
				generation[0],
				rays,
				measurable_function.RealMeasurableIffRay.At(line, generated, identity),
				measurable_function.RealMeasurableDef.At(line, generated, identity)))
		containsBorel := a.Have(
			"preimages under the identity show that the generated sigma algebra contains the Borel sets",
			"borel_sets(real_topology) ⊆ generated_sigma(𝕌, «lineIntervals»)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Set[Real]]("E")
				inBorel := b.Assume()
				preimage := b.Have(
					"the identity fixes the set",
					"preimage_on(𝕌, λx:real. x, E) = E",
					BySets())
				b.Show(
					"the identical preimage is generated",
					By(
						preimage,
						inBorel,
						identityMeasurable,
						measurable_space.MeasurableMapDef.At(
							line, generated, line, borel, identity)))
			}))
		insideBorel := a.Have(
			"all generated sets are Borel",
			"generated_sigma(𝕌, «lineIntervals») ⊆ borel_sets(real_topology)",
			By(
				borel_function.LineBorelSigmaAlgebra,
				intervalsBorel,
				sigma_algebra.GeneratedSigmaLeast.At(line, intervals, borel)))
		a.Show(
			"the two sigma algebras coincide",
			By(containsBorel, insideBorel, set_order.SubsetAntisym.At(borel, generated)))
	})
	return
}

func polarTangentMeasure(
	ctx *Script,
	slope polarSlopeFacts,
	tangentMeasurable, angularBorel, intervalPreimage *GoalStackNode,
) (slopeOn, angleOn, tangentMap, eventTransport *GoalStackNode) {
	intervalPi, generate, windowIncreasing, windowCover := polarLineIntervals(ctx)
	slopeOn = ctx.Lemma("measure_on(𝕌, borel_sets(real_topology), «slopeMass»)", func(a *Argument) {
		a.Show(
			"the slope density defines a measure",
			By(BorelLebesgueMeasure, slope.weightMeasurable, density_measure.DensityMeasure))
	})
	angleOn = ctx.Lemma("measure_on(𝕌, "+
		"    borel_sets(real_topology), "+
		"    «cutAngularMass»)", func(a *Argument) {
		a.Show(
			"restrict Lebesgue measure to the angular interval",
			By(BorelLebesgueMeasure, angularBorel, measure_space.RestrictMeasureOnCarrier))
	})
	tangentMap = ctx.Lemma("measurable_map(𝕌, "+
		"    borel_sets(real_topology), "+
		"    𝕌, "+
		"    borel_sets(real_topology), "+
		"    «cutTangent»)", func(a *Argument) {
		a.Show(
			"the cut tangent is a Borel map",
			By(tangentMeasurable, measurable_function.RealMeasurableDef))
	})
	pushedOn := ctx.Lemma("measure_on(𝕌, borel_sets(real_topology), «slopePush»)", func(a *Argument) {
		a.Show(
			"push the angular measure forward along the tangent",
			By(angleOn, tangentMap, borel_function.LineBorelSigmaAlgebra, measure_space.PushforwardMeasure))
	})
	windowsFinite := ctx.Lemma("∀n:num. "+
		"    «lineWindows»(n) ∈ «lineIntervals» ∧ "+
		"    «slopeMass»(«lineWindows»(n)) ≠ extended_infinity", func(a *Argument, n *Expr[Nat]) {
		a.Show(
			"each centered window is an interval of finite slope mass",
			SplitConj(
				Case(
					"the window is an interval",
					BySets()),
				Case(
					"its slope mass is a finite angular length",
					Derive(func(b *Argument) {
						ordered := b.Have(
							"the centered endpoints are ordered",
							"-&n ≤ &n",
							ByArith())
						b.Show(
							"the embedded angular length is finite",
							By(
								ordered,
								At(slope.intervalMass, b.TermAs[Real]("-&n"), b.TermAs[Real]("&n")),
								extended_nonneg_real.OfRealNotInfinity))
					}))))
	})
	agreeIntervals := ctx.Lemma("∀l u:real. «slopeMass»(⟦l, u⟧) = «slopePush»(⟦l, u⟧)",
		func(a *Argument, l, u *Expr[Real]) {
			a.Cases(a.Term("l ≤ u"))
			a.When(
				"the endpoints are ordered",
				func(b *Argument, ordered Fact) {
					angularOrder := b.Have(
						"the angular endpoints retain their order",
						"arctan(l) ≤ arctan(u)",
						By(ordered, At(slope.arctanOrder, l, u)))
					b.Show(
						"the tangent preimage has the same angular length as the slope mass",
						Simp(Fwd(measure_space.PushforwardMeasureDef), Fwd(measure_space.RestrictMeasureDef)),
						By(
							ordered,
							angularOrder,
							At(intervalPreimage, l, u),
							At(slope.intervalMass, l, u),
							lebesgue_measure.OuterMeasureClosedInterval.At(
								b.TermAs[Real]("arctan(l)"), b.TermAs[Real]("arctan(u)"))))
				})
			a.Otherwise(
				"the endpoints are reversed",
				func(b *Argument, reversed Fact) {
					empty := b.Have(
						"the closed interval is empty",
						"⟦l, u⟧ = ∅",
						Simp(Fwd(set_basic.Extension), Fwd(real_topology.ClosedIntervalMembership)),
						Derive(func(c *Argument) {
							c.FixAs[Real]("x")
							impossible := c.Have(
								"no point satisfies both bounds",
								"¬(l ≤ x ∧ x ≤ u)",
								ByArith(reversed))
							c.Show(
								"both memberships fail",
								BySets(impossible))
						}))
					line := b.TermAs[Set[Real]]("𝕌")
					borel := b.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
					b.Show(
						"the two measures give the empty set mass zero",
						By(
							empty,
							slopeOn,
							pushedOn,
							measure_space.MeasureOn.At(
								line, borel, b.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«slopeMass»")),
							measure_space.MeasureOn.At(
								line, borel, b.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«slopePush»"))))
				})
		})
	onGenerators := ctx.Lemma(Statement{
		Binders:    "∀E:set(real).",
		Hypotheses: []string{"E ∈ «lineIntervals»"},
		Conclusion: "«slopeMass»(E) = «slopePush»(E)",
	}, func(a *Argument, E *Expr[Set[Real]], inFamily Fact) {
		l, u, interval := a.Obtain2As[Real, Real](
			"name the interval endpoints",
			"∃l u:real. E = ⟦l, u⟧",
			By(inFamily, set_basic.ComprehensionSpecDef))
		a.Show(
			"the measures agree on this interval",
			By(interval, At(agreeIntervals, l, u)))
	})
	eventTransport = ctx.Lemma(Statement{
		Binders:    "∀E:set(real).",
		Hypotheses: []string{"E ∈ borel_sets(real_topology)"},
		Conclusion: "«slopeMass»(E) = «slopePush»(E)",
	}, func(a *Argument, E *Expr[Set[Real]], inBorel Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		intervals := a.TermAs[Set[Set[Real]]]("«lineIntervals»")
		windows := a.TermAs[Fun[Nat, Set[Real]]]("«lineWindows»")
		μ := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«slopeMass»")
		ν := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«slopePush»")
		a.Show(
			"two σ-finite measures agreeing on a generating π-system of intervals agree on the Borel event",
			By(
				slopeOn,
				pushedOn,
				intervalPi,
				generate,
				onGenerators,
				windowsFinite,
				windowIncreasing,
				windowCover,
				inBorel,
				measure_space.MeasureDeterminedByPiExhaustion.At(line, intervals, borel, μ, ν, windows, E)))
	})
	return
}

func periodicHalfCircleMerge(
	ctx *Script,
	ignoreOnePoint, unitAffineIntegral, disjointCutAddition, halfOpenPartition *GoalStackNode,
) *GoalStackNode {

	openLeftEndpoint := ctx.Lemma(Statement{
		Binders:    "∀l u:real. ∀h:(real → extended_nonneg_real).",
		Conclusion: "«cutIntegral»(⟬l, u⟭, h) = «cutIntegral»(⟦l, u⟭, h)",
	}, func(a *Argument, l, u *Expr[Real], h *Arrow[Real, ExtendedNonnegReal]) {
		agreement := a.Have(
			"opening the lower endpoint changes membership only there",
			"∀x:real. x ≠ l ⇒ (x ∈ ⟬l, u⟭ ⇔ x ∈ ⟦l, u⟭)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				away := b.Assume()
				b.Show(
					"the two lower inequalities agree away from equality",
					ByArith(
						Normalized,
						away,
						real_topology.OpenIntervalMembership.At(x, l, u),
						real_topology.ClosedOpenIntervalMembership.At(x, l, u)))
			}))
		values := a.Have(
			"the cut integrands agree away from the left endpoint",
			"∀x:real. x ≠ l ⇒ «cutNonnegative»(⟬l, u⟭, h, x) = «cutNonnegative»(⟦l, u⟭, h, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				away := b.Assume()
				b.Show(
					"membership keeps the same integrand value",
					By(Normalized, away, At(agreement, x)))
			}))
		a.Show(
			"the left endpoint has zero mass",
			By(
				values,
				At(ignoreOnePoint, l,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(⟬l, u⟭, h)"),
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(⟦l, u⟭, h)"))))
	})

	closeRightEndpoint := ctx.Lemma(Statement{
		Binders:    "∀l u:real. ∀h:(real → extended_nonneg_real).",
		Conclusion: "«cutIntegral»(⟦l, u⟭, h) = «cutIntegral»(⟦l, u⟧, h)",
	}, func(a *Argument, l, u *Expr[Real], h *Arrow[Real, ExtendedNonnegReal]) {
		agreement := a.Have(
			"closing the upper endpoint changes membership only there",
			"∀x:real. x ≠ u ⇒ (x ∈ ⟦l, u⟭ ⇔ x ∈ ⟦l, u⟧)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				away := b.Assume()
				b.Show(
					"the two upper inequalities agree away from equality",
					ByArith(
						Normalized,
						away,
						real_topology.ClosedOpenIntervalMembership.At(x, l, u),
						real_topology.ClosedIntervalMembership.At(x, l, u)))
			}))
		values := a.Have(
			"the cut integrands agree away from the right endpoint",
			"∀x:real. x ≠ u ⇒ «cutNonnegative»(⟦l, u⟭, h, x) = «cutNonnegative»(⟦l, u⟧, h, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				away := b.Assume()
				b.Show(
					"membership keeps the same integrand value",
					By(Normalized, away, At(agreement, x)))
			}))
		a.Show(
			"the right endpoint has zero mass",
			By(
				values,
				At(ignoreOnePoint, u,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(⟦l, u⟭, h)"),
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(⟦l, u⟧, h)"))))
	})

	adjacentCuts := ctx.Lemma(Statement{
		Binders: "∀l m u:real. ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"l ≤ m ∧ m ≤ u ∧ extended_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "«cutIntegral»(⟦l, m⟭, h) + «cutIntegral»(⟦m, u⟭, h) = «cutIntegral»(⟦l, u⟭, h)",
	}, func(
		a *Argument,
		l, m, u *Expr[Real],
		h *Arrow[Real, ExtendedNonnegReal],
		assumptions Fact,
	) {
		left := a.TermAs[Set[Real]]("⟦l, m⟭")
		right := a.TermAs[Set[Real]]("⟦m, u⟭")
		partition := a.Have(
			"the two adjacent cuts partition the whole interval",
			"⟦l, m⟭ ∪ ⟦m, u⟭ = ⟦l, u⟭ ∧ disjoint(⟦l, m⟭, ⟦m, u⟭)",
			By(assumptions, At(halfOpenPartition, l, m, u)))
		addition := a.Have(
			"integrate over the disjoint Borel union",
			"«cutIntegral»(⟦l, m⟭ ∪ ⟦m, u⟭, h) = «cutIntegral»(⟦l, m⟭, h) + «cutIntegral»(⟦m, u⟭, h)",
			By(
				assumptions,
				partition,
				HalfOpenIntervalBorel.At(l, m),
				HalfOpenIntervalBorel.At(m, u),
				At(disjointCutAddition, left, right, h)))
		a.Show(
			"the adjacent integrals add to the integral over the whole interval",
			By(Normalized, partition, addition))
	})

	translateCut := ctx.Lemma(Statement{
		Binders:    "∀l u d:real. ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{"extended_measurable(𝕌, borel_sets(real_topology), h)"},
		Conclusion: "«cutIntegral»(⟦l + d, u + d⟭, h) = «cutIntegral»(⟦l, u⟭, λa:real. h(a + d))",
		Abbrev: Abbrev{
			{Name: "translate", Text: "λx:real. &1 * x + d"},
			{Name: "translatedCut", Text: "«cutNonnegative»(⟦l + d, u + d⟭, h)"},
		},
	}, func(
		a *Argument,
		l, u, d *Expr[Real],
		h *Arrow[Real, ExtendedNonnegReal],
		assumptions Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		events := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		left := a.TermAs[Real]("l + d")
		right := a.TermAs[Real]("u + d")
		interval := a.TermAs[Set[Real]]("⟦l + d, u + d⟭")
		cut := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«translatedCut»")
		translation := a.TermAs[Fun[Real, Real]]("«translate»")
		membership := a.Have(
			"translation matches the two half-open intervals",
			"∀x:real. x ∈ ⟦l, u⟭ ⇔ «translate»(x) ∈ ⟦l + d, u + d⟭",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				moved := b.TermAs[Real]("«translate»(x)")
				b.Show(
					"the endpoint inequalities translate with the variable",
					ByArith(
						Normalized,
						real_topology.ClosedOpenIntervalMembership.At(x, l, u),
						real_topology.ClosedOpenIntervalMembership.At(moved, left, right)))
			}))
		unit := a.Have(
			"the translation has unit slope",
			"|&1| = &1",
			ByArith(Normalized))
		measurable := a.Have(
			"cutting at the translated Borel interval preserves measurability",
			"extended_measurable(𝕌, borel_sets(real_topology), «translatedCut»)",
			By(
				assumptions,
				borel_function.LineBorelSigmaAlgebra,
				HalfOpenIntervalBorel.At(left, right),
				measurable_function.ExtendedMeasurableOnEvent.At(line, events, interval, h)))
		moved := a.Have(
			"change variables by the unit affine map",
			"«lineIntegral»(«translatedCut») = «lineIntegral»(λx:real. «translatedCut»(&1 * x + d))",
			By(unit, assumptions, measurable, At(unitAffineIntegral, a.TermAs[Real]("&1"), d, cut)))
		cuts := a.Have(
			"the translated cut is the cut of the translated integrand",
			"«translatedCut» ∘ «translate» = «cutNonnegative»(⟦l, u⟭, λx:real. h(x + d))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				x := b.FixAs[Real]("x")
				b.Do(Unfold(functions.ComposeApply))
				b.Show(
					"the conditional branches agree after translating",
					ByArith(Normalized, membership.At(x)))
			}))
		a.Show(
			"the two integral forms coincide",
			By(moved, cuts, functions.ComposeApply.At(cut, translation)))
	})

	return ctx.Lemma(Statement{
		Binders: "∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"extended_measurable(𝕌, borel_sets(real_topology), h)",
			"∀a:real. h(a + «period») = h(a)",
		},
		Conclusion: "«cutIntegral»(⟬-«halfPi», «halfPi»⟭, h) + " +
			"«cutIntegral»(⟬-«halfPi», «halfPi»⟭, «halfShift») = " +
			"«cutIntegral»(⟦&0, «period»⟧, h)",
		Abbrev: Abbrev{
			{Name: "halfPi", Text: "π / &2"},
			{Name: "end", Text: "«halfPi» + π"},
			{Name: "period", Text: "&2 * π"},
			{Name: "halfShift", Text: "λa:real. h(a + π)"},
			{Name: "periodShift", Text: "λa:real. h(a + «period»)"},
		},
	}, func(
		a *Argument,
		h *Arrow[Real, ExtendedNonnegReal],
		measurable, periodic Fact,
	) {
		left := a.TermAs[Real]("-«halfPi»")
		middle := a.TermAs[Real]("«halfPi»")
		right := a.TermAs[Real]("«end»")
		zero := a.TermAs[Real]("&0")
		pi := a.TermAs[Real]("π")
		period := a.TermAs[Real]("«period»")
		halfShift := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«halfShift»")

		bounds := a.Have(
			"the translated endpoints mark the two tilings of a period",
			"-«halfPi» ≤ &0 ∧ "+
				"&0 ≤ «halfPi» ∧ "+
				"«halfPi» ≤ «end» ∧ "+
				"«end» ≤ «period» ∧ "+
				"-«halfPi» ≤ «halfPi» ∧ "+
				"&0 ≤ «end» ∧ "+
				"-«halfPi» + π = «halfPi» ∧ "+
				"-«halfPi» + «period» = «end» ∧ "+
				"&0 + «period» = «period»",
			ByArith(Normalized, real_trigonometry.PiBounds))
		semicircles := a.Have(
			"the two half-circles tile a full period across zero",
			"«cutIntegral»(⟦-«halfPi», «halfPi»⟭, h) + «cutIntegral»(⟦«halfPi», «end»⟭, h) = "+
				"«cutIntegral»(⟦-«halfPi», «end»⟭, h)",
			ByArith(Normalized, bounds, measurable, At(adjacentCuts, left, middle, right, h)))
		splitAtZero := a.Have(
			"split this full period into its negative and nonnegative angles",
			"«cutIntegral»(⟦-«halfPi», &0⟭, h) + «cutIntegral»(⟦&0, «end»⟭, h) = "+
				"«cutIntegral»(⟦-«halfPi», «end»⟭, h)",
			ByArith(Normalized, bounds, measurable, At(adjacentCuts, left, zero, right, h)))
		splitAtEnd := a.Have(
			"split the period beginning at zero at the end of the nonnegative cut",
			"«cutIntegral»(⟦&0, «end»⟭, h) + «cutIntegral»(⟦«end», «period»⟭, h) = "+
				"«cutIntegral»(⟦&0, «period»⟭, h)",
			ByArith(Normalized, bounds, measurable, At(adjacentCuts, zero, right, period, h)))
		periodicCut := a.Have(
			"shifting the integrand by a full period preserves the negative cut",
			"«cutIntegral»(⟦-«halfPi», &0⟭, «periodShift») = «cutIntegral»(⟦-«halfPi», &0⟭, h)",
			By(periodic))
		shiftHalf := a.Have(
			"translate the second semicircle by pi",
			"«cutIntegral»(⟦-«halfPi» + π, «halfPi» + π⟭, h) = "+
				"«cutIntegral»(⟦-«halfPi», «halfPi»⟭, «halfShift»)",
			By(measurable, At(translateCut, left, middle, pi, h)))
		oppositeHalf := a.Have(
			"the translated cut is the second semicircle",
			"«cutIntegral»(⟦«halfPi», «end»⟭, h) = «cutIntegral»(⟦-«halfPi», «halfPi»⟭, «halfShift»)",
			By(bounds, shiftHalf))
		shiftPeriod := a.Have(
			"translate the negative cut by one full period",
			"«cutIntegral»(⟦-«halfPi» + «period», &0 + «period»⟭, h) = "+
				"«cutIntegral»(⟦-«halfPi», &0⟭, «periodShift»)",
			By(measurable, At(translateCut, left, zero, period, h)))
		wrap := a.Have(
			"the final cut of the period replaces the negative angles",
			"«cutIntegral»(⟦«end», «period»⟭, h) = «cutIntegral»(⟦-«halfPi», &0⟭, h)",
			By(bounds, periodicCut, shiftPeriod))
		wholePeriod := a.Have(
			"both full periods have the same integral",
			"«cutIntegral»(⟦-«halfPi», «end»⟭, h) = «cutIntegral»(⟦&0, «period»⟭, h)",
			By(
				splitAtZero,
				splitAtEnd,
				wrap,
				extended_nonneg_real.AddComm.At(
					a.TermAs[ExtendedNonnegReal]("«cutIntegral»(⟦-«halfPi», &0⟭, h)"),
					a.TermAs[ExtendedNonnegReal]("«cutIntegral»(⟦&0, «end»⟭, h)"))))
		a.Show(
			"adjoining the null endpoints gives the closed-period integral",
			By(
				oppositeHalf,
				semicircles,
				wholePeriod,
				At(openLeftEndpoint, left, middle, h),
				At(openLeftEndpoint, left, middle, halfShift),
				At(closeRightEndpoint, zero, period, h)))
	})
}

func polarIgnoreOnePoint(ctx *Script, lineMeasure, singletonBorel Fact) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀r:real. ∀f g:(real → extended_nonneg_real).",
		Hypotheses: []string{"∀x:real. x ≠ r ⇒ f(x) = g(x)"},
		Conclusion: "«lineIntegral»(f) = «lineIntegral»(g)",
		Abbrev: Abbrev{
			{Name: "disagreement", Text: "λf:(real → extended_nonneg_real). " +
				"λg:(real → extended_nonneg_real). " +
				"    {x:real | x ∈ 𝕌 ∧ ¬(f(x) = g(x))}"},
		},
	}, func(
		a *Argument,
		r *Expr[Real],
		f, g *Arrow[Real, ExtendedNonnegReal],
		agreement Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		events := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		onlyPoint := a.Have(
			"all disagreement is at the single point",
			"«disagreement»(f, g) ⊆ {r}",
			BySets(Normalized, agreement))
		null := a.Have(
			"the singleton is a measurable null cover of the disagreement",
			"measure_null(𝕌, borel_sets(real_topology), lebesgue_outer_measure, «disagreement»(f, g))",
			Simp(Fwd(measure_space.NullSetDef)),
			Expect(SplitConj(),
				Case(
					"the disagreement lies in the real line",
					BySets(Normalized)),
				Case(
					"the singleton is the required cover",
					Witness(a.Term("{r}")),
					By(At(singletonBorel, r), lebesgue_measure.OuterMeasureSingleton.At(r), onlyPoint))))
		ae := a.Have(
			"the functions agree almost everywhere",
			"measure_ae_eq(𝕌, borel_sets(real_topology), lebesgue_outer_measure, f, g)",
			By(
				null,
				measure_space.AEEqualDef.At(line, events, mass, f, g),
				measure_space.AlmostEverywhereDef.At(line, events, mass,
					a.TermAs[Set[Real]]("λx:real. f(x) = g(x)"))))
		a.Show(
			"the two integrals are equal",
			By(ae, lineMeasure, nonneg_integral.NonnegIntegralAE.At(line, events, mass, f, g)))
	})

}

func polarLineFunctions(ctx *Script) (compose, affineMap, constant *GoalStackNode) {
	compose = ctx.Lemma(Statement{
		Binders: "∀φ:(real → real). ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"measurable_map(𝕌, borel_sets(real_topology), 𝕌, borel_sets(real_topology), φ)",
			"extended_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "extended_measurable(𝕌, borel_sets(real_topology), λx:real. h(φ(x)))",
	}, func(
		a *Argument,
		φ *Arrow[Real, Real],
		h *Arrow[Real, ExtendedNonnegReal],
		mapping, measured Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		extended := a.TermAs[Set[ExtendedNonnegReal]]("𝕌")
		extendedBorel := a.TermAs[Set[Set[ExtendedNonnegReal]]]("extended_borel")
		composite := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λx:real. h(φ(x))")
		a.Show(
			"compose the two measurable maps and read the composite as an extended Borel function",
			By(
				mapping,
				measured,
				measurable_function.ExtendedMeasurableDef.At(line, borel, h),
				measurable_function.ExtendedMeasurableDef.At(line, borel, composite),
				measurable_space.MeasurableCompose.At(line, borel, line, borel, extended, extendedBorel, φ, h),
				functions.ComposeApply.At(h, φ)))
	})
	affineMap = ctx.Lemma("∀q p:real. "+
		"    measurable_map(𝕌, borel_sets(real_topology), 𝕌, borel_sets(real_topology), «affine»(q, p))",
		func(a *Argument, q, p *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			mapping := a.TermAs[Fun[Real, Real]]("«affine»(q, p)")
			continuous := a.Have(
				"an affine map is a sum of continuous functions",
				"real_continuous_on(𝕌, «affine»(q, p))",
				By(
					real_continuous.ContinuousOnId.At(line),
					real_continuous.ContinuousOnConst.At(q, line),
					real_continuous.ContinuousOnConst.At(p, line),
					real_continuous.ContinuousOnMul.At(
						a.TermAs[Fun[Real, Real]]("λx:real. q"), a.TermAs[Fun[Real, Real]]("λx:real. x"), line),
					real_continuous.ContinuousOnAdd.At(
						a.TermAs[Fun[Real, Real]]("λx:real. q * x"), a.TermAs[Fun[Real, Real]]("λx:real. p"), line)))
			a.Show(
				"a continuous map between the two lines is Borel measurable",
				By(
					continuous,
					borel_function.ContinuousBorelMeasurable.At(mapping),
					measurable_function.RealMeasurableDef.At(line, borel, mapping)))
		})
	constant = ctx.Lemma("∀c:real. "+
		"    extended_measurable(𝕌, borel_sets(real_topology), «constantDensity»(c))",
		func(a *Argument, c *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			a.Show(
				"constant extended densities are measurable",
				By(
					borel_function.LineBorelSigmaAlgebra,
					measurable_function.RealMeasurableConst.At(line, borel, c),
					measurable_function.ExtendedMeasurableOfReal.At(
						line, borel, a.TermAs[Fun[Real, Real]]("λx:real. c"))))
		})
	return
}

func polarAffineSubstitution(
	ctx *Script,
	lineMeasure Fact,
	compose, affineMap, constant *GoalStackNode,
) *GoalStackNode {
	constantMass := ctx.Lemma(Statement{
		Binders:    "∀c:real. ∀E:set(real).",
		Hypotheses: []string{"E ∈ borel_sets(real_topology)"},
		Conclusion: "density_measure(𝕌, " +
			"    borel_sets(real_topology), " +
			"    lebesgue_outer_measure, " +
			"    «constantDensity»(c), " +
			"    E) = " +
			"extended_of_real(c) * lebesgue_outer_measure(E)",
	}, func(a *Argument, c *Expr[Real], E *Expr[Set[Real]], event Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		value := a.TermAs[ExtendedNonnegReal]("extended_of_real(c)")
		a.Show(
			"a constant-density measure is the integral of the constant on the event",
			Simp(Fwd(density_measure.DensityMeasureDef)),
			By(lineMeasure, event, nonneg_integral.NonnegIntegralIndicator.At(line, borel, mass, E, value)))
	})
	return ctx.Lemma(Statement{
		Binders:    "∀q p:real. ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{"q ≠ &0", "extended_measurable(𝕌, borel_sets(real_topology), h)"},
		Conclusion: "«lineIntegral»(h) = " +
			"«lineIntegral»(λx:real. extended_of_real(|q|) * h(«affine»(q, p, x)))",
	}, func(a *Argument, q, p *Expr[Real], h *Arrow[Real, ExtendedNonnegReal], nonzero, measured Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		affine := a.TermAs[Fun[Real, Real]]("«affine»(q, p)")
		source := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«affineMass»(q)")
		absolute := a.TermAs[Real]("|q|")
		density := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«constantDensity»(|q|)")
		pulled := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λx:real. h(«affine»(q, p, x))")
		measurable := a.Have(
			"the affine pullback of the integrand is measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), λx:real. h(«affine»(q, p, x)))",
			By(measured, At(affineMap, q, p), At(compose, affine, h)))
		preserves := a.Have(
			"the scalar affine mass formula gives the weighted preimage measure",
			Statement{
				Binders:    "∀E:set(real).",
				Hypotheses: []string{"E ∈ borel_sets(real_topology)"},
				Conclusion: "lebesgue_outer_measure(E) = «affineMass»(q, preimage_on(𝕌, «affine»(q, p), E))",
			},
			Derive(func(b *Argument) {
				E := b.FixAs[Set[Real]]("E")
				event := b.Assume()
				preimage := b.TermAs[Set[Real]]("preimage_on(𝕌, «affine»(q, p), E)")
				borelPreimage := b.Have(
					"preimages of Borel sets under the affine map are Borel",
					"preimage_on(𝕌, «affine»(q, p), E) ∈ borel_sets(real_topology)",
					By(
						event,
						At(affineMap, q, p),
						measurable_space.MeasurableMapDef.At(line, borel, line, borel, affine)))
				b.Show(
					"read the constant-density mass of the preimage",
					By(
						nonzero,
						borelPreimage,
						LebesgueAffinePreimage.At(q, p, E),
						At(constantMass, absolute, preimage)))
			}))
		pushed := a.Have(
			"substitute in the integral against the weighted source measure",
			"«lineIntegral»(h) = "+
				"nonneg_integral(𝕌, borel_sets(real_topology), «affineMass»(q), λx:real. h(«affine»(q, p, x)))",
			By(
				lineMeasure,
				measured,
				preserves,
				At(affineMap, q, p),
				At(constant, absolute),
				density_measure.DensityMeasure.At(line, borel, mass, density),
				measure_space.MeasurePreservingDef.At(line, borel, source, line, borel, mass, affine),
				nonneg_integral.NonnegIntegralPushforward.At(line, borel, source, line, borel, mass, affine, h)))
		a.Show(
			"expand integration against the constant density",
			By(
				lineMeasure,
				measurable,
				At(constant, absolute),
				pushed,
				density_measure.DensityMeasureNonnegIntegral.At(line, borel, mass, density, pulled)))
	})
}

func polarRestrictionIntegral(
	ctx *Script,
	lineMeasure Fact,
	constant *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:set(real). ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"E ∈ borel_sets(real_topology)",
			"extended_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "nonneg_integral(𝕌, " +
			"    borel_sets(real_topology), " +
			"    restricted_measure(lebesgue_outer_measure, E), " +
			"    h) = " +
			"«cutIntegral»(E, h)",
	}, func(a *Argument, E *Expr[Set[Real]], h *Arrow[Real, ExtendedNonnegReal], event, measured Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		restriction := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]](
			"restricted_measure(lebesgue_outer_measure, E)")
		densityMeasure := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«indicatorDensity»(E)")
		indicator := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(E, «constantDensity»(&1))")
		identity := a.TermAs[Fun[Real, Real]]("λx:real. x")
		measurableIndicator := a.Have(
			"the indicator of the restricting set is measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), «cutNonnegative»(E, «constantDensity»(&1)))",
			By(
				event,
				At(constant, a.TermAs[Real]("&1")),
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, E,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«constantDensity»(&1)"))))
		agrees := a.Have(
			"restriction and indicator density agree on Borel sets",
			Statement{
				Binders:    "∀U:set(real).",
				Hypotheses: []string{"U ∈ borel_sets(real_topology)"},
				Conclusion: "restricted_measure(lebesgue_outer_measure, E, U) = " +
					"«indicatorDensity»(E, preimage_on(𝕌, λx:real. x, U))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[Real]]("U")
				borelU := b.Assume()
				ident := b.Have(
					"the identity takes each event to itself",
					"preimage_on(𝕌, λx:real. x, U) = U",
					BySets())
				b.Do(ident.Rw())
				b.Do(Simp(Fwd(density_measure.DensityMeasureDef), Fwd(measure_space.RestrictMeasureDef)))
				intersection := b.Have(
					"a Borel test event meets the restricting set in a Borel event",
					"U ∩ E ∈ borel_sets(real_topology)",
					By(
						event,
						borelU,
						borel_function.LineBorelSigmaAlgebra,
						sigma_algebra.SigmaFiniteOperations.At(line, borel)))
				indicatorOnIntersection := b.Have(
					"the nested cuts give the indicator of the intersection",
					"(λx:real. COND(x ∈ U, COND(x ∈ E, extended_of_real(&1), &0), &0)) = "+
						"(λx:real. COND(x ∈ U ∩ E, extended_of_real(&1), &0))",
					BySets())
				b.Show(
					"integrate the indicator of the intersection",
					By(
						lineMeasure,
						intersection,
						indicatorOnIntersection,
						extended_nonneg_real.MulOne,
						extended_nonneg_real.MulComm.At(
							b.TermAs[ExtendedNonnegReal]("extended_of_real(&1)"),
							b.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(U ∩ E)")),
						nonneg_integral.NonnegIntegralIndicator.At(line, borel, mass,
							b.TermAs[Set[Real]]("U ∩ E"), b.TermAs[ExtendedNonnegReal]("extended_of_real(&1)"))))
			}))
		changeMeasure := a.Have(
			"the identity carries the indicator-density measure to the restriction",
			"nonneg_integral(𝕌, "+
				"    borel_sets(real_topology), "+
				"    restricted_measure(lebesgue_outer_measure, E), "+
				"    h) = "+
				"nonneg_integral(𝕌, borel_sets(real_topology), «indicatorDensity»(E), h)",
			By(
				agrees,
				measured,
				measurableIndicator,
				lineMeasure,
				event,
				borel_function.RealMeasurableIdentity,
				measurable_function.RealMeasurableDef.At(line, borel, identity),
				measure_space.RestrictMeasureOnCarrier.At(line, borel, mass, E),
				density_measure.DensityMeasure.At(line, borel, mass, indicator),
				measure_space.MeasurePreservingDef.At(
					line, borel, densityMeasure, line, borel, restriction, identity),
				nonneg_integral.NonnegIntegralPushforward.At(
					line, borel, densityMeasure, line, borel, restriction, identity, h)))
		product := a.Have(
			"multiplication by the indicator cuts the integrand to the event",
			"(λx:real. «cutNonnegative»(E, «constantDensity»(&1), x) * h(x)) = «cutNonnegative»(E, h)",
			By(
				Normalized,
				extended_nonneg_real.MulOne,
				extended_nonneg_real.MulZero,
				extended_nonneg_real.MulComm))
		a.Show(
			"use the density reading of the nonnegative integral",
			By(
				changeMeasure,
				product,
				lineMeasure,
				measured,
				measurableIndicator,
				density_measure.DensityMeasureNonnegIntegral.At(line, borel, mass, indicator, h)))
	})
}

func polarSlopeSubstitution(
	ctx *Script,
	slope polarSlopeFacts,
	angularBorel, inverse, slopeOn, angleOn, tangentMap, transport, restricted, compose *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{"extended_measurable(𝕌, borel_sets(real_topology), h)"},
		Conclusion: "«lineIntegral»(λu:real. «slopeDensity»(u) * h(arctan(u))) = " +
			"«cutIntegral»(«arctanRange», h)",
	}, func(a *Argument, h *Arrow[Real, ExtendedNonnegReal], measured Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		arctan := a.TermAs[Fun[Real, Real]]("real_arctan")
		tangent := a.TermAs[Fun[Real, Real]]("«cutTangent»")
		slopeMeasure := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«slopeMass»")
		angleMeasure := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("«cutAngularMass»")
		density := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«slopeDensity»")
		pulled := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λu:real. h(arctan(u))")
		roundTrip := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λa:real. h(arctan(«cutTangent»(a)))")
		slopeFunction := a.Have(
			"the pulled-back angular function is measurable on the slope line",
			"extended_measurable(𝕌, borel_sets(real_topology), λu:real. h(arctan(u)))",
			By(measured, slope.arctanMeasurable, At(compose, arctan, h)))
		angularFunction := a.Have(
			"composing again with tangent gives a Borel angular function",
			"extended_measurable(𝕌, borel_sets(real_topology), λa:real. h(arctan(«cutTangent»(a))))",
			By(slopeFunction, tangentMap, At(compose, tangent, pulled)))
		masses := a.Have(
			"on Borel events the slope measure equals the preimage angular mass",
			Statement{
				Binders:    "∀E:set(real).",
				Hypotheses: []string{"E ∈ borel_sets(real_topology)"},
				Conclusion: "«slopeMass»(E) = «cutAngularMass»(preimage_on(𝕌, «cutTangent», E))",
			},
			Derive(func(b *Argument) {
				E := b.FixAs[Set[Real]]("E")
				event := b.Assume()
				b.Show(
					"unfold the tangent pushforward in the event identity",
					By(event, At(transport, E), measure_space.PushforwardMeasureDef.At(line, angleMeasure, tangent, E)))
			}))
		pushed := a.Have(
			"push the restricted angular measure through tangent",
			"nonneg_integral(𝕌, borel_sets(real_topology), «slopeMass», λu:real. h(arctan(u))) = "+
				"nonneg_integral(𝕌, "+
				"    borel_sets(real_topology), "+
				"    «cutAngularMass», "+
				"    λa:real. h(arctan(«cutTangent»(a))))",
			By(
				slopeOn,
				angleOn,
				tangentMap,
				masses,
				slopeFunction,
				measure_space.MeasurePreservingDef.At(
					line, borel, angleMeasure, line, borel, slopeMeasure, tangent),
				nonneg_integral.NonnegIntegralPushforward.At(
					line, borel, angleMeasure, line, borel, slopeMeasure, tangent, pulled)))
		roundTripCut := a.Have(
			"arctangent after tangent fixes every angle in the chart",
			"«cutNonnegative»(«arctanRange», λa:real. h(arctan(«cutTangent»(a)))) = "+
				"«cutNonnegative»(«arctanRange», h)",
			By(inverse))
		a.Show(
			"read the slope density and open angular restriction",
			By(
				pushed,
				roundTripCut,
				BorelLebesgueMeasure,
				slope.weightMeasurable,
				slopeFunction,
				angularFunction,
				angularBorel,
				At(restricted, a.TermAs[Set[Real]]("«arctanRange»"), roundTrip),
				density_measure.DensityMeasureNonnegIntegral.At(line, borel, mass, density, pulled)))
	})
}

func polarUnitAffineIntegral(ctx *Script, affine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀q p:real. ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"|q| = &1",
			"extended_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "«lineIntegral»(h) = «lineIntegral»(λx:real. h(«affine»(q, p, x)))",
	}, func(
		a *Argument,
		q, p *Expr[Real],
		h *Arrow[Real, ExtendedNonnegReal],
		unit, measurable Fact,
	) {
		nonzero := a.Have(
			"a unit absolute value implies a nonzero scale",
			"q ≠ &0",
			ByArith(unit, real_sgn_abs.AbsVanishes.At(q)))
		weight := a.Have(
			"the unit weight disappears from the integrand",
			"(λx:real. extended_of_real(|q|) * h(«affine»(q, p, x))) = (λx:real. h(«affine»(q, p, x)))",
			By(Normalized, unit, extended_nonneg_real.MulComm, extended_nonneg_real.MulOne))
		a.Show(
			"apply the affine integral substitution with unit density",
			By(nonzero, measurable, weight, At(affine, q, p, h)))
	})
}

func polarAdjacentCuts(ctx *Script, lineMeasure Fact) (addition, partition *GoalStackNode) {
	addition = ctx.Lemma(Statement{
		Binders: "∀E F:set(real). ∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{
			"E ∈ borel_sets(real_topology)",
			"F ∈ borel_sets(real_topology)",
			"disjoint(E, F)",
			"extended_measurable(𝕌, borel_sets(real_topology), h)",
		},
		Conclusion: "«cutIntegral»(E ∪ F, h) = «cutIntegral»(E, h) + «cutIntegral»(F, h)",
	}, func(
		a *Argument,
		E, F *Expr[Set[Real]],
		h *Arrow[Real, ExtendedNonnegReal],
		borelE, borelF, disjoint, measurable Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		cutE := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(E, h)")
		cutF := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(F, h)")
		union := a.Have(
			"on disjoint sets the two cut functions add to the union cut",
			"«cutNonnegative»(E ∪ F, h) = (λx:real. «cutNonnegative»(E, h, x) + «cutNonnegative»(F, h, x))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				atMostOne := b.Have(
					"the point cannot lie in both events",
					"¬(x ∈ E ∧ x ∈ F)",
					BySets(disjoint))
				joined := b.Have(
					"union membership selects either event",
					"x ∈ E ∪ F ⇔ x ∈ E ∨ x ∈ F",
					BySets())
				b.Show(
					"at least one summand vanishes",
					By(joined, atMostOne, extended_nonneg_real.AddZero, extended_nonneg_real.AddComm))
			}))
		a.Show(
			"integrate the sum of the two measurable restrictions",
			By(
				lineMeasure,
				union,
				borelE,
				borelF,
				measurable,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, E, h),
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, F, h),
				nonneg_integral.NonnegIntegralAdd.At(line, borel, mass, cutE, cutF)))
	})
	partition = ctx.Lemma(Statement{
		Binders:    "∀l m u:real.",
		Hypotheses: []string{"l ≤ m ∧ m ≤ u"},
		Conclusion: "⟦l, m⟭ ∪ ⟦m, u⟭ = ⟦l, u⟭ ∧ disjoint(⟦l, m⟭, ⟦m, u⟭)",
	}, func(a *Argument, l, m, u *Expr[Real], ordered Fact) {
		adjacent := a.Have(
			"the adjacent membership conditions cover exactly the larger interval",
			"∀x:real. (x ∈ ⟦l, m⟭ ∨ x ∈ ⟦m, u⟭ ⇔ x ∈ ⟦l, u⟭) ∧ ¬(x ∈ ⟦l, m⟭ ∧ x ∈ ⟦m, u⟭)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				b.Show(
					"compare the point with the dividing endpoint",
					ByArith(
						ordered,
						real_topology.ClosedOpenIntervalMembership.At(x, l, m),
						real_topology.ClosedOpenIntervalMembership.At(x, m, u),
						real_topology.ClosedOpenIntervalMembership.At(x, l, u)))
			}))
		a.Show(
			"the adjacent half-open intervals form a disjoint partition",
			BySets(adjacent))
	})
	return
}

func polarPairMeasure(ctx *Script, lineMeasure, lineFinite Fact) (measure, sigma *GoalStackNode) {
	measure = ctx.Lemma("measure_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «pairMass»)",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
			a.Show(
				"the two Borel line measures are sigma finite",
				By(
					lineMeasure,
					lineFinite,
					product_measure.ProductMeasureOn.At(line, borel, mass, line, borel, mass)))
		})
	sigma = ctx.Lemma("sigma_algebra_on(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
		"    «pairEvents»)", func(a *Argument) {
		a.Show(
			"the measure is on the product sigma algebra",
			By(
				measure,
				measure_space.MeasureSigmaAlgebra.At(
					a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)"),
					a.TermAs[Set[Set[polarPair]]]("«pairEvents»"),
					a.TermAs[Fun[Set[polarPair], ExtendedNonnegReal]]("«pairMass»"))))
	})
	return
}

func polarTonelli(ctx *Script, lineFinite Fact) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀k:(prod(real, real) → extended_nonneg_real).",
		Hypotheses: []string{"extended_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», k)"},
		Conclusion: "extended_measurable(𝕌, borel_sets(real_topology), «firstIntegral»(k)) ∧ " +
			"extended_measurable(𝕌, borel_sets(real_topology), «secondIntegral»(k)) ∧ " +
			"«pairIntegral»(k) = «lineIntegral»(«firstIntegral»(k)) ∧ " +
			"«pairIntegral»(k) = «lineIntegral»(«secondIntegral»(k))",
	}, func(a *Argument, k *Arrow[polarPair, ExtendedNonnegReal], measurable Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		currying := a.Have(
			"currying and uncurrying recover the product integrand",
			"(λp:prod(real, real). k((fst(p), snd(p)))) = k",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[polarPair]("p")
				b.Show(
					"the projections recover the input pair",
					By(pairs.PairEta))
			}))
		a.Show(
			"Tonelli gives measurability and both orders of integration",
			By(
				measurable,
				currying,
				lineFinite,
				product_measure.ProductNonnegIntegral.At(line, borel, mass, line, borel, mass,
					a.TermAs[Fun[Real, Fun[Real, ExtendedNonnegReal]]]("λx y:real. k((x, y))"))))
	})
}

// polarMeasurablePair — two Borel measurable real functions u, v on a measurable
// space pair to a measurable map x ↦ (u(x), v(x)) into ℝ × ℝ with the product
// of the Borel σ-algebras.
func polarMeasurablePair(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀u v:(A → real).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"real_measurable(Ω, S, u)",
			"real_measurable(Ω, S, v)",
		},
		Conclusion: "measurable_map(Ω, " +
			"    S, " +
			"    set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
			"    «pairEvents», " +
			"    λx:A. (u(x), v(x)))",
		Abbrev: Abbrev{
			{Name: "borelRectangles", Text: "{set_cross(E, F):set(prod(real, real)) | " +
				"    E:set(real), " +
				"    F:set(real) | " +
				"    E ∈ borel_sets(real_topology) ∧ F ∈ borel_sets(real_topology)}"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		u, v *Arrow[A, Real],
		sigma, measurableU, measurableV Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		rectangles := a.TermAs[Set[Set[polarPair]]]("«borelRectangles»")
		pair := a.TermAs[Fun[A, polarPair]]("λx:A. (u(x), v(x))")
		whole := a.Have(
			"the two real lines contain every real pair",
			"set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩) = 𝕌",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				p := b.FixAs[polarPair]("p")
				b.Show(
					"both projected coordinates lie on the line",
					BySets(set_product.InCrossProjections.At(line, line, p)))
			}))
		inside := a.Have(
			"the rectangles lie in the product carrier",
			"«borelRectangles» ⊆ {R:set(prod(real, real)) | R ⊆ set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)}",
			Simp(Fwd(whole)),
			BySets())
		lands := a.Have(
			"each value of the paired function is a pair of real numbers",
			"image(λx:A. (u(x), v(x)), Ω) ⊆ set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)",
			Simp(Fwd(whole)),
			BySets())
		coordinateU := a.Have(
			"the first coordinate is a measurable map to the Borel line",
			"measurable_map(Ω, S, 𝕌, borel_sets(real_topology), u)",
			By(measurableU, measurable_function.RealMeasurableDef.At(Ω, S, u)))
		coordinateV := a.Have(
			"the second coordinate is a measurable map to the Borel line",
			"measurable_map(Ω, S, 𝕌, borel_sets(real_topology), v)",
			By(measurableV, measurable_function.RealMeasurableDef.At(Ω, S, v)))
		preimages := a.Have(
			"every generating rectangle has a measurable preimage",
			"∀R:set(prod(real, real)). R ∈ «borelRectangles» ⇒ preimage_on(Ω, λx:A. (u(x), v(x)), R) ∈ S",
			Derive(func(b *Argument) {
				b.FixAs[Set[polarPair]]("R")
				member := b.Assume()
				E, F, sides := b.Obtain2As[Set[Real], Set[Real]](
					"choose the two Borel factors of the rectangle",
					"∃E F:set(real). "+
						"    E ∈ borel_sets(real_topology) ∧ F ∈ borel_sets(real_topology) ∧ R = set_cross(E, F)",
					Named("E", "F"),
					BySets(member))
				cut := b.Have(
					"the rectangle pulls back to the intersection of the coordinate preimages",
					"preimage_on(Ω, λx:A. (u(x), v(x)), R) = preimage_on(Ω, u, E) ∩ preimage_on(Ω, v, F)",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						c.Show(
							"membership requires both coordinate conditions",
							BySets(sides, set_product.InCross.At(E, F, u.Apply(x), v.Apply(x))))
					}))
				b.Show(
					"the source sigma algebra contains the intersection",
					By(
						sigma,
						coordinateU,
						coordinateV,
						sides,
						cut,
						measurable_space.MeasurableMapDef.At(Ω, S, line, borel, u),
						measurable_space.MeasurableMapDef.At(Ω, S, line, borel, v),
						sigma_algebra.SigmaFiniteOperations.At(Ω, S)))
			}))
		a.Show(
			"the rectangles generate the product sigma algebra",
			Simp(Fwd(measurable_space.ProductSigmaDef)),
			By(
				sigma,
				inside,
				lands,
				preimages,
				measurable_space.MeasurableGenerated.At(Ω, S, carrier, rectangles, pair)))
	})
}

func polarSliceMaps(ctx *Script, measurablePair *GoalStackNode) (maps, sections *GoalStackNode) {
	maps = ctx.Lemma("∀r:real. "+
		"    measurable_map(𝕌, "+
		"        borel_sets(real_topology), "+
		"        set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
		"        «pairEvents», "+
		"        λt:real. (r, t)) ∧ "+
		"    measurable_map(𝕌, "+
		"        borel_sets(real_topology), "+
		"        set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
		"        «pairEvents», "+
		"        λt:real. (t, r))",
		func(a *Argument, r *Expr[Real]) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			id := a.TermAs[Fun[Real, Real]]("λt:real. t")
			constant := a.TermAs[Fun[Real, Real]]("λt:real. r")
			fixed := a.Have(
				"the constant map is Borel",
				"real_measurable(𝕌, borel_sets(real_topology), λt:real. r)",
				By(
					borel_function.LineBorelSigmaAlgebra,
					measurable_function.RealMeasurableConst.At(line, borel, r)))
			pairing := ctx.AtTypeVars(measurablePair, TypeBinder.BindA[Real]())
			a.Show(
				"fix either coordinate of a measurable pair",
				By(
					fixed,
					borel_function.RealMeasurableIdentity,
					borel_function.LineBorelSigmaAlgebra,
					At(pairing, line, borel, constant, id),
					At(pairing, line, borel, id, constant)))
		})
	sections = ctx.Lemma(Statement{
		Binders:    "∀k:(prod(real, real) → extended_nonneg_real). ∀r:real.",
		Hypotheses: []string{"extended_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», k)"},
		Conclusion: "extended_measurable(𝕌, borel_sets(real_topology), λt:real. k((r, t))) ∧ " +
			"extended_measurable(𝕌, borel_sets(real_topology), λt:real. k((t, r)))",
	}, func(a *Argument, k *Arrow[polarPair, ExtendedNonnegReal], r *Expr[Real], measurable Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		extended := a.TermAs[Set[ExtendedNonnegReal]]("𝕌")
		extendedBorel := a.TermAs[Set[Set[ExtendedNonnegReal]]]("extended_borel")
		left := a.TermAs[Fun[Real, polarPair]]("λt:real. (r, t)")
		right := a.TermAs[Fun[Real, polarPair]]("λt:real. (t, r)")
		a.Show(
			"compose with the two coordinate sections",
			By(
				measurable,
				At(maps, r),
				measurable_function.ExtendedMeasurableDef.At(carrier, events, k),
				measurable_space.MeasurableCompose.At(
					line, borel, carrier, events, extended, extendedBorel, left, k),
				measurable_space.MeasurableCompose.At(
					line, borel, carrier, events, extended, extendedBorel, right, k),
				functions.ComposeApply.At(k, left),
				functions.ComposeApply.At(k, right),
				measurable_function.ExtendedMeasurableDef.At(
					line, borel, a.TermAs[Fun[Real, ExtendedNonnegReal]]("λt:real. k((r, t))")),
				measurable_function.ExtendedMeasurableDef.At(
					line, borel, a.TermAs[Fun[Real, ExtendedNonnegReal]]("λt:real. k((t, r))"))))
	})
	return
}

func polarMeasurableProductMaps(
	ctx *Script,
	pairSigma Fact,
	measurablePair *GoalStackNode,
) (projections, lift, pairing *GoalStackNode) {
	projections = ctx.Lemma(
		"«pairReal»(λp:prod(real, real). fst(p)) ∧ «pairReal»(λp:prod(real, real). snd(p))",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
			events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
			a.Show(
				"the product sigma algebra makes both projections measurable",
				By(
					borel_function.LineBorelSigmaAlgebra,
					measurable_space.ProductSigmaProjections.At(line, borel, line, borel),
					measurable_function.RealMeasurableDef.At(
						carrier, events, a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p)")),
					measurable_function.RealMeasurableDef.At(
						carrier, events, a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). snd(p)"))))
		})
	lift = ctx.Lemma(Statement{
		Binders:    "∀h:(real → real).",
		Hypotheses: []string{"real_measurable(𝕌, borel_sets(real_topology), h)"},
		Conclusion: "«pairReal»(λp:prod(real, real). h(snd(p)))",
	}, func(a *Argument, h *Arrow[Real, Real], measurable Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		second := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). snd(p)")
		a.Show(
			"a Borel line function pulls back along the second projection",
			By(
				projections,
				measurable,
				measurable_function.RealMeasurableDef.At(carrier, events, second),
				measurable_function.RealMeasurableAfterMap.At(carrier, events, line, borel, second, h)))
	})
	pairing = ctx.Lemma(Statement{
		Binders:    "∀u v:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(u)", "«pairReal»(v)"},
		Conclusion: "«pairMap»(λp:prod(real, real). (u(p), v(p)))",
	}, func(a *Argument, u, v *Arrow[polarPair, Real], measurableU, measurableV Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		a.Show(
			"pair the two real measurable coordinates",
			By(
				measurableU,
				measurableV,
				pairSigma,
				At(ctx.AtTypeVars(measurablePair, TypeBinder.BindA[polarPair]()), carrier, events, u, v)))
	})
	return
}

func polarTrigonometricMeasurability(ctx *Script, slope polarSlopeFacts) *GoalStackNode {
	return ctx.Lemma(
		"real_measurable(𝕌, borel_sets(real_topology), real_cos) ∧ "+
			"real_measurable(𝕌, borel_sets(real_topology), real_sin) ∧ "+
			"real_measurable(𝕌, borel_sets(real_topology), λu:real. cos(arctan(u))) ∧ "+
			"real_measurable(𝕌, borel_sets(real_topology), λu:real. sin(arctan(u)))",
		func(a *Argument) {
			line := a.TermAs[Set[Real]]("𝕌")
			borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
			cosine := a.TermAs[Fun[Real, Real]]("real_cos")
			sine := a.TermAs[Fun[Real, Real]]("real_sin")
			atan := a.TermAs[Fun[Real, Real]]("real_arctan")
			a.Show(
				"sine and cosine are Borel, also after arctangent",
				By(
					slope.arctanMeasurable,
					real_trigonometry.CosContinuousOn.At(line),
					real_trigonometry.SinContinuousOn.At(line),
					borel_function.ContinuousBorelMeasurable.At(cosine),
					borel_function.ContinuousBorelMeasurable.At(sine),
					measurable_function.RealMeasurableAfterMap.At(line, borel, line, borel, atan, cosine),
					measurable_function.RealMeasurableAfterMap.At(line, borel, line, borel, atan, sine)))
		})
}

func polarCoordinateReadings(
	ctx *Script,
	pairSigma Fact,
	projections, lift, pairing, trigonometric *GoalStackNode,
) *GoalStackNode {
	radialMap := ctx.Lemma(Statement{
		Binders: "∀c s:(real → real).",
		Hypotheses: []string{
			"real_measurable(𝕌, borel_sets(real_topology), c)",
			"real_measurable(𝕌, borel_sets(real_topology), s)",
		},
		Conclusion: "«pairMap»(λp:prod(real, real). (fst(p) * c(snd(p)), fst(p) * s(snd(p))))",
	}, func(a *Argument, c, s *Arrow[Real, Real], borelC, borelS Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		r := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p)")
		first := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p) * c(snd(p))")
		second := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p) * s(snd(p))")
		a.Show(
			"each coordinate is a product of measurable functions",
			By(
				pairSigma,
				projections,
				borelC,
				borelS,
				At(lift, c),
				At(lift, s),
				At(pairing, first, second),
				measurable_function.RealMeasurableMul.At(
					carrier, events, r, a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). c(snd(p))")),
				measurable_function.RealMeasurableMul.At(
					carrier, events, r, a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). s(snd(p))"))))
	})
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairReal»(λp:prod(real, real). f(«cartesianShear»(p))) ∧ " +
			"«pairReal»(λp:prod(real, real). f(«polarArgument»(p))) ∧ " +
			"«pairReal»(λp:prod(real, real). f(«slopeArgument»(p)))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		r := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p)")
		t := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). snd(p)")
		shear := a.Have(
			"the shear preserves Borel measurability",
			"«pairMap»(«cartesianShear»)",
			By(
				pairSigma,
				projections,
				measurable_function.RealMeasurableMul.At(carrier, events, r, t),
				At(pairing, r, a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p) * snd(p)"))))
		polar := a.Have(
			"the polar coordinates are Borel functions",
			"«pairMap»(«polarArgument»)",
			By(
				trigonometric,
				At(radialMap, a.TermAs[Fun[Real, Real]]("real_cos"), a.TermAs[Fun[Real, Real]]("real_sin"))))
		slopeMap := a.Have(
			"the slope-chart coordinates are Borel functions",
			"«pairMap»(«slopeArgument»)",
			By(
				trigonometric,
				At(
					radialMap,
					a.TermAs[Fun[Real, Real]]("λu:real. cos(arctan(u))"),
					a.TermAs[Fun[Real, Real]]("λu:real. sin(arctan(u))"))))
		a.Show(
			"compose the integrand with the three coordinate maps",
			By(
				measurable,
				shear,
				polar,
				slopeMap,
				measurable_function.RealMeasurableAfterMap.At(
					carrier, events, carrier, events, a.TermAs[Fun[polarPair, polarPair]]("«cartesianShear»"), f),
				measurable_function.RealMeasurableAfterMap.At(
					carrier, events, carrier, events, a.TermAs[Fun[polarPair, polarPair]]("«polarArgument»"), f),
				measurable_function.RealMeasurableAfterMap.At(
					carrier, events, carrier, events, a.TermAs[Fun[polarPair, polarPair]]("«slopeArgument»"), f)))
	})
}

func polarChartWeights(
	ctx *Script,
	pairSigma Fact,
	projections, lift, trigonometric, coordinates *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairReal»(«shearWeight»(f)) ∧ " +
			"«pairReal»(«radialSlopeWeight»(f)) ∧ " +
			"«pairReal»(«signedPolarWeight»(f)) ∧ " +
			"«pairReal»(λp:prod(real, real). fst(p) * f(«polarArgument»(p)))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		r := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p)")
		absolute := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). |fst(p)|")
		cosine := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). cos(arctan(snd(p)))")
		absMeas := a.Have(
			"the absolute radial coordinate is measurable",
			"«pairReal»(λp:prod(real, real). |fst(p)|)",
			By(pairSigma, projections, measurable_function.RealMeasurableAbs.At(carrier, events, r)))
		cosMeas := a.Have(
			"the chart cosine is measurable on the pair space",
			"«pairReal»(λp:prod(real, real). cos(arctan(snd(p))))",
			By(trigonometric, At(lift, a.TermAs[Fun[Real, Real]]("λu:real. cos(arctan(u))"))))
		radialFactor := a.Have(
			"the product of the absolute radius and the squared cosine is measurable",
			"«pairReal»(λp:prod(real, real). |fst(p)| * (cos(arctan(snd(p))) * cos(arctan(snd(p)))))",
			By(
				pairSigma,
				absMeas,
				cosMeas,
				measurable_function.RealMeasurableMul.At(carrier, events, cosine, cosine),
				measurable_function.RealMeasurableMul.At(carrier, events, absolute,
					a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). cos(arctan(snd(p))) * cos(arctan(snd(p)))"))))
		coordinates := a.Have(
			"the three coordinate pullbacks of f are measurable",
			"«pairReal»(λp:prod(real, real). f(«cartesianShear»(p))) ∧ "+
				"«pairReal»(λp:prod(real, real). f(«polarArgument»(p))) ∧ "+
				"«pairReal»(λp:prod(real, real). f(«slopeArgument»(p)))",
			By(measurable, At(coordinates, f)))
		fPolar := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). f(«polarArgument»(p))")
		a.Show(
			"multiply each coordinate reading by its measurable weight",
			By(
				pairSigma,
				projections,
				absMeas,
				radialFactor,
				coordinates,
				measurable_function.RealMeasurableMul.At(carrier, events, absolute,
					a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). f(«cartesianShear»(p))")),
				measurable_function.RealMeasurableMul.At(carrier, events,
					a.TermAs[Fun[polarPair, Real]](
						"λp:prod(real, real). |fst(p)| * (cos(arctan(snd(p))) * cos(arctan(snd(p))))"),
					a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). f(«slopeArgument»(p))")),
				measurable_function.RealMeasurableMul.At(carrier, events, absolute, fPolar),
				measurable_function.RealMeasurableMul.At(carrier, events, r, fPolar)))
	})
}

func polarRectangleMeasurable(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀E F:set(real).",
		Hypotheses: []string{"E ∈ borel_sets(real_topology)", "F ∈ borel_sets(real_topology)"},
		Conclusion: "set_cross(E, F) ∈ «pairEvents»",
	}, func(a *Argument, E, F *Expr[Set[Real]], borelE, borelF Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		a.Show(
			"products of Borel sets are product events",
			By(
				borelE,
				borelF,
				borel_function.LineBorelSigmaAlgebra,
				measurable_space.ProductSigmaProjections.At(line, borel, line, borel)))
	})
}

func polarKernelMeasurability(
	ctx *Script,
	pairSigma Fact,
	angularBorel, weights, rectangle *GoalStackNode,
) (kernels, weighted *GoalStackNode) {
	weighted = ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairReal»(«weightedPolar»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		positive := a.TermAs[Set[Real]]("{x:real | &0 < x}")
		angle := a.TermAs[Set[Real]]("⟦&0, &2 * π⟧")
		full := a.TermAs[Set[polarPair]]("set_cross({x:real | &0 < x}, ⟦&0, &2 * π⟧)")
		positiveBorel := a.Have(
			"positive radii form an open ray",
			"{x:real | &0 < x} ∈ borel_sets(real_topology)",
			BySets(
				borel_space.BorelSigmaAlgebra.At(a.TermAs[Set[Set[Real]]]("real_topology")),
				real_topology.RayAboveOpen.At(a.TermAs[Real]("&0"))))
		rect := a.Have(
			"the positive radii and full turn form a Borel rectangle",
			"set_cross({x:real | &0 < x}, ⟦&0, &2 * π⟧) ∈ «pairEvents»",
			By(
				positiveBorel,
				borel_function.ClosedIntervalBorel.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&2 * π")),
				At(rectangle, positive, angle)))
		onRectangle := a.Have(
			"the weighted kernel is measurable on the cut rectangle",
			"«pairReal»(λp:prod(real, real). "+
				"        COND(p ∈ set_cross({x:real | &0 < x}, ⟦&0, &2 * π⟧), fst(p) * f(«polarArgument»(p)), &0))",
			By(
				measurable,
				At(weights, f),
				pairSigma,
				rect,
				measurable_function.RealMeasurableOnEvent.At(carrier, events, full,
					a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). fst(p) * f(«polarArgument»(p))"))))
		eventReading := a.Have(
			"rectangle membership gives the two coordinate conditions",
			"∀p:prod(real, real). "+
				"    p ∈ set_cross({x:real | &0 < x}, ⟦&0, &2 * π⟧) ⇔ &0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧",
			Derive(func(b *Argument) {
				p := b.FixAs[polarPair]("p")
				b.Show(
					"read the two factors",
					BySets(set_product.InCrossProjections.At(positive, angle, p)))
			}))
		a.Show(
			"write the cut as a condition on the two coordinates",
			By(onRectangle, eventReading))
	})
	kernels = ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairExtended»(«embedPositive»(f)) ∧ " +
			"«pairExtended»(«shearedKernel»(f)) ∧ " +
			"«pairExtended»(«slopeKernel»(f)) ∧ " +
			"«pairExtended»(«signedPolarKernel»(f)) ∧ " +
			"«pairExtended»(«openChartKernel»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		angle := a.TermAs[Set[Real]]("«arctanRange»")
		event := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, «arctanRange»)")
		embedded := a.Have(
			"the nonnegative embeddings of the chart weights are measurable",
			"«pairExtended»(«embedPositive»(f)) ∧ "+
				"«pairExtended»(«shearedKernel»(f)) ∧ "+
				"«pairExtended»(«slopeKernel»(f)) ∧ "+
				"«pairExtended»(«signedPolarKernel»(f))",
			By(
				measurable,
				pairSigma,
				At(weights, f),
				measurable_function.ExtendedMeasurableOfReal.At(carrier, events, f),
				measurable_function.ExtendedMeasurableOfReal.At(
					carrier, events, a.TermAs[Fun[polarPair, Real]]("«shearWeight»(f)")),
				measurable_function.ExtendedMeasurableOfReal.At(
					carrier, events, a.TermAs[Fun[polarPair, Real]]("«radialSlopeWeight»(f)")),
				measurable_function.ExtendedMeasurableOfReal.At(
					carrier, events, a.TermAs[Fun[polarPair, Real]]("«signedPolarWeight»(f)"))))
		cutBorel := a.Have(
			"the chart cuts the angular coordinate to its Borel range",
			"set_cross(𝕌⟨A:real⟩, «arctanRange») ∈ «pairEvents»",
			By(
				borel_function.LineBorelSigmaAlgebra,
				sigma_algebra.SigmaAlgebraOnDef.At(line, borel),
				angularBorel,
				At(rectangle, line, angle)))
		cutMeasurable := a.Have(
			"cutting the signed-radius chart to the angular range preserves measurability",
			"«pairExtended»(λp:prod(real, real). "+
				"        COND(p ∈ set_cross(𝕌⟨A:real⟩, «arctanRange»), «signedPolarKernel»(f, p), &0))",
			By(
				embedded,
				pairSigma,
				cutBorel,
				measurable_function.ExtendedMeasurableOnEvent.At(carrier, events, event,
					a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«signedPolarKernel»(f)"))))
		membership := a.Have(
			"in the chart rectangle only the angle is restricted",
			"∀p:prod(real, real). p ∈ set_cross(𝕌⟨A:real⟩, «arctanRange») ⇔ snd(p) ∈ «arctanRange»",
			Derive(func(b *Argument) {
				p := b.FixAs[polarPair]("p")
				b.Show(
					"the first coordinate belongs to the whole line",
					BySets(set_product.InCrossProjections.At(line, angle, p)))
			}))
		a.Show(
			"all four kernels and the angular cut of the signed kernel are measurable",
			By(embedded, cutMeasurable, membership))
	})
	return
}

func polarBorelIntegral(ctx *Script, sub Fact) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀g:(real → real).",
		Hypotheses: []string{"real_measurable(𝕌, borel_sets(real_topology), g)"},
		Conclusion: "«lineSigned»(g) = lebesgue_integral(g)",
	}, func(a *Argument, g *Arrow[Real, Real], measured Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		completed := a.TermAs[Set[Set[Real]]]("«lebesgueSets»")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		a.Show(
			"the Borel and completed integrals agree on Borel functions",
			By(
				measured,
				sub,
				lebesgue_measure.LebesgueMeasureOn,
				borel_function.LineBorelSigmaAlgebra,
				measure_integral.SubSigmaRealIntegral.At(line, completed, mass, borel, g),
				lebesgue_integral.LebesgueIntegralEq.At(g)))
	})
}

func polarSectionMeasurable(ctx *Script, pairSigma Fact, tonelli *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀g:(prod(real, real) → real).",
		Hypotheses: []string{"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», g)"},
		Conclusion: "real_measurable(𝕌, " +
			"    borel_sets(real_topology), " +
			"    λr:real. «lineSigned»(λa:real. g((r, a))))",
	}, func(a *Argument, g *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		positive := a.TermAs[Fun[polarPair, ExtendedNonnegReal]](
			"λp:prod(real, real). extended_of_real(g(p))")
		negative := a.TermAs[Fun[polarPair, ExtendedNonnegReal]](
			"λp:prod(real, real). extended_of_real(-g(p))")
		neg := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). -g(p)")
		posMeas := a.Have(
			"the positive part on the product is measurable",
			"extended_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
				"    «pairEvents», "+
				"    λp:prod(real, real). extended_of_real(g(p)))",
			By(pairSigma, measurable, measurable_function.ExtendedMeasurableOfReal.At(carrier, events, g)))
		negMeas := a.Have(
			"the negative part on the product is measurable",
			"extended_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
				"    «pairEvents», "+
				"    λp:prod(real, real). extended_of_real(-g(p)))",
			By(
				pairSigma,
				measurable,
				measurable_function.RealMeasurableNeg.At(carrier, events, g),
				measurable_function.ExtendedMeasurableOfReal.At(carrier, events, neg)))
		posSection := a.Have(
			"Tonelli makes the inner positive integral measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), «positiveSection»(g))",
			By(posMeas, At(tonelli, positive)))
		negSection := a.Have(
			"Tonelli makes the inner negative integral measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), «negativeSection»(g))",
			By(negMeas, At(tonelli, negative)))
		positiveReal := a.Have(
			"take the real value of the inner positive integral",
			"real_measurable(𝕌, borel_sets(real_topology), λr:real. extended_to_real(«positiveSection»(g, r)))",
			By(
				posSection,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableToReal.At(line, borel,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«positiveSection»(g)"))))
		negativeReal := a.Have(
			"take the negative of the real value of the inner negative integral",
			"real_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    λr:real. -extended_to_real(«negativeSection»(g, r)))",
			By(
				negSection,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableToReal.At(line, borel,
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«negativeSection»(g)")),
				measurable_function.RealMeasurableNeg.At(line, borel,
					a.TermAs[Fun[Real, Real]]("λr:real. extended_to_real(«negativeSection»(g, r))"))))
		difference := a.Have(
			"the difference of the two real readings is measurable",
			"real_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    λr:real. "+
				"        extended_to_real(«positiveSection»(g, r)) + (-extended_to_real(«negativeSection»(g, r))))",
			By(
				positiveReal,
				negativeReal,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.RealMeasurableAdd.At(line, borel,
					a.TermAs[Fun[Real, Real]]("λr:real. extended_to_real(«positiveSection»(g, r))"),
					a.TermAs[Fun[Real, Real]]("λr:real. -extended_to_real(«negativeSection»(g, r))"))))
		reading := a.Have(
			"the signed integral reads as that difference on each section",
			"(λr:real. «lineSigned»(λa:real. g((r, a)))) = "+
				"(λr:real. "+
				"    extended_to_real(«positiveSection»(g, r)) + (-extended_to_real(«negativeSection»(g, r))))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				b.Show(
					"expand the signed integral at this radius",
					ByArith(measure_integral.RealIntegralDef.At(line, borel, mass,
						b.TermAs[Fun[Real, Real]]("λa:real. g((r, a))"))))
			}))
		a.Show(
			"replace the difference by the signed inner integral",
			By(difference, reading))
	})
}

func polarVectorReading(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀r a:real.",
		Conclusion: "«embed»((r * cos(a), r * sin(a))) = λi:num. r * polar_direction(a, i)",
	}, func(arg *Argument, r, a *Expr[Real]) {
		arg.Show(
			"compare the two active coordinates and the padded tail",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(PolarDirectionDef)))
				b.Cases(b.Term("i = 0"))
				b.When(
					"the first coordinate is the cosine component",
					func(c *Argument, first Fact) {
						c.Show(
							"read the first coordinate",
							ByArith(first))
					})
				b.Otherwise(
					"past the first coordinate, the sine component or zero",
					func(c *Argument, notFirst Fact) {
						c.Cases(c.Term("i = 1"))
						c.When(
							"the second coordinate is the sine component",
							func(d *Argument, second Fact) {
								d.Show(
									"read the second coordinate",
									ByArith(notFirst, second))
							})
						c.Otherwise(
							"the padded tail vanishes",
							func(d *Argument, tail Fact) {
								d.Show(
									"both vectors have zero tails",
									ByArith(notFirst, tail))
							})
					})
			}))
	})
}

func polarRadialSection(
	ctx *Script,
	lineMeasure Fact,
	borelIntegral, sliceMaps, polarMeasurable *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», f)"},
		Conclusion: "∀r:real. «lineSigned»(λa:real. «weightedPolar»(f, (r, a))) = «radialIntegral»(f, r)",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		r := a.FixAs[Real]("r")
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		polarFunction := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). f(«polarArgument»(p))")
		slice := a.TermAs[Fun[Real, polarPair]]("λa:real. (r, a)")
		sliced := a.Have(
			"fixing the radius leaves a Borel function of the angle",
			"real_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    λa:real. (λp:prod(real, real). f(«polarArgument»(p)))((r, a)))",
			By(
				measurable,
				At(polarMeasurable, f),
				At(sliceMaps, r),
				measurable_function.RealMeasurableAfterMap.At(line, borel, carrier, events, slice, polarFunction)))
		angular := a.Have(
			"the angular restriction remains measurable",
			"real_measurable(𝕌, borel_sets(real_topology), «angularRestriction»(f, r))",
			By(
				sliced,
				borel_function.LineBorelSigmaAlgebra,
				borel_function.ClosedIntervalBorel.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&2 * π")),
				measurable_function.RealMeasurableOnEvent.At(line, borel,
					a.TermAs[Set[Real]]("⟦&0, &2 * π⟧"),
					a.TermAs[Fun[Real, Real]]("λa:real. f(«polarArgument»((r, a)))"))))
		a.Cases(a.Term("&0 < r"))
		a.When(
			"the radial area factor is positive",
			func(b *Argument, positive Fact) {
				weighted := b.Have(
					"the fixed radius multiplies every angular value",
					"(λa:real. «weightedPolar»(f, (r, a))) = (λa:real. r * «angularRestriction»(f, r, a))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Real]("a")
						c.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
						c.Cases(c.Term("a ∈ ⟦&0, &2 * π⟧"))
						c.When(
							"the angle lies in the full turn",
							func(d *Argument, inside Fact) {
								d.Show(
									"both functions use the radial factor",
									ByArith(positive, inside))
							})
						c.Otherwise(
							"the angle lies outside the full turn",
							func(d *Argument, outside Fact) {
								d.Show(
									"both functions vanish",
									ByArith(positive, outside))
							})
					}))
				cut := b.TermAs[Fun[Real, Real]]("«angularRestriction»(f, r)")
				b.Show(
					"move the radial factor through the signed integral and pass to Lebesgue measure",
					By(
						positive,
						weighted,
						lineMeasure,
						angular,
						measure_integral.IntegralScale.At(line, borel, mass, cut, r),
						At(borelIntegral, cut)))
			})
		a.Otherwise(
			"the radius is outside the positive half-line",
			func(b *Argument, nonpositive Fact) {
				zero := b.Have(
					"the weighted angular section is identically zero",
					"(λa:real. «weightedPolar»(f, (r, a))) = (λa:real. &0)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Real]("a")
						c.Show(
							"the radial restriction excludes this radius",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(nonpositive))
					}))
				b.Show(
					"the inner signed integral vanishes",
					By(nonpositive, zero, measure_integral.IntegralZero.At(line, borel, mass)))
			})
	})
}

func polarSignedIteration(
	ctx *Script,
	lineFinite Fact,
	signedPolar, borelIntegral, sectionMeasurable, radialSection *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real).",
		Hypotheses: []string{
			"real_integrable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «pairMass», f)",
		},
		Conclusion: "«pairSigned»(f) = lebesgue_integral(«radialIntegral»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real], integrable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		pairMass := a.TermAs[Fun[Set[polarPair], ExtendedNonnegReal]]("«pairMass»")
		weighted := a.TermAs[Fun[polarPair, Real]]("«weightedPolar»(f)")
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		curry := a.TermAs[Fun[Real, Fun[Real, Real]]]("λr a:real. «weightedPolar»(f, (r, a))")
		inner := a.TermAs[Fun[Real, Real]]("λr:real. «lineSigned»(λa:real. «weightedPolar»(f, (r, a)))")
		weightedIntegral := a.Conjuncts(
			GroupPremises(integrable, At(signedPolar, f)),
			"integrability of the polar weight",
			"equality of the signed integrals")
		uncurrying := a.Have(
			"the curried integrand reads as the polar weight on every pair",
			"(λp:prod(real, real). «weightedPolar»(f, (fst(p), snd(p)))) = «weightedPolar»(f)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[polarPair]("p")
				b.Show(
					"the two projections reconstruct the pair",
					By(pairs.PairEta))
			}))
		iterated := a.Have(
			"Fubini integrates in angle first, then radius",
			"«pairSigned»(«weightedPolar»(f)) = "+
				"«lineSigned»(λr:real. «lineSigned»(λa:real. «weightedPolar»(f, (r, a))))",
			By(
				uncurrying,
				weightedIntegral[0],
				lineFinite,
				product_measure.ProductIntegral.At(line, borel, mass, line, borel, mass, curry)))
		outerBorel := a.Have(
			"the signed inner integral is Borel as a function of radius",
			"real_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    λr:real. «lineSigned»(λa:real. «weightedPolar»(f, (r, a))))",
			By(
				weightedIntegral[0],
				measure_integral.RealIntegrableDef.At(carrier, events, pairMass, weighted),
				At(sectionMeasurable, weighted)))
		radialReading := a.Have(
			"the outer integrand is the area-weighted angular integral",
			"(λr:real. «lineSigned»(λa:real. «weightedPolar»(f, (r, a)))) = «radialIntegral»(f)",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				b.Show(
					"read the angular integral on this radius",
					By(
						integrable,
						measure_integral.RealIntegrableDef.At(carrier, events, pairMass, f),
						At(radialSection, f, r)))
			}))
		a.Show(
			"combine the signed coordinate identity with the iterated Lebesgue integral",
			By(weightedIntegral[1], iterated, outerBorel, At(borelIntegral, inner), radialReading))
	})
}

func polarWeightCommutation(ctx *Script) *GoalStackNode {
	pointwise := ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real). ∀p:prod(real, real).",
		Conclusion: "«weightedPolar»(λq:prod(real, real). -f(q), p) = -«weightedPolar»(f, p) ∧ " +
			"«weightedPolar»(λq:prod(real, real). |f(q)|, p) = |«weightedPolar»(f, p)| ∧ " +
			"extended_of_real(«weightedPolar»(f, p)) = " +
			"COND(&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧, extended_of_real(fst(p) * f(«polarArgument»(p))), &0)",
	}, func(a *Argument, f *Arrow[polarPair, Real], p *Expr[polarPair]) {
		radius := a.TermAs[Real]("fst(p)")
		a.Cases(a.Term("&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧"))
		a.When(
			"the weight uses a positive radius in the full turn",
			func(b *Argument, inside Fact) {
				b.Do(SplitConjAll(
					Case(
						"multiplication by the radius commutes with negation",
						ByArith(inside)),
					Case(
						"the absolute value leaves the positive radius fixed",
						ByArith(inside, real_sgn_abs.AbsMul, real_sgn_abs.AbsFixedIffNonneg.At(radius))),
					Case(
						"take the extended value after multiplication",
						By(inside)),
				))
			})
		a.Otherwise(
			"the weight vanishes outside the radial and angular ranges",
			func(b *Argument, outside Fact) {
				b.Do(SplitConjAll(
					Case(
						"the negative of zero is zero",
						ByArith(outside)),
					Case(
						"the absolute value of zero is zero",
						By(outside, real_sgn_abs.AbsOfZero)),
					Case(
						"the real zero maps to the extended zero",
						By(outside, extended_nonneg_real.OfRealNeg.At(b.TermAs[Real]("&0")))),
				))
			})
	})
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real).",
		Conclusion: "«weightedPolar»(λp:prod(real, real). -f(p)) = " +
			"(λp:prod(real, real). -«weightedPolar»(f, p)) ∧ " +
			"«weightedPolar»(λp:prod(real, real). |f(p)|) = (λp:prod(real, real). |«weightedPolar»(f, p)|) ∧ " +
			"(λp:prod(real, real). extended_of_real(«weightedPolar»(f, p))) = " +
			"(λp:prod(real, real). " +
			"    COND(&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧, " +
			"        extended_of_real(fst(p) * f(«polarArgument»(p))), " +
			"        &0))",
	}, func(a *Argument, f *Arrow[polarPair, Real]) {
		a.Do(Funext(), SplitConjAll(
			Case(
				"the weight commutes with negation",
				Derive(func(b *Argument) {
					p := b.FixAs[polarPair]("p")
					b.Show(
						"read the pointwise negation",
						By(At(pointwise, f, p)))
				})),
			Case(
				"the weight commutes with absolute value",
				Derive(func(b *Argument) {
					p := b.FixAs[polarPair]("p")
					b.Show(
						"read the pointwise absolute value",
						By(At(pointwise, f, p)))
				})),
			Case(
				"the extended value has the same restriction",
				Derive(func(b *Argument) {
					p := b.FixAs[polarPair]("p")
					b.Show(
						"read the pointwise extended value",
						By(At(pointwise, f, p)))
				})),
		))
	})
}

func polarSignedPair(
	ctx *Script,
	pairSigma Fact,
	weightCommutation, weightedPolarMeasurable, nonnegativePolar *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real).",
		Hypotheses: []string{
			"real_integrable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «pairMass», f)",
		},
		Conclusion: "real_integrable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
			"    «pairEvents», " +
			"    «pairMass», " +
			"    «weightedPolar»(f)) ∧ " +
			"«pairSigned»(f) = «pairSigned»(«weightedPolar»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real], integrable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		mass := a.TermAs[Fun[Set[polarPair], ExtendedNonnegReal]]("«pairMass»")
		weighted := a.TermAs[Fun[polarPair, Real]]("«weightedPolar»(f)")
		absolute := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). |f(p)|")
		negative := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). -f(p)")
		measurable := a.Have(
			"the original integrand is Borel measurable",
			"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», f)",
			By(integrable, measure_integral.RealIntegrableDef.At(carrier, events, mass, f)))
		measurableWeight := a.Have(
			"the weighted integrand is Borel measurable",
			"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», «weightedPolar»(f))",
			By(measurable, At(weightedPolarMeasurable, f)))
		measurableAbsolute := a.Have(
			"absolute value preserves measurability",
			"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», λp:prod(real, real). |f(p)|)",
			By(pairSigma, measurable, measurable_function.RealMeasurableAbs.At(carrier, events, f)))
		measurableNegative := a.Have(
			"negation preserves measurability",
			"real_measurable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), «pairEvents», λp:prod(real, real). -f(p))",
			By(pairSigma, measurable, measurable_function.RealMeasurableNeg.At(carrier, events, f)))
		weights := a.Conjuncts(
			At(weightCommutation, f),
			"negation under the weight",
			"absolute value under the weight",
			"the weight read as an extended real")
		absoluteWeighted := a.Have(
			"apply the nonnegative formula to the absolute value",
			"«pairIntegral»(λp:prod(real, real). extended_of_real(|f(p)|)) = "+
				"«pairIntegral»( "+
				"    λp:prod(real, real). extended_of_real(«weightedPolar»(λq:prod(real, real). |f(q)|, p)))",
			By(measurableAbsolute, At(nonnegativePolar, absolute)))
		absoluteReading := a.Have(
			"move the absolute value outside the polar weight",
			"(λp:prod(real, real). extended_of_real(«weightedPolar»(λq:prod(real, real). |f(q)|, p))) = "+
				"(λp:prod(real, real). extended_of_real(|«weightedPolar»(f, p)|))",
			By(weights[1]))
		absoluteIntegral := a.Have(
			"the absolute integrals coincide",
			"«pairIntegral»(λp:prod(real, real). extended_of_real(|f(p)|)) = "+
				"«pairIntegral»(λp:prod(real, real). extended_of_real(|«weightedPolar»(f, p)|))",
			By(absoluteWeighted, absoluteReading))
		positiveIntegral := a.Have(
			"the positive parts have the same integral",
			"«pairIntegral»(λp:prod(real, real). extended_of_real(f(p))) = "+
				"«pairIntegral»(λp:prod(real, real). extended_of_real(«weightedPolar»(f, p)))",
			By(measurable, At(nonnegativePolar, f)))
		negativeWeighted := a.Have(
			"apply the nonnegative formula to the negative of the integrand",
			"«pairIntegral»(λp:prod(real, real). extended_of_real(-f(p))) = "+
				"«pairIntegral»( "+
				"    λp:prod(real, real). extended_of_real(«weightedPolar»(λq:prod(real, real). -f(q), p)))",
			By(measurableNegative, At(nonnegativePolar, negative)))
		negativeReading := a.Have(
			"move negation outside the polar weight",
			"(λp:prod(real, real). extended_of_real(«weightedPolar»(λq:prod(real, real). -f(q), p))) = "+
				"(λp:prod(real, real). extended_of_real(-«weightedPolar»(f, p)))",
			By(weights[0]))
		negativeIntegral := a.Have(
			"the negative parts have the same integral",
			"«pairIntegral»(λp:prod(real, real). extended_of_real(-f(p))) = "+
				"«pairIntegral»(λp:prod(real, real). extended_of_real(-«weightedPolar»(f, p)))",
			By(negativeWeighted, negativeReading))
		a.Do(SplitConj(
			Case(
				"absolute integrability transfers to the weighted integrand",
				By(
					integrable,
					measurableWeight,
					absoluteIntegral,
					measure_integral.RealIntegrableDef.At(carrier, events, mass, f),
					measure_integral.RealIntegrableDef.At(carrier, events, mass, weighted))),
			Case(
				"subtracting the equal nonnegative integrals gives the signed identity",
				By(
					positiveIntegral,
					negativeIntegral,
					measure_integral.RealIntegralDef.At(carrier, events, mass, f),
					measure_integral.RealIntegralDef.At(carrier, events, mass, weighted))),
		))
	})
}

// polarPlaneIntegralTransfer — the embedding of ℝ × ℝ into the plane carries
// the product of the two Borel line measures to planar Lebesgue measure
// (PlanarLineProduct), so a planar integral is the integral over pairs of
// the integrand read through the embedding; pairMeasure says the product is
// a measure.
func polarPlaneIntegralTransfer(ctx *Script, pairMeasure Fact) *GoalStackNode {
	type pair = Prod[Real, Real]
	type vector = Fun[Nat, Real]
	return ctx.Lemma(Statement{
		Binders:    "∀f:((num → real) → real).",
		Hypotheses: []string{"real_integrable(«planarSpace», «planarEvents», product_lebesgue(2), f)"},
		Conclusion: "real_integrable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
			"    «pairEvents», " +
			"    «pairMass», " +
			"    λp:prod(real, real). f(«embed»(p))) ∧ " +
			"measure_integral(«planarSpace», «planarEvents», product_lebesgue(2), f) = " +
			"measure_integral(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), " +
			"    «pairEvents», " +
			"    «pairMass», " +
			"    λp:prod(real, real). f(«embed»(p)))",
	}, func(a *Argument, f *Arrow[vector, Real], integrable Fact) {
		pairs := a.TermAs[Set[pair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[pair]]]("«pairEvents»")
		pairMass := a.TermAs[Fun[Set[pair], ExtendedNonnegReal]]("«pairMass»")
		space := a.TermAs[Set[vector]]("«planarSpace»")
		planeEvents := a.TermAs[Set[Set[vector]]]("«planarEvents»")
		planeMass := a.TermAs[Fun[Set[vector], ExtendedNonnegReal]]("product_lebesgue(2)")
		embed := a.TermAs[Fun[pair, vector]]("«embed»")
		a.Show(
			"transfer integrability and the signed integral along the coordinate pairing",
			By(
				pairMeasure,
				ProductLebesgueMeasureOn.At(a.TermAs[Nat]("2")),
				PlanarLineProduct,
				integrable,
				measure_integral.RealIntegrableDef.At(space, planeEvents, planeMass, f),
				measure_integral.RealIntegralPushforward.At(
					pairs, events, pairMass, space, planeEvents, planeMass, embed, f)))
	})
}

func polarShearSection(ctx *Script, affine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real). ∀x:real.",
		Hypotheses: []string{
			"x ≠ &0",
			"extended_measurable(𝕌, borel_sets(real_topology), λt:real. «embedPositive»(f, (x, t)))",
		},
		Conclusion: "«firstIntegral»(«embedPositive»(f), x) = «firstIntegral»(«shearedKernel»(f), x)",
	}, func(a *Argument, f *Arrow[polarPair, Real], x *Expr[Real], nonzero, measurable Fact) {
		a.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
		h := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λt:real. extended_of_real(f((x, t)))")
		changed := a.Have(
			"substitute y = x·u at the fixed nonzero first coordinate",
			"«lineIntegral»(λt:real. extended_of_real(f((x, t)))) = "+
				"«lineIntegral»(λu:real. extended_of_real(|x|) * extended_of_real(f((x, x * u))))",
			ByArith(nonzero, measurable, At(affine, x, a.TermAs[Real]("&0"), h)))
		weight := a.Have(
			"absorb the nonnegative absolute factor into the embedding",
			"(λu:real. extended_of_real(|x|) * extended_of_real(f((x, x * u)))) = "+
				"(λu:real. extended_of_real(|x| * f((x, x * u))))",
			By(real_sgn_abs.AbsNonneg.At(x), extended_nonneg_real.OfRealMul))
		a.Show(
			"read the resulting slope section",
			By(changed, weight))
	})
}

func polarSlopeRadialSection(
	ctx *Script,
	slope polarSlopeFacts,
	affine *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real). ∀u:real.",
		Hypotheses: []string{
			"extended_measurable(𝕌, borel_sets(real_topology), λx:real. «shearedKernel»(f, (x, u)))",
		},
		Conclusion: "«secondIntegral»(«shearedKernel»(f), u) = «secondIntegral»(«slopeKernel»(f), u)",
	}, func(a *Argument, f *Arrow[polarPair, Real], u *Expr[Real], measurable Fact) {
		c := a.TermAs[Real]("cos(arctan(u))")
		positive := a.Have(
			"the cosine of the chart angle is positive",
			"&0 < cos(arctan(u))",
			By(At(slope.positiveCosine, u)))
		nonzero := a.Have(
			"the radial scaling is nonzero",
			"cos(arctan(u)) ≠ &0",
			ByArith(positive))
		h := a.TermAs[Fun[Real, ExtendedNonnegReal]]("λx:real. extended_of_real(|x| * f((x, x * u)))")
		a.Do(measurable.Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
		scaled := a.Have(
			"substitute the signed radial coordinate x = r·cos(arctan(u))",
			"«lineIntegral»(λx:real. extended_of_real(|x| * f((x, x * u)))) = "+
				"«lineIntegral»(λr:real. "+
				"        extended_of_real(|cos(arctan(u))|) * "+
				"        extended_of_real( "+
				"            |cos(arctan(u)) * r| * f((cos(arctan(u)) * r, (cos(arctan(u)) * r) * u))))",
			ByArith(nonzero, measurable, At(affine, c, a.TermAs[Real]("&0"), h)))
		radial := a.Have(
			"the absolute value factors give the absolute radius times the squared cosine",
			"(λr:real. "+
				"    extended_of_real(|cos(arctan(u))|) * "+
				"    extended_of_real( "+
				"        |cos(arctan(u)) * r| * f((cos(arctan(u)) * r, (cos(arctan(u)) * r) * u)))) = "+
				"(λr:real. "+
				"    extended_of_real( "+
				"        |r| * (cos(arctan(u)) * cos(arctan(u))) * f((r * cos(arctan(u)), r * sin(arctan(u))))))",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				abs := b.Have(
					"positive cosine factors come out of the absolute values",
					"|cos(arctan(u))| = cos(arctan(u)) ∧ |cos(arctan(u)) * r| = cos(arctan(u)) * |r|",
					ByArith(positive, real_sgn_abs.AbsFixedIffNonneg.At(c), real_sgn_abs.AbsMul.At(c, r)))
				ordinate := b.Have(
					"slope times abscissa equals the sine component",
					"(cos(arctan(u)) * r) * u = r * sin(arctan(u))",
					Simp(Fwd(slope.sineSlope)),
					ByArith())
				factor := b.Have(
					"the real weighted expressions coincide",
					"|cos(arctan(u))| * (|cos(arctan(u)) * r| * f((cos(arctan(u)) * r, (cos(arctan(u)) * r) * u))) = "+
						"|r| * (cos(arctan(u)) * cos(arctan(u))) * f((r * cos(arctan(u)), r * sin(arctan(u))))",
					ByArith(abs, ordinate))
				b.Show(
					"take the nonnegative embedding of the real weighted expression",
					By(factor, real_sgn_abs.AbsNonneg.At(c), extended_nonneg_real.OfRealMul))
			}))
		a.Show(
			"identify the rescaled integrand with the radial-slope kernel",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(scaled, radial))
	})
}

func polarSlopeAngleSection(
	ctx *Script,
	slope polarSlopeFacts,
	slopeSubstitute *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real). ∀r:real.",
		Hypotheses: []string{
			"extended_measurable(𝕌, borel_sets(real_topology), λa:real. «signedPolarKernel»(f, (r, a)))",
		},
		Conclusion: "«firstIntegral»(«slopeKernel»(f), r) = «firstIntegral»(«openChartKernel»(f), r)",
	}, func(a *Argument, f *Arrow[polarPair, Real], r *Expr[Real], measurable Fact) {
		a.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
		a.Do(measurable.Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
		section := a.TermAs[Fun[Real, ExtendedNonnegReal]](
			"λa:real. extended_of_real(|r| * f((r * cos(a), r * sin(a))))")
		slopeSubstitution := a.Have(
			"integrating with the slope density is integrating over the chart angle",
			"«lineIntegral»(λu:real. "+
				"        «slopeDensity»(u) * "+
				"        extended_of_real(|r| * f((r * cos(arctan(u)), r * sin(arctan(u)))))) = "+
				"«cutIntegral»(«arctanRange», λa:real. extended_of_real(|r| * f((r * cos(a), r * sin(a)))))",
			By(measurable, At(slopeSubstitute, section)))
		weight := a.Have(
			"the square of the cosine gives the slope density",
			"(λu:real. "+
				"    extended_of_real(|r| * "+
				"        (cos(arctan(u)) * cos(arctan(u))) * "+
				"        f((r * cos(arctan(u)), r * sin(arctan(u)))))) = "+
				"(λu:real. "+
				"    «slopeDensity»(u) * extended_of_real(|r| * f((r * cos(arctan(u)), r * sin(arctan(u))))))",
			Funext(),
			Derive(func(b *Argument) {
				u := b.FixAs[Real]("u")
				b.Do(Simp(Fwd(slope.cosineWeight)))
				factor := b.Have(
					"commute the nonnegative slope factor to the front",
					"|r| * «slopeWeight»(u) * f((r * cos(arctan(u)), r * sin(arctan(u)))) = "+
						"«slopeWeight»(u) * (|r| * f((r * cos(arctan(u)), r * sin(arctan(u)))))",
					ByArith())
				b.Show(
					"the nonnegative factor multiplies through the embedding",
					By(factor, At(slope.weightNonnegative, u), extended_nonneg_real.OfRealMul))
			}))
		a.Show(
			"read the angular chart integral at the fixed radius",
			By(slopeSubstitution, weight))
	})
}

func polarOpenChart(
	ctx *Script,
	tonelli, sections, shear, radial, angular, ignoreOnePoint, kernelMeasurable *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairIntegral»(«embedPositive»(f)) = «pairIntegral»(«openChartKernel»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measured Fact) {
		product := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«embedPositive»(f)")
		shearKernel := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«shearedKernel»(f)")
		slopeKernel := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«slopeKernel»(f)")
		angleKernel := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«signedPolarKernel»(f)")
		chartKernel := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«openChartKernel»(f)")
		kernels := a.Have(
			"the nonnegative coordinate kernels are all measurable",
			"«pairExtended»(«embedPositive»(f)) ∧ "+
				"«pairExtended»(«shearedKernel»(f)) ∧ "+
				"«pairExtended»(«slopeKernel»(f)) ∧ "+
				"«pairExtended»(«signedPolarKernel»(f)) ∧ "+
				"«pairExtended»(«openChartKernel»(f))",
			By(measured, At(kernelMeasurable, f)))
		cartesian := a.Have(
			"integrate first in the second Cartesian coordinate",
			"«pairIntegral»(«embedPositive»(f)) = «lineIntegral»(«firstIntegral»(«embedPositive»(f)))",
			By(kernels, At(tonelli, product)))
		sectionShear := a.Have(
			"for each nonzero first coordinate the two section integrals agree",
			"∀x:real. x ≠ &0 ⇒ «firstIntegral»(«embedPositive»(f), x) = «firstIntegral»(«shearedKernel»(f), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				nonzero := b.Assume()
				b.Show(
					"use the affine slope substitution on this section",
					By(nonzero, kernels, At(sections, product, x), At(shear, f, x)))
			}))
		sheared := a.Have(
			"the exceptional first coordinate has zero measure",
			"«lineIntegral»(«firstIntegral»(«embedPositive»(f))) = "+
				"«lineIntegral»(«firstIntegral»(«shearedKernel»(f)))",
			By(
				sectionShear,
				At(ignoreOnePoint, a.TermAs[Real]("&0"),
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«firstIntegral»(«embedPositive»(f))"),
					a.TermAs[Fun[Real, ExtendedNonnegReal]]("«firstIntegral»(«shearedKernel»(f))"))))
		swapAtShear := a.Have(
			"integrate the sheared kernel first in its radial coordinate",
			"«lineIntegral»(«firstIntegral»(«shearedKernel»(f))) = "+
				"«lineIntegral»(«secondIntegral»(«shearedKernel»(f)))",
			By(kernels, At(tonelli, shearKernel)))
		radialSections := a.Have(
			"scaling by the chart cosine changes the radial sections",
			"«secondIntegral»(«shearedKernel»(f)) = «secondIntegral»(«slopeKernel»(f))",
			Funext(),
			Derive(func(b *Argument) {
				u := b.FixAs[Real]("u")
				b.Show(
					"substitute the signed radius at this slope",
					By(kernels, At(sections, shearKernel, u), At(radial, f, u)))
			}))
		swapAtSlope := a.Have(
			"return to an outer radial integral",
			"«lineIntegral»(«secondIntegral»(«slopeKernel»(f))) = "+
				"«lineIntegral»(«firstIntegral»(«slopeKernel»(f)))",
			By(kernels, At(tonelli, slopeKernel)))
		angleSections := a.Have(
			"the slope-density integral becomes the integral over the open angular chart",
			"«firstIntegral»(«slopeKernel»(f)) = «firstIntegral»(«openChartKernel»(f))",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				b.Show(
					"apply the tangent change of variables on this radial section",
					By(kernels, At(sections, angleKernel, r), At(angular, f, r)))
			}))
		chart := a.Have(
			"the chart section integrals give the product integral",
			"«lineIntegral»(«firstIntegral»(«openChartKernel»(f))) = «pairIntegral»(«openChartKernel»(f))",
			By(kernels, At(tonelli, chartKernel)))
		a.Show(
			"combine the two affine substitutions, Tonelli, and the angular chart",
			By(cartesian, sheared, swapAtShear, radialSections, swapAtSlope, angleSections, chart))
	})
}

func polarRadialRays(ctx *Script) *GoalStackNode {
	return ctx.Lemma("«positiveRadii» ∈ borel_sets(real_topology) ∧ "+
		"«negativeRadii» ∈ borel_sets(real_topology)",
		func(a *Argument) {
			zero := a.TermAs[Real]("&0")
			a.Show(
				"both open radial rays are Borel",
				BySets(
					borel_space.BorelSigmaAlgebra,
					real_topology.RayAboveOpen.At(zero),
					real_topology.RayBelowOpen.At(zero)))
		})
}

func polarRadialReflection(
	ctx *Script,
	lineMeasure Fact,
	rays, ignoreOnePoint, unitAffineIntegral *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀h:(real → extended_nonneg_real).",
		Hypotheses: []string{"extended_measurable(𝕌, borel_sets(real_topology), h)"},
		Conclusion: "«lineIntegral»(h) = " +
			"«cutIntegral»(«positiveRadii», h) + «cutIntegral»(«positiveRadii», «reflectedRadius»(h))",
	}, func(a *Argument, h *Arrow[Real, ExtendedNonnegReal], measurable Fact) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		positive := a.TermAs[Set[Real]]("«positiveRadii»")
		negative := a.TermAs[Set[Real]]("«negativeRadii»")
		positiveCut := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(«positiveRadii», h)")
		negativeCut := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«cutNonnegative»(«negativeRadii», h)")
		sum := a.TermAs[Fun[Real, ExtendedNonnegReal]](
			"λr:real. «cutNonnegative»(«positiveRadii», h, r) + «cutNonnegative»(«negativeRadii», h, r)")
		cutMeasurable := a.Have(
			"the two radial cuts are measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), «cutNonnegative»(«positiveRadii», h)) ∧ "+
				"extended_measurable(𝕌, borel_sets(real_topology), «cutNonnegative»(«negativeRadii», h))",
			By(
				measurable,
				rays,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, positive, h),
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, negative, h)))
		cutFacts := a.Conjuncts(
			cutMeasurable,
			"positive radial cut",
			"negative radial cut")
		agreement := a.Have(
			"the two cuts add to the original function away from zero",
			Statement{
				Binders:    "∀r:real.",
				Hypotheses: []string{"r ≠ &0"},
				Conclusion: "h(r) = " +
					"«cutNonnegative»(«positiveRadii», h, r) + «cutNonnegative»(«negativeRadii», h, r)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				nonzero := b.Assume()
				opposite := b.Have(
					"exactly one of the rays contains the radius",
					"(&0 < r ∨ r < &0) ∧ ¬(&0 < r ∧ r < &0)",
					ByArith(nonzero))
				b.Show(
					"the other cut contributes zero",
					BySets(opposite, extended_nonneg_real.AddZero, extended_nonneg_real.AddComm))
			}))
		split := a.Have(
			"discard the null origin and add the radial integrals",
			"«lineIntegral»(h) = «cutIntegral»(«positiveRadii», h) + «cutIntegral»(«negativeRadii», h)",
			By(
				agreement,
				At(ignoreOnePoint, a.TermAs[Real]("&0"), h, sum),
				cutFacts[0],
				cutFacts[1],
				lineMeasure,
				nonneg_integral.NonnegIntegralAdd.At(line, borel, mass, positiveCut, negativeCut)))
		pullback := a.Have(
			"reflection turns the negative cut into a positive cut",
			"«reflectedRadius»(«cutNonnegative»(«negativeRadii», h)) = "+
				"«cutNonnegative»(«positiveRadii», «reflectedRadius»(h))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				ray := b.Have(
					"reflection interchanges the strict inequalities",
					"-r < &0 ⇔ &0 < r",
					ByArith())
				b.Show(
					"the cuts choose equal values",
					BySets(ray))
			}))
		unitSlope := a.Have(
			"the reflection has unit absolute slope",
			"|-&1| = &1",
			ByArith())
		affineReflection := a.Have(
			"the unit affine rule gives an integral over the affine reflection",
			"«cutIntegral»(«negativeRadii», h) = "+
				"«lineIntegral»(λr:real. «cutNonnegative»(«negativeRadii», h, «affine»(-&1, &0, r)))",
			By(
				cutFacts[1],
				unitSlope,
				At(unitAffineIntegral, a.TermAs[Real]("-&1"), a.TermAs[Real]("&0"), negativeCut)))
		reflectedCut := a.Have(
			"the affine reflection changes the sign of the radius",
			"(λr:real. «cutNonnegative»(«negativeRadii», h, «affine»(-&1, &0, r))) = "+
				"«reflectedRadius»(«cutNonnegative»(«negativeRadii», h))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				reading := b.Have(
					"simplify the reflection",
					"«affine»(-&1, &0, r) = -r",
					ByArith())
				b.Show(
					"evaluate the cut at the same reflected radius",
					By(reading))
			}))
		reflection := a.Have(
			"reflection preserves the integral of the negative cut",
			"«cutIntegral»(«negativeRadii», h) = "+
				"«lineIntegral»(«reflectedRadius»(«cutNonnegative»(«negativeRadii», h)))",
			By(affineReflection, reflectedCut))
		a.Show(
			"both terms now have positive radius",
			By(split, pullback, reflection))
	})
}

func polarJoinAngles(
	ctx *Script,
	sectionMaps, angleMerge *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k:(prod(real, real) → extended_nonneg_real). ∀r:real.",
		Hypotheses: []string{
			"«pairExtended»(k)",
			"∀s a:real. k((-s, a)) = k((s, a + π))",
			"∀s a:real. k((s, a + &2 * π)) = k((s, a))",
		},
		Conclusion: "«cutIntegral»(«arctanRange», «angularSlice»(k, r)) + " +
			"«cutIntegral»(«arctanRange», «angularSlice»(k, -r)) = " +
			"«cutIntegral»(⟦&0, &2 * π⟧, «angularSlice»(k, r))",
	}, func(
		a *Argument,
		k *Arrow[polarPair, ExtendedNonnegReal],
		r *Expr[Real],
		measurable, halfTurn, fullTurn Fact,
	) {
		section := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«angularSlice»(k, r)")
		sectionMeasurable := a.Have(
			"the angular section at the given radius is measurable",
			"extended_measurable(𝕌, borel_sets(real_topology), «angularSlice»(k, r))",
			By(measurable, At(sectionMaps, k, r)))
		periodic := a.Have(
			"the section has period two pi",
			"∀a:real. «angularSlice»(k, r, a + &2 * π) = «angularSlice»(k, r, a)",
			By(fullTurn))
		flip := a.Have(
			"changing the sign of the radius shifts the angle by pi",
			"«angularSlice»(k, -r) = (λa:real. «angularSlice»(k, r, a + π))",
			Funext(),
			Derive(func(b *Argument) {
				angle := b.FixAs[Real]("a")
				b.Show(
					"use the half-turn identity",
					By(At(halfTurn, r, angle)))
			}))
		merged := a.Have(
			"the two shifted half-circle integrals form the full turn",
			"«cutIntegral»(«arctanRange», «angularSlice»(k, r)) + "+
				"«cutIntegral»(«arctanRange», λa:real. «angularSlice»(k, r, a + π)) = "+
				"«cutIntegral»(⟦&0, &2 * π⟧, «angularSlice»(k, r))",
			By(sectionMeasurable, periodic, At(angleMerge, section)))
		a.Show(
			"read the shifted term at the reflected radius",
			By(flip, merged))
	})
}

func polarFoldRadii(
	ctx *Script,
	lineMeasure Fact,
	rays, reflection, joinAngles, tonelli, compose, affineMap *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k:(prod(real, real) → extended_nonneg_real).",
		Hypotheses: []string{
			"«pairExtended»(k)",
			"«pairExtended»(«halfChart»(k))",
			"∀r a:real. k((-r, a)) = k((r, a + π))",
			"∀r a:real. k((r, a + &2 * π)) = k((r, a))",
		},
		Conclusion: "«lineIntegral»(«firstIntegral»(«halfChart»(k))) = " +
			"«lineIntegral»(«firstIntegral»(«fullChart»(k)))",
	}, func(
		a *Argument,
		k *Arrow[polarPair, ExtendedNonnegReal],
		measurable, maskedMeasurable, halfTurn, fullTurn Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		mass := a.TermAs[Fun[Set[Real], ExtendedNonnegReal]]("lebesgue_outer_measure")
		positive := a.TermAs[Set[Real]]("«positiveRadii»")
		open := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«halfChart»(k)")
		inner := a.TermAs[Fun[Real, ExtendedNonnegReal]]("«firstIntegral»(«halfChart»(k))")
		reflected := a.TermAs[Fun[Real, ExtendedNonnegReal]](
			"«reflectedRadius»(«firstIntegral»(«halfChart»(k)))")
		posCut := a.TermAs[Fun[Real, ExtendedNonnegReal]](
			"«cutNonnegative»(«positiveRadii», «firstIntegral»(«halfChart»(k)))")
		refCut := a.TermAs[Fun[Real, ExtendedNonnegReal]](
			"«cutNonnegative»(«positiveRadii», «reflectedRadius»(«firstIntegral»(«halfChart»(k))))")
		innerMeasurable := a.Have(
			"Tonelli gives a measurable inner angular integral",
			"extended_measurable(𝕌, borel_sets(real_topology), «firstIntegral»(«halfChart»(k)))",
			By(maskedMeasurable, At(tonelli, open)))
		negativeAffine := a.Have(
			"the affine map with factor minus one is reflection",
			"«affine»(-&1, &0) = (λr:real. -r)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Real]("r")
				b.Show(
					"simplify the affine expression",
					ByArith())
			}))
		negativeMap := a.Have(
			"reflection is a measurable affine map",
			"measurable_map(𝕌, borel_sets(real_topology), 𝕌, borel_sets(real_topology), λr:real. -r)",
			By(negativeAffine, At(affineMap, a.TermAs[Real]("-&1"), a.TermAs[Real]("&0"))))
		reflectedMeasurable := a.Have(
			"the reflected inner integral is measurable",
			"extended_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    «reflectedRadius»(«firstIntegral»(«halfChart»(k))))",
			By(innerMeasurable, negativeMap, At(compose, a.TermAs[Fun[Real, Real]]("λr:real. -r"), inner)))
		cuts := a.Have(
			"the two positive-radius restrictions remain measurable",
			"extended_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    «cutNonnegative»(«positiveRadii», «firstIntegral»(«halfChart»(k)))) ∧ "+
				"extended_measurable(𝕌, "+
				"    borel_sets(real_topology), "+
				"    «cutNonnegative»(«positiveRadii», «reflectedRadius»(«firstIntegral»(«halfChart»(k)))))",
			By(
				innerMeasurable,
				reflectedMeasurable,
				rays,
				borel_function.LineBorelSigmaAlgebra,
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, positive, inner),
				measurable_function.ExtendedMeasurableOnEvent.At(line, borel, positive, reflected)))
		cutFacts := a.Conjuncts(
			cuts,
			"original radial restriction",
			"reflected radial restriction")
		folded := a.Have(
			"the two angular contributions equal the full-turn section at positive radius",
			"(λr:real. "+
				"    «cutNonnegative»(«positiveRadii», «firstIntegral»(«halfChart»(k)), r) + "+
				"    «cutNonnegative»(«positiveRadii», «reflectedRadius»(«firstIntegral»(«halfChart»(k))), r)) = "+
				"«firstIntegral»(«fullChart»(k))",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				b.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
				b.Cases(b.Term("&0 < r"))
				b.When(
					"both half-circle contributions are present",
					func(c *Argument, inside Fact) {
						full := c.Have(
							"on this radius the full chart uses the full angular interval",
							"(λa:real. COND(&0 < r ∧ a ∈ ⟦&0, &2 * π⟧, k((r, a)), &0)) = "+
								"«cutNonnegative»(⟦&0, &2 * π⟧, «angularSlice»(k, r))",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Real]("a")
								d.Show(
									"read the angular condition",
									BySets(inside))
							}))
						c.Show(
							"merge the half circles into one turn",
							BySets(inside, full, measurable, halfTurn, fullTurn, At(joinAngles, k, r)))
					})
				b.Otherwise(
					"a nonpositive radius lies outside the full chart",
					func(c *Argument, outside Fact) {
						zero := c.Have(
							"the full angular section vanishes",
							"(λa:real. COND(&0 < r ∧ a ∈ ⟦&0, &2 * π⟧, k((r, a)), &0)) = (λa:real. &0)",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Real]("a")
								d.Show(
									"the positive radius condition fails",
									By(outside))
							}))
						c.Show(
							"all three angular contributions vanish",
							BySets(
								outside,
								zero,
								lineMeasure,
								nonneg_integral.NonnegIntegralZero.At(line, borel, mass),
								extended_nonneg_real.AddZero))
					})
			}))
		joined := a.Have(
			"adding the restricted functions adds their nonnegative integrals",
			"«lineIntegral»(«firstIntegral»(«fullChart»(k))) = "+
				"«cutIntegral»(«positiveRadii», «firstIntegral»(«halfChart»(k))) + "+
				"«cutIntegral»(«positiveRadii», «reflectedRadius»(«firstIntegral»(«halfChart»(k))))",
			By(
				folded,
				cutFacts[0],
				cutFacts[1],
				lineMeasure,
				nonneg_integral.NonnegIntegralAdd.At(line, borel, mass, posCut, refCut)))
		a.Show(
			"the two descriptions have the same positive-radius integral",
			By(innerMeasurable, joined, At(reflection, inner)))
	})
}

func polarSignedRadiusSymmetry(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(prod(real, real) → real).",
		Conclusion: "(∀r a:real. «signedPolarKernel»(f, (-r, a)) = «signedPolarKernel»(f, (r, a + π))) ∧ " +
			"(∀r a:real. «signedPolarKernel»(f, (r, a + &2 * π)) = «signedPolarKernel»(f, (r, a)))",
	}, func(a *Argument, f *Arrow[polarPair, Real]) {
		a.Do(SplitConj(
			Case(
				"change the sign of the radius by a half turn",
				Derive(func(b *Argument) {
					b.FixAs[Real]("r")
					b.FixAs[Real]("a")
					b.Show(
						"half a turn negates both trigonometric coordinates",
						Simp(
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(real_trigonometry.CosAddPi),
							Fwd(real_trigonometry.SinAddPi),
							Fwd(real_sgn_abs.AbsEven)),
						ByArith())
				})),
			Case(
				"a full turn leaves the kernel fixed",
				Derive(func(b *Argument) {
					b.FixAs[Real]("r")
					b.FixAs[Real]("a")
					b.Show(
						"the sine and cosine have period two pi",
						By(pairs.Fst, pairs.Snd, real_trigonometry.CosPeriodic, real_trigonometry.SinPeriodic))
				})),
		))
	})
}

func polarPositiveRadiusWeight(ctx *Script, weightCommutation *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Conclusion: "«fullChart»(«signedPolarKernel»(f)) = «embedPositive»(«weightedPolar»(f))",
	}, func(a *Argument, f *Arrow[polarPair, Real]) {
		maskReading := a.Have(
			"on positive radii the absolute value equals the radius",
			"«fullChart»(«signedPolarKernel»(f)) = "+
				"(λp:prod(real, real). "+
				"    COND(&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧, "+
				"        extended_of_real(fst(p) * f(«polarArgument»(p))), "+
				"        &0))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[polarPair]("p")
				b.Cases(b.Term("&0 < fst(p) ∧ snd(p) ∈ ⟦&0, &2 * π⟧"))
				b.When(
					"the radius is positive and the angle belongs to the full turn",
					func(c *Argument, inside Fact) {
						c.Show(
							"the absolute radius is the radius",
							ByArith(inside, real_sgn_abs.AbsFixedIffNonneg.At(c.TermAs[Real]("fst(p)"))))
					})
				b.Otherwise(
					"outside the radial or angular range",
					func(c *Argument, outside Fact) {
						c.Show(
							"both restrictions return zero",
							By(outside))
					})
			}))
		a.Show(
			"the extended value commutes with cutting to the positive-radius chart",
			By(maskReading, At(weightCommutation, f)))
	})
}

func polarNonnegative(
	ctx *Script,
	pairSigma Fact,
	chart, kernelMeasurable, weightedMeasurable, tonelli, fold, symmetry, positiveWeight *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(prod(real, real) → real).",
		Hypotheses: []string{"«pairReal»(f)"},
		Conclusion: "«pairIntegral»(«embedPositive»(f)) = " +
			"«pairIntegral»(«embedPositive»(«weightedPolar»(f)))",
	}, func(a *Argument, f *Arrow[polarPair, Real], measurable Fact) {
		carrier := a.TermAs[Set[polarPair]]("set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩)")
		events := a.TermAs[Set[Set[polarPair]]]("«pairEvents»")
		signed := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«signedPolarKernel»(f)")
		open := a.TermAs[Fun[polarPair, ExtendedNonnegReal]]("«openChartKernel»(f)")
		weighted := a.TermAs[Fun[polarPair, Real]]("«weightedPolar»(f)")
		embeddedWeight := a.TermAs[Fun[polarPair, ExtendedNonnegReal]](
			"«embedPositive»(«weightedPolar»(f))")
		chartIntegral := a.Have(
			"the slope chart gives the open angular range with signed radius",
			"«pairIntegral»(«embedPositive»(f)) = «pairIntegral»(«openChartKernel»(f))",
			By(measurable, At(chart, f)))
		openMeasurable := a.Have(
			"the signed-radius kernel and its open angular cut are measurable",
			"«pairExtended»(«signedPolarKernel»(f)) ∧ «pairExtended»(«openChartKernel»(f))",
			By(measurable, At(kernelMeasurable, f)))
		chartIterated := a.Have(
			"Tonelli writes the chart integral in angular sections",
			"«pairIntegral»(«openChartKernel»(f)) = «lineIntegral»(«firstIntegral»(«openChartKernel»(f)))",
			By(openMeasurable, At(tonelli, open)))
		folded := a.Have(
			"fold the signed radius and join the two angular halves",
			"«lineIntegral»(«firstIntegral»(«openChartKernel»(f))) = "+
				"«lineIntegral»(«firstIntegral»(«fullChart»(«signedPolarKernel»(f))))",
			By(openMeasurable, At(symmetry, f), At(fold, signed)))
		weightedExtended := a.Have(
			"embed the weighted polar function as a nonnegative integrand",
			"«pairExtended»(«embedPositive»(«weightedPolar»(f)))",
			By(
				pairSigma,
				measurable,
				At(weightedMeasurable, f),
				measurable_function.ExtendedMeasurableOfReal.At(carrier, events, weighted)))
		positiveChart := a.Have(
			"the full chart reads as the weighted polar function",
			"«fullChart»(«signedPolarKernel»(f)) = «embedPositive»(«weightedPolar»(f))",
			By(At(positiveWeight, f)))
		positiveSections := a.Have(
			"each section has the same angular integral in the two readings",
			"«firstIntegral»(«fullChart»(«signedPolarKernel»(f))) = "+
				"«firstIntegral»(«embedPositive»(«weightedPolar»(f)))",
			Simp(Fwd(positiveChart)),
			Basic())
		weightedIterated := a.Have(
			"Tonelli identifies the iterated integral of the weighted kernel",
			"«pairIntegral»(«embedPositive»(«weightedPolar»(f))) = "+
				"«lineIntegral»(«firstIntegral»(«embedPositive»(«weightedPolar»(f))))",
			By(weightedExtended, At(tonelli, embeddedWeight)))
		fullIterated := a.Have(
			"reverse Tonelli on the positive-radius chart",
			"«lineIntegral»(«firstIntegral»(«fullChart»(«signedPolarKernel»(f)))) = "+
				"«pairIntegral»(«embedPositive»(«weightedPolar»(f)))",
			By(positiveSections, weightedIterated))
		a.Show(
			"combine the chart, folding and positive weight identities",
			By(chartIntegral, chartIterated, folded, fullIterated))
	})
}

func polarHeadline(
	ctx *Script,
	headline string,
	planeTransfer, signedIteration, vectorReading *GoalStackNode,
) *GoalStackNode {
	return ctx.Theorem(headline, func(a *Argument, f *Arrow[polarVector, Real], integrable Fact) {
		onPlane := a.Simplified(integrable, Fwd(euclidean.VecPlaneDef))
		pullback := a.TermAs[Fun[polarPair, Real]]("λp:prod(real, real). f(«embed»(p))")
		planarReading := a.Have(
			"pairing the Cartesian coordinates transfers the signed integral",
			"real_integrable(set_cross(𝕌⟨A:real⟩, 𝕌⟨A:real⟩), "+
				"    «pairEvents», "+
				"    «pairMass», "+
				"    λp:prod(real, real). f(«embed»(p))) ∧ "+
				"measure_integral(«planarSpace», «planarEvents», product_lebesgue(2), f) = "+
				"«pairSigned»(λp:prod(real, real). f(«embed»(p)))",
			By(onPlane, At(planeTransfer, f)))
		plane := a.Conjuncts(
			planarReading,
			"integrability in Cartesian pairs",
			"the Cartesian integral")
		polarReading := a.Have(
			"use signed polar integration on the Cartesian pullback",
			"«pairSigned»(λp:prod(real, real). f(«embed»(p))) = "+
				"lebesgue_integral(«radialIntegral»(λp:prod(real, real). f(«embed»(p))))",
			By(plane[0], At(signedIteration, pullback)))
		outerReading := a.Have(
			"the angular integrand evaluates the stated polar direction",
			"«radialIntegral»(λp:prod(real, real). f(«embed»(p))) = "+
				"(λr:real. "+
				"    COND(&0 < r, "+
				"        r * "+
				"        lebesgue_integral( "+
				"            λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, f(λi:num. r * polar_direction(a, i)), &0)), "+
				"        &0))",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				innerReading := b.Have(
					"identify the padded polar point throughout the angular interval",
					"«angularRestriction»(λp:prod(real, real). f(«embed»(p)), r) = "+
						"(λa:real. COND(&0 ≤ a ∧ a ≤ &2 * π, f(λi:num. r * polar_direction(a, i)), &0))",
					Funext(),
					Derive(func(c *Argument) {
						angle := c.FixAs[Real]("a")
						components := c.Have(
							"read the radial and angular projections of the pair",
							"«polarArgument»((r, a)) = (r * cos(a), r * sin(a))",
							By(pairs.Fst, pairs.Snd))
						point := c.Have(
							"the Cartesian embedding gives the padded polar point",
							"«embed»(«polarArgument»((r, a))) = (λi:num. r * polar_direction(a, i))",
							Simp(Fwd(components)),
							By(At(vectorReading, r, angle)))
						bounds := c.Have(
							"membership in the closed angular interval gives the stated bounds",
							"a ∈ ⟦&0, &2 * π⟧ ⇔ &0 ≤ a ∧ a ≤ &2 * π",
							By(real_topology.ClosedIntervalMembership.At(
								angle, c.TermAs[Real]("&0"), c.TermAs[Real]("&2 * π"))))
						c.Show(
							"both cases evaluate the same padded function or both give zero",
							By(point, bounds))
					}))
				b.Show(
					"the two radial sections have the same inner integral",
					By(innerReading))
			}))
		a.Show(
			"substitute the polar reading into the planar integral",
			Simp(Fwd(euclidean.VecPlaneDef)),
			By(plane[1], polarReading, outerReading))
	})
}
