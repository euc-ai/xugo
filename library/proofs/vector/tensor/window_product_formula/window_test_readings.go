// window_test_readings.go — the readings of a test are probes: the profile
// of a window is a momentum window, and each mask and each window of a test
// over a number field is a probe of the limit on an admissible argument.

package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_sensor"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestProfileWindow — the profile of a window of a test, with any
// correction κ, is a momentum window at the floor, the height of the leg the
// window names, on the sector of its type, once the window is read across a
// sector within its type on a band of positive radii and its top is measurable
// and bounded on its rectangle. Off the rectangle the profile is the floor,
// so it is the floor at the radii below the lower end of the band and outside
// the band; on the rectangle, where the radius is at least the lower end, it
// is at least the floor and at most the greater of the floor and the bound of
// the top plus the absolute correction over the lower end. Read on the cone
// of the type, which holds the rectangle, it is the greater of the floor and
// a sum of three terms: the floor, the top cut to the rectangle, and the
// correction over the radius less the floor, cut to the rectangle. Off the
// rectangle the two cuts vanish and the sum is the floor; on it the floors
// cancel and the sum is the top plus the correction over the radius. The sum
// is measurable, the rectangle being a Borel band of the cone across and the
// correction over the radius clamped to the band a continuous function of the
// radius.
var WindowTestProfileWindow = windowTestProfileWindowThm{family.Add(registry.ProofEntry{
	Name: "WindowTestProfileWindow",
	Key:  "prop_cc236e59482ed23d",
	Reading: "The hypotheses are the clauses of a test over a number field at its window i " +
		"that the profile reads (window_test_on), and no field enters. The profile is read on " +
		"the cone of the type of the window and is the floor outside the rectangle, a part of " +
		"the cone of the sector the window is read across. The correction κ is any real number: " +
		"on the rectangle the radius is at least the lower end of the band, which is positive.",
	Build: family.Theorem(Statement{
		Binders: "∀T:window_test. ∀i:num. ∀κ:real.",
		Hypotheses: []string{
			"sector_within(T.window_across(i), T.window_type(i))",
			"&0 < «lower»",
			"«lower» < «upper»",
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), «cutTop»)",
			"∃B:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, i) ⇒ |T.top(i, ξ)| ≤ B",
		},
		Conclusion: "momentum_window(T.window_type(i), «floor», window_test_profile(T, i, κ))",
		Abbrev: Abbrev{
			// The floor of the window, the height of the leg it names; the ends of its band of
			// radii; its top cut to its rectangle; and the correction over the radius clamped to
			// the band, less the floor, cut to the rectangle.
			{Name: "floor", Text: "T.site(T.window_leg(i), 1)"},
			{Name: "lower", Text: "fst(T.band(i))"},
			{Name: "upper", Text: "snd(T.band(i))"},
			{Name: "cutTop", Text: "λξ:(num → real). COND(ξ ∈ window_test_rectangle(T, i), T.top(i, ξ), &0)"},
			{Name: "cutCorrection", Text: "λξ:(num → real). " +
				"    COND(ξ ∈ window_test_rectangle(T, i), κ / max(«lower», min(«upper», ξ(1))) - «floor», &0)"},
		},
	}, func(
		a *Argument,
		T *Expr[WindowTest],
		i *Expr[Nat],
		κ *Expr[Real],
		within, positive, band, topMeasurable, topBounded Fact,
	) {
		type momentum = Fun[Nat, Real]
		plane := a.TermAs[Set[momentum]]("vec_plane")
		borel := a.TermAs[Set[Set[momentum]]]("borel_sets(euclidean_topology(2))")
		two := a.TermAs[Nat]("2")
		univ := a.TermAs[Set[Real]]("𝕌")
		I := a.TermAs[Prod[Real, Real]]("T.window_type(i)")
		across := a.TermAs[Prod[Real, Real]]("T.window_across(i)")
		rectangle := a.TermAs[Set[momentum]]("window_test_rectangle(T, i)")
		floor := a.TermAs[Real]("«floor»")
		lower := a.TermAs[Real]("«lower»")
		upper := a.TermAs[Real]("«upper»")
		cutTop := a.TermAs[Fun[momentum, Real]]("«cutTop»")
		cutCorrection := a.TermAs[Fun[momentum, Real]]("«cutCorrection»")
		constantFloor := a.TermAs[Fun[momentum, Real]]("λξ:(num → real). «floor»")
		offBand := a.Have(
			"off the band of radii the profile is the floor",
			"∀ξ:(num → real). ξ(1) < «lower» ∨ «upper» < ξ(1) ⇒ window_test_profile(T, i, κ, ξ) = «floor»",
			Derive(func(b *Argument) {
				b.FixAs[momentum]("ξ")
				beyond := b.Assume()
				b.Show(
					"such a momentum lies off the rectangle, where the profile is the floor",
					Simp(Fwd(WindowTestProfileDef)),
					Unfold(WindowTestRectangleDef),
					ByArith(beyond))
			}))
		inCone := a.Have(
			"the rectangle lies in the cone of the type, the sector across lying within it",
			"window_test_rectangle(T, i) ⊆ momentum_cone(T.window_type(i))",
			BySets(within, tensor_window.MomentumConeWithin.At(across, I), WindowTestRectangleDef))
		borelRectangle := a.Have(
			"the rectangle is a Borel set of the plane, a band of the cone across",
			"window_test_rectangle(T, i) ∈ borel_sets(euclidean_topology(2))",
			By(tensor_window.MomentumConeBandBorel.At(across, lower, upper), WindowTestRectangleDef))
		radius := a.Have(
			"the radius is measurable on the plane",
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
			By(product_coordinates.CoordinateMeasurable.At(two, a.TermAs[Nat]("1")), euclidean.VecPlaneDef))
		clamp := a.TermAs[Fun[Real, Real]]("λt:real. max(«lower», min(«upper», t))")
		shifted := a.TermAs[Fun[Real, Real]]("λt:real. κ / max(«lower», min(«upper», t)) - «floor»")
		clampPositive := a.Have(
			"the radius clamped to the band never vanishes",
			"∀x:real. x ∈ 𝕌 ⇒ max(«lower», min(«upper», x)) ≠ &0",
			ByArith(positive))
		continuous := a.Have(
			"the correction over the clamped radius, less the floor, is continuous on the line",
			"real_continuous_on(𝕌, λt:real. κ / max(«lower», min(«upper», t)) - «floor»)",
			By(
				clampPositive,
				real_continuous.ClampContinuous.At(lower, upper),
				real_continuous.ContinuousOnUnivIffMap.At(clamp),
				real_continuous.ContinuousOnConst.At(κ, univ),
				real_continuous.ContinuousOnConst.At(floor, univ),
				real_continuous.ContinuousOnDiv.At(a.TermAs[Fun[Real, Real]]("λt:real. κ"), clamp, univ),
				real_continuous.ContinuousOnSub.At(
					a.TermAs[Fun[Real, Real]]("λt:real. κ / max(«lower», min(«upper», t))"),
					a.TermAs[Fun[Real, Real]]("λt:real. «floor»"),
					univ)))
		correction := a.Have(
			"so, read at the radius, it is measurable on the plane",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). κ / max(«lower», min(«upper», ξ(1))) - «floor»)",
			By(
				radius,
				continuous,
				borel_function.ContinuousBorelMeasurable.At(shifted),
				borel_function.RealMeasurableCompose.At(
					plane,
					borel,
					a.TermAs[Fun[momentum, Real]]("λξ:(num → real). ξ(1)"),
					shifted)))
		reading := a.Have(
			"read on the cone, the profile is the greater of the floor and a sum "+
				"that is the floor off the rectangle, the top plus the correction on it",
			"(λξ:(num → real). "+
				"    COND(ξ ∈ momentum_cone(T.window_type(i)), window_test_profile(T, i, κ, ξ), «floor»)) = "+
				"λξ:(num → real). max(«floor», «floor» + («cutTop»(ξ) + «cutCorrection»(ξ)))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[momentum]("ξ")
				b.Cases(b.TermAs[Bool]("ξ ∈ window_test_rectangle(T, i)"))
				b.When(
					"on the rectangle the radius lies in the band, so the clamped radius is the radius itself",
					func(c *Argument, inRectangle Fact) {
						radii := c.Unfolded(inRectangle, WindowTestRectangleDef)
						inType := c.Have(
							"the momentum lies in the cone of the type",
							"ξ ∈ momentum_cone(T.window_type(i))",
							BySets(inRectangle, inCone))
						c.Show(
							"the floors cancel: both sides are the greater of the "+
								"floor and the top plus the correction over the radius",
							Simp(Fwd(WindowTestProfileDef)),
							ByArith(inType, inRectangle, radii, positive))
					})
				b.Otherwise(
					"off the rectangle both sides are the floor",
					func(c *Argument, offRectangle Fact) {
						c.Show(
							"the cut top and the cut correction vanish there",
							Simp(Fwd(WindowTestProfileDef)),
							ByArith(offRectangle))
					})
			}))
		measurable := a.Have(
			"so the profile read on the cone is measurable: the greater of the "+
				"floor and the sum of the floor, the cut top and the cut correction",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). "+
				"        COND(ξ ∈ momentum_cone(T.window_type(i)), window_test_profile(T, i, κ, ξ), «floor»))",
			By(
				reading,
				borelRectangle,
				topMeasurable,
				correction,
				measurable_function.RealMeasurableConst.At(plane, borel, floor),
				measurable_function.RealMeasurableOnEvent.At(
					plane,
					borel,
					rectangle,
					a.TermAs[Fun[momentum, Real]]("λξ:(num → real). κ / max(«lower», min(«upper», ξ(1))) - «floor»")),
				measurable_function.RealMeasurableAdd.At(plane, borel, cutTop, cutCorrection),
				measurable_function.RealMeasurableAdd.At(
					plane,
					borel,
					constantFloor,
					a.TermAs[Fun[momentum, Real]]("λξ:(num → real). «cutTop»(ξ) + «cutCorrection»(ξ)")),
				measurable_function.RealMeasurableMax.At(
					plane,
					borel,
					constantFloor,
					a.TermAs[Fun[momentum, Real]]("λξ:(num → real). «floor» + («cutTop»(ξ) + «cutCorrection»(ξ))")),
				product_coordinates.BorelSetsSigmaAlgebra.At(two),
				euclidean.VecPlaneDef))
		_, bound := a.UnpackAs[Real](topBounded, "B")
		bounded := a.Have(
			"on the cone the profile lies between the floor and the greater "+
				"of the floor and the top's bound plus |κ| over the lower end",
			"∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(T.window_type(i)) ∧ &0 < ξ(1) ⇒ "+
				"    «floor» ≤ window_test_profile(T, i, κ, ξ) ∧ window_test_profile(T, i, κ, ξ) ≤ M",
			Witness(a.TermAs[Real]("max(«floor», B + |κ| / «lower»)")),
			Derive(func(b *Argument) {
				ξ := b.FixAs[momentum]("ξ")
				inside := b.Assume()
				b.Cases(b.TermAs[Bool]("ξ ∈ window_test_rectangle(T, i)"))
				b.When(
					"on the rectangle the top is at most its bound and the "+
						"correction at most the absolute correction over the lower end",
					func(c *Argument, inRectangle Fact) {
						radii := c.Unfolded(inRectangle, WindowTestRectangleDef)
						size := c.TermAs[Real]("|κ|")
						correctionBound := c.Have(
							"the correction is at most the absolute correction over the lower end of the band",
							"κ / ξ(1) ≤ |κ| / «lower»",
							ByArith(
								inside,
								radii,
								positive,
								real_sgn_abs.AbsDominates.At(κ),
								real_sgn_abs.AbsNonneg.At(κ),
								real_order_ring.LessEqMulRight.At(κ, size, lower),
								real_order_ring.LessEqMulLeft.At(size, lower, c.TermAs[Real]("ξ(1)"))))
						topBound := c.Have(
							"the top is at most its bound",
							"T.top(i, ξ) ≤ B",
							ByArith(inRectangle, bound.At(ξ), real_sgn_abs.AbsDominates.At(c.TermAs[Real]("T.top(i, ξ)"))))
						c.Show(
							"so the profile lies between the floor and the greater of the floor and the two bounds",
							Simp(Fwd(WindowTestProfileDef)),
							ByArith(inRectangle, correctionBound, topBound))
					})
				b.Otherwise(
					"off the rectangle the profile is the floor",
					func(c *Argument, offRectangle Fact) {
						c.Show(
							"which lies between the floor and any greater value",
							Simp(Fwd(WindowTestProfileDef)),
							ByArith(offRectangle))
					})
			}))
		small := a.Have(
			"below the lower end of the band the profile is the floor",
			"∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(T.window_type(i)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
				"        window_test_profile(T, i, κ, ξ) = «floor»)",
			Witness(lower),
			SplitConj(
				Case(
					"the lower end of the band is positive",
					ByArith(positive)),
				Case(
					"a radius below it lies off the band",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						below := b.Assume()
						b.Show(
							"so the profile is the floor there",
							ByArith(below, offBand.At(ξ)))
					}))))
		outside := a.Have(
			"outside the radii of the band the profile is the floor",
			"∃l u:real. "+
				"    &0 < l ∧ "+
				"    l < u ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(T.window_type(i)) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ "+
				"        window_test_profile(T, i, κ, ξ) = «floor»)",
			Witness(lower),
			Witness(upper),
			SplitConjAll(
				Case(
					"the lower end of the band is positive",
					ByArith(positive)),
				Case(
					"and below the upper end",
					ByArith(band)),
				Case(
					"a radius outside the band is off it",
					Derive(func(b *Argument) {
						ξ := b.FixAs[momentum]("ξ")
						beyond := b.Assume()
						b.Show(
							"so the profile is the floor there",
							ByArith(beyond, offBand.At(ξ)))
					}))))
		a.Show(
			"so the profile is a window at the floor on the sector of the type",
			Unfold(tensor_window.MomentumWindowDef),
			Unfold(tensor_window.MomentumProfileDef),
			By(measurable, bounded, small, outside))
	}),
})}

// WindowTestMaskReadingOn — a mask of a test over a number field is a probe of
// a rescaled limit system on its group with the port sector of its type, read
// on an admissible argument. The tap of the group across the sector of the mask,
// at the greater of the floor and the top, is a probe of the limit on that
// sector (ProbeTapOn, wherever the price is a tensor functional), so some probe
// on the type reads it across the sector (ProbeLimitAcrossExists), and the mask
// is one by its choice. Its argument, the value tapped on its leg, is admissible
// over K by the test's own clause; an argument reads the assignments, the arity
// and the sectors of a context, and those of the body are those of the test
// over every field (WindowTestBodyShape), so it is admissible over the field of
// every index.
var WindowTestMaskReadingOn = windowTestMaskReadingOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMaskReadingOn",
	Key:  "prop_b7d4589cdf8ea644",
	Reading: "In a rescaled limit system every mask of a test over a number " +
		"field is a probe of the limit on its group with the port sector of its " +
		"type, read on the value tapped on its leg, an admissible argument.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_test_on(K, Θ, T)",
			"k < T.masks",
		},
		Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    λz:prod(num, D). T.mask_group(k), " +
			"    λz:prod(num, D). T.mask_type(k), " +
			"    λz:prod(num, D). window_test_mask(V, Z, T, k, z)) ∧ " +
			"probe_limit_argument(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). window_test_body(«field»(z), T), " +
			"    λz:prod(num, D). T.mask_group(k), " +
			"    λz:prod(num, D). T.mask_type(k), " +
			"    λz:prod(num, D). T.tapped(T.mask_leg(k)))",
		Abbrev: Abbrev{
			{Name: "functional", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z))}"},
			{Name: "tap", Text: "λz:prod(num, D). " +
				"    probe_tap(«field»(z), " +
				"        T.mask_group(k), " +
				"        T.mask_across(k), " +
				"        depth_site(max(T.site(T.mask_leg(k), 1), T.mask_top(k))))"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		k *Expr[Nat],
		rescaled, test, mask Fact,
	) {
		limit := a.Have(
			"the rescaled system is a limit system of its fields, valuations and prices",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(rescaled, tensor_window.RescaledSystemOn, tensor_window.WindowSystemLimit))
		ultra := a.Have(
			"its indices carry an ultrafilter, and at almost every index the price is a tensor functional",
			"ultra_on(rescaled_system(V, Z).filter) ∧ «functional» ∈ rescaled_system(V, Z).filter",
			By(limit, probe_limit.ProbeLimitSystemDef))
		shape := a.Conjuncts(
			a.Unfolded(test, WindowTestOnDef),
			"the variables have finite nonempty alphabets and sectors of positive length",
			"the legs stand in the plane",
			"the taps tell the assignments apart",
			"the masks are read on legs of the test",
			"the windows are read on legs of the test")
		clauses := a.Have(
			"the mask is read on a leg, in a finite abelian group, "+
				"across a sector of positive length within its type",
			"T.mask_leg(k) < T.legs ∧ "+
				"abelian_group_on(T.mask_group(k)) ∧ "+
				"finite(T.mask_group(k).carrier) ∧ "+
				"fst(T.mask_across(k)) < snd(T.mask_across(k)) ∧ "+
				"sector_within(T.mask_across(k), T.mask_type(k))",
			By(shape[3], mask))
		admissibleK := a.Have(
			"and the value tapped on its leg is an admissible argument of the body over K",
			"probe_argument(window_test_body(K, T), T.mask_group(k), T.mask_type(k), T.tapped(T.mask_leg(k)))",
			By(shape[3], mask))
		tapped := a.Have(
			"wherever the price is a tensor functional the tap is a probe on the sector of the mask",
			"«functional» ⊆ "+
				"{z:prod(num, D) | "+
				"    probe_on(«field»(z), "+
				"        «valuation»(z), "+
				"        T.mask_group(k), "+
				"        T.mask_across(k), "+
				"        probe_tap(«field»(z), "+
				"            T.mask_group(k), "+
				"            T.mask_across(k), "+
				"            depth_site(max(T.site(T.mask_leg(k), 1), T.mask_top(k)))))}",
			BySets(clauses, cone_probe.ProbeTapOn, plane_sector.DepthSiteInPlane))
		tapOn := a.Have(
			"so the tap is a probe of the limit on that sector",
			"probe_limit_on(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    λz:prod(num, D). T.mask_group(k), "+
				"    λz:prod(num, D). T.mask_across(k), "+
				"    «tap»)",
			By(tapped, ultra, probe_limit.ProbeLimitOnDef, ultrafilter.UltraOnDef))
		reading := a.Have(
			"some probe on the type reads the tap across the sector of the mask",
			"∃G:(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). "+
				"    probe_limit_across(rescaled_system(V, Z).filter, "+
				"        «field», "+
				"        «valuation», "+
				"        «price», "+
				"        λz:prod(num, D). T.mask_group(k), "+
				"        T.mask_type(k), "+
				"        T.mask_across(k), "+
				"        depth_site(T.site(T.mask_leg(k), 1)), "+
				"        «tap», "+
				"        G)",
			By(clauses, limit, tapOn, probe_limit.ProbeLimitAcrossExists, plane_sector.DepthSiteInPlane))
		chosen := a.Have(
			"and the mask is such a probe, by its choice",
			"probe_limit_across(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    «price», "+
				"    λz:prod(num, D). T.mask_group(k), "+
				"    T.mask_type(k), "+
				"    T.mask_across(k), "+
				"    depth_site(T.site(T.mask_leg(k), 1)), "+
				"    «tap», "+
				"    window_test_mask(V, Z, T, k))",
			Simp(Fwd(WindowTestMaskDef)),
			By(reading))
		admissible := a.Have(
			"the value tapped on the leg is an admissible argument over the field of every index",
			"∀z:prod(num, D). "+
				"    probe_argument(window_test_body(«field»(z), T), "+
				"        T.mask_group(k), "+
				"        T.mask_type(k), "+
				"        T.tapped(T.mask_leg(k)))",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				overK := b.Simplified(
					admissibleK,
					Fwd(cone_probe.ProbeArgumentDef),
					Fwd(cone_context.ConeTypeDef),
					Fwd(WindowTestBodyShape))
				b.Show(
					"an argument reads the assignments, the arity and the sectors "+
						"of the body, which are those of the test over every field",
					Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef), Fwd(WindowTestBodyShape)),
					By(overK))
			}))
		inside := a.Have(
			"so it is admissible wherever the price is a tensor functional",
			"«functional» ⊆ "+
				"{z:prod(num, D) | "+
				"    probe_argument(window_test_body(«field»(z), T), "+
				"        T.mask_group(k), "+
				"        T.mask_type(k), "+
				"        T.tapped(T.mask_leg(k)))}",
			BySets(admissible))
		large := a.Have(
			"and so at almost every index",
			"{z:prod(num, D) | "+
				"    probe_argument(window_test_body(«field»(z), T), "+
				"        T.mask_group(k), "+
				"        T.mask_type(k), "+
				"        T.tapped(T.mask_leg(k)))} ∈ "+
				"rescaled_system(V, Z).filter",
			By(ultra, inside, ultrafilter.UltraOnDef))
		a.Show(
			"the mask is a probe of the limit on its type, read on an admissible argument",
			SplitConj(
				Case(
					"a probe on the type",
					By(chosen, probe_limit.ProbeLimitAcrossDef)),
				Case(
					"on an admissible argument",
					By(large, probe_limit.ProbeLimitArgumentDef))))
	}),
})}

// WindowTestReadingsOn — every reading of a test over a number field is a
// probe of a rescaled limit system with an admissible argument. A mask is
// WindowTestMaskReadingOn. A window is read by the probe of its corrected
// profile, a momentum window (WindowTestProfileWindow) and so a probe of the
// system on its rings (WindowProbeOn); its argument is the residue of the
// numerator the tapped value carries, a function of the tapped value and so of
// the type of the window (ConeTypeCompose), a type being read through the
// assignments, the arity and the sectors of the body, which are those of the
// test over every field (WindowTestBodyShape), and each numerator is an integer
// of K, whose constants reduce into the rings at almost every index
// (RescaledIntegersReduce), all of them at once, the assignments being
// finitely many (UltraFiniteMeet).
var WindowTestReadingsOn = windowTestReadingsOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestReadingsOn",
	Key:  "prop_56738c8678e94b2d",
	Reading: "In a rescaled limit system every reading of a test over a number field " +
		"is a probe of the limit with an admissible argument: a mask on its own group, a " +
		"window on the residue groups of the system, each with the port sector of its type.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
			"k < T.masks + T.windows",
		},
		Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    λz:prod(num, D). " +
			"        COND(k < T.masks, T.mask_group(k), window_group(rescaled_system(V, Z), z)), " +
			"    λz:prod(num, D). COND(k < T.masks, T.mask_type(k), T.window_type(k - T.masks)), " +
			"    λz:prod(num, D). window_test_probe(V, Z, T, z, k)) ∧ " +
			"probe_limit_argument(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). window_test_body(«field»(z), T), " +
			"    λz:prod(num, D). " +
			"        COND(k < T.masks, T.mask_group(k), window_group(rescaled_system(V, Z), z)), " +
			"    λz:prod(num, D). COND(k < T.masks, T.mask_type(k), T.window_type(k - T.masks)), " +
			"    λz:prod(num, D). window_test_argument(V, Z, T, z, k))",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λi:num. λz:prod(num, D). λy:(num → num). " +
				"    window_residue(rescaled_system(V, Z), " +
				"        z, " +
				"        window_constant(rescaled_system(V, Z), z, T.number(i, T.tapped(T.window_leg(i), y))))"},
			{Name: "reduces", Text: "λi:num. λy:(num → num). " +
				"    {z:prod(num, D) | " +
				"        ∃c:num. " +
				"            c ∈ rescaled_system(V, Z).ring(z).carrier ∧ " +
				"            window_congruent(rescaled_system(V, Z), " +
				"                z, " +
				"                window_constant(rescaled_system(V, Z), " +
				"                    z, " +
				"                    T.number(i, T.tapped(T.window_leg(i), y))), " +
				"                rescaled_system(V, Z).lift(z, c))}"},
			{Name: "admissible", Text: "λi:num. " +
				"    {z:prod(num, D) | " +
				"        probe_argument(window_test_body(«field»(z), T), " +
				"            window_group(rescaled_system(V, Z), z), " +
				"            T.window_type(i), " +
				"            «residue»(i, z))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		k *Expr[Nat],
		rescaled, host, test, reading Fact,
	) {
		// An index of the rescaled system, a scalar of its fields, and an assignment of the test.
		type index = Prod[Nat, D]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		type assignment = Fun[Nat, Nat]

		a.Cases(a.TermAs[Bool]("k < T.masks"))
		a.When(
			"a mask is read by its own probe on the value tapped on its leg",
			func(b *Argument, mask Fact) {
				b.Show(
					"which is a probe of the limit on its group with an admissible argument",
					Simp(Fwd(WindowTestProbeDef), Fwd(WindowTestArgumentDef)),
					By(mask, test, rescaled, WindowTestMaskReadingOn.At(H, p, t, V, Z, K, Θ, T, k)))
			})
		a.Otherwise(
			"a window is read by the probe of its corrected profile, on the residues of its numerators",
			func(b *Argument, notMask Fact) {
				j, jDef := b.LetAs[Nat]("j", "k - T.masks")
				window := b.Have(
					"j is a window of the test",
					"j < T.windows",
					ByArith(notMask, reading, jDef))
				shape := b.Conjuncts(
					b.Unfolded(test, WindowTestOnDef),
					"the variables have finite nonempty alphabets and sectors of positive length",
					"the legs stand in the plane",
					"the taps tell the assignments apart",
					"the masks are read on legs of the test",
					"the windows are read on legs of the test")
				clauses := b.Conjuncts(
					b.Have(
						"the window is read on a value of its type, across a sector within "+
							"it, on a band, with integer numerators and a bounded measurable top",
						"cone_type(window_test_body(K, T), T.window_type(j), T.tapped(T.window_leg(j))) ∧ "+
							"fst(T.window_across(j)) < snd(T.window_across(j)) ∧ "+
							"sector_within(T.window_across(j), T.window_type(j)) ∧ "+
							"&0 < fst(T.band(j)) ∧ "+
							"fst(T.band(j)) < snd(T.band(j)) ∧ "+
							"(∀y:(num → num). "+
							"    y ∈ cone_assignments(window_test_body(K, T)) ⇒ "+
							"    T.number(j, T.tapped(T.window_leg(j), y)) ∈ nf_integers(K).carrier) ∧ "+
							"real_measurable(vec_plane, "+
							"    borel_sets(euclidean_topology(2)), "+
							"    λξ:(num → real). COND(ξ ∈ window_test_rectangle(T, j), T.top(j, ξ), &0)) ∧ "+
							"(∃B:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ |T.top(j, ξ)| ≤ B)",
						By(window, shape[4].At(j))),
					"the value tapped on the leg of the window has its type",
					"the window is read across a sector of positive length",
					"within the type",
					"the lower end of its band is positive",
					"and below the upper end",
					"the numerators are integers of K",
					"the top cut to the rectangle is measurable",
					"the top is bounded on the rectangle")
				typedK, across, within, positive := clauses[0], clauses[1], clauses[2], clauses[3]
				band, integers, topMeasurable, topBounded := clauses[4], clauses[5], clauses[6], clauses[7]
				sector := b.Have(
					"the type of the window has positive length",
					"fst(T.window_type(j)) < snd(T.window_type(j))",
					ByArith(across, within, plane_sector.SectorWithinDef))
				system := b.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
				filter := b.TermAs[Set[Set[index]]]("rescaled_system(V, Z).filter")
				I := b.TermAs[Prod[Real, Real]]("T.window_type(j)")
				floor := b.TermAs[Real]("T.site(T.window_leg(j), 1)")
				correction := b.TermAs[Real]("rescaled_valuation(V, Z, T.denominator(j))")
				profile := b.TermAs[Fun[Fun[Nat, Real], Real]](
					"window_test_profile(T, j, rescaled_valuation(V, Z, T.denominator(j)))")
				ultra := b.Have(
					"the indices of the system carry an ultrafilter",
					"ultra_on(rescaled_system(V, Z).filter)",
					By(
						rescaled,
						tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
						tensor_window.WindowSystemOnDef.At(H, p, system)))
				tappedType := b.Have(
					"over the field of every index the value tapped on the leg of the window has its type",
					"∀z:prod(num, D). "+
						"    cone_type(window_test_body(«field»(z), T), T.window_type(j), T.tapped(T.window_leg(j)))",
					Derive(func(c *Argument) {
						c.FixAs[index]("z")
						overK := c.Simplified(typedK, Fwd(cone_context.ConeTypeDef), Fwd(WindowTestBodyShape))
						c.Show(
							"a type reads the assignments, the arity and the sectors "+
								"of the body, which are those of the test over every field",
							Simp(Fwd(cone_context.ConeTypeDef), Fwd(WindowTestBodyShape)),
							By(overK))
					}))
				typed := b.Have(
					"so the residue of the numerator it carries has the type at every index",
					"∀z:prod(num, D). cone_type(window_test_body(«field»(z), T), T.window_type(j), «residue»(j, z))",
					Derive(func(c *Argument) {
						z := c.FixAs[index]("z")
						c.Show(
							"a function of a value of the type has the type",
							By(
								tappedType.At(z),
								cone_context.ConeTypeCompose.At(
									c.TermAs[ConeContext[scalar]]("window_test_body(«field»(z), T)"),
									I,
									c.TermAs[Fun[assignment, Nat]]("T.tapped(T.window_leg(j))"),
									c.TermAs[Fun[Nat, Nat]]("λc:num. "+
										"    window_residue(rescaled_system(V, Z), "+
										"        z, "+
										"        window_constant(rescaled_system(V, Z), z, T.number(j, c)))"))))
					}))
				assignments := b.Have(
					"the body has the assignments of the test over every field",
					"∀z:prod(num, D). "+
						"    cone_assignments(window_test_body(«field»(z), T)) = cone_assignments(window_test_body(K, T))",
					Derive(func(c *Argument) {
						c.FixAs[index]("z")
						c.Show(
							"both are the assignments of the variables of the test",
							Simp(
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(WindowTestBodyDef),
								Fwd(cone_context.ConeArityDef),
								Fwd(cone_context.ConeAlphabetDef)),
							Basic())
					}))
				finitely := b.Have(
					"the test has finitely many assignments",
					"finite(cone_assignments(window_test_body(K, T)))",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(WindowTestBodyDef)),
					By(
						shape[0],
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("T.arity")),
						indexed_functions.IndexedFunctionsFinite.At(
							b.TermAs[Set[Nat]]("{i:num | i < T.arity}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
							b.TermAs[Fun[Nat, Set[Nat]]]("T.alphabet"))))
				each := b.Have(
					"at each assignment the numerator is an integer of K, whose constants reduce at almost every index",
					Statement{
						Binders:    "∀y:(num → num).",
						Hypotheses: []string{"y ∈ cone_assignments(window_test_body(K, T))"},
						Conclusion: "«reduces»(j, y) ∈ rescaled_system(V, Z).filter",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[assignment]("y")
						inTest := c.Assume()
						c.Show(
							"the constants of an integer of K reduce into the rings of the system",
							By(
								rescaled,
								host,
								inTest,
								integers.At(y),
								window_sensor.WindowReducesDef,
								window_sensor.RescaledIntegersReduce.At(
									H,
									p,
									t,
									V,
									Z,
									K,
									c.TermAs[Complex]("T.number(j, T.tapped(T.window_leg(j), y))"))))
					}))
				meet := b.Have(
					"so at almost every index they reduce at all the assignments together",
					"{z:prod(num, D) | "+
						"    ∀y:(num → num). y ∈ cone_assignments(window_test_body(K, T)) ⇒ z ∈ «reduces»(j, y)} ∈ "+
						"rescaled_system(V, Z).filter",
					By(
						ultra,
						finitely,
						each,
						ultrafilter.UltraFiniteMeet.At(
							filter,
							b.TermAs[Set[assignment]]("cone_assignments(window_test_body(K, T))"),
							b.TermAs[Fun[assignment, Set[index]]]("λy:(num → num). «reduces»(j, y)"))))
				pointwise := b.Have(
					"where they do, the residues are an admissible argument of the type",
					Statement{
						Binders: "∀z:prod(num, D).",
						Hypotheses: []string{
							"∀y:(num → num). y ∈ cone_assignments(window_test_body(K, T)) ⇒ z ∈ «reduces»(j, y)",
						},
						Conclusion: "probe_argument(window_test_body(«field»(z), T), " +
							"    window_group(rescaled_system(V, Z), z), " +
							"    T.window_type(j), " +
							"    «residue»(j, z))",
					},
					Derive(func(c *Argument) {
						z := c.FixAs[index]("z")
						reduced := c.Assume()
						c.Show(
							"an argument of the type whose values lie in the ring of the index",
							Simp(Fwd(cone_probe.ProbeArgumentDef)),
							SplitConj(
								Case(
									"of the type",
									By(typed.At(z))),
								Case(
									"with values in the ring",
									Derive(func(d *Argument) {
										x := d.FixAs[assignment]("x")
										inBody := d.Assume()
										assigned := d.Have(
											"x is an assignment of the test",
											"x ∈ cone_assignments(window_test_body(K, T))",
											By(inBody, assignments.At(z)))
										d.Show(
											"the residue of a scalar congruent to the lift of a letter is a letter",
											By(
												assigned,
												reduced.At(x),
												tensor_window.WindowResidueDef.At(
													system,
													z,
													d.TermAs[scalar](
														"window_constant(rescaled_system(V, Z), z, T.number(j, T.tapped(T.window_leg(j), x)))"))))
									}))))
					}))
				inside := b.Have(
					"so the argument is admissible where the numerators reduce",
					"{z:prod(num, D) | "+
						"    ∀y:(num → num). y ∈ cone_assignments(window_test_body(K, T)) ⇒ z ∈ «reduces»(j, y)} ⊆ "+
						"«admissible»(j)",
					BySets(pointwise))
				large := b.Have(
					"and so at almost every index",
					"«admissible»(j) ∈ rescaled_system(V, Z).filter",
					By(ultra, meet, inside, ultrafilter.UltraOnDef))
				momentumWindow := b.Have(
					"the corrected profile of the window is a momentum window at the floor on the sector of its type",
					"momentum_window(T.window_type(j), "+
						"    T.site(T.window_leg(j), 1), "+
						"    window_test_profile(T, j, rescaled_valuation(V, Z, T.denominator(j))))",
					By(
						within,
						positive,
						band,
						topMeasurable,
						topBounded,
						At(WindowTestProfileWindow, T, j, correction)))
				b.Show(
					"the window is a probe of the limit on the residue groups, read on an admissible argument",
					Simp(Fwd(WindowTestProbeDef), Fwd(WindowTestArgumentDef)),
					jDef.RwRev(),
					SplitConj(
						Case(
							"the probe of a momentum window is a probe of the system on its rings",
							By(
								rescaled,
								sector,
								momentumWindow,
								momentum_profile.WindowProbeOn.At(H, p, t, V, Z, I, floor, profile),
								tensor_window.WindowProbeOnDef.At(
									system,
									I,
									b.TermAs[Fun[index, ConeProbe[scalar]]](
										"window_probe(Z, "+
											"    T.window_type(j), "+
											"    T.site(T.window_leg(j), 1), "+
											"    window_test_profile(T, j, rescaled_valuation(V, Z, T.denominator(j))))")))),
						Case(
							"on an admissible argument",
							By(large, probe_limit.ProbeLimitArgumentDef))))
			})
	}),
})}
