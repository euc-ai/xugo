package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// MomentumConeBorel — the two slope bounds and nonnegative radius
// present a momentum cone as an intersection of three Borel half-planes.
var MomentumConeBorel = momentumConeBorelThm{family.Add(registry.ProofEntry{
	Name: "MomentumConeBorel", Key: "prop_9b1d82934335a506",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real).",
		Conclusion: "momentum_cone(I) ∈ «Borel»",
		Abbrev: Abbrev{
			{Name: "Borel", Text: "borel_sets(euclidean_topology(2))"},
			{Name: "lowerSide", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ ξ(0) + -fst(I) * ξ(1)}"},
			{Name: "upperSide", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ ξ(0) + -snd(I) * ξ(1) ≤ &0}"},
			{Name: "up", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ ξ(1)}"},
		},
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
	) {
		plane, borel, sigma := profilePlane(a)
		first := a.Have(
			"the horizontal coordinate is measurable",
			"real_measurable(vec_plane, «Borel», λξ:(num → real). ξ(0))",
			Simp(Fwd(euclidean.VecPlaneDef)),
			By(product_coordinates.CoordinateMeasurable))
		second := profileRadius(a)
		x := a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(0)")
		r := a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)")
		zero := a.TermAs[Real]("&0")

		lower := a.Have(
			"the lower slope inequality cuts out a Borel half-plane",
			"«lowerSide» ∈ «Borel»",
			By(
				sigma,
				first,
				second,
				measurable_function.RealMeasurableScale.At(plane, borel, r, a.TermAs[Real]("-fst(I)")),
				measurable_function.RealMeasurableAdd.At(
					plane, borel, x, a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). -fst(I) * ξ(1)")),
				measurable_function.RealMeasurableAtLeast.At(
					plane, borel, a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(0) + -fst(I) * ξ(1)"), zero)))

		upper := a.Have(
			"the upper slope inequality cuts out a Borel half-plane",
			"«upperSide» ∈ «Borel»",
			By(
				sigma,
				first,
				second,
				measurable_function.RealMeasurableScale.At(plane, borel, r, a.TermAs[Real]("-snd(I)")),
				measurable_function.RealMeasurableAdd.At(
					plane, borel, x, a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). -snd(I) * ξ(1)")),
				measurable_function.RealMeasurableAtMost.At(
					plane, borel, a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(0) + -snd(I) * ξ(1)"), zero)))

		up := a.Have(
			"nonnegative radii form a Borel half-plane",
			"«up» ∈ «Borel»",
			By(sigma, second, measurable_function.RealMeasurableAtLeast))
		region := a.Have(
			"the cone is the intersection of these three half-planes",
			"momentum_cone(I) = «up» ∩ «lowerSide» ∩ «upperSide»",
			Simp(Fwd(tensor_window.MomentumConeDef)),
			Derive(func(b *Argument) {
				sides := b.Have(
					"move the slope term to the other side",
					"∀x a r:real. (a * r ≤ x ⇔ &0 ≤ x + -a * r) ∧ (x ≤ a * r ⇔ x + -a * r ≤ &0)",
					ByArith())
				b.Show(
					"the three inequalities describe the same points",
					BySets(sides))
			}))
		a.Show(
			"intersect the Borel half-planes",
			region.Rw(),
			By(up, lower, upper, sigma, sigma_algebra.SigmaFiniteOperations.At(plane, borel)))
	}),
})}

// WindowTestMomentumWindow — at any valuation shift the reading is a momentum
// window. On its band the radius stays away from zero, so clearing the radius
// in a superlevel set proves measurability and the lower endpoint gives a bound.
var WindowTestMomentumWindow = windowTestMomentumWindowThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMomentumWindow",
	Key:  "prop_80628dd18c5197af",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test. ∀j:num. ∀k:real.",
		Hypotheses: []string{"window_test_on(K, Θ, T)", "j < T.windows"},
		Conclusion: "momentum_window(T.window_type(j), «floor», window_test_profile(T, j, k))",
		Abbrev: Abbrev{
			{Name: "Borel", Text: "borel_sets(euclidean_topology(2))"},
			{Name: "floor", Text: "T.site(T.window_leg(j), 1)"},
			{Name: "typeCone", Text: "momentum_cone(T.window_type(j))"},
			{Name: "top", Text: "λξ:(num → real). COND(ξ ∈ window_test_rectangle(T, j), T.top(j, ξ), &0)"},
			{Name: "display", Text: "λξ:(num → real). " +
				"    COND(ξ ∈ «typeCone», window_test_profile(T, j, k, ξ), «floor»)"},
			{Name: "above", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ c < «display»(ξ)}"},
			{Name: "event", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ -k < («top»(ξ) + -c) * ξ(1)}"},
			{Name: "upper", Text: "max(«floor», B + |k| / fst(T.band(j)))"},
			{Name: "inner", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ fst(T.band(j)) ≤ ξ(1)}"},
			{Name: "outer", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ ξ(1) ≤ snd(T.band(j))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		rectangle := ctx.Lemma("∀T:window_test. ∀j:num. window_test_rectangle(T, j) ∈ «Borel»", func(
			a *Argument,
			T *Expr[WindowTest],
			j *Expr[Nat],
		) {
			plane, borel, sigma := profilePlane(a)
			radius := profileRadius(a)
			inner := a.Have(
				"the lower radius cut is Borel",
				"«inner» ∈ «Borel»",
				By(sigma, radius, measurable_function.RealMeasurableAtLeast))
			outer := a.Have(
				"the upper radius cut is Borel",
				"«outer» ∈ «Borel»",
				By(sigma, radius, measurable_function.RealMeasurableAtMost))
			region := a.Have(
				"restrict the cone to the band",
				"window_test_rectangle(T, j) = momentum_cone(T.window_across(j)) ∩ «inner» ∩ «outer»",
				Simp(Fwd(WindowTestRectangleDef), Fwd(tensor_window.MomentumConeDef)),
				BySets())
			a.Show(
				"intersect the cone with the two cuts",
				region.Rw(),
				By(
					outer,
					inner,
					sigma,
					At(MomentumConeBorel, a.TermAs[Prod[Real, Real]]("T.window_across(j)")),
					sigma_algebra.SigmaFiniteOperations.At(plane, borel)))
		})
		ray := ctx.Lemma(Statement{
			Binders:    "∀a c t k r:real.",
			Hypotheses: []string{"a ≤ c", "&0 < r"},
			Conclusion: "c < max(a, t + k / r) ⇔ -k < (t + -c) * r",
		}, func(arg *Argument, a, c, t, k, r *Expr[Real], h Fact) {
			arg.Show(
				"clear the positive radius above the floor",
				ByArith(h))
		})
		estimate := ctx.Lemma(Statement{
			Binders:    "∀a t k r l B:real.",
			Hypotheses: []string{"&0 < l", "l ≤ r", "|t| ≤ B"},
			Conclusion: "a ≤ max(a, t + k / r) ∧ max(a, t + k / r) ≤ max(a, B + |k| / l)",
		}, func(arg *Argument, a, t, k, r, l, B *Expr[Real], h Fact) {
			shift := arg.Have(
				"the lower radius controls the shift",
				"k / r ≤ |k| / l",
				ByArith(h))
			arg.Show(
				"take the maximum with the floor",
				ByArith(shift, h))
		})
		measurable := ctx.Lemma(Statement{
			Binders:    "∀T:window_test. ∀j:num. ∀k:real.",
			Hypotheses: []string{"&0 < fst(T.band(j))", "real_measurable(vec_plane, «Borel», «top»)"},
			Conclusion: "real_measurable(vec_plane, «Borel», «display»)",
		}, func(a *Argument, T *Expr[WindowTest], j *Expr[Nat], k *Expr[Real], positive, top Fact) {
			plane, borel, sigma := profilePlane(a)
			radius := profileRadius(a)
			rays := a.Have(
				"every strict superlevel set is Borel",
				"∀c:real. {ξ:num → real | ξ ∈ vec_plane ∧ c < «display»(ξ)} ∈ «Borel»",
				Derive(func(b *Argument) {
					c := b.FixAs[Real]()
					b.Cases(b.TermAs[Bool]("c < «floor»"))
					b.When(
						"below the floor",
						func(d *Argument, low Fact) {
							all := d.Have(
								"every displayed value exceeds the threshold",
								"∀ξ:(num → real). c < «display»(ξ)",
								Simp(Fwd(WindowTestProfileDef)),
								ByArith(low))
							full := d.Have(
								"the superlevel set is the plane",
								"«above» = vec_plane",
								BySets(all))
							d.Show(
								"the carrier is Borel",
								full.Rw(),
								By(sigma, sigma_algebra.SigmaAlgebraOnDef.At(plane, borel)))
						})
					b.Otherwise(
						"at or above the floor",
						func(d *Argument, high Fact) {
							diff := d.Have(
								"the top minus the threshold is measurable",
								"real_measurable(vec_plane, «Borel», λξ:(num → real). «top»(ξ) + -c)",
								By(
									sigma,
									top,
									measurable_function.RealMeasurableConst.At(plane, borel, d.TermAs[Real]("-c")),
									measurable_function.RealMeasurableAdd.At(
										plane,
										borel,
										d.TermAs[Fun[Fun[Nat, Real], Real]]("«top»"),
										d.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). -c"))))
							event := d.Have(
								"multiply the difference by the radius and take its upper ray",
								"«event» ∈ «Borel»",
								By(
									sigma,
									radius,
									diff,
									measurable_function.RealMeasurableMul.At(
										plane,
										borel,
										d.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). «top»(ξ) + -c"),
										d.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)")),
									measurable_function.RealMeasurableIffRay.At(
										plane, borel, d.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). («top»(ξ) + -c) * ξ(1)"))))
							compare := d.Have(
								"on the rectangle this ray detects the shifted top",
								Statement{
									Binders:    "∀ξ:(num → real).",
									Hypotheses: []string{"ξ ∈ window_test_rectangle(T, j)"},
									Conclusion: "c < max(«floor», T.top(j, ξ) + k / ξ(1)) ⇔ -k < («top»(ξ) + -c) * ξ(1)",
								},
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]()
									inside := e.Assume()
									band := e.Unfolded(inside, WindowTestRectangleDef)
									e.Show(
										"the radius is at least the positive lower endpoint",
										ByArith(
											high,
											positive,
											band,
											inside,
											At(ray, e.TermAs[Real]("«floor»"), c, e.TermAs[Real]("T.top(j, ξ)"), k, e.TermAs[Real]("ξ(1)"))))
								}))
							region := d.Have(
								"off the cone or the rectangle only the floor remains",
								"«above» = «typeCone» ∩ window_test_rectangle(T, j) ∩ «event»",
								Simp(Fwd(WindowTestProfileDef)),
								BySets(high, compare))
							d.Show(
								"intersect three Borel sets",
								region.Rw(),
								By(
									event,
									sigma,
									At(MomentumConeBorel, d.TermAs[Prod[Real, Real]]("T.window_type(j)")),
									At(rectangle, T, j),
									sigma_algebra.SigmaFiniteOperations.At(plane, borel)))
						})
				}))
			a.Show(
				"the rays give measurability",
				By(rays, sigma, measurable_function.RealMeasurableIffRay))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			T *Expr[WindowTest],
			j *Expr[Nat],
			k *Expr[Real],
			test, index Fact,
		) {
			windows := admissibleWindows(a, test)
			band := a.Have(
				"the radius band has positive lower endpoint and positive length",
				"&0 < fst(T.band(j)) ∧ fst(T.band(j)) < snd(T.band(j))",
				By(index, windows.At(j)))
			ends := a.Conjuncts(
				band,
				"the lower endpoint is positive",
				"the endpoints are strictly ordered")
			B, bound := a.ObtainAs[Real](
				"bound the top on the rectangle",
				"∃B:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ |T.top(j, ξ)| ≤ B",
				By(index, windows.At(j)))
			lower := a.TermAs[Real]("fst(T.band(j))")
			a.Show(
				"the band and the bound give a momentum window",
				Unfold(tensor_window.MomentumWindowDef),
				Unfold(tensor_window.MomentumProfileDef),
				SplitConjAll(
					Case(
						"the displayed function is measurable",
						By(index, windows.At(j), At(measurable, T, j, k))),
					Case(
						"the floor and a common upper bound enclose the values",
						Derive(func(b *Argument) {
							b.Take(b.TermAs[Real]("«upper»"))
							ξ := b.FixAs[Fun[Nat, Real]]()
							b.Assume()
							b.Cases(b.TermAs[Bool]("ξ ∈ window_test_rectangle(T, j)"))
							b.When(
								"on the rectangle",
								func(d *Argument, inside Fact) {
									d.Do(Simp(Fwd(WindowTestProfileDef)))
									rangeOfRadius := d.Unfolded(inside, WindowTestRectangleDef)
									d.Show(
										"apply the estimate at this radius",
										By(
											ends[0],
											rangeOfRadius,
											inside,
											bound.At(ξ),
											At(
												estimate,
												d.TermAs[Real]("«floor»"),
												d.TermAs[Real]("T.top(j, ξ)"),
												k,
												d.TermAs[Real]("ξ(1)"),
												lower,
												B)))
								})
							b.Otherwise(
								"outside the rectangle the floor itself suffices",
								Simp(Fwd(WindowTestProfileDef)),
								ByArith())
						})),
					Case(
						"below the band the profile is constant",
						Witness(lower),
						Simp(Fwd(WindowTestProfileDef), Fwd(WindowTestRectangleDef)),
						ByArith(ends[0])),
					Case(
						"the same band contains all departures from the floor",
						Witness(lower),
						Witness(a.TermAs[Real]("snd(T.band(j))")),
						Simp(Fwd(WindowTestProfileDef), Fwd(WindowTestRectangleDef)),
						ByArith(ends[1], ends[0])),
				))
		})
	}),
})}

// WindowTestProbeOn — a window of an admissible test gives a probe on its
// declared type at the rescaled valuation of its denominator.
var WindowTestProbeOn = windowTestProbeOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestProbeOn",
	Key:  "prop_a06cd69c5ef4390",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀j:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_test_on(K, Θ, T)",
			"j < T.windows",
		},
		Conclusion: "window_probe_on(rescaled_system(V, Z), " +
			"    T.window_type(j), " +
			"    window_probe(Z, T.window_type(j), «floor», «reading»))",
		Abbrev: Abbrev{
			{Name: "floor", Text: "T.site(T.window_leg(j), 1)"},
			{Name: "denominator valuation", Text: "rescaled_valuation(V, Z, T.denominator(j))"},
			{Name: "reading", Text: "window_test_profile(T, j, «denominator valuation»)"},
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
		j *Expr[Nat],
		system, test, index Fact,
	) {
		windows := admissibleWindows(a, test)
		across := a.Have(
			"the reading sector has positive length and lies in the type",
			"fst(T.window_across(j)) < snd(T.window_across(j)) ∧ "+
				"sector_within(T.window_across(j), T.window_type(j))",
			By(index, windows.At(j)))
		inclusion := a.Simplified(across, Fwd(plane_sector.SectorWithinDef))
		positive := a.Have(
			"the type has positive length",
			"fst(T.window_type(j)) < snd(T.window_type(j))",
			ByArith(inclusion))
		a.Show(
			"use the momentum window at the denominator valuation",
			By(
				index,
				positive,
				test,
				system,
				At(WindowTestMomentumWindow, K, Θ, T, j, a.TermAs[Real]("«denominator valuation»")),
				momentum_profile.WindowProbeOn.At(
					H,
					p,
					t,
					V,
					Z,
					a.TermAs[Prod[Real, Real]]("T.window_type(j)"),
					a.TermAs[Real]("«floor»"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("«reading»"))))
	}),
})}

func admissibleWindows(a *Argument, test Fact) Fact {
	return a.Conjuncts(
		a.Unfolded(test, WindowTestOnDef),
		"admissible variables",
		"sites in the plane",
		"separating taps",
		"admissible masks",
		"admissible windows")[4]
}
func profilePlane(a *Argument) (*Expr[Set[Fun[Nat, Real]]], *Expr[Set[Set[Fun[Nat, Real]]]], Fact) {
	sigma := a.Have(
		"the Borel sets form a sigma algebra on the plane",
		"sigma_algebra_on(vec_plane, «Borel»)",
		Simp(Fwd(euclidean.VecPlaneDef)),
		By(product_coordinates.BorelSetsSigmaAlgebra))
	return a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
		a.TermAs[Set[Set[Fun[Nat, Real]]]]("«Borel»"),
		sigma
}
func profileRadius(a *Argument) Fact {
	return a.Have(
		"the vertical coordinate is measurable",
		"real_measurable(vec_plane, «Borel», λξ:(num → real). ξ(1))",
		Simp(Fwd(euclidean.VecPlaneDef)),
		By(product_coordinates.CoordinateMeasurable))
}
