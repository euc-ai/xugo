// convolution_profile_bounds.go — the profiles at the bottom of the
// convolution window: the density profile of the input lines and the
// scaled input profile with its boundary charge are momentum profiles on
// each input sector, the residual of the output envelope over the rectangle
// is one on the hull, a line query is the profile probe of its affine
// profile, and the strips along the sector boundaries have as little
// capacity as required once the width is small and the scale large.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// Cover each momentum cone by countably many bounded radial bands.
func momentumConesBorel(arg *Argument, borel Fact) Fact {
	return arg.Have(
		"Momentum cones are Borel sets",
		"∀D₁:prod(real, real). momentum_cone(D₁) ∈ borel_sets(euclidean_topology(2))",
		Derive(func(arg *Argument) {
			arg.Fix("D₁")
			bands := arg.Have(
				"Intersect the cone with each closed bounded radial band",
				"∀n:num. "+
					"    {ξ:num → real | ξ ∈ momentum_cone(D₁) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ &n} ∈ "+
					"    borel_sets(euclidean_topology(2))",
				By(At(tensor_window.MomentumConeBandBorel, arg.Term("D₁"), arg.Term("&0"))))
			union := arg.Have(
				"Take the countable union of these Borel bands",
				"⋃image(λn:num. {ξ:num → real | ξ ∈ momentum_cone(D₁) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ &n}, 𝕌) ∈ "+
					"borel_sets(euclidean_topology(2))",
				By(
					bands,
					borel,
					At(
						sigma_algebra.SigmaAlgebraOnDef,
						arg.Term("vec_plane"),
						arg.Term("borel_sets(euclidean_topology(2))"))))
			cover := arg.Have(
				"Every radius in the cone lies in a bounded band",
				"∀ξ:(num → real). ξ ∈ momentum_cone(D₁) ⇒ &0 ≤ ξ(1) ∧ (∃n:num. ξ(1) ≤ &n)",
				Derive(func(arg *Argument) {
					arg.Fix("ξ")
					member := arg.Assume()
					_, upper := arg.Obtain(
						"Choose an integer strictly above the radius",
						"∃n:num. ξ(1) < &n * &1",
						ByArith(At(real_archimedean.Archimedean, arg.Term("&1"), arg.Term("ξ(1)"))))
					nonnegative := arg.Have(
						"Radii in a momentum cone are nonnegative",
						"&0 ≤ ξ(1)",
						BySets(member, tensor_window.MomentumConeDef))
					bound := arg.Have(
						"The chosen integer bounds this radius",
						"ξ(1) ≤ &n",
						ByArith(upper))
					arg.Do(By(Normalized, nonnegative, bound))
				}))
			identity := arg.Have(
				"Recover the cone by taking the union over all integers",
				"momentum_cone(D₁) = "+
					"⋃image(λn:num. {ξ:num → real | ξ ∈ momentum_cone(D₁) ∧ &0 ≤ ξ(1) ∧ ξ(1) ≤ &n}, 𝕌)",
				BySets(cover))
			arg.Do(By(identity, union))
		}))
}

// For both input estimates use the same positive envelope of a finite family
// of lines, read off the density profile's definition: its level sets are
// finite unions of linear inequalities. The facts are the definitional
// equations of the profile and the scores, the positive scale index, the
// grid and the positive height.
func inputDepthRegularity(
	arg *Argument,
	Dp *Arrow[Fun[Nat, Real], Real],
	g *Expr[Real],
	density, scores, scale, grid, height Fact,
) (Fact, Fact, Fact, Fact, Fact, Fact) {
	gridParts := arg.Conjuncts(
		arg.Unfolded(grid, ConvGridDef),
		"The slope jump exceeds twice the height",
		"The spacing is positive",
		"The first index is positive",
		"There is an active line")
	intercept := arg.Unfolded(scores, ConvScoresDef)
	envelope := arg.Unfolded(arg.Unfolded(density, ConvDensityProfileDef), ConvEnvelopeDef)
	positive := arg.Have(
		"All radial scale factors are positive",
		"&0 < &b ∧ &0 < g ∧ &0 < h ∧ &0 < ρ",
		ByArith(scale, gridParts[0], height, gridParts[1]))
	interceptBound := arg.Have(
		"Each intercept dominates the slope times half the spacing",
		"∀q:num. &(q + 1) * g * ρ / &2 ≤ σ(q)",
		Derive(func(arg *Argument) {
			arg.Fix("q")
			factors := arg.Have(
				"The integer multiplier is at least one",
				"&1 ≤ &(2 * m + q) ∧ &0 ≤ &(q + 1) * g * ρ",
				ByArith(gridParts[2], positive))
			arg.Do(ByArith(
				factors,
				intercept,
				At(
					real_order_ring.LessEqMulRight,
					arg.Term("&1"),
					arg.Term("&(2 * m + q)"),
					arg.Term("&(q + 1) * g * ρ"))))
		}))
	finite := arg.Have(
		"The guarded family of input lines is finite and nonempty",
		"finite({q:num | q < s + 1}) ∧ {q:num | q < s + 1} ≠ ∅",
		Derive(func(arg *Argument) {
			guard := arg.Have(
				"Include the guard line",
				"0 < s + 1",
				ByArith())
			arg.Do(BySets(guard, At(num_segment.FiniteBelowStrict, arg.Term("s + 1"))))
		}))
	envelopeBound := arg.Have(
		"The supremum bounds every line",
		"∀ξ:(num → real). "+
			"    (∀q:num. "+
			"        q < s + 1 ⇒ "+
			"        &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q) ≤ "+
			"        sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1}))) ∧ "+
			"    (∃q:num. "+
			"        q < s + 1 ∧ "+
			"        sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1})) = "+
			"        &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q))",
		Derive(func(arg *Argument) {
			arg.Fix("ξ")
			arg.Do(BySets(
				finite,
				At(
					real_sup_inf.FiniteImageExtrema,
					arg.Term("{q:num | q < s + 1}"),
					arg.Term("λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)"))))
		}))
	attained := arg.Have(
		"A single line realizes the radial profile",
		"∀ξ:(num → real). ∃q:num. "+
			"    q < s + 1 ∧ Dp(ξ) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)) / (&2 * (&b * ξ(1)))",
		Derive(func(arg *Argument) {
			arg.Fix("ξ")
			_, maximum := arg.Obtain(
				"Maximize the affine values over the guarded family",
				"∃q:num. "+
					"    q < s + 1 ∧ "+
					"    sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1})) = "+
					"    &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)",
				By(At(envelopeBound, arg.Term("ξ"))))
			arg.Take(arg.Term("q"))
			arg.Do(ByArith(maximum, envelope))
		}))
	bounds := arg.Have(
		"The radial profile is bounded and vanishes near the origin",
		"∀ξ:(num → real). &0 ≤ Dp(ξ) ∧ Dp(ξ) ≤ &(s + 1) * g ∧ (ξ(1) < ρ / (&4 * &b) ⇒ Dp(ξ) = &0)",
		Derive(func(arg *Argument) {
			arg.Fix("ξ")
			_, active := arg.Obtain(
				"Select a maximizing line",
				"∃q:num. "+
					"    q < s + 1 ∧ Dp(ξ) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)) / (&2 * (&b * ξ(1)))",
				By(At(attained, arg.Term("ξ"))))
			slope := arg.Have(
				"Its slope lies between zero and the largest slope",
				"&0 < &(q + 1) * g ∧ &(q + 1) * g ≤ &(s + 1) * g",
				ByArith(
					positive,
					active,
					At(real_order_ring.LessEqMulRight, arg.Term("&(q + 1)"), arg.Term("&(s + 1)"), g)))
			cost := arg.Have(
				"Its intercept is strictly positive",
				"&0 < σ(q) ∧ &(q + 1) * g * ρ / &2 ≤ σ(q)",
				ByArith(At(interceptBound, arg.Term("q")), positive, slope))
			profileBound := arg.Have(
				"Bound the profile by the maximal slope",
				"&0 ≤ Dp(ξ) ∧ Dp(ξ) ≤ &(s + 1) * g",
				Derive(func(arg *Argument) {
					lineBound := arg.Have(
						"The selected slope already bounds the profile",
						"&0 ≤ Dp(ξ) ∧ Dp(ξ) ≤ &(q + 1) * g",
						Derive(func(arg *Argument) {
							arg.Cases(arg.Term("&0 < &2 * (&b * ξ(1))"))
							arg.When(
								"Clear the positive scaled radius",
								func(arg *Argument, holds Fact) {
									product := arg.Have(
										"Recover the unnormalized positive part",
										"Dp(ξ) * (&2 * (&b * ξ(1))) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q))",
										ByArith(holds, active))
									estimate := arg.Have(
										"A positive intercept can only lower the linear bound",
										"&0 ≤ Dp(ξ) * (&2 * (&b * ξ(1))) ∧ Dp(ξ) * (&2 * (&b * ξ(1))) ≤ &(q + 1) * g * (&2 * (&b * ξ(1)))",
										ByArith(product, cost, slope, holds))
									arg.Do(ByArith(estimate, holds))
								})
							arg.Otherwise(
								"A nonpositive radius yields zero",
								func(arg *Argument, fails Fact) {
									arg.Do(ByArith(active, cost, slope, fails))
								})
						}))
					arg.Do(ByArith(lineBound, slope))
				}))
			small := arg.Have(
				"Translate the cutoff into the doubled scale",
				"ξ(1) < ρ / (&4 * &b) ⇒ &2 * (&b * ξ(1)) < ρ / &2",
				ByArith(positive))
			below := arg.Have(
				"The line stays below its intercept at small radii",
				"&2 * (&b * ξ(1)) < ρ / &2 ⇒ &(q + 1) * g * (&2 * (&b * ξ(1))) < &(q + 1) * g * ρ / &2",
				ByArith(slope))
			arg.Do(ByArith(profileBound, active, cost, small, below))
		}))
	borel := arg.Have(
		"The plane carries its Borel sigma algebra",
		"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
		By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
	coordinate := arg.Have(
		"The radial coordinate is measurable",
		"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(0)) ∧ "+
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
		By(
			At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("0")),
			At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("1")),
			euclidean.VecPlaneDef))
	cones := momentumConesBorel(arg, borel)
	measurable := arg.Have(
		"Read the profile through its superlevel sets",
		"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), Dp)",
		Derive(func(arg *Argument) {
			nonnegative := arg.Have(
				"The radial profile is nonnegative",
				"∀ξ:(num → real). ξ ∈ vec_plane ⇒ &0 ≤ Dp(ξ)",
				By(bounds))
			levels := arg.Have(
				"The superlevel set is a finite union at positive radius",
				"∀c:real. &0 ≤ c ⇒ {ξ:num → real | ξ ∈ vec_plane ∧ c < Dp(ξ)} ∈ borel_sets(euclidean_topology(2))",
				Derive(func(arg *Argument) {
					arg.Fix("c")
					level := arg.Assume()
					pieces := arg.Have(
						"Each affine inequality cuts out a Borel set",
						"∀q:num. "+
							"    {ξ:num → real | ξ ∈ vec_plane ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)} ∈ "+
							"    borel_sets(euclidean_topology(2))",
						Derive(func(arg *Argument) {
							arg.Fix("q")
							linear := arg.Have(
								"The rescaled linear radial function is measurable",
								"real_measurable(vec_plane, "+
									"    borel_sets(euclidean_topology(2)), "+
									"    λξ:(num → real). (&(q + 1) * g - c) * (&2 * &b) * ξ(1))",
								By(
									borel,
									coordinate,
									At(
										measurable_function.RealMeasurableScale,
										arg.Term("vec_plane"),
										arg.Term("borel_sets(euclidean_topology(2))"),
										arg.Term("λξ:(num → real). ξ(1)"),
										arg.Term("(&(q + 1) * g - c) * (&2 * &b)"))))
							arg.Do(By(
								borel,
								linear,
								At(
									measurable_function.RealMeasurableIffRay,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). (&(q + 1) * g - c) * (&2 * &b) * ξ(1)"))))
						}))
					union := arg.Have(
						"Take the union over the input lines",
						"⋃image(λq:num. {ξ:num → real | ξ ∈ vec_plane ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)}, "+
							"    {q:num | q < s + 1}) ∈ "+
							"borel_sets(euclidean_topology(2))",
						By(
							borel,
							finite,
							pieces,
							At(
								sigma_algebra.SigmaFiniteUnion,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term("λq:num. {ξ:num → real | ξ ∈ vec_plane ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)}"),
								arg.Term("{q:num | q < s + 1}"))))
					positiveRadius := arg.Have(
						"Restrict to strictly positive radii",
						"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∈ borel_sets(euclidean_topology(2))",
						By(
							borel,
							coordinate,
							At(
								measurable_function.RealMeasurableIffRay,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term("λξ:(num → real). ξ(1)"))))
					intersection := arg.Have(
						"Intersect with the radial half plane",
						"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∩ "+
							"⋃image(λq:num. {ξ:num → real | ξ ∈ vec_plane ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)}, "+
							"    {q:num | q < s + 1}) ∈ "+
							"borel_sets(euclidean_topology(2))",
						By(
							borel,
							union,
							positiveRadius,
							At(
								sigma_algebra.SigmaFiniteOperations,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"))))
					forward := arg.Have(
						"Every point above the threshold has an active line above it",
						Statement{
							Binders:    "∀ξ:(num → real).",
							Hypotheses: []string{"c < Dp(ξ)"},
							Conclusion: "&0 < ξ(1) ∧ (∃q:num. q < s + 1 ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1))",
						},
						Derive(func(arg *Argument) {
							arg.Fix("ξ")
							above := arg.Assume()
							positiveRadius := arg.Have(
								"The cutoff excludes nonpositive radii",
								"&0 < ξ(1)",
								ByArith(At(bounds, arg.Term("ξ")), above, level, positive))
							_, active := arg.Obtain(
								"Choose a maximizing line",
								"∃q:num. "+
									"    q < s + 1 ∧ Dp(ξ) = max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q)) / (&2 * (&b * ξ(1)))",
								By(At(attained, arg.Term("ξ"))))
							denominator := arg.Have(
								"The normalization denominator is positive",
								"&0 < &2 * (&b * ξ(1))",
								ByArith(positiveRadius, positive))
							excess := arg.Have(
								"Clear the denominator in the strict inequality",
								"c * (&2 * (&b * ξ(1))) < max(&0, &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q))",
								ByArith(above, active, denominator))
							inequality := arg.Have(
								"Isolate the intercept",
								"σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)",
								ByArith(excess, level, denominator))
							arg.Do(By(active, positiveRadius, inequality))
						}))
					reverse := arg.Have(
						"Any such line forces the profile above the threshold",
						Statement{
							Binders:    "∀ξ:(num → real). ∀q:num.",
							Hypotheses: []string{"&0 < ξ(1)", "q < s + 1", "σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)"},
							Conclusion: "c < Dp(ξ)",
						},
						Derive(func(arg *Argument) {
							arg.Fix("ξ")
							arg.Fix("q")
							witness := arg.Assume()
							minorant := arg.Have(
								"Bound this line by the supremum",
								"&(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q) ≤ "+
									"sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1}))",
								By(At(envelopeBound, arg.Term("ξ")), witness))
							denominator := arg.Have(
								"The normalization denominator is positive",
								"&0 < &2 * (&b * ξ(1))",
								ByArith(witness, positive))
							excess := arg.Have(
								"The supremum exceeds the scaled level",
								"c * (&2 * (&b * ξ(1))) < "+
									"max(&0, sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1})))",
								ByArith(witness, minorant))
							product := arg.Have(
								"Recover the unnormalized envelope",
								"Dp(ξ) * (&2 * (&b * ξ(1))) = "+
									"max(&0, sup(image(λq:num. &(q + 1) * g * (&2 * (&b * ξ(1))) - σ(q), {q:num | q < s + 1})))",
								ByArith(denominator, envelope))
							arg.Do(ByArith(denominator, excess, product))
						}))
					identity := arg.Have(
						"Combine the two implications for the superlevel set",
						"{ξ:num → real | ξ ∈ vec_plane ∧ c < Dp(ξ)} = "+
							"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∩ "+
							"⋃image(λq:num. {ξ:num → real | ξ ∈ vec_plane ∧ σ(q) < (&(q + 1) * g - c) * (&2 * &b) * ξ(1)}, "+
							"    {q:num | q < s + 1})",
						BySets(forward, reverse))
					arg.Do(By(identity, positiveRadius, intersection))
				}))
			arg.Do(By(
				levels,
				borel,
				nonnegative,
				At(
					measurable_function.RealMeasurableIffNonnegRay,
					arg.Term("vec_plane"),
					arg.Term("borel_sets(euclidean_topology(2))"),
					Dp)))
		}))
	return positive, bounds, borel, coordinate, cones, measurable
}

// StripCapacity — for two sectors of a convolution window and a
// capacity budget e there are a strip width η below half the sector width,
// a spacing d at most l / 4 with d · (fst(I₂) − fst(I₁)) ≤ η · l, and a
// threshold N such that at every scale index r ≥ N the strips of the 2k
// inputs together have capacity at most e: the angular density at the unit
// depth site is at most one half, so each boundary band has mass at most
// half its width times log(u / L), and the width is chosen before the
// spacing so the estimate is uniform in the grid.
var StripCapacity = stripCapacityThm{family.Add(registry.ProofEntry{
	Name: "StripCapacity",
	Key:  "prop_ba60425c3a7429c3",
	Reading: "The two sectors are nondegenerate, separated and of one width, the height, the " +
		"inner radius and the budget are positive, and the outer radius exceeds the inner. The " +
		"strip of the input i at the scale index r charges 4h to the momenta whose scaled radius " +
		"lies between l / 4 and u and whose scaled momentum leaves the sector of the input " +
		"narrowed by η; the bound holds at every scale index from N on, with one η and one d.",
	Build: family.Theorem(Statement{
		Binders: "∀I₁ I₂:prod(real, real). ∀h l u e:real. ∀k:num.",
		Hypotheses: []string{
			"two_sectors(I₁, I₂)",
			"&0 < h",
			"&0 < l",
			"l < u",
			"&0 < e",
			"0 < k",
		},
		Conclusion: "∃η d:real. ∃N:num. " +
			"    &0 < η ∧ " +
			"    &2 * η < snd(I₁) - fst(I₁) ∧ " +
			"    &0 < d ∧ " +
			"    &4 * d ≤ l ∧ " +
			"    d * (fst(I₂) - fst(I₁)) ≤ η * l ∧ " +
			"    (∀r:num. " +
			"        0 < r ∧ N ≤ r ⇒ " +
			"        Σ_{i<2 * k} capacity_integral(conv_sector(k, I₁, I₂, i), conv_strip(k, I₁, I₂, r, h, l, u, η, i)) ≤ " +
			"        e)",
	}, func(
		arg *Argument,
		I1, I2 *Expr[Prod[Real, Real]],
		h, l, u, e *Expr[Real],
		k *Expr[Nat],
		sectors, height, start, radii, accuracy, length Fact,
	) {
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectors, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		leftWidth, separation, equalWidths := sectorParts[0], sectorParts[1], sectorParts[2]
		lower := arg.Let("L", arg.Term("l / &4"))
		logarithm := arg.Let("C", arg.Term("log(u / L)"))
		allowance := arg.Let("δ", arg.Term("e / &(2 * k) / &2"))
		interval := arg.Have(
			"The rescaled lower radius is positive and below the upper radius",
			"&0 < L ∧ L < u",
			ByArith(lower, start, radii))
		ratio := arg.Have(
			"The ratio of radii exceeds one",
			"&1 < u / L",
			ByArith(interval))
		logPositive := arg.Have(
			"Its logarithm is positive",
			"&0 < C",
			ByArith(logarithm, ratio, At(real_exp_log.LogPos, arg.Term("u / L"))))
		budget := arg.Have(
			"The allowance for each limit and each approximation is positive",
			"&0 < δ",
			ByArith(allowance, accuracy, length))
		width := arg.Let("η", arg.Term("min((snd(I₁) - fst(I₁)) / &4, δ / (&4 * h * C))"))
		narrow := arg.Have(
			"Choose a strip narrow enough for the angular and capacity bounds",
			"&0 < η ∧ &2 * η < snd(I₁) - fst(I₁) ∧ &4 * h * η * C ≤ δ",
			ByArith(
				width,
				height,
				logPositive,
				budget,
				leftWidth,
				At(real_sup_inf.RealMinDef, arg.Term("(snd(I₁) - fst(I₁)) / &4"), arg.Term("δ / (&4 * h * C)"))))
		second := arg.Have(
			"The same width fits the second sector",
			"&2 * η < snd(I₂) - fst(I₂) ∧ &0 < fst(I₂) - fst(I₁)",
			ByArith(narrow, equalWidths, separation, leftWidth))
		tolerance := arg.Let("d", arg.Term("min(L, η * l / (fst(I₂) - fst(I₁)))"))
		spacing := arg.Have(
			"Restrict the spacing to control both the radial and the angular displacement",
			"&0 < d ∧ &4 * d ≤ l ∧ d * (fst(I₂) - fst(I₁)) ≤ η * l",
			ByArith(
				tolerance,
				lower,
				narrow,
				start,
				second,
				At(real_sup_inf.RealMinDef, arg.Term("L"), arg.Term("η * l / (fst(I₂) - fst(I₁))"))))
		profile := arg.Let(
			"H",
			arg.Term(
				"λJ:prod(real, real). λξ:(num → real). "+
					"    COND(l < &4 * ξ(1) ∧ ξ(1) < u ∧ ξ ∉ momentum_cone((fst(J) + η, snd(J) - η)), &4 * h, &0)"))
		capacities := arg.Let(
			"F",
			arg.Term(
				"λJ:prod(real, real). λr:num. capacity_integral(J, λξ:(num → real). H(J, λi:num. &r * ξ(i)))"))
		integral := arg.Let("W", arg.Term("λJ:prod(real, real). window_integral(J, H(J))"))
		convergence := arg.Have(
			"Strip capacities converge to a uniformly small limit on either sector",
			"∀J:prod(real, real). &2 * η < snd(J) - fst(J) ⇒ F(J) ⟶ W(J) ∧ W(J) ≤ &4 * h * η * C",
			Derive(func(arg *Argument) {
				measure := arg.Have(
					"Use the window measure on the plane",
					"measure_on(vec_plane, borel_sets(euclidean_topology(2)), window_measure)",
					Derive(func(arg *Argument) {
						base := arg.Have(
							"Begin with the underlying plane measure",
							"measure_on(vec_plane, borel_sets(euclidean_topology(2)), product_lebesgue(2))",
							By(euclidean.VecPlaneDef, At(product_coordinates.ProductLebesgueMeasureOn, arg.Term("2"))))
						sigma := arg.Have(
							"The plane carries its Borel sigma algebra",
							"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
							By(euclidean.VecPlaneDef, At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2"))))
						coordinate := arg.Have(
							"The radial coordinate is measurable",
							"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
							By(
								At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("1")),
								euclidean.VecPlaneDef))
						norm := arg.Have(
							"The norm is measurable",
							"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ‖ξ‖_2)",
							By(
								euclidean.VecPlaneDef,
								At(euclidean_topology.NormContinuous, arg.Term("2")),
								At(
									lattice_poisson.EuclideanContinuousMeasurable, arg.Term("2"), arg.Term("λξ:(num → real). ‖ξ‖_2"))))
						square := arg.Have(
							"Its square is measurable",
							"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2)",
							By(
								sigma,
								norm,
								At(
									measurable_function.RealMeasurableMul,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). ‖ξ‖_2"),
									arg.Term("λξ:(num → real). ‖ξ‖_2"))))
						cube := arg.Have(
							"Its cube is measurable",
							"real_measurable(vec_plane, "+
								"    borel_sets(euclidean_topology(2)), "+
								"    λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)",
							By(
								sigma,
								square,
								norm,
								At(
									measurable_function.RealMeasurableMul,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2"),
									arg.Term("λξ:(num → real). ‖ξ‖_2"))))
						cuts := arg.Have(
							"Each strict upper level set of the density is Borel",
							"∀r:real. "+
								"    {ξ:num → real | "+
								"        ξ ∈ vec_plane ∧ extended_of_real(r) < extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3))} ∈ "+
								"    borel_sets(euclidean_topology(2))",
							Derive(func(arg *Argument) {
								arg.Fix("r")
								scaled := arg.Have(
									"Scale the cube by the threshold",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2))",
									By(
										sigma,
										cube,
										At(
											measurable_function.RealMeasurableScale,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term("λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2"),
											arg.Term("-max(r, &0) * &2"))))
								difference := arg.Have(
									"Add the radial coordinate",
									"real_measurable(vec_plane, "+
										"    borel_sets(euclidean_topology(2)), "+
										"    λξ:(num → real). ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2))",
									By(
										sigma,
										scaled,
										coordinate,
										At(
											measurable_function.RealMeasurableAdd,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term("λξ:(num → real). ξ(1)"),
											arg.Term("λξ:(num → real). -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)"))))
								positive := arg.Have(
									"Take the positive set of this measurable function",
									"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)} ∈ "+
										"borel_sets(euclidean_topology(2))",
									By(
										sigma,
										difference,
										At(
											measurable_function.RealMeasurableIffRay,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term("λξ:(num → real). ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)"))))
								compare := arg.Have(
									"Clearing the denominator yields exactly this positivity condition",
									"∀ξ:(num → real). "+
										"    extended_of_real(r) < extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3)) ⇔ "+
										"    &0 < ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)",
									Derive(func(arg *Argument) {
										arg.Fix("ξ")
										bound := arg.Have(
											"The norm dominates the absolute radial coordinate",
											"|ξ(1)| ≤ ‖ξ‖_2",
											ByArith(At(euclidean.ComponentLeNorm, arg.Term("2"), arg.Term("1"), arg.Term("ξ"))))
										power := arg.Have(
											"Expand the cube",
											"‖ξ‖_2 ^ 3 = ‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2",
											ByArith(
												At(real_pow.PowAddOne, arg.Term("‖ξ‖_2"), arg.Term("2")),
												At(real_pow.PowTwo, arg.Term("‖ξ‖_2"))))
										arg.Do(Simp(Fwd(extended_nonneg_real.OfRealLt)))
										arg.Cases(arg.Term("&0 < ‖ξ‖_2"))
										arg.When(
											"Multiply by the positive denominator",
											func(arg *Argument, holds Fact) {
												denominator := arg.Have(
													"Twice the cube is positive",
													"&0 < &2 * ‖ξ‖_2 ^ 3",
													ByArith(holds, power))
												inequality := arg.Have(
													"Clear the denominator at the nonnegative threshold",
													"max(r, &0) < ξ(1) / (&2 * ‖ξ‖_2 ^ 3) ⇔ &0 < ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)",
													ByArith(
														denominator,
														power,
														At(
															real_order_field.LessThanDivMulLeft,
															arg.Term("max(r, &0)"),
															arg.Term("ξ(1)"),
															arg.Term("&2 * ‖ξ‖_2 ^ 3"))))
												arg.Do(By(
													inequality,
													At(real_sup_inf.MaxLessThan, arg.Term("r"), arg.Term("&0"), arg.Term("ξ(1) / (&2 * ‖ξ‖_2 ^ 3)"))))
											})
										arg.Otherwise(
											"Both the numerator and denominator vanish",
											func(arg *Argument, fails Fact) {
												origin := arg.Have(
													"A vanishing norm forces the radial coordinate to vanish",
													"‖ξ‖_2 = &0 ∧ ξ(1) = &0",
													ByArith(fails, bound, At(real_sgn_abs.AbsBounds, arg.Term("ξ(1)"), arg.Term("‖ξ‖_2"))))
												arg.Do(ByArith(
													origin,
													power,
													At(real_field.RealDivDef, arg.Term("ξ(1)"), arg.Term("&2 * ‖ξ‖_2 ^ 3"))))
											})
									}))
								equality := arg.Have(
									"Identify the two level sets",
									"{ξ:num → real | "+
										"    ξ ∈ vec_plane ∧ extended_of_real(r) < extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3))} = "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1) + -max(r, &0) * &2 * (‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2)}",
									BySets(compare))
								arg.Do(By(positive, equality))
							}))
						density := arg.Have(
							"The extended density is measurable",
							"extended_measurable(vec_plane, "+
								"    borel_sets(euclidean_topology(2)), "+
								"    λξ:(num → real). extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3)))",
							By(
								sigma,
								cuts,
								At(
									measurable_function.ExtendedMeasurableIffRay,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3))"))))
						arg.Do(By(
							base,
							density,
							tensor_window.WindowMeasureDef,
							At(
								density_measure.DensityMeasure,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term("product_lebesgue(2)"),
								arg.Term("λξ:(num → real). extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3))"))))
					}))
				angular := arg.Have(
					"The sector width of a strip is at most half its angular length",
					"∀K:prod(real, real). snd(K) - fst(K) = η ⇒ sector_width(K, {depth_site(&1)}) ≤ &1 / &2 * η",
					Derive(func(arg *Argument) {
						arg.Fix("K")
						length := arg.Assume()
						ordered := arg.Have(
							"This interval is ordered",
							"fst(K) ≤ snd(K)",
							ByArith(length, narrow))
						continuous := arg.Have(
							"The angular integrand is continuous on the interval",
							"real_continuous_on(⟦fst(K), snd(K)⟧, "+
								"    λx:real. "+
								"        plane_support({depth_site(&1)}, slope_direction(x)) / "+
								"        (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)))",
							BySets(
								At(finite_set.FiniteSing, arg.Term("depth_site(&1)")),
								At(plane_sector.SectorWidthIntegrandContinuous, arg.Term("{depth_site(&1)}")),
								At(
									real_continuous.ContinuousOnSubset,
									arg.Term(
										"λx:real. "+
											"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
											"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
									arg.TermAs[Set[Real]]("𝕌"),
									arg.Term("⟦fst(K), snd(K)⟧"))))
						area := arg.Have(
							"Integrate it to obtain the sector width",
							"real_has_integral(λx:real. "+
								"        plane_support({depth_site(&1)}, slope_direction(x)) / "+
								"        (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)), "+
								"    fst(K), "+
								"    snd(K), "+
								"    sector_width(K, {depth_site(&1)}))",
							By(
								continuous,
								ordered,
								At(
									real_integral.ContinuousHasIntegral,
									arg.Term(
										"λx:real. "+
											"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
											"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
									arg.Term("fst(K)"),
									arg.Term("snd(K)")),
								At(plane_sector.SectorWidthDef, arg.Term("K"), arg.Term("{depth_site(&1)}"))))
						pointwise := arg.Have(
							"The integrand is bounded by one half",
							Statement{
								Binders:    "∀x:real.",
								Hypotheses: []string{"fst(K) ≤ x", "x ≤ snd(K)"},
								Conclusion: "plane_support({depth_site(&1)}, slope_direction(x)) / " +
									"(&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)) ≤ " +
									"&1 / &2",
							},
							Derive(func(arg *Argument) {
								arg.Fix("x")
								arg.Assume()
								support := arg.Have(
									"Evaluate support at the unit depth site",
									"plane_support({depth_site(&1)}, slope_direction(x)) = &1",
									Derive(func(arg *Argument) {
										arg.Do(Simp(
											Fwd(finite_polyhedra.PointSupport),
											Fwd(finite_polyhedra.PlaneDotCoordinates),
											Fwd(plane_sector.DepthSiteDef),
											Fwd(plane_sector.SlopeDirectionDef)))
										arg.Do(ByArith())
									}))
								root := arg.Have(
									"The square root factor is at least one",
									"&1 ≤ &1 + x ^ 2 ∧ &1 ≤ real_sqrt(&1 + x ^ 2)",
									ByArith(At(real_sqrt.SqrtLowerBound, arg.Term("&1"), arg.Term("&1 + x ^ 2"))))
								denominator := arg.Have(
									"The denominator is at least two",
									"&2 ≤ &2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)",
									ByArith(root))
								arg.Do(ByArith(
									support,
									denominator,
									root,
									At(
										real_order_field.LessEqDivMulRight,
										arg.Term("&1"),
										arg.Term("&1 / &2"),
										arg.Term("&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2)"))))
							}))
						arg.Do(By(
							pointwise,
							ordered,
							length,
							area,
							At(real_integral.HasIntegralConst, arg.Term("fst(K)"), arg.Term("snd(K)"), arg.Term("&1 / &2")),
							At(
								real_integral.HasIntegralLessEq,
								arg.Term(
									"λx:real. "+
										"    plane_support({depth_site(&1)}, slope_direction(x)) / "+
										"    (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"),
								arg.Term("λx:real. &1 / &2"),
								arg.Term("fst(K)"),
								arg.Term("snd(K)"),
								arg.Term("sector_width(K, {depth_site(&1)})"),
								arg.Term("&1 / &2 * (snd(K) - fst(K))"))))
					}))
				arg.Fix("J")
				wide := arg.Assume()
				region := arg.Let(
					"E",
					arg.Term(
						"{ξ:num → real | "+
							"    ξ ∈ momentum_cone(J) ∧ L < ξ(1) ∧ ξ(1) < u ∧ ξ ∉ momentum_cone((fst(J) + η, snd(J) - η))}"))
				measurable := arg.Have(
					"The strip region is Borel",
					"E ∈ borel_sets(euclidean_topology(2))",
					Derive(func(arg *Argument) {
						sigma := arg.Have(
							"Use the Borel sigma algebra",
							"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
							By(
								measure,
								At(
									measure_space.MeasureSigmaAlgebra,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("window_measure"))))
						union := arg.Have(
							"Finite unions preserve measurability",
							Statement{
								Binders: "∀A B:set(num → real).",
								Hypotheses: []string{
									"A ∈ borel_sets(euclidean_topology(2))",
									"B ∈ borel_sets(euclidean_topology(2))",
								},
								Conclusion: "A ∪ B ∈ borel_sets(euclidean_topology(2)) ∧ " +
									"A ∩ B ∈ borel_sets(euclidean_topology(2)) ∧ " +
									"A ∖ B ∈ borel_sets(euclidean_topology(2))",
							},
							By(
								sigma,
								At(
									sigma_algebra.SigmaFiniteOperations,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"))))
						closed := arg.Let("B", arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}"))
						low := arg.Let("P", arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ L}"))
						high := arg.Let("Q", arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ u ≤ ξ(1) ∧ ξ(1) ≤ u}"))
						inner := arg.Let(
							"S", arg.Term("{ξ:num → real | ξ ∈ momentum_cone((fst(J) + η, snd(J) - η)) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}"))
						bands := arg.Have(
							"The closed band, both endpoint slices and the inner band are measurable",
							"B ∈ borel_sets(euclidean_topology(2)) ∧ "+
								"P ∈ borel_sets(euclidean_topology(2)) ∧ "+
								"Q ∈ borel_sets(euclidean_topology(2)) ∧ "+
								"S ∈ borel_sets(euclidean_topology(2))",
							By(
								closed,
								low,
								high,
								inner,
								At(tensor_window.MomentumConeBandBorel, arg.Term("J"), arg.Term("L"), u),
								At(tensor_window.MomentumConeBandBorel, arg.Term("J"), arg.Term("L"), arg.Term("L")),
								At(tensor_window.MomentumConeBandBorel, arg.Term("J"), u, u),
								At(tensor_window.MomentumConeBandBorel, arg.Term("(fst(J) + η, snd(J) - η)"), arg.Term("L"), u)))
						ends := arg.Have(
							"Unite the two slices",
							"P ∪ Q ∈ borel_sets(euclidean_topology(2))",
							By(bands, At(union, arg.Term("P"), arg.Term("Q"))))
						excluded := arg.Have(
							"Include the inner sector in the excluded set",
							"P ∪ Q ∪ S ∈ borel_sets(euclidean_topology(2))",
							By(bands, ends, At(union, arg.Term("P ∪ Q"), arg.Term("S"))))
						remainder := arg.Have(
							"Remove this union from the closed band",
							"B ∖ (P ∪ Q ∪ S) ∈ borel_sets(euclidean_topology(2))",
							By(bands, excluded, At(union, arg.Term("B"), arg.Term("P ∪ Q ∪ S"))))
						identify := arg.Have(
							"The remainder is exactly the strip",
							"E = B ∖ (P ∪ Q ∪ S)",
							Derive(func(arg *Argument) {
								open := arg.Have(
									"Removing the endpoint slices makes the radius bounds strict",
									"∀t:real. L < t ∧ t < u ⇔ L ≤ t ∧ t ≤ u ∧ ¬(L ≤ t ∧ t ≤ L) ∧ ¬(u ≤ t ∧ t ≤ u)",
									Derive(func(arg *Argument) {
										arg.Fix("t")
										arg.Do(ByArith())
									}))
								arg.Do(BySets(open, closed, low, high, inner, region))
							}))
						arg.Do(By(Normalized, remainder, identify))
					}))
				indicator := arg.Have(
					"The restricted strip profile is a constant on this region and zero elsewhere",
					"(λξ:(num → real). COND(ξ ∈ momentum_cone(J), H(J, ξ), &0)) = "+
						"λξ:(num → real). COND(ξ ∈ E, &4 * h, &0)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("ξ")
						membership := arg.Have(
							"Expand membership in the strip",
							"ξ ∈ E ⇔ ξ ∈ momentum_cone(J) ∧ L < ξ(1) ∧ ξ(1) < u ∧ ξ ∉ momentum_cone((fst(J) + η, snd(J) - η))",
							BySets(region))
						arg.Do(Simp(Fwd(profile)))
						radius := arg.Have(
							"Rewrite the rescaled lower cutoff",
							"L < ξ(1) ⇔ l < &4 * ξ(1)",
							ByArith(lower))
						arg.Do(By(radius, membership))
					}))
				mass := arg.Have(
					"Both boundary pieces together have mass at most the width times the logarithm",
					"extended_to_real(window_measure(E)) ≤ η * C",
					Derive(func(arg *Argument) {
						sigma := arg.Have(
							"Use the Borel sigma algebra",
							"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
							By(
								measure,
								At(
									measure_space.MeasureSigmaAlgebra,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("window_measure"))))
						union := arg.Have(
							"Finite unions preserve measurability",
							Statement{
								Binders: "∀A B:set(num → real).",
								Hypotheses: []string{
									"A ∈ borel_sets(euclidean_topology(2))",
									"B ∈ borel_sets(euclidean_topology(2))",
								},
								Conclusion: "A ∪ B ∈ borel_sets(euclidean_topology(2)) ∧ " +
									"A ∩ B ∈ borel_sets(euclidean_topology(2)) ∧ " +
									"A ∖ B ∈ borel_sets(euclidean_topology(2))",
							},
							By(
								sigma,
								At(
									sigma_algebra.SigmaFiniteOperations,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"))))
						left := arg.Let(
							"A", arg.Term("{ξ:num → real | ξ ∈ momentum_cone((fst(J), fst(J) + η)) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}"))
						right := arg.Let(
							"B", arg.Term("{ξ:num → real | ξ ∈ momentum_cone((snd(J) - η, snd(J))) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}"))
						pieces := arg.Have(
							"Both closed boundary bands are measurable",
							"A ∈ borel_sets(euclidean_topology(2)) ∧ B ∈ borel_sets(euclidean_topology(2))",
							By(
								left,
								right,
								At(tensor_window.MomentumConeBandBorel, arg.Term("(fst(J), fst(J) + η)"), arg.Term("L"), u),
								At(tensor_window.MomentumConeBandBorel, arg.Term("(snd(J) - η, snd(J))"), arg.Term("L"), u)))
						combined := arg.Have(
							"Their union is measurable",
							"A ∪ B ∈ borel_sets(euclidean_topology(2))",
							By(pieces, At(union, arg.Term("A"), arg.Term("B"))))
						geometry := arg.Have(
							"The strip lies in the union of two disjoint boundary bands",
							"∀ξ:(num → real). (ξ ∈ E ⇒ ξ ∈ A ∨ ξ ∈ B) ∧ ¬(ξ ∈ A ∧ ξ ∈ B)",
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								membership := arg.Have(
									"Read the strip inequalities",
									"ξ ∈ E ⇔ ξ ∈ momentum_cone(J) ∧ L < ξ(1) ∧ ξ(1) < u ∧ ξ ∉ momentum_cone((fst(J) + η, snd(J) - η))",
									BySets(region))
								outer := arg.Have(
									"Expand the outer sector",
									"ξ ∈ momentum_cone(J) ⇔ ξ ∈ vec_plane ∧ &0 ≤ ξ(1) ∧ fst(J) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(J) * ξ(1)",
									BySets(At(tensor_window.MomentumConeDef, arg.Term("J"))))
								inner := arg.Have(
									"Expand the inner sector",
									"ξ ∈ momentum_cone((fst(J) + η, snd(J) - η)) ⇔ "+
										"ξ ∈ vec_plane ∧ &0 ≤ ξ(1) ∧ (fst(J) + η) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ (snd(J) - η) * ξ(1)",
									Derive(func(arg *Argument) {
										arg.Do(Simp(Fwd(tensor_window.MomentumConeDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
										arg.Do(BySets())
									}))
								low := arg.Have(
									"Read the left boundary band",
									"ξ ∈ A ⇔ "+
										"ξ ∈ vec_plane ∧ "+
										"&0 ≤ ξ(1) ∧ "+
										"fst(J) * ξ(1) ≤ ξ(0) ∧ "+
										"ξ(0) ≤ (fst(J) + η) * ξ(1) ∧ "+
										"L ≤ ξ(1) ∧ "+
										"ξ(1) ≤ u",
									Derive(func(arg *Argument) {
										arg.Do(Simp(Fwd(left), Fwd(tensor_window.MomentumConeDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
										arg.Do(BySets())
									}))
								high := arg.Have(
									"Read the right boundary band",
									"ξ ∈ B ⇔ "+
										"ξ ∈ vec_plane ∧ "+
										"&0 ≤ ξ(1) ∧ "+
										"(snd(J) - η) * ξ(1) ≤ ξ(0) ∧ "+
										"ξ(0) ≤ snd(J) * ξ(1) ∧ "+
										"L ≤ ξ(1) ∧ "+
										"ξ(1) ≤ u",
									Derive(func(arg *Argument) {
										arg.Do(Simp(Fwd(right), Fwd(tensor_window.MomentumConeDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
										arg.Do(BySets())
									}))
								arg.Do(ByArith(membership, low, high, outer, inner, interval, wide))
							}))
						disjoint := arg.Have(
							"Pass to set containment and disjointness",
							"E ⊆ A ∪ B ∧ A ∩ B = ∅",
							BySets(geometry))
						monotone := arg.Have(
							"Enlarge the strip to the union",
							"window_measure(E) ≤ window_measure(A ∪ B)",
							By(
								disjoint,
								measurable,
								combined,
								measure,
								At(
									measure_space.MeasureMono,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("window_measure"),
									arg.Term("E"),
									arg.Term("A ∪ B"))))
						sum := arg.Have(
							"Add the measures of the disjoint bands",
							"window_measure(A ∪ B) = window_measure(A) + window_measure(B)",
							By(
								disjoint,
								pieces,
								measure,
								At(
									measure_space.MeasureAdditive,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("window_measure"),
									arg.Term("A"),
									arg.Term("B"))))
						bandBound := arg.Have(
							"Bound either band by half the angular and radial product",
							Statement{
								Binders:    "∀K:prod(real, real).",
								Hypotheses: []string{"snd(K) - fst(K) = η"},
								Conclusion: "window_measure({ξ:num → real | ξ ∈ momentum_cone(K) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}) ≤ " +
									"extended_of_real(&1 / &2 * η * C)",
							},
							Derive(func(arg *Argument) {
								arg.Fix("K")
								length := arg.Assume()
								ordered := arg.Have(
									"Both parameter intervals are ordered",
									"fst(K) ≤ snd(K) ∧ L ≤ u",
									ByArith(length, narrow, interval))
								exact := arg.Have(
									"Compute the measure of the closed band",
									"window_measure({ξ:num → real | ξ ∈ momentum_cone(K) ∧ L ≤ ξ(1) ∧ ξ(1) ≤ u}) = "+
										"extended_of_real(sector_width(K, {depth_site(&1)}) * C)",
									By(
										logarithm,
										ordered,
										interval,
										At(momentum_profile.WindowMeasureBand, arg.Term("K"), arg.Term("L"), u)))
								estimate := arg.Have(
									"Apply the sector width bound",
									"sector_width(K, {depth_site(&1)}) * C ≤ &1 / &2 * η * C",
									ByArith(length, logPositive, At(angular, arg.Term("K"))))
								arg.Do(By(
									exact,
									estimate,
									At(
										extended_nonneg_real.OfRealMono,
										arg.Term("sector_width(K, {depth_site(&1)}) * C"),
										arg.Term("&1 / &2 * η * C"))))
							}))
						widths := arg.Have(
							"Both angular intervals have the chosen width",
							"snd((fst(J), fst(J) + η)) - fst((fst(J), fst(J) + η)) = η ∧ "+
								"snd((snd(J) - η, snd(J))) - fst((snd(J) - η, snd(J))) = η",
							Derive(func(arg *Argument) {
								arg.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
								arg.Do(ByArith())
							}))
						bounds := arg.Have(
							"Apply the band bound at both endpoints",
							"window_measure(A) ≤ extended_of_real(&1 / &2 * η * C) ∧ "+
								"window_measure(B) ≤ extended_of_real(&1 / &2 * η * C)",
							By(
								left,
								right,
								widths,
								At(bandBound, arg.Term("(fst(J), fst(J) + η)")),
								At(bandBound, arg.Term("(snd(J) - η, snd(J))"))))
						halves := arg.Have(
							"The two nonnegative bounds add up to the required product",
							"&0 ≤ &1 / &2 * η * C ∧ &0 ≤ η * C ∧ &1 / &2 * η * C + &1 / &2 * η * C = η * C",
							ByArith(narrow, logPositive))
						addition := arg.Have(
							"Add the two bounds as extended reals",
							"extended_of_real(&1 / &2 * η * C) + extended_of_real(&1 / &2 * η * C) = extended_of_real(η * C)",
							By(
								halves,
								At(extended_nonneg_real.OfRealAdd, arg.Term("&1 / &2 * η * C"), arg.Term("&1 / &2 * η * C"))))
						total := arg.Have(
							"Bound the measure of the union",
							"window_measure(A ∪ B) ≤ extended_of_real(η * C)",
							By(
								bounds,
								sum,
								addition,
								At(
									extended_nonneg_real.AddLeAdd,
									arg.Term("window_measure(A)"),
									arg.Term("window_measure(B)"),
									arg.Term("extended_of_real(&1 / &2 * η * C)"),
									arg.Term("extended_of_real(&1 / &2 * η * C)"))))
						arg.Do(By(
							monotone,
							total,
							halves,
							At(
								extended_nonneg_real.LeTrans,
								arg.Term("window_measure(E)"),
								arg.Term("window_measure(A ∪ B)"),
								arg.Term("extended_of_real(η * C)")),
							At(extended_nonneg_real.LeOfRealFinite, arg.Term("window_measure(E)"), arg.Term("η * C"))))
					}))
				ordered := arg.Have(
					"The sector and the radial interval are ordered",
					"fst(J) < snd(J) ∧ L ≤ u",
					ByArith(wide, interval, narrow))
				sigma := arg.Have(
					"Use the Borel sigma algebra",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(
						measure,
						At(
							measure_space.MeasureSigmaAlgebra,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("window_measure"))))
				measurableProfile := arg.Have(
					"The restricted strip profile is measurable",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(J), H(J, ξ), &0))",
					By(
						indicator,
						measurable,
						sigma,
						At(
							measurable_function.RealMeasurableIndicator,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("E"),
							arg.Term("&4 * h"))))
				bounded := arg.Have(
					"The strip height bounds the profile",
					"∃B:real. ∀ξ:(num → real). ξ ∈ momentum_cone(J) ⇒ |H(J, ξ)| ≤ B",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("&4 * h"))
						arg.Fix("ξ")
						arg.Assume()
						arg.Do(Simp(Fwd(profile)))
						arg.Do(ByArith(height))
					}))
				vanishing := arg.Have(
					"The profile vanishes below the lower cutoff",
					"∀ξ:(num → real). ξ ∈ momentum_cone(J) ∧ &0 < ξ(1) ∧ (ξ(1) < L ∨ u < ξ(1)) ⇒ H(J, ξ) = &0",
					Derive(func(arg *Argument) {
						arg.Fix("ξ")
						member := arg.Assume()
						arg.Do(Simp(Fwd(profile)))
						arg.Do(ByArith(member, lower))
					}))
				arg.Do(SplitConj(Case(
					"Apply convergence to the strip profile",
					Derive(func(arg *Argument) {
						arg.Do(Simp(Fwd(capacities), Fwd(integral)))
						arg.Do(By(
							ordered,
							interval,
							measurableProfile,
							bounded,
							vanishing,
							At(momentum_profile.WindowMeasureLimit, arg.Term("J"), arg.Term("L"), u, arg.Term("H(J)"))))
					})), Case(
					"Use the mass estimate to bound its integral",
					Derive(func(arg *Argument) {
						arg.Do(Simp(Fwd(integral), Fwd(tensor_window.WindowIntegralDef), Fwd(indicator)))
						arg.Do(ByArith(
							measure,
							measurable,
							height,
							mass,
							At(
								measure_integral.IntegralIndicator,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term("window_measure"),
								arg.Term("E"),
								arg.Term("&4 * h"))))
					}))))
			}))
		_, simultaneous := arg.Obtain(
			"Choose a common threshold for convergence on both sectors",
			"∃N:num. ∀r:num. N ≤ r ⇒ |F(I₁, r) - W(I₁)| < δ ∧ |F(I₂, r) - W(I₂)| < δ",
			By(
				budget,
				narrow,
				second,
				At(convergence, I1),
				At(convergence, I2),
				At(
					real_sequences.LimitCommonIndex,
					arg.Term("F(I₁)"),
					arg.Term("F(I₂)"),
					arg.Term("W(I₁)"),
					arg.Term("W(I₂)"),
					arg.Term("δ"))))
		arg.Take(arg.Term("η"))
		arg.Take(arg.Term("d"))
		arg.Take(arg.Term("N"))
		sum := arg.Have(
			"Bound the total strip capacity at every sufficiently large scale",
			"∀r:num. 0 < r ∧ N ≤ r ⇒ Σ_{i<2 * k} F(conv_sector(k, I₁, I₂, i), r) ≤ e",
			Derive(func(arg *Argument) {
				arg.Fix("r")
				large := arg.Assume()
				separate := arg.Have(
					"Each sector costs at most twice the allowance",
					"F(I₁, r) ≤ &2 * δ ∧ F(I₂, r) ≤ &2 * δ",
					ByArith(
						large,
						At(simultaneous, arg.Term("r")),
						narrow,
						second,
						At(convergence, I1),
						At(convergence, I2)))
				each := arg.Have(
					"Apply the sector bound at each input",
					"∀i:num. i ∈ {x:num | x < 2 * k} ⇒ F(conv_sector(k, I₁, I₂, i), r) ≤ &2 * δ",
					Derive(func(arg *Argument) {
						arg.Fix("i")
						arg.Assume()
						arg.Do(Simp(Fwd(ConvSectorDef)))
						arg.Do(By(separate))
					}))
				total := arg.Have(
					"Sum this constant bound over all inputs",
					"Σ_{i<2 * k} F(conv_sector(k, I₁, I₂, i), r) ≤ &(2 * k) * (&2 * δ)",
					By(
						each,
						At(num_segment.FiniteBelowStrict, arg.Term("2 * k")),
						At(num_segment.CardBelowStrict, arg.Term("2 * k")),
						At(
							real_sum.Bound,
							arg.Term("{x:num | x < 2 * k}"),
							arg.Term("λi:num. F(conv_sector(k, I₁, I₂, i), r)"),
							arg.Term("&2 * δ"))))
				arg.Do(ByArith(total, length, allowance))
			}))
		estimate := arg.Simplified(sum, Fwd(capacities), Fwd(profile))
		arg.Show(
			"Use this width and spacing at all scales beyond the common threshold",
			Simp(Fwd(ConvStripDef)),
			By(estimate, narrow, spacing))
	}),
})}

// ResidualProfile — the output depth that remains after paying
// for the rectangle, scaled by a ray parameter t ≥ 1, is a momentum profile
// on the hull of the two sectors: the output envelope is bounded by the
// largest slope and vanishes below the radius ρ / (2b), the rectangle is
// nonnegative, and the positive part of their difference is measurable.
var ResidualProfile = residualProfileThm{family.Add(registry.ProofEntry{
	Name: "ResidualProfile",
	Key:  "prop_9ebae31f2ad49919",
	Reading: "P is the residual of the output envelope Q of the s active lines over the rectangle V " +
		"of height h over the sector J between the radii l and u, all read at the scale index b with the " +
		"scores σ of the grid. The sector J and the two sectors are free: the residual is a profile on " +
		"the hull because it is bounded, measurable and zero near the origin, whatever the sectors are.",
	Build: family.Theorem(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). " +
			"∀P Q V:((num → real) → real). " +
			"∀t:real. " +
			"∀b:num. " +
			"∀g:real. " +
			"∀s m:num. " +
			"∀ρ h:real. " +
			"∀σ:(num → real). " +
			"∀l u:real.",
		Hypotheses: []string{
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"σ = conv_scores(g, ρ, m)",
			"&1 ≤ t",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"&0 < h",
		},
		Conclusion: "momentum_profile(conv_hull(I₁, I₂), &0, λξ:(num → real). t * P(ξ))",
	}, func(
		arg *Argument,
		I1, I2, J *Expr[Prod[Real, Real]],
		P, Q, V *Arrow[Fun[Nat, Real], Real],
		t *Expr[Real],
		b *Expr[Nat],
		g *Expr[Real],
		s, m *Expr[Nat],
		ρ, h *Expr[Real],
		σ *Arrow[Nat, Real],
		l, u *Expr[Real],
		residual, output, rect, scores, ray, scale, grid, height Fact,
	) {
		gridParts := arg.Conjuncts(
			arg.Unfolded(grid, ConvGridDef),
			"The slope jump exceeds twice the height",
			"The spacing is positive",
			"The first index is positive",
			"There is an active line")
		excessDepth := arg.Unfolded(residual, ConvResidualDef)
		queriedDepth := arg.Unfolded(output, ConvOutputEnvelopeDef)
		rectangle := arg.Unfolded(rect, ConvRectangleDef)
		intercept := arg.Unfolded(scores, ConvScoresDef)
		positive := arg.Have(
			"The scale and grid increments are positive",
			"&0 < &b ∧ &0 < g ∧ &0 < h ∧ &0 < ρ",
			ByArith(scale, gridParts[0], height, gridParts[1]))
		interceptBound := arg.Have(
			"The intercept still covers half a spacing after the height correction",
			"∀j:num. &(j + 1) * g * ρ / &2 ≤ σ(j) - h * (&(m + j) * ρ)",
			Derive(func(arg *Argument) {
				arg.Fix("j")
				integerBound := arg.Have(
					"Separate one copy of the shifted radius",
					"&(j + 1) + &(m + j) ≤ &(j + 1) * &(2 * m + j)",
					Derive(func(arg *Argument) {
						factors := arg.Have(
							"The two integer multipliers dominate the required terms",
							"&1 ≤ &(j + 1) ∧ &0 ≤ &(m + j) ∧ &1 + &(m + j) ≤ &(2 * m + j)",
							ByArith(gridParts[2]))
						product := arg.Have(
							"Multiplication by the first factor can only increase the radius",
							"&(m + j) ≤ &(j + 1) * &(m + j)",
							ByArith(
								factors,
								At(real_order_ring.LessEqMulRight, arg.Term("&1"), arg.Term("&(j + 1)"), arg.Term("&(m + j)"))))
						arg.Do(ByArith(
							factors,
							product,
							At(
								real_order_ring.LessEqMulRight,
								arg.Term("&1 + &(m + j)"),
								arg.Term("&(2 * m + j)"),
								arg.Term("&(j + 1)"))))
					}))
				scaled := arg.Have(
					"Multiply the integer bound by the grid increments",
					"(&(j + 1) + &(m + j)) * g * ρ ≤ &(j + 1) * &(2 * m + j) * g * ρ",
					Derive(func(arg *Argument) {
						signs := arg.Have(
							"Both increments are nonnegative",
							"&0 ≤ g ∧ &0 ≤ ρ",
							ByArith(positive))
						arg.Do(ByArith(
							integerBound,
							signs,
							At(
								real_order_ring.LessEqMulRight,
								arg.Term("&(j + 1) + &(m + j)"),
								arg.Term("&(j + 1) * &(2 * m + j)"),
								g),
							At(
								real_order_ring.LessEqMulRight,
								arg.Term("(&(j + 1) + &(m + j)) * g"),
								arg.Term("&(j + 1) * &(2 * m + j) * g"),
								ρ)))
					}))
				heightCost := arg.Have(
					"The slope jump pays for twice the height",
					"&2 * h * (&(m + j) * ρ) ≤ &(m + j) * g * ρ",
					Derive(func(arg *Argument) {
						heightBound := arg.Have(
							"The breakpoint is nonnegative and the slope jump is large enough",
							"&2 * h ≤ g ∧ &0 ≤ &(m + j) * ρ",
							ByArith(positive, gridParts[0]))
						arg.Do(ByArith(
							heightBound,
							At(real_order_ring.LessEqMulRight, arg.Term("&2 * h"), g, arg.Term("&(m + j) * ρ"))))
					}))
				doubled := arg.Have(
					"Clear the denominator in the intercept formula",
					"&2 * σ(j) = &(j + 1) * &(2 * m + j) * g * ρ",
					ByArith(intercept))
				arg.Do(ByArith(doubled, heightCost, scaled))
			}))
		finite := arg.Have(
			"The output line family is finite and nonempty",
			"finite({j:num | j < s}) ∧ {j:num | j < s} ≠ ∅",
			BySets(gridParts[3], At(num_segment.FiniteBelowStrict, s)))
		envelopeBound := arg.Have(
			"The supremum dominates each adjusted line",
			"∀ξ:(num → real). "+
				"    (∀j:num. "+
				"        j < s ⇒ "+
				"        &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ) ≤ "+
				"        sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), "+
				"                {j:num | j < s}))) ∧ "+
				"    (∃j:num. "+
				"        j < s ∧ "+
				"        sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), "+
				"                {j:num | j < s})) = "+
				"        &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ))",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				arg.Do(BySets(
					finite,
					At(
						real_sup_inf.FiniteImageExtrema,
						arg.Term("{j:num | j < s}"),
						arg.Term("λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)"))))
			}))
		attained := arg.Have(
			"One adjusted line realizes the output depth",
			"∀ξ:(num → real). ∃j:num. "+
				"    j < s ∧ Q(ξ) = max(&0, &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)) / (&b * ξ(1))",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				_, maximum := arg.Obtain(
					"Choose an attaining line",
					"∃j:num. "+
						"    j < s ∧ "+
						"    sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), "+
						"            {j:num | j < s})) = "+
						"    &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)",
					By(At(envelopeBound, arg.Term("ξ"))))
				arg.Take(arg.Term("j"))
				arg.Do(ByArith(maximum, queriedDepth))
			}))
		bounds := arg.Have(
			"The output depth is bounded and vanishes at small radii",
			"∀ξ:(num → real). &0 ≤ Q(ξ) ∧ Q(ξ) ≤ &s * g ∧ (ξ(1) < ρ / (&2 * &b) ⇒ Q(ξ) = &0)",
			Derive(func(arg *Argument) {
				arg.Fix("ξ")
				_, active := arg.Obtain(
					"Select a maximizing line at the given momentum",
					"∃j:num. "+
						"    j < s ∧ Q(ξ) = max(&0, &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)) / (&b * ξ(1))",
					By(At(attained, arg.Term("ξ"))))
				slope := arg.Have(
					"Its slope is positive and bounded by the final slope",
					"&0 < &(j + 1) * g ∧ &(j + 1) * g ≤ &s * g",
					ByArith(
						positive,
						active,
						At(real_order_ring.LessEqMulRight, arg.Term("&(j + 1)"), arg.Term("&s"), g)))
				cost := arg.Have(
					"Its adjusted intercept still exceeds zero",
					"&0 < σ(j) - h * (&(m + j) * ρ) ∧ &(j + 1) * g * ρ / &2 ≤ σ(j) - h * (&(m + j) * ρ)",
					ByArith(At(interceptBound, arg.Term("j")), positive, slope))
				arg.Do(ByArith(active, cost, slope, positive))
			}))
		windowSign := arg.Have(
			"The rectangle never has negative height",
			"∀ξ:(num → real). &0 ≤ V(ξ)",
			ByArith(rectangle, height, tensor_window.WindowRectangleDef))
		measurable := arg.Have(
			"Check measurability of the scaled residual on the hull",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_hull(I₁, I₂)), t * P(ξ), &0))",
			Derive(func(arg *Argument) {
				borel := arg.Have(
					"The plane carries its Borel sigma algebra",
					"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
					By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
				coordinate := arg.Have(
					"The radial coordinate is measurable",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(0)) ∧ "+
						"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
					By(
						At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("0")),
						At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("1")),
						euclidean.VecPlaneDef))
				cones := momentumConesBorel(arg, borel)
				rectangleMeasurable := arg.Have(
					"Read the rectangle as an indicator times its height",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), V)",
					Derive(func(arg *Argument) {
						scaledRadius := arg.Have(
							"The rescaled radial coordinate is measurable",
							"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &b * ξ(1))",
							By(
								borel,
								coordinate,
								At(
									measurable_function.RealMeasurableScale,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). ξ(1)"),
									arg.Term("&b"))))
						bands := arg.Have(
							"The two strict radial inequalities define Borel sets",
							"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∈ borel_sets(euclidean_topology(2)) ∧ "+
								"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ borel_sets(euclidean_topology(2))",
							By(
								borel,
								scaledRadius,
								At(
									measurable_function.RealMeasurableBelow,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). &b * ξ(1)"),
									u),
								At(
									measurable_function.RealMeasurableIffRay,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). &b * ξ(1)"))))
						region := arg.Have(
							"Intersect this radial band with the angular cone",
							"momentum_cone(J) ∩ "+
								"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
								"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ "+
								"borel_sets(euclidean_topology(2))",
							By(
								borel,
								bands,
								cones,
								At(
									sigma_algebra.SigmaFiniteOperations,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"))))
						homogeneous := arg.Have(
							"The angular condition is unchanged by positive scaling",
							"∀ξ:(num → real). (λj:num. &b * ξ(j)) ∈ momentum_cone(J) ⇔ ξ ∈ momentum_cone(J)",
							Derive(func(arg *Argument) {
								arg.Fix("ξ")
								zero := arg.Have(
									"The same coordinates vanish",
									"∀j:num. &b * ξ(j) = &0 ⇔ ξ(j) = &0",
									ByArith(positive))
								plane := arg.Have(
									"Scaling preserves membership of the plane",
									"(λj:num. &b * ξ(j)) ∈ vec_plane ⇔ ξ ∈ vec_plane",
									By(
										zero,
										At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("ξ")),
										At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("λj:num. &b * ξ(j)"))))
								slopes := arg.Have(
									"Multiply both slope bounds by the positive scale",
									"&0 ≤ ξ(1) ∧ fst(J) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(J) * ξ(1) ⇔ "+
										"&0 ≤ &b * ξ(1) ∧ fst(J) * (&b * ξ(1)) ≤ &b * ξ(0) ∧ &b * ξ(0) ≤ snd(J) * (&b * ξ(1))",
									ByArith(positive))
								arg.Do(BySets(plane, slopes, At(tensor_window.MomentumConeDef, J)))
							}))
						indicator := arg.Have(
							"Express the rectangle using the measured region",
							"V = "+
								"λξ:(num → real). "+
								"    COND(ξ ∈ "+
								"        momentum_cone(J) ∩ "+
								"        {ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
								"        {ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}, "+
								"        h, "+
								"        &0)",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Fix("ξ")
								inPlane := arg.Have(
									"The cone already lies in the plane",
									"ξ ∈ momentum_cone(J) ⇒ ξ ∈ vec_plane",
									BySets(tensor_window.MomentumConeDef))
								membership := arg.Have(
									"The scaled momentum lies in the original region exactly on this set",
									"(λj:num. &b * ξ(j)) ∈ {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u} ⇔ "+
										"ξ ∈ "+
										"momentum_cone(J) ∩ "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}",
									BySets(At(homogeneous, arg.Term("ξ")), inPlane))
								arg.Do(ByArith(
									rectangle,
									membership,
									At(
										tensor_window.WindowRectangleDef,
										arg.Term("&0"),
										h,
										arg.Term("{ξ:num → real | ξ ∈ momentum_cone(J) ∧ l < ξ(1) ∧ ξ(1) < u}"))))
							}))
						arg.Do(By(
							region,
							borel,
							indicator,
							At(
								measurable_function.RealMeasurableIndicator,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								arg.Term(
									"momentum_cone(J) ∩ "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ l < &b * ξ(1)} ∩ "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u}"),
								h)))
					}))
				measurable := arg.Have(
					"Read the profile through its superlevel sets",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), Q)",
					Derive(func(arg *Argument) {
						nonnegative := arg.Have(
							"The output profile is nonnegative",
							"∀ξ:(num → real). ξ ∈ vec_plane ⇒ &0 ≤ Q(ξ)",
							By(bounds))
						levels := arg.Have(
							"The superlevel set is a finite union at positive radius",
							"∀c:real. &0 ≤ c ⇒ {ξ:num → real | ξ ∈ vec_plane ∧ c < Q(ξ)} ∈ borel_sets(euclidean_topology(2))",
							Derive(func(arg *Argument) {
								arg.Fix("c")
								level := arg.Assume()
								pieces := arg.Have(
									"Each affine inequality cuts out a Borel set",
									"∀j:num. "+
										"    {ξ:num → real | "+
										"        ξ ∈ vec_plane ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)} ∈ "+
										"    borel_sets(euclidean_topology(2))",
									Derive(func(arg *Argument) {
										arg.Fix("j")
										linear := arg.Have(
											"The rescaled linear radial function is measurable",
											"real_measurable(vec_plane, "+
												"    borel_sets(euclidean_topology(2)), "+
												"    λξ:(num → real). (&(j + 1) * g - c) * &b * ξ(1))",
											By(
												borel,
												coordinate,
												At(
													measurable_function.RealMeasurableScale,
													arg.Term("vec_plane"),
													arg.Term("borel_sets(euclidean_topology(2))"),
													arg.Term("λξ:(num → real). ξ(1)"),
													arg.Term("(&(j + 1) * g - c) * &b"))))
										arg.Do(By(
											borel,
											linear,
											At(
												measurable_function.RealMeasurableIffRay,
												arg.Term("vec_plane"),
												arg.Term("borel_sets(euclidean_topology(2))"),
												arg.Term("λξ:(num → real). (&(j + 1) * g - c) * &b * ξ(1)"))))
									}))
								union := arg.Have(
									"Take the union over the active output lines",
									"⋃image(λj:num. "+
										"        {ξ:num → real | "+
										"            ξ ∈ vec_plane ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)}, "+
										"    {j:num | j < s}) ∈ "+
										"borel_sets(euclidean_topology(2))",
									By(
										borel,
										finite,
										pieces,
										At(
											sigma_algebra.SigmaFiniteUnion,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term(
												"λj:num. "+
													"    {ξ:num → real | ξ ∈ vec_plane ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)}"),
											arg.Term("{j:num | j < s}"))))
								positiveRadius := arg.Have(
									"Restrict to strictly positive radii",
									"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∈ borel_sets(euclidean_topology(2))",
									By(
										borel,
										coordinate,
										At(
											measurable_function.RealMeasurableIffRay,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"),
											arg.Term("λξ:(num → real). ξ(1)"))))
								intersection := arg.Have(
									"Intersect with the radial half plane",
									"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∩ "+
										"⋃image(λj:num. "+
										"        {ξ:num → real | "+
										"            ξ ∈ vec_plane ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)}, "+
										"    {j:num | j < s}) ∈ "+
										"borel_sets(euclidean_topology(2))",
									By(
										borel,
										union,
										positiveRadius,
										At(
											sigma_algebra.SigmaFiniteOperations,
											arg.Term("vec_plane"),
											arg.Term("borel_sets(euclidean_topology(2))"))))
								forward := arg.Have(
									"Every point above the threshold has an active line above it",
									Statement{
										Binders:    "∀ξ:(num → real).",
										Hypotheses: []string{"c < Q(ξ)"},
										Conclusion: "&0 < ξ(1) ∧ " +
											"(∃j:num. j < s ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1))",
									},
									Derive(func(arg *Argument) {
										arg.Fix("ξ")
										above := arg.Assume()
										positiveRadius := arg.Have(
											"The cutoff excludes nonpositive radii",
											"&0 < ξ(1)",
											ByArith(At(bounds, arg.Term("ξ")), above, level, positive))
										_, active := arg.Obtain(
											"Choose a maximizing line",
											"∃j:num. "+
												"    j < s ∧ Q(ξ) = max(&0, &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ)) / (&b * ξ(1))",
											By(At(attained, arg.Term("ξ"))))
										inequality := arg.Have(
											"Isolate the adjusted intercept",
											"σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)",
											Derive(func(arg *Argument) {
												denominator := arg.Have(
													"The radial denominator is positive",
													"&0 < &b * ξ(1)",
													ByArith(positive, positiveRadius))
												excess := arg.Have(
													"Compare the positive numerator with the scaled level",
													"c * (&b * ξ(1)) < max(&0, &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ))",
													ByArith(denominator, active, above))
												arg.Do(ByArith(excess, level, denominator))
											}))
										arg.Do(By(active, positiveRadius, inequality))
									}))
								reverse := arg.Have(
									"Any such line forces the profile above the threshold",
									Statement{
										Binders: "∀ξ:(num → real). ∀j:num.",
										Hypotheses: []string{
											"&0 < ξ(1)",
											"j < s",
											"σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)",
										},
										Conclusion: "c < Q(ξ)",
									},
									Derive(func(arg *Argument) {
										arg.Fix("ξ")
										arg.Fix("j")
										witness := arg.Assume()
										minorant := arg.Have(
											"Bound this line by the supremum",
											"&(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ) ≤ "+
												"sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), {j:num | j < s}))",
											By(At(envelopeBound, arg.Term("ξ")), witness))
										denominator := arg.Have(
											"The normalization denominator is positive",
											"&0 < &b * ξ(1)",
											ByArith(positive, witness))
										excess := arg.Have(
											"The supremum exceeds the scaled level",
											"c * (&b * ξ(1)) < "+
												"max(&0, "+
												"    sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), {j:num | j < s})))",
											ByArith(witness, minorant))
										product := arg.Have(
											"Recover the unnormalized envelope",
											"Q(ξ) * (&b * ξ(1)) = "+
												"max(&0, "+
												"    sup(image(λj:num. &(j + 1) * g * (&b * ξ(1)) - σ(j) + h * (&(m + j) * ρ), {j:num | j < s})))",
											ByArith(denominator, queriedDepth))
										arg.Do(ByArith(excess, denominator, product))
									}))
								identity := arg.Have(
									"Combine the two implications for the superlevel set",
									"{ξ:num → real | ξ ∈ vec_plane ∧ c < Q(ξ)} = "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < ξ(1)} ∩ "+
										"⋃image(λj:num. "+
										"        {ξ:num → real | "+
										"            ξ ∈ vec_plane ∧ σ(j) - h * (&(m + j) * ρ) < (&(j + 1) * g - c) * &b * ξ(1)}, "+
										"    {j:num | j < s})",
									BySets(reverse, forward))
								arg.Do(By(identity, positiveRadius, intersection))
							}))
						arg.Do(By(
							levels,
							borel,
							nonnegative,
							At(
								measurable_function.RealMeasurableIffNonnegRay,
								arg.Term("vec_plane"),
								arg.Term("borel_sets(euclidean_topology(2))"),
								Q)))
					}))
				negative := arg.Have(
					"Negating the rectangle preserves measurability",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &0) ∧ "+
						"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). -V(ξ))",
					By(
						borel,
						rectangleMeasurable,
						At(
							measurable_function.RealMeasurableConst,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("&0")),
						At(
							measurable_function.RealMeasurableNeg,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							V)))
				difference := arg.Have(
					"Subtract the rectangle from the output depth",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). Q(ξ) + -V(ξ))",
					By(
						borel,
						measurable,
						negative,
						At(
							measurable_function.RealMeasurableAdd,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							Q,
							arg.Term("λξ:(num → real). -V(ξ)"))))
				positivePart := arg.Have(
					"Take the maximum with zero",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). max(Q(ξ) + -V(ξ), &0))",
					By(
						borel,
						difference,
						negative,
						At(
							measurable_function.RealMeasurableMax,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). Q(ξ) + -V(ξ)"),
							arg.Term("λξ:(num → real). &0"))))
				identity := arg.Have(
					"Identify the resulting function with the residual depth",
					"P = λξ:(num → real). max(Q(ξ) + -V(ξ), &0)",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Do(ByArith(excessDepth))
					}))
				scaled := arg.Have(
					"Multiply the residual by the ray parameter",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). t * P(ξ))",
					By(
						borel,
						positivePart,
						identity,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							P,
							t)))
				arg.Do(By(
					borel,
					scaled,
					At(cones, arg.Term("conv_hull(I₁, I₂)")),
					At(
						measurable_function.RealMeasurableOnEvent,
						arg.Term("vec_plane"),
						arg.Term("borel_sets(euclidean_topology(2))"),
						arg.Term("momentum_cone(conv_hull(I₁, I₂))"),
						arg.Term("λξ:(num → real). t * P(ξ)"))))
			}))
		bounded := arg.Have(
			"Use the output slope bound after scaling",
			"∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ⇒ &0 ≤ t * P(ξ) ∧ t * P(ξ) ≤ M",
			Derive(func(arg *Argument) {
				arg.Take(arg.Term("t * (&s * g)"))
				arg.Do(ByArith(excessDepth, bounds, windowSign, ray))
			}))
		vanishes := arg.Have(
			"The residual vanishes wherever the output depth vanishes",
			"∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(conv_hull(I₁, I₂)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ t * P(ξ) = &0)",
			Derive(func(arg *Argument) {
				arg.Take(arg.Term("ρ / (&2 * &b)"))
				arg.Do(ByArith(excessDepth, bounds, windowSign, positive))
			}))
		arg.Show(
			"The residual is a momentum profile on the hull",
			By(
				measurable,
				bounded,
				vanishes,
				At(
					tensor_window.MomentumProfileDef,
					arg.Term("conv_hull(I₁, I₂)"),
					arg.Term("&0"),
					arg.Term("λξ:(num → real). t * P(ξ)"))))
	}),
})}

// InputProfiles — the scaled sum of the density profile and the
// strip of an input is a momentum profile on the input's sector: the density
// profile is bounded, measurable and zero near the origin, the strip is a
// bounded indicator of a Borel set, and a nonnegative multiple keeps all
// three properties.
var InputProfiles = inputProfilesThm{family.Add(registry.ProofEntry{
	Name: "InputProfiles",
	Key:  "prop_b2d22d91ee02ab1f",
	Reading: "Dp is the density profile of the envelope of the s + 1 input lines at the " +
		"scale index b and B the strip of width η at that scale, both with the scores σ of " +
		"the grid; the input j among the 2k inputs is scaled by α ≥ 0. The two sectors are " +
		"free: the profile holds on conv_sector(k, I₁, I₂, j) whatever I₁ and I₂ are, since " +
		"the cone of the sector only restricts a function measurable on the plane.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀Dp:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀b:num. " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ l u:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η α:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"σ = conv_scores(g, ρ, m)",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"&0 < h",
			"&0 < l",
			"&0 ≤ α",
			"j < 2 * k",
		},
		Conclusion: "momentum_profile(conv_sector(k, I₁, I₂, j), " +
			"    &0, " +
			"    λξ:(num → real). α * (Dp(ξ) + B(j, ξ)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		I1, I2 *Expr[Prod[Real, Real]],
		Dp *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		b *Expr[Nat],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ, l, u *Expr[Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		η, α *Expr[Real],
		j *Expr[Nat],
		density, stripDef, scores, scale, grid, height, start, scalar, slot Fact,
	) {
		positive, bounds, borel, coordinate, cones, measurable := inputDepthRegularity(
			arg, Dp, g, density, scores, scale, grid, height)
		strip := arg.Unfolded(stripDef, ConvStripDef)
		stripBound := arg.Have(
			"The boundary payment is bounded and supported away from zero",
			"∀ξ:(num → real). &0 ≤ B(j, ξ) ∧ B(j, ξ) ≤ &4 * h ∧ (ξ(1) < l / (&4 * &b) ⇒ B(j, ξ) = &0)",
			ByArith(strip, positive, start))
		bounded := arg.Have(
			"Add the radial and boundary bounds before scaling",
			"∃M:real. ∀ξ:(num → real). "+
				"    ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ⇒ "+
				"    &0 ≤ α * (Dp(ξ) + B(j, ξ)) ∧ α * (Dp(ξ) + B(j, ξ)) ≤ M",
			Derive(func(arg *Argument) {
				arg.Take(arg.Term("α * (&(s + 1) * g + &4 * h)"))
				arg.Do(ByArith(scalar, bounds, stripBound))
			}))
		vanishes := arg.Have(
			"Use the smaller of the two radial cutoffs",
			"∃δ:real. "+
				"    &0 < δ ∧ "+
				"    (∀ξ:(num → real). "+
				"        ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ "+
				"        α * (Dp(ξ) + B(j, ξ)) = &0)",
			Derive(func(arg *Argument) {
				arg.Take(arg.Term("min(ρ / (&4 * &b), l / (&4 * &b))"))
				arg.Do(ByArith(scalar, bounds, stripBound, positive, start))
			}))
		stripMeasurable := arg.Have(
			"Restrict the boundary correction to a measurable strip",
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), B(j))",
			Derive(func(arg *Argument) {
				scaledRadius := arg.Have(
					"The rescaled radius is measurable",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &b * ξ(1))",
					By(
						borel,
						coordinate,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). ξ(1)"),
							arg.Term("&b"))))
				fourfold := arg.Have(
					"Multiplying it by four preserves measurability",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). &4 * (&b * ξ(1)))",
					By(
						borel,
						scaledRadius,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). &b * ξ(1)"),
							arg.Term("&4"))))
				bands := arg.Have(
					"Both radial inequalities define Borel sets",
					"{ξ:num → real | ξ ∈ vec_plane ∧ l < &4 * (&b * ξ(1))} ∈ borel_sets(euclidean_topology(2)) ∧ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∈ borel_sets(euclidean_topology(2))",
					By(
						borel,
						scaledRadius,
						fourfold,
						At(
							measurable_function.RealMeasurableBelow,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). &b * ξ(1)"),
							u),
						At(
							measurable_function.RealMeasurableIffRay,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("λξ:(num → real). &4 * (&b * ξ(1))"))))
				truncated := arg.Have(
					"Remove the narrower angular cone from this radial band",
					"{ξ:num → real | ξ ∈ vec_plane ∧ l < &4 * (&b * ξ(1))} ∩ "+
						"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∖ "+
						"momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η)) ∈ "+
						"borel_sets(euclidean_topology(2))",
					By(
						borel,
						bands,
						At(cones, arg.Term("(fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η)")),
						At(
							sigma_algebra.SigmaFiniteOperations,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"))))
				invariant := arg.Have(
					"Positive scaling preserves membership of the narrower cone",
					"∀ξ:(num → real). "+
						"    (λi:num. &b * ξ(i)) ∈ "+
						"    momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η)) ⇔ "+
						"    ξ ∈ momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η))",
					Derive(func(arg *Argument) {
						arg.Fix("ξ")
						zero := arg.Have(
							"The zero coordinates are unchanged",
							"∀j:num. &b * ξ(j) = &0 ⇔ ξ(j) = &0",
							ByArith(positive))
						plane := arg.Have(
							"Scaling preserves the plane",
							"(λi:num. &b * ξ(i)) ∈ vec_plane ⇔ ξ ∈ vec_plane",
							By(
								zero,
								At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("ξ")),
								At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("λj:num. &b * ξ(j)"))))
						homogeneous := arg.Have(
							"No sector changes under positive scaling",
							"∀L:prod(real, real). (λi:num. &b * ξ(i)) ∈ momentum_cone(L) ⇔ ξ ∈ momentum_cone(L)",
							Derive(func(arg *Argument) {
								arg.Fix("L")
								bounds := arg.Have(
									"Cancel the scale in both slope inequalities",
									"&0 ≤ ξ(1) ∧ fst(L) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(L) * ξ(1) ⇔ "+
										"&0 ≤ &b * ξ(1) ∧ fst(L) * (&b * ξ(1)) ≤ &b * ξ(0) ∧ &b * ξ(0) ≤ snd(L) * (&b * ξ(1))",
									ByArith(positive))
								arg.Do(BySets(plane, bounds, At(tensor_window.MomentumConeDef, arg.Term("L"))))
							}))
						arg.Do(
							By(At(
								homogeneous, arg.Term("(fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η)"))))
					}))
				nonnegative := arg.Have(
					"The boundary payment is nonnegative",
					"∀ξ:(num → real). ξ ∈ vec_plane ⇒ &0 ≤ B(j, ξ)",
					By(stripBound))
				superlevels := arg.Have(
					"Identify the positive superlevel sets of the correction",
					Statement{
						Binders:    "∀c:real.",
						Hypotheses: []string{"&0 ≤ c"},
						Conclusion: "{ξ:num → real | ξ ∈ vec_plane ∧ c < B(j, ξ)} ∈ borel_sets(euclidean_topology(2))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("c")
						threshold := arg.Assume()
						arg.Cases(arg.Term("c < &4 * h"))
						arg.When(
							"Below the payment use the strip itself",
							func(arg *Argument, below Fact) {
								indicator := arg.Have(
									"The strict level condition selects exactly this strip",
									"∀ξ:(num → real). "+
										"    c < B(j, ξ) ⇔ "+
										"    l < &4 * (&b * ξ(1)) ∧ "+
										"    &b * ξ(1) < u ∧ "+
										"    (λi:num. &b * ξ(i)) ∉ "+
										"    momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η))",
									Derive(func(arg *Argument) {
										arg.Fix("ξ")
										arg.Cases(arg.Term(
											"l < &4 * (&b * ξ(1)) ∧ " +
												"&b * ξ(1) < u ∧ " +
												"(λi:num. &b * ξ(i)) ∉ " +
												"momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η))"))
										arg.When(
											"Inside the strip compare with the constant payment",
											func(arg *Argument, insideBand Fact) {
												arg.Do(ByArith(strip, threshold, below, insideBand))
											})
										arg.Otherwise(
											"Elsewhere compare with zero",
											func(arg *Argument, outsideBand Fact) {
												arg.Do(ByArith(strip, threshold, below, outsideBand))
											})
									}))
								identify := arg.Have(
									"Recover the previously measured strip",
									"{ξ:num → real | ξ ∈ vec_plane ∧ c < B(j, ξ)} = "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ l < &4 * (&b * ξ(1))} ∩ "+
										"{ξ:num → real | ξ ∈ vec_plane ∧ &b * ξ(1) < u} ∖ "+
										"momentum_cone((fst(conv_sector(k, I₁, I₂, j)) + η, snd(conv_sector(k, I₁, I₂, j)) - η))",
									BySets(indicator, invariant))
								arg.Do(By(identify, truncated, bands))
							})
						arg.Otherwise(
							"At or above the payment the superlevel set is empty",
							func(arg *Argument, above Fact) {
								capped := arg.Have(
									"No value exceeds the level",
									"∀ξ:(num → real). ¬(c < B(j, ξ))",
									ByArith(above, stripBound))
								empty := arg.Have(
									"The superlevel set contains no point",
									"{ξ:num → real | ξ ∈ vec_plane ∧ c < B(j, ξ)} = ∅",
									BySets(capped))
								arg.Do(By(
									borel,
									empty,
									At(
										sigma_algebra.SigmaFiniteOperations,
										arg.Term("vec_plane"),
										arg.Term("borel_sets(euclidean_topology(2))"))))
							})
					}))
				arg.Do(By(
					superlevels,
					borel,
					nonnegative,
					At(
						measurable_function.RealMeasurableIffNonnegRay,
						arg.Term("vec_plane"),
						arg.Term("borel_sets(euclidean_topology(2))"),
						arg.Term("B(j)"))))
			}))
		sum := arg.Have(
			"The radial and boundary profiles have measurable sum",
			"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). Dp(ξ) + B(j, ξ))",
			By(
				borel,
				measurable,
				stripMeasurable,
				At(
					measurable_function.RealMeasurableAdd,
					arg.Term("vec_plane"),
					arg.Term("borel_sets(euclidean_topology(2))"),
					Dp,
					arg.Term("B(j)"))))
		multiple := arg.Have(
			"Multiply by the chosen nonnegative scalar",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). α * (Dp(ξ) + B(j, ξ)))",
			By(
				borel,
				sum,
				At(
					measurable_function.RealMeasurableScale,
					arg.Term("vec_plane"),
					arg.Term("borel_sets(euclidean_topology(2))"),
					arg.Term("λξ:(num → real). Dp(ξ) + B(j, ξ)"),
					arg.Term("α"))))
		restricted := arg.Have(
			"Restrict it to the input sector",
			"real_measurable(vec_plane, "+
				"    borel_sets(euclidean_topology(2)), "+
				"    λξ:(num → real). "+
				"        COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), α * (Dp(ξ) + B(j, ξ)), &0))",
			By(
				borel,
				multiple,
				At(cones, arg.Term("conv_sector(k, I₁, I₂, j)")),
				At(
					measurable_function.RealMeasurableOnEvent,
					arg.Term("vec_plane"),
					arg.Term("borel_sets(euclidean_topology(2))"),
					arg.Term("momentum_cone(conv_sector(k, I₁, I₂, j))"),
					arg.Term("λξ:(num → real). α * (Dp(ξ) + B(j, ξ))"))))
		arg.Show(
			"The input profile satisfies measurability, boundedness and the cutoff condition",
			By(
				restricted,
				bounded,
				vanishes,
				At(
					tensor_window.MomentumProfileDef,
					arg.Term("conv_sector(k, I₁, I₂, j)"),
					arg.Term("&0"),
					arg.Term("λξ:(num → real). α * (Dp(ξ) + B(j, ξ))"))))
	}),
})}

// DepthProfiles — the density profile of the input lines is a
// momentum profile on the sector of each of the 2k inputs, and so is each
// of its nonnegative multiples: the profile is bounded by the largest slope,
// vanishes below the radius ρ / (4b), is nonnegative and is measurable, its
// superlevel sets being finite unions of half planes.
var DepthProfiles = depthProfilesThm{family.Add(registry.ProofEntry{
	Name: "DepthProfiles",
	Key:  "prop_ac567fd10bfd5156",
	Reading: "Dp is the density profile of the envelope of the s + 1 input lines at the " +
		"scale index b with the scores σ of the grid; the input j among the 2k inputs has the " +
		"sector conv_sector(k, I₁, I₂, j), which has positive width since the two sectors are " +
		"nondegenerate and of one width. The grid is read for its spacing, step and first index.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀I₁ I₂:prod(real, real). " +
			"∀Dp:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀b:num. " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀j:num.",
		Hypotheses: []string{
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"σ = conv_scores(g, ρ, m)",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"&0 < h",
			"two_sectors(I₁, I₂)",
			"j < 2 * k",
		},
		Conclusion: "fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ " +
			"momentum_profile(conv_sector(k, I₁, I₂, j), &0, Dp) ∧ " +
			"(∀α:real. " +
			"    &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))) ∧ " +
			"(∀ξ:(num → real). &0 ≤ Dp(ξ))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		I1, I2 *Expr[Prod[Real, Real]],
		Dp *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		b *Expr[Nat],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		j *Expr[Nat],
		density, scores, scale, grid, height, sectors, slot Fact,
	) {
		positive, bounds, borel, _, cones, measurable := inputDepthRegularity(
			arg, Dp, g, density, scores, scale, grid, height)
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectors, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		interval := arg.Have(
			"Each input sector has positive width",
			"fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j))",
			Simp(Fwd(ConvSectorDef)),
			ByArith(sectorParts[2], sectorParts[1], sectorParts[0]))
		scaled := arg.Have(
			"Every nonnegative multiple is a momentum profile",
			"∀α:real. &0 ≤ α ⇒ momentum_profile(conv_sector(k, I₁, I₂, j), &0, λξ:(num → real). α * Dp(ξ))",
			Derive(func(arg *Argument) {
				arg.Fix("α")
				scalar := arg.Assume()
				bounded := arg.Have(
					"Scale the uniform radial bound",
					"∃M:real. ∀ξ:(num → real). "+
						"    ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ⇒ &0 ≤ α * Dp(ξ) ∧ α * Dp(ξ) ≤ M",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("α * (&(s + 1) * g)"))
						arg.Do(ByArith(scalar, bounds))
					}))
				vanishes := arg.Have(
					"Use the same cutoff for the scaled function",
					"∃δ:real. "+
						"    &0 < δ ∧ "+
						"    (∀ξ:(num → real). "+
						"        ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ α * Dp(ξ) = &0)",
					Derive(func(arg *Argument) {
						arg.Take(arg.Term("ρ / (&4 * &b)"))
						arg.Do(ByArith(scalar, bounds, positive))
					}))
				measurableMultiple := arg.Have(
					"Constant scaling preserves measurability",
					"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). α * Dp(ξ))",
					By(
						borel,
						measurable,
						At(
							measurable_function.RealMeasurableScale,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							Dp,
							arg.Term("α"))))
				measurableSector := arg.Have(
					"Set the scaled profile to zero off the cone",
					"real_measurable(vec_plane, "+
						"    borel_sets(euclidean_topology(2)), "+
						"    λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), α * Dp(ξ), &0))",
					By(
						borel,
						measurableMultiple,
						At(cones, arg.Term("conv_sector(k, I₁, I₂, j)")),
						At(
							measurable_function.RealMeasurableOnEvent,
							arg.Term("vec_plane"),
							arg.Term("borel_sets(euclidean_topology(2))"),
							arg.Term("momentum_cone(conv_sector(k, I₁, I₂, j))"),
							arg.Term("λξ:(num → real). α * Dp(ξ)"))))
				arg.Do(By(
					measurableSector,
					bounded,
					vanishes,
					At(
						tensor_window.MomentumProfileDef,
						arg.Term("conv_sector(k, I₁, I₂, j)"),
						arg.Term("&0"),
						arg.Term("λξ:(num → real). α * Dp(ξ)"))))
			}))
		unit := arg.Have(
			"Scaling by one preserves the profile",
			"(λξ:(num → real). &1 * Dp(ξ)) = Dp",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.Do(ByArith())
			}))
		positiveUnit := arg.Have(
			"One is nonnegative",
			"&0 ≤ &1",
			ByArith())
		arg.Show(
			"Specialize the scaled profiles at one and retain the bounds for the input depth",
			By(interval, scaled, positiveUnit, unit, bounds))
	}),
})}

// LineProfile — the window query of a sector T from the origin
// to the depth r with a multiplier of valuation δ is a probe, the positive
// part of (r · ξ(1) − δ) / ξ(1) is a momentum profile on T, and the query
// equals the profile probe of that profile: the dot product with the depth
// site reads the radial coordinate, so the query's depth is this affine
// quotient, whose superlevel sets are half planes cut by the cone.
var LineProfile = lineProfileThm{family.Add(registry.ProofEntry{
	Name: "LineProfile",
	Key:  "prop_388c49231adeff4",
	Reading: "S is the local limit system at the scale κ / b; the sector T is " +
		"nondegenerate, the depth r and the valuation δ are positive, and v is a multiplier of " +
		"S of valuation δ. The profile is zero below the radius δ / r and at most r everywhere.",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀b:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀T:prod(real, real). " +
			"∀r δ:real. " +
			"∀v:(D → rational_function(complex)).",
		Hypotheses: []string{
			"local_limit_system(H, p, κ / &b, S)",
			"fst(T) < snd(T)",
			"&0 < r",
			"&0 < δ",
			"window_multiplier(S, v, δ)",
		},
		Conclusion: "window_probe_on(S, T, window_query(S, T, v, depth_site(&0), depth_site(r))) ∧ " +
			"momentum_profile(T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))) ∧ " +
			"window_equal(S, " +
			"    profile_probe(S, T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))), " +
			"    window_query(S, T, v, depth_site(&0), depth_site(r)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		lineLevel := ctx.Lemma(Statement{
			Binders:    "∀T:prod(real, real). ∀r δ c:real.",
			Hypotheses: []string{"&0 < δ", "&0 ≤ c"},
			Conclusion: "∀ξ:(num → real). " +
				"    c < COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0) ⇔ " +
				"    ξ ∈ momentum_cone(T) ∧ δ < (r - c) * ξ(1)",
		}, func(arg *Argument, T *Expr[Prod[Real, Real]], r, δ, c *Expr[Real], offset, level Fact) {
			arg.Fix("ξ")
			radius := arg.Have(
				"Membership in the cone forces a nonnegative radius",
				"ξ ∈ momentum_cone(T) ⇒ &0 ≤ ξ(1)",
				BySets(At(tensor_window.MomentumConeDef, arg.Term("T"))))
			arg.Cases(arg.Term("ξ ∈ momentum_cone(T)"))
			arg.When(
				"Evaluate the profile inside the cone",
				func(arg *Argument, inside Fact) {
					nonnegative := arg.Have(
						"The radius is nonnegative here",
						"&0 ≤ ξ(1)",
						By(inside, radius))
					arg.Cases(arg.Term("&0 < ξ(1)"))
					arg.When(
						"Clear the positive denominator",
						func(arg *Argument, positiveRadius Fact) {
							arg.Do(ByArith(level, nonnegative, offset, positiveRadius, inside))
						})
					arg.Otherwise(
						"Handle the zero denominator separately",
						func(arg *Argument, vanishes Fact) {
							zero := arg.Have(
								"The radius must vanish",
								"ξ(1) = &0",
								ByArith(vanishes, level, nonnegative, offset, inside))
							arg.Do(ByArith(zero, inside, level, offset, real_field.RealDivDef, real_construction.InvZero))
						})
				})
			arg.Otherwise(
				"The profile vanishes off the cone",
				func(arg *Argument, outside Fact) {
					arg.Do(ByArith(outside, level))
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			b *Expr[Nat],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			T *Expr[Prod[Real, Real]],
			r, δ *Expr[Real],
			v *Arrow[D, blockScalar],
			local, width, depth, intercept, multiplier Fact,
		) {
			systemOn := arg.Have(
				"Read the window structure from the local limit system",
				"window_system_on(H, p, S)",
				By(local, At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S)))
			ultra := arg.Have(
				"Take its ultrafilter",
				"ultra_on(S.filter)",
				By(systemOn, At(tensor_window.WindowSystemOnDef, H, p, S)))
			profiles := arg.Have(
				"The local system represents momentum profiles",
				"profile_family(S, profile_probe(S))",
				By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
			sites := arg.Have(
				"The two taps lie in the plane",
				"depth_site(r) ∈ vec_plane ∧ depth_site(&0) ∈ vec_plane",
				By(plane_sector.DepthSiteInPlane))
			valuation := arg.Have(
				"Read the prescribed multiplier valuation",
				"{z:D | "+
					"    v(z) ∈ window_field(S, z).carrier ∧ "+
					"    v(z) ≠ window_field(S, z).zero ∧ "+
					"    window_valuation(S, z, v(z)) = -δ} ∈ "+
					"S.filter",
				By(multiplier, At(tensor_window.WindowMultiplierDef, S, arg.Term("v"), arg.Term("δ"))))
			negative := arg.Have(
				"A positive intercept makes the valuation negative",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"v(z) ∈ window_field(S, z).carrier",
						"v(z) ≠ window_field(S, z).zero",
						"window_valuation(S, z, v(z)) = -δ",
					},
					Conclusion: "v(z) ∈ window_field(S, z).carrier ∧ " +
						"v(z) ≠ window_field(S, z).zero ∧ " +
						"window_valuation(S, z, v(z)) < &0",
				},
				ByArith(intercept))
			available := arg.Have(
				"This condition holds at almost every local field",
				"{z:D | "+
					"    v(z) ∈ window_field(S, z).carrier ∧ "+
					"    v(z) ≠ window_field(S, z).zero ∧ "+
					"    window_valuation(S, z, v(z)) < &0} ∈ "+
					"S.filter",
				By(
					ultra,
					valuation,
					negative,
					ultrafilter.UltraSuperset.At(
						arg.TermAs[Set[Set[D]]]("S.filter"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    v(z) ∈ window_field(S, z).carrier ∧ "+
								"    v(z) ≠ window_field(S, z).zero ∧ "+
								"    window_valuation(S, z, v(z)) = -δ}"),
						arg.TermAs[Set[D]](
							"{z:D | "+
								"    v(z) ∈ window_field(S, z).carrier ∧ "+
								"    v(z) ≠ window_field(S, z).zero ∧ "+
								"    window_valuation(S, z, v(z)) < &0}"))))
			legal := arg.Have(
				"The multiplier and the two sites define a query probe",
				"window_probe_on(S, T, window_query(S, T, v, depth_site(&0), depth_site(r)))",
				By(
					width,
					valuation,
					available,
					sites,
					systemOn,
					At(
						tensor_window.WindowQueryProbe,
						H,
						p,
						S,
						arg.Term("T"),
						arg.Term("v"),
						arg.Term("depth_site(&0)"),
						arg.Term("depth_site(r)"))))
			projection := arg.Have(
				"The dot product reads the radial coordinate",
				"∀ξ:(num → real). dot⟨2⟩(real_add, real_mul, ξ, depth_site(r)) = r * ξ(1)",
				Derive(func(arg *Argument) {
					arg.Fix("ξ")
					coordinates := arg.Have(
						"Evaluate the two coordinates of the depth site",
						"depth_site(r, 0) = &0 ∧ depth_site(r, 1) = r",
						Derive(func(arg *Argument) {
							arg.Do(Simp(Fwd(plane_sector.DepthSiteDef)))
							arg.Do(ByArith())
						}))
					arg.Do(ByArith(
						coordinates,
						At(euclidean.DotIsSum, arg.Term("2"), arg.Term("ξ"), arg.Term("depth_site(r)")),
						At(real_sum.SumBelowTwo, arg.Term("λi:num. ξ(i) * depth_site(r, i)"))))
				}))
			expression := arg.Have(
				"Write the query depth as the positive part of the affine quotient",
				"(λξ:(num → real). max(&0, (dot⟨2⟩(real_add, real_mul, ξ, depth_site(r)) - δ) / ξ(1))) = "+
					"λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))",
				Derive(func(arg *Argument) {
					arg.Do(Funext())
					arg.Do(ByArith(projection))
				}))
			valid := arg.Have(
				"The normalized query defines a momentum profile",
				"momentum_profile(T, &0, λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1)))",
				Derive(func(arg *Argument) {
					bounded := arg.Have(
						"The slope bounds the positive part",
						"∃M:real. ∀ξ:(num → real). "+
							"    ξ ∈ momentum_cone(T) ∧ &0 < ξ(1) ⇒ "+
							"    &0 ≤ max(&0, (r * ξ(1) - δ) / ξ(1)) ∧ max(&0, (r * ξ(1) - δ) / ξ(1)) ≤ M",
						Derive(func(arg *Argument) {
							arg.Take(arg.Term("r"))
							arg.Do(ByArith(intercept, depth))
						}))
					vanishes := arg.Have(
						"Below the intercept divided by the slope the query vanishes",
						"∃ε:real. "+
							"    &0 < ε ∧ "+
							"    (∀ξ:(num → real). "+
							"        ξ ∈ momentum_cone(T) ∧ &0 < ξ(1) ∧ ξ(1) < ε ⇒ max(&0, (r * ξ(1) - δ) / ξ(1)) = &0)",
						Derive(func(arg *Argument) {
							arg.Take(arg.Term("δ / r"))
							arg.Do(ByArith(depth, intercept))
						}))
					measurable := arg.Have(
						"Check measurability after restriction to the sector",
						"real_measurable(vec_plane, "+
							"    borel_sets(euclidean_topology(2)), "+
							"    λξ:(num → real). COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0))",
						Derive(func(arg *Argument) {
							borel := arg.Have(
								"The plane carries its Borel sigma algebra",
								"sigma_algebra_on(vec_plane, borel_sets(euclidean_topology(2)))",
								By(At(product_coordinates.BorelSetsSigmaAlgebra, arg.Term("2")), euclidean.VecPlaneDef))
							coordinate := arg.Have(
								"The radial coordinate is measurable",
								"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(0)) ∧ "+
									"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). ξ(1))",
								By(
									At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("0")),
									At(product_coordinates.CoordinateMeasurable, arg.Term("2"), arg.Term("1")),
									euclidean.VecPlaneDef))
							cones := momentumConesBorel(arg, borel)
							positive := arg.Have(
								"The restricted profile is nonnegative on the plane",
								Statement{
									Binders:    "∀ξ:(num → real).",
									Hypotheses: []string{"ξ ∈ vec_plane"},
									Conclusion: "&0 ≤ COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0)",
								},
								ByArith())
							levels := arg.Have(
								"Check the positive superlevel sets",
								Statement{
									Binders:    "∀c:real.",
									Hypotheses: []string{"&0 ≤ c"},
									Conclusion: "{ξ:num → real | " +
										"    ξ ∈ vec_plane ∧ c < COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0)} ∈ " +
										"borel_sets(euclidean_topology(2))",
								},
								Derive(func(arg *Argument) {
									arg.Fix("c")
									level := arg.Assume()
									linear := arg.Have(
										"Multiply the radial coordinate by the shifted slope",
										"real_measurable(vec_plane, borel_sets(euclidean_topology(2)), λξ:(num → real). (r - c) * ξ(1))",
										By(
											borel,
											coordinate,
											At(
												measurable_function.RealMeasurableScale,
												arg.Term("vec_plane"),
												arg.Term("borel_sets(euclidean_topology(2))"),
												arg.Term("λξ:(num → real). ξ(1)"),
												arg.Term("r - c"))))
									halfPlane := arg.Have(
										"The strict linear inequality cuts out a Borel set",
										"{ξ:num → real | ξ ∈ vec_plane ∧ δ < (r - c) * ξ(1)} ∈ borel_sets(euclidean_topology(2))",
										By(
											borel,
											linear,
											At(
												measurable_function.RealMeasurableIffRay,
												arg.Term("vec_plane"),
												arg.Term("borel_sets(euclidean_topology(2))"),
												arg.Term("λξ:(num → real). (r - c) * ξ(1)"))))
									intersection := arg.Have(
										"Restrict this set to the momentum cone",
										"momentum_cone(T) ∩ {ξ:num → real | ξ ∈ vec_plane ∧ δ < (r - c) * ξ(1)} ∈ "+
											"borel_sets(euclidean_topology(2))",
										By(
											borel,
											At(cones, arg.Term("T")),
											halfPlane,
											At(
												sigma_algebra.SigmaFiniteOperations,
												arg.Term("vec_plane"),
												arg.Term("borel_sets(euclidean_topology(2))"))))
									characterization := arg.Have(
										"Express the level condition as the strict linear inequality",
										"∀ξ:(num → real). "+
											"    c < COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0) ⇔ "+
											"    ξ ∈ momentum_cone(T) ∧ δ < (r - c) * ξ(1)",
										By(intercept, level, At(lineLevel, T, r, δ, arg.Term("c"))))
									identity := arg.Have(
										"Identify each superlevel set with the Borel intersection",
										"{ξ:num → real | "+
											"    ξ ∈ vec_plane ∧ c < COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0)} = "+
											"momentum_cone(T) ∩ {ξ:num → real | ξ ∈ vec_plane ∧ δ < (r - c) * ξ(1)}",
										BySets(characterization))
									arg.Do(By(intersection, identity))
								}))
							arg.Do(By(
								levels,
								borel,
								positive,
								At(
									measurable_function.RealMeasurableIffNonnegRay,
									arg.Term("vec_plane"),
									arg.Term("borel_sets(euclidean_topology(2))"),
									arg.Term("λξ:(num → real). COND(ξ ∈ momentum_cone(T), max(&0, (r * ξ(1) - δ) / ξ(1)), &0)"))))
						}))
					arg.Do(By(
						measurable,
						bounded,
						vanishes,
						At(
							tensor_window.MomentumProfileDef,
							arg.Term("T"),
							arg.Term("&0"),
							arg.Term("λξ:(num → real). max(&0, (r * ξ(1) - δ) / ξ(1))"))))
				}))
			arg.Show(
				"Identify the line query with the corresponding profile probe",
				By(
					width,
					profiles,
					legal,
					multiplier,
					valid,
					expression,
					sites,
					intercept,
					At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
		})
	}),
})}
