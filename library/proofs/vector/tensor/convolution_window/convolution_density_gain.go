package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/density_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/jordan_curve"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// DensityGain takes the least degree across the two sectors in each
// interior band. After dilation the winning line selects an open band whose
// limiting mass depends only on its endpoints and the sector width. Divide
// the allowed loss equally among the bands and take one threshold for all.
var DensityGain = densityGainThm{family.Add(registry.ProofEntry{
	Name: "DensityGain",
	Key:  "prop_7abb6801878bf018",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀I₁ I₂:prod(real, real). ∀κ h g ρ:real. ∀m s k B₀:num. ∀B₁ a:real.",
		Hypotheses: []string{
			"nat_prime(p)",
			"&0 < B₁",
			"&0 < a",
			"&0 < κ",
			"two_sectors(I₁, I₂)",
			"&0 < h",
			"0 < k",
			"conv_grid(h, g, ρ, m, s)",
		},
		Conclusion: "∃T:num. ∀b:num. " +
			"    0 < b ∧ T ≤ b ⇒ " +
			"    ∃P:num. ∀n:num. ∀d:(num → num → num). " +
			"        0 < n ∧ " +
			"        P ≤ n ∧ " +
			"        (∀u j:num. " +
			"            u < 2 * k ∧ j < s + 1 ⇒ " +
			"            «mass»(conv_sector(k, I₁, I₂, u), j, b) - &1 ≤ &d(u, j) / &n ∧ " +
			"            &d(u, j) / &n ≤ «mass»(conv_sector(k, I₁, I₂, u), j, b) + &1) ⇒ " +
			"        ∃M:(num → num). " +
			"            (∀v j:num. v < 2 * k ∧ j < s ⇒ M(j) ≤ d(v, j)) ∧ " +
			"            &n * («leading» * (Σ_{j<s} «radius»(j) * «step»(j)) - a / &2) ≤ " +
			"            Σ_{j<s} «gain»(b, n, d, j, M(j), «radius»(j), «mean»)",
		Abbrev: Abbrev{
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "radius", Text: "λj:num. &(m + j) * ρ"},
			{Name: "width", Text: "λJ:prod(real, real). sector_width(J, {depth_site(&1)})"},
			{Name: "step", Text: "λj:num. &1 / «radius»(j) - &1 / «radius»(j + 1)"},
			{Name: "leading", Text: "&2 * min(«width»(I₁), «width»(I₂)) * h * «mean»"},
			{Name: "cost", Text: "λi:num. λz:real. &(i + 1) * &(2 * m + i) * g * z / &2"},
			{Name: "score", Text: "λi:num. λz x:real. &(i + 1) * g * x - «cost»(i, z)"},
			{Name: "winner", Text: "λj b:num. λξ:(num → real). " +
				"    COND(«cost»(j, ρ) / (&2 * &b) < &(j + 1) * g * ξ(1) ∧ " +
				"        (∀q:num. " +
				"            q < s + 1 ∧ q ≠ j ⇒ " +
				"            &(q + 1) * g * ξ(1) - «cost»(q, ρ) / (&2 * &b) < " +
				"            &(j + 1) * g * ξ(1) - «cost»(j, ρ) / (&2 * &b)), " +
				"        &1 / ξ(1), " +
				"        &0)"},
			{Name: "mass", Text: "λJ:prod(real, real). λj b:num. capacity_integral(J, «winner»(j, b))"},
			{Name: "charge", Text: "λb n:num. λd:(num → num → num). λj:num. " +
				"    Σ_{x∈«convVars»} (&n * (&1 + log(&1 + &d(x, j) / &n)) + &d(x, j) / &b)"},
			{Name: "gain", Text: "λb n:num. λd:(num → num → num). λj l:num. λv G:real. " +
				"    &n * (h * v / &b) * (&l * G / (&n + &k) - &k - &B₀) - " +
				"    B₁ * (κ / &b * log(&p)) * «charge»(b, n, d, j)"},
			{Name: "punctured", Text: "vec_plane ∖ {λi:num. &0}"},
			{Name: "puncturedBorel", Text: "borel_sets(subtopology(euclidean_topology(2), «punctured»))"},
			{Name: "planeBorel", Text: "borel_sets(euclidean_topology(2))"},
			{Name: "cube", Text: "λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2 * ‖ξ‖_2"},
			{Name: "density", Text: "λξ:(num → real). ξ(1) / (&2 * ‖ξ‖_2 ^ 3)"},
			{Name: "test", Text: "λr:real. λξ:(num → real). ξ(1) + (-max(r, &0) * &2) * «cube»(ξ)"},
			{Name: "band", Text: "λJ:prod(real, real). λl u:real. " +
				"    {ξ:num → real | ξ ∈ momentum_cone(J) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ u}"},
			{Name: "interior", Text: "λJ:prod(real, real). λl u:real. " +
				"    «band»(J, l, u) ∖ («band»(J, l, l) ∪ «band»(J, u, u))"},
			{Name: "away", Text: "λJ:prod(real, real). λl u:real. λξ:(num → real). " +
				"    (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ l) ∧ (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ u)"},
			{Name: "restrict", Text: "λJ:prod(real, real). λf:((num → real) → real). λξ:(num → real). " +
				"    COND(ξ ∈ momentum_cone(J), f(ξ), &0)"},
			{Name: "closed", Text: "λJ:prod(real, real). λl u:real. " +
				"    «restrict»(J, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, &1 / ξ(1), &0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		capacity := ctx.Lemma("measure_on(«punctured», "+
			"    «puncturedBorel», "+
			"    capacity_measure)", func(a *Argument) {
			bose := a.Have(
				"The Bose mass is a measure on the punctured plane",
				"measure_on(«punctured», «puncturedBorel», bose_mass)",
				By(
					bose_measure.BoseMeasure,
					bose_measure.BoseHingesDef.At(
						a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("bose_mass"))))
			borel := a.Have(
				"Its measurable sets form a sigma algebra",
				"sigma_algebra_on(«punctured», «puncturedBorel»)",
				By(
					bose,
					measure_space.MeasureSigmaAlgebra.At(
						a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«puncturedBorel»"),
						a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("bose_mass"))))
			upperRays := a.Have(
				"Each coordinate superlevel set is relatively open and hence Borel",
				"∀t:real. {ξ:num → real | ξ ∈ («punctured») ∧ t < ξ(1)} ∈ «puncturedBorel»",
				Derive(func(a *Argument) {
					t := a.FixAs[Real]("t")
					open := a.Have(
						"The coordinate half plane is open",
						"{ξ:num → real | ξ ∈ vec_plane ∧ t < ξ(1)} ∈ euclidean_topology(2)",
						Derive(func(a *Argument) {
							halfPlanes := a.Have(
								"Continuity gives both open coordinate rays",
								"∀c:real. "+
									"    {ξ:num → real | ξ ∈ ⋃euclidean_topology(2) ∧ ξ(1) < c} ∈ euclidean_topology(2) ∧ "+
									"    {ξ:num → real | ξ ∈ ⋃euclidean_topology(2) ∧ c < ξ(1)} ∈ euclidean_topology(2)",
								Derive(func(a *Argument) {
									topology := a.Have(
										"Use the Euclidean topology",
										"is_topology(euclidean_topology(2))",
										By(euclidean_topology.EuclideanTopology.At(a.TermAs[Nat]("2"))))
									continuous := a.Have(
										"Projection to the coordinate is continuous",
										"continuous_map(euclidean_topology(2), real_topology, λξ:(num → real). ξ(1))",
										By(euclidean_topology.CoordinateContinuous.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("1"))))
									a.Show(
										"Apply the ray criterion for continuity",
										By(
											Normalized,
											topology,
											continuous,
											real_valued.ContinuousIntoRealIff.At(
												a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
												a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)"))))
								}))
							rays := a.Simplified(halfPlanes, Fwd(jordan_curve.EuclideanPlanePoints))
							a.Show(
								"Use the upper ray at t",
								By(rays.At(t)))
						}))
					intersection := a.Have(
						"Restrict the half plane by intersection",
						"{ξ:num → real | ξ ∈ («punctured») ∧ t < ξ(1)} = "+
							"{ξ:num → real | ξ ∈ vec_plane ∧ t < ξ(1)} ∩ («punctured»)",
						BySets())
					relative := a.Have(
						"This intersection is relatively open",
						"{ξ:num → real | ξ ∈ («punctured») ∧ t < ξ(1)} ∈ subtopology(euclidean_topology(2), «punctured»)",
						By(
							open,
							intersection,
							topological_space.OpenInSubtopology.At(
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
								a.TermAs[Set[Fun[Nat, Real]]]("{ξ:num → real | ξ ∈ («punctured») ∧ t < ξ(1)}"))))
					a.Show(
						"Relative opens are Borel sets",
						BySets(
							relative,
							borel_space.BorelSigmaAlgebra.At(
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(2), «punctured»)"))))
				}))
			coordinate := a.Have(
				"The coordinate is measurable on the punctured plane",
				"real_measurable(«punctured», «puncturedBorel», λξ:(num → real). ξ(1))",
				By(
					upperRays,
					borel,
					measurable_function.RealMeasurableIffRay.At(
						a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«puncturedBorel»"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)"))))
			density := a.Have(
				"Pass to the nonnegative extended density",
				"extended_measurable(«punctured», «puncturedBorel», λξ:(num → real). extended_of_real(ξ(1)))",
				By(
					borel,
					coordinate,
					measurable_function.ExtendedMeasurableOfReal.At(
						a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«puncturedBorel»"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)"))))
			a.Show(
				"Weight the Bose measure by this coordinate",
				By(
					bose,
					density,
					tensor_window.CapacityMeasureDef,
					density_measure.DensityMeasure.At(
						a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«puncturedBorel»"),
						a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("bose_mass"),
						a.TermAs[Fun[Fun[Nat, Real], extended_nonneg_real.ExtendedNonnegReal]](
							"λξ:(num → real). extended_of_real(ξ(1))"))))
		})

		window := ctx.Lemma("measure_on(vec_plane, «planeBorel», window_measure)", func(a *Argument) {
			lebesgue := a.Have(
				"Use product Lebesgue measure on the plane",
				"measure_on(vec_plane, «planeBorel», product_lebesgue(2))",
				By(euclidean.VecPlaneDef, product_coordinates.ProductLebesgueMeasureOn.At(a.TermAs[Nat]("2"))))
			borel := a.Have(
				"The plane Borel sets form a sigma algebra",
				"sigma_algebra_on(vec_plane, «planeBorel»)",
				By(euclidean.VecPlaneDef, product_coordinates.BorelSetsSigmaAlgebra.At(a.TermAs[Nat]("2"))))
			coordinate := a.Have(
				"The coordinate is Borel measurable",
				"real_measurable(vec_plane, «planeBorel», λξ:(num → real). ξ(1))",
				By(
					product_coordinates.CoordinateMeasurable.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("1")),
					euclidean.VecPlaneDef))
			norm := a.Have(
				"Continuity makes the norm measurable",
				"real_measurable(vec_plane, «planeBorel», λξ:(num → real). ‖ξ‖_2)",
				By(
					euclidean.VecPlaneDef,
					euclidean_topology.NormContinuous.At(a.TermAs[Nat]("2")),
					lattice_poisson.EuclideanContinuousMeasurable.At(
						a.TermAs[Nat]("2"), a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ‖ξ‖_2"))))
			square := a.Have(
				"The square of the norm is measurable",
				"real_measurable(vec_plane, «planeBorel», λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2)",
				By(
					borel,
					norm,
					measurable_function.RealMeasurableMul.At(
						a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ‖ξ‖_2"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ‖ξ‖_2"))))
			cube := a.Have(
				"The cube of the norm is measurable",
				"real_measurable(vec_plane, «planeBorel», λξ:(num → real). «cube»(ξ))",
				By(
					borel,
					square,
					norm,
					measurable_function.RealMeasurableMul.At(
						a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ‖ξ‖_2 * ‖ξ‖_2"),
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ‖ξ‖_2"))))
			rays := a.Have(
				"Test the density against every real threshold",
				"∀r:real. "+
					"    {ξ:num → real | ξ ∈ vec_plane ∧ extended_of_real(r) < extended_of_real(«density»(ξ))} ∈ "+
					"    «planeBorel»",
				Derive(func(a *Argument) {
					a.FixAs[Real]("r")
					scaled := a.Have(
						"Scale the cube by twice the negative of the positive part",
						"real_measurable(vec_plane, «planeBorel», λξ:(num → real). (-max(r, &0) * &2) * («cube»(ξ)))",
						By(
							borel,
							cube,
							measurable_function.RealMeasurableScale.At(
								a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). «cube»(ξ)"),
								a.TermAs[Real]("-max(r, &0) * &2"))))
					difference := a.Have(
						"Subtract this threshold from the coordinate after clearing the denominator",
						"real_measurable(vec_plane, «planeBorel», λξ:(num → real). «test»(r, ξ))",
						By(
							borel,
							scaled,
							coordinate,
							measurable_function.RealMeasurableAdd.At(
								a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)"),
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). (-max(r, &0) * &2) * («cube»(ξ))"))))
					positiveSet := a.Have(
						"The positivity set of the difference is Borel",
						"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < «test»(r, ξ)} ∈ «planeBorel»",
						By(
							borel,
							difference,
							measurable_function.RealMeasurableIffRay.At(
								a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). «test»(r, ξ)"))))
					criterion := a.Have(
						"The difference is positive precisely above the threshold",
						"∀ξ:(num → real). (extended_of_real(r) < extended_of_real(«density»(ξ)) ⇔ &0 < «test»(r, ξ))",
						Derive(func(a *Argument) {
							a.FixAs[Fun[Nat, Real]]("ξ")
							component := a.Have(
								"The norm controls the coordinate",
								"|ξ(1)| ≤ ‖ξ‖_2",
								ByArith(euclidean.ComponentLeNorm.At(a.TermAs[Nat]("1"), a.VecAt[Real](a.TermAs[Nat]("2"), "ξ"))))
							power := a.Have(
								"Expand the third power",
								"‖ξ‖_2^3 = «cube»(ξ)",
								ByArith(
									real_pow.PowAddOne.At(a.TermAs[Real]("‖ξ‖_2"), a.TermAs[Nat]("2")),
									real_pow.PowTwo.At(a.TermAs[Real]("‖ξ‖_2"))))
							a.Do(Simp(Fwd(extended_nonneg_real.OfRealLt)))
							a.Cases(a.TermAs[Bool]("&0 < ‖ξ‖_2"))
							a.When(
								"Away from the origin the denominator is positive",
								func(a *Argument, nonzero Fact) {
									positive := a.Have(
										"Twice the cube is positive",
										"&0 < &2 * ‖ξ‖_2^3",
										ByArith(nonzero, power))
									compare := a.Have(
										"Multiply the comparison by twice the cube",
										"(max(r, &0) < «density»(ξ) ⇔ &0 < «test»(r, ξ))",
										ByArith(
											positive,
											power,
											real_order_field.LessThanDivMulLeft.At(
												a.TermAs[Real]("max(r, &0)"), a.TermAs[Real]("ξ(1)"), a.TermAs[Real]("&2 * ‖ξ‖_2^3"))))
									a.Show(
										"The density must exceed both zero and the threshold",
										By(
											compare,
											real_sup_inf.MaxLessThan.At(
												a.TermAs[Real]("r"), a.TermAs[Real]("&0"), a.TermAs[Real]("«density»(ξ)"))))
								})
							a.Otherwise(
								"At zero both tests fail",
								func(a *Argument, vanishes Fact) {
									origin := a.Have(
										"The norm and the coordinate vanish together here",
										"‖ξ‖_2 = &0 ∧ ξ(1) = &0",
										ByArith(
											vanishes,
											component,
											real_sgn_abs.AbsBounds.At(a.TermAs[Real]("ξ(1)"), a.TermAs[Real]("‖ξ‖_2"))))
									a.Show(
										"The numerator vanishes",
										ByArith(
											origin,
											power,
											real_field.RealDivDef.At(a.TermAs[Real]("ξ(1)"), a.TermAs[Real]("&2 * ‖ξ‖_2^3"))))
								})
						}))
					identify := a.Have(
						"Identify the two subsets of the plane",
						"{ξ:num → real | ξ ∈ vec_plane ∧ extended_of_real(r) < extended_of_real(«density»(ξ))} = "+
							"{ξ:num → real | ξ ∈ vec_plane ∧ &0 < «test»(r, ξ)}",
						BySets(criterion))
					a.Show(
						"Use measurability of the positivity set",
						By(positiveSet, identify))
				}))
			density := a.Have(
				"All upper rays of the density are measurable",
				"extended_measurable(vec_plane, «planeBorel», λξ:(num → real). extended_of_real(«density»(ξ)))",
				By(
					borel,
					rays,
					measurable_function.ExtendedMeasurableIffRay.At(
						a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
						a.TermAs[Fun[Fun[Nat, Real], extended_nonneg_real.ExtendedNonnegReal]](
							"λξ:(num → real). extended_of_real(«density»(ξ))"))))
			a.Show(
				"Weight Lebesgue measure by the window density",
				By(
					lebesgue,
					density,
					tensor_window.WindowMeasureDef,
					density_measure.DensityMeasure.At(
						a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
						a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("product_lebesgue(2)"),
						a.TermAs[Fun[Fun[Nat, Real], extended_nonneg_real.ExtendedNonnegReal]](
							"λξ:(num → real). extended_of_real(«density»(ξ))"))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			p *Expr[Nat],
			I1, I2 *Expr[Prod[Real, Real]],
			κ, h, g, ρ *Expr[Real],
			m, s, k, B0 *Expr[Nat],
			B1, loss *Expr[Real],
			prime, costPos, tolerance, scalePos, sectors, height, blocks, grid Fact,
		) {
			sectorParts := a.Conjuncts(
				a.Unfolded(sectors, TwoSectorsDef),
				"The first sector is nondegenerate",
				"The second sector lies above the first",
				"The two sectors have the same width")
			first, gap, equalWidth := sectorParts[0], sectorParts[1], sectorParts[2]
			gridParts := a.Conjuncts(
				a.Unfolded(grid, ConvGridDef),
				"The spacing exceeds twice the height",
				"The step is positive",
				"There is a first index",
				"There is an active line")
			spacing, pitch, start, length := gridParts[0], gridParts[1], gridParts[2], gridParts[3]
			G, meanDef := a.LetAs[Real]("G", "«mean»")
			_, radiusDef := a.LetAs[Fun[Nat, Real]]("r", "«radius»")
			_, widthDef := a.LetAs[Fun[Prod[Real, Real], Real]]("w", "«width»")
			_, massDef := a.LetAs[Fun[Prod[Real, Real], Fun[Nat, Fun[Nat, Real]]]]("D", "«mass»")
			_, stepDef := a.LetAs[Fun[Nat, Real]]("Δ", "λj:num. &1 / r(j) - &1 / r(j + 1)")
			_, leadingDef := a.LetAs[Real]("A", "&2 * min(w(I₁), w(I₂)) * h * G")
			_, estimateDef := a.LetAs[Fun[Nat, Fun[Nat, Bool]]](
				"F",
				"λj b:num. ∀n:num. ∀d:(num → num → num). ∀l:num. "+
					"    b ≤ n ∧ "+
					"    (∀u:num. "+
					"        u < 2 * k ⇒ "+
					"        D(conv_sector(k, I₁, I₂, u), j, b) - &1 ≤ &d(u, j) / &n ∧ "+
					"        &d(u, j) / &n ≤ D(conv_sector(k, I₁, I₂, u), j, b) + &1) ∧ "+
					"    (∃u:num. u < 2 * k ∧ l = d(u, j)) ⇒ "+
					"    &n * A * (r(j) * Δ(j)) - «gain»(b, n, d, j, l, r(j), G) ≤ &n * (a / &2) / &s")

			limit := a.Have(
				"The normalized mass of a winning line converges to the width times the reciprocal radius drop",
				Statement{
					Binders:    "∀J:prod(real, real). ∀j:num.",
					Hypotheses: []string{"fst(J) < snd(J)", "j < s"},
					Conclusion: "(λb:num. D(J, j, b) / &b) ⟶ &2 * w(J) * Δ(j)",
				},
				Derive(func(a *Argument) {
					J := a.FixAs[Prod[Real, Real]]("J")
					j := a.FixAs[Nat]("j")
					sector := a.Assume()
					l, lowerDef := a.LetAs[Real]("l", "r(j) / &2")
					u, upperDef := a.LetAs[Real]("u", "r(j + 1) / &2")
					f, weightDef := a.LetAs[Fun[Fun[Nat, Real], Real]](
						"f", "λξ:(num → real). COND(l < ξ(1) ∧ ξ(1) < u, &1 / ξ(1), &0)")
					band := a.Have(
						"The open band is bounded away from zero",
						"&0 < l ∧ l < u",
						ByArith(lowerDef, upperDef, radiusDef, start, pitch))
					rescale := a.Have(
						"Dilating the band divides its capacity integral by the dilation factor",
						"∀b:num. 1 ≤ b ⇒ capacity_integral(J, λξ:(num → real). f(λi:num. &b * ξ(i))) = D(J, j, b) / &b",
						Derive(func(a *Argument) {
							a.FixAs[Nat]("b")
							index := a.Assume()
							_, winnerDef := a.LetAs[Fun[Fun[Nat, Real], Real]]("T", "«winner»(j, b)")
							positive := a.Have(
								"The dilation and the slope increment are positive",
								"&0 < &b ∧ &0 < g",
								ByArith(index, spacing, height))
							mass := a.Have(
								"Integrate the winning weight over the cone",
								"D(J, j, b) = "+
									"measure_integral(«punctured», "+
									"    «puncturedBorel», "+
									"    capacity_measure, "+
									"    λξ:(num → real). COND(ξ ∈ momentum_cone(J), T(ξ), &0))",
								Simp(Fwd(massDef), Fwd(winnerDef), Fwd(tensor_window.CapacityIntegralDef)),
								ByArith())
							integrands := a.Have(
								"On the cone the two integrands differ by a constant factor",
								"(λξ:(num → real). COND(ξ ∈ momentum_cone(J), f(λi:num. &b * ξ(i)), &0)) = "+
									"(λξ:(num → real). (&1 / &b) * COND(ξ ∈ momentum_cone(J), T(ξ), &0))",
								Derive(func(a *Argument) {
									z, meshDef := a.LetAs[Real]("z", "ρ / (&2 * &b)")
									mesh := a.Have(
										"The rescaled pitch is positive",
										"&0 < z",
										ByArith(meshDef, positive, pitch))
									intercepts := a.Have(
										"Absorb the dilation in every intercept",
										"∀q:num. &(q + 1) * &(2 * m + q) * g * ρ / &2 / (&2 * &b) = «cost»(q, z)",
										Derive(func(a *Argument) {
											a.FixAs[Nat]("q")
											a.Show(
												"Move both divisors into the pitch",
												ByArith(meshDef, positive))
										}))
									winning := a.Have(
										"The winning region is exactly the inverse image of the open band",
										"∀ξ:(num → real). T(ξ) = COND(l < &b * ξ(1) ∧ &b * ξ(1) < u, &1 / ξ(1), &0)",
										Derive(func(a *Argument) {
											a.FixAs[Fun[Nat, Real]]("ξ")
											active := a.Have(
												"Adjacent crossings determine strict dominance",
												"(&0 < («score»(j, z, ξ(1))) ∧ "+
													"    (∀q:num. q < s + 1 ∧ q ≠ j ⇒ («score»(q, z, ξ(1))) < («score»(j, z, ξ(1)))) ⇔ "+
													"    &(m + j) * z < ξ(1) ∧ ξ(1) < &(m + (j + 1)) * z)",
												By(
													mesh,
													positive,
													sector,
													real_order_field.AffineFanActiveLine.At(m, s, j, g, z, a.TermAs[Real]("ξ(1)"))))
											crossings := a.Have(
												"After dilation the crossings are precisely the band endpoints",
												"(&(m + j) * z < ξ(1) ∧ ξ(1) < &(m + (j + 1)) * z ⇔ l < &b * ξ(1) ∧ &b * ξ(1) < u)",
												ByArith(lowerDef, upperDef, radiusDef, meshDef, positive))
											above := a.Have(
												"The score is positive exactly when the linear term exceeds the intercept",
												"(«cost»(j, z) < &(j + 1) * g * ξ(1) ⇔ &0 < («score»(j, z, ξ(1))))",
												ByArith())
											a.Show(
												"Identify the support of the winning weight",
												Simp(Fwd(winnerDef), Fwd(intercepts), Fwd(above), Fwd(active), Fwd(crossings)),
												By(above, active, crossings))
										}))
									reciprocal := a.Have(
										"On this support the reciprocal scales by the inverse dilation",
										"∀ξ:(num → real). f(λi:num. &b * ξ(i)) = (&1 / &b) * T(ξ)",
										Derive(func(a *Argument) {
											a.FixAs[Fun[Nat, Real]]("ξ")
											a.Show(
												"Cancel the positive dilation on the band",
												Simp(Fwd(weightDef), Fwd(winning)),
												ByArith(positive, band))
										}))
									a.Do(Funext())
									ξ := a.FixAs[Fun[Nat, Real]]("ξ")
									a.Show(
										"Restriction to the cone preserves the factor",
										ByArith(reciprocal.At(ξ)))
								}))
							scaled := a.Have(
								"Take the constant out of the integral",
								"measure_integral(«punctured», "+
									"    «puncturedBorel», "+
									"    capacity_measure, "+
									"    λξ:(num → real). (&1 / &b) * COND(ξ ∈ momentum_cone(J), T(ξ), &0)) = "+
									"(&1 / &b) * "+
									"measure_integral(«punctured», "+
									"    «puncturedBorel», "+
									"    capacity_measure, "+
									"    λξ:(num → real). COND(ξ ∈ momentum_cone(J), T(ξ), &0))",
								By(
									capacity,
									measure_integral.IntegralScale.At(
										a.TermAs[Set[Fun[Nat, Real]]]("«punctured»"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«puncturedBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("capacity_measure"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). COND(ξ ∈ momentum_cone(J), T(ξ), &0)"),
										a.TermAs[Real]("&1 / &b"))))
							a.Show(
								"Recover the normalized capacity",
								Simp(Fwd(tensor_window.CapacityIntegralDef), Fwd(integrands)),
								ByArith(mass, scaled, positive))
						}))
					closure := a.Have(
						"Adding the two boundary slices preserves the window integral",
						"window_integral(J, f) = "+
							"window_integral(J, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, &1 / ξ(1), &0))",
						Derive(func(a *Argument) {
							avoid := a.Have(
								"Almost every point of the cone misses any fixed positive slice",
								Statement{
									Binders:    "∀t:real.",
									Hypotheses: []string{"&0 < t"},
									Conclusion: "measure_ae(vec_plane, " +
										"    «planeBorel», " +
										"    window_measure, " +
										"    λξ:(num → real). (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ t))",
								},
								Derive(func(a *Argument) {
									t := a.FixAs[Real]("t")
									positive := a.Assume()
									ratio := a.Have(
										"The logarithmic length of a degenerate band vanishes",
										"log(t / t) = &0",
										ByArith(positive, real_exp_log.LogOne))
									area := a.Have(
										"Its product with the sector width vanishes",
										"sector_width(J, {depth_site(&1)}) * log(t / t) = &0",
										ByArith(ratio))
									ordered := a.Have(
										"The degenerate band has ordered endpoints",
										"fst(J) ≤ snd(J) ∧ t ≤ t",
										ByArith(sector))
									null := a.Have(
										"The band formula gives zero mass to the slice",
										"window_measure(«band»(J, t, t)) = extended_of_real(&0)",
										By(ordered, positive, area, momentum_profile.WindowMeasureBand.At(J, t, t)))
									exception := a.Have(
										"Outside the slice the coordinate misses its level on the cone",
										"∀ξ:(num → real). ξ ∈ vec_plane ∧ ξ ∉ «band»(J, t, t) ⇒ (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ t)",
										Derive(func(a *Argument) {
											a.FixAs[Fun[Nat, Real]]("ξ")
											off := a.Assume()
											excluded := a.Have(
												"The point fails the slice conditions",
												"¬(ξ ∈ momentum_cone(J) ∧ t ≤ ξ(1) ∧ ξ(1) ≤ t)",
												BySets(off))
											a.Show(
												"Equality would place it on the slice",
												ByArith(excluded))
										}))
									a.Show(
										"The exceptional slice is measurable and null",
										By(
											null,
											exception,
											tensor_window.MomentumConeBandBorel.At(J, t, t),
											extended_nonneg_real.OfRealNeg.At(a.TermAs[Real]("&0")),
											measure_space.AEOffNull.At(
												a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
												a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
												a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"),
												a.TermAs[Set[Fun[Nat, Real]]]("«band»(J, t, t)"),
												a.TermAs[Set[Fun[Nat, Real]]]("λξ:(num → real). (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ t)"))))
								}))
							upper := a.Have(
								"The upper endpoint is positive too",
								"&0 < u",
								ByArith(band))
							both := a.Have(
								"Remove both boundary slices at once",
								"measure_ae(vec_plane, «planeBorel», window_measure, «away»(J, l, u))",
								By(
									band,
									upper,
									window,
									avoid.At(l),
									avoid.At(u),
									measure_space.AEConjunction.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"),
										a.TermAs[Set[Fun[Nat, Real]]]("λξ:(num → real). (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ l)"),
										a.TermAs[Set[Fun[Nat, Real]]]("λξ:(num → real). (ξ ∈ momentum_cone(J) ⇒ ξ(1) ≠ u)"))))
							agree := a.Have(
								"The two weights agree off the boundary",
								"∀ξ:(num → real). ξ ∈ vec_plane ∧ «away»(J, l, u, ξ) ⇒ «restrict»(J, f, ξ) = «closed»(J, l, u, ξ)",
								Derive(func(a *Argument) {
									a.FixAs[Fun[Nat, Real]]("ξ")
									inside := a.Assume()
									a.Show(
										"Strict and weak inequalities agree off the endpoints",
										Simp(Fwd(weightDef)),
										ByArith(inside))
								}))
							ae := a.Have(
								"The restricted weights agree almost everywhere",
								"measure_ae_eq(vec_plane, «planeBorel», window_measure, «restrict»(J, f), «closed»(J, l, u))",
								By(
									both,
									agree,
									measure_space.AEMono.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"),
										a.TermAs[Set[Fun[Nat, Real]]]("«away»(J, l, u)"),
										a.TermAs[Set[Fun[Nat, Real]]]("λξ:(num → real). «restrict»(J, f, ξ) = «closed»(J, l, u, ξ)")),
									measure_space.AEEqualDef.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("«restrict»(J, f)"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("«closed»(J, l, u)"))))
							a.Show(
								"Integrate the almost everywhere equality",
								Simp(Fwd(tensor_window.WindowIntegralDef)),
								By(
									window,
									ae,
									measure_integral.IntegralAE.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("«restrict»(J, f)"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("«closed»(J, l, u)"))))
						}))
					measurable := a.Have(
						"The open band weight on the cone is Borel measurable",
						"real_measurable(vec_plane, «planeBorel», «restrict»(J, f))",
						Derive(func(a *Argument) {
							borel := a.Have(
								"Use the Borel sigma algebra of the window measure",
								"sigma_algebra_on(vec_plane, «planeBorel»)",
								By(
									window,
									measure_space.MeasureSigmaAlgebra.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Set[Fun[Nat, Real]], extended_nonneg_real.ExtendedNonnegReal]]("window_measure"))))
							operations := a.Have(
								"Borel sets are closed under finite unions, intersections and differences",
								Statement{
									Binders:    "∀A B:set(num → real).",
									Hypotheses: []string{"A ∈ «planeBorel»", "B ∈ «planeBorel»"},
									Conclusion: "A ∪ B ∈ «planeBorel» ∧ A ∩ B ∈ «planeBorel» ∧ A ∖ B ∈ «planeBorel»",
								},
								By(
									borel,
									sigma_algebra.SigmaFiniteOperations.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"), a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"))))
							coordinate := a.Have(
								"The frequency coordinate is measurable",
								"real_measurable(vec_plane, «planeBorel», λξ:(num → real). ξ(1))",
								By(
									product_coordinates.CoordinateMeasurable.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("1")),
									euclidean.VecPlaneDef))
							nonnegative := a.Have(
								"The restricted weight is nonnegative",
								"∀ξ:(num → real). ξ ∈ vec_plane ⇒ &0 ≤ «restrict»(J, f, ξ)",
								Derive(func(a *Argument) {
									a.FixAs[Fun[Nat, Real]]("ξ")
									a.Assume()
									a.Show(
										"Its nonzero values are reciprocals of positive frequencies",
										Simp(Fwd(weightDef)),
										ByArith(band))
								}))
							boundary := a.Have(
								"Both boundary slices are Borel",
								"(«band»(J, l, l) ∪ «band»(J, u, u)) ∈ «planeBorel»",
								By(
									operations.At(
										a.TermAs[Set[Fun[Nat, Real]]]("«band»(J, l, l)"), a.TermAs[Set[Fun[Nat, Real]]]("«band»(J, u, u)")),
									tensor_window.MomentumConeBandBorel.At(J, l, l),
									tensor_window.MomentumConeBandBorel.At(J, u, u)))
							openBand := a.Have(
								"Delete them from the closed band",
								"«interior»(J, l, u) ∈ «planeBorel»",
								By(
									boundary,
									operations.At(
										a.TermAs[Set[Fun[Nat, Real]]]("«band»(J, l, u)"),
										a.TermAs[Set[Fun[Nat, Real]]]("(«band»(J, l, l) ∪ «band»(J, u, u))")),
									tensor_window.MomentumConeBandBorel.At(J, l, u)))
							rays := a.Have(
								"Every nonnegative superlevel set is Borel",
								"∀c:real. &0 ≤ c ⇒ {ξ:num → real | ξ ∈ vec_plane ∧ c < «restrict»(J, f, ξ)} ∈ «planeBorel»",
								Derive(func(a *Argument) {
									c := a.FixAs[Real]("c")
									level := a.Assume()
									scaled := a.Have(
										"Scale the coordinate by the level",
										"real_measurable(vec_plane, «planeBorel», λξ:(num → real). c * ξ(1))",
										By(
											borel,
											coordinate,
											measurable_function.RealMeasurableScale.At(
												a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
												a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
												a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). ξ(1)"),
												c)))
									halfPlane := a.Have(
										"The scaled coordinate falls below one on a Borel set",
										"{ξ:num → real | ξ ∈ vec_plane ∧ c * ξ(1) < &1} ∈ «planeBorel»",
										By(
											borel,
											scaled,
											measurable_function.RealMeasurableBelow.At(
												a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
												a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
												a.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). c * ξ(1)"),
												a.TermAs[Real]("&1"))))
									test := a.Have(
										"The superlevel condition is the half plane cut on the open band",
										"∀ξ:(num → real). "+
											"    (c < «restrict»(J, f, ξ) ⇔ "+
											"        ξ ∈ momentum_cone(J) ∧ "+
											"        l ≤ ξ(1) ∧ "+
											"        ξ(1) ≤ u ∧ "+
											"        ¬(l ≤ ξ(1) ∧ ξ(1) ≤ l) ∧ "+
											"        ¬(u ≤ ξ(1) ∧ ξ(1) ≤ u) ∧ "+
											"        c * ξ(1) < &1)",
										Derive(func(a *Argument) {
											a.FixAs[Fun[Nat, Real]]("ξ")
											a.Do(Simp(Fwd(weightDef)))
											a.Cases(a.TermAs[Bool]("l < ξ(1) ∧ ξ(1) < u"))
											a.When(
												"At an interior frequency",
												func(a *Argument, within Fact) {
													positive := a.Have(
														"The frequency exceeds zero",
														"&0 < ξ(1)",
														ByArith(band, within))
													compare := a.Have(
														"Clear the frequency in the reciprocal comparison",
														"(c < &1 / ξ(1) ⇔ c * ξ(1) < &1)",
														ByArith(
															positive,
															real_order_field.LessThanDivMulLeft.At(c, a.TermAs[Real]("&1"), a.TermAs[Real]("ξ(1)"))))
													strict := a.Have(
														"The frequency lies in the closed band and misses both endpoints",
														"l ≤ ξ(1) ∧ ξ(1) ≤ u ∧ ¬(l ≤ ξ(1) ∧ ξ(1) ≤ l) ∧ ¬(u ≤ ξ(1) ∧ ξ(1) ≤ u)",
														ByArith(within))
													zero := a.Have(
														"Zero cannot exceed the level",
														"¬(c < &0)",
														ByArith(level))
													a.Show(
														"The comparison remains only on the cone",
														By(compare, within, strict, zero))
												})
											a.Otherwise(
												"Outside the open interval",
												func(a *Argument, outside Fact) {
													a.Show(
														"The weight is zero and the band condition fails",
														ByArith(level, band, outside))
												})
										}))
									identify := a.Have(
										"Intersect the open band with the half plane",
										"{ξ:num → real | ξ ∈ vec_plane ∧ c < «restrict»(J, f, ξ)} = "+
											"«interior»(J, l, u) ∩ {ξ:num → real | ξ ∈ vec_plane ∧ c * ξ(1) < &1}",
										Derive(func(a *Argument) {
											a.Do(Simp(Fwd(set_basic.Extension)))
											ξ := a.FixAs[Fun[Nat, Real]]("ξ")
											a.Show(
												"Test membership pointwise",
												BySets(test.At(ξ)))
										}))
									a.Show(
										"Both sets in the intersection are Borel",
										By(
											identify,
											halfPlane,
											openBand,
											operations.At(
												a.TermAs[Set[Fun[Nat, Real]]]("«interior»(J, l, u)"),
												a.TermAs[Set[Fun[Nat, Real]]]("{ξ:num → real | ξ ∈ vec_plane ∧ c * ξ(1) < &1}"))))
								}))
							a.Show(
								"Use the nonnegative ray criterion",
								By(
									borel,
									rays,
									nonnegative,
									measurable_function.RealMeasurableIffNonnegRay.At(
										a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
										a.TermAs[Set[Set[Fun[Nat, Real]]]]("«planeBorel»"),
										a.TermAs[Fun[Fun[Nat, Real], Real]]("«restrict»(J, f)"))))
						}))
					bounded := a.Have(
						"The lower frequency gives a uniform reciprocal bound",
						"∃B:real. ∀ξ:(num → real). ξ ∈ momentum_cone(J) ⇒ |f(ξ)| ≤ B",
						Derive(func(a *Argument) {
							a.Take(a.TermAs[Real]("&1 / l"))
							a.FixAs[Fun[Nat, Real]]("ξ")
							a.Assume()
							a.Show(
								"The reciprocal decreases on the positive axis",
								Simp(Fwd(weightDef)),
								ByArith(band))
						}))
					support := a.Have(
						"The weight vanishes outside the closed band",
						"∀ξ:(num → real). ξ ∈ momentum_cone(J) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ f(ξ) = &0",
						Derive(func(a *Argument) {
							a.FixAs[Fun[Nat, Real]]("ξ")
							outside := a.Assume()
							a.Show(
								"Both tails miss the open band",
								Simp(Fwd(weightDef)),
								ByArith(outside))
						}))
					closed := a.Have(
						"Evaluate the closed band by the frequency mass formula",
						"window_integral(J, λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, &1 / ξ(1), &0)) = "+
							"w(J) * (&1 / l - &1 / u)",
						ByArith(widthDef, band, sector, momentum_profile.WindowFrequencyMasses.At(J, l, u)))
					integral := a.Have(
						"Halving the radii doubles the reciprocal difference",
						"window_integral(J, f) = &2 * w(J) * Δ(j)",
						ByArith(closure, closed, lowerDef, upperDef, stepDef, band))
					convergence := a.Have(
						"Dilated capacity integrals tend to the window integral",
						"(λb:num. capacity_integral(J, λξ:(num → real). f(λi:num. &b * ξ(i)))) ⟶ &2 * w(J) * Δ(j)",
						Derive(func(a *Argument) {
							ordered := a.Have(
								"The band endpoints are ordered",
								"l ≤ u",
								ByArith(band))
							a.Show(
								"Apply the window limit to the bounded measurable weight",
								By(
									integral,
									sector,
									band,
									ordered,
									measurable,
									bounded,
									support,
									momentum_profile.WindowMeasureLimit.At(J, l, u, f)))
						}))
					a.Show(
						"Use the dilation identity from index one onwards",
						By(
							rescale,
							convergence,
							real_sequences.LimitEventuallyEqual.At(
								a.TermAs[Fun[Nat, Real]]("λb:num. capacity_integral(J, λξ:(num → real). f(λi:num. &b * ξ(i)))"),
								a.TermAs[Fun[Nat, Real]]("λb:num. D(J, j, b) / &b"),
								a.TermAs[Real]("&2 * w(J) * Δ(j)"),
								a.TermAs[Nat]("1"))))
				}))

			mean := a.Have(
				"The binomial factor in the gain is nonnegative",
				"&0 ≤ G",
				Derive(func(a *Argument) {
					predecessor := a.Have(
						"The block size has a predecessor",
						"suc(k - 1) = k",
						ByArith(blocks))
					pascal := a.Have(
						"Expand the next row by Pascal's formula",
						"binomial(suc(2 * k), suc(k - 1)) = binomial(2 * k, k - 1) + binomial(2 * k, suc(k - 1))",
						By(binomial.Clauses))
					middle := a.Have(
						"The next row dominates the central coefficient",
						"binomial(2 * k, k) ≤ binomial(2 * k + 1, k)",
						ByArith(predecessor, pascal))
					binomialBound := a.Have(
						"Bound the central coefficient by four to the block size",
						"binomial(2 * k, k) ≤ 4^k",
						ByArith(middle, binomial.MiddleBinomialOddBound.At(k)))
					cast := a.Have(
						"The same bound holds over the reals",
						"&binomial(2 * k, k) ≤ &4^k",
						ByArith(binomialBound, real_pow.OfNumPow.At(a.TermAs[Nat]("4"), k)))
					power := a.Have(
						"The normalizing power is positive",
						"&0 < &4^k",
						ByArith(real_pow.PowPos.At(a.TermAs[Real]("&4"), k)))
					complement := a.Have(
						"The complementary probability is nonnegative",
						"&0 ≤ &1 - &binomial(2 * k, k) / &4^k",
						ByArith(cast, power))
					a.Show(
						"Multiply by the block size",
						meanDef.Rw(),
						ByArith(
							complement,
							power,
							real_order_ring.LessEqMulLeft.At(
								a.TermAs[Real]("&k"), a.TermAs[Real]("&0"), a.TermAs[Real]("&1 - &binomial(2 * k, k) / &4^k"))))
				}))
			largePrime := a.Have(
				"The prime exceeds one",
				"&1 < &p",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
			logPositive := a.Have(
				"Its logarithm is positive",
				"&0 < log(&p)",
				By(largePrime, real_exp_log.LogPos.At(a.TermAs[Real]("&p"))))
			second := a.Have(
				"The second sector has the same positive length as the first",
				"fst(I₂) < snd(I₂)",
				ByArith(equalWidth, first, gap))

			perBand := a.Have(
				"In each interior band any attained degree gives the required gain up to its share of the loss",
				"∀j:num. j < s ⇒ ∃N:num. ∀b:num. 0 < b ∧ N ≤ b ⇒ F(j, b)",
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					interior := a.Assume()
					radii := a.Have(
						"The adjacent radii are positive and strictly increasing",
						"&0 < r(j) ∧ r(j) < r(j + 1)",
						ByArith(radiusDef, pitch, start))
					drop := a.Have(
						"Their reciprocal difference is positive",
						"&0 < Δ(j)",
						ByArith(stepDef, radii))
					X, leftDef := a.LetAs[Real]("X", "&2 * w(I₁) * Δ(j)")
					Y, rightDef := a.LetAs[Real]("Y", "&2 * w(I₂) * Δ(j)")
					L, lesserDef := a.LetAs[Real]("L", "&2 * min(w(I₁), w(I₂)) * Δ(j)")
					H, majorantDef := a.LetAs[Real]("H", "|X| + |Y| + &2")
					_, costDef := a.LetAs[Real]("C", "B₁ * κ * log(&p)")
					positiveCost := a.Have(
						"The cost coefficient is positive",
						"&0 < C",
						ByArith(costDef, costPos, scalePos, logPositive))
					upper := a.Have(
						"Allow two units of slack above both limiting masses",
						"&0 < H ∧ X + &2 ≤ H ∧ Y + &2 ≤ H",
						ByArith(
							majorantDef,
							real_sgn_abs.AbsNonneg.At(X),
							real_sgn_abs.AbsNonneg.At(Y),
							real_sgn_abs.AbsDominates.At(X),
							real_sgn_abs.AbsDominates.At(Y)))
					lower := a.Have(
						"Use the narrower sector as a common lower bound",
						"L ≤ X ∧ L ≤ Y",
						ByArith(
							lesserDef,
							leftDef,
							rightDef,
							drop,
							real_sup_inf.MinLowerBound.At(a.TermAs[Real]("w(I₁)"), a.TermAs[Real]("w(I₂)"))))
					_, weightFactorDef := a.LetAs[Real]("J", "h * r(j)")
					δ, lossDef := a.LetAs[Real]("δ", "a / &2 / &s")
					weight := a.Have(
						"The radial weight is positive",
						"&0 < J",
						ByArith(weightFactorDef, height, radii))
					budget := a.Have(
						"Each band has positive error allowance",
						"&0 < δ",
						ByArith(lossDef, tolerance, length))
					mainTerm := a.Have(
						"Factor the target as radial weight times mean times limiting mass",
						"A * (r(j) * Δ(j)) = J * G * L",
						ByArith(weightFactorDef, lesserDef, leadingDef))
					_, totalDef := a.LetAs[Real]("R", "J * (G * (&2 + H * &k) + &k + &B₀) + C * &(2 * k) * (&3 + H)")
					nonnegative := a.Have(
						"The sum of both error coefficients is nonnegative",
						"&0 ≤ R",
						ByArith(totalDef, weight, mean, upper, positiveCost))
					e, epsilonDef := a.LetAs[Real]("e", "δ / (&1 + δ + R)")
					small := a.Have(
						"Choose a precision paying for both errors within this band",
						"&0 < e ∧ e ≤ &1 ∧ R * e ≤ δ",
						ByArith(epsilonDef, budget, nonnegative))
					left := a.Have(
						"Use the mass limit on the first sector",
						"(λt:num. D(I₁, j, t) / &t) ⟶ X",
						By(Normalized, leftDef, first, interior, limit.At(I1, j)))
					right := a.Have(
						"Use the mass limit on the second sector",
						"(λt:num. D(I₂, j, t) / &t) ⟶ Y",
						By(Normalized, rightDef, second, interior, limit.At(I2, j)))
					_, close := a.Obtain(
						"Take one threshold for both mass limits",
						"∃U:num. ∀b:num. U ≤ b ⇒ |D(I₁, j, b) / &b - X| < e ∧ |D(I₂, j, b) / &b - Y| < e",
						By(
							left,
							right,
							small,
							real_sequences.LimitCommonIndex.At(
								a.TermAs[Fun[Nat, Real]]("λt:num. D(I₁, j, t) / &t"),
								a.TermAs[Fun[Nat, Real]]("λt:num. D(I₂, j, t) / &t"),
								X,
								Y,
								e)))
					_, slow := a.Obtain(
						"Beyond another threshold the logarithm is small compared with the dilation",
						"∃V:num. ∀b:num. V ≤ b ⇒ log(&(b + 1)) ≤ e * &b",
						By(small, real_rpow.LogSuccEventuallyBelow.At(e)))
					_, dominates := a.Obtain(
						"Choose a dilation large enough to absorb the fixed costs",
						"∃W:num. H + &1 < &W * e",
						By(small, real_archimedean.Archimedean.At(e, a.TermAs[Real]("H + &1"))))
					a.Take(a.TermAs[Nat]("U + V + W"))
					b := a.FixAs[Nat]("b")
					large := a.Assume()
					thresholds := a.Have(
						"All three threshold conditions hold",
						"U ≤ b ∧ V ≤ b ∧ W ≤ b ∧ &0 < &b",
						ByArith(large))
					room := a.Have(
						"The precision times the dilation dominates the majorant plus one",
						"H + &1 < &b * e",
						ByArith(dominates, thresholds, small))
					absorb := a.Have(
						"The dilation dominates the majorant and absorbs a unit error",
						"H < &b ∧ &1 ≤ &b * e",
						ByArith(room, small, upper))
					approximate := a.Have(
						"Both normalized masses lie within the chosen precision",
						"|D(I₁, j, b) / &b - X| < e ∧ |D(I₂, j, b) / &b - Y| < e",
						By(close.At(b), thresholds))
					logBound := a.Have(
						"The logarithmic bound holds at this dilation",
						"log(&(b + 1)) ≤ e * &b",
						By(slow.At(b), thresholds))

					a.Do(Simp(Fwd(estimateDef)))
					a.FixAs[Nat]("n")
					a.FixAs[Fun[Nat, Fun[Nat, Nat]]]("d")
					a.FixAs[Nat]("l")
					data := a.Conjuncts(
						a.Assume(),
						"The sample size dominates the dilation",
						"Every degree satisfies the lower estimate",
						"Every degree satisfies the upper estimate",
						"The selected degree is attained")
					sizes := a.Have(
						"Both scales are positive and ordered",
						"&0 < &b ∧ &b ≤ &n ∧ &0 < &n",
						ByArith(data[0], large))
					leftRange := a.Have(
						"Absorb the unit rounding error in the first sector",
						"(L - &2 * e) * &b ≤ D(I₁, j, b) - &1 ∧ D(I₁, j, b) + &1 ≤ H * &b",
						ByArith(lower, small, upper, sizes, absorb, approximate))
					rightRange := a.Have(
						"Absorb the same error in the second sector",
						"(L - &2 * e) * &b ≤ D(I₂, j, b) - &1 ∧ D(I₂, j, b) + &1 ≤ H * &b",
						ByArith(lower, small, upper, sizes, absorb, approximate))
					degrees := a.Have(
						"All degrees lie in a common interval",
						"∀u:num. u < 2 * k ⇒ (L - &2 * e) * &b * &n ≤ &d(u, j) ∧ &d(u, j) ≤ H * &b * &n",
						Derive(func(a *Argument) {
							u := a.FixAs[Nat]("u")
							variable := a.Assume()
							rangeBound := a.Have(
								"Each variable belongs to one of the two sectors",
								"(L - &2 * e) * &b ≤ D(conv_sector(k, I₁, I₂, u), j, b) - &1 ∧ "+
									"D(conv_sector(k, I₁, I₂, u), j, b) + &1 ≤ H * &b",
								Simp(Fwd(ConvSectorDef)),
								By(leftRange, rightRange))
							a.Show(
								"Multiply the unit precision estimates by the sample size",
								ByArith(variable, data[2].At(u), data[1].At(u), rangeBound, sizes))
						}))

					deficit := a.Have(
						"Bound the shortfall in the degree contribution",
						"&n * A * (r(j) * Δ(j)) - (&n * (h * r(j) / &b) * (&l * G / (&n + &k) - &k - &B₀)) ≤ "+
							"&n * (J * (G * (&2 + H * &k) + &k + &B₀)) * e",
						Derive(func(a *Argument) {
							slot, attained := a.Unpack(data[3])
							chosen := a.Have(
								"The variable attaining the selected degree puts it in the common interval",
								"(L - &2 * e) * &b * &n ≤ &l ∧ &l ≤ H * &b * &n",
								By(Normalized, attained, degrees.At(slot)))
							unit := a.Have(
								"The precision times the sample size absorbs one",
								"&1 ≤ e * &n",
								ByArith(absorb, sizes, small))
							ordered := a.Have(
								"The lesser limit lies below the common majorant",
								"L ≤ H",
								ByArith(lower, upper))
							correction := a.Have(
								"Budget the extra block size in the denominator",
								"L * &k ≤ H * &k * (e * &n)",
								Derive(func(a *Argument) {
									relaxed := a.Have(
										"Scale the majorant by a factor of at least one",
										"L ≤ H * (e * &n)",
										ByArith(ordered, unit, upper))
									a.Show(
										"Multiply by the block size",
										ByArith(
											relaxed,
											real_order_ring.LessEqMulRight.At(L, a.TermAs[Real]("H * (e * &n)"), a.TermAs[Real]("&k"))))
								}))
							adjust := a.Have(
								"Pass from the sample size to the enlarged denominator",
								"(L - (&2 + H * &k) * e) * &b * (&n + &k) ≤ &l",
								ByArith(correction, chosen, small, upper, sizes))
							fraction := a.Have(
								"Divide by both positive scales",
								"(L - (&2 + H * &k) * e) ≤ &l / (&n + &k) / &b",
								ByArith(adjust, sizes))
							errorBound := a.Have(
								"After multiplication by the mean allow for the two fixed deductions",
								"G * L - (&l * G / (&n + &k) - &k - &B₀) / &b ≤ (G * (&2 + H * &k) + &k + &B₀) * e",
								Derive(func(a *Argument) {
									scaled := a.Have(
										"The mean preserves the lower estimate",
										"G * (L - (&2 + H * &k) * e) ≤ G * (&l / (&n + &k) / &b)",
										By(
											mean,
											fraction,
											real_order_ring.LessEqMulLeft.At(
												G, a.TermAs[Real]("(L - (&2 + H * &k) * e)"), a.TermAs[Real]("&l / (&n + &k) / &b"))))
									fixed := a.Have(
										"Each fixed deduction costs at most its coefficient times the precision",
										"(&k + &B₀) / &b ≤ (&k + &B₀) * e",
										ByArith(
											absorb,
											sizes,
											real_order_ring.LessEqMulRight.At(
												a.TermAs[Real]("&1"), a.TermAs[Real]("&b * e"), a.TermAs[Real]("&k + &B₀"))))
									a.Show(
										"Collect the three losses",
										ByArith(scaled, fixed, sizes))
								}))
							factor := a.Have(
								"The sample size times the radial weight is nonnegative",
								"&0 ≤ &n * J",
								ByArith(weight))
							a.Show(
								"Restore the radial weight and sample size",
								ByArith(
									errorBound,
									weightFactorDef,
									mainTerm,
									factor,
									sizes,
									real_order_ring.LessEqMulLeft.At(
										a.TermAs[Real]("&n * J"),
										a.TermAs[Real]("G * L - (&l * G / (&n + &k) - &k - &B₀) / &b"),
										a.TermAs[Real]("(G * (&2 + H * &k) + &k + &B₀) * e"))))
						}))
					penalty := a.Have(
						"Bound the logarithmic cost across both blocks of variables",
						"B₁ * ((κ / &b) * log(&p)) * («charge»(b, n, d, j)) ≤ &n * C * &(2 * k) * (&3 + H) * e",
						Derive(func(a *Argument) {
							individual := a.Have(
								"Each variable costs at most the same multiple of the precision",
								Statement{
									Binders:    "∀x:num.",
									Hypotheses: []string{"x ∈ «convVars»"},
									Conclusion: "&n * (&1 + log(&1 + &d(x, j) / &n)) + &d(x, j) / &b ≤ (&3 + H) * e * &b * &n",
								},
								Derive(func(a *Argument) {
									x := a.FixAs[Nat]("x")
									member := a.Assume()
									index := a.Have(
										"The variable is in range",
										"x < 2 * k",
										BySets(member))
									degree := a.Have(
										"Use the common upper degree bound",
										"&d(x, j) ≤ H * &b * &n",
										By(index, degrees.At(x)))
									ratios := a.Have(
										"Normalize separately by the sample size and the dilation",
										"&d(x, j) / &n ≤ H * &b ∧ &d(x, j) / &b ≤ H * &n",
										ByArith(degree, sizes))
									compare := a.Have(
										"The logarithm argument lies below the square of the next integer",
										"&0 < &1 + &d(x, j) / &n ∧ "+
											"&1 + &d(x, j) / &n < &(b + 1) * &(b + 1) ∧ "+
											"&0 < &(b + 1) ∧ "+
											"&0 < &(b + 1) * &(b + 1)",
										ByArith(absorb, ratios, sizes))
									logarithm := a.Have(
										"The logarithm therefore costs at most twice the chosen linear bound",
										"log(&1 + &d(x, j) / &n) ≤ &2 * e * &b",
										ByArith(
											logBound,
											compare,
											real_exp_log.LogLessIff.At(
												a.TermAs[Real]("&1 + &d(x, j) / &n"), a.TermAs[Real]("&(b + 1) * &(b + 1)")),
											real_exp_log.LogMul.At(a.TermAs[Real]("&(b + 1)"), a.TermAs[Real]("&(b + 1)"))))
									constant := a.Have(
										"Absorb the constant and linear costs",
										"&1 + &2 * e * &b + H ≤ (&3 + H) * e * &b",
										ByArith(
											absorb,
											upper,
											real_order_ring.LessEqMulLeft.At(H, a.TermAs[Real]("&1"), a.TermAs[Real]("&b * e"))))
									a.Show(
										"Restore the sample size",
										ByArith(logarithm, constant, ratios, sizes))
								}))
							sum := a.Have(
								"Sum the common bound over both blocks",
								"(«charge»(b, n, d, j)) ≤ &(2 * k) * ((&3 + H) * e * &b * &n)",
								By(
									individual,
									num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 * k")),
									num_segment.CardBelowStrict.At(a.TermAs[Nat]("2 * k")),
									real_sum.Bound.At(
										a.TermAs[Set[Nat]]("«convVars»"),
										a.TermAs[Fun[Nat, Real]]("λx:num. &n * (&1 + log(&1 + &d(x, j) / &n)) + &d(x, j) / &b"),
										a.TermAs[Real]("(&3 + H) * e * &b * &n"))))
							a.Show(
								"The inverse dilation in the price cancels the dilation in this bound",
								ByArith(sum, costDef, positiveCost, sizes))
						}))
					allowance := a.Have(
						"The combined error fits the band allowance after scaling",
						"&n * R * e ≤ &n * δ",
						ByArith(small, real_order_ring.LessEqMulLeft.At(a.TermAs[Real]("&n"), a.TermAs[Real]("R * e"), δ)))
					a.Show(
						"Subtract the cost from the degree contribution",
						ByArith(deficit, penalty, allowance, totalDef, lossDef, length))
				}))

			T, uniform := a.Obtain(
				"Choose one threshold valid in every interior band",
				"∃T:num. ∀b:num. 0 < b ∧ T ≤ b ⇒ ∀j:num. j < s ⇒ F(j, b)",
				Derive(func(a *Argument) {
					extend := a.Have(
						"Outside the interior range any threshold suffices",
						"∀j:num. ∃N:num. j < s ⇒ ∀b:num. 0 < b ∧ N ≤ b ⇒ F(j, b)",
						By(perBand))
					_, eventual := a.Obtain(
						"Choose the thresholds as a function of the band",
						"∃U:(num → num). ∀j:num. j < s ⇒ ∀b:num. 0 < b ∧ U(j) ≤ b ⇒ F(j, b)",
						By(extend))
					a.Take(a.TermAs[Nat]("Σ_{j<s} U(j)"))
					b := a.FixAs[Nat]("b")
					large := a.Assume()
					j := a.FixAs[Nat]("j")
					interior := a.Assume()
					member := a.Have(
						"This band occurs in the sum",
						"j ∈ {j:num | j < s}",
						BySets(interior))
					bounded := a.Have(
						"The sum dominates its threshold",
						"U(j) ≤ Σ_{j<s} U(j)",
						By(
							member,
							num_segment.FiniteBelowStrict.At(s),
							nat_sum.TermLeSum.At(a.TermAs[Fun[Nat, Nat]]("U"), a.TermAs[Set[Nat]]("{j:num | j < s}"), j)))
					valid := a.Have(
						"The dilation meets the individual threshold",
						"0 < b ∧ U(j) ≤ b",
						ByArith(bounded, large))
					a.Show(
						"Apply the estimate for this band",
						By(interior, valid, eventual.At(j, b)))
				}))
			a.Take(T)
			b := a.FixAs[Nat]("b")
			large := a.Assume()
			a.Take(b)
			n := a.FixAs[Nat]("n")
			d := a.FixAs[Fun[Nat, Fun[Nat, Nat]]]("d")
			given := a.Assume()

			least := a.Have(
				"Every band has a least attained degree",
				"∀j:num. ∃t:num. (∃u:num. u < 2 * k ∧ t = d(u, j)) ∧ (∀v:num. v < 2 * k ⇒ t ≤ d(v, j))",
				Derive(func(a *Argument) {
					a.FixAs[Nat]("j")
					exists := a.Have(
						"The first variable supplies a degree",
						"∃t:num. ∃u:num. u < 2 * k ∧ t = d(u, j)",
						Derive(func(a *Argument) {
							a.Take(a.TermAs[Nat]("d(0, j)"))
							a.Take(a.TermAs[Nat]("0"))
							a.Show(
								"The first block is nonempty",
								ByArith(blocks))
						}))
					t, smallest := a.Obtain(
						"Take the least natural number in the range",
						"∃t:num. (∃u:num. u < 2 * k ∧ t = d(u, j)) ∧ (∀v:num. v < t ⇒ ¬(∃u:num. u < 2 * k ∧ v = d(u, j)))",
						By(
							exists,
							nat_order.WellOrdering.At(a.TermAs[Set[Nat]]("λt:num. ∃u:num. u < 2 * k ∧ t = d(u, j)"))))
					choice := a.Conjuncts(
						smallest,
						"The degree is attained",
						"No smaller degree occurs")
					a.Take(t)
					a.Do(SplitConj(
						Case(
							"The minimum is attained",
							By(choice[0])),
						Case(
							"It bounds every degree from below",
							Derive(func(a *Argument) {
								v := a.FixAs[Nat]("v")
								included := a.Assume()
								occurs := a.Have(
									"This variable witnesses its degree",
									"∃u:num. u < 2 * k ∧ d(v, j) = d(u, j)",
									Derive(func(a *Argument) {
										a.Take(v)
										a.Show(
											"The variable is in range",
											By(included))
									}))
								a.Show(
									"A smaller value would contradict minimality",
									ByArith(choice[1].At(a.TermAs[Nat]("d(v, j)")), occurs, included))
							}))))
				}))
			M, minimum := a.Obtain(
				"Choose the minimum in every band",
				"∃M:(num → num). ∀j:num. "+
					"    (∃u:num. u < 2 * k ∧ M(j) = d(u, j)) ∧ (∀v:num. v < 2 * k ⇒ M(j) ≤ d(v, j))",
				By(least))
			a.Take(M)
			a.Do(SplitConj(
				Case(
					"The chosen minima lie below every interior degree",
					Derive(func(a *Argument) {
						a.FixAs[Nat]("v")
						j := a.FixAs[Nat]("j")
						indices := a.Assume()
						a.Show(
							"Apply minimality in this band",
							By(minimum.At(j), indices))
					})),
				Case(
					"The band losses sum to at most half the tolerance",
					Derive(func(a *Argument) {
						inputs := a.Conjuncts(
							given,
							"The sample size is positive",
							"The sample size dominates the dilation",
							"The degrees approximate the capacities")
						oneBand := a.Have(
							"Each minimum realizes the individual gain estimate",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j ∈ {j:num | j < s}"},
								Conclusion: "&n * A * (r(j) * Δ(j)) - «gain»(b, n, d, j, M(j), r(j), G) ≤ &n * (a / &2) / &s",
							},
							Derive(func(a *Argument) {
								j := a.FixAs[Nat]("j")
								member := a.Assume()
								interior := a.Have(
									"The index lies in the interior range",
									"j < s",
									BySets(member))
								valid := a.Have(
									"The common threshold applies here",
									"F(j, b)",
									By(interior, large, uniform.At(b, j)))
								attained := a.Have(
									"The minimum is one of the degrees",
									"∃u:num. u < 2 * k ∧ M(j) = d(u, j)",
									By(minimum.At(j)))
								bounds := a.Have(
									"Specialize the capacity comparison to this band",
									Statement{
										Binders:    "∀u:num.",
										Hypotheses: []string{"u < 2 * k"},
										Conclusion: "D(conv_sector(k, I₁, I₂, u), j, b) - &1 ≤ &d(u, j) / &n ∧ " +
											"&d(u, j) / &n ≤ D(conv_sector(k, I₁, I₂, u), j, b) + &1",
									},
									Derive(func(a *Argument) {
										u := a.FixAs[Nat]("u")
										variable := a.Assume()
										included := a.Have(
											"The given comparisons include the interior bands",
											"j < s + 1",
											ByArith(interior))
										a.Show(
											"Use the capacity of the winning line",
											Simp(Fwd(massDef)),
											By(included, variable, inputs[2].At(u, j)))
									}))
								estimate := a.Simplified(valid, Fwd(estimateDef))
								a.Show(
									"Apply the band estimate to the attained minimum",
									By(inputs[1], bounds, attained, estimate.At(n, d, a.TermAs[Nat]("M(j)"))))
							}))
						sum := a.Have(
							"Sum the individual deficits over the interior bands",
							"(Σ_{j<s} (&n * A * (r(j) * Δ(j)) - «gain»(b, n, d, j, M(j), r(j), G))) ≤ "+
								"&s * (&n * (a / &2) / &s)",
							By(
								oneBand,
								num_segment.FiniteBelowStrict.At(s),
								num_segment.CardBelowStrict.At(s),
								real_sum.Bound.At(
									a.TermAs[Set[Nat]]("{j:num | j < s}"),
									a.TermAs[Fun[Nat, Real]]("λj:num. &n * A * (r(j) * Δ(j)) - «gain»(b, n, d, j, M(j), r(j), G)"),
									a.TermAs[Real]("&n * (a / &2) / &s"))))
						factor := a.Have(
							"Factor out the common leading coefficient",
							"(&n * A) * (Σ_{j<s} r(j) * Δ(j)) = Σ_{j<s} &n * A * (r(j) * Δ(j))",
							By(real_sum.ScalarLeft.At(
								a.TermAs[Real]("&n * A"),
								a.TermAs[Fun[Nat, Real]]("λj:num. r(j) * Δ(j)"),
								a.TermAs[Set[Nat]]("{j:num | j < s}"))))
						subtract := a.Have(
							"The sum of deficits is the main term minus the realized total",
							"(Σ_{j<s} (&n * A * (r(j) * Δ(j)) - «gain»(b, n, d, j, M(j), r(j), G))) = "+
								"(Σ_{j<s} &n * A * (r(j) * Δ(j))) - (Σ_{j<s} «gain»(b, n, d, j, M(j), r(j), G))",
							By(
								num_segment.FiniteBelowStrict.At(s),
								real_sum.Sub.At(
									a.TermAs[Set[Nat]]("{j:num | j < s}"),
									a.TermAs[Fun[Nat, Real]]("λj:num. &n * A * (r(j) * Δ(j))"),
									a.TermAs[Fun[Nat, Real]]("λj:num. «gain»(b, n, d, j, M(j), r(j), G)"))))
						a.Show(
							"Cancel the number of bands and collect the radius terms",
							ByArith(length, factor, subtract, sum, radiusDef, stepDef))
					}))))
		})
	}),
})}
