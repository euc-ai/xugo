package bose_measure

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/gaussian_width"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/measure/radon_representation"
	"github.com/euc-ai/xugo/library/registry"
)

var FiniteFourierUniqueness = finiteFourierUniquenessThm{family.Add(registry.ProofEntry{
	Name:    "FiniteFourierUniqueness",
	Key:     "prop_c476fafe81567289",
	Reading: "Two finite positive Borel measures on the plane with identical Fourier transforms agree.",
	Deps: []registry.EntryLike{
		gaussian_width.GaussianPlane,
		radon_representation.RadonRepresentation,
		product_measure.ProductIntegral,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀m n:(set(num → real) → extended_nonneg_real). ∀B:set(num → real).",
		Hypotheses: []string{
			"measure_on({x:num → real | vec⟨2⟩(real_of_num(0), x)}, borel_sets(euclidean_topology(2)), m)",
			"m({x:num → real | vec⟨2⟩(real_of_num(0), x)}) ≠ extended_infinity",
			"measure_on({x:num → real | vec⟨2⟩(real_of_num(0), x)}, borel_sets(euclidean_topology(2)), n)",
			"n({x:num → real | vec⟨2⟩(real_of_num(0), x)}) ≠ extended_infinity",
			"∀v:(num → real). " +
				"    vec⟨2⟩(real_of_num(0), v) ⇒ " +
				"    complex_measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
				"        borel_sets(euclidean_topology(2)), " +
				"        m, " +
				"        λx:(num → real). exp(complex_i * complex_of_real(dot⟨2⟩(real_add, real_mul, v, x)))) = " +
				"    complex_measure_integral({x:num → real | vec⟨2⟩(real_of_num(0), x)}, " +
				"        borel_sets(euclidean_topology(2)), " +
				"        n, " +
				"        λx:(num → real). exp(complex_i * complex_of_real(dot⟨2⟩(real_add, real_mul, v, x))))",
			"B ∈ borel_sets(euclidean_topology(2))",
		},
		Conclusion: "m(B) = n(B)",
	},
		"P15 · §7 · Pressure/Measure/Unique. Convolve with Gaussian kernels. "+
			"Compute the Fourier transform of the Gaussian and justify the integral "+
			"exchanges by absolute integrability. Shrink the kernel width and recover "+
			"the measures from integrals of compactly supported continuous functions."),
})}

var BoseMeasure = boseMeasureThm{family.Add(registry.ProofEntry{
	Name: "BoseMeasure",
	Key:  "prop_3b7259870ba7bb56",
	Reading: "The Bose measure on the punctured plane has unit projection density Σₙ≥₁ n exp(−n∣y∣) " +
		"away from zero, the specified hinge integral, a finite second moment and an exponential tail.",
	Deps: []registry.EntryLike{
		gaussian_width.GaussianPlane,
		product_coordinates.PlanePolar,
		product_measure.ProductNonnegIntegral,
	},
	Build: family.Card(
		"bose_hinges(bose_mass) ∧ "+
			"real_integrable({x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}, "+
			"    borel_sets(subtopology(euclidean_topology(2), "+
			"            {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)})), "+
			"    bose_mass, "+
			"    λx:(num → real). ‖x‖_2 ^ 2) ∧ "+
			"(∀v:(num → real). ∀a:real. "+
			"    vec⟨2⟩(real_of_num(0), v) ∧ ‖v‖_2 = &1 ∧ &0 < a ⇒ "+
			"    bose_mass( "+
			"        {x:num → real | vec⟨2⟩(real_of_num(0), x) ∧ a < dot⟨2⟩(real_add, real_mul, v, x)}) = "+
			"    extended_of_real(&1 / (exp(a) - &1)))",
		"P16 · §7 · Pressure/Measure/Projection. For independent standard exponential "+
			"E and planar Gaussian G take twice the sum of the laws of √(2E)G/n. Compute "+
			"the one-dimensional projection and integrate its positive part. For a > 0 "+
			"the hinge is ‖x‖ log(1/(1−exp(−a/‖x‖))) with value zero at x = 0."),
})}

var HingeUniqueness = hingeUniquenessThm{family.Add(registry.ProofEntry{
	Name: "HingeUniqueness",
	Key:  "prop_648e6c71373f4b77",
	Reading: "All positive-threshold hinge integrals in all directions determine the " +
		"Bose measure on the punctured plane, even with infinite mass near the origin.",
	Deps: []registry.EntryLike{
		FiniteFourierUniqueness,
		BoseMeasure,
		product_measure.ProductIntegral,
		complex_measure_integral.ComplexDominatedConvergenceAE,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀m:(set(num → real) → extended_nonneg_real). ∀B:set(num → real).",
		Hypotheses: []string{
			"bose_hinges(m)",
			"B ∈ " +
				"borel_sets(subtopology(euclidean_topology(2), " +
				"        {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∖ {λi:num. real_of_num(0)}))",
		},
		Conclusion: "m(B) = bose_mass(B)",
	},
		"P17 · §7 · Pressure/Measure/Unique. Right differences of hinges recover the projections "+
			"away from zero. Coordinate projections give the second moment. Take symmetric second "+
			"differences of the compensated exponential integral, dominated by the squared norm. "+
			"Apply P15 to the resulting finite weighted measure and remove the weight away from zero."),
})}
