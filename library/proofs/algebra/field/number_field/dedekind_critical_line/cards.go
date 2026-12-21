package dedekind_critical_line

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_reciprocity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/frobenius_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/rational_double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/rational_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/window_transform"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/scalar_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_adelic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tree_calibration"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

var RationalIdealSeries = rationalIdealSeriesThm{family.Add(registry.ProofEntry{
	Name: "RationalIdealSeries",
	Key:  "prop_22309e4cb048b682",
	Reading: "The rational image in ℝ is a number field whose nonzero integral " +
		"ideals correspond bijectively to positive integers n via (n), with norm n.",
	Deps: []registry.EntryLike{
		real_field.FieldOn,
		rational_image.RationalEmbedding,
		number_field.NumberFieldDef,
		number_field.NumberFieldScalars,
		ring_of_integers.IntegralNormInInt,
		field_norm.FieldNormScalar,
		ideal_norm.PrincipalIdealIndexAbsNorm,
	},
	Build: family.Card(
		"number_field(rational_host) ∧ "+
			"nf_integers(rational_host).carrier = integer_image(real_ring) ∧ "+
			"(∀n:num. "+
			"    0 < n ⇒ "+
			"    nf_ideals(rational_host, n) = {ideal_span(nf_integers(rational_host), {real_of_num(n)})}) ∧ "+
			"(∀I:set(real). "+
			"    ring_ideal(nf_integers(rational_host), I) ∧ I ≠ {real_of_num(0)} ⇒ "+
			"    ∃n:num. 0 < n ∧ I ∈ nf_ideals(rational_host, n))",
		"The basis {1} gives degree one and the norm of an element is the element itself, "+
			"identifying the integer ring. Choose the least positive ideal element and use division "+
			"with remainder for generation and uniqueness. Compute the principal ideal index."),
})}

var ScalarCalibratedSystemExists = scalarCalibratedSystemExistsThm{family.Add(registry.ProofEntry{
	Name: "ScalarCalibratedSystemExists",
	Key:  "prop_ae1e01c888e2fdc0",
	Reading: "Under the supply of completely split primes and of filler partitions, for a " +
		"nonempty finite set of prefix primes above the truncation, a bound on the increments, a " +
		"prefix extension and a tolerance, every large calibration integer has, for every " +
		"zero-scale cost with its comparison systems at all scales and every gap, a batch ring and " +
		"a system of packets of the double window that is calibrated for the scalar tests within " +
		"the tolerance and whose old markers begin beyond the far band of its scale by the gap.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		marked_system.PacketOutputCalibration,
		marked_system.PacketLevelExists,
		marked_system.LevelAlphabetWidths,
		marked_system.AuxiliaryPrimeFrame,
		marked_system.LeafAlphabetsExist,
		phase_schedule.PhaseScheduleExists,
		phase_schedule.OldMarkerFrequencyGap,
		double_window.WindowOrderWidthMass,
		tree_calibration.TreeCalibration,
		tree_calibration.SystemOldMarkerMeans,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀F:set(num). ∀U:real. ∀a:num. ∀ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"nf_real_places(𝒲.host) = ∅",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ " +
				"    &2 * " +
				"    &nf_degree(𝒲.host) * " +
				"    log(&2 * X) * " +
				"    &card({p:num | nf_split(𝒲.host, p) ∧ X < &p ∧ &p ≤ &2 * X})",
			"filler_partition_supply(𝒲, k)",
			"finite(F)",
			"∀p:num. p ∈ F ⇒ nat_prime(p) ∧ k < p",
			"F ≠ ∅",
			"&0 < U",
			"&0 < ε",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Λ:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(real → set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(real → set(complex) → ((num → window_system(num)) → real) → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    (∀κ:real. &0 < κ ⇒ window_comparison(H, 𝒲.host, Θ, V, C, κ, Ω(κ), Ψ(κ))) ∧ " +
			"    (∃δ₀:complex. ∃μ₀:(num → num → num → complex). " +
			"        batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ₀, μ₀)) ⇒ " +
			"    ∃δ:complex. ∃μ:(num → num → num → complex). ∃Y:packet_system. " +
			"        batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"        packet_system_on(𝒲, G, Y) ∧ " +
			"        (∀α j:num. " +
			"            α < Y.count ∧ j < packet_markers(Y.packet(α, 2)) ⇒ " +
			"            Y.scale * exp(𝒲.offset + 𝒲.width + Λ) ≤ fst(packet_band(Y.packet(α, 2), j))) ∧ " +
			"        scalar_calibrated(C, V, Ψ(Y.scale), 𝒲, Θ, G, δ, μ, F, Y, U, a, ε)",
	},
		"Take a schedule with the gap for the prefix primes and the auxiliary prime, raw packets of "+
			"the widths of the digit frame, and build the packets through the levels, the main packets "+
			"x₁ and x₂ with the two symbols at the candidates and the packet y and the reserve with the "+
			"blank symbol; the cost at equal depth with prefixes gives the saturation of both priors. "+
			"Sweep the rows of the pure and of the mixed matrix through the tensor of the levels: a "+
			"level at which every candidate keeps the predicted upper bound exists, the excess being "+
			"sublinear, and at it one candidate is sharp for both matrices on the whole simplex of "+
			"increments, the deficit being concave. The predictor is the sum of the logarithms of the "+
			"Gram–Schmidt lengths of the rows scaled by the enlargements of the two marked alphabets, "+
			"and the pivot of the one column is the whole width of the order profile. At the selected "+
			"level the mean value of the reserve base at the scale of the candidate is its cost, and "+
			"the extension of its prefix reaches its capacity in the prefix average."),
})}

var WindowScalarComparison = windowScalarComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowScalarComparison",
	Key:  "prop_6eb8591247df4396",
	Reading: "The scalar comparison of the tree model. Let K be a Galois number field inside a " +
		"Galois number field E with no real embedding, the width positive and at most 1/10, and the " +
		"truncation at least 2 and at least every prime ramified in E. Assume the band estimate of " +
		"every Frobenius class of E with the supply of its completely split primes, the supply of " +
		"filler partitions and the supply of short rows. Then one constant κ ≥ 0, chosen before the " +
		"element of the group of K and the height, serves at every element and every height above the " +
		"width whose far band ends at or above a prime above the truncation: the degree of E over K " +
		"times the rounding ratio times the prime sum is at most the width of the order profile times " +
		"its mass over the degree of E, plus the mass times half a logarithm that lies between 0 and " +
		"log 3, plus a multiple of κ in which the height enters through the rounding ratio alone.",
	Deps: []registry.EntryLike{
		scalar_comparison.WindowCrossTermSum,
		double_window.WindowOrderWidthMass,
		valuation_tilt.AlgebraicValuationExists,
		ScalarCalibratedSystemExists,
		scalar_comparison.ScalarLossLowerBound,
		scalar_comparison.ScalarSubstitutionInequality,
		scalar_comparison.ScalarBaselineDifference,
		scalar_comparison.ScalarMarkerAccount,
		window_product_formula.WindowProductFormula,
		tensor_adelic.HomogeneousAdelicComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀b:real. ∀k:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"nf_galois(E)",
			"K.carrier ⊆ E.carrier",
			"nf_real_places(E) = ∅",
			"&0 < b",
			"b ≤ &1 / &10",
			"2 ≤ k",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(E, p)",
			"∀g:permutation(complex). ∀δ:real. " +
				"    g ∈ nf_group(E).carrier ∧ &0 < δ ⇒ " +
				"    ∃M:real. " +
				"        &0 < M ∧ " +
				"        (∀A B:real. " +
				"            M ≤ A ∧ A < B ⇒ " +
				"            |(Σ_{p∈{p:num | nat_prime(p) ∧ A < &p ∧ &p ≤ B}} nf_frob_weight(E, g, p) * " +
				"                    log(&p) / " +
				"                    &p) - " +
				"                log(B / A) / &nf_degree(E)| ≤ " +
				"            δ * (&2 + log(B / A)))",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ &2 * &nf_degree(E) * log(&2 * X) * &card({p:num | nf_split(E, p) ∧ X < &p ∧ &p ≤ &2 * X})",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ filler_partition_supply(double_window_of(K, E, b, c, x), k)",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ short_row_supply(double_window_of(K, E, b, c, x))",
		},
		Conclusion: "∃κ:real. " +
			"    &0 ≤ κ ∧ " +
			"    (∀c:permutation(complex). ∀x:real. " +
			"        c ∈ nf_group(K).carrier ∧ b < x ∧ (∃p:num. nat_prime(p) ∧ k < p ∧ &p ≤ exp(x + b)) ⇒ " +
			"        &extension_degree(E, K.carrier, E.carrier) * " +
			"        window_rounding(x) * " +
			"        window_prime_sum(K, b, k, c, x) ≤ " +
			"        «width»(x) * «mass»(x) / &(nf_degree(K) * extension_degree(E, K.carrier, E.carrier)) + " +
			"        «mass»(x) * " +
			"        (log(&1 + " +
			"                exp(-(&2 * b / &nf_degree(K))) + " +
			"                exp(-(&2 * &window_far_leaves(x) * b / &nf_degree(K)))) / " +
			"            &2) + " +
			"        &2 * " +
			"        &extension_degree(E, K.carrier, E.carrier) * " +
			"        (&1 - exp(-b)) * " +
			"        κ * " +
			"        (&1 + window_rounding(x) ^ 2))",
		Abbrev: Abbrev{
			{Name: "width", Text: "λx:real. " +
				"    &extension_degree(E, K.carrier, E.carrier) * b * (&1 + &window_far_leaves(x))"},
			{Name: "mass", Text: "λx:real. " +
				"    &extension_degree(E, K.carrier, E.carrier) * " +
				"    (&1 - exp(-b)) * " +
				"    (&1 + &window_far_leaves(x) * exp(-x))"},
		},
	},
		"Fix c and x, write s for the degree of E over K and r for the rounding ratio, and select the "+
			"primes above the truncation up to exp(x + b), a nonempty finite set of primes unramified in "+
			"E, with a valuation ring above each prime of E over them. For every large calibration "+
			"integer one calibrated system carries three estimates of averages over its levels, each up "+
			"to o(1). The cost difference at the selected places and at the large primes of the old "+
			"markers is at least the prefix term plus the old-marker term plus the sum of the cross "+
			"terms. The baseline difference of the two pure tests is minus the residual width times the "+
			"mass, plus the prefix term, plus the width times the mass over the degree of E, plus the "+
			"mass times half the logarithm. The archimedean fee is at most the residual width times the "+
			"mass plus the old-marker term plus 2·s·(1 − exp(−b))·κ·(1 + r²), κ a constant of the fields "+
			"and the width. The substitution inequality, read after the auxiliary prime of the short rows "+
			"has gone to infinity in the fixed system, puts the first below the sum of the other two; the "+
			"prefix, old-marker and residual-width terms cancel, and the calibration integer goes to "+
			"infinity. By the field descent the cross terms add up to s·r times the prime sum."),
})}

var WindowErrorUniformBound = windowErrorUniformBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorUniformBound",
	Key:  "prop_1c1de928026fc1f6",
	Reading: "Under the hypotheses of the scalar comparison, one constant bounds the " +
		"double-window error of K from above at every element of the group of K and every height " +
		"above the width. The hypotheses are on the fields, the width and the truncation alone, so " +
		"the constant does not depend on the element or the height; nothing is claimed below the width.",
	Deps: []registry.EntryLike{
		WindowScalarComparison,
		double_window.WindowErrorFromComparison,
		double_window.WindowPrimeSumEmpty,
		field_extension.ExtensionDegreePositive,
		relative_primes.ExtensionFinite,
		real_exp_log.ExpLog,
		real_exp_log.ExpLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀b:real. ∀k:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"nf_galois(E)",
			"K.carrier ⊆ E.carrier",
			"nf_real_places(E) = ∅",
			"&0 < b",
			"b ≤ &1 / &10",
			"2 ≤ k",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(E, p)",
			"∀g:permutation(complex). ∀δ:real. " +
				"    g ∈ nf_group(E).carrier ∧ &0 < δ ⇒ " +
				"    ∃M:real. " +
				"        &0 < M ∧ " +
				"        (∀A B:real. " +
				"            M ≤ A ∧ A < B ⇒ " +
				"            |(Σ_{p∈{p:num | nat_prime(p) ∧ A < &p ∧ &p ≤ B}} nf_frob_weight(E, g, p) * " +
				"                    log(&p) / " +
				"                    &p) - " +
				"                log(B / A) / &nf_degree(E)| ≤ " +
				"            δ * (&2 + log(B / A)))",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ &2 * &nf_degree(E) * log(&2 * X) * &card({p:num | nf_split(E, p) ∧ X < &p ∧ &p ≤ &2 * X})",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ filler_partition_supply(double_window_of(K, E, b, c, x), k)",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ short_row_supply(double_window_of(K, E, b, c, x))",
		},
		Conclusion: "∃C:real. window_error_bound(K, b, k, C)",
	},
		"Take κ from the scalar comparison and let C be b·(1 − exp(−b))/(2·m) + (1 − "+
			"exp(−b))·log 3 + 5·(1 − exp(−b))·κ, m the degree of K. At an element c and a height x "+
			"above b, either every prime p above the truncation has log p ≥ x + b, and then the "+
			"prime sum is empty and the error negative; or some prime above the truncation is "+
			"below exp(x + b), and then the comparison holds at c and x and bounds the error by C, "+
			"the degree of E over K being positive. Comparing exp(x + b) with the truncation does "+
			"not decide between the two cases: an interval above the truncation may hold no prime."),
})}

var GaloisWindowErrorBound = galoisWindowErrorBoundThm{family.Add(registry.ProofEntry{
	Name: "GaloisWindowErrorBound",
	Key:  "prop_99be61dbf1b83ad1",
	Reading: "Every Galois number field L has a width between 0 and 1/10, a truncation above " +
		"which every prime is unramified in L, and one constant that bounds the double-window error " +
		"of L at that width and truncation from above, at every element of the group of L and every " +
		"height above the width. The width and the truncation depend on L alone: the width is read " +
		"off two principal split primes of L with i adjoined, and the truncation lies above them.",
	Deps: []registry.EntryLike{
		WindowErrorUniformBound,
		galois_double_window.GaloisFillerPartitionSupply,
		galois_double_window.GaloisShortRowSupply,
		galois_window.AdjoinImaginaryUnitGalois,
		galois_window.PrincipalSplitPrimePair,
		galois_window.FrobeniusWeightBands,
		galois_window.SplitPrimeSupply,
		galois_window.GaloisTowerFrobeniusWeights,
		number_field_lattice.DiscriminantRamification,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(complex).",
		Hypotheses: []string{
			"nf_galois(L)",
		},
		Conclusion: "∃b:real. ∃k:num. ∃C:real. " +
			"    &0 < b ∧ " +
			"    b ≤ &1 / &10 ∧ " +
			"    (∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(L, p)) ∧ " +
			"    window_error_bound(L, b, k, C)",
	},
		"Let E be L with i adjoined, a Galois field of degree e that contains L and has no real "+
			"embedding. Take completely split primes p < q of E with every prime above them principal and "+
			"e·log(q/p) ≤ 1/10, put b = e·log(q/p), which is positive, and take k at least q, at least 2 and "+
			"at least every prime ramified in E, of which there are finitely many. The band estimates of the "+
			"Frobenius classes of E and the supply of its split primes, the supply of filler partitions at "+
			"this width, which holds from the truncation q on, and the supply of short rows are the "+
			"hypotheses of the uniform bound for L inside E. A prime unramified in E is unramified in L."),
})}

var FrobeniusResiduesVanish = frobeniusResiduesVanishThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusResiduesVanish",
	Key:  "prop_8d966e121c74ebe3",
	Reading: "In a Galois number field the Frobenius residue of every element of the " +
		"group is zero at every point whose real part lies strictly between 1/2 and 1: " +
		"the Frobenius series of the element has no pole in the right half of the strip.",
	Deps: []registry.EntryLike{
		GaloisWindowErrorBound,
		galois_double_window.WindowCoefficientFrobeniusSeries,
		window_transform.WindowErrorBoundHolomorphy,
		window_transform.WindowCenteredSumTransform,
		window_transform.WindowTransformStrip,
		frobenius_primes.CyclicPrimeSeries,
		dirichlet_series.DirichletSeriesValue,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"&1 / &2 < re(z)",
			"re(z) < &1",
		},
		Conclusion: "frob_residue(K, g, z) = complex_of_real(&0)",
	},
		"Take a width b, a truncation and a uniform bound of the double-window error of K. The Laplace "+
			"transform T of the centered prime sum at g is then holomorphic on Re w > 0, and on Re w > 1/2 "+
			"it is W(w)·(D(w + 1/2) + h(w + 1/2)) − B/(m·(w − 1/2)), where W is the window transform, D the "+
			"Frobenius series of g, h the excess series, holomorphic on the half-plane to the right of 1/2, "+
			"B = b·(1 − exp(−b)) and m the degree of K. The series D is meromorphic on that half-plane with "+
			"at most simple poles, so the identity continues to the points w + 1/2 of it away from 1 and "+
			"from the poles of D. At a point z = w + 1/2 of the open right half of the strip where D had a "+
			"nonzero residue ρ, the right side would have a simple pole of residue W(w)·ρ, which is not "+
			"zero because the window transform has no zero in the open strip, while T is holomorphic at w."),
})}

var DedekindRightHalfStrip = dedekindRightHalfStripThm{family.Add(registry.ProofEntry{
	Name: "DedekindRightHalfStrip",
	Key:  "prop_87d0de5bfda4f956",
	Reading: "The Dedekind zeta function of a number field has " +
		"no zero whose real part lies strictly between 1/2 and 1.",
	Deps: []registry.EntryLike{
		number_field_places.FieldHost,
		dedekind_zeta.DedekindContinuation,
		frobenius_primes.CyclicPrimeSeries,
		frobenius_primes.SubfieldResidues,
		galois_window.GaloisSubfieldEmbeddings,
		FrobeniusResiduesVanish,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀z:complex.",
		Hypotheses: []string{
			"number_field(F)",
			"&1 / &2 < re(z)",
			"re(z) < &1",
		},
		Conclusion: "dedekind_zeta(F, z) ≠ complex_of_real(&0)",
	},
		"Transfer F to a complex host inside a Galois field K. A zero of its zeta "+
			"function in the right half of the strip gives an element of the relative "+
			"group whose Frobenius residue there is nonzero. The uniform double-window "+
			"bound for K(i) makes every Frobenius residue of K vanish there."),
})}

var DedekindCriticalLine = dedekindCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "DedekindCriticalLine",
	Key:  "prop_f38d4263e361ec12",
	Reading: "For every number field F, every zero s of its " +
		"Dedekind zeta function with 0 < Re s < 1 satisfies Re s = 1/2.",
	Deps: []registry.EntryLike{
		DedekindRightHalfStrip,
		dedekind_zeta.DedekindContinuation,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀z:complex.",
		Hypotheses: []string{
			"number_field(F)",
			"&0 < re(z)",
			"re(z) < &1",
			"dedekind_zeta(F, z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"A zero with real part above 1/2 contradicts the zero-free right half "+
			"of the strip. A zero z with real part below 1/2 reflects, by the "+
			"Dedekind continuation, to the zero 1 − z, whose real part is above 1/2."),
})}

var ZetaZeroReflection = zetaZeroReflectionThm{family.Add(registry.ProofEntry{
	Name: "ZetaZeroReflection",
	Key:  "prop_aabf44752a16cbce",
	Reading: "A zero z of the Riemann zeta function in " +
		"the open critical strip reflects to the zero 1 − z.",
	Deps: []registry.EntryLike{
		RationalIdealSeries,
		dedekind_zeta.DedekindContinuation,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaSums,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&0 < re(z)",
			"re(z) < &1",
			"riemann_zeta(z) = complex_of_real(&0)",
		},
		Conclusion: "riemann_zeta(complex_of_real(&1) - z) = complex_of_real(&0)",
	},
		"Reindex the rational ideal series to identify the regularizations on Re s > 1. For a "+
			"target s choose R > max(2,∣s∣²/(2 Re s)). The disk D(R,R) contains s and 2 inside the "+
			"right half-plane. Apply the identity theorem to identify the two zeta functions at z "+
			"and at 1 − z, and reflect the zero by the Dedekind continuation of the rational host."),
})}

var RationalWindowErrorBound = rationalWindowErrorBoundThm{family.Add(registry.ProofEntry{
	Name: "RationalWindowErrorBound",
	Key:  "prop_4fdcde911efd5524",
	Reading: "The double-window error of the rational field at the width 1/10 is bounded " +
		"above by one constant at every height above the width, at each truncation k ≥ 2. The " +
		"coefficient field is the Gaussian field, which ramifies at 2 alone: that is why the " +
		"truncation starts at 2. The group of the rational field is the identity alone, so the " +
		"bound reads at that one element, and a bound at one truncation gives one at every other.",
	Deps: []registry.EntryLike{
		WindowErrorUniformBound,
		rational_double_window.RationalFillerPartitionSupply,
		rational_double_window.RationalShortRowSupply,
		rational_window.RationalBaseGalois,
		rational_window.GaussianFieldHost,
		rational_window.GaussianFieldAutomorphisms,
		rational_window.GaussianPrimeSplitting,
		rational_window.GaussianFrobeniusWeights,
		rational_window.ModFourPrimeBands,
		rational_window.ModFourSplitPrimeSupply,
		number_field_lattice.ArchPlaces,
	},
	Build: family.Card(Statement{
		Binders: "∀k:num.",
		Hypotheses: []string{
			"2 ≤ k",
		},
		Conclusion: "∃C:real. window_error_bound(modular_base, &1 / &10, k, C)",
	},
		"Apply the uniform bound to the rational field inside the Gaussian field at the width "+
			"1/10. The Gaussian field is a Galois field of degree 2 that contains the rationals; its "+
			"two embeddings send i to i and to −i, so none is real, and every prime above 2 is "+
			"unramified in it. Its group is the identity and conjugation, whose Frobenius weights at a "+
			"prime are the indicators of the classes 1 and 3 modulo 4, so the band estimate of the two "+
			"classes is the band estimate of the two Frobenius classes, and the count of the primes "+
			"congruent to 1 modulo 4, the primes that split completely, is the supply of split primes "+
			"with the constant 2·2. The group of the rational field is the identity alone, where the "+
			"supplies of filler partitions and of short rows hold at every truncation and every height."),
})}

var ZetaRightHalfStrip = zetaRightHalfStripThm{family.Add(registry.ProofEntry{
	Name:    "ZetaRightHalfStrip",
	Key:     "prop_86e6ca4f0514ae42",
	Reading: "The Riemann zeta function has no zero whose real part lies strictly between 1/2 and 1.",
	Deps: []registry.EntryLike{
		RationalWindowErrorBound,
		window_transform.WindowErrorBoundHolomorphy,
		window_transform.WindowGroupSumTransform,
		window_transform.WindowTransformStrip,
		riemann_zeta.ZetaMangoldt,
		riemann_zeta.ZetaContinuation,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&1 / &2 < re(z)",
			"re(z) < &1",
		},
		Conclusion: "riemann_zeta(z) ≠ complex_of_real(&0)",
	},
		"The uniform double-window bound over the rational field makes the Laplace transform "+
			"of the kernel error holomorphic on Re z > 0. On Re z > 1/2 that transform is the "+
			"transform of the window kernel, which has no zero in the open strip, times the "+
			"logarithmic derivative of the zeta function, up to terms holomorphic there. Continue "+
			"the identity: the logarithmic derivative has no pole with real part between 1/2 and 1."),
})}

var RiemannHypothesis = riemannHypothesisThm{family.Add(registry.ProofEntry{
	Name:    "RiemannHypothesis",
	Key:     "prop_3e7a4c449deee6c6",
	Reading: "Every zero of the Riemann zeta function in the open critical strip has real part 1/2.",
	Deps: []registry.EntryLike{
		ZetaZeroReflection,
		ZetaRightHalfStrip,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&0 < re(z)",
			"re(z) < &1",
			"riemann_zeta(z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"A zero with real part above 1/2 contradicts the zero-free right half of the strip. A "+
			"zero z with real part below 1/2 reflects to the zero 1 − z, whose real part is above 1/2."),
})}

var CyclicHeckeCriticalLine = cyclicHeckeCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "CyclicHeckeCriticalLine",
	Key:  "prop_e296269bf669f500",
	Reading: "Every zero in the open strip of a Hecke L-function supplied " +
		"by a character of the given cyclic extension lies on the critical line.",
	Deps: []registry.EntryLike{
		DedekindCriticalLine,
		cyclic_reciprocity.CyclicCharacters,
		hecke_analysis.HeckeContinue,
		hecke_analysis.HeckeEuler,
		dedekind_zeta.DedekindContinuation,
		hecke_analysis.FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀s:complex.",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"finite_hecke(F, ψ)",
			"group_character(nf_relative_group(F, E), ρ)",
			"finite({P:set(complex) | " +
				"        nf_prime(F, P) ∧ " +
				"        (∃W:set(complex). ∃g:permutation(complex). " +
				"            W ∈ nf_fibre(F, E, P) ∧ nf_frobenius(F, E, P, W, g) ∧ hecke_value(F, ψ, P) ≠ ρ(g))})",
			"&0 < re(s)",
			"re(s) < &1",
			"hecke_l(F, ψ, s) = &0",
		},
		Conclusion: "re(s) = &1 / &2",
	},
		"Compare the cyclic character product with the upper zeta function on Re s > 1. Finite Euler "+
			"corrections are invertible in the strip. Continue the identity and use holomorphy of each "+
			"factor there to lift zeros to the upper zeta function. Apply the Dedekind critical-line theorem."),
})}
