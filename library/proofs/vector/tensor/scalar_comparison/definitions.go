// definitions.go — the chapter's definitional layer: the rows and increments
// of the scalar tests of a system of packets of the double window, their
// tests and normalized costs; the loss of a test at a set of primes and the
// fee of its markers; the mean residual width, the mean old length, the
// prefix term and the old-marker term; the large primes of the old markers;
// the predictor, the capacity of a prior and what a calibrated system is; the
// reduced prior; and the test in which short rows replace the last row tap.

package scalar_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarRowsDef — the rows of the scalar tests on the outputs x₁, x₂, y of a
// system: the two difference forms x₁ − y and x₂ − y, then y.
var ScalarRowsDef = scalarRowsDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarRowsDef",
	Key:   "prop_47fec9d027b33be4",
	Const: "scalar_rows",
	Type:  "num → num → complex",
	Equations: []string{
		"∀i j:num. " +
			"    scalar_rows(i, j) = " +
			"    COND(i = j, " +
			"        complex_of_real(&1), " +
			"        COND(j = 2 ∧ i < 2, complex_of_real(-(&1)), complex_of_real(&0)))",
	},
	Reading: "Both packet rows of the double window are the row 1 on the one column y, " +
		"so the matrix has determinant one and rational entries, the same at every embedding.",
})}

// ScalarIncrementsDef — the increments of a scalar test: U on the two
// difference forms and τ on the last row.
var ScalarIncrementsDef = scalarIncrementsDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarIncrementsDef",
	Key:   "prop_86c6e7f1258f67e5",
	Const: "scalar_increments",
	Type:  "real → real → num → real",
	Equations: []string{
		"∀U τ:real. ∀i:num. scalar_increments(U, τ, i) = COND(i < 2, U, τ)",
	},
})}

// ScalarTestDef — the scalar test of a system of packets at the prefix level
// L with the increments U and τ: the test of the family f, the main packets
// for f = 0 and both families for f = 2, that taps the scalar rows of the
// primed outputs above the base.
var ScalarTestDef = scalarTestDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarTestDef",
	Key:   "prop_78968569f30aecd3",
	Const: "scalar_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"window_test",
	Deps: []registry.EntryLike{ScalarRowsDef, ScalarIncrementsDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L:num. " +
			"∀U τ:real. " +
			"    scalar_test(E, Θ, x, G, δ, μ, F, Y, f, L, U, τ) = " +
			"    system_test(E, Θ, x, G, δ, μ, F, Y, f, L, 2, scalar_rows, scalar_increments(U, τ))",
	},
	Reading: "With f = 0 it is the pure test: at the increment t on the last row " +
		"the test T⁰, and at t less the depth drop the lowered test T⁻. With f = 2 it " +
		"is the mixed test, whose rows act on the sums of a main and a reserve output.",
})}

// ScalarCostDef — the normalized cost of a scalar test under the zero-scale
// cost C.
var ScalarCostDef = scalarCostDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarCostDef",
	Key:   "prop_11d53d0a6a87bd49",
	Const: "scalar_cost",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"real",
	Deps: []registry.EntryLike{ScalarRowsDef, ScalarIncrementsDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L:num. " +
			"∀U τ:real. " +
			"    scalar_cost(C, E, Θ, x, G, δ, μ, F, Y, f, L, U, τ) = " +
			"    system_cost(C, E, Θ, x, G, δ, μ, F, Y, f, L, 2, scalar_rows, scalar_increments(U, τ))",
	},
	Reading: "It is the cost of scalar_test(E, Θ, x, G, δ, μ, F, Y, f, L, U, τ) less " +
		"the cost of the background of its packets, in the normalization of the system.",
})}

// SystemUnitDef — the unit of the normalization of a system of packets at the
// calibration integer G: the number of indices, times the batch size, times
// the mass of the sector of the root.
var SystemUnitDef = systemUnitDefThm{family.Define(registry.DefEntry{
	Name:  "SystemUnitDef",
	Key:   "prop_c76a52a51f18a6a9",
	Const: "system_unit",
	Type:  "num → packet_system → real",
	Equations: []string{
		"∀G:num. ∀Y:packet_system. " +
			"    system_unit(G, Y) = " +
			"    &Y.count * " +
			"    &calibration_batch(G) * " +
			"    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})",
	},
	Reading: "Costs, values and capacities of a system " +
		"are divided by it: it is the divisor of system_cost.",
})}

// WindowTestLossDef — the loss of a test at the prime P: its zero-scale cost
// less the mean of its values in the systems of the population of P.
var WindowTestLossDef = windowTestLossDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestLossDef",
	Key:   "prop_5e73224326c53c8c",
	Const: "window_test_loss",
	Type: "(window_test → real) → " +
		"set(set(num)) → " +
		"(set(complex) → ((num → window_system(num)) → real) → real) → " +
		"window_test → " +
		"set(complex) → " +
		"real",
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀V:set(set(num)). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀T:window_test. " +
			"∀P:set(complex). " +
			"    window_test_loss(C, V, E, T, P) = " +
			"    C(T) - E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T))",
	},
	Reading: "It is the term of the prime P on the finite side of the product " +
		"formula, before its weight. For an integral test it is at least zero, by domination.",
})}

// SystemLossDef — the loss of a test of a system of packets at the set S of
// primes of the coefficient field: the sum over S of the weight of the prime
// times the loss there, in the normalization of the system.
var SystemLossDef = systemLossDefThm{family.Define(registry.DefEntry{
	Name:  "SystemLossDef",
	Key:   "prop_c43c2cbd08e9f25a",
	Const: "system_loss",
	Type: "(window_test → real) → " +
		"set(set(num)) → " +
		"(set(complex) → ((num → window_system(num)) → real) → real) → " +
		"field_ops(complex) → " +
		"num → " +
		"packet_system → " +
		"window_test → " +
		"set(set(complex)) → " +
		"real",
	Deps: []registry.EntryLike{SystemUnitDef, WindowTestLossDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀V:set(set(num)). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀G:num. " +
			"∀Y:packet_system. " +
			"∀T:window_test. " +
			"∀S:set(set(complex)). " +
			"    system_loss(C, V, E, K, G, Y, T, S) = " +
			"    real_sum(S, λP:set(complex). nf_weight(K, P) * window_test_loss(C, V, E, T, P)) / " +
			"    system_unit(G, Y)",
	},
	Reading: "The background of the test has the same value at scale zero and in every " +
		"system of a population, so the loss is also the difference of the normalized costs.",
})}

// SystemMarkerFeeDef — the fee of the markers of a test of a system of
// packets at the current scale: the scale times the average over the
// embeddings of the coefficient field of the sum of the marker fees of all
// the windows of the test, in the normalization of the system.
var SystemMarkerFeeDef = systemMarkerFeeDefThm{family.Define(registry.DefEntry{
	Name:  "SystemMarkerFeeDef",
	Key:   "prop_2bc0b2c317b296c5",
	Const: "system_marker_fee",
	Type:  "field_ops(complex) → num → packet_system → window_test → real",
	Deps:  []registry.EntryLike{SystemUnitDef},
	Equations: []string{
		"∀K:field_ops(complex). ∀G:num. ∀Y:packet_system. ∀T:window_test. " +
			"    system_marker_fee(K, G, Y, T) = " +
			"    Y.scale * " +
			"    real_sum(nf_embeddings(K), " +
			"        λu:(complex → complex). Σ_{j<T.windows} window_marker_fee(K, T, j, u)) / " +
			"    &nf_degree(K) / " +
			"    system_unit(G, Y)",
	},
	Reading: "The windows of a test of a system are its markers, so this is the whole " +
		"archimedean fee of the test at the current scale with every window read as a marker. " +
		"It depends on the packets alone: neither the prefix level nor the row taps enter.",
})}

// SystemMeanWidthDef — the mean over the indices of the residual width of
// the main packets of a system.
var SystemMeanWidthDef = systemMeanWidthDefThm{family.Define(registry.DefEntry{
	Name:  "SystemMeanWidthDef",
	Key:   "prop_54fbcccae8d8f10b",
	Const: "system_mean_width",
	Type:  "packet_system → real",
	Equations: []string{
		"∀Y:packet_system. system_mean_width(Y) = (Σ_{α<Y.count} Y.width(α)) / &Y.count",
	},
})}

// SystemOldLengthDef — the mean over the indices of the total nominal
// logarithmic length of the old markers of a system on the leaf l.
var SystemOldLengthDef = systemOldLengthDefThm{family.Define(registry.DefEntry{
	Name:  "SystemOldLengthDef",
	Key:   "prop_462ce0a21fc8b082",
	Const: "system_old_length",
	Type:  "packet_system → num → real",
	Equations: []string{
		"∀Y:packet_system. ∀l:num. " +
			"    system_old_length(Y, l) = (Σ_{α<Y.count} packet_length(Y.packet(α, 2), l)) / &Y.count",
	},
	Reading: "The packet y of an index carries the old markers " +
		"of the index and no other, so its lengths are the old lengths.",
})}

// ScalarPrefixTermDef — the prefix term of the scalar comparison: the mass
// of the order profile times the prefix average of the logarithm of the
// prefix modulus.
var ScalarPrefixTermDef = scalarPrefixTermDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarPrefixTermDef",
	Key:   "prop_ebdf739de9d4d1de",
	Const: "scalar_prefix_term",
	Type:  "double_window → num → set(num) → real",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀F:set(num). " +
			"    scalar_prefix_term(𝒲, G, F) = " +
			"    window_order_mass(𝒲) * prefix_average(G, λL:num. log(&prefix_modulus(F, L)))",
	},
})}

// ScalarOldTermDef — the old-marker term of the scalar comparison: the sum
// over the leaves of the mass of the marks of the two symbols on the leaf,
// times the mean old length of the leaf, over the degree of the coefficient
// field and the share of the leaf.
var ScalarOldTermDef = scalarOldTermDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarOldTermDef",
	Key:   "prop_4da78b5c4f41bf66",
	Const: "scalar_old_term",
	Type:  "double_window → packet_system → real",
	Deps:  []registry.EntryLike{SystemOldLengthDef},
	Equations: []string{
		"∀𝒲:double_window. ∀Y:packet_system. " +
			"    scalar_old_term(𝒲, Y) = " +
			"    real_sum(0 .. window_far_leaves(𝒲.offset), " +
			"        λl:num. " +
			"            (window_profile_mass(𝒲.host, window_mark(𝒲, 1, l)) + " +
			"                window_profile_mass(𝒲.host, window_mark(𝒲, 2, l))) * " +
			"            system_old_length(Y, l) / " +
			"            (&nf_degree(𝒲.host) * window_leaf_share(𝒲.offset, l)))",
	},
	Reading: "The coefficient of each old length is the mass of the current " +
		"marks of its leaf over the degree and the share, with no other factor.",
})}

// ScalarOldPrimesDef — the large primes of the old markers of a system: the
// primes p that carry a frequency of the current band of a leaf into the
// output band of an old marker on that leaf.
var ScalarOldPrimesDef = scalarOldPrimesDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarOldPrimesDef",
	Key:   "prop_376284331c3668db",
	Const: "scalar_old_primes",
	Type:  "real → real → packet_system → set(num)",
	Equations: []string{
		"∀b x:real. ∀Y:packet_system. " +
			"    scalar_old_primes(b, x, Y) = " +
			"    {p:num | " +
			"        nat_prime(p) ∧ " +
			"        (∃α j:num. " +
			"            α < Y.count ∧ " +
			"            j < packet_markers(Y.packet(α, 2)) ∧ " +
			"            fst(packet_band(Y.packet(α, 2), j)) ≤ " +
			"            &p * COND(packet_leaf(Y.packet(α, 2), j) = 0, Y.scale, Y.scale * exp(x)) * exp(b) ∧ " +
			"            &p * COND(packet_leaf(Y.packet(α, 2), j) = 0, Y.scale, Y.scale * exp(x)) ≤ " +
			"            snd(packet_band(Y.packet(α, 2), j)))}",
	},
	Reading: "The current band is the near band at the scale of the system on " +
		"the leaf 0 and the far band on every other leaf. The labels are not read, so " +
		"the set may hold primes at which no current mark meets an old marker; it is " +
		"finite when the system has finitely many indices and its scale is positive.",
})}

// ScalarPredictorDef — the predicted increment of a scalar test above its
// base, at the width v left after the prefix and for the increments h: the
// degree of the coefficient field times the sum over the three rows of the
// increment of the row times v plus the logarithm of the length of the row
// after projection off the rows before it, the rows x₁ − y and x₂ − y being
// scaled by exp(b / m) and exp(M · b / m) on x₁ and x₂, m the degree of K and
// M the number of far leaves.
var ScalarPredictorDef = scalarPredictorDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarPredictorDef",
	Key:   "prop_4619ea52c3a81211",
	Const: "scalar_predictor",
	Type:  "double_window → real → (num → real) → real",
	Equations: []string{
		"∀𝒲:double_window. ∀v:real. ∀h:(num → real). " +
			"    scalar_predictor(𝒲, v, h) = " +
			"    &nf_degree(𝒲.host) * " +
			"    ((h(0) + h(1) + h(2)) * v + " +
			"        h(0) * (log(exp(&2 * 𝒲.width / &nf_degree(𝒲.base)) + &1) / &2) + " +
			"        h(1) * " +
			"        (log(exp(&2 * &window_far_leaves(𝒲.offset) * 𝒲.width / &nf_degree(𝒲.base)) + " +
			"                &1 - " +
			"                &1 / (exp(&2 * 𝒲.width / &nf_degree(𝒲.base)) + &1)) / " +
			"            &2) - " +
			"        h(2) * " +
			"        (log(&1 + " +
			"                exp(-(&2 * 𝒲.width / &nf_degree(𝒲.base))) + " +
			"                exp(-(&2 * &window_far_leaves(𝒲.offset) * 𝒲.width / &nf_degree(𝒲.base)))) / " +
			"            &2))",
	},
	Reading: "The three logarithms are those of the Gram–Schmidt lengths of the rows " +
		"(exp(b/m), 0, −1), (0, exp(M·b/m), −1) and (0, 0, 1); their sum is (1 + M)·b/m. " +
		"The last is the logarithm of the length of the coordinate y in the graph metric.",
})}

// SystemBackgroundDef — the background of the family f of the packets of a
// system: the frames of the packets side by side, without markers or taps.
var SystemBackgroundDef = systemBackgroundDefThm{family.Define(registry.DefEntry{
	Name:  "SystemBackgroundDef",
	Key:   "prop_4f045258e63488d7",
	Const: "system_background",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"packet_system → " +
		"num → " +
		"window_test",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀Y:packet_system. " +
			"∀f:num. " +
			"    system_background(E, Θ, x, G, δ, μ, Y, f) = " +
			"    window_test_pile(COND(f = 2, 6, 3) * Y.count, " +
			"        λq:num. " +
			"            packet_frame(E, " +
			"                Θ, " +
			"                x, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                Y.packet(div(q, COND(f = 2, 6, 3)), " +
			"                    COND(f = 1, 3, 0) + rem(q, COND(f = 2, 6, 3)))))",
	},
	Reading: "It is the test whose cost system_cost subtracts. The family is " +
		"the main packets for f = 0, the reserve packets for f = 1 and both for f = 2.",
})}

// SystemPriorDef — the prior of the family f of a system at the prefix level
// L, with the background dilated by s > 0, the markers at the top τ and the
// prefix taps through the depth u: the packets of the family with their
// markers and a tap of every output modulo the prefix modulus.
var SystemPriorDef = systemPriorDefThm{family.Define(registry.DefEntry{
	Name:  "SystemPriorDef",
	Key:   "prop_9efc382680b26593",
	Const: "system_prior",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"real → " +
		"window_test",
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀f L:num. " +
			"∀s τ u:real. " +
			"    system_prior(E, Θ, x, G, δ, μ, F, Y, f, L, s, τ, u) = " +
			"    window_test_taps(window_test_scale(s, " +
			"            packet_pile(E, Θ, x, G, δ, μ, COND(f = 2, 6, 3) * Y.count, «packets», τ / s)), " +
			"        COND(f = 2, 6, 3) * Y.count, " +
			"        λj:num. λy:(num → num). " +
			"            residue_code(E, " +
			"                calibration_batch(G), " +
			"                prefix_modulus(F, L), " +
			"                pile_output(E, Θ, x, G, δ, μ, «packets», j, y)), " +
			"        λj:num. u)",
	},
	Abbrev: Abbrev{
		{Name: "packets", Text: "λq:num. " +
			"    Y.packet(div(q, COND(f = 2, 6, 3)), COND(f = 1, 3, 0) + rem(q, COND(f = 2, 6, 3)))"},
	},
	Reading: "At s = 1, the marker top and the prefix top it has the readings of the prior " +
		"that system_test builds at r = 0. The reduced prior of a comparison at part of the " +
		"depth has the tops m and u and the dilation the larger of m over the marker top and u " +
		"over the prefix top; the row taps are left out, a tap at the origin costing nothing.",
})}

// SystemPriorCapacityDef — the sum of the capacities of the readings of the
// prior of the family f at the prefix level L, with the markers at the top τ
// and the prefix taps through u, in the normalization of the system: the
// capacities of the markers at the marker top, in proportion to τ, plus for
// each packet the degree times the logarithm of the prefix modulus times u.
var SystemPriorCapacityDef = systemPriorCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "SystemPriorCapacityDef",
	Key:   "prop_256027c5f2234065",
	Const: "system_prior_capacity",
	Type: "field_ops(complex) → " +
		"real → " +
		"num → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"num → " +
		"real → " +
		"real → " +
		"real",
	Deps: []registry.EntryLike{SystemUnitDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀Y:packet_system. ∀f L:num. ∀τ u:real. " +
			"    system_prior_capacity(E, x, G, F, Y, f, L, τ, u) = " +
			"    τ / " +
			"    calibration_marker_top(G) * " +
			"    (Σ_{α<Y.count} (Σ_{j<COND(f = 2, 6, 3)} packet_capacity(x, G, Y.packet(α, COND(f = 1, 3, 0) + j)))) / " +
			"    system_unit(G, Y) + " +
			"    &COND(f = 2, 6, 3) * &nf_degree(E) * log(&prefix_modulus(F, L)) * u",
	},
	Reading: "A marker on one coordinate has the capacity of its window, the mass of its leaf " +
		"times the top times the enlarged logarithmic length, and a prefix tap on one coordinate the " +
		"mass of the root sector times the degree times the logarithm of the modulus times the depth.",
})}

// ScalarCalibratedDef — the system Y is calibrated for the scalar tests with
// increments up to U, the prefix extension a and the tolerance ε, under the
// zero-scale cost C and the means Ψ of a comparison system at its scale. At
// every prefix level the cost of the prior of each family is the sum of its
// capacities; in the prefix average the increment of a pure scalar test above
// its base is the predictor less the last increment times the width of the
// order profile, and that of a mixed scalar test above the two bases is the
// predictor; and at every prime of the coefficient field above a prefix prime
// the base of the reserve packets has, at every level, a mean value equal to
// its cost, and raising its prefix level by a raises its mean value, in the
// prefix average, by the whole capacity of the longer prefix above the basal
// depths. Each of these holds within ε.
var ScalarCalibratedDef = scalarCalibratedDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarCalibratedDef",
	Key:   "prop_4aa8c812b8cc2c3a",
	Const: "scalar_calibrated",
	Type: "(window_test → real) → " +
		"set(set(num)) → " +
		"(set(complex) → ((num → window_system(num)) → real) → real) → " +
		"double_window → " +
		"set(real) → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"real → " +
		"num → " +
		"real → " +
		"bool",
	Deps: []registry.EntryLike{
		ScalarRowsDef,
		ScalarIncrementsDef,
		ScalarCostDef,
		SystemUnitDef,
		WindowTestLossDef,
		SystemMeanWidthDef,
		ScalarPredictorDef,
		SystemPriorCapacityDef,
	},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀V:set(set(num)). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀𝒲:double_window. " +
			"∀Θ:set(real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀U:real. " +
			"∀a:num. " +
			"∀ε:real. " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, ε) ⇔ " +
			"    (∀f L:num. " +
			"        f ≤ 2 ∧ 1 ≤ L ∧ L ≤ calibration_prefix_levels(G) ⇒ " +
			"        |system_cost(C, " +
			"                𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                Y, " +
			"                f, " +
			"                L, " +
			"                0, " +
			"                scalar_rows, " +
			"                scalar_increments(U, U)) - " +
			"            system_prior_capacity(𝒲.host, " +
			"                𝒲.offset, " +
			"                G, " +
			"                F, " +
			"                Y, " +
			"                f, " +
			"                L, " +
			"                calibration_marker_top(G), " +
			"                calibration_prefix_top(G))| ≤ " +
			"        ε) ∧ " +
			"    (∀D τ:real. " +
			"        &0 ≤ τ ∧ τ ≤ D ∧ D ≤ U ⇒ " +
			"        |prefix_average(G, " +
			"                λL:num. " +
			"                    scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, D, τ) - " +
			"                    system_cost(C, " +
			"                        𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        Y, " +
			"                        0, " +
			"                        L, " +
			"                        1, " +
			"                        scalar_rows, " +
			"                        scalar_increments(D, τ)) - " +
			"                    «predictor»(L, D, τ)) + " +
			"            τ * window_order_width(𝒲)| ≤ " +
			"        ε ∧ " +
			"        |prefix_average(G, " +
			"                λL:num. " +
			"                    scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 2, L, D, τ) - " +
			"                    system_cost(C, " +
			"                        𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        Y, " +
			"                        2, " +
			"                        L, " +
			"                        1, " +
			"                        scalar_rows, " +
			"                        scalar_increments(D, τ)) - " +
			"                    «predictor»(L, D, τ))| ≤ " +
			"        ε) ∧ " +
			"    (∀p:num. ∀W:set(complex). " +
			"        p ∈ F ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
			"        (∀L:num. " +
			"            1 ≤ L ∧ L ≤ calibration_prefix_levels(G) ⇒ " +
			"            |window_test_loss(C, V, Ψ, «reserve»(L), W)| ≤ ε * system_unit(G, Y)) ∧ " +
			"        |prefix_average(G, " +
			"                λL:num. " +
			"                    (Ψ(W, " +
			"                            λZ:(num → window_system(num)). " +
			"                                window_test_value(V, Z, «reserve»(L + a))) - " +
			"                        Ψ(W, " +
			"                            λZ:(num → window_system(num)). " +
			"                                window_test_value(V, Z, «reserve»(L)))) / " +
			"                    system_unit(G, Y)) - " +
			"            &3 * " +
			"            &nf_degree(𝒲.host) * " +
			"            log(&prefix_modulus(F, a)) * " +
			"            (calibration_prefix_top(G) - (Σ_{α<Y.count} Y.depth(α)) / &Y.count)| ≤ " +
			"        ε)",
	},
	Abbrev: Abbrev{
		{Name: "predictor", Text: "λL:num. λD:real. λτ:real. " +
			"    scalar_predictor(𝒲, " +
			"        system_mean_width(Y) - log(&prefix_modulus(F, L)), " +
			"        scalar_increments(D, τ))"},
		{Name: "reserve", Text: "λL:num. " +
			"    system_test(𝒲.host, " +
			"        Θ, " +
			"        𝒲.offset, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        F, " +
			"        Y, " +
			"        1, " +
			"        L, " +
			"        1, " +
			"        scalar_rows, " +
			"        scalar_increments(U, U))"},
	},
	Reading: "It packs what the scalar comparison reads of the calibration of the " +
		"tree: the saturation of the priors, the two predictions with the pivot deduction " +
		"in the pure test alone, and the calibration of the reserve at the current scale. " +
		"The rows and increments written in a prior or a base are not read by it.",
})}

// LiteralDecodeDef — the vector of n integers of E that a letter of the
// chosen literal encoding stands for.
var LiteralDecodeDef = literalDecodeDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralDecodeDef",
	Key:   "prop_d58f166670b2f45b",
	Const: "literal_decode",
	Type:  "field_ops(complex) → num → num → num → complex",
	Equations: []string{
		"∀E:field_ops(complex). ∀n a:num. " +
			"    literal_decode(E, n, a) = " +
			"    εv:(num → complex). v ∈ batch_vectors(E, n) ∧ literal_code(E, n, v) = a",
	},
	Reading: "On the letter of a vector of n integers it is that " +
		"vector, the encoding giving different vectors different letters.",
})}

// ScalarRowTestDef — the test in which short rows replace the last row tap
// of the pure scalar test at the level L: the pure test with the increment
// zero on the last row, and, for each label e(i) with i < r, each band of
// index n + q with q < N at the ratio exp ϑ, each index of the system and
// each coordinate of the batch, a window that reads the row χ(i, q) times the
// image under e(i) of that coordinate of the primed output y, written over
// the denominator D, across the sector of the root, on the band multiplied by
// the scale of the system, at the constant top the basal depth of the index
// plus t.
var ScalarRowTestDef = scalarRowTestDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarRowTestDef",
	Key:   "prop_cf88f94bf961c93e",
	Const: "scalar_row_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"packet_system → " +
		"num → " +
		"real → " +
		"real → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → num → complex) → " +
		"num → " +
		"window_test",
	Deps: []registry.EntryLike{ScalarTestDef, LiteralDecodeDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L:num. " +
			"∀U t:real. " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀N n:num. " +
			"∀ϑ:real. " +
			"∀χ:(num → num → complex). " +
			"∀D:num. " +
			"    scalar_row_test(E, Θ, x, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D) = " +
			"    window_test_of(window_test_arity(«base»), " +
			"        window_test_alphabet(«base»), " +
			"        window_test_sector(«base»), " +
			"        window_test_legs(«base»), " +
			"        window_test_tapped(«base»), " +
			"        window_test_site(«base»), " +
			"        window_test_masks(«base»), " +
			"        window_test_mask_leg(«base»), " +
			"        window_test_mask_group(«base»), " +
			"        window_test_mask_type(«base»), " +
			"        window_test_mask_across(«base»), " +
			"        window_test_mask_top(«base»), " +
			"        window_test_windows(«base») + r * N * Y.count * calibration_batch(G), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_leg(«base», j), " +
			"                window_test_legs(«base») - 6 * Y.count + 3 * «index»(j) + 2), " +
			"        λj:num. λa:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_number(«base», j, a), " +
			"                complex_of_real(&D) * " +
			"                χ(«label»(j), «band»(j)) * " +
			"                permutation_map(e(«label»(j)), " +
			"                    literal_decode(E, " +
			"                        calibration_batch(G), " +
			"                        a, " +
			"                        rem(j - window_test_windows(«base»), calibration_batch(G))))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_denominator(«base», j), " +
			"                complex_of_real(&D)), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_type(«base», j), " +
			"                root_sector(calibration_pitch(G))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_across(«base», j), " +
			"                root_sector(calibration_pitch(G))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_band(«base», j), " +
			"                (Y.scale * exp(&(n + «band»(j)) * ϑ), " +
			"                    Y.scale * exp(&(n + «band»(j) + 1) * ϑ))), " +
			"        λj:num. λξ:(num → real). " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_top(«base», j, ξ), " +
			"                Y.depth(«index»(j)) + t))",
	},
	Abbrev: Abbrev{
		{Name: "base", Text: "scalar_test(E, Θ, x, G, δ, μ, F, Y, 0, L, U, &0)"},
		{Name: "index", Text: "λj:num. " +
			"    rem(div(j - window_test_windows(scalar_test(E, Θ, x, G, δ, μ, F, Y, 0, L, U, &0)), " +
			"            calibration_batch(G)), " +
			"        Y.count)"},
		{Name: "band", Text: "λj:num. " +
			"    rem(div(j - window_test_windows(scalar_test(E, Θ, x, G, δ, μ, F, Y, 0, L, U, &0)), " +
			"            calibration_batch(G) * Y.count), " +
			"        N)"},
		{Name: "label", Text: "λj:num. " +
			"    div(j - window_test_windows(scalar_test(E, Θ, x, G, δ, μ, F, Y, 0, L, U, &0)), " +
			"        calibration_batch(G) * Y.count * N)"},
	},
	Reading: "The last row tap at the increment zero repeats the basal tap of the primed " +
		"output y, and each new window names the leg of that basal tap, the sixth tap from the " +
		"last at its index counted in threes, so that its floor is the basal depth. The windows " +
		"of the pure test, the markers, come first and are unchanged. The frequencies of a band " +
		"are relative to the scale of the system, as those of the bands of short rows are.",
})}

// ScalarRowPolesDef — the primes of the poles of a list of rows: the primes
// of the number field E at which one of the rows χ(i, s), i < r and s < N,
// has a negative order.
var ScalarRowPolesDef = scalarRowPolesDefThm{family.Define(registry.DefEntry{
	Name:  "ScalarRowPolesDef",
	Key:   "prop_993c901dae5e95a8",
	Const: "scalar_row_poles",
	Type:  "field_ops(complex) → num → num → (num → num → complex) → set(set(complex))",
	Equations: []string{
		"∀E:field_ops(complex). ∀r N:num. ∀χ:(num → num → complex). " +
			"    scalar_row_poles(E, r, N, χ) = " +
			"    {W:set(complex) | " +
			"        nf_prime(E, W) ∧ (∃i s:num. i < r ∧ s < N ∧ real_of_int(nf_order(E, W, χ(i, s))) < &0)}",
	},
	Reading: "They are the extra places that the denominators of a test with " +
		"short rows bring into the product formula: for nonzero rows a finite set, " +
		"and for short rows a set of primes above the primes resonant for the bands.",
})}
