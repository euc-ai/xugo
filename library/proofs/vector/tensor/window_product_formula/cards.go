package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/sublinear_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/price_average"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_sensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

var MarkerPenalizedPowerBound = markerPenalizedPowerBoundThm{family.Add(registry.ProofEntry{
	Name: "MarkerPenalizedPowerBound",
	Key:  "prop_9d2333dc5077088f",
	Reading: "A penalized power of the argument of a marker is controlled by the square of " +
		"the argument alone, whatever the index of the power. With the penalty of the mean " +
		"degree m₀ and the constant c₀ at the rescaling index b, the power i of z · exp(1/2 + " +
		"c₀) / L, times the exponential of −b times the penalty at i / b, is at most the " +
		"exponential of b · m₀ · z² / (2 · L²). Here z is the absolute value of the argument and " +
		"L any positive radius; the index i is not bounded, and at i = 0 the left side is one.",
	Deps: []registry.EntryLike{
		window_penalty.PenaltyProfileDef,
	},
	Build: family.Card(Statement{
		Binders: "∀b i:num. ∀m₀ c₀ L z:real.",
		Hypotheses: []string{
			"0 < b",
			"&0 < m₀",
			"&0 < L",
			"&0 ≤ z",
		},
		Conclusion: "exp(-(&b * penalty_profile(m₀, c₀, &i / &b))) * (exp(&1 / &2 + c₀) / L * z) ^ i ≤ " +
			"exp(&b * m₀ * z ^ 2 / (&2 * L ^ 2))",
	},
		"For i = 0 the left side is one, and for z = 0 and i > 0 it is zero. Otherwise "+
			"put a = b · m₀ · z² / (i · L²). The penalty at i / b is at least (i / b) · "+
			"(log(i / (b · m₀)) / 2 + c₀), so the logarithm of the left side is at most (i "+
			"/ 2) · (1 + log a), the constants c₀ and the logarithms of L cancelling, and "+
			"log a ≤ a − 1 makes this at most i · a / 2, the exponent on the right."),
})}

var SensorSeedSecondMoment = sensorSeedSecondMomentThm{family.Add(registry.ProofEntry{
	Name: "SensorSeedSecondMoment",
	Key:  "prop_60fec3328a98a6b5",
	Reading: "The second moment of the argument of a sensor over its two seeds. For a sensor " +
		"alphabet at a rescaling index b ≥ 2 and complex numbers x and v, the sum over two letters " +
		"of the alphabet of the squared absolute value of x plus the value of the first plus v times " +
		"the value of the second is at most the square of the number of letters times |x|² + 1 + " +
		"|v|², plus cross terms of the order of the number of letters. So the mean square exceeds " +
		"|x|² + 1 + |v|² by an amount that vanishes as the alphabet grows, uniformly on bounded sets " +
		"of x and v. At b = 1 a slot may have two symbols, both of value one, and the bound fails.",
	Deps: []registry.EntryLike{
		tensor_window.SensorAlphabetDef,
	},
	Build: family.Card(Statement{
		Binders: "∀P:set(num). " +
			"∀b:num. " +
			"∀m:(num → num). " +
			"∀Q:set(num). " +
			"∀γ:(num → num → num). " +
			"∀w:(num → complex). " +
			"∀x v:complex.",
		Hypotheses: []string{
			"sensor_alphabet(P, b, m, Q, γ, w)",
			"2 ≤ b",
		},
		Conclusion: "real_sum(Q, λc:num. real_sum(Q, λe:num. |x + w(c) + v * w(e)| ^ 2)) ≤ " +
			"&card(Q) ^ 2 * (|x| ^ 2 + &1 + |v| ^ 2) + &2 * &card(Q) * (|x| + |x| * |v|) + &2 * |v|",
	},
		"The letters are the tuples of one symbol for each prime, so the alphabet is finite "+
			"and the sum of its values is the product over the primes of the sum of the values of "+
			"a slot. A slot has at least four symbols when b ≥ 2: its roots of unity, of an order "+
			"at least three, sum to zero and the second copy of one adds one, so the values of the "+
			"alphabet sum to one, and each has absolute value one. Expand the square: the three "+
			"squares give the main term, and each cross term is twice the real part of a product "+
			"in which a sum of values, equal to one, stands for a factor of the number of letters."),
})}

var WindowMarkerSensorCost = windowMarkerSensorCostThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkerSensorCost",
	Key:  "prop_34718db6f660f5e9",
	Reading: "The norm share of a marker: the step of the induction that bounds the norms of the " +
		"terms of the context of a test. Attach the sensor of a window read as a marker, with a lid of " +
		"one piece, to any context B over the rational functions in the formal variables of the test, " +
		"and read B and the result as contexts with polynomial entries. Let Y be the root of one plus " +
		"the mean square, over the assignments of B, of the input at the embedding σ, and take the " +
		"torus on which the multiplier of the leg has the log radius 1/2 − log(√2 · Y), the multiplier " +
		"of the seed the log radius log Y, and the multiplier of the power i the log radius −b times " +
		"the penalty at i / b with the angular mass over the lower end m₀. A norm bound of B on that " +
		"torus, averaged over its assignments, gives one of the result larger by the logarithm of the " +
		"size of the alphabet, log b, and b · m₀ / 2 times one plus three over that size.",
	Deps: []registry.EntryLike{
		WindowSensorAttachDef,
		EmpiricalNormBoundDef,
		MarkerPenalizedPowerBound,
		SensorSeedSecondMoment,
		window_penalty.PenaltyProfileDef,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀r t:real. " +
			"∀P:set(num). " +
			"∀b:num. " +
			"∀m:(num → num). " +
			"∀Q:set(num). " +
			"∀γ:(num → num → num). " +
			"∀w:(num → complex). " +
			"∀B:cone_context(set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀j:num. " +
			"∀B₀ X:cone_context((num → num) → complex). " +
			"∀σ:(complex → complex). " +
			"∀ρ:(num → real). " +
			"∀N:real.",
		Hypotheses: []string{
			"nf_host(F)",
			"σ ∈ nf_embeddings(F)",
			"sensor_alphabet(P, b, m, Q, γ, w)",
			"2 ≤ b",
			"∀e:num. e ∈ Q ⇒ w(e) ∈ F.carrier",
			"j < T.windows",
			"j ∈ M",
			"k(j) = 1",
			"&0 < «mass»",
			"∀y:(num → num). y ∈ cone_assignments(B₀) ⇒ «input»(y) ∈ F.carrier",
			"gauss_context(F, «dimension», B₀) = B",
			"gauss_context(F, «dimension», X) = " +
				"window_sensor_attach(F, T, M, D, cut, h, k, r, t, Q, w, b ^ 2, B, j)",
			"empirical_norm_bound(F, «dimension», B₀, σ, ρ, N)",
			"ρ(j * (b ^ 2 + 3)) = &1 / &2 - log(real_sqrt(&2) * «rms»)",
			"ρ(j * (b ^ 2 + 3) + 1) = log(«rms»)",
			"∀i:num. i < b ^ 2 ⇒ ρ(j * (b ^ 2 + 3) + 3 + i) = -(&b * penalty_profile(«mass», &0, &i / &b))",
		},
		Conclusion: "empirical_norm_bound(F, " +
			"    «dimension», " +
			"    X, " +
			"    σ, " +
			"    ρ, " +
			"    N + log(&card(Q)) + log(&b) + &b * «mass» / &2 * (&1 + &3 / &card(Q)))",
		Abbrev: Abbrev{
			{Name: "dimension", Text: "T.windows * (b ^ 2 + 3)"},
			{Name: "mass", Text: "sector_width(T.window_type(j), {depth_site(&1)}) / fst(T.band(j))"},
			{Name: "input", Text: "λy:(num → num). " +
				"    window_test_input(T, j, λq:num. COND(q < T.arity, y(q), 0))"},
			{Name: "rms", Text: "real_sqrt(&1 + " +
				"    real_sum(cone_assignments(B₀), λy:(num → num). |σ(«input»(y))| ^ 2) / " +
				"    &card(cone_assignments(B₀)))"},
		},
	},
		"The term of an assignment of the result is the term of B at its restriction juxtaposed with the "+
			"unit taps of the two new letters and with the leg, so its norm is the product of theirs. On the "+
			"torus the power i of the leg is the penalty variable times (U · Z)^i, Z the input plus the "+
			"value of the letter of the piece plus V times the value of the seed, and "+
			"MarkerPenalizedPowerBound with L = √2 · Y bounds it by exp(b · m₀ · |Z|² / (2 · L²)); the leg "+
			"has b² entries, so its norm is at most b times the largest. The new letters are uniform and "+
			"independent of the assignment of B, and the second moment over the seeds, applied to σ of the "+
			"values of the alphabet, again the value function of a sensor alphabet, bounds the mean of |Z|² "+
			"by L² · (1 + 3 / |Q|), Y being at least one. The number of assignments grows by the factor |Q|²."),
})}

var WindowRecalibrationSensorCost = windowRecalibrationSensorCostThm{family.Add(registry.ProofEntry{
	Name: "WindowRecalibrationSensorCost",
	Key:  "prop_85a5ba7bc1d1249e",
	Reading: "The norm share of a recalibrated window: the step of the induction that bounds the " +
		"norms of the terms of the context of a test. Attach the sensor of a window read under " +
		"recalibration, with a lid of at most three pieces and the cleared denominator D, to any context " +
		"B over the rational functions in the formal variables of the test, and suppose that the input " +
		"has absolute value at most exp(W) at the embedding σ on the assignments of B. On the torus " +
		"where the lid multiplier has the log radius W, the multiplier of the seed W + log|σ(D)| and the " +
		"multiplier of the leg its negative less log 5, every power of the leg has absolute value at " +
		"most one, and a norm bound of B averaged over its assignments gives one of the result larger by " +
		"log b and half the number of new letters times the logarithm of the size of the alphabet.",
	Deps: []registry.EntryLike{
		WindowSensorAttachDef,
		EmpiricalNormBoundDef,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀r t:real. " +
			"∀b:num. " +
			"∀Q:set(num). " +
			"∀w:(num → complex). " +
			"∀B:cone_context(set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀j:num. " +
			"∀B₀ X:cone_context((num → num) → complex). " +
			"∀σ:(complex → complex). " +
			"∀ρ:(num → real). " +
			"∀N W:real.",
		Hypotheses: []string{
			"nf_host(F)",
			"σ ∈ nf_embeddings(F)",
			"1 ≤ b",
			"finite(Q)",
			"Q ≠ ∅",
			"∀e:num. e ∈ Q ⇒ w(e) ∈ F.carrier ∧ |σ(w(e))| = &1",
			"j < T.windows",
			"j ∉ M",
			"k(j) ≤ 3",
			"D(j) ∈ F.carrier",
			"D(j) ≠ &0",
			"∀y:(num → num). y ∈ cone_assignments(B₀) ⇒ «input»(y) ∈ F.carrier ∧ |σ(«input»(y))| ≤ exp(W)",
			"gauss_context(F, «dimension», B₀) = B",
			"gauss_context(F, «dimension», X) = " +
				"window_sensor_attach(F, T, M, D, cut, h, k, r, t, Q, w, b ^ 2, B, j)",
			"empirical_norm_bound(F, «dimension», B₀, σ, ρ, N)",
			"ρ(j * (b ^ 2 + 3)) = -(W + log(|σ(D(j))|)) - log(&5)",
			"ρ(j * (b ^ 2 + 3) + 1) = W + log(|σ(D(j))|)",
			"ρ(j * (b ^ 2 + 3) + 2) = W",
		},
		Conclusion: "empirical_norm_bound(F, " +
			"    «dimension», " +
			"    X, " +
			"    σ, " +
			"    ρ, " +
			"    N + &(k(j) + 1) * log(&card(Q)) / &2 + log(&b))",
		Abbrev: Abbrev{
			{Name: "dimension", Text: "T.windows * (b ^ 2 + 3)"},
			{Name: "input", Text: "λy:(num → num). " +
				"    window_test_input(T, j, λq:num. COND(q < T.arity, y(q), 0))"},
		},
	},
		"The term of an assignment of the result is the term of B at its restriction juxtaposed with "+
			"the unit taps of the k(j) + 1 new letters and with the leg, so its norm is the product of "+
			"theirs. On the torus the argument of the leg is σ(D) times the input, plus the lid multiplier "+
			"times σ(D) times the sum of the values of the letters of the pieces, plus the seed multiplier "+
			"times the value of the seed: at most (k(j) + 2) · exp(W) · |σ(D)| ≤ 5 · exp(W) · |σ(D)| in "+
			"absolute value, the values having absolute value one. The leg multiplier has the radius "+
			"exp(−W) / (5 · |σ(D)|), so every power has absolute value at most one and the leg of b² "+
			"entries has norm at most b. The number of assignments grows by the factor |Q|^(k(j) + 1)."),
})}

var WindowMarkerPenaltyRemoval = windowMarkerPenaltyRemovalThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkerPenaltyRemoval",
	Key:  "prop_53859b1c0b7721c4",
	Reading: "The penalty step: removing the penalties of one marker in the context of a whole test, " +
		"the weights of every other formal variable held. At the initial weights, the two multipliers of " +
		"each sensor at S² · l / b and S · u / b, l and u the ends of its band, and the lid multipliers " +
		"at δ / b for a positive δ, with the markers of a set L penalized, the power i of the window j " +
		"carrying the weight ε times the penalty at i / b with the angular mass over the lower end m₀, " +
		"setting the penalties of one marker of L to zero raises the cone value at the Gauss extension " +
		"of the geometric price by at most ε · m₀ · (1 + 1/S)², up to any η on a set of indices b of the " +
		"ultrafilter, for every depth S beyond a bound that depends on the test and its lids alone.",
	Deps: []registry.EntryLike{
		WindowTestContextDef,
		WindowSensorWeightDef,
		window_penalty.PowerPenaltyLoss,
		window_penalty.PenaltyMeanSecondMoment,
		gauss_extension.GaussConeDomination,
		price_average.TensorPriceLaw,
		probe_lattice.ProbeLowTapSupplied,
		cone_reindex.ConeValueReindex,
		tensor_window.RescaledSystemOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀j:num. " +
			"∀P:set(num). " +
			"∀m:(num → num → num). " +
			"∀Q:(num → set(num)). " +
			"∀γ:(num → num → num → num). " +
			"∀w:(num → num → complex). " +
			"∀F:(num → field_ops(complex)).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
			"j < T.windows",
			"j ∈ M",
			"∀i:num. i < T.windows ⇒ sector_cut(T.window_type(i), cut(i), k(i))",
			"∀i:num. " +
				"    i < T.windows ∧ i ∈ M ⇒ " +
				"    (∀y:(num → num). y ∈ «assignments» ⇒ window_test_input(T, i, y) ∈ nf_integers(K).carrier)",
			"∀i:num. " +
				"    i < T.windows ∧ i ∉ M ⇒ " +
				"    D(i) ∈ nf_integers(K).carrier ∧ " +
				"    D(i) ≠ &0 ∧ " +
				"    (∀y:(num → num). " +
				"        y ∈ «assignments» ⇒ D(i) * window_test_input(T, i, y) ∈ nf_integers(K).carrier)",
			"ultra_on(V)",
			"∀n:num. {b:num | n ≤ b} ∈ V",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"∀b:num. " +
				"    0 < b ⇒ " +
				"    nf_host(F(b)) ∧ K.carrier ⊆ F(b).carrier ∧ (∀e:num. e ∈ Q(b) ⇒ w(b, e) ∈ F(b).carrier)",
		},
		Conclusion: "∃S₀:real. ∀S δ ε η:real. ∀L:set(num). " +
			"    S₀ ≤ S ∧ &0 < δ ∧ &0 < ε ∧ &0 < η ∧ j ∈ L ∧ L ⊆ M ⇒ " +
			"    {b:num | " +
			"        «value»(b, S, δ, ε, L ∖ {j}) - «value»(b, S, δ, ε, L) ≤ " +
			"        ε * «mass»(j) * (&1 + &1 / S) ^ 2 + η} ∈ " +
			"    V",
		Abbrev: Abbrev{
			{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
			{Name: "mass", Text: "λi:num. sector_width(T.window_type(i), {depth_site(&1)}) / fst(T.band(i))"},
			{Name: "value", Text: "λb:num. λS δ ε:real. λL:set(num). " +
				"    cone_value(multivariate_rational_field(F(b), T.windows * (b ^ 2 + 3)), " +
				"        gauss_extension(F(b), " +
				"            T.windows * (b ^ 2 + 3), " +
				"            H, " +
				"            window_sensor_weight(b ^ 2, " +
				"                λi:num. S ^ 2 * fst(T.band(i)) / &b, " +
				"                λi:num. S * snd(T.band(i)) / &b, " +
				"                λi:num. δ / &b, " +
				"                λi:num. λq:num. COND(i ∈ L, ε * penalty_profile(«mass»(i), &0, &q / &b), &0))), " +
				"        window_test_context(F(b), T, M, D, cut, h, k, S, S ^ 2, Q(b), w(b), b ^ 2, T.windows))"},
		},
	},
		"Read the two geometric values in a system of scale zero at a prime of the alphabets, chosen "+
			"so close to the geometric price on these contexts that their difference vanishes along it, "+
			"the formal variables becoming scalars of the valuations of their weights. Reorder the "+
			"variables and the legs, which changes no value, so that the leg of the marker comes last on "+
			"the rest of the context. That leg sends the powers of the argument of the sensor from the "+
			"depth −S, where a tap of the argument is supplied by copying there the taps of the body and "+
			"of the new letters, all above −S beyond a bound, to S² with a multiplier of valuation S² · l. "+
			"The power penalty loss bounds the change by the mean of ε times the penalty at m₀ · (1 + 1/S) "+
			"times an exponential variable, and its second moment bounds that mean by ε · m₀ · (1 + 1/S)²."),
})}

var WindowTestScaleOn = windowTestScaleOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestScaleOn",
	Key:  "prop_d97768e80603895b",
	Reading: "The dilations of a test over a number field, by any real factor, and the tests " +
		"obtained by raising its window tops by any amounts over the radius are tests over that " +
		"field with the same sector ends. So the admissible class is closed under the two motions " +
		"the comparison uses, and the cost and the values of the moved tests are those of tests.",
	Deps: []registry.EntryLike{
		WindowTestOnDef,
		WindowTestScaleDef,
		WindowTestRaiseDef,
		WindowTestMoveDef,
		WindowTestBodyDef,
		WindowTestRectangleDef,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test.",
		Hypotheses: []string{
			"window_test_on(K, Θ, T)",
		},
		Conclusion: "(∀r:real. window_test_on(K, Θ, window_test_scale(r, T))) ∧ " +
			"(∀s:(num → real). window_test_on(K, Θ, window_test_raise(T, s)))",
	},
		"A motion keeps the variables, the tapped values, the readings and their sectors and bands, so "+
			"the assignments, the types and the rectangles are those of the test. A multiple of a point of "+
			"the plane is in the plane and a multiple of zero is zero, which keeps the legs in the plane "+
			"and the floors on the axis. On a rectangle the radius is at least the lower end of the band, "+
			"so the reciprocal of the radius is continuous and bounded there, and a multiple of a bounded "+
			"measurable top, or its sum with a multiple of that reciprocal, is bounded and measurable."),
})}

var WindowSensorGeometricLimit = windowSensorGeometricLimitThm{family.Add(registry.ProofEntry{
	Name: "WindowSensorGeometricLimit",
	Key:  "prop_2620a2011a6ad733",
	Reading: "The shift of the top, in the geometric price. Take a test whose windows are read by " +
		"lids shifted by s(j): the windows of M as markers, with the lid multiplier one, s(j) = 0 and " +
		"integral inputs, and the others with their inputs cleared by D(j) and a formal lid multiplier " +
		"of the nonzero weight s(j) / b. In the context of the whole test give the two multipliers of " +
		"each sensor the weights (S² · l + α(j)) / b and (S · u + β(j)) / b, l and u the ends of its " +
		"band, and the penalties of the markers the weight zero. Then the cone value at the Gauss " +
		"extension of the geometric price, less the nominal deduction, tends, the rescaling index " +
		"first along the ultrafilter and S after, to the zero-scale cost of the test with each top " +
		"raised by s(j) over the radius, plus the sum over the windows of the angular mass of the type " +
		"times −α(j) / l − β(j) / u − s(j) · (1/l − 1/u). The denominators leave no term.",
	Deps: []registry.EntryLike{
		WindowZeroCostDef,
		WindowTestContextDef,
		WindowSensorWeightDef,
		WindowSensorAdjustmentDef,
		WindowLidReadsDef,
		WindowTestScaleOn,
		window_sensor.LidRectangleFormula,
		window_sensor.LidCorrectionLimit,
		probe_limit.ProbeSpliceDecomposition,
		probe_lattice.ProbeLowTapSupplied,
		gauss_extension.GaussConeDomination,
		price_average.TensorPriceLaw,
		momentum_profile.WindowScalarPull,
		tensor_window.RescaledSystemOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀α β s:(num → real). " +
			"∀P:set(num). " +
			"∀m:(num → num → num). " +
			"∀Q:(num → set(num)). " +
			"∀γ:(num → num → num → num). " +
			"∀w:(num → num → complex). " +
			"∀F:(num → field_ops(complex)). " +
			"∀η:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, T)",
			"∀j:num. j < T.windows ⇒ window_lid_reads(T, j, cut(j), h(j), k(j), s(j))",
			"∀j:num. " +
				"    j < T.windows ∧ j ∈ M ⇒ " +
				"    s(j) = &0 ∧ " +
				"    (∀y:(num → num). y ∈ «assignments» ⇒ window_test_input(T, j, y) ∈ nf_integers(K).carrier)",
			"∀j:num. " +
				"    j < T.windows ∧ j ∉ M ⇒ " +
				"    s(j) ≠ &0 ∧ " +
				"    D(j) ∈ nf_integers(K).carrier ∧ " +
				"    D(j) ≠ &0 ∧ " +
				"    (∀y:(num → num). " +
				"        y ∈ «assignments» ⇒ D(j) * window_test_input(T, j, y) ∈ nf_integers(K).carrier)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"∀b:num. " +
				"    0 < b ⇒ " +
				"    nf_host(F(b)) ∧ K.carrier ⊆ F(b).carrier ∧ (∀e:num. e ∈ Q(b) ⇒ w(b, e) ∈ F(b).carrier)",
			"&0 < η",
		},
		Conclusion: "∃S₀:real. ∀S:real. " +
			"    S₀ ≤ S ⇒ " +
			"    {b:num | " +
			"        |cone_value(multivariate_rational_field(F(b), T.windows * (b ^ 2 + 3)), " +
			"                gauss_extension(F(b), " +
			"                    T.windows * (b ^ 2 + 3), " +
			"                    H, " +
			"                    window_sensor_weight(b ^ 2, " +
			"                        λj:num. (S ^ 2 * fst(T.band(j)) + α(j)) / &b, " +
			"                        λj:num. (S * snd(T.band(j)) + β(j)) / &b, " +
			"                        λj:num. s(j) / &b, " +
			"                        λj:num. λi:num. &0)), " +
			"                window_test_context(F(b), " +
			"                    T, " +
			"                    M, " +
			"                    D, " +
			"                    cut, " +
			"                    h, " +
			"                    k, " +
			"                    S, " +
			"                    S ^ 2, " +
			"                    Q(b), " +
			"                    w(b), " +
			"                    b ^ 2, " +
			"                    T.windows)) - " +
			"            window_sensor_adjustment(T, cut, h, k, S, S ^ 2, b, card(Q(b))) - " +
			"            C(window_test_raise(T, s)) - " +
			"            (Σ_{j<T.windows} sector_width(T.window_type(j), {depth_site(&1)}) * " +
			"                (-(α(j) / fst(T.band(j))) - " +
			"                    β(j) / snd(T.band(j)) - " +
			"                    s(j) * (&1 / fst(T.band(j)) - &1 / snd(T.band(j)))))| < " +
			"        η} ∈ " +
			"    V",
		Abbrev: Abbrev{
			{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
		},
	},
		"Read the values in a system of scale zero at a prime of the alphabets, chosen so close to the "+
			"geometric price on the countably many contexts at hand that the differences vanish along it, "+
			"the formal variables becoming scalars of the valuations of their weights. A penalty variable "+
			"of weight zero acts by an integral map with an integral inverse. The splice of the masks and "+
			"the formula for a sensor with a lid, applied to one sensor at a time with the others present, "+
			"give the value of the test whose windows are read on the cleared inputs under the lids raised "+
			"by s(j) / r, plus the corrections; the denominators have rescaled valuation zero there, and "+
			"the lids read as the windows of the raised test. That value is the cost of the raised test: "+
			"the system agrees with the cost on the integral tests read by lids, by the geometric clause "+
			"of the zero-scale cost, and the raised test is a limit in the mean of its tops of such tests "+
			"after its denominators are cleared, in this system and in the system that realizes the cost."),
})}

var WindowTestArchimedeanCost = windowTestArchimedeanCostThm{family.Add(registry.ProofEntry{
	Name: "WindowTestArchimedeanCost",
	Key:  "prop_d3744555327ee724",
	Reading: "The archimedean cost of a test at one embedding, in the geometric price. For a " +
		"test with admissible modes whose windows are read by lids, the markers with one piece and " +
		"the recalibrated windows with cleared denominators, take the context of the whole test at " +
		"the initial weights: the two multipliers of each sensor at S² · l / b and S · u / b, the " +
		"lid multipliers of the recalibrated windows at δ / b, and the power i of a marker at ε " +
		"times the penalty at i / b. At an embedding u of the field, and an embedding σ of the field " +
		"of the index above it, read the height inequality with two shifts: one of mass one that " +
		"moves the multipliers by κ / b times the log radii of the two modes, the bound W(u, j) " +
		"moving the lid, and one of mass κ / ε that cancels the penalties. Then a norm bound holds " +
		"on the torus of the two shifts, and κ / b times it plus the two changes of the geometric " +
		"cone value is at most the change of the zero-scale cost when the recalibrated tops are " +
		"raised by κ · W(u, j) over the radius, plus κ times the fee of the modes, plus κ times the " +
		"sum over the recalibrated windows of the angular mass times (1/l − 1/u) times log|u(D(j))|, " +
		"plus η: for every δ below a bound at which no lid weight vanishes, then every S beyond a " +
		"bound, then every ε below a bound, then a set of indices b of the ultrafilter. The last sum " +
		"cancels against the primes of the denominators by the product formula.",
	Deps: []registry.EntryLike{
		WindowSensorGeometricLimit,
		WindowMarkerSensorCost,
		WindowRecalibrationSensorCost,
		WindowMarkerPenaltyRemoval,
		MarkerPenalizedPowerBound,
		SensorSeedSecondMoment,
		EmpiricalNormBoundDef,
		WindowTestContextDef,
		WindowSensorWeightDef,
		WindowArchimedeanFeeDef,
		WindowModesOnDef,
		WindowLidReadsDef,
		WindowTestScaleOn,
		window_penalty.PenaltyMeanSecondMoment,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀W:((complex → complex) → num → real). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀κ:real. " +
			"∀P:set(num). " +
			"∀m:(num → num → num). " +
			"∀Q:(num → set(num)). " +
			"∀γ:(num → num → num → num). " +
			"∀w:(num → num → complex). " +
			"∀F:(num → field_ops(complex)). " +
			"∀η:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, T)",
			"window_modes_on(K, T, M, W)",
			"∀j:num. j < T.windows ∧ j ∈ M ⇒ k(j) = 1 ∧ window_lid_reads(T, j, cut(j), h(j), k(j), &0)",
			"∀j:num. ∀u:(complex → complex). ∀c:real. " +
				"    j < T.windows ∧ j ∉ M ∧ u ∈ nf_embeddings(K) ∧ &0 ≤ c ∧ c ≤ &1 ⇒ " +
				"    window_lid_reads(T, j, cut(j), h(j), k(j), c) ∧ " +
				"    window_lid_reads(T, j, cut(j), h(j), k(j), c + κ * W(u, j))",
			"∀j:num. " +
				"    j < T.windows ∧ j ∉ M ⇒ " +
				"    D(j) ∈ nf_integers(K).carrier ∧ " +
				"    D(j) ≠ &0 ∧ " +
				"    (∀y:(num → num). " +
				"        y ∈ «assignments» ⇒ D(j) * window_test_input(T, j, y) ∈ nf_integers(K).carrier)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"∀b:num. " +
				"    0 < b ⇒ " +
				"    nf_host(F(b)) ∧ K.carrier ⊆ F(b).carrier ∧ (∀e:num. e ∈ Q(b) ⇒ w(b, e) ∈ F(b).carrier)",
			"&0 < η",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ " +
			"        δ < δ₀ ∧ " +
			"        (∀j:num. ∀u:(complex → complex). " +
			"            j < T.windows ∧ j ∉ M ∧ u ∈ nf_embeddings(K) ⇒ δ + κ * W(u, j) ≠ &0) ⇒ " +
			"        (∃S₀:real. ∀S:real. " +
			"            S₀ ≤ S ⇒ " +
			"            (∃ε₀:real. " +
			"                &0 < ε₀ ∧ " +
			"                (∀ε:real. " +
			"                    &0 < ε ∧ ε < ε₀ ⇒ " +
			"                    {b:num | " +
			"                        ∀σ u:(complex → complex). ∀X:cone_context((num → num) → complex). " +
			"                            σ ∈ nf_embeddings(F(b)) ∧ " +
			"                            u ∈ nf_embeddings(K) ∧ " +
			"                            (∀a:complex. a ∈ K.carrier ⇒ σ(a) = u(a)) ∧ " +
			"                            gauss_context(F(b), «dimension»(b), X) = «context»(b, S) ∧ " +
			"                            (∀y:(num → num). " +
			"                                y ∈ cone_assignments(X) ⇒ " +
			"                                site_tensor_on(polynomial_algebra_ring(nf_integers(F(b)), " +
			"                                        {i:num | i < «dimension»(b)}), " +
			"                                    {i:num | i < X.legs}, " +
			"                                    X.body(y))) ⇒ " +
			"                            empirical_norm_bound(F(b), " +
			"                                «dimension»(b), " +
			"                                X, " +
			"                                σ, " +
			"                                window_sensor_weight(b ^ 2, " +
			"                                    «outer»(u), " +
			"                                    «seed»(u), " +
			"                                    «lid»(u), " +
			"                                    λj:num. λi:num. " +
			"                                        COND(j ∈ M, " +
			"                                            -(&b * penalty_profile(«mass»(j), &0, &i / &b)), " +
			"                                            &0)), " +
			"                                «norm»(b, X)) ∧ " +
			"                            κ / &b * «norm»(b, X) + " +
			"                            («value»(b, " +
			"                                    S, " +
			"                                    window_sensor_weight(b ^ 2, " +
			"                                        λj:num. " +
			"                                            (S ^ 2 * fst(T.band(j)) + κ * «outer»(u, j)) / &b, " +
			"                                        λj:num. (S * snd(T.band(j)) + κ * «seed»(u, j)) / &b, " +
			"                                        λj:num. (COND(j ∈ M, &0, δ) + κ * «lid»(u, j)) / &b, " +
			"                                        «penalty»(b, ε))) - " +
			"                                «value»(b, S, «initial»(b, S, δ, ε))) + " +
			"                            κ / " +
			"                            ε * " +
			"                            («value»(b, " +
			"                                    S, " +
			"                                    window_sensor_weight(b ^ 2, " +
			"                                        λj:num. S ^ 2 * fst(T.band(j)) / &b, " +
			"                                        λj:num. S * snd(T.band(j)) / &b, " +
			"                                        λj:num. COND(j ∈ M, &0, δ) / &b, " +
			"                                        λj:num. λi:num. &0)) - " +
			"                                «value»(b, S, «initial»(b, S, δ, ε))) ≤ " +
			"                            C(window_test_raise(T, λj:num. COND(j ∈ M, &0, κ * W(u, j)))) - " +
			"                            C(T) + " +
			"                            κ * window_archimedean_fee(K, T, M, u) + " +
			"                            (Σ_{j<T.windows} COND(j ∈ M, &0, κ * sector_width(T.window_type(j), {depth_site(&1)}) * (&1 / fst(T.band(j)) - &1 / snd(T.band(j))) * log(|u(D(j))|))) + " +
			"                            η} ∈ " +
			"                    V))))",
		Abbrev: Abbrev{
			{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
			{Name: "dimension", Text: "λb:num. T.windows * (b ^ 2 + 3)"},
			{Name: "mass", Text: "λj:num. sector_width(T.window_type(j), {depth_site(&1)}) / fst(T.band(j))"},
			{Name: "rms", Text: "λu:(complex → complex). λj:num. " +
				"    real_sqrt(&1 + " +
				"        real_sum(«assignments», λy:(num → num). |u(window_test_input(T, j, y))| ^ 2) / " +
				"        &card(«assignments»))"},
			{Name: "outer", Text: "λu:(complex → complex). λj:num. " +
				"    COND(j ∈ M, " +
				"        &1 / &2 - log(real_sqrt(&2) * «rms»(u, j)), " +
				"        -(W(u, j) + log(|u(D(j))|)) - log(&5))"},
			{Name: "seed", Text: "λu:(complex → complex). λj:num. " +
				"    COND(j ∈ M, log(«rms»(u, j)), W(u, j) + log(|u(D(j))|))"},
			{Name: "lid", Text: "λu:(complex → complex). λj:num. COND(j ∈ M, &0, W(u, j))"},
			{Name: "penalty", Text: "λb:num. λε:real. λj:num. λi:num. " +
				"    COND(j ∈ M, ε * penalty_profile(«mass»(j), &0, &i / &b), &0)"},
			{Name: "initial", Text: "λb:num. λS δ ε:real. " +
				"    window_sensor_weight(b ^ 2, " +
				"        λj:num. S ^ 2 * fst(T.band(j)) / &b, " +
				"        λj:num. S * snd(T.band(j)) / &b, " +
				"        λj:num. COND(j ∈ M, &0, δ) / &b, " +
				"        «penalty»(b, ε))"},
			{Name: "context", Text: "λb:num. λS:real. " +
				"    window_test_context(F(b), T, M, D, cut, h, k, S, S ^ 2, Q(b), w(b), b ^ 2, T.windows)"},
			{Name: "value", Text: "λb:num. λS:real. λv:(num → real). " +
				"    cone_value(multivariate_rational_field(F(b), «dimension»(b)), " +
				"        gauss_extension(F(b), «dimension»(b), H, v), " +
				"        «context»(b, S))"},
			{Name: "norm", Text: "λb:num. λX:cone_context((num → num) → complex). " +
				"    log(&card(cone_assignments(X))) / &2 + " +
				"    &T.windows * log(&b) + " +
				"    (Σ_{j<T.windows} COND(j ∈ M, &b * «mass»(j) / &2 * (&1 + &3 / &card(Q(b))), &0))"},
		},
	},
		"The norm: the term of an assignment is the juxtaposition of unit taps and of the legs of the "+
			"sensors, so the steps WindowMarkerSensorCost and WindowRecalibrationSensorCost, one sensor at "+
			"a time from the body, give the bound; the inputs read the variables of the body alone, whose "+
			"law is that of the test, so the root mean squares and the bounds are those of the test, and κ "+
			"/ b times the bound tends to κ times half the sum of the masses m of the markers. The second "+
			"shift restores the unpenalized values at the initial weights, so its change is the loss ℓ of "+
			"the penalties; removing them one marker at a time, the others held, bounds ℓ by ε · Σ m · (1 "+
			"+ 1/S)², so κ / ε · ℓ tends to at most κ · Σ m and ℓ to zero, and the first change is at most "+
			"the change of the unpenalized values plus ℓ. WindowSensorGeometricLimit at the initial "+
			"weights, s = δ, and at the shifted ones, α = κ times the log radius of the outer multiplier, "+
			"β = κ times that of the seed, s = δ + κ · W, gives in the order b, ε, S the difference of the "+
			"costs of the two raised tests plus the corrections, and δ ↓ 0 leaves C(raise) − C(T): the "+
			"corrections are κ · ω · (log 5 / l + (1/l − 1/u) · log|u(D)|) for a recalibrated window and, "+
			"with the norm and penalty shares, κ times the marker fee."),
})}

var WindowProductFormula = windowProductFormulaThm{family.Add(registry.ProofEntry{
	Name: "WindowProductFormula",
	Key:  "prop_645b40a9c2586911",
	Reading: "Under a homogeneous geometric price of the adelic comparison, the tests over " +
		"a number field with sector ends in a countable set have a zero-scale cost: one " +
		"function of the test, homogeneous of degree one, that a single system of scale zero " +
		"realizes at each prime of the field, and that the adjusted geometric values of the " +
		"contexts of the integral tests read by lids approach. Then, for every positive scale, " +
		"there are populations of systems of that scale at the primes, each system inducing its " +
		"prime, with means, that form a comparison system for it. The cost is chosen before the " +
		"scale, and the populations and means before the test, the modes and the set of primes.",
	Deps: []registry.EntryLike{
		WindowSensorGeometricLimit,
		WindowTestArchimedeanCost,
		WindowMarkerSensorCost,
		WindowRecalibrationSensorCost,
		WindowMarkerPenaltyRemoval,
		window_penalty.EmpiricalHeightBound,
		window_sensor.LidRectangleFormula,
		price_average.TensorPriceLaw,
		price_average.PriceLawFibreWeights,
		price_average.PriceSystemDomination,
		price_average.UltrafilterSequenceMean,
		gauss_extension.GaussConeDomination,
		gauss_extension.GaussConeIntegrable,
		gauss_extension.GaussConeHeightInequality,
		cone_translation.ConeValueConvex,
		probe_limit.ProbeLimitAcrossExists,
		probe_limit.UltraClassBounded,
		term_circuit.ProbeListDecoupling,
		tensor_window.RescaledSystemOn,
		tensor_window.LocalSystemPlace,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowReadingBound,
		relative_primes.ProductFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"tensor_price_homogeneous(H)",
			"nf_host(K)",
			"countable(Θ)",
			"ultra_on(V)",
			"∀n:num. {b:num | n ≤ b} ∈ V",
		},
		Conclusion: "∃C:(window_test → real). " +
			"    window_zero_cost(H, K, Θ, V, C) ∧ " +
			"    (∀κ:real. " +
			"        &0 < κ ⇒ " +
			"        ∃Ω:(set(complex) → set(num → window_system(num))). " +
			"        ∃E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"            window_comparison(H, K, Θ, V, C, κ, Ω, E))",
	},
		"Splice the masks into the body and read each window by a sensor with a lid: the context of "+
			"the whole test. Define the cost on the integral tests read by lids as the limit of the cone "+
			"value at the Gauss extension of the price less the nominal deduction, b first and the depth "+
			"after, and on every test through clearing its denominators and approximating its tops by "+
			"steps on subrectangles. At the index b take the first b sequences of such contexts with a "+
			"finite net of their placements and weights, and a rational slope below 1/b² so small that, "+
			"under the law of that slope conditioned on the prime, the losses from the geometric cone "+
			"values sum to less than 1/b in expectation: one price system with total loss at most 1/b "+
			"gives the inner system of scale zero, which realizes the cost by the formula for a lid; the "+
			"cost is homogeneous because the price is. At the scale κ take the law of slope κ/b "+
			"conditioned on the prime, with the Markov truncations 1 − 2^(−j) on the first tap contexts, "+
			"the sequences of choices for population and the mean of UltrafilterSequenceMean; every "+
			"choice induces the prime, so every system of a population induces it, its place above the "+
			"prime being free to change with the index as the law draws it. An integral context has "+
			"local cone value at most the geometric one at every price system, which gives domination, "+
			"and the tap contexts give equality. A value is convex in the positions and tops and at most "+
			"the cost plus a constant, so its increment along a direction is at most the cost of the "+
			"direction, which is recession. For the comparison apply the empirical height bound at the "+
			"slope κ/b to the penalized context of the whole test, the recalibrated inputs cleared by "+
			"integers whose only finite primes are in the given set, and bound its right side at each "+
			"embedding by WindowTestArchimedeanCost; its finite side, the penalties removed, is the "+
			"weighted loss up to the penalty loss, which tends to zero, and the terms in the "+
			"denominators at the given primes and at the embeddings sum to zero by the product formula."),
})}

var WindowZeroCostComparison = windowZeroCostComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowZeroCostComparison",
	Key:  "prop_231640e13577f315",
	Reading: "A zero-scale cost is unique on the tests it serves: two functions that are " +
		"zero-scale costs under one price, over one number field, for one set of slopes and along one " +
		"ultrafilter agree on every admissible test. And a zero-scale cost has, at every positive " +
		"scale, a comparison system for the tests whose sector ends lie in any countable part of that " +
		"set of slopes. A test has finitely many sector ends, so a consumer loses nothing.",
	Deps: []registry.EntryLike{
		WindowProductFormula,
		WindowZeroCostDef,
		WindowComparisonDef,
		WindowLidReadsDef,
		WindowTestScaleOn,
		momentum_profile.WindowScalarPull,
		tensor_window.WindowReadingBound,
		momentum_profile.WindowProbeOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ Θ₀:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"Θ₀ ⊆ Θ",
			"countable(Θ₀)",
		},
		Conclusion: "(∀C₁:(window_test → real). ∀T:window_test. " +
			"    window_zero_cost(H, K, Θ, V, C₁) ∧ window_test_on(K, Θ, T) ⇒ C₁(T) = C(T)) ∧ " +
			"(∀κ:real. " +
			"    &0 < κ ⇒ " +
			"    ∃Ω:(set(complex) → set(num → window_system(num))). " +
			"    ∃E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"        window_comparison(H, K, Θ₀, V, C, κ, Ω, E))",
	},
		"Uniqueness: let Z and Z₁ be systems of scale zero that realize C and C₁ at one prime. In "+
			"either a denominator has rescaled valuation zero, so a test has the value of its cleared "+
			"form, an integral admissible test; and a value is continuous in the mean of the tops, so it "+
			"is the limit of the values of the tests whose windows have steps on subrectangles for tops. A "+
			"step on a subrectangle is a window read by a lid of at most three pieces, the cut points "+
			"free, and a window with a step top is the joint reading of such windows on its input; these "+
			"tests are admissible and integral, and the geometric clause gives them one cost under C and "+
			"C₁. Existence: the bundle holds for every part of Θ, and the bundle the product formula gives "+
			"for Θ₀ has a cost equal to C on the tests over Θ₀ by uniqueness; a comparison system reads "+
			"its cost on those tests and on their raised and moved forms alone, which are tests over Θ₀."),
})}

var WindowTestDomination = windowTestDominationThm{family.Add(registry.ProofEntry{
	Name: "WindowTestDomination",
	Key:  "prop_8afae73c63478c08",
	Reading: "In a comparison system an integral test has, in every system of the " +
		"population of a prime, a value at most its zero-scale cost, and so has its mean " +
		"value at the prime. The inequality holds in each system, not only on average.",
	Deps: []registry.EntryLike{
		WindowComparisonDef,
		BoundedMeanDef,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀p:num. " +
			"∀P:set(complex). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
			"window_test_on(K, Θ, T)",
			"window_test_integral(K, T)",
		},
		Conclusion: "(∀Z:(num → window_system(num)). Z ∈ Ω(P) ⇒ window_test_value(V, Z, T) ≤ C(T)) ∧ " +
			"E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T)) ≤ C(T)",
	},
		"The first part is a clause of the comparison system. The value is bounded on the "+
			"population, so the cost less the value is a bounded function that is at least zero "+
			"there, and the mean, linear and one at the constant one, is at least zero at it."),
})}

var WindowTapEquality = windowTapEqualityThm{family.Add(registry.ProofEntry{
	Name: "WindowTapEquality",
	Key:  "prop_398cfe8e7680c423",
	Reading: "In a comparison system a test without windows, a body of taps " +
		"with masks, has in every system of the population of a prime the value " +
		"that is its zero-scale cost, and its mean value at the prime is that cost.",
	Deps: []registry.EntryLike{
		WindowComparisonDef,
		BoundedMeanDef,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀p:num. " +
			"∀P:set(complex). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
			"window_test_on(K, Θ, T)",
			"T.windows = 0",
		},
		Conclusion: "(∀Z:(num → window_system(num)). Z ∈ Ω(P) ⇒ window_test_value(V, Z, T) = C(T)) ∧ " +
			"E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T)) = C(T)",
	},
		"The first part is a clause of the comparison system. The value less the cost "+
			"and the cost less the value are bounded and at least zero on the population, "+
			"so the mean is at least zero at both, and it is one at the constant one."),
})}

var WindowMarkerCost = windowMarkerCostThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkerCost",
	Key:  "prop_6a8a78a4cb6d9188",
	Reading: "The archimedean cost of windows read as markers. For a marker test, an integral " +
		"test with constant window tops whose windows are read across the whole sectors of their " +
		"types, and any finite set of primes of the field, the weighted sum over the primes of " +
		"the zero-scale cost less the mean value is at most the scale times the average over the " +
		"embeddings of the sum of the marker fees of the windows. The tops do not enter the " +
		"bound, and the logarithm of the root mean square of an input has the coefficient of its " +
		"fee exactly. The set of primes may be empty, and the claim is then that the scale times " +
		"the mean fee is not negative. The hypothesis nf_host(K) is what puts an integer of the " +
		"field in the valuation ring of every prime, so that no prime has to belong to the set.",
	Deps: []registry.EntryLike{
		WindowComparisonDef,
		WindowMarkerTestOnDef,
		WindowArchimedeanFeeDef,
		WindowModesOnDef,
		WindowTestIntegralDef,
		WindowTestRaiseDef,
		WindowTestMoveDef,
		WindowTestData.Ext,
		relative_primes.LocalizationSubring,
		number_field_places.EmbeddingCount,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀T:window_test. " +
			"∀Q:set(set(complex)).",
		Hypotheses: []string{
			"nf_host(K)",
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"window_marker_test_on(K, Θ, T)",
			"finite(Q)",
			"∀P:set(complex). P ∈ Q ⇒ nf_prime(K, P)",
		},
		Conclusion: "real_sum(Q, " +
			"    λP:set(complex). " +
			"        nf_weight(K, P) * " +
			"        (C(T) - E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T)))) ≤ " +
			"κ * " +
			"real_sum(nf_embeddings(K), " +
			"    λu:(complex → complex). Σ_{j<T.windows} window_marker_fee(K, T, j, u)) / " +
			"&nf_degree(K)",
	},
		"Unfold the marker test and take every window for a marker in the comparison clause, with all "+
			"bounds zero: the modes are admissible, the windows being whole-sector and integral. An "+
			"integer of the field lies in the valuation ring of every prime, so no prime need belong to "+
			"the set; no top is raised, so the test with raised tops is the test and the two costs cancel; "+
			"and the fee at an embedding is the sum of the marker fees. The fee is what the two shifts at "+
			"an embedding leave: with m the angular mass over the lower end l, u the upper end and Y² one "+
			"plus the mean square, the log radius log Y for the multiplier of the noise and the norm √2·Y "+
			"give m(log(√2·Y) − 1/2) − (ω/u)·log Y from the sensor weights, m/2 from the mean of the "+
			"squared entry, and at most m·(1 + 1/S)², tending to m, from cancelling the penalty."),
})}

var SensorBoundAttained = sensorBoundAttainedThm{family.Add(registry.ProofEntry{
	Name: "SensorBoundAttained",
	Key:  "prop_4b82ff94e4646690",
	Reading: "In a rescaled limit system let the input of a sensor be a fresh variable " +
		"over the residue labels of the field of q elements with only its tap at the floor " +
		"a, lifted by the lifts of the rings, and let the upper end of the band of the " +
		"tent be at most q times its lower end. Then the change in cone value due to the " +
		"sensor is, along the iterated ultrafilter, the bound for a sensor at full capacity.",
	Deps: []registry.EntryLike{
		window_sensor.SensorConeChange,
		window_supply.ResidueLabelCapacity,
		tensor_window.WindowResidueRing,
		momentum_profile.WindowProbeOn,
		probe_lattice.ProbeCapacityFresh,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀P:set(num). " +
			"∀m:(num → num → num). " +
			"∀Q:(num → set(num)). " +
			"∀γ:(num → num → num → num). " +
			"∀w:(num → num → complex). " +
			"∀I:prod(real, real). " +
			"∀T A B a:real. " +
			"∀u d:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀q:num. " +
			"∀L:(num → set(complex)).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"fst(I) < snd(I)",
			"&0 < A",
			"&0 < B",
			"-T < a",
			"a < T",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"rescaled_multiplier(rescaled_system(V, Z), d, B)",
			"window_reduces(rescaled_system(V, Z), d)",
			"{z:prod(num, D) | " +
				"    residue_labels(p, window_place(p, rescaled_system(V, Z).point(z)), q, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
			"B / (T + a) ≤ &q * (A / (T - a))",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            sensor_context(«field»(z), " +
			"                «labels»(z), " +
			"                I, " +
			"                T, " +
			"                Q(fst(z)), " +
			"                λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                u(z), " +
			"                d(z), " +
			"                λy:(num → num). rescaled_system(V, Z).lift(z, y(0)), " +
			"                λy:(num → num). «field»(z).one, " +
			"                fst(z) ^ 2)) - " +
			"        cone_value(«field»(z), «price»(z), «labels»(z)), " +
			"    λz:prod(num, D). sensor_bound(I, T, A, B, a, fst(z), card(Q(fst(z)))))",
		Abbrev: Abbrev{
			{Name: "labels", Text: "λz:prod(num, D). " +
				"    cone_label(window_field(rescaled_system(V, Z), z), " +
				"        window_letters(rescaled_system(V, Z), z, L(fst(z))), " +
				"        I, " +
				"        1, " +
				"        λj:num. depth_site(a))"},
		},
	},
		"The lift of the letter is an input of the sensor at the floor a whose residue is the "+
			"letter, and one is a unit, so the change is the baseline plus the increment of the tent "+
			"on the variable. The tent equals its floor outside the radii from A / (T − a) to B / (T + "+
			"a), which lie in one period of the dilation by q; on a fresh variable over all the "+
			"residue labels with only its floor tap a window equal to its floor off one period attains "+
			"its capacity, the integral of the tent less the floor against the measure of windows."),
})}

var WindowLinearCapacityAttained = windowLinearCapacityAttainedThm{family.Add(registry.ProofEntry{
	Name: "WindowLinearCapacityAttained",
	Key:  "prop_87bfffef8c984361",
	Reading: "The bound for the joint increment of windows on linear forms is attained on fresh " +
		"variables: when the n values are independent fresh variables of the sector with only their " +
		"taps at the heights h(j), the variable j ranging over the residue labels of a field of " +
		"q(j) elements with v ≤ q(j) · l, the joint increment is, along the iterated ultrafilter, " +
		"the integral over the band of the determinant maximum less the sum of the heights.",
	Deps: []registry.EntryLike{
		window_sensor.WindowLinearCapacity,
		window_supply.ResidueLabelCapacity,
		momentum_profile.WindowScalarPull,
		momentum_profile.WindowFloorRule,
		tensor_window.WindowResidueRing,
		momentum_profile.WindowProbeOn,
		probe_lattice.ProbeCapacityFresh,
		probe_lattice.ProbeDecoupling,
		cone_product.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀a l v:real. " +
			"∀n m:num. " +
			"∀h:(num → real). " +
			"∀c:(num → num → prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀f:(num → (num → real) → real). " +
			"∀κ:((num → num) → real). " +
			"∀F:set(num → num). " +
			"∀q:(num → num). " +
			"∀L:(num → num → set(complex)).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"0 < n",
			"&0 < l",
			"l < v",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    a ≤ h(j) ∧ " +
				"    v ≤ &q(j) * l ∧ " +
				"    {z:prod(num, D) | " +
				"        residue_labels(p, " +
				"            window_place(p, rescaled_system(V, Z).point(z)), " +
				"            q(j), " +
				"            L(j, fst(z)))} ∈ " +
				"    rescaled_system(V, Z).filter",
			"∀i j:num. " +
				"    i < m ∧ j < n ⇒ " +
				"    {z:prod(num, D) | c(i, j, z) ∈ window_field(rescaled_system(V, Z), z).carrier} ∈ " +
				"    rescaled_system(V, Z).filter ∧ " +
				"    window_reduces(rescaled_system(V, Z), c(i, j))",
			"∀i:num. " +
				"    i < m ⇒ " +
				"    momentum_window(I, a, f(i)) ∧ " +
				"    (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ v ≤ ξ(1)) ⇒ f(i, ξ) = a)",
			"F ⊆ determinant_rows(n, m + n)",
			"∀σ:(num → num). " +
				"    σ ∈ determinant_rows(n, m + n) ⇒ " +
				"    (σ ∈ F ⇒ rescaled_scalar(V, Z, «det»(σ), κ(σ))) ∧ " +
				"    (σ ∉ F ⇒ rescaled_scalar_infinite(V, Z, «det»(σ)))",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        probe_list_cost(«field»(z), " +
			"            «price»(z), " +
			"            «labels»(z), " +
			"            λi:num. window_probe(Z, I, a, f(i), z), " +
			"            λi:num. " +
			"                window_linear_form(rescaled_system(V, Z), " +
			"                    n, " +
			"                    c(i), " +
			"                    λj:num. λz:prod(num, D). λy:(num → num). y(j), " +
			"                    z), " +
			"            m), " +
			"    λz:prod(num, D). " +
			"        window_integral(I, " +
			"            λξ:(num → real). " +
			"                COND(l ≤ ξ(1) ∧ ξ(1) < v, " +
			"                    determinant_maximum(n, «heights», κ, F, ξ) - (Σ_{j<n} h(j)), " +
			"                    &0)))",
		Abbrev: Abbrev{
			{Name: "det", Text: "λσ:(num → num). λz:prod(num, D). " +
				"    determinant(field_ring(window_field(rescaled_system(V, Z), z)), " +
				"        n, " +
				"        λi:num. λj:num. " +
				"            linear_reading_matrix(window_field(rescaled_system(V, Z), z), " +
				"                m, " +
				"                λr:num. λs:num. c(r, s, z), " +
				"                σ(i), " +
				"                j))"},
			{Name: "heights", Text: "λi:num. λξ:(num → real). COND(i < m, f(i, ξ), h(i - m))"},
			{Name: "labels", Text: "λz:prod(num, D). " +
				"    cone_label_product(window_field(rescaled_system(V, Z), z), " +
				"        λj:num. window_letters(rescaled_system(V, Z), z, L(j, fst(z))), " +
				"        I, " +
				"        h, " +
				"        n)"},
		},
	},
		"The upper bound is the general one. For the reverse inequality complete the list in two "+
			"orders with the coordinate windows raised to a common height M on the band that "+
			"dominates every window, so that the coordinate rows give the maximum n · M. Raised "+
			"first, each coordinate window costs its whole capacity above its tap, the band lying in "+
			"one period of the dilation by q(j) and the variables being independent, and the forms "+
			"are then supplied by the pull by scalars and addition, the coefficients being integral. "+
			"Raised last, one row at a time after the forms, they cost at most the integral of n · M "+
			"less the determinant maximum; comparing the two totals gives the bound from below."),
})}

var WindowTestMoveOn = windowTestMoveOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMoveOn",
	Key:  "prop_e748e42354e14c1e",
	Reading: "The positions and tops at which one table of variables, legs, masks and windows is a " +
		"test over a number field form a real vector space: if the table moved to two vectors is a test, " +
		"it is a test at every real combination of them, formed coordinate by coordinate. The clauses on " +
		"the alphabets, sectors, groups, types, bands and numerators do not read the positions or the " +
		"tops, and the others are linear in them. A factor may be zero or negative, so a table that is a " +
		"test at one vector is one at the zero vector. The vectors at which the table is a marker test " +
		"form a real vector space too: integrality and the whole sectors do not read the vector, and a " +
		"combination of tops constant on a rectangle is constant on it. The assignments of the body, the " +
		"types of the tapped values and the arguments of the readings read the arity, the alphabets and " +
		"the sectors alone, so a move changes none of them. The table itself is asked nothing at its own " +
		"positions and tops, which a move replaces, and the second half asks the marker property at both " +
		"vectors, a combination of tops being constant on a rectangle when both are. No clause asks a " +
		"top to stand at or above the floor of its reading, and none reads the top of a mask.",
	Deps: []registry.EntryLike{
		WindowTestOnDef,
		WindowMarkerTestOnDef,
		WindowTestIntegralDef,
		WindowTestInputDef,
		WindowTestMoveDef,
		WindowTestBodyDef,
		WindowTestRectangleDef,
		measurable_function.RealMeasurableAdd,
		measurable_function.RealMeasurableScale,
		borel_space.BorelSigmaAlgebra,
		euclidean_topology.EuclideanSpace,
		euclidean.VecPlaneDef,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀z₁ z₂:(num → num → real). " +
			"∀g₁ g₂:(num → real). " +
			"∀h₁ h₂:(num → (num → real) → real). " +
			"∀r₁ r₂:real.",
		Hypotheses: []string{
			"window_test_on(K, Θ, window_test_move(T, z₁, g₁, h₁))",
			"window_test_on(K, Θ, window_test_move(T, z₂, g₂, h₂))",
		},
		Conclusion: "window_test_on(K, Θ, «combination») ∧ " +
			"(window_marker_test_on(K, Θ, window_test_move(T, z₁, g₁, h₁)) ∧ " +
			"    window_marker_test_on(K, Θ, window_test_move(T, z₂, g₂, h₂)) ⇒ " +
			"    window_marker_test_on(K, Θ, «combination»))",
		Abbrev: Abbrev{
			{Name: "combination", Text: "window_test_move(T, " +
				"    λj:num. λk:num. r₁ * z₁(j, k) + r₂ * z₂(j, k), " +
				"    λj:num. r₁ * g₁(j) + r₂ * g₂(j), " +
				"    λj:num. λξ:(num → real). r₁ * h₁(j, ξ) + r₂ * h₂(j, ξ))"},
		},
	},
		"A moved table keeps the variables, their alphabets and sectors, the tapped values and the "+
			"readings with their sectors and bands, so the assignments of its body, the types of the values "+
			"and the rectangles of the windows are those of the table: the clauses that read only these hold "+
			"at the combination as they hold at the first vector. A combination of points of the plane is in "+
			"the plane and a combination of zeros is zero, which keeps the legs in the plane and the floors "+
			"of the readings on the axis. The function that is a top on its rectangle and zero elsewhere is, "+
			"for the combined top, the combination of the two such functions, so it is measurable, the Borel "+
			"sets of the plane being a sigma-algebra on its points, and the combined top is bounded on the "+
			"rectangle. For the marker tests: the inputs of the windows read the tapped values, the "+
			"numerators and the denominators, and the sectors of the windows are those of the table, so "+
			"integrality and the whole sectors pass from the first vector to the combination; and where the "+
			"two tops are the constants c₁ and c₂ on a rectangle the combined top is r₁ · c₁ + r₂ · c₂ there."),
})}

var WindowMoveSubadditive = windowMoveSubadditiveThm{family.Add(registry.ProofEntry{
	Name: "WindowMoveSubadditive",
	Key:  "prop_4a8038de06a9f18e",
	Reading: "Along the positions and tops of one table the zero-scale cost is subadditive: at " +
		"the coordinatewise sum of two vectors it is at most the sum of its values at the two. At " +
		"each of the two vectors the table is a marker test: integral, with every window read across " +
		"the whole sector of its type at a top constant on its rectangle; at the sum it is then such " +
		"a test too. The comparison system, at any scale, only supplies a bounded loss at one prime. " +
		"With the homogeneity a zero-scale cost has by definition, the cost is a sublinear function " +
		"of the vector. The table itself, at its own positions and tops, is asked nothing. The " +
		"bounded loss is the scale times the mean fee over the weight of the prime, from the marker " +
		"cost at that one prime with every window read as a marker: it is there that integrality, " +
		"the whole sectors and the constant tops are read, and the bound does not depend on the " +
		"vector. Integrality and the whole sectors are properties of the table, which every move " +
		"keeps: what the two hypotheses ask of the vectors is admissibility and tops constant on the " +
		"rectangles. The loss is bounded on both sides, as the abstract subadditivity asks: it is at " +
		"least zero, a marker test being integral and an integral test having values at most its cost.",
	Deps: []registry.EntryLike{
		sublinear_function.MoveBoundSubadditive,
		WindowTestMoveOn,
		WindowTestScaleOn,
		WindowTestDomination,
		WindowMarkerCost,
		WindowZeroCostDef,
		WindowComparisonDef,
		WindowMarkerTestOnDef,
		WindowTestScaleDef,
		WindowTestMoveDef,
		WindowTestIntegralDef,
		WindowMarkerFeeDef,
		BoundedMeanDef,
		WindowTestData.Ext,
		number_field_places.PrimesAboveNonempty,
		number_field_places.FinitePlaceData,
		number_field_places.DegreePositive,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀T:window_test. " +
			"∀z₁ z₂:(num → num → real). " +
			"∀g₁ g₂:(num → real). " +
			"∀h₁ h₂:(num → (num → real) → real).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"window_marker_test_on(K, Θ, window_test_move(T, z₁, g₁, h₁))",
			"window_marker_test_on(K, Θ, window_test_move(T, z₂, g₂, h₂))",
		},
		Conclusion: "C(window_test_move(T, " +
			"        λj:num. λk:num. z₁(j, k) + z₂(j, k), " +
			"        λj:num. g₁(j) + g₂(j), " +
			"        λj:num. λξ:(num → real). h₁(j, ξ) + h₂(j, ξ))) ≤ " +
			"C(window_test_move(T, z₁, g₁, h₁)) + C(window_test_move(T, z₂, g₂, h₂))",
	},
		"The vectors at which the table is a marker test are closed under sums and real multiples "+
			"(WindowTestMoveOn). Take a prime P of the field above 2 and let V(a) be the mean at P of the "+
			"values of the table at the vector a. Domination gives V(a) ≤ C at a; the recession clause in "+
			"each system of the population, averaged by the mean, gives V(a + b) ≤ V(a) + C at b; and the "+
			"marker cost at the set {P} bounds C at a less V(a) by the scale times the mean fee over the "+
			"weight of P, which is positive: a number that reads the sectors, bands and inputs of the "+
			"table and neither positions nor tops. The dilation by t > 0 of the table at a is the table "+
			"at t · a, so the homogeneity clause of the zero-scale cost makes C positively homogeneous "+
			"along the vectors, and MoveBoundSubadditive on this vector space gives the claim."),
})}

var WindowPlaceHeights = windowPlaceHeightsThm{family.Add(registry.ProofEntry{
	Name: "WindowPlaceHeights",
	Key:  "prop_51e5cd52b7a810db",
	Reading: "In a comparison system each prime of a finite set may be read at positions and tops " +
		"of its own on one table: the zero-scale cost at the sum of the vectors weighted by the local " +
		"weights of the primes, less the weighted sum of the mean values, each at its own prime and " +
		"vector, is at most the scale times the mean over the embeddings of the marker fees of the " +
		"table. The fee is paid once, and the same bound holds for the increment of the cost from any " +
		"further vector to that vector plus the weighted sum. The table is a marker test at its own " +
		"positions and tops and at every vector named: integral, with whole-sector windows and window " +
		"tops constant on their rectangles. The sums are formed coordinate by coordinate, the weights " +
		"need not total one, and with no prime the first part says that the cost at the zero vector, " +
		"which is zero, is at most the fee. A prime of the set has a population and a mean because it " +
		"lies above a rational prime, which nf_prime gives in the host field of the zero-scale cost. " +
		"The hypothesis on the table at its own positions and tops serves to put the zero vector in the " +
		"space, which is needed when the set is empty. With a prime in the set it is redundant, the " +
		"zero vector being zero times the vector of that prime: a table whose own tops are not constant " +
		"is read through its move to the zero vector, which has the same moves and the same fees.",
	Deps: []registry.EntryLike{
		sublinear_function.SublinearPlaceInequality,
		WindowMoveSubadditive,
		WindowTestMoveOn,
		WindowTestScaleOn,
		WindowMarkerCost,
		WindowZeroCostDef,
		WindowComparisonDef,
		WindowMarkerTestOnDef,
		BoundedMeanDef,
		WindowTestMoveDef,
		WindowTestScaleDef,
		WindowTestIntegralDef,
		WindowMarkerFeeDef,
		WindowTestData.Ext,
		function_module.ModuleSumApply,
		number_field_places.FinitePlaceData,
		number_field_places.DegreePositive,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀T:window_test. " +
			"∀Q:set(set(complex)). " +
			"∀z:(set(complex) → num → num → real). " +
			"∀g:(set(complex) → num → real). " +
			"∀h:(set(complex) → num → (num → real) → real).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"window_marker_test_on(K, Θ, T)",
			"finite(Q)",
			"∀P:set(complex). P ∈ Q ⇒ nf_prime(K, P)",
			"∀P:set(complex). P ∈ Q ⇒ window_marker_test_on(K, Θ, window_test_move(T, z(P), g(P), h(P)))",
		},
		Conclusion: "C(window_test_move(T, «positions», «mask tops», «window tops»)) - «values» ≤ " +
			"«fee» ∧ " +
			"(∀z₀:(num → num → real). ∀g₀:(num → real). ∀h₀:(num → (num → real) → real). " +
			"    window_marker_test_on(K, Θ, window_test_move(T, z₀, g₀, h₀)) ⇒ " +
			"    C(window_test_move(T, " +
			"            λj:num. λk:num. z₀(j, k) + «positions»(j, k), " +
			"            λj:num. g₀(j) + «mask tops»(j), " +
			"            λj:num. λξ:(num → real). h₀(j, ξ) + «window tops»(j, ξ))) - " +
			"    C(window_test_move(T, z₀, g₀, h₀)) - " +
			"    «values» ≤ " +
			"    «fee»)",
		Abbrev: Abbrev{
			{Name: "positions", Text: "λj:num. λk:num. " +
				"    real_sum(Q, λP:set(complex). nf_weight(K, P) * z(P, j, k))"},
			{Name: "mask tops", Text: "λj:num. real_sum(Q, λP:set(complex). nf_weight(K, P) * g(P, j))"},
			{Name: "window tops", Text: "λj:num. λξ:(num → real). " +
				"    real_sum(Q, λP:set(complex). nf_weight(K, P) * h(P, j, ξ))"},
			{Name: "values", Text: "real_sum(Q, " +
				"    λP:set(complex). " +
				"        nf_weight(K, P) * " +
				"        E(P, " +
				"            λZ:(num → window_system(num)). " +
				"                window_test_value(V, Z, window_test_move(T, z(P), g(P), h(P)))))"},
			{Name: "fee", Text: "κ * " +
				"real_sum(nf_embeddings(K), " +
				"    λu:(complex → complex). Σ_{j<T.windows} window_marker_fee(K, T, j, u)) / " +
				"&nf_degree(K)"},
		},
	},
		"The vectors at which the table is a marker test form a real vector space under the "+
			"coordinatewise operations (WindowTestMoveOn), which holds the zero vector because the table is "+
			"a marker test at its own. On it the cost along the moves is subadditive (WindowMoveSubadditive) "+
			"and positively homogeneous, the dilation of a moved table being the table at the multiple. For "+
			"a prime P of the set, the mean at P of the values is a function of the vector whose increment "+
			"by a vector b is at most the cost at b: the recession clause in each system of the population, "+
			"averaged by the mean, the values being bounded there. At one common vector the marker cost "+
			"bounds the weighted sum over the set of the cost less these means by the scale times the mean "+
			"fee, and the fee reads the sectors, the bands and the inputs of the table, not the positions or "+
			"the tops. SublinearPlaceInequality on this space, with the local weights, which are positive, "+
			"gives both parts; a finite sum in the space is formed coordinate by coordinate."),
})}

var WindowTestEmptyWindows = windowTestEmptyWindowsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestEmptyWindows",
	Key:  "prop_b448ec4ad5bd9e04",
	Reading: "Windows whose tops do not exceed their floors can be deleted: if the windows of a " +
		"test from the index n on have denominator one and tops at most the heights of the legs they " +
		"name, the test with only its first n windows has the same zero-scale cost and, in a comparison " +
		"system, the same value in every system of every population and the same mean values. The floor " +
		"of a window is the height of the leg it names, and a top is compared with it on the rectangle " +
		"of the window only. The denominator is asked to be one because at a positive scale a " +
		"denominator divisible by the prime raises the profile of its window above the top. With the " +
		"denominator one the rescaled valuation is zero at every scale, so the profile of a deleted " +
		"window is the constant at its floor and its probe lies below the tap at the floor. Integrality " +
		"is not asked, and at n = T.windows nothing is deleted, the shorter record being the test itself.",
	Deps: []registry.EntryLike{
		WindowTestOnDef,
		WindowTestValuesDef,
		WindowTestValueDef,
		WindowTestProbeDef,
		WindowTestProfileDef,
		RescaledValuationDef,
		WindowZeroCostDef,
		WindowComparisonDef,
		BoundedMeanDef,
		momentum_profile.RescaledConstantValuation,
		momentum_profile.WindowProbeOn,
		momentum_profile.WindowFloorRule,
		cone_tap_bound.ConeReadTapFree,
		probe_lattice.ProbeExplicitTapSupplied,
		cone_probe.ProbeAttachTapSwap,
		cone_probe.ProbeAttachExtension,
		probe_limit.ProbeTapFunctionFree,
		probe_limit.ProbeLimitPointwiseSupplied,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitSupplyExtension,
		probe_limit.ProbeLimitAcrossExists,
		WindowTestMaskDef,
		number_field_places.PrimesAboveNonempty,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀T:window_test. " +
			"∀n:num.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_comparison(H, K, Θ, V, C, κ, Ω, E)",
			"window_test_on(K, Θ, T)",
			"n ≤ T.windows",
			"∀j:num. n ≤ j ∧ j < T.windows ⇒ T.denominator(j) = complex_of_real(&1)",
			"∀j:num. ∀ξ:(num → real). " +
				"    n ≤ j ∧ j < T.windows ∧ ξ ∈ window_test_rectangle(T, j) ⇒ " +
				"    T.top(j, ξ) ≤ T.site(T.window_leg(j), 1)",
		},
		Conclusion: "C(T) = C(«shorter») ∧ " +
			"(∀p:num. ∀P:set(complex). " +
			"    nat_prime(p) ∧ P ∈ nf_above(K, p) ⇒ " +
			"    (∀Z:(num → window_system(num)). " +
			"        Z ∈ Ω(P) ⇒ window_test_value(V, Z, T) = window_test_value(V, Z, «shorter»)) ∧ " +
			"    E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T)) = " +
			"    E(P, λZ:(num → window_system(num)). window_test_value(V, Z, «shorter»)))",
		Abbrev: Abbrev{
			{Name: "shorter", Text: "window_test_of(T.arity, " +
				"    T.alphabet, " +
				"    T.sector, " +
				"    T.legs, " +
				"    T.tapped, " +
				"    T.site, " +
				"    T.masks, " +
				"    T.mask_leg, " +
				"    T.mask_group, " +
				"    T.mask_type, " +
				"    T.mask_across, " +
				"    T.mask_top, " +
				"    n, " +
				"    T.window_leg, " +
				"    T.number, " +
				"    T.denominator, " +
				"    T.window_type, " +
				"    T.window_across, " +
				"    T.band, " +
				"    T.top)"},
		},
	},
		"The shorter test has the body, the masks and the first n windows of the test and is "+
			"admissible with it. At every index of a system its value is the cone value with the first "+
			"T.masks + n readings attached less their seed values, and the value of the test adds the "+
			"increments of the remaining windows, each attached after the earlier readings. The earlier "+
			"readings are probes of the limit, a mask by its definition as a probe read across the "+
			"sector of the mask, which exists (ProbeLimitAcrossExists), and a window by WindowProbeOn, "+
			"so the body with them attached is an extension of the body. For a remaining window the "+
			"rescaled valuation of the denominator is zero and the profile is the constant at the floor, "+
			"so its probe is equal, in the order of the limit, to the tap at the floor across the sector "+
			"of its type (WindowProbeOn, WindowFloorRule). What it reads is a function of the value the "+
			"body taps on the named leg at that height, a value of that type, and a function of tapped "+
			"values is read at no cost in every extension of the body (ProbeTapFunctionFree, which packs "+
			"ConeReadTapFree and ProbeExplicitTapSupplied): the tap is supplied in the limit, the window "+
			"probe with it (ProbeLimitOrderSupply), and the supply persists once the earlier readings "+
			"are attached (ProbeLimitSupplyExtension). So the increments tend to zero along the "+
			"ultrafilter of the system. The system of scale zero at a prime then gives the two costs as "+
			"limits of sequences of one class, in a system of a population the two values are such "+
			"limits, and a mean reads a bounded function through its values on the population."),
})}

var WindowTestRenumbering = windowTestRenumberingThm{family.Add(registry.ProofEntry{
	Name: "WindowTestRenumbering",
	Key:  "prop_6efc8d09889f8e28",
	Reading: "The zero-scale cost does not read the order in which a test lists its variables, its " +
		"legs, its masks and its windows. Let T be a test over a number field and U a table with as many " +
		"of each, and let four renumberings, each one-to-one from the indices of its kind onto " +
		"themselves, carry the variables of T to those of U with their alphabets and sectors, the legs " +
		"with their sites and with the values they tap, read at the corresponding assignments, the masks " +
		"with their legs, groups, types, sectors and tops, and the windows with their legs, numerators, " +
		"denominators, types, sectors and bands, and with their tops on the rectangles. Then U is a test " +
		"with the cost of T. What U holds beyond its last variable, leg, mask and window is not read. " +
		"The assignment of T that corresponds to an assignment y of U gives the variable i the letter y " +
		"gives its image; a renumbering is asked nothing outside its indices. The invariance is not " +
		"built into the cost: the body of a test is a word on its legs in the order of their indices, " +
		"and its readings are attached in sequence, the masks and then the windows. Of the two tables T " +
		"alone is asked to be a test; that U is one is the first half of the conclusion.",
	Deps: []registry.EntryLike{
		WindowZeroCostDef,
		WindowTestOnDef,
		WindowTestBodyDef,
		WindowTestRectangleDef,
		WindowTestValuesDef,
		WindowTestProbeDef,
		WindowTestMaskDef,
		WindowTestProfileDef,
		WindowTestArgumentDef,
		cone_reindex.ConeValueReindex,
		cone_restriction.ConeSwapValue,
		cone_restriction.ConeSwapAfterValue,
		probe_lattice.ProbeListCostOrder,
		tensor_window.RescaledSystemOn,
		tensor_window.WindowSystemLimit,
		momentum_profile.WindowProbeOn,
		probe_limit.ProbeLimitAcrossExists,
		number_field_places.PrimesAboveNonempty,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T U:window_test. " +
			"∀σ τ ρ ω:(num → num).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, T)",
			"U.arity = T.arity",
			"U.legs = T.legs",
			"U.masks = T.masks",
			"U.windows = T.windows",
			"injective_on({i:num | i < T.arity}, σ)",
			"image(σ, {i:num | i < T.arity}) = {i:num | i < T.arity}",
			"injective_on({j:num | j < T.legs}, τ)",
			"image(τ, {j:num | j < T.legs}) = {j:num | j < T.legs}",
			"injective_on({j:num | j < T.masks}, ρ)",
			"image(ρ, {j:num | j < T.masks}) = {j:num | j < T.masks}",
			"injective_on({j:num | j < T.windows}, ω)",
			"image(ω, {j:num | j < T.windows}) = {j:num | j < T.windows}",
			"∀i:num. i < T.arity ⇒ U.alphabet(σ(i)) = T.alphabet(i) ∧ U.sector(σ(i)) = T.sector(i)",
			"∀j:num. j < T.legs ⇒ U.site(τ(j)) = T.site(j)",
			"∀j:num. ∀y:(num → num). " +
				"    j < T.legs ∧ y ∈ cone_assignments(window_test_body(K, U)) ⇒ " +
				"    U.tapped(τ(j), y) = T.tapped(j, λi:num. COND(i < T.arity, y(σ(i)), 0))",
			"∀j:num. " +
				"    j < T.masks ⇒ " +
				"    U.mask_leg(ρ(j)) = τ(T.mask_leg(j)) ∧ " +
				"    U.mask_group(ρ(j)) = T.mask_group(j) ∧ " +
				"    U.mask_type(ρ(j)) = T.mask_type(j) ∧ " +
				"    U.mask_across(ρ(j)) = T.mask_across(j) ∧ " +
				"    U.mask_top(ρ(j)) = T.mask_top(j)",
			"∀j:num. " +
				"    j < T.windows ⇒ " +
				"    U.window_leg(ω(j)) = τ(T.window_leg(j)) ∧ " +
				"    U.number(ω(j)) = T.number(j) ∧ " +
				"    U.denominator(ω(j)) = T.denominator(j) ∧ " +
				"    U.window_type(ω(j)) = T.window_type(j) ∧ " +
				"    U.window_across(ω(j)) = T.window_across(j) ∧ " +
				"    U.band(ω(j)) = T.band(j)",
			"∀j:num. ∀ξ:(num → real). " +
				"    j < T.windows ∧ ξ ∈ window_test_rectangle(T, j) ⇒ U.top(ω(j), ξ) = T.top(j, ξ)",
		},
		Conclusion: "window_test_on(K, Θ, U) ∧ C(U) = C(T)",
	},
		"Every clause of an admissible test is stated index by index or on the assignments, and the "+
			"assignments of U are those of T read along the renumbering of the variables; the top of a "+
			"window enters through its values on the rectangle, which is that of the window of T. So U is a "+
			"test. Take the system of scale zero at a prime that gives every admissible test its cost. It "+
			"is a window system (RescaledSystemOn), so on a large set of its indices the price is a tensor "+
			"functional of the field of scalars for its valuation (WindowSystemLimit), the two bodies are "+
			"contexts over that field and the probes of the readings are probes, that of a window by "+
			"WindowProbeOn and that of a mask as a probe read across the sector of the mask, which exists "+
			"(ProbeLimitAcrossExists). They are well formed on that large set, not at every index. At an "+
			"index of the set the value of a test is the cone value of its body with all its readings "+
			"attached, less the seed values of their probes. The probe of a reading is formed from its "+
			"group or its numerators and denominator, its sectors, its band, its floor, which is the height "+
			"of the leg it names, and its top on the rectangle, all of which correspond; so the readings of "+
			"U are those of T in another order, on the corresponding values, with the same seed values. The "+
			"joint cost of a list does not depend on its order over one fixed context (ProbeListCostOrder): "+
			"over the body of U, attach its readings in the order of T. The context so obtained is the body "+
			"of T with its readings attached, read along a change of variables that keeps every sector and "+
			"is the identity on the seeds of the readings, with the legs of the body in another order, each "+
			"at its site, before the legs of the readings, which stand in one order in both. A cone value "+
			"reads neither the numbering of the variables (ConeValueReindex) nor an exchange of two blocks "+
			"of legs, whole (ConeSwapValue) or after a block left in place (ConeSwapAfterValue), and these "+
			"exchanges give every order of the legs. The passage from U to T is made on the contexts with "+
			"all the readings attached, not on the bodies alone, the order of a list being free over one "+
			"context only. So the two tests have one value on a large set of indices, which is enough: the "+
			"filter is proper, and the two costs are the limits of the values along it."),
})}
