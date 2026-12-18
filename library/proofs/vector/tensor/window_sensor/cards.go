package window_sensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/gauss_extension"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

var SensorSeedCapacityBound = sensorSeedCapacityBoundThm{family.Add(registry.ProofEntry{
	Name: "SensorSeedCapacityBound",
	Key:  "prop_7d8d1b110bba4f51",
	Reading: "In a local limit system at a prime of a sensor alphabet take the seed " +
		"alone, a variable over the alphabet tapped at the depth −T, and send all the powers " +
		"of its numerical value to the depth T at the score s / b. The increase of the cone " +
		"value is, as a class, at most the capacity of the query between the two depths at " +
		"that score, and falls short of it by at most the bound for sending powers over the " +
		"distance 2T at the score m · s / b plus 2T times the angular mass of the sector " +
		"times the binary entropy of 1 / m, m the size of the slot of the prime.",
	Deps: []registry.EntryLike{
		momentum_profile.QueryRawPowers,
		momentum_profile.QueryCircleSum,
		momentum_profile.QueryCircleTotal,
		momentum_profile.QueryBoseLaw,
		tensor_window.WindowSystemLimit,
		tensor_window.LocalSystemPlace,
		tensor_window.TeichmullerResidueLabels,
		tensor_window.WindowQueryProbe,
		tensor_window.WindowReadingBound,
		power_query.PowerSendSupplied,
		power_query.PowerQueryCorrectionCost,
		cone_value.ConeValueConvex,
		cone_value.ConeValueProduct,
		cone_value.ConeFreshTapRaise,
		gauss_extension.GaussExtensionAdjoin,
		gauss_extension.GaussExtensionConvex,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀P:set(num). " +
			"∀b:num. " +
			"∀m:(num → num). " +
			"∀Q:set(num). " +
			"∀γ:(num → num → num). " +
			"∀w:(num → complex). " +
			"∀I:prod(real, real). " +
			"∀T s:real. " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"sensor_alphabet(P, b, m, Q, γ, w)",
			"p ∈ P",
			"fst(I) < snd(I)",
			"&0 < T",
			"&0 < s",
			"window_multiplier(S, u, s / &b)",
		},
		Conclusion: "ultra_below(S.filter, «increase», λi:D. sensor_seed_capacity(I, T, s, b)) ∧ " +
			"ultra_below(S.filter, " +
			"    λi:D. " +
			"        sensor_seed_capacity(I, T, s, b) - " +
			"        (power_send_bound(&2 * T, &m(p) * s / &b) + " +
			"            &2 * " +
			"            T * " +
			"            sector_width(I, {depth_site(&1)}) * " +
			"            (-(&1 / &m(p) * log(&1 / &m(p))) - (&1 - &1 / &m(p)) * log(&1 - &1 / &m(p)))), " +
			"    «increase»)",
		Abbrev: Abbrev{
			{Name: "increase", Text: "λi:D. " +
				"    cone_value(window_field(S, i), " +
				"        window_price(S, i), " +
				"        power_send(window_field(S, i), " +
				"            cone_label(window_field(S, i), Q, I, 1, λj:num. depth_site(-T)), " +
				"            λy:(num → num). window_constant(S, i, w(y(0))), " +
				"            u(i), " +
				"            depth_site(T))) - " +
				"    cone_value(window_field(S, i), " +
				"        window_price(S, i), " +
				"        cone_label(window_field(S, i), Q, I, 1, λj:num. depth_site(-T)))"},
		},
	},
		"The numerical value of the seed is a function of its tapped letter and reduces into the "+
			"rings, so the increase is the increment of the query on its residue in the limit of the "+
			"precision, at most the capacity. For the lower bound raise the taps of the slots of the other "+
			"primes: the increase is convex in the height and constant once their product is a known unit, "+
			"which leaves the slot of p alone. Replace its second copy of one by zero at the cost of the "+
			"entropy of the indicator, tapped over the distance 2T; the slot then holds the Teichmüller "+
			"representatives of the field of m elements, a ring of m residues at the precision t · log p. "+
			"Dilate the points and the score by τ: the deficit on the sector is at most the deficit on the "+
			"whole circle, which the sum over the circle bounds by the tails at the scores m · τ · s / b "+
			"and τ · s / b + t · log p. The increase divided by τ is nondecreasing, by convexity in a "+
			"formal multiplier of weight τ · s / b, so letting τ tend to zero removes the second tail."),
})}

var SensorSeedCapacityAttained = sensorSeedCapacityAttainedThm{family.Add(registry.ProofEntry{
	Name: "SensorSeedCapacityAttained",
	Key:  "prop_e5a7c27d222b278b",
	Reading: "In a rescaled limit system at a prime of the sensor alphabets, the " +
		"increase of the cone value on sending all the powers of the numerical value " +
		"of the seed alone, tapped at the depth −T, to the depth T with a multiplier " +
		"of rescaled valuation s is, along the iterated ultrafilter, the capacity of " +
		"the query between the two depths at that score at the rescaling index.",
	Deps: []registry.EntryLike{
		SensorSeedCapacityBound,
		probe_limit.UltraIterateClass,
		power_query.PowerSendBoundVanishes,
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
			"∀T s:real. " +
			"∀u:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"fst(I) < snd(I)",
			"&0 < T",
			"&0 < s",
			"rescaled_multiplier(rescaled_system(V, Z), u, s)",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            power_send(«field»(z), " +
			"                cone_label(«field»(z), Q(fst(z)), I, 1, λj:num. depth_site(-T)), " +
			"                λy:(num → num). window_constant(rescaled_system(V, Z), z, w(fst(z), y(0))), " +
			"                u(z), " +
			"                depth_site(T))) - " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            cone_label(«field»(z), Q(fst(z)), I, 1, λj:num. depth_site(-T))), " +
			"    λz:prod(num, D). sensor_seed_capacity(I, T, s, fst(z)))",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
		},
	},
		"For a large set of rescaling indices b the inner system is a local limit system in which the "+
			"multiplier has the valuation s / b, and the bound on the seed alphabet holds there. The slot "+
			"of p has at least b² symbols, so the score m · s / b is at least b · s and the tail of the "+
			"series there tends to zero, and so does the entropy of 1 / m. A bound of the inner classes "+
			"that holds for every tolerance on a large set of b is a bound along the iterated ultrafilter."),
})}

var SensorConeChange = sensorConeChangeThm{family.Add(registry.ProofEntry{
	Name: "SensorConeChange",
	Key:  "prop_1ac93602decb29da",
	Reading: "In a rescaled limit system at a prime of the sensor alphabets, put a sensor of " +
		"the depth T on an input x with a unit c, both inputs of the sector at a floor a strictly " +
		"between −T and T, with multipliers of the rescaled valuations A and B, the second a scalar " +
		"of the system. The change in cone value, the seed's tap included, is along the iterated " +
		"ultrafilter the baseline at the total score A + B plus the increment, in the original " +
		"contexts, of reading the tent with the floor a and the scores A and B on the residue of x.",
	Deps: []registry.EntryLike{
		SensorSeedCapacityAttained,
		momentum_profile.ProfileTheorem,
		momentum_profile.QueryRawPowers,
		tensor_window.RescaledSystemOn,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowReadingBound,
		tensor_window.WindowResidueRing,
		power_query.PowerSendTruncation,
		power_query.PowerSendSupplied,
		cone_value.ConeValueConvex,
		cone_value.ConeValueTranslation,
		cone_value.ConeValueProduct,
		cone_value.ConeFreshTapRaise,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitJoinSupply,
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
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u d:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x c:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"fst(I) < snd(I)",
			"&0 < A",
			"&0 < B",
			"-T < a",
			"a < T",
			"window_context(rescaled_system(V, Z), C)",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"rescaled_multiplier(rescaled_system(V, Z), d, B)",
			"window_reduces(rescaled_system(V, Z), d)",
			"sensor_input(rescaled_system(V, Z), C, I, a, x)",
			"sensor_input(rescaled_system(V, Z), C, I, a, c)",
			"{z:prod(num, D) | " +
				"    ∀y:(num → num). " +
				"        y ∈ cone_assignments(C(z)) ⇒ " +
				"        c(z, y) ≠ window_field(rescaled_system(V, Z), z).zero ∧ " +
				"        window_valuation(rescaled_system(V, Z), z, c(z, y)) = &0} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            sensor_context(«field»(z), " +
			"                C(z), " +
			"                I, " +
			"                T, " +
			"                Q(fst(z)), " +
			"                λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                u(z), " +
			"                d(z), " +
			"                x(z), " +
			"                c(z), " +
			"                fst(z) ^ 2)) - " +
			"        cone_value(«field»(z), «price»(z), C(z)), " +
			"    λz:prod(num, D). " +
			"        sensor_baseline(I, T, A + B, fst(z), card(Q(fst(z)))) + " +
			"        window_cost(rescaled_system(V, Z), " +
			"            C, " +
			"            window_probe(Z, I, a, tent_window(T, a, A, B)), " +
			"            λi:prod(num, D). λy:(num → num). window_residue(rescaled_system(V, Z), i, x(i, y)), " +
			"            z))",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
		},
	},
		"Attach taps of x and c at a, which are supplied. The seed with its tap gives, by products, "+
			"the value of its isolated tap, and the n = b² entries of the leg may be replaced by all "+
			"the powers with a loss that tends to zero. Sending the powers of z = x + d · c · w from −T "+
			"to T is the query Q of profile (−T) ∨ (T − A / r) on the residue of z. With F the least of "+
			"Q and −T + B / r, the pull of F by d is the floor, so the tap of c · w supplies F on d · c "+
			"· w and reading F on z is reading it on x, which with the floor raised to a is the tent; "+
			"after the tent the rest of the query costs at most the defect, the integral of Q − F, "+
			"which is the capacity of the seed at the score A + B. For the reverse inequality translate "+
			"the old body and the tent upward, keeping the seed's tap and the leg: the residual "+
			"increment is convex in the distance, and once x and c are tapped at T the change u · z = u "+
			"· x + c · (u · d · w), integral both ways because c is a unit, turns the leg into the "+
			"powers of u · d · w, whose increment is that capacity on the seed alphabet."),
})}

var SensorTentFloorChange = sensorTentFloorChangeThm{family.Add(registry.ProofEntry{
	Name: "SensorTentFloorChange",
	Key:  "prop_d094192b9f5ab60a",
	Reading: "In a rescaled limit system let a value of the rings be tapped at a floor " +
		"a₂ above a floor a₁, both strictly between −T and T. The tents with the same " +
		"scores at the two floors give equivalent readings on it: the contexts supply one " +
		"exactly when they supply the other, and the two increments have one class.",
	Deps: []registry.EntryLike{
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀I:prod(real, real). " +
			"∀T A B a₁ a₂:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀r:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"&0 < A",
			"&0 < B",
			"-T < a₁",
			"a₁ < a₂",
			"a₂ < T",
			"window_context(rescaled_system(V, Z), C)",
			"window_value(rescaled_system(V, Z), C, I, r)",
			"window_supplied(rescaled_system(V, Z), " +
				"    C, " +
				"    window_tap(rescaled_system(V, Z), I, depth_site(a₂)), " +
				"    r)",
		},
		Conclusion: "(window_supplied(rescaled_system(V, Z), " +
			"        C, " +
			"        window_probe(Z, I, a₁, tent_window(T, a₁, A, B)), " +
			"        r) ⇔ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        C, " +
			"        window_probe(Z, I, a₂, tent_window(T, a₂, A, B)), " +
			"        r)) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_cost(rescaled_system(V, Z), C, window_probe(Z, I, a₁, tent_window(T, a₁, A, B)), r), " +
			"    window_cost(rescaled_system(V, Z), C, window_probe(Z, I, a₂, tent_window(T, a₂, A, B)), r))",
	},
		"The tent at the floor a₂ is the greater of the tent at the floor a₁ and a₂, so its "+
			"probe is the join of the probe of the first with the tap at a₂, by the rule for "+
			"raising the floor of a window. The value is tapped at a₂, and a join with a "+
			"supplied probe is supplied exactly when the other probe is and costs what it costs."),
})}

var SensorListChange = sensorListChangeThm{family.Add(registry.ProofEntry{
	Name: "SensorListChange",
	Key:  "prop_6a06756ddd3b5eab",
	Reading: "In a rescaled limit system put k sensors, each with its own seed, on " +
		"inputs that are functions of the assignments of the original contexts, each sensor " +
		"under the hypotheses of the formula for one sensor. The change in cone value is, " +
		"along the iterated ultrafilter, the sum of the baselines plus the joint increment, " +
		"in the original contexts, of the readings of the tents on the residues of the inputs.",
	Deps: []registry.EntryLike{
		SensorConeChange,
		cone_value.ConeValueReindex,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeAttachExtension,
		probe_limit.ProbeLimitSupplyExtension,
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
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀T A B a:(num → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u d:(num → prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x c:(num → " +
			"        prod(num, D) → " +
			"        (num → num) → " +
			"        set(prod((num → num) → complex, (num → num) → complex))).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"window_context(rescaled_system(V, Z), C)",
			"∀j:num. j < k ⇒ fst(I(j)) < snd(I(j)) ∧ &0 < A(j) ∧ &0 < B(j) ∧ -T(j) < a(j) ∧ a(j) < T(j)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    rescaled_multiplier(rescaled_system(V, Z), u(j), A(j)) ∧ " +
				"    rescaled_multiplier(rescaled_system(V, Z), d(j), B(j)) ∧ " +
				"    window_reduces(rescaled_system(V, Z), d(j))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    sensor_input(rescaled_system(V, Z), C, I(j), a(j), x(j)) ∧ " +
				"    sensor_input(rescaled_system(V, Z), C, I(j), a(j), c(j))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    {z:prod(num, D) | " +
				"        ∀y:(num → num). " +
				"            y ∈ cone_assignments(C(z)) ⇒ " +
				"            c(j, z, y) ≠ window_field(rescaled_system(V, Z), z).zero ∧ " +
				"            window_valuation(rescaled_system(V, Z), z, c(j, z, y)) = &0} ∈ " +
				"    rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            sensor_list_context(«field»(z), " +
			"                C(z), " +
			"                I, " +
			"                T, " +
			"                Q(fst(z)), " +
			"                λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                λj:num. u(j, z), " +
			"                λj:num. d(j, z), " +
			"                λj:num. x(j, z), " +
			"                λj:num. c(j, z), " +
			"                fst(z) ^ 2, " +
			"                k)) - " +
			"        cone_value(«field»(z), «price»(z), C(z)), " +
			"    λz:prod(num, D). " +
			"        (Σ_{j<k} sensor_baseline(I(j), T(j), A(j) + B(j), fst(z), card(Q(fst(z))))) + " +
			"        probe_list_cost(«field»(z), " +
			"            «price»(z), " +
			"            C(z), " +
			"            λj:num. window_probe(Z, I(j), a(j), tent_window(T(j), a(j), A(j), B(j)), z), " +
			"            λj:num. λy:(num → num). window_residue(rescaled_system(V, Z), z, x(j, z, y)), " +
			"            k))",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
		},
	},
		"Apply the formula for one sensor to one sensor at a time, in the contexts that hold the "+
			"remaining sensors and the tents already substituted: the inputs and their taps persist in these "+
			"extensions, and no other factor uses the seed of the sensor replaced. Each step trades a sensor "+
			"for its baseline and the attachment of a representative of its tent less the seed value of that "+
			"representative. After k steps the contexts are the original ones with the k tents attached, up "+
			"to the order of the new variables, and the seed values subtracted leave the joint increment."),
})}

var SensorBoundPotential = sensorBoundPotentialThm{family.Add(registry.ProofEntry{
	Name: "SensorBoundPotential",
	Key:  "prop_6ad0e373cde5aa5c",
	Reading: "For two triples of positive scores and of a floor strictly between −T " +
		"and T, the difference of the bounds for a sensor at full capacity, taken with " +
		"one alphabet at each rescaling index, tends as the index grows to the angular " +
		"mass of the sector times the difference of the potentials of the two triples.",
	Deps: []registry.EntryLike{
		momentum_profile.CapacityMeasureDensity,
		momentum_profile.WindowIntegralRadial,
		bose_measure.BoseMeasure,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀T A₁ B₁ a₁ A₂ B₂ a₂:real. ∀n:(num → num).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"&0 < A₁",
			"&0 < B₁",
			"-T < a₁",
			"a₁ < T",
			"&0 < A₂",
			"&0 < B₂",
			"-T < a₂",
			"a₂ < T",
		},
		Conclusion: "(λb:num. " +
			"    sensor_bound(I, T, A₂, B₂, a₂, b, n(b)) - sensor_bound(I, T, A₁, B₁, a₁, b, n(b))) ⟶ " +
			"sector_width(I, {depth_site(&1)}) * " +
			"(sensor_potential(T, A₂, B₂, a₂) - sensor_potential(T, A₁, B₁, a₁))",
	},
		"The values of the seed's tap cancel. With X = T − a − A / r and Y = T + a − B / r the "+
			"integrand of the baseline is the positive part of X + Y and that of the tent the "+
			"positive part of the least of X and −Y; where the band is not empty X < 0 < Y is "+
			"impossible and the two add up to X₊ + Y₊, and where it is empty the tent contributes "+
			"nothing. The difference of the two combined integrands vanishes near zero and is O(1 / "+
			"r) at infinity, so by dominated convergence, the density of the capacity measure against "+
			"the measure of windows being bounded and tending to one, the capacity measure of the "+
			"index may be replaced by the measure of windows. The radial integral of the positive "+
			"part of c − d / r up to a large radius R₀ is c · (log R₀ − 1) + c · log(c / d) + d / R₀, "+
			"which gives 2T · (log R₀ − 1) plus the potential plus (A + B) / R₀ for each triple."),
})}

var SensorBoundSensitivity = sensorBoundSensitivityThm{family.Add(registry.ProofEntry{
	Name: "SensorBoundSensitivity",
	Key:  "prop_64979071fc7d6aa",
	Reading: "There is an absolute constant with the following property. Start from the " +
		"scores (T − a) · s and (T + a) · q · s, whose band runs from s to q · s with q ≥ " +
		"2, and a floor a of absolute value at most T / 2, and perturb the scores by α and " +
		"γ and the floor by η, with h, the sum of the absolute values of η, α / s and γ / " +
		"(q · s), at most T / 20. Then the limit of the change of the bound for a sensor at " +
		"full capacity is the angular mass of the sector times −α / s − γ / (q · s) − η · " +
		"log q plus an error that is nonnegative and at most the constant times h² / T.",
	Deps: []registry.EntryLike{
		SensorBoundPotential,
	},
	Build: family.Card(
		"∃κ:real. "+
			"    &0 < κ ∧ "+
			"    (∀I:prod(real, real). ∀T a s q α γ η:real. ∀n:(num → num). "+
			"        fst(I) < snd(I) ∧ "+
			"        &0 < T ∧ "+
			"        |a| ≤ T / &2 ∧ "+
			"        &0 < s ∧ "+
			"        &2 ≤ q ∧ "+
			"        |η| + |α| / s + |γ| / (q * s) ≤ T / &20 ⇒ "+
			"        (∃ρ:real. "+
			"            &0 ≤ ρ ∧ "+
			"            ρ ≤ κ * (|η| + |α| / s + |γ| / (q * s)) ^ 2 / T ∧ "+
			"            (λb:num. "+
			"                sensor_bound(I, T, (T - a) * s + α, (T + a) * (q * s) + γ, a + η, b, n(b)) - "+
			"                sensor_bound(I, T, (T - a) * s, (T + a) * (q * s), a, b, n(b))) ⟶ "+
			"            sector_width(I, {depth_site(&1)}) * (-(α / s) - γ / (q * s) - η * log(q) + ρ)))",
		"By the limit of differences of the bound the limit is the angular mass times the difference of "+
			"the potentials. Along the segment of the perturbation each end of the band moves by a factor "+
			"between 9 / 11 and 11 / 9, so with q ≥ 2 the band stays nonempty and the potential is (T − a) · "+
			"log((T − a) / A) + (T + a) · log((T + a) / B) throughout. Its gradient at the starting point is "+
			"(−1 / s, −1 / (q · s), −log q), and its second differential, the sum of two squares divided by "+
			"T − a and T + a, is nonnegative and at most an absolute constant times h² / T on the "+
			"perturbation; Taylor's formula with the remainder at a point of the segment gives the statement."),
})}

var SensorExtraWeight = sensorExtraWeightThm{family.Add(registry.ProofEntry{
	Name: "SensorExtraWeight",
	Key:  "prop_685cf0feb24ac5ee",
	Reading: "Under the hypotheses of the formula for one sensor let the input be a sum of two " +
		"inputs at the floor a, the first of which is moreover tapped at a + δ · (T − a) / A, and let v " +
		"be a scalar of the system of rescaled valuation δ with 0 < δ < A. The change in cone value due " +
		"to the sensor on the first summand divided by v plus the second is, along the iterated " +
		"ultrafilter, at most the bound for a sensor at full capacity with the original scores and floor.",
	Deps: []registry.EntryLike{
		SensorConeChange,
		momentum_profile.WindowScalarPull,
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowCapacityRule,
		tensor_window.WindowReadingBound,
		momentum_profile.WindowProbeOn,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitPullReading,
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
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u d:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x y c:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀v:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀δ:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"fst(I) < snd(I)",
			"&0 < A",
			"&0 < B",
			"-T < a",
			"a < T",
			"window_context(rescaled_system(V, Z), C)",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"rescaled_multiplier(rescaled_system(V, Z), d, B)",
			"window_reduces(rescaled_system(V, Z), d)",
			"&0 < δ",
			"δ < A",
			"rescaled_multiplier(rescaled_system(V, Z), v, δ)",
			"window_reduces(rescaled_system(V, Z), v)",
			"sensor_input(rescaled_system(V, Z), C, I, a + δ * (T - a) / A, x)",
			"sensor_input(rescaled_system(V, Z), C, I, a, y)",
			"sensor_input(rescaled_system(V, Z), C, I, a, c)",
			"{z:prod(num, D) | " +
				"    ∀g:(num → num). " +
				"        g ∈ cone_assignments(C(z)) ⇒ " +
				"        c(z, g) ≠ window_field(rescaled_system(V, Z), z).zero ∧ " +
				"        window_valuation(rescaled_system(V, Z), z, c(z, g)) = &0} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), " +
			"            «price»(z), " +
			"            sensor_context(«field»(z), " +
			"                C(z), " +
			"                I, " +
			"                T, " +
			"                Q(fst(z)), " +
			"                λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                u(z), " +
			"                d(z), " +
			"                λr:(num → num). «field»(z).add(«field»(z).div(x(z, r), v(z)), y(z, r)), " +
			"                c(z), " +
			"                fst(z) ^ 2)) - " +
			"        cone_value(«field»(z), «price»(z), C(z)), " +
			"    λz:prod(num, D). sensor_bound(I, T, A, B, a, fst(z), card(Q(fst(z)))))",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
		},
	},
		"Before reduction u · (x / v + y + d · c · w) = (u / v) · ((x + v · y) + (v · d) · c · w), so "+
			"the formula for one sensor applies to the integral input x + v · y with the multipliers u / "+
			"v and v · d of the scores A − δ and B + δ: the baseline is unchanged and the new tent is f′ "+
			"= a ∨ (m + δ / r), m the least of T − A / r and −T + B / r. Let g be the least of f′ and a + "+
			"δ / r. Its pull by v is the floor, so the tap of y supplies g on v · y; and g − a is at most "+
			"δ · (T − a) / A, the two bounds T − a − (A − δ) / r and δ / r meeting at r = A / (T − a), so "+
			"the higher tap of x supplies g on x. The reading of f′ on x + v · y then costs at most the "+
			"integral of f′ − g, which is the positive part of m − a: the capacity of the original tent."),
})}

var LidSensorFormula = lidSensorFormulaThm{family.Add(registry.ProofEntry{
	Name: "LidSensorFormula",
	Key:  "prop_24c8c8d9b5e635d5",
	Reading: "In a rescaled limit system at a prime of the sensor alphabets put a sensor " +
		"with a lid on an input of the sector at a floor a: fresh variables tapped at heights " +
		"h(j) ≥ a on the pieces of a cut of the sector, a seed tapped at −R < a, and the leg at " +
		"T > a, with multipliers of rescaled valuations A and B and the noise of the pieces " +
		"multiplied by E · δ, E of rescaled valuation s and δ a scalar of the system of rescaled " +
		"valuation κ. With A greater than the negative part of s and B positive, and the scalars " +
		"the reduction to a tent needs reducing into the rings, the change in cone value is, " +
		"along the iterated ultrafilter, the baseline at the total score A + B, plus the " +
		"capacity of the tent above the lid of heights h(j) + (κ + s) / r, plus the increment of " +
		"reading on the residue of the input the tent cut by that lid and clipped at a.",
	Deps: []registry.EntryLike{
		SensorConeChange,
		SensorSeedCapacityAttained,
		momentum_profile.WindowSectorRestriction,
		momentum_profile.WindowScalarPull,
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowCapacityRule,
		momentum_profile.ProfileTheorem,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowReadingBound,
		tensor_window.RescaledSystemOn,
		cone_value.ConeValueTranslation,
		cone_value.ConeValueProduct,
		cone_value.ConeFreshTapRaise,
		probe_lattice.ProbeDecoupling,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitAngular,
		power_query.PowerSendSupplied,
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
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀u d E δ:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀I:prod(real, real). " +
			"∀cut h:(num → real). " +
			"∀k:num. " +
			"∀R T A B s κ a:real.",
		Hypotheses: []string{
			"sector_cut(I, cut, k)",
			"∀j:num. j < k ⇒ a ≤ h(j)",
			"-R < a",
			"a < T",
			"max(-s, &0) < A",
			"&0 < B",
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))",
			"p ∈ P",
			"window_context(rescaled_system(V, Z), C)",
			"rescaled_multiplier(rescaled_system(V, Z), u, A)",
			"rescaled_multiplier(rescaled_system(V, Z), d, B)",
			"rescaled_multiplier(rescaled_system(V, Z), E, s)",
			"rescaled_scalar(V, Z, δ, κ)",
			"&0 ≤ s ⇒ window_reduces(rescaled_system(V, Z), E) ∧ window_reduces(rescaled_system(V, Z), d)",
			"s < &0 ⇒ " +
				"window_reduces(rescaled_system(V, Z), " +
				"    λz:prod(num, D). window_field(rescaled_system(V, Z), z).inv(E(z))) ∧ " +
				"window_reduces(rescaled_system(V, Z), " +
				"    λz:prod(num, D). window_field(rescaled_system(V, Z), z).div(d(z), E(z)))",
			"sensor_input(rescaled_system(V, Z), C, I, a, x)",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        cone_value(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            lid_context(window_field(rescaled_system(V, Z), z), " +
			"                C(z), " +
			"                I, " +
			"                cut, " +
			"                h, " +
			"                k, " +
			"                R, " +
			"                T, " +
			"                Q(fst(z)), " +
			"                λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                u(z), " +
			"                d(z), " +
			"                window_field(rescaled_system(V, Z), z).mul(E(z), δ(z)), " +
			"                x(z), " +
			"                fst(z) ^ 2)) - " +
			"        cone_value(window_field(rescaled_system(V, Z), z), " +
			"            window_price(rescaled_system(V, Z), z), " +
			"            C(z)), " +
			"    λz:prod(num, D). " +
			"        lid_baseline(I, cut, h, k, R, T, A + B, fst(z), card(Q(fst(z)))) + " +
			"        lid_excess(I, cut, h, k, R, T, A, B, κ + s) + " +
			"        window_cost(rescaled_system(V, Z), " +
			"            C, " +
			"            window_probe(Z, I, a, lid_window(a, cut, h, k, R, T, A, B, κ + s)), " +
			"            λi:prod(num, D). λy:(num → num). window_residue(rescaled_system(V, Z), i, x(i, y)), " +
			"            z))",
	},
		"Let P be the inverse of E when s is negative and one otherwise, of rescaled valuation the "+
			"negative part s₋ of s. The argument of the leg is (u / P) · (z + P · d · w) with z = P · x + P "+
			"· E · δ · (w₀ + … + w_{k−1}), an input at the floor a by the taps of x and of the variables of "+
			"the pieces. Translate the midpoint of −R and T to zero and apply the formula for one sensor "+
			"with the scores A − s₋ and B + s₋: this gives the baseline, the values of the taps moving "+
			"affinely, and a reading on z of the profile f, the greater of a and the tent plus s₋ / r. On "+
			"the piece j let g be the least of f and h(j) + (κ + s + s₋) / r. The tap of the variable of "+
			"the piece at h(j) supplies g on its multiple, by restriction and the pull by a scalar, so "+
			"reading g on z is reading it on P · x, and pulling back by P gives the tent cut by the lid and "+
			"clipped at a on x; the rest of f costs at most the integral of f − g, the capacity above the "+
			"lid. Conversely, by decoupling it costs at least what it costs on the sum of the noise alone, "+
			"which splits over the pieces; on each piece the excess, bounded with compact radial support, "+
			"lies under a query from h(j) to a high depth, and the powers of the numerical value of a fresh "+
			"symbol attain the whole capacity of that query, so the deficit of the smaller reading vanishes."),
})}

var LidCorrectionLimit = lidCorrectionLimitThm{family.Add(registry.ProofEntry{
	Name: "LidCorrectionLimit",
	Key:  "prop_777b55d055238dee",
	Reading: "Take a sensor with a lid whose scores are T · l + α and R · v + β and " +
		"whose lid is shifted by c, and compare its baseline plus the capacity above its " +
		"lid with the same sum at the nominal parameters α = β = c = 0. As the rescaling " +
		"index grows the difference has a limit, and as the depths R and T grow that limit " +
		"tends to the angular mass of the sector times −α / l − β / v − c · (1 / l − 1 / v).",
	Deps: []registry.EntryLike{
		SensorBoundPotential,
		momentum_profile.WindowIntegralRadial,
		probe_limit.ProbeAngularAdditivity,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). " +
			"∀cut h:(num → real). " +
			"∀k:num. " +
			"∀l v α β c:real. " +
			"∀n:(num → num). " +
			"∀ε:real.",
		Hypotheses: []string{
			"sector_cut(I, cut, k)",
			"&0 < l",
			"l < v",
			"&0 < ε",
		},
		Conclusion: "∃M:real. ∀R T:real. " +
			"    M ≤ R ∧ M ≤ T ⇒ " +
			"    (∃L:real. " +
			"        (λb:num. " +
			"            lid_baseline(I, cut, h, k, R, T, T * l + α + (R * v + β), b, n(b)) + " +
			"            lid_excess(I, cut, h, k, R, T, T * l + α, R * v + β, c) - " +
			"            (lid_baseline(I, cut, h, k, R, T, T * l + R * v, b, n(b)) + " +
			"                lid_excess(I, cut, h, k, R, T, T * l, R * v, &0))) ⟶ " +
			"        L ∧ " +
			"        |L - sector_width(I, {depth_site(&1)}) * (-(α / l) - β / v - c * (&1 / l - &1 / v))| < ε)",
	},
		"The values of the taps cancel. On the piece j put X = T − h(j) − (A + c) / r and Y = R + h(j) − "+
			"(B − c) / r: the integrand of the baseline is the positive part of X + Y and that of the excess "+
			"the positive part of the least of X and −Y. For large depths the zeros of X and Y are near l "+
			"and v for both choices of the parameters, so X < 0 < Y is impossible and the two add up to X₊ + "+
			"Y₊. The difference of the two baselines may be taken against the measure of windows in the "+
			"limit, its integrand vanishing near zero and being O(1 / r) at infinity. Since the radial "+
			"integral of (d − x / r)₊ − (d − y / r)₊ is d · log(y / x), the limit is the sum over the pieces "+
			"of their angular mass times −(T − h(j)) · log(1 + (α + c) / (T · l)) − (R + h(j)) · log(1 + (β "+
			"− c) / (R · v)), and expanding the logarithms gives the stated value as the depths grow."),
})}

var LidRectangleReading = lidRectangleReadingThm{family.Add(registry.ProofEntry{
	Name: "LidRectangleReading",
	Key:  "prop_c7a9507c77b598a8",
	Reading: "As the depths R and T of a sensor with a lid grow, with the scores T · l + α and R · " +
		"v + β, the tent cut by its lid and clipped at a floor a reads as the rectangle under the lid " +
		"on the frequencies from l to v: for every tolerance there is a bound on the depths, the same " +
		"for every rescaled limit system, beyond which the increments of the two readings on a value " +
		"of the rings tapped at a differ, along the iterated ultrafilter, by at most the tolerance.",
	Deps: []registry.EntryLike{
		momentum_profile.WindowCapacityRule,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowReadingBound,
		tensor_window.RescaledSystemOn,
		probe_limit.ProbeLimitDefectBound,
		probe_lattice.ProbeReplaceBound,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀cut h:(num → real). ∀k:num. ∀l v α β c a:real. ∀ε:real.",
		Hypotheses: []string{
			"sector_cut(I, cut, k)",
			"&0 < l",
			"l < v",
			"&0 < ε",
		},
		Conclusion: "∃M:real. ∀R T:real. " +
			"    M ≤ R ∧ M ≤ T ⇒ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(D)). " +
			"    ∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀r:(prod(num, D) → (num → num) → num). " +
			"        rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"        window_context(rescaled_system(V, Z), C) ∧ " +
			"        window_value(rescaled_system(V, Z), C, I, r) ∧ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            C, " +
			"            window_tap(rescaled_system(V, Z), I, depth_site(a)), " +
			"            r) ⇒ " +
			"        ultra_below(rescaled_system(V, Z).filter, " +
			"            λz:prod(num, D). " +
			"                |window_cost(rescaled_system(V, Z), " +
			"                        C, " +
			"                        window_probe(Z, " +
			"                            I, " +
			"                            a, " +
			"                            lid_window(a, cut, h, k, R, T, T * l + α, R * v + β, c)), " +
			"                        r, " +
			"                        z) - " +
			"                    window_cost(rescaled_system(V, Z), " +
			"                        C, " +
			"                        window_probe(Z, I, a, lid_rectangle(a, cut, h, k, l, v, c)), " +
			"                        r, " +
			"                        z)|, " +
			"            λz:prod(num, D). ε))",
	},
		"Both functions are windows at the floor a once the scores are positive. At a common "+
			"floor replacing one window by another changes the increment of a reading, in absolute "+
			"value, by at most the sum of the two directed defects, which is the integral of the "+
			"absolute value of the difference of the windows against the measure of windows: a "+
			"number that does not depend on the system. Outside the radii from l / 2 to 2 · v the "+
			"cut tent equals the floor for all large depths; on that range it is bounded by the "+
			"clipped lid, and it converges to the clipped lid for l < r < v and to the floor "+
			"elsewhere, the two sides of the tent steepening about their zeros, which tend to l and "+
			"v. Bounded convergence on a band of finite measure makes the integral tend to zero."),
})}

var LidRectangleFormula = lidRectangleFormulaThm{family.Add(registry.ProofEntry{
	Name: "LidRectangleFormula",
	Key:  "prop_29cdc2e1dcade7fb",
	Reading: "The reading of a rectangular sensor. Fix the pieces and heights of a lid, a band " +
		"of frequencies from l to v, perturbations α and β of the nominal scores T · l and R · v, " +
		"the weight s of the lid's multiplier, the rescaled valuation κ of the denominator and a " +
		"floor a below the heights. For every tolerance there is a bound on the depths R and T, " +
		"the same for every rescaled limit system, beyond which the change in cone value due to " +
		"the sensor, less the baseline and the capacity above the lid at the nominal parameters, " +
		"differs along the iterated ultrafilter by at most the tolerance from the increment of " +
		"reading on the residue of the input the rectangle of heights h(j) + (κ + s) / r clipped " +
		"at a, plus the angular mass of the sector times −α / l − β / v − (κ + s) · (1 / l − 1 / v).",
	Deps: []registry.EntryLike{
		LidSensorFormula,
		LidCorrectionLimit,
		LidRectangleReading,
		tensor_window.WindowResidueRing,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀cut h:(num → real). ∀k:num. ∀l v α β s κ a:real. ∀ε:real.",
		Hypotheses: []string{
			"sector_cut(I, cut, k)",
			"&0 < l",
			"l < v",
			"∀j:num. j < k ⇒ a ≤ h(j)",
			"&0 < ε",
		},
		Conclusion: "∃M:real. ∀R T:real. " +
			"    M ≤ R ∧ M ≤ T ⇒ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀p:num. " +
			"    ∀t:(num → real). " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(D)). " +
			"    ∀P:set(num). " +
			"    ∀m:(num → num → num). " +
			"    ∀Q:(num → set(num)). " +
			"    ∀γ:(num → num → num → num). " +
			"    ∀w:(num → num → complex). " +
			"    ∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀u d E δ:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    ∀x:(prod(num, D) → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"        rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"        (∀b:num. 0 < b ⇒ sensor_alphabet(P, b, m(b), Q(b), γ(b), w(b))) ∧ " +
			"        p ∈ P ∧ " +
			"        window_context(rescaled_system(V, Z), C) ∧ " +
			"        rescaled_multiplier(rescaled_system(V, Z), u, T * l + α) ∧ " +
			"        rescaled_multiplier(rescaled_system(V, Z), d, R * v + β) ∧ " +
			"        rescaled_multiplier(rescaled_system(V, Z), E, s) ∧ " +
			"        rescaled_scalar(V, Z, δ, κ) ∧ " +
			"        (&0 ≤ s ⇒ " +
			"            window_reduces(rescaled_system(V, Z), E) ∧ " +
			"            window_reduces(rescaled_system(V, Z), d)) ∧ " +
			"        (s < &0 ⇒ " +
			"            window_reduces(rescaled_system(V, Z), " +
			"                λz:prod(num, D). window_field(rescaled_system(V, Z), z).inv(E(z))) ∧ " +
			"            window_reduces(rescaled_system(V, Z), " +
			"                λz:prod(num, D). window_field(rescaled_system(V, Z), z).div(d(z), E(z)))) ∧ " +
			"        sensor_input(rescaled_system(V, Z), C, I, a, x) ⇒ " +
			"        ultra_below(rescaled_system(V, Z).filter, " +
			"            λz:prod(num, D). " +
			"                |cone_value(window_field(rescaled_system(V, Z), z), " +
			"                        window_price(rescaled_system(V, Z), z), " +
			"                        lid_context(window_field(rescaled_system(V, Z), z), " +
			"                            C(z), " +
			"                            I, " +
			"                            cut, " +
			"                            h, " +
			"                            k, " +
			"                            R, " +
			"                            T, " +
			"                            Q(fst(z)), " +
			"                            λe:num. window_constant(rescaled_system(V, Z), z, w(fst(z), e)), " +
			"                            u(z), " +
			"                            d(z), " +
			"                            window_field(rescaled_system(V, Z), z).mul(E(z), δ(z)), " +
			"                            x(z), " +
			"                            fst(z) ^ 2)) - " +
			"                    cone_value(window_field(rescaled_system(V, Z), z), " +
			"                        window_price(rescaled_system(V, Z), z), " +
			"                        C(z)) - " +
			"                    (lid_baseline(I, cut, h, k, R, T, T * l + R * v, fst(z), card(Q(fst(z)))) + " +
			"                        lid_excess(I, cut, h, k, R, T, T * l, R * v, &0)) - " +
			"                    sector_width(I, {depth_site(&1)}) * " +
			"                    (-(α / l) - β / v - (κ + s) * (&1 / l - &1 / v)) - " +
			"                    window_cost(rescaled_system(V, Z), " +
			"                        C, " +
			"                        window_probe(Z, I, a, lid_rectangle(a, cut, h, k, l, v, κ + s)), " +
			"                        λi:prod(num, D). λy:(num → num). " +
			"                            window_residue(rescaled_system(V, Z), i, x(i, y)), " +
			"                        z)|, " +
			"            λz:prod(num, D). ε))",
	},
		"For large depths −R < a < T and the scores T · l + α and R · v + β exceed the negative "+
			"part of s and zero, so the formula for a sensor with a lid gives the change as the actual "+
			"baseline, the actual capacity above the lid and the increment of the cut tent on the "+
			"residue of the input, a value of the rings of the sector tapped at a. The actual baseline "+
			"and capacity less the nominal ones depend on the pair only through the rescaling index, "+
			"which tends to infinity along the iterated ultrafilter, and their limit is within a third "+
			"of the tolerance of the stated correction for large depths. The increment of the cut tent "+
			"is within a third of the tolerance of that of the rectangle, uniformly in the system."),
})}

var WindowLinearCapacity = windowLinearCapacityThm{family.Add(registry.ProofEntry{
	Name: "WindowLinearCapacity",
	Key:  "prop_ea43483a693a71b7",
	Reading: "In a rescaled limit system read m windows at a common floor a, all equal to a " +
		"outside the radii from l to v, on m linear forms in n values of the rings tapped at " +
		"heights h(j) ≥ a, the coefficients scalars that reduce into the rings. The joint increment " +
		"is, along the iterated ultrafilter, at most the integral over that band of the determinant " +
		"maximum less the sum of the heights, the maximum being taken over the selections of n rows " +
		"of the forms and the coordinates whose determinant has a finite rescaled valuation, each " +
		"scored by the sum of its heights less that valuation over the radius.",
	Deps: []registry.EntryLike{
		momentum_profile.WindowScalarPull,
		momentum_profile.WindowLatticeRule,
		momentum_profile.WindowCapacityRule,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowReadingBound,
		tensor_window.WindowResidueRing,
		tensor_window.RescaledSystemOn,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitJoinSupply,
		probe_lattice.ProbeListCostOrder,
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
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(num → prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"fst(I) < snd(I)",
			"0 < n",
			"&0 < l",
			"l < v",
			"window_context(rescaled_system(V, Z), C)",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    a ≤ h(j) ∧ " +
				"    window_value(rescaled_system(V, Z), C, I, x(j)) ∧ " +
				"    window_supplied(rescaled_system(V, Z), " +
				"        C, " +
				"        window_tap(rescaled_system(V, Z), I, depth_site(h(j))), " +
				"        x(j))",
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
		Conclusion: "ultra_below(rescaled_system(V, Z).filter, " +
			"    λz:prod(num, D). " +
			"        probe_list_cost(«field»(z), " +
			"            «price»(z), " +
			"            C(z), " +
			"            λi:num. window_probe(Z, I, a, f(i), z), " +
			"            λi:num. window_linear_form(rescaled_system(V, Z), n, c(i), x, z), " +
			"            m), " +
			"    λz:prod(num, D). " +
			"        window_integral(I, " +
			"            λξ:(num → real). " +
			"                COND(l ≤ ξ(1) ∧ ξ(1) < v, " +
			"                    determinant_maximum(n, «heights», κ, F, ξ) - (Σ_{j<n} h(j)), " +
			"                    &0)))",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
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
		},
	},
		"Start with the coordinate rows at their heights and every form at the floor: these readings "+
			"are supplied by the taps and the maximum is the sum of the heights, the determinants being "+
			"integral. Raise the forms to their windows one at a time. Raising the row s from t to t′ "+
			"raises the maximum P to P′ with 0 ≤ P′ − P ≤ t′ − t, and the old readings already supply g "+
			"= t′ − (P′ − P) on the form of the row s: on the set where a selection B is maximal, "+
			"Cramer's rule with the denominator cleared, D · y_s = Σ D_i · y_i over the rows i of B, and "+
			"the comparison g + k(D) / r ≤ t_i + k(D_i) / r, which is the test of the selection with the "+
			"row i replaced by s, give the reading of g + k(D) / r on D · y_s by the pull by the scalars "+
			"D_i and addition, and pulling back by D gives g on y_s. The defect bound then charges at "+
			"most the integral of P′ − P for the step, and the bounds telescope."),
})}
