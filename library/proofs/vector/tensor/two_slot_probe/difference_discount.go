// difference_discount.go — the local discount of one difference at a
// place: the capacity of the taps of the constraint rows on a fresh
// triple, the capacity the tap of the difference of two inputs adds to the
// jets of two aligned bands, the jets of the quotient of a value by a known
// prefix, and the cost of the tap of the difference of two actual values,
// whole and above a known prefix.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

var TupleDifferenceTapsCapacity = tupleDifferenceTapsCapacityThm{family.Add(registry.ProofEntry{
	Name: "TupleDifferenceTapsCapacity",
	Key:  "prop_20fd1bb856f02909",
	Reading: "The taps of the constraint rows on the triples of letters of a finite commutative " +
		"ring, the two differences with the third coordinate at a height u and the third coordinate at " +
		"a height t, both at least the floor, are a probe on the triples above the tap at the floor. " +
		"Its capacity is that of three independent letters tapped at those depths: twice u − a plus t " +
		"− a, times the angular mass and the logarithm of the order of the ring. The ring of one " +
		"element gives zero, and so does u = t = a. The hypotheses a ≤ u and a ≤ t carry the formula, " +
		"a row tapped below the floor adding nothing. The value is exact: after the unimodular change " +
		"of the triple (x₁, x₂, y) to (x₁ − y, x₂ − y, y) the rows are three independent letters.",
	Deps: []registry.EntryLike{
		ArithmeticTupleGroup,
		cone_probe.ProbeTapOn,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbeJoinOn,
		probe_lattice.ProbePullReading,
		probe_lattice.ProbeCapacityFresh,
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
		cone_tap_bound.ConeSiteReadTapFree,
		cone_translation.ConeLabelValue,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀R:ring_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a u t:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"comm_ring_on(R)",
			"finite(R.carrier)",
			"fst(I) < snd(I)",
			"a ≤ u",
			"a ≤ t",
		},
		Conclusion: "probe_on(K, " +
			"    ν, " +
			"    arithmetic_tuple_group(R, 3), " +
			"    I, " +
			"    tuple_difference_taps(K, R, I, a, u, t)) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_tap(K, arithmetic_tuple_group(R, 3), I, depth_site(a)), " +
			"    tuple_difference_taps(K, R, I, a, u, t)) ∧ " +
			"probe_capacity(K, p, tuple_difference_taps(K, R, I, a, u, t), depth_site(a)) = " +
			"(&2 * (u - a) + (t - a)) * sector_width(I, {depth_site(&1)}) * log(&card(R.carrier))",
	},
		"The three rows are homomorphisms of the triples onto the additive group of the ring, "+
			"so their pulls and the join are probes above the tap at the floor. The capacity is the "+
			"cost of the join on a fresh triple tapped at the floor. The rows are the coordinates "+
			"of the triple after a unimodular change of variables, which keeps the cone value, the "+
			"three variables having one sector; the tap of the triple at the floor is read off the "+
			"taps of the three new letters at the floor, and conversely, and each letter carries "+
			"one more tap at its own height. The context is a product, cone values add on products, "+
			"and one letter tapped at the floor and at a height above it has the width of the two "+
			"sites, the height times the angular mass, times the logarithm of the order of the ring."),
})}

var SlotPairDifferenceCapacity = slotPairDifferenceCapacityThm{family.Add(registry.ProofEntry{
	Name: "SlotPairDifferenceCapacity",
	Key:  "prop_1b97743a30d6c15d",
	Reading: "Two jets and one difference on a fresh triple. On triples of integers modulo a " +
		"multiple of p^L, at an unramified place, read on the first input jets of orders at most one " +
		"on a simple band and on the second jets of any orders on the band p times higher, at a depth " +
		"h, and tap the difference of the first two inputs at a depth U below h; the third input is " +
		"not read. Beyond the saturation of the contact, the capacity the tap adds to the jets, which " +
		"is the directed defect of the tap given the jets, is U times the capacity of one input, the " +
		"angular mass times the logarithm of the order of the ring, less the full contact: log p / p " +
		"times the mass of reciprocal frequency for each pair of a label of the first input and a " +
		"label of the second, the second being the first followed by the Frobenius. With no such pair " +
		"the tap adds its whole capacity, and at U = 0 the saturation leaves no contact and the tap " +
		"adds nothing. The simplicity of the band, u ≤ p · l, the bound on the near orders, the " +
		"saturation and U < h are the hypotheses of SlotPairConditionalCost with the multiplier one, " +
		"the first power of the Frobenius and the common input tapped at the floor. The value is that " +
		"of SlotPairConditionalCost at the multiplier one with the capacity of one independent letter " +
		"tapped at the depth U taken off, and the strict inequality U < h is what its hypothesis on " +
		"the value of the multiplier asks there.",
	Deps: []registry.EntryLike{
		SlotPairConditionalCost,
		TupleDifferenceTapsCapacity,
		TuplePairReadingCapacity,
		SlotBandCapacity,
		ArithmeticTupleGroup,
		ArithmeticJetModulus,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullReading,
		probe_lattice.ProbeJoinSupply,
		probe_lattice.ProbeOrderSupply,
		probe_lattice.ProbeCapacityFresh,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitMeetLattice,
		cone_reindex.ConeValueReindex,
		cone_product.ConeValueProduct,
		cone_tap_bound.ConeSiteReadTapFree,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, 1, l, u)",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ U",
			"U < h",
			"∀i s:num. " +
				"    i < r ∧ s < r ∧ 0 < k₁(i) ∧ e(s) = place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime * (l * U)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        window_capacity(jet_system(𝒥), " +
			"            window_join(jet_system(𝒥), «pair jets»(1, h), «difference»), " +
			"            depth_site(a), " +
			"            z) - " +
			"        window_capacity(jet_system(𝒥), «pair jets»(1, h), depth_site(a), z), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * (U * log(&card(R(z).carrier)) - «contact»(1)))",
		Abbrev: Abbrev{
			{Name: "difference", Text: "λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        λy:num. " +
				"            R(z).sub(arithmetic_tuple_coordinate(R(z), 3, 0, y), " +
				"                arithmetic_tuple_coordinate(R(z), 3, 1, y)), " +
				"        arithmetic_tuple_group(R(z), 3), " +
				"        depth_site(a), " +
				"        probe_tap(window_field(jet_system(𝒥), z), additive_group(R(z)), I, depth_site(a + U)))"},
		},
	},
		"By SlotPairConditionalCost with the multiplier one, the first power of the Frobenius and "+
			"the common input tapped at the floor, the jets add to the taps of the two differences "+
			"with the third input their whole capacity less the contact; the pull by the multiplier "+
			"one is the reading itself, both being above the tap at the floor. Those taps have the "+
			"capacity of two inputs tapped at the depth U, and the jets the sum of the capacities of "+
			"the two bands, the tap at the floor being below a list join at every index at which its "+
			"terms are probes. So the join of the jets with the two taps has the capacity of the jets "+
			"plus twice that of one tap less the contact. Two differences at one height are read "+
			"exactly when the difference of the first two inputs and the difference of the second with "+
			"the third are. Renumber the fresh triple by the unimodular change of its third coordinate "+
			"to the second less the third: the jets and the tap of the difference read the first two "+
			"coordinates only, and the new third coordinate is an independent letter tapped at the "+
			"depth U, which adds the capacity of one tap. Subtract it and the capacity of the jets."),
})}

var SlotPrefixQuotientJets = slotPrefixQuotientJetsThm{family.Add(registry.ProofEntry{
	Name: "SlotPrefixQuotientJets",
	Key:  "prop_92cad5d74b669ae0",
	Reading: "Jets of the quotient by a known prefix. Let an arithmetic value be the sum of a " +
		"representative s and of the multiple by a positive integer P of a quotient q, in contexts " +
		"that supply the tap of the representative at the top of the jets and the tap of the quotient " +
		"at the floor. If the contexts supply on the sum the jets of depth h of a list of labels on a " +
		"band at an unramified place, they supply on the quotient the jets of depth U, as soon as h " +
		"exceeds U by each order times the value of P at the place over the lowest frequency of the " +
		"band. Supply is in the limit and persists in extensions. An integer P prime to p loses " +
		"nothing, and with no label the conclusion is the tap of the quotient at the floor. Nothing " +
		"is asked of P against the modulus N: a quotient is determined up to the letters that P " +
		"kills, and the jets of depth U are supplied on each. The band need not be simple, nor the " +
		"labels distinct. The tap of the representative at the top of the jets is what supplies the " +
		"jets on it and, supply being closed under quotients, on the multiple of the quotient by P. A " +
		"multiplier that kills much of the ring does no harm, because the energy bound of the windows " +
		"keeps the order of P at p below the length L of the frame as soon as some order is positive.",
	Deps: []registry.EntryLike{
		SlotPrefixSupply,
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		arithmetic_jet.ArithmeticJetProbe,
		arithmetic_jet.ArithmeticJetPrecision,
		probe_limit.ProbeLimitTapFunctionSupplied,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U l u:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀s q:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"nf_galois(𝒥.field)",
			"nf_unramified(𝒥.field, 𝒥.prime)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"0 < P",
			"fst(I) < snd(I)",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"&0 < l",
			"l < u",
			"&0 ≤ U",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, «near»(h))",
			"∀i:num. i < r ⇒ U + &k(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / l ≤ h",
			"window_context(jet_system(𝒥), C)",
			"«value»(s)",
			"«value»(q)",
			"window_supplied(jet_system(𝒥), C, «tap»(a + h), s)",
			"window_supplied(jet_system(𝒥), C, «tap»(a), q)",
			"window_supplied(jet_system(𝒥), " +
				"    C, " +
				"    «jets»(h), " +
				"    λz:prod(num, D). λw:(num → num). " +
				"        R(z).add(s(z, w), monoid_pow(R(z).add, R(z).zero, q(z, w), P)))",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, «jets»(U), q)",
	},
		"A jet lies below the tap at any height its window does not exceed, where the order leaves "+
			"room in the frame, and in a longer frame otherwise, the jet there being the pull of the "+
			"jet; the jets modulo N are the pulls of those modulo p^L along the reduction, and a value "+
			"tapped at a site has its reduction tapped there. So the jets of depth h are supplied on "+
			"the representative, and, supplies being closed under quotients, on the multiple of the "+
			"quotient by P. The quotient is tapped at the floor, so the jets of depth h are supplied "+
			"on its multiple by P exactly when their pull along multiplication by P is supplied on the "+
			"quotient (ProbeLimitPullReading). By SlotPrefixSupply, whose hypotheses on the frame, the "+
			"band and the depths are those of this statement, the jets of depth U lie below that pull, "+
			"and a probe below a supplied one is supplied (ProbeLimitOrderSupply)."),
})}

var SlotDifferenceDiscount = slotDifferenceDiscountThm{family.Add(registry.ProofEntry{
	Name: "SlotDifferenceDiscount",
	Key:  "prop_4071fcffc3481750",
	Reading: "The discount at actual inputs. Let contexts supply in the limit, on one arithmetic " +
		"value, the jets of orders at most one of a list of distinct labels on a simple band at an " +
		"unramified place, and on a second value the jets of any orders at the same labels on the " +
		"band p times higher, both of depth h. Then the cost of the tap of the difference of the two " +
		"values at a depth U below h is at most, as a class, U times the capacity of one input less " +
		"the full contact of the two bands: the angular mass times U and the logarithm of the order " +
		"of the ring, less log p / p times the mass of reciprocal frequency for each pair of a near " +
		"label and a far label joined by the Frobenius. The two values need not range over the ring " +
		"nor be independent, and the bound holds in every sequence of extensions, where the supplies " +
		"persist. With no pair joined by the Frobenius it is the capacity of the tap, and at U = 0 " +
		"it is zero. The saturation, the simplicity of the band and the unramified place carry the " +
		"contact; without them only the capacity is known. The bound is the directed defect of the " +
		"tap of the difference given the reading of the pair, read at the triple (x, y, 0); a defect " +
		"bounds the cost at every argument, which is why the two values may depend on each other.",
	Deps: []registry.EntryLike{
		SlotPairDifferenceCapacity,
		TuplePairReadingCapacity,
		ArithmeticTupleGroup,
		ArithmeticJetModulus,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbeJoinOn,
		probe_limit.ProbeLimitTapFunctionSupplied,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitSupplyExtension,
		probe_limit.UltraClassOrder,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U l u:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, 1, l, u)",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ U",
			"U < h",
			"∀i s:num. " +
				"    i < r ∧ s < r ∧ 0 < k₁(i) ∧ e(s) = place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime * (l * U)",
			"window_context(jet_system(𝒥), C)",
			"«value»(x)",
			"«value»(y)",
			"window_supplied(jet_system(𝒥), C, slot_jet_join(𝒥, L, m, R, χ, r, e, k₁, I, a, «near»(h)), x)",
			"window_supplied(jet_system(𝒥), C, slot_jet_join(𝒥, L, m, R, χ, r, e, k₂, I, a, «far»(1, h)), y)",
		},
		Conclusion: "ultra_below(jet_system(𝒥).filter, " +
			"    window_cost(jet_system(𝒥), " +
			"        C, " +
			"        λz:prod(num, D). " +
			"            probe_tap(window_field(jet_system(𝒥), z), " +
			"                additive_group(R(z)), " +
			"                I, " +
			"                depth_site(a + U)), " +
			"        λz:prod(num, D). λw:(num → num). R(z).sub(x(z, w), y(z, w))), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * (U * log(&card(R(z).carrier)) - «contact»(1)))",
	},
		"Read the two values as the first two coordinates of a triple whose third coordinate is "+
			"zero. Each value is tapped at the floor, the jets being above that tap, so the triple is, "+
			"a function of values tapped at one site being tapped there. On the triple the pull of "+
			"each list of jets along its coordinate is supplied with the jets at the coordinate, hence "+
			"the reading of the pair, and the tap of the difference of the first two coordinates has "+
			"the cost of the tap of the difference of the values. By the defect bound in the limit "+
			"that cost is at most the directed defect of the tap given the reading of the pair, which "+
			"is the capacity the tap adds to the jets on a fresh triple, SlotPairDifferenceCapacity. "+
			"An extension of the contexts supplies the same jets on the values read in it."),
})}

// SlotPrefixDifferenceDiscount — above a known prefix of modulus P, the new
// digits of the difference of two values modulo P · p^d cost at most U times
// their capacity, the angular mass times the degree times d · log p, less the
// contact of the two bands. The prefix supplies the taps of the values and of
// their residues (PrefixSuppliedTaps); each value is its residue plus P times a
// quotient that carries the jets of depth t in the working frame
// (PrefixQuotientExists), and the reduction of the quotient modulo p^d carries
// them in the short frame (PrefixJetsReduction); SlotDifferenceDiscount bounds
// the tap of the difference of the reductions by U times the logarithm of the
// order of the integers modulo p^d less the contact, PrefixModulusCost reads
// the prefix of modulus P · p^d on the difference at that tap, and the order of
// the integers modulo p^d is (p^d)^deg (IntegersModuloCard). The texts of the
// proof write «digit cost» for the cost of that tap; it is spelled over the
// coding Q, ρ of the integers modulo p^d and the quotients q₁ and q₂ that the
// proof obtains.
var SlotPrefixDifferenceDiscount = slotPrefixDifferenceDiscountThm{family.Add(registry.ProofEntry{
	Name: "SlotPrefixDifferenceDiscount",
	Key:  "prop_dd629b5611bad2bd",
	Reading: "The discount on the new digits of a difference above a known prefix, with the " +
		"jets supplied in a working frame and the digits read in a short one. Let contexts supply " +
		"in the limit, on two arithmetic values modulo a multiple of p^d and of p^L', the prefix of " +
		"modulus P through the depth h and, in a working frame of length L', the jets of depth h of " +
		"two aligned bands as in SlotDifferenceDiscount. Let a depth t between U and h be such that " +
		"h exceeds t by each order times the value of P at the place over the lowest frequency of " +
		"its band, and let the bands of depth t be admissible in a frame of length L at most d and " +
		"at most L'. Then reading the difference of the two values modulo P · p^d at the depth U, " +
		"of which the part modulo P is known, costs at most, as a class, U times the capacity of " +
		"the d new digits, the angular mass times the degree of the field times d · log p, less the " +
		"contact of the two bands. The working frame carries the depth that the division by P uses " +
		"up, so its length grows with the value of P, while d and the short frame do not: the " +
		"number of new digits is fixed before the prefix. The saturation is asked at the depth U of " +
		"the tap. The order U < t ≤ h is asked outright: with no label nothing else gives it, and " +
		"above the depth of the known prefix the reading would pay for the digits modulo P as well. " +
		"With d = 0 the short frame admits no label and the bound is zero; with P = 1 nothing is " +
		"known beforehand. The power p^L of the short frame divides N, since L ≤ d and p^d divides N.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n L' m' n' N r P d:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h t U l u:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L', m', n', N, R, χ, r, e, k₁, k₂, I, a, h, 1, l, u)",
			"0 < P",
			"𝒥.prime ^ d ∣ N",
			"L ≤ d",
			"L ≤ L'",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ U",
			"U < t",
			"t ≤ h",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₁(i), n, I, a, «near»(t))",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₂(i), n, I, a, «far»(1, t))",
			"∀i s:num. " +
				"    i < r ∧ s < r ∧ 0 < k₁(i) ∧ e(s) = place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime * (l * U)",
			"∀i:num. i < r ⇒ t + &k₁(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / l ≤ h",
			"∀i:num. " +
				"    i < r ⇒ t + &k₂(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / (&𝒥.prime * l) ≤ h",
			"window_context(jet_system(𝒥), C)",
			"«value»(x)",
			"«value»(y)",
			"window_supplied(jet_system(𝒥), C, «prefix»(P, h), x)",
			"window_supplied(jet_system(𝒥), C, «prefix»(P, h), y)",
			"window_supplied(jet_system(𝒥), C, slot_jet_join(𝒥, L', m', R, χ, r, e, k₁, I, a, «near»(h)), x)",
			"window_supplied(jet_system(𝒥), C, slot_jet_join(𝒥, L', m', R, χ, r, e, k₂, I, a, «far»(1, h)), y)",
		},
		Conclusion: "ultra_below(jet_system(𝒥).filter, " +
			"    window_cost(jet_system(𝒥), " +
			"        C, " +
			"        «prefix»(P * 𝒥.prime ^ d, U), " +
			"        λz:prod(num, D). λw:(num → num). R(z).sub(x(z, w), y(z, w))), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        (U * (&nf_degree(𝒥.field) * &d * log(&𝒥.prime)) - «contact»(1)))",
		Abbrev: Abbrev{
			{Name: "digit cost", Text: "window_cost(jet_system(𝒥), " +
				"    C, " +
				"    λz:prod(num, D). " +
				"        probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(a + U)), " +
				"    λz:prod(num, D). λw:(num → num). " +
				"        Q(z).sub(arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₁(z, w)), " +
				"            arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₂(z, w))))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, LPrime, mPrime, nPrime, N, r, P, d *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k1, k2 *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a, h, t, U, l, u *Expr[Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		x, y *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		pair, positive, divides, shortWithinDigits, shortWithinWorking, distinct, nearOrders, simple, uNonneg, below, deep,
		shortNear, shortFar, saturated, nearRoom, farRoom, context, valueX, valueY, prefixX, prefixY, jetsX, jetsY Fact,
	) {
		working := arg.Conjuncts(
			arg.Unfolded(pair, SlotPairOnDef),
			"the frame is a frame of jets",
			"its field is Galois over the rationals",
			"and unramified at the prime of the frame",
			"the rings R code the integers of the field modulo N",
			"the power of the prime of the working frame divides N",
			"the sector is not empty",
			"the labels are elements of the Galois group of the field",
			"the band starts above zero",
			"and has positive length",
			"the near band of depth h is admissible in the working frame at the orders k₁",
			"and the far band at the orders k₂")
		frame, galois, unramified, modulus, workingDivides :=
			working[0], working[1], working[2], working[3], working[4]
		sector, labels, lPositive, lu := working[5], working[6], working[7], working[8]
		workingNear, workingFar := working[9], working[10]
		system := arg.Have(
			"the jet frame is a limit system",
			"probe_limit_system(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)))",
			By(frame, At(arithmetic_jet.JetFrameLimitSystem, H, 𝒥)))
		ultra := arg.Have(
			"its indices carry an ultrafilter",
			"ultra_on(jet_system(𝒥).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		host := arg.Have(
			"the field of the frame is a number field",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		prime := arg.Have(
			"the place of the frame lies over a prime",
			"nat_prime(𝒥.prime)",
			By(unramified, number_field_places.NfUnramifiedDef))
		primePositive := arg.Have(
			"which is positive",
			"0 < 𝒥.prime",
			ByArith(prime, At(nat_prime.PrimeAtLeastTwo, arg.Term("𝒥.prime"))))
		τ, rescaled := arg.UnpackAs[Fun[Nat, Real]](
			arg.Have(
				"the frame is a rescaled limit system",
				"∃τ:(num → real). rescaled_limit_system(H, 𝒥.prime, τ, 𝒥.filter, 𝒥.system)",
				By(frame, arithmetic_jet.JetFrameOnDef)))
		Q, ρ, quotient := arg.Obtain2As[Fun[Prod[Nat, D], RingOps[Nat]], Fun2[Prod[Nat, D], Complex, Nat]](
			"the integers of the field have a coding modulo p^d; the other "+
				"coding ArithmeticModulusExists gives, taken modulo 1, is not read",
			"∃Q:(prod(num, D) → ring_ops(num)). ∃ρ:(prod(num, D) → complex → num). "+
				"    arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, d, Q, ρ)",
			By(
				rescaled,
				galois,
				unramified,
				arithmetic_jet.JetSystemDef,
				At(
					ArithmeticModulusExists,
					H,
					arg.Term("𝒥.prime"),
					τ,
					arg.Term("𝒥.filter"),
					arg.Term("𝒥.system"),
					d,
					arg.Term("1"),
					arg.Term("𝒥.field"))))
		coding := arg.Have(
			"which is a coding of the integers modulo the integer p^d",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ d, Q, ρ)",
			By(quotient, ArithmeticQuotientModulus))
		digits := arg.Have(
			"the power of the short frame divides p^d, which divides N",
			"𝒥.prime ^ d ∣ N ∧ 𝒥.prime ^ L ∣ 𝒥.prime ^ d",
			By(divides, shortWithinDigits, At(nat_divides.PowDividesPow, arg.Term("𝒥.prime"), L, d)))
		tapsX := arg.Conjuncts(
			GroupPremises(
				frame,
				modulus,
				sector,
				context,
				valueX,
				prefixX,
				At(PrefixSuppliedTaps, H, 𝒥, N, P, R, χ, I, a, h, C, x)),
			"the contexts supply the tap of x at the floor",
			"and the tap of the residue of x modulo P at the height a + h")
		tapsY := arg.Conjuncts(
			GroupPremises(
				frame,
				modulus,
				sector,
				context,
				valueY,
				prefixY,
				At(PrefixSuppliedTaps, H, 𝒥, N, P, R, χ, I, a, h, C, y)),
			"the contexts supply the tap of y at the floor",
			"and the tap of the residue of y modulo P at the height a + h")
		tNonneg := arg.Have(
			"the depth t is not negative",
			"&0 ≤ t",
			ByArith(uNonneg, below))
		q1, splitX := arg.UnpackAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]](
			GroupPremises(
				frame,
				galois,
				unramified,
				modulus,
				workingDivides,
				positive,
				sector,
				labels,
				lPositive,
				lu,
				tNonneg,
				workingNear,
				nearRoom,
				context,
				valueX,
				prefixX,
				jetsX,
				At(
					PrefixQuotientExists, H, 𝒥, LPrime, mPrime, nPrime, N, r, P, R, χ, e, k1, I, a, h, t, l, u, C, x)),
			"q₁")
		partsX := arg.Conjuncts(
			splitX,
			"the quotient q₁ of x is a value",
			"tapped at the floor",
			"on a large set x is its residue modulo P plus P times q₁",
			"and q₁ carries the jets of depth t of the near band in the working frame")
		farBand := arg.Have(
			"the far band runs from p · l to p · u",
			"&0 < &𝒥.prime ^ 1 * l ∧ &𝒥.prime ^ 1 * l < &𝒥.prime ^ 1 * u",
			ByArith(primePositive, lPositive, lu))
		farBandRoom := arg.Have(
			"h exceeds t by each order of the far band times the "+
				"value of P over the lowest frequency of that band",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < r"},
				Conclusion: "t + " +
					"&k₂(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / (&𝒥.prime ^ 1 * l) ≤ " +
					"h",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				listed := b.Assume()
				b.Show(
					"the lowest frequency of the far band is p times that of the near band",
					ByArith(farRoom.At(i), listed))
			}))
		q2, splitY := arg.UnpackAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]](
			GroupPremises(
				frame,
				galois,
				unramified,
				modulus,
				workingDivides,
				positive,
				sector,
				labels,
				farBand,
				tNonneg,
				workingFar,
				farBandRoom,
				context,
				valueY,
				prefixY,
				jetsY,
				At(
					PrefixQuotientExists,
					H,
					𝒥,
					LPrime,
					mPrime,
					nPrime,
					N,
					r,
					P,
					R,
					χ,
					e,
					k2,
					I,
					a,
					h,
					t,
					arg.Term("&𝒥.prime ^ 1 * l"),
					arg.Term("&𝒥.prime ^ 1 * u"),
					C,
					y)),
			"q₂")
		partsY := arg.Conjuncts(
			splitY,
			"the quotient q₂ of y is a value",
			"tapped at the floor",
			"on a large set y is its residue modulo P plus P times q₂",
			"and q₂ carries the jets of depth t of the far band in the working frame")
		reducedX := arg.Conjuncts(
			GroupPremises(
				frame,
				modulus,
				quotient,
				digits,
				workingDivides,
				shortWithinDigits,
				shortWithinWorking,
				sector,
				deep,
				labels,
				shortNear,
				workingNear,
				context,
				partsX[0],
				partsX[3],
				At(
					PrefixJetsReduction,
					H,
					𝒥,
					L,
					m,
					n,
					LPrime,
					mPrime,
					nPrime,
					N,
					d,
					r,
					R,
					Q,
					χ,
					ρ,
					e,
					k1,
					I,
					a,
					t,
					h,
					arg.Term("momentum_range(I, 𝒥.scale * l, 𝒥.scale * u)"),
					C,
					q1)),
			"the reduction of q₁ modulo p^d is a value on the coding modulo p^d",
			"and carries the jets of depth t of the near band in the short frame")
		reducedY := arg.Conjuncts(
			GroupPremises(
				frame,
				modulus,
				quotient,
				digits,
				workingDivides,
				shortWithinDigits,
				shortWithinWorking,
				sector,
				deep,
				labels,
				shortFar,
				workingFar,
				context,
				partsY[0],
				partsY[3],
				At(
					PrefixJetsReduction,
					H,
					𝒥,
					L,
					m,
					n,
					LPrime,
					mPrime,
					nPrime,
					N,
					d,
					r,
					R,
					Q,
					χ,
					ρ,
					e,
					k2,
					I,
					a,
					t,
					h,
					arg.Term("momentum_range(I, 𝒥.scale * (&𝒥.prime ^ 1 * l), 𝒥.scale * (&𝒥.prime ^ 1 * u))"),
					C,
					q2)),
			"the reduction of q₂ modulo p^d is a value on the coding modulo p^d",
			"and carries the jets of depth t of the far band in the short frame")
		shortPair := arg.Have(
			"the short frame, the coding modulo p^d and the two bands "+
				"of depth t are the data of the jets of a pair of slots",
			"slot_pair_on(H, 𝒥, L, m, n, 𝒥.prime ^ d, Q, ρ, r, e, k₁, k₂, I, a, t, 1, l, u)",
			By(
				frame,
				galois,
				unramified,
				coding,
				digits,
				sector,
				labels,
				lPositive,
				lu,
				shortNear,
				shortFar,
				SlotPairOnDef))
		discount := arg.Have(
			"the tap of the difference of the reductions costs at most U times "+
				"the logarithm of the order of the coding ring, less the contact",
			"ultra_below(jet_system(𝒥).filter, "+
				"    «digit cost», "+
				"    λz:prod(num, D). "+
				"        sector_width(I, {depth_site(&1)}) * (U * log(&card(Q(z).carrier)) - «contact»(1)))",
			By(
				shortPair,
				distinct,
				nearOrders,
				simple,
				uNonneg,
				below,
				saturated,
				context,
				reducedX[0],
				reducedY[0],
				reducedX[1],
				reducedY[1],
				At(
					SlotDifferenceDiscount,
					H,
					𝒥,
					L,
					m,
					n,
					arg.Term("𝒥.prime ^ d"),
					r,
					Q,
					ρ,
					e,
					k1,
					k2,
					I,
					a,
					t,
					U,
					l,
					u,
					C,
					arg.Term("λz:prod(num, D). λw:(num → num). arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₁(z, w))"),
					arg.Term("λz:prod(num, D). λw:(num → num). arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₂(z, w))"))))
		UBelowH := arg.Have(
			"the depth U is below h",
			"U ≤ h",
			ByArith(below, deep))
		modulusCost := arg.Have(
			"the prefix of modulus P · p^d on the difference of the values "+
				"costs at most that tap, the residues modulo P being tapped through U",
			"ultra_below(jet_system(𝒥).filter, "+
				"    window_cost(jet_system(𝒥), "+
				"        C, "+
				"        «prefix»(P * 𝒥.prime ^ d, U), "+
				"        λz:prod(num, D). λw:(num → num). R(z).sub(x(z, w), y(z, w))), "+
				"    «digit cost»)",
			By(
				frame,
				modulus,
				quotient,
				sector,
				UBelowH,
				context,
				valueX,
				valueY,
				partsX[0],
				partsY[0],
				tapsX[0],
				tapsY[0],
				tapsX[1],
				tapsY[1],
				partsX[2],
				partsY[2],
				At(PrefixModulusCost, H, 𝒥, N, P, d, R, Q, χ, ρ, I, a, h, U, C, x, y, q1, q2)))
		positivePower := arg.Have(
			"the modulus p^d is positive",
			"0 < 𝒥.prime ^ d",
			ByArith(primePositive))
		orders := arg.Have(
			"a coding of the integers of the field modulo p^d has (p^d)^deg elements",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"ring_homomorphism(nf_integers(𝒥.field), Q(z), ρ(z))",
					"image(ρ(z), nf_integers(𝒥.field).carrier) = Q(z).carrier",
					"∀c:complex. " +
						"    c ∈ nf_integers(𝒥.field).carrier ⇒ " +
						"    (ρ(z, c) = Q(z).zero ⇔ " +
						"        ∃s:complex. s ∈ nf_integers(𝒥.field).carrier ∧ c = complex_of_real(&(𝒥.prime ^ d)) * s)",
				},
				Conclusion: "card(Q(z).carrier) = (𝒥.prime ^ d) ^ nf_degree(𝒥.field)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				coded := b.Assume()
				b.Show(
					"the integers modulo a positive integer m have m to the degree elements",
					By(
						host,
						positivePower,
						coded,
						At(
							number_field_places.IntegersModuloCard,
							b.Term("𝒥.field"),
							b.Term("𝒥.prime ^ d"),
							b.Term("Q(z)"),
							b.Term("ρ(z)"))))
			}))
		large := arg.Have(
			"so on a large set the ring of the coding has (p^d)^deg elements",
			"{z:prod(num, D) | card(Q(z).carrier) = (𝒥.prime ^ d) ^ nf_degree(𝒥.field)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				coding,
				arg.Have(
					"the indices that carry a coding modulo p^d are among them",
					"{z:prod(num, D) | "+
						"    ring_homomorphism(nf_integers(𝒥.field), Q(z), ρ(z)) ∧ "+
						"    finite(Q(z).carrier) ∧ "+
						"    image(ρ(z), nf_integers(𝒥.field).carrier) = Q(z).carrier ∧ "+
						"    (∀c:complex. "+
						"        c ∈ nf_integers(𝒥.field).carrier ⇒ "+
						"        (ρ(z, c) = Q(z).zero ⇔ "+
						"            ∃s:complex. "+
						"                s ∈ nf_integers(𝒥.field).carrier ∧ c = complex_of_real(&(𝒥.prime ^ d)) * s))} ⊆ "+
						"{z:prod(num, D) | card(Q(z).carrier) = (𝒥.prime ^ d) ^ nf_degree(𝒥.field)}",
					BySets(orders)),
				ArithmeticModulusDef,
				ultrafilter.UltraOnDef))
		logOrder := arg.Have(
			"the logarithm of that order is the degree times d · log p",
			"log(&((𝒥.prime ^ d) ^ nf_degree(𝒥.field))) = &nf_degree(𝒥.field) * &d * log(&𝒥.prime)",
			Simp(Rev(real_pow.OfNumPow), Fwd(real_pow.PowPow)),
			ByArith(
				primePositive,
				At(real_exp_log.LogPow, arg.Term("&𝒥.prime"), arg.Term("d * nf_degree(𝒥.field)"))))
		agree := arg.Have(
			"so on a large set the bound of the discount is U "+
				"times the capacity of the d new digits less the contact",
			"{z:prod(num, D) | "+
				"    sector_width(I, {depth_site(&1)}) * (U * log(&card(Q(z).carrier)) - «contact»(1)) = "+
				"    sector_width(I, {depth_site(&1)}) * "+
				"    (U * (&nf_degree(𝒥.field) * &d * log(&𝒥.prime)) - «contact»(1))} ∈ "+
				"jet_system(𝒥).filter",
			By(
				ultra,
				large,
				arg.Have(
					"where the order is (p^d)^deg the two bounds agree",
					"{z:prod(num, D) | card(Q(z).carrier) = (𝒥.prime ^ d) ^ nf_degree(𝒥.field)} ⊆ "+
						"{z:prod(num, D) | "+
						"    sector_width(I, {depth_site(&1)}) * (U * log(&card(Q(z).carrier)) - «contact»(1)) = "+
						"    sector_width(I, {depth_site(&1)}) * "+
						"    (U * (&nf_degree(𝒥.field) * &d * log(&𝒥.prime)) - «contact»(1))}",
					BySets(logOrder)),
				ultrafilter.UltraOnDef))
		bounded := arg.Have(
			"the tap of the difference of the reductions costs at most "+
				"U times the capacity of the new digits less the contact",
			"ultra_below(jet_system(𝒥).filter, "+
				"    «digit cost», "+
				"    λz:prod(num, D). "+
				"        sector_width(I, {depth_site(&1)}) * "+
				"        (U * (&nf_degree(𝒥.field) * &d * log(&𝒥.prime)) - «contact»(1)))",
			By(ultra, discount, agree, probe_limit.UltraBelowTransfer))
		arg.Show(
			"so the prefix of modulus P · p^d on the difference of the values costs at most that bound",
			By(ultra, modulusCost, bounded, probe_limit.UltraBelowTransitive))
	}),
})}
