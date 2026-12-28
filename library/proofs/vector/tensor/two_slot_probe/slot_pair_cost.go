// slot_pair_cost.go — the capacity the jets of two aligned bands add to the
// taps of the constraint rows on a triple of integers at an unramified place:
// for each order the depth above the tap times the logarithmic width, less the
// overlap of each slot with the multiplier and the contact of each pair of
// labels on one component.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotPairRowColength — at one frequency, on one component carrying a slot of each input, the
// classes the corrections of the constraint rows give leave the two-slot colength: the sum of the two
// slots cut by the bracket of z and by P, plus the contact cut at the value of w. The classes are the
// corrections h·(D + b·N), h the multiplier P·[z] and b the bracket [w] (SlotPairCorrectionImage), so
// their quotient is the cokernel of two slots, whose length is the colength (SlotPairColength).
var SlotPairRowColength = slotPairRowColengthThm{family.Add(registry.ProofEntry{
	Name: "SlotPairRowColength",
	Key:  "prop_9ea2beac97105efb",
	Reading: "For a valuation ring above p, j ≥ 1, P ≥ 1 and nonzero elements z and w of its tilt, " +
		"take the pairs of rows P · ([z · w] · c₁ + [z] · c₃) and P · ([z · w] · c₂ + [z] · c₃) over " +
		"the Witt vectors c₁, c₂ and c₃ of the tilt. Their classes in the module of two slots, of order " +
		"one at the shift 0 and of order m at the shift j, leave a quotient of finite length: (1 + m) " +
		"times the value of z, plus (1 + m / p^j) times the value of P, plus the lesser of m · log p / " +
		"p^j and the value of w. The constraint rows at one frequency v are the case of z of value v · " +
		"t and w of value v · (U − t), where beyond the saturation the last term is the full contact.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P:num. ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < j",
			"0 < P",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"w ∈ tilt_ring(p, O).carrier",
			"w ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "tilt_finite_length(p, " +
			"    O, " +
			"    quotient_module(slot_pair_module(p, O, j, m), «classes»)) ∧ " +
			"tilt_length(p, O, quotient_module(slot_pair_module(p, O, j, m), «classes»)) = " +
			"(&1 + &m) * tilt_value(p, O, z) + " +
			"(&1 + &m / &p ^ j) * place_value(p, O, &P) + " +
			"min(&m * log(&p) / &p ^ j, tilt_value(p, O, w))",
		Abbrev: Abbrev{
			{Name: "row", Text: "λd:(num → num → set(complex)). λf:(num → num → set(complex)). " +
				"    tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"        tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul( " +
				"                witt_teichmuller(tilt_ring(p, O), tilt_ring(p, O).mul(z, w)), d), " +
				"            tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), f)))"},
			{Name: "classes", Text: "{slot_pair_class(p, O, j, m, «row»(c₁, c₃), «row»(c₂, c₃)) | " +
				"    c₁:(num → num → set(complex)), " +
				"    c₂:(num → num → set(complex)), " +
				"    c₃:(num → num → set(complex)) | " +
				"    c₁ ∈ tilt_witt_ring(p, O).carrier ∧ " +
				"    c₂ ∈ tilt_witt_ring(p, O).carrier ∧ " +
				"    c₃ ∈ tilt_witt_ring(p, O).carrier}"},
			{Name: "multiplier", Text: "tilt_witt_ring(p, O).mul( " +
				"    integer_map(tilt_witt_ring(p, O), int_of_num(P)), witt_teichmuller(tilt_ring(p, O), z))"},
			{Name: "bracket", Text: "witt_teichmuller(tilt_ring(p, O), w)"},
		},
	}, func(
		a *Argument,
		p *Expr[Nat],
		O *Expr[Set[Complex]],
		j, m, P *Expr[Nat],
		z, w *Arrow[Nat, Set[Complex]],
		valuation, shift, prefix, zIn, zNonzero, wIn, wNonzero Fact,
	) {
		corrections := a.Have(
			"the classes of the rows are the corrections h·(D + "+
				"b·N), h the multiplier P·[z] and b the bracket [w]",
			"«classes» = slot_pair_corrections(p, O, j, m, «multiplier», «bracket»)",
			By(valuation, zIn, wIn, SlotPairCorrectionImage))
		cokernel := a.Have(
			"so the module of two slots modulo them is the cokernel of two slots",
			"quotient_module(slot_pair_module(p, O, j, m), «classes») = "+
				"slot_pair_cokernel(p, O, j, m, «multiplier», «bracket»)",
			By(corrections, two_slot_length.SlotPairCokernelDef))
		a.Show(
			"whose length is the two-slot colength",
			cokernel.Rw(),
			By(valuation, shift, prefix, zIn, zNonzero, wIn, wNonzero, two_slot_length.SlotPairColength))
	}),
})}

// SlotPairScaledCapacity — the jets of the two aligned bands, read on the first two inputs of a
// triple and pulled by multiplication by P, are a probe in the limit whose capacity is the depth
// times the logarithmic width for each order, less the overlap of each slot with P: the pull by P
// passes through the reading of the pair, whose capacity is the sum of the two, and each slot loses
// its overlap with the prefix.
var SlotPairScaledCapacity = slotPairScaledCapacityThm{family.Add(registry.ProofEntry{
	Name: "SlotPairScaledCapacity",
	Key:  "prop_4aa87ffb5641f46f",
	Deps: []registry.EntryLike{
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbePullCompose,
		probe_lattice.ProbeOrderSupply,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullReading,
		cone_probe.ProbeCostCongruence,
		probe_lattice.ProbeCapacityDefect,
		probe_lattice.ProbeDefectTriangle,
		group_homomorphism.PowerHomomorphism,
		group_homomorphism.MapPow,
		ArithmeticTupleGroup,
		TuplePairReadingCapacity,
		SlotBandCapacity,
		SlotPrefixOverlap,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u)",
			"0 < P",
			"injective_on({i:num | i < r}, e)",
			"u ≤ &𝒥.prime * l",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < " +
				"l * h",
		},
		Conclusion: "probe_limit_on(jet_system(𝒥).filter, " +
			"    window_field(jet_system(𝒥)), " +
			"    window_valuation(jet_system(𝒥)), " +
			"    λz:prod(num, D). arithmetic_tuple_group(R(z), 3), " +
			"    λz:prod(num, D). I, " +
			"    «scaled») ∧ " +
			"ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), «scaled», depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        (h * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) - " +
			"            place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
			"            (&1 / l - &1 / u) * " +
			"            (Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j))))",
	},
		"The scaled jets are the pull along multiplication by P of the reading of the two slots on the "+
			"first two coordinates of the triples. Multiplication by P is a homomorphism of the triples and "+
			"of the ring (PowerHomomorphism), and each coordinate commutes with it on the triples (MapPow "+
			"with ArithmeticTupleGroup). The pull commutes with joins (ProbePullJoin) and a pull of a pull "+
			"is the pull along the composite (ProbePullCompose), so the scaled jets are, up to probes below "+
			"each other, the reading of the two slots pulled by P. The two composites agree on the triples "+
			"and not off them, which asks that pulls along maps agreeing on the carrier be below each "+
			"other: by ProbeOrderSupply and ProbePullReading, the floor tap being below every pull "+
			"(ProbePullOn), and the supply of a probe at two functions that agree on the assignments being "+
			"the same (ProbeSuppliedDef with ProbeCostCongruence on each extension). Probes below each "+
			"other and above the floor tap have one capacity (ProbeCapacityDefect with ProbeDefectTriangle "+
			"both ways). The floor tap is below each pulled slot at every index (ProbePullOn), so "+
			"TuplePairReadingCapacity applies on the large set where the codings are finite commutative "+
			"rings and the jets of each slot are probes (SlotBandCapacity): the capacity is the sum of "+
			"those of the pulled slots, and the class of a sum is the sum of the classes. Each pulled slot "+
			"has the capacity of SlotPrefixOverlap: at the band from l to u for the first input, and at the "+
			"band from p^j · l to p^j · u for the second, which is «far»(j, h) and is simple because u ≤ p "+
			"· l. The value of P at the place is not negative and the orders are not, so the one depth "+
			"hypothesis gives the depth condition of each band; the logarithmic width of the far band is "+
			"that of the near band, and its mass of reciprocal frequency is that of the near band over p^j."),
})}

// SlotPairScaledMeet — the meet of the taps of the constraint rows with the jets of two aligned
// bands scaled by P, and their meet with the unscaled jets of depth U, have capacities of one class.
var SlotPairScaledMeet = slotPairScaledMeetThm{family.Add(registry.ProofEntry{
	Name: "SlotPairScaledMeet",
	Key:  "prop_26ccf37385caf2f2",
	Reading: "The meet of the taps with the scaled jets, and the meet with the jets of depth " +
		"U read on the same pair of inputs, have one capacity in the limit. The depth hypothesis " +
		"is load-bearing: it puts the scaled jets above the jets of depth U on each band, and it " +
		"makes the depth h less the value of P over the frequency, to which the scaled jets read " +
		"each slot, at least U, so that the taps add nothing to the scaled jets beyond the jets " +
		"of depth U. With no label both meets are the tap at the floor and both capacities are " +
		"zero. No distinctness of the labels, no bound on the orders and no saturation is asked.",
	Deps: []registry.EntryLike{
		SlotPrefixSupply,
		ArithmeticTupleGroup,
		ArithmeticJetModulus,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbePullCompose,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbeContraction,
		probe_lattice.ProbeCapacityValuation,
		probe_lattice.ProbeCapacityDefect,
		probe_limit.ProbeLimitMeetLattice,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittColumnLattice,
		TupleDifferenceTapsCapacity,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U t l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u)",
			"0 < P",
			"&0 ≤ t",
			"t ≤ U",
			"U ≤ h",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < " +
				"l * (h - U)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        window_meet(jet_system(𝒥), «taps», «scaled»), " +
			"        depth_site(a)), " +
			"    window_capacity(jet_system(𝒥), " +
			"        window_meet(jet_system(𝒥), «taps», «pair jets»(j, U)), " +
			"        depth_site(a)))",
	},
		"The taps meet the jets scaled by P in what they meet of the jets of depth U, so the two meets "+
			"have capacities of one class. (i) The jets of depth U are below the scaled jets: for each input "+
			"the pull by P of the jets of depth h is above the jets of depth U (SlotPrefixSupply; the depth "+
			"hypothesis gives the condition of each band, the far band's lowest frequency being p^j · l), "+
			"and the comparison passes through the two coordinates of the triples and the join "+
			"(ArithmeticTupleGroup, ProbePullJoin, ProbePullCompose, ProbePullContracts), so the meet of the "+
			"taps with the jets of depth U is below the meet with the scaled jets (ProbeLimitMeetLattice). "+
			"(ii) Conversely the taps add nothing to the supply of the scaled jets beyond the jets of depth "+
			"U: the taps read the two differences to the depth U and the common input to the depth t, the "+
			"scaled jets read the first two inputs modulo their slots to the depth h less the value of P "+
			"over the frequency, which is at least U by the depth hypothesis, and on the frame of the "+
			"integers modulo p^L (ArithmeticJetModulus, WittColumnLiteral, WittColumnLattice) the kernel of "+
			"the jets of depth U is the sum of a part the taps do not see, the multiples of the bracket of "+
			"the energy of U on the first two coordinates, and a part the scaled jets do not see, the slots "+
			"and the third coordinate. So the directed defect of the scaled jets given the join of the taps "+
			"with the jets of depth U is their defect given the jets of depth U alone (ProbeContraction), "+
			"and the valuation identity for the capacity (ProbeCapacityValuation, ProbeCapacityDefect) "+
			"applied to the two joins and the two meets gives the equality of the capacities of the meets; "+
			"the identity asks the taps to be a probe, which they are because 0 ≤ t ≤ U puts their heights a "+
			"+ U and a + t at or above the floor (TupleDifferenceTapsCapacity)."),
})}

// SlotPairDepthMeet — the meet of the taps of the constraint rows at the depths U and t with the
// jets of depth U of two aligned bands has, as a class, the capacity t times the logarithmic width
// for each order plus the full contact of the pairs of labels on one component.
var SlotPairDepthMeet = slotPairDepthMeetThm{family.Add(registry.ProofEntry{
	Name: "SlotPairDepthMeet",
	Key:  "prop_b790c84877580422",
	Reading: "The taps at the depths U and t meet the jets of depth U of the two aligned bands " +
		"in t times the logarithmic width for each order plus the full contact. At each frequency v " +
		"of the band the taps leave, of the slots of a near label of order one and of its far " +
		"partner, the two-slot colength with no multiplier, (1 + m) · v · t + min(m · log p / p^j, v " +
		"· (U − t)), and of a slot without partner v · t times its order; the saturation hypothesis, " +
		"read at the lowest frequency l, makes the minimum the contact at every frequency. The " +
		"windows of depth h ≥ U are admissible, which makes the frame long enough for the depth U. " +
		"Near orders at most one and distinct labels are what the module of two slots reads; with no " +
		"label the capacity is zero, and at t = U the saturation leaves no contact.",
	Deps: []registry.EntryLike{
		ArithmeticModulusExists,
		ArithmeticJetModulus,
		probe_limit.ProbeLimitPullSurjective,
		probe_lattice.ProbeTransferGreatest,
		arithmetic_jet.ArithmeticJetPrecision,
		arithmetic_jet.ArithmeticJetAlignment,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittColumnPull,
		arithmetic_jet.WittColumnLattice,
		arithmetic_jet.WittColumnCapacity,
		arithmetic_jet.WittColumnPieces,
		arithmetic_jet.WittColumnMonotone,
		SlotPairRowColength,
		two_slot_length.SlotPairDistinctComponents,
		two_slot_length.SlotPrefixLength,
		two_slot_length.SlotPairSaturated,
		two_slot_length.SlotPairEnergyLength,
		momentum_profile.WindowFrequencyMasses,
		probe_limit.UltraClassOrder,
		probe_limit.UltraClassBounded,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U t l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u)",
			"0 < j",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ t",
			"t ≤ U",
			"U ≤ h",
			"∀i s:num. " +
				"    i < r ∧ " +
				"    s < r ∧ " +
				"    0 < k₁(i) ∧ " +
				"    e(s) = permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), j) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime ^ j * (l * (U - t))",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        window_meet(jet_system(𝒥), «taps», «pair jets»(j, U)), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        (t * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) + «contact»(j)))",
	},
		"The proof computes the length the taps take from the jets of depth U frequency by frequency, "+
			"on the integers modulo p^L; no multiplier P enters. (1) Change of modulus: the jets on the "+
			"coding R modulo N are the pulls, along the reduction, of the jets on a coding Q modulo p^L "+
			"(ArithmeticModulusExists, ArithmeticJetModulus); the taps on the triples of R meet a probe "+
			"pulled from Q in the pull of the meet of the taps on the triples of Q with it, the reduction "+
			"killing what the pulled probe does not see (ProbeTransferGreatest), and the pull along the "+
			"reduction, which is onto, keeps the capacity (ProbeLimitPullSurjective). (2) The far jets "+
			"aligned: ArithmeticJetPrecision between the root indices m and m + j, then "+
			"ArithmeticJetAlignment: the far jet at the label e(s) is the jet at the shift j, on the "+
			"component of the label Fr^(-j) ∘ e(s), of the window of depth U on the near band. (3) Column "+
			"probes: along arithmetic_frame_map at all the labels of the group the three taps are masters "+
			"of constant depth and the jets are corrected windows (WittColumnLiteral, WittColumnPull), so "+
			"the meet is the column probe of the columns of both put together (WittColumnLattice). (4) At "+
			"one energy x the cokernel splits over the labels: a near label e(i) of order one and the far "+
			"label e(s) that the power j of the Frobenius carries it to lie on one component and leave "+
			"the two-slot colength of SlotPairRowColength with P = 1 (the value of the integer 1 at the "+
			"place is zero): the module of two slots modulo the corrections [z] · (D + [w] · N), z the "+
			"bracket of the energy of t and w that of the energy of U − t, of length (1 + m) times the "+
			"energy of t plus min(m · log p / p^j, the energy of U − t); a label with no partner on its "+
			"component leaves one slot cut by [z] (SlotPrefixLength), labels on different components have "+
			"no cross term (SlotPairDistinctComponents), and SlotPairSaturated turns the saturation "+
			"hypothesis into the minimum being its first argument at every frequency of the band. (5) "+
			"From slabs to the rectangle: WittColumnCapacity on each slab of constant energy, "+
			"WittColumnPieces over disjoint slabs, WittColumnMonotone for the error of the Riemann sum, "+
			"which tends to zero with the mesh, and the classes along the ultrafilter are totally ordered "+
			"and a bounded class is its limit (UltraClassOrder, UltraClassBounded). (6) The truncation at "+
			"p^L is without effect: the energies of the windows of depth h stay within the frame bound, "+
			"and so do those of depth U ≤ h (SlotPairEnergyLength). (7) Divided by the frequency and "+
			"integrated against dv / v, the terms in t are t times the logarithmic width for each order "+
			"and the contact term is the mass of reciprocal frequency (WindowFrequencyMasses)."),
})}

// SlotPairTapMeet — the taps of the constraint rows and the scaled jets of the two aligned bands
// share, in the limit, the depth t of the tap on the common input times the logarithmic width for
// each order, plus the full contact of the pairs of labels on one component. The multiplier P drops
// out first: under the depth hypothesis the taps meet the scaled jets in what they meet of the
// unscaled jets of depth U (SlotPairScaledMeet), and that meet has the length of the two-slot
// colength at each frequency, integrated against dv / v (SlotPairDepthMeet).
var SlotPairTapMeet = slotPairTapMeetThm{family.Add(registry.ProofEntry{
	Name: "SlotPairTapMeet",
	Key:  "prop_7a2f69fb4856f3d6",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U t l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u)",
			"0 < P",
			"0 < j",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ t",
			"t ≤ U",
			"U ≤ h",
			"∀i s:num. " +
				"    i < r ∧ " +
				"    s < r ∧ " +
				"    0 < k₁(i) ∧ " +
				"    e(s) = permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), j) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime ^ j * (l * (U - t))",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < " +
				"l * (h - U)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        window_meet(jet_system(𝒥), «taps», «scaled»), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        (t * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) + «contact»(j)))",
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, N, r, j, P *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k1, k2 *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a, h, U, t, l, u *Expr[Real],
		pair, positiveP, positiveJ, injective, nearOrders, simple, nonnegT, tBelowU, uBelowH, saturation, depth Fact,
	) {
		reduced := arg.Have(
			"the taps meet the scaled jets in what they meet of the jets of depth U",
			"ultra_equal(jet_system(𝒥).filter, "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a)), "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «pair jets»(j, U)), "+
				"        depth_site(a)))",
			By(pair, positiveP, nonnegT, tBelowU, uBelowH, depth, SlotPairScaledMeet))
		shared := arg.Have(
			"which is t times the logarithmic width for each order plus the full contact",
			"ultra_equal(jet_system(𝒥).filter, "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «pair jets»(j, U)), "+
				"        depth_site(a)), "+
				"    λz:prod(num, D). "+
				"        sector_width(I, {depth_site(&1)}) * "+
				"        (t * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) + «contact»(j)))",
			By(
				pair,
				positiveJ,
				injective,
				nearOrders,
				simple,
				nonnegT,
				tBelowU,
				uBelowH,
				saturation,
				SlotPairDepthMeet))
		frame := arg.Have(
			"the frame of the pair is a frame of jets",
			"jet_frame_on(H, 𝒥)",
			By(pair, SlotPairOnDef))
		ultra := arg.Have(
			"the filter of the frame is an ultrafilter",
			"ultra_on(jet_system(𝒥).filter)",
			By(frame, arithmetic_jet.JetFrameLimitSystem, probe_limit.ProbeLimitSystemDef))
		arg.Show(
			"so the two classes compose",
			By(ultra, reduced, shared, probe_limit.UltraEqualTransitive))
	}),
})}

// SlotPairConditionalCost — the capacity the jets of two aligned bands, scaled by P, add to the
// taps of the constraint rows: the depth above the tap on the common input times the logarithmic
// width for each order, less the overlap of each slot with P and the full contact. On a large set
// of the ultrafilter the capacities of the join and of the meet of two probes sum to theirs, so the
// jets add what they do not share with the taps: the capacity of the scaled jets
// (SlotPairScaledCapacity) less that of their meet with the taps (SlotPairTapMeet).
var SlotPairConditionalCost = slotPairConditionalCostThm{family.Add(registry.ProofEntry{
	Name: "SlotPairConditionalCost",
	Key:  "prop_a92b2c67cfc81b0c",
	Reading: "The cost of adding the jets of two aligned bands to the taps of the constraint " +
		"rows. On triples of integers modulo a multiple of p^L, at an unramified place, read on " +
		"the first input jets of orders at most one on a simple band and on the second jets of " +
		"any orders on the band p^j times higher, j ≥ 1, both multiplied by P, at a depth h; tap " +
		"the two differences with the third input at the depth U and the third input at the depth " +
		"t. Beyond the saturation of the contact and for h large against the value of P, the " +
		"capacity the jets add to the taps is (h − t) times the logarithmic width for each order, " +
		"less the overlap of each slot with P, less the full contact log p / p^j times the mass " +
		"of reciprocal frequency for each pair of a label of the first input and a label of the " +
		"second on one component, the second being the first followed by the power j of the " +
		"Frobenius. Labels on different components, and a band read alone, contribute no contact.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U t l u:real.",
		Hypotheses: []string{
			"slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u)",
			"0 < P",
			"0 < j",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ t",
			"t ≤ U",
			"U ≤ h",
			"∀i s:num. " +
				"    i < r ∧ " +
				"    s < r ∧ " +
				"    0 < k₁(i) ∧ " +
				"    e(s) = permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), j) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime ^ j * (l * (U - t))",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < " +
				"l * (h - U)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        window_capacity(jet_system(𝒥), " +
			"            window_join(jet_system(𝒥), «taps», «scaled»), " +
			"            depth_site(a), " +
			"            z) - " +
			"        window_capacity(jet_system(𝒥), «taps», depth_site(a), z), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        ((h - t) * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) - " +
			"            place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
			"            (&1 / l - &1 / u) * " +
			"            (Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) - " +
			"            «contact»(j)))",
		Abbrev: Abbrev{
			{Name: "alone", Text: "λz:prod(num, D). " +
				"    sector_width(I, {depth_site(&1)}) * " +
				"    (h * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) - " +
				"        place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"        (&1 / l - &1 / u) * " +
				"        (Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)))"},
			{Name: "shared", Text: "λz:prod(num, D). " +
				"    sector_width(I, {depth_site(&1)}) * " +
				"    (t * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) + «contact»(j))"},
			{Name: "cost", Text: "λz:prod(num, D). " +
				"    sector_width(I, {depth_site(&1)}) * " +
				"    ((h - t) * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) - " +
				"        place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"        (&1 / l - &1 / u) * " +
				"        (Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) - " +
				"        «contact»(j))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, N, r, j, P *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k1, k2 *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a, h, U, t, l, u *Expr[Real],
		pair, positiveP, positiveJ, injective, nearOrders, simple, nonnegT, tBelowU, uBelowH, saturation, depth Fact,
	) {
		data := arg.Conjuncts(
			arg.Have(
				"the pair holds a frame of jets, a coding of its integers modulo N, a sector and a band above zero",
				"jet_frame_on(H, 𝒥) ∧ "+
					"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ) ∧ "+
					"fst(I) < snd(I) ∧ "+
					"&0 < l",
				By(pair, SlotPairOnDef)),
			"the frame is a frame of jets",
			"the rings code the integers of its field modulo N",
			"the sector is not empty",
			"the band starts above zero")
		frame, modulus, sector, positiveL := data[0], data[1], data[2], data[3]
		deep := arg.Have(
			"the value of P, counted with the orders, is below l · h",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * "+
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < "+
				"l * h",
			ByArith(depth, nonnegT, tBelowU, positiveL))
		scaled := arg.Have(
			"the scaled jets are a probe in the limit, of capacity h times "+
				"the width for each order less the overlap of each slot with P",
			"probe_limit_on(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    λz:prod(num, D). arithmetic_tuple_group(R(z), 3), "+
				"    λz:prod(num, D). I, "+
				"    «scaled») ∧ "+
				"ultra_equal(jet_system(𝒥).filter, "+
				"    window_capacity(jet_system(𝒥), «scaled», depth_site(a)), "+
				"    «alone»)",
			By(pair, positiveP, injective, simple, deep, SlotPairScaledCapacity))
		meet := arg.Have(
			"the taps and the scaled jets share t times the "+
				"logarithmic width for each order and the full contact",
			"ultra_equal(jet_system(𝒥).filter, "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a)), "+
				"    «shared»)",
			By(
				pair,
				positiveP,
				positiveJ,
				injective,
				nearOrders,
				simple,
				nonnegT,
				tBelowU,
				uBelowH,
				saturation,
				depth,
				SlotPairTapMeet))
		limit := arg.Have(
			"the filter of the frame is an ultrafilter, on a "+
				"large set of which the price is a tensor functional",
			"ultra_on(jet_system(𝒥).filter) ∧ "+
				"{z:prod(num, D) | "+
				"    tensor_functional(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        window_price(jet_system(𝒥), z))} ∈ "+
				"jet_system(𝒥).filter",
			By(frame, arithmetic_jet.JetFrameLimitSystem, probe_limit.ProbeLimitSystemDef))
		heights := arg.Have(
			"the heights of the taps are at or above the floor",
			"a ≤ a + U ∧ a ≤ a + t",
			ByArith(nonnegT, tBelowU))
		valuation := arg.Have(
			"where the codings are finite commutative rings and the scaled jets "+
				"are a probe, the jets add to the taps what they do not share with them",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"tensor_functional(window_field(jet_system(𝒥), z), " +
						"    window_valuation(jet_system(𝒥), z), " +
						"    window_price(jet_system(𝒥), z))",
					"comm_ring_on(R(z))",
					"finite(R(z).carrier)",
					"probe_on(window_field(jet_system(𝒥), z), " +
						"    window_valuation(jet_system(𝒥), z), " +
						"    arithmetic_tuple_group(R(z), 3), " +
						"    I, " +
						"    «scaled»(z))",
				},
				Conclusion: "window_capacity(jet_system(𝒥), " +
					"    window_join(jet_system(𝒥), «taps», «scaled»), " +
					"    depth_site(a), " +
					"    z) - " +
					"window_capacity(jet_system(𝒥), «taps», depth_site(a), z) = " +
					"window_capacity(jet_system(𝒥), «scaled», depth_site(a), z) - " +
					"window_capacity(jet_system(𝒥), window_meet(jet_system(𝒥), «taps», «scaled»), depth_site(a), z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				parts := b.Conjuncts(
					b.Assume(),
					"the price is a tensor functional",
					"the coding is a commutative ring",
					"and a finite one",
					"the scaled jets are a probe")
				functional, ring, finiteRing, scaledProbe := parts[0], parts[1], parts[2], parts[3]
				taps := b.Have(
					"the taps are a probe on the triples",
					"probe_on(window_field(jet_system(𝒥), z), "+
						"    window_valuation(jet_system(𝒥), z), "+
						"    arithmetic_tuple_group(R(z), 3), "+
						"    I, "+
						"    «taps»(z))",
					By(functional, ring, finiteRing, sector, heights, TupleDifferenceTapsCapacity))
				lattice := b.Have(
					"the capacities of the join and of the meet sum to those of the taps and the scaled jets",
					"probe_capacity(window_field(jet_system(𝒥), z), "+
						"    window_price(jet_system(𝒥), z), "+
						"    probe_join(window_field(jet_system(𝒥), z), «taps»(z), «scaled»(z)), "+
						"    depth_site(a)) + "+
						"probe_capacity(window_field(jet_system(𝒥), z), "+
						"    window_price(jet_system(𝒥), z), "+
						"    probe_meet(window_field(jet_system(𝒥), z), «taps»(z), «scaled»(z)), "+
						"    depth_site(a)) = "+
						"probe_capacity(window_field(jet_system(𝒥), z), "+
						"    window_price(jet_system(𝒥), z), "+
						"    «taps»(z), "+
						"    depth_site(a)) + "+
						"probe_capacity(window_field(jet_system(𝒥), z), "+
						"    window_price(jet_system(𝒥), z), "+
						"    «scaled»(z), "+
						"    depth_site(a))",
					By(functional, taps, scaledProbe, probe_lattice.ProbeCapacityValuation))
				b.Show(
					"read at z, the capacities of the windows are those of the probes",
					Simp(
						Fwd(tensor_window.WindowCapacityDef),
						Fwd(tensor_window.WindowJoinDef),
						Fwd(tensor_window.WindowMeetDef)),
					lattice.Simp(Fwd(tensor_window.WindowCapacityDef)),
					ByArith(lattice))
			}))
		rings := arg.Have(
			"on a large set the codings are finite commutative rings",
			"{z:prod(num, D) | comm_ring_on(R(z)) ∧ finite(R(z).carrier)} ∈ jet_system(𝒥).filter",
			By(
				limit,
				modulus,
				ArithmeticModulusGroups.At(
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[FieldOps[Complex]]("𝒥.field"),
					N,
					R,
					χ),
				arg.Have(
					"an index whose ring is finite and commutative with a finite "+
						"abelian additive group carries a finite commutative ring",
					"{z:prod(num, D) | "+
						"    comm_ring_on(R(z)) ∧ "+
						"    finite(R(z).carrier) ∧ "+
						"    abelian_group_on(additive_group(R(z))) ∧ "+
						"    finite(additive_group(R(z)).carrier)} ⊆ "+
						"{z:prod(num, D) | comm_ring_on(R(z)) ∧ finite(R(z).carrier)}",
					BySets()),
				ultrafilter.UltraOnDef))
		probes := arg.Have(
			"on a large set the scaled jets are a probe",
			"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        arithmetic_tuple_group(R(z), 3), "+
				"        I, "+
				"        «scaled»(z))} ∈ "+
				"jet_system(𝒥).filter",
			By(scaled, probe_limit.ProbeLimitOnDef))
		large := arg.Have(
			"the indices with a functional, a finite commutative "+
				"ring and the scaled jets a probe form a large set",
			"{z:prod(num, D) | "+
				"    tensor_functional(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        window_price(jet_system(𝒥), z))} ∩ "+
				"{z:prod(num, D) | comm_ring_on(R(z)) ∧ finite(R(z).carrier)} ∩ "+
				"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        arithmetic_tuple_group(R(z), 3), "+
				"        I, "+
				"        «scaled»(z))} ∈ "+
				"jet_system(𝒥).filter",
			By(limit, rings, probes, ultrafilter.UltraOnDef))
		inside := arg.Have(
			"at such an index the jets add to the taps the capacity of the scaled jets less that of their meet",
			"{z:prod(num, D) | "+
				"    tensor_functional(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        window_price(jet_system(𝒥), z))} ∩ "+
				"{z:prod(num, D) | comm_ring_on(R(z)) ∧ finite(R(z).carrier)} ∩ "+
				"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        arithmetic_tuple_group(R(z), 3), "+
				"        I, "+
				"        «scaled»(z))} ⊆ "+
				"{z:prod(num, D) | "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_join(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a), "+
				"        z) - "+
				"    window_capacity(jet_system(𝒥), «taps», depth_site(a), z) = "+
				"    window_capacity(jet_system(𝒥), «scaled», depth_site(a), z) - "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a), "+
				"        z)}",
			BySets(valuation))
		agree := arg.Have(
			"so the jets add that difference on a large set",
			"{z:prod(num, D) | "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_join(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a), "+
				"        z) - "+
				"    window_capacity(jet_system(𝒥), «taps», depth_site(a), z) = "+
				"    window_capacity(jet_system(𝒥), «scaled», depth_site(a), z) - "+
				"    window_capacity(jet_system(𝒥), "+
				"        window_meet(jet_system(𝒥), «taps», «scaled»), "+
				"        depth_site(a), "+
				"        z)} ∈ "+
				"jet_system(𝒥).filter",
			By(limit, large, inside, ultrafilter.UltraOnDef))
		difference := arg.Have(
			"the cost claimed is the capacity of the scaled jets less what they share with the taps",
			"∀z:prod(num, D). «cost»(z) = «alone»(z) - «shared»(z)",
			ByArith())
		arg.Show(
			"so what the jets add to the taps has the class of the cost",
			By(limit, agree, difference, scaled, meet, probe_limit.UltraEqualDifference))
	}),
})}
