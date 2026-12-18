package two_slot_length

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/witt_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/registry"
)

var WittSlotInjective = wittSlotInjectiveThm{family.Add(registry.ProofEntry{
	Name: "WittSlotInjective",
	Key:  "prop_4f22850cf43fa34d",
	Reading: "If the evaluation at shift s of h is nonzero, multiplication by h is " +
		"injective on the Witt vectors of the tilt modulo every power of ξ_s: if h·a is a " +
		"multiple of ξ_s^k, so is a. At k = 1 this says that h·a in the ideal of ξ_s puts a " +
		"there, which is the injectivity on each layer of the filtration by the powers of ξ_s.",
	Deps: []registry.EntryLike{
		witt_evaluation.WittThetaComplete,
		witt_evaluation.PlaceCompletionDomain,
		witt_evaluation.WittXiResidue,
		witt_vectors.WittPerfectDomain,
		valuation_tilt.TiltRingPerfect,
		valuation_tilt.TiltIntegralDomain,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s k:num. ∀h a c:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"h ∈ tilt_witt_ring(p, O).carrier",
			"a ∈ tilt_witt_ring(p, O).carrier",
			"c ∈ tilt_witt_ring(p, O).carrier",
			"witt_theta(p, O, s, h) ≠ place_completion(p, O).zero",
			"tilt_witt_ring(p, O).mul(h, a) = tilt_witt_ring(p, O).mul(«ξk», c)",
		},
		Conclusion: "∃d:(num → num → set(complex)). " +
			"    d ∈ tilt_witt_ring(p, O).carrier ∧ a = tilt_witt_ring(p, O).mul(«ξk», d)",
		Abbrev: Abbrev{
			{Name: "ξk", Text: "monoid_pow(tilt_witt_ring(p, O).mul, " +
				"    tilt_witt_ring(p, O).one, " +
				"    witt_xi(p, O, s), " +
				"    k)"},
		},
	},
		"Induct on k, the case k = 0 being empty. For k ≥ 1 the evaluation at shift s kills h·a. "+
			"It is a ring homomorphism into an integral domain and does not kill h, so it kills a, and "+
			"a = ξ_s·a′ because ξ_s generates its kernel. The Witt vectors of the tilt are an integral "+
			"domain and ξ_s is not zero, so h·a′ = ξ_s^(k−1)·c and the induction hypothesis applies."),
})}

var SlotPrefixLength = slotPrefixLengthThm{family.Add(registry.ProofEntry{
	Name: "SlotPrefixLength",
	Key:  "prop_69dc762b5e296fb8",
	Reading: "One slot alone. For a positive integer P and a nonzero z of the tilt, the " +
		"element h = P·[z] has a nonzero evaluation at every shift s, of normalized value ν(P)/p^s " +
		"plus the value of z, where ν is the valuation of the place: before normalization the " +
		"value of z is multiplied by p^s, and the length divides by p^s. So the quotient of the " +
		"Witt vectors by ξ_s^k and h has length k times that number, linear in the value of z.",
	Deps: []registry.EntryLike{
		witt_evaluation.WittThetaComplete,
		witt_evaluation.CompletionEmbedding,
		witt_evaluation.CompletionValuation,
		witt_evaluation.SlotValueBracket,
		witt_evaluation.TiltLengthLayers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀s k P:num. ∀z:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < P",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "witt_theta(p, O, s, «h») ≠ place_completion(p, O).zero ∧ " +
			"slot_value(p, O, s, «h») = " +
			"place_value(p, O, complex_of_real(&P)) / &p ^ s + tilt_value(p, O, z) ∧ " +
			"tilt_finite_length(p, O, «slot») ∧ " +
			"tilt_length(p, O, «slot») = " +
			"&k * (place_value(p, O, complex_of_real(&P)) / &p ^ s + tilt_value(p, O, z))",
		Abbrev: Abbrev{
			{Name: "h", Text: "tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"    witt_teichmuller(tilt_ring(p, O), z))"},
			{Name: "slot", Text: "quotient_module(regular_module(tilt_witt_ring(p, O)), " +
				"    ideal_span(tilt_witt_ring(p, O), " +
				"        {monoid_pow(tilt_witt_ring(p, O).mul, tilt_witt_ring(p, O).one, witt_xi(p, O, s), k), " +
				"            «h»}))"},
		},
	},
		"The evaluation is a ring homomorphism, so it sends the integer P to the sequence of its "+
			"residues, nonzero of value ν(P), and it sends [z] to a nonzero sequence of value p^s "+
			"times the value of z by SlotValueBracket. The value of the target is additive on products "+
			"and the target is an integral domain. Divide by p^s, and apply TiltLengthLayers to h."),
})}

var SlotPairDifference = slotPairDifferenceThm{family.Add(registry.ProofEntry{
	Name: "SlotPairDifference",
	Key:  "prop_5f5bd9c8036127bd",
	Reading: "The difference of the two coordinates identifies the module of two slots " +
		"modulo its diagonal with the Witt vectors modulo ξ_0 and ξ_j^m: two values come from " +
		"one argument exactly when their difference vanishes there. For j ≥ 1 that quotient " +
		"has finite length m·log p / p^j, the full contact of the two slots. At j = 0 and m ≥ " +
		"1 the two generators are powers of one element and the quotient has no finite length.",
	Deps: []registry.EntryLike{
		witt_evaluation.SlotContact,
		witt_evaluation.TiltLengthLayers,
		witt_evaluation.CompletionValuation,
		witt_evaluation.WittThetaComplete,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < j",
		},
		Conclusion: "(∃f:(set(prod(set(num → num → set(complex)), set(num → num → set(complex)))) → " +
			"        set(num → num → set(complex))). " +
			"    module_isomorphism(tilt_witt_ring(p, O), " +
			"        quotient_module(«N», slot_pair_diagonal(p, O, j, m)), " +
			"        quotient_module(regular_module(tilt_witt_ring(p, O)), «both»), " +
			"        f) ∧ " +
			"    (∀a c:(num → num → set(complex)). " +
			"        a ∈ tilt_witt_ring(p, O).carrier ∧ c ∈ tilt_witt_ring(p, O).carrier ⇒ " +
			"        f(left_coset(«N».add, " +
			"                slot_pair_class(p, O, j, m, a, c), " +
			"                slot_pair_diagonal(p, O, j, m))) = " +
			"        ideal_quotient_projection(tilt_witt_ring(p, O), " +
			"            «both», " +
			"            tilt_witt_ring(p, O).sub(a, c)))) ∧ " +
			"tilt_finite_length(p, O, quotient_module(«N», slot_pair_diagonal(p, O, j, m))) ∧ " +
			"tilt_length(p, O, quotient_module(«N», slot_pair_diagonal(p, O, j, m))) = &m * log(&p) / &p ^ j",
		Abbrev: Abbrev{
			{Name: "N", Text: "slot_pair_module(p, O, j, m)"},
			{Name: "both", Text: "ideal_span(tilt_witt_ring(p, O), " +
				"    {witt_xi(p, O, 0), " +
				"        monoid_pow(tilt_witt_ring(p, O).mul, tilt_witt_ring(p, O).one, witt_xi(p, O, j), m)})"},
		},
	},
		"The map sending the pair of classes of a and c to the class of a − c modulo both generators "+
			"is well defined, linear and onto. If a − c = ξ_0·e + ξ_j^m·d then a − ξ_0·e = c + ξ_j^m·d "+
			"represents both classes, so the kernel is the diagonal. The quotient by ξ_0 and ξ_j^m is "+
			"one layer at shift 0 cut by ξ_j^m, whose normalized value there is m times the contact log "+
			"p / p^j of SlotContact, the value being additive, and TiltLengthLayers reads the length."),
})}

var SlotPairExact = slotPairExactThm{family.Add(registry.ProofEntry{
	Name: "SlotPairExact",
	Key:  "prop_1484168807d91730",
	Reading: "The short exact sequence of two slots. If the evaluations of h at the " +
		"shifts 0 and j are nonzero, multiplication by h is injective on the module N of " +
		"two slots, and with D the diagonal the sequence 0 → N/(D + b·N) → N/h·(D + b·N) " +
		"→ N/h·N → 0 is exact, the first map multiplying by h and the second induced by " +
		"the identity. Nothing is asked of b or of the order m, and the shift j may be 0.",
	Deps: []registry.EntryLike{
		WittSlotInjective,
		witt_evaluation.WittThetaComplete,
		witt_evaluation.PlaceCompletionDomain,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m:num. ∀h b:(num → num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"h ∈ tilt_witt_ring(p, O).carrier",
			"b ∈ tilt_witt_ring(p, O).carrier",
			"witt_theta(p, O, 0, h) ≠ place_completion(p, O).zero",
			"witt_theta(p, O, j, h) ≠ place_completion(p, O).zero",
		},
		Conclusion: "(∀n:prod(set(num → num → set(complex)), set(num → num → set(complex))). " +
			"    n ∈ «N».carrier ∧ «N».smul(h, n) = «N».zero ⇒ n = «N».zero) ∧ " +
			"(∃i q:(set(prod(set(num → num → set(complex)), set(num → num → set(complex)))) → " +
			"        set(prod(set(num → num → set(complex)), set(num → num → set(complex))))). " +
			"    short_exact_modules(tilt_witt_ring(p, O), " +
			"        slot_pair_cokernel(p, O, j, m, tilt_witt_ring(p, O).one, b), " +
			"        slot_pair_cokernel(p, O, j, m, h, b), " +
			"        slot_pair_cokernel(p, O, j, m, h, tilt_witt_ring(p, O).one), " +
			"        i, " +
			"        q) ∧ " +
			"    (∀n:prod(set(num → num → set(complex)), set(num → num → set(complex))). " +
			"        n ∈ «N».carrier ⇒ " +
			"        i(left_coset(«N».add, " +
			"                n, " +
			"                slot_pair_corrections(p, O, j, m, tilt_witt_ring(p, O).one, b))) = " +
			"        left_coset(«N».add, «N».smul(h, n), slot_pair_corrections(p, O, j, m, h, b)) ∧ " +
			"        q(left_coset(«N».add, n, slot_pair_corrections(p, O, j, m, h, b))) = " +
			"        left_coset(«N».add, n, slot_pair_corrections(p, O, j, m, h, tilt_witt_ring(p, O).one))))",
		Abbrev: Abbrev{
			{Name: "N", Text: "slot_pair_module(p, O, j, m)"},
		},
	},
		"Multiplication by h is injective on each summand by WittSlotInjective, at the shift 0 with "+
			"k = 1 and at the shift j with k = m. The corrections with h = 1 are D + b·N and those with "+
			"b = 1 are h·N, which contains h·(D + b·N), so both maps are well defined and the second is "+
			"onto with kernel the classes of h·N. If h·n lies in h·(D + b·N) then h·(n − n′) = 0 for "+
			"some n′ of D + b·N, so n = n′: the first map is injective, and its image is that kernel."),
})}

var SlotPairTruncation = slotPairTruncationThm{family.Add(registry.ProofEntry{
	Name: "SlotPairTruncation",
	Key:  "prop_f16d365d1e68a349",
	Reading: "The common truncation of two slots. Let h = P·[z] and b = [w], and let d₀, e₀ " +
		"bound the values of their evaluations at shift 0 and d₁, e₁ those at shift j, in units " +
		"of log p and before normalization, so that the value of z or w counts p^j times at " +
		"shift j. For L ≥ d₀ + e₀ and L ≥ m·(d₁ + e₁) the power p^L maps the module N of two " +
		"slots into the corrections h·(D + b·N), so the three cokernels of the exact sequence " +
		"are those of N modulo p^L. And an element n with h·n a multiple of p^L is a multiple " +
		"of b: modulo p^L the kernel of h lies in b·N, and the sequence is still exact there.",
	Deps: []registry.EntryLike{
		SlotPrefixLength,
		witt_evaluation.WittLayerPrecision,
		witt_evaluation.WittXiRegular,
		witt_evaluation.SlotValueBracket,
		witt_evaluation.CompletionValuation,
		witt_vectors.WittPerfectDomain,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P L d₀ e₀ d₁ e₁:num. ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < P",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"w ∈ tilt_ring(p, O).carrier",
			"w ≠ tilt_ring(p, O).zero",
			"place_value(p, O, complex_of_real(&P)) + tilt_value(p, O, z) ≤ &d₀ * log(&p)",
			"tilt_value(p, O, w) ≤ &e₀ * log(&p)",
			"place_value(p, O, complex_of_real(&P)) + &p ^ j * tilt_value(p, O, z) ≤ &d₁ * log(&p)",
			"&p ^ j * tilt_value(p, O, w) ≤ &e₁ * log(&p)",
			"d₀ + e₀ ≤ L",
			"m * (d₁ + e₁) ≤ L",
		},
		Conclusion: "(∀n:prod(set(num → num → set(complex)), set(num → num → set(complex))). " +
			"    n ∈ «N».carrier ⇒ " +
			"    «N».smul(«pL», n) ∈ " +
			"    slot_pair_corrections(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) ∧ " +
			"(∀n t:prod(set(num → num → set(complex)), set(num → num → set(complex))). " +
			"    n ∈ «N».carrier ∧ t ∈ «N».carrier ∧ «N».smul(«h», n) = «N».smul(«pL», t) ⇒ " +
			"    ∃r:prod(set(num → num → set(complex)), set(num → num → set(complex))). " +
			"        r ∈ «N».carrier ∧ n = «N».smul(witt_teichmuller(tilt_ring(p, O), w), r))",
		Abbrev: Abbrev{
			{Name: "N", Text: "slot_pair_module(p, O, j, m)"},
			{Name: "h", Text: "tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"    witt_teichmuller(tilt_ring(p, O), z))"},
			{Name: "pL", Text: "integer_map(tilt_witt_ring(p, O), int_of_num(p ^ L))"},
		},
	},
		"The evaluation of h·b at a shift has the sum of the values of those of h and b. By "+
			"WittLayerPrecision at h·b the power p^(d₀ + e₀) lies in the ideal of h·b and ξ_0, and "+
			"p^(m·(d₁ + e₁)) in that of h·b and ξ_j^m, so p^L·N lies in h·b·N, a part of the corrections. "+
			"For the second assertion work in one summand, the Witt vectors modulo ξ_s^k. It has no "+
			"p-torsion: if p·a = ξ_s^k·c then WittXiRegular, k times, makes c a multiple of p, and p "+
			"cancels. Write p^(k·d) = h·q + ξ_s^k·r with d the bound for h. From h·n = p^L·t follows "+
			"p^(k·d)·n = p^L·q·t, so n = p^(L − k·d)·q·t, and L − k·d is at least k times the bound for "+
			"b, at which WittLayerPrecision makes the power of p a multiple of b in that summand."),
})}

var SlotPairColength = slotPairColengthThm{family.Add(registry.ProofEntry{
	Name: "SlotPairColength",
	Key:  "prop_694eb0da4cea82d8",
	Reading: "The colength of two slots at energies of the value group. For slots of orders 1 and " +
		"m at the shifts 0 and j ≥ 1 of one component, h = P·[z] and b = [w], the cokernel of the " +
		"corrections h·(D + b·N) has finite length (1 + m)·x + (1 + m/p^j)·ν(P) + min(m·log p/p^j, " +
		"y), where x and y are the values of z and w and ν(P) the value of the integer P at the " +
		"place. The first two terms are the lengths of the two slots cut by h. The last is the cross " +
		"term: the contact of the two slots, cut off at the energy y. It needs j ≥ 1, the contact of " +
		"a slot with itself being infinite. At m = 0 the formula is that of the first slot alone.",
	Deps: []registry.EntryLike{
		SlotPairExact,
		SlotPairDifference,
		SlotPrefixLength,
		witt_evaluation.TiltLengthAdditive,
		witt_evaluation.TiltLengthLayers,
		witt_evaluation.SlotContact,
		witt_evaluation.SlotValueBracket,
		witt_evaluation.CompletionDivides,
		witt_evaluation.CompletionValuation,
	},
	Build: family.Card(Statement{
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
			"    slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) ∧ " +
			"tilt_length(p, O, slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) = " +
			"(&1 + &m) * tilt_value(p, O, z) + " +
			"(&1 + &m / &p ^ j) * place_value(p, O, complex_of_real(&P)) + " +
			"min(&m * log(&p) / &p ^ j, tilt_value(p, O, w))",
		Abbrev: Abbrev{
			{Name: "h", Text: "tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"    witt_teichmuller(tilt_ring(p, O), z))"},
		},
	},
		"Apply TiltLengthAdditive to the exact sequence of SlotPairExact. The quotient by h·N is "+
			"the sum of the two slots cut by h, of lengths x + ν(P) and m·(x + ν(P)/p^j) by "+
			"SlotPrefixLength. The quotient by D + b·N is, through the difference of the coordinates, "+
			"the layer at shift 0 cut by ξ_j^m and [w]. In the valuation ring of compatible sequences "+
			"the ideal of two elements is that of the one of smaller value, here m·log p/p^j by "+
			"SlotContact against y by SlotValueBracket, and TiltLengthLayers reads the length."),
})}

var SlotPairEqualDepth = slotPairEqualDepthThm{family.Add(registry.ProofEntry{
	Name: "SlotPairEqualDepth",
	Key:  "prop_c6ad6542dbbc2d0f",
	Reading: "Zero depth difference. When w has value zero the element b = [w] is a unit, the " +
		"corrections of two slots are all of h·N, and the colength is (1 + m)·x + (1 + m/p^j)·ν(P) " +
		"with no cross term: no common argument is asked of the two slots. Here the shift j may be 0.",
	Deps: []registry.EntryLike{
		SlotPrefixLength,
		SlotPairExact,
		witt_evaluation.TiltLengthAdditive,
		valuation_tilt.TiltValuation,
		witt_vectors.WittTeichmuller,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P:num. ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < P",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"w ∈ tilt_ring(p, O).carrier",
			"w ≠ tilt_ring(p, O).zero",
			"tilt_value(p, O, w) = &0",
		},
		Conclusion: "slot_pair_corrections(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w)) = " +
			"{«N».smul(«h», n) | " +
			"    n:prod(set(num → num → set(complex)), set(num → num → set(complex))) | " +
			"    n ∈ «N».carrier} ∧ " +
			"tilt_finite_length(p, " +
			"    O, " +
			"    slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) ∧ " +
			"tilt_length(p, O, slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) = " +
			"(&1 + &m) * tilt_value(p, O, z) + (&1 + &m / &p ^ j) * place_value(p, O, complex_of_real(&P))",
		Abbrev: Abbrev{
			{Name: "N", Text: "slot_pair_module(p, O, j, m)"},
			{Name: "h", Text: "tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"    witt_teichmuller(tilt_ring(p, O), z))"},
		},
	},
		"An element of the tilt of value zero is a unit, and the Teichmüller representative is "+
			"multiplicative, so b is a unit of the Witt vectors and b·N = N. Then D + b·N = N and "+
			"the corrections are h·N. The quotient by h·N is the sum of the two slots cut by h, "+
			"and SlotPrefixLength gives the lengths x + ν(P) and m·(x + ν(P)/p^j), also when j = 0."),
})}

var SlotPairSaturated = slotPairSaturatedThm{family.Add(registry.ProofEntry{
	Name: "SlotPairSaturated",
	Key:  "prop_adb51c9461388bb2",
	Reading: "Saturation. Once the value y of w reaches the contact m·log p/p^j of " +
		"the two slots, b·N lies in the diagonal D, the corrections are h·D alone, and " +
		"the colength is (1 + m)·x + (1 + m/p^j)·ν(P) + m·log p/p^j: the minimum is its " +
		"first argument, and the cross term is the whole contact however much larger y is.",
	Deps: []registry.EntryLike{
		SlotPairColength,
		SlotPairDifference,
		witt_evaluation.CompletionDivides,
		witt_evaluation.SlotContact,
		witt_evaluation.SlotValueBracket,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P:num. ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < j",
			"0 < P",
			"z ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"w ∈ tilt_ring(p, O).carrier",
			"w ≠ tilt_ring(p, O).zero",
			"&m * log(&p) / &p ^ j ≤ tilt_value(p, O, w)",
		},
		Conclusion: "slot_pair_corrections(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w)) = " +
			"{slot_pair_module(p, O, j, m).smul(«h», d) | " +
			"    d:prod(set(num → num → set(complex)), set(num → num → set(complex))) | " +
			"    d ∈ slot_pair_diagonal(p, O, j, m)} ∧ " +
			"tilt_finite_length(p, " +
			"    O, " +
			"    slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) ∧ " +
			"tilt_length(p, O, slot_pair_cokernel(p, O, j, m, «h», witt_teichmuller(tilt_ring(p, O), w))) = " +
			"(&1 + &m) * tilt_value(p, O, z) + " +
			"(&1 + &m / &p ^ j) * place_value(p, O, complex_of_real(&P)) + " +
			"&m * log(&p) / &p ^ j",
		Abbrev: Abbrev{
			{Name: "h", Text: "tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"    witt_teichmuller(tilt_ring(p, O), z))"},
		},
	},
		"The evaluation at shift 0 of b has value y, at least the value m·log p/p^j of that "+
			"of ξ_j^m, so it is a multiple of it by CompletionDivides and b lies in the ideal of "+
			"ξ_0 and ξ_j^m. Under the difference of the coordinates b·N then maps to zero, so it "+
			"lies in D and D + b·N = D. The length is SlotPairColength with the minimum evaluated."),
})}

var SlotPairDistinctComponents = slotPairDistinctComponentsThm{family.Add(registry.ProofEntry{
	Name: "SlotPairDistinctComponents",
	Key:  "prop_d5f19ffcd972d448",
	Reading: "Two slots on different components have no cross term. For a field E Galois " +
		"over the rationals and unramified at p and two different elements g₁, g₂ of its group, " +
		"the pairs of classes of the two coefficient maps at the integers of E span the whole " +
		"module of two slots over the Witt vectors. The values with a common argument are then " +
		"all of N, the corrections are h·N, and the colength is the one of SlotPairEqualDepth. A " +
		"slot with embedding e at shift s reads the component Fr^(−s)∘e, Fr the Frobenius of the " +
		"place, so the slots (e₀, 0) and (e₁, j) lie on one component exactly when e₁ = Fr^j∘e₀.",
	Deps: []registry.EntryLike{
		witt_evaluation.WittCoefficientEmbeddings,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀O:set(complex). " +
			"∀E:field_ops(complex). " +
			"∀g₁ g₂:permutation(complex). " +
			"∀j m:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"g₁ ∈ nf_group(E).carrier",
			"g₂ ∈ nf_group(E).carrier",
			"g₁ ≠ g₂",
		},
		Conclusion: "module_span(tilt_witt_ring(p, O), " +
			"    slot_pair_module(p, O, j, m), " +
			"    {slot_pair_class(p, " +
			"            O, " +
			"            j, " +
			"            m, " +
			"            witt_coefficient(p, O, E, g₁, t), " +
			"            witt_coefficient(p, O, E, g₂, t)) | " +
			"        t:complex | " +
			"        t ∈ nf_integers(E).carrier}) = " +
			"slot_pair_module(p, O, j, m).carrier",
	},
		"The two coefficient maps are ring homomorphisms, so at t = 1 they give the pair of classes "+
			"of (1, 1). By WittCoefficientEmbeddings there is an integer t at which they differ by a "+
			"unit u of the Witt vectors. Subtract from the pair at t the second coefficient times the "+
			"pair at 1: the result is the pair of classes of (u, 0). Dividing by u gives (1, 0), then "+
			"(0, 1) = (1, 1) − (1, 0), and the classes of (a, 0) and (0, c) span the module."),
})}

var SlotPairEnergyLength = slotPairEnergyLengthThm{family.Add(registry.ProofEntry{
	Name: "SlotPairEnergyLength",
	Key:  "prop_154acc0e8bd7e1d",
	Reading: "The colength of two slots at real energies. The supremum extension of the " +
		"colength from the value group to all real x ≥ 0 and y ≥ 0 is (1 + m)·x + (1 + " +
		"m/p^j)·ν(P) + min(m·log p/p^j, y): the formula of the value group is nondecreasing and " +
		"continuous in both energies, and the value group is dense. The cross part alone is the " +
		"extension to real energies of the length of the module of two slots modulo its diagonal.",
	Deps: []registry.EntryLike{
		SlotPairColength,
		SlotPairDifference,
		witt_evaluation.TiltEnergyLengthLipschitz,
		witt_evaluation.TiltLengthLayers,
		witt_evaluation.CompletionDivides,
		valuation_tilt.TiltValueGroup,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P:num. ∀x y:real.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"0 < j",
			"0 < P",
			"&0 ≤ x",
			"&0 ≤ y",
		},
		Conclusion: "slot_pair_energy_length(p, O, j, m, P, x, y) = " +
			"(&1 + &m) * x + " +
			"(&1 + &m / &p ^ j) * place_value(p, O, complex_of_real(&P)) + " +
			"min(&m * log(&p) / &p ^ j, y) ∧ " +
			"tilt_energy_length(p, " +
			"    O, " +
			"    quotient_module(slot_pair_module(p, O, j, m), slot_pair_diagonal(p, O, j, m)), " +
			"    y) = " +
			"min(&m * log(&p) / &p ^ j, y)",
	},
		"By SlotPairColength the lengths in the supremum are the formula at the values of z and w. "+
			"The formula is nondecreasing in both, so the supremum is at most its value at (x, y), and "+
			"it is continuous, so values of the tilt tending to x and y from below, which exist by "+
			"TiltValueGroup, reach it. For the second assertion the module modulo its diagonal cut by "+
			"[z] is the layer at shift 0 cut by ξ_j^m and [z], of length the smaller of the two values."),
})}
