package arithmetic_jet

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/witt_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

var SequenceLetterInjective = sequenceLetterInjectiveThm{family.Add(registry.ProofEntry{
	Name: "SequenceLetterInjective",
	Key:  "prop_9af8ab8a4cf5ef99",
	Reading: "The letters of two different sequences of " +
		"letters, each constant from some index on, are different.",
	Build: family.Card(
		"injective_on({x:num → num | ∃N c:num. ∀k:num. N ≤ k ⇒ x(k) = c}, sequence_letter)",
		"A sequence constant from the index N on with the constant c is determined by c and its first N "+
			"terms, so these sequences are a countable union of countable sets and inject into the natural "+
			"numbers. The map is a chosen one with the property, which the existence of one gives it."),
})}

var WittFrameRing = wittFrameRingThm{family.Add(registry.ProofEntry{
	Name: "WittFrameRing",
	Key:  "prop_876dbc59faa5a75a",
	Reading: "On a large set of indices of a window system at the prime p the quotient of the " +
		"ring by the multiples of p is a finite commutative ring of characteristic p onto which the " +
		"projection is a homomorphism of rings; the frame of length L and the ring of Witt vectors of " +
		"length L over the ring of the index are finite commutative rings on letters, isomorphic by " +
		"their coordinates to the truncated Witt vectors; p^L is zero in the frame; and the reduction " +
		"is a homomorphism of rings of the Witt vectors over the ring of the index onto the frame.",
	Deps: []registry.EntryLike{
		SequenceLetterInjective,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQuotientGroup,
		witt_vectors.WittRingCommutative,
		witt_vectors.WittTruncation,
		witt_vectors.WittFunctorial,
		witt_vectors.WittFrobeniusCharacteristic,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀S:window_system(D). ∀L:num.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"0 < L",
		},
		Conclusion: "{i:D | " +
			"    comm_ring_on(window_quotient_ring(S, p, 1, i)) ∧ " +
			"    ring_prime_characteristic(window_quotient_ring(S, p, 1, i), p) ∧ " +
			"    finite(window_quotient_ring(S, p, 1, i).carrier) ∧ " +
			"    ring_homomorphism(S.ring(i), " +
			"        window_quotient_ring(S, p, 1, i), " +
			"        window_quotient_map(S, p, 1, i)) ∧ " +
			"    comm_ring_on(witt_frame(S, p, L, i)) ∧ " +
			"    finite(witt_frame(S, p, L, i).carrier) ∧ " +
			"    ring_isomorphism(witt_frame(S, p, L, i), " +
			"        witt_truncated_ring(window_quotient_ring(S, p, 1, i), p, L), " +
			"        witt_frame_coordinates(S, p, L, i)) ∧ " +
			"    integer_map(witt_frame(S, p, L, i), int_of_num(p ^ L)) = witt_frame(S, p, L, i).zero ∧ " +
			"    comm_ring_on(witt_window_ring(S, p, L, i)) ∧ " +
			"    finite(witt_window_ring(S, p, L, i).carrier) ∧ " +
			"    ring_isomorphism(witt_window_ring(S, p, L, i), " +
			"        witt_truncated_ring(S.ring(i), p, L), " +
			"        witt_window_coordinates(S, p, L, i)) ∧ " +
			"    ring_homomorphism(witt_window_ring(S, p, L, i), " +
			"        witt_frame(S, p, L, i), " +
			"        witt_frame_reduction(S, p, L, i)) ∧ " +
			"    image(witt_frame_reduction(S, p, L, i), witt_window_ring(S, p, L, i).carrier) = " +
			"    witt_frame(S, p, L, i).carrier} ∈ " +
			"S.filter",
	},
		"At an index whose ring is a finite commutative ring the multiples of p are an ideal, proper "+
			"because p has positive valuation at the point of the index, and the chosen representatives with "+
			"the projected operations are the quotient ring, in which p is zero. The truncated Witt vectors "+
			"of a finite commutative ring are a finite commutative ring whose elements are constant from the "+
			"index L on, so the letters carry it injectively to a ring on letters and the coordinates are "+
			"the inverse isomorphism. Over a ring in which p is zero, multiplication by p is the shift after "+
			"the Frobenius, so p^L is zero at the length L. A homomorphism of rings acts on Witt vectors "+
			"coordinate by coordinate, compatibly with truncation, and is onto when it is onto."),
})}

var WittProfileFamily = wittProfileFamilyThm{family.Add(registry.ProofEntry{
	Name: "WittProfileFamily",
	Key:  "prop_30cc7589f8bda939",
	Reading: "In a local limit system the weighted profile probes on the Witt vectors of " +
		"length L, with a root index m ≥ L, are a family of weighted profile probes: the " +
		"weighted query, the coordinate queries at the scores scaled by the powers of p, is a " +
		"probe on the additive group of the Witt vectors, and the rules of profiles hold for it.",
	Deps: []registry.EntryLike{
		WittFrameRing,
		witt_vectors.WittGhostLift,
		witt_vectors.WittTeichmuller,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQueryProbe,
		tensor_window.WindowResidueRing,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitComplete,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀L m:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < L",
			"L ≤ m",
		},
		Conclusion: "witt_profile_family(S, p, L, m, witt_profile_probe(S, p, L, m))",
	},
		"It is enough that a family exists. Give the coordinate k the degree p^k: the coordinate k of a "+
			"sum, of a negative and of a translate by a fixed vector is then a polynomial with integral "+
			"coefficients of weighted degree at most p^k, so the product of the coordinate queries at the "+
			"scores p^(k − m) · s has the shift, sign and shear maps of a probe, the scale of a monomial of "+
			"weight w having the valuation w · s. A reading of it is the list of the coordinate readings, "+
			"and a fresh vector tapped at the floor is L independent coordinates, which gives the capacity "+
			"of a query as the sum of the dilated capacities. The construction of the profile probes of the "+
			"system from its queries then runs on the Witt group with the brackets of the powers of p for "+
			"scalars, a bracket of a scalar of valuation v raising the score of the coordinate k by p^k · v."),
})}

var WittFrameDescent = wittFrameDescentThm{family.Add(registry.ProofEntry{
	Name: "WittFrameDescent",
	Key:  "prop_c26ba28a879da609",
	Reading: "In a local limit system at the scale t a weighted profile on the Witt vectors " +
		"of length L, with a root index m > L, whose energy above the floor is at most p^(m − " +
		"L) · t · log p descends to the frame: the descended probe is a probe on the frame " +
		"above the tap at the floor whose pull along the reduction is the weighted profile probe.",
	Deps: []registry.EntryLike{
		WittProfileFamily,
		WittFrameRing,
		tensor_window.LocalSystemPlace,
		valuation_tilt.AlgebraicValuationRoots,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitSuppliedShift,
		probe_lattice.ProbePullSurjective,
		probe_limit.ProbeLimitDescentCriterion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀L m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < L",
			"L < m",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"∀ξ:(num → real). " +
				"    ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &p ^ (m - L) * (t * log(&p))",
		},
		Conclusion: "probe_limit_descent(S.filter, " +
			"    window_field(S), " +
			"    window_valuation(S), " +
			"    window_price(S), " +
			"    λi:D. additive_group(witt_window_ring(S, p, L, i)), " +
			"    λi:D. additive_group(witt_frame(S, p, L, i)), " +
			"    witt_frame_reduction(S, p, L), " +
			"    I, " +
			"    a, " +
			"    witt_profile_probe(S, p, L, m, I, a, f), " +
			"    witt_frame_profile(S, p, L, m, I, a, f))",
	},
		"The descended probe is a chosen one, so it is enough that the profile probe is the pull of some "+
			"probe on the frame, which holds when it is supplied on every vector of the kernel tapped at the "+
			"floor. A vector of the kernel has every coordinate a multiple of p, the coordinate k being "+
			"p^(p^(k − L)) times an integral multiple of a residue, so it is the product of the bracket of a "+
			"root of p of order p^L by a vector that is a function of it and is tapped at the floor. That "+
			"bracket has the assigned valuation p^(m − L) · t · log p, so by the rule for brackets its pull "+
			"is the probe of a profile equal to the floor on the cone, which has no capacity and is the tap."),
})}

var WittFrameWindowRules = wittFrameWindowRulesThm{family.Add(registry.ProofEntry{
	Name: "WittFrameWindowRules",
	Key:  "prop_c70f83de9abe4ab2",
	Reading: "In a rescaled limit system of positive scale the weighted window of a window that " +
		"descends to the frame is a probe on the frame above the tap at the floor. Its capacity is L " +
		"times the integral of the height against the measure of windows, the directed defect of one " +
		"weighted window given another is L times the integral of the positive part of the difference, " +
		"the join of two is the weighted window of the greater of the two windows, and a weighted " +
		"window supplied on a value of the frame is supplied on its product by any element of the frame.",
	Deps: []registry.EntryLike{
		WittProfileFamily,
		WittFrameDescent,
		WittFrameRing,
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateClass,
		probe_limit.ProbeLimitIterateSupply,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbePullJoin,
		probe_limit.ProbeLimitPullSurjective,
		momentum_profile.WindowMeasureLimit,
		momentum_profile.WindowIntegralDilation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀L m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"witt_frame_bound(p, κ, L, m, I, a, f)",
			"witt_frame_bound(p, κ, L, m, I, a, g)",
		},
		Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    «frame», " +
			"    λz:prod(num, D). I, " +
			"    «window»(f)) ∧ " +
			"window_below(rescaled_system(V, Z), " +
			"    λz:prod(num, D). " +
			"        probe_tap(window_field(rescaled_system(V, Z), z), «frame»(z), I, depth_site(a)), " +
			"    «window»(f)) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_capacity(rescaled_system(V, Z), «window»(f), depth_site(a)), " +
			"    λz:prod(num, D). &L * window_integral(I, λξ:(num → real). f(ξ) - a)) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_defect(rescaled_system(V, Z), «window»(g), «window»(f)), " +
			"    λz:prod(num, D). &L * window_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0))) ∧ " +
			"window_equal(rescaled_system(V, Z), " +
			"    «window»(λξ:(num → real). max(f(ξ), g(ξ))), " +
			"    window_join(rescaled_system(V, Z), «window»(f), «window»(g))) ∧ " +
			"(∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀y:(prod(num, D) → (num → num) → num). " +
			"∀e:(prod(num, D) → num). " +
			"    window_context(rescaled_system(V, Z), C) ∧ " +
			"    probe_limit_argument(rescaled_system(V, Z).filter, C, «frame», λz:prod(num, D). I, y) ∧ " +
			"    {z:prod(num, D) | e(z) ∈ «frame»(z).carrier} ∈ rescaled_system(V, Z).filter ∧ " +
			"    window_supplied(rescaled_system(V, Z), C, «window»(f), y) ⇒ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        C, " +
			"        «window»(f), " +
			"        λz:prod(num, D). λx:(num → num). witt_frame(Z(fst(z)), p, L, snd(z)).mul(e(z), y(z, x))))",
		Abbrev: Abbrev{
			{Name: "frame", Text: "λz:prod(num, D). additive_group(witt_frame(Z(fst(z)), p, L, snd(z)))"},
			{Name: "window", Text: "λh:((num → real) → real). witt_frame_window(Z, p, L, m, I, a, h)"},
		},
	},
		"At a rescaling index b ≥ 1 the window read in the rescaled coordinates is a profile of "+
			"the inner system whose inner energy is at most p^(m − L) times the inner valuation κ · "+
			"log p / b of p, so it descends by WittFrameDescent, and the pull along the reduction, "+
			"which is onto, preserves capacities, defects and joins and reflects the order. The inner "+
			"capacity is the sum of the L dilated integrals against the capacity measure of the "+
			"index, each of which tends to the integral against the measure of windows, invariant "+
			"under dilations. For the last rule lift the scalar and the value to the Witt vectors "+
			"over the ring: the coordinate k of a product is homogeneous of the degree p^k in each "+
			"factor, which is the unary case of the rule for maps homogeneous in the weights. The "+
			"inner statements hold for a large set of b and pass to the iterated ultrafilter."),
})}

var WittFrameShift = wittFrameShiftThm{family.Add(registry.ProofEntry{
	Name: "WittFrameShift",
	Key:  "prop_631ba37720b8b78c",
	Reading: "In a rescaled limit system of positive scale the shift, which puts a " +
		"zero before the coordinates of a vector of the frame of length L, pulls the " +
		"weighted window of the frame of length L + 1 and root index m + 1 back to the " +
		"weighted window of the same window in the frame of length L and root index m.",
	Deps: []registry.EntryLike{
		WittFrameWindowRules,
		WittProfileFamily,
		WittFrameRing,
		witt_vectors.WittShift,
		probe_lattice.ProbePullContracts,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀L m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"witt_frame_bound(p, κ, L, m, I, a, f)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(rescaled_system(V, Z), z), " +
			"            λy:num. " +
			"                sequence_letter(witt_shift(window_quotient_ring(Z(fst(z)), p, 1, snd(z)), " +
			"                        witt_frame_coordinates(Z(fst(z)), p, L, snd(z), y))), " +
			"            additive_group(witt_frame(Z(fst(z)), p, L, snd(z))), " +
			"            depth_site(a), " +
			"            witt_frame_window(Z, p, L + 1, m + 1, I, a, f, z)), " +
			"    witt_frame_window(Z, p, L, m, I, a, f))",
	},
		"The shift is additive and the weight p^(k + 1 − (m + 1)) of the coordinate k + 1 at the "+
			"greater length is the weight of the coordinate k at the smaller, so the pull of a weighted "+
			"query is the weighted query, the query of the added coordinate being supplied on the constant "+
			"zero. Split a query profile into its parts on a range of radii and off it: each part pulls "+
			"back to at most the corresponding probe, the pull preserves joins, and the capacities of the "+
			"two parts add to that of the query, so each part pulls back exactly. A vertical query whose "+
			"score decreases to zero converges on the range to a rectangle in the distance of probes, in "+
			"which the pull is continuous; joins over partitions and limits give every window."),
})}

var WittFrameAlignment = wittFrameAlignmentThm{family.Add(registry.ProofEntry{
	Name: "WittFrameAlignment",
	Key:  "prop_b62f609d42fd3d9e",
	Reading: "In a rescaled limit system of positive scale, raising the root index " +
		"of the frame by s dilates the frequencies by p^s: the weighted window of f in " +
		"the frame of root index m + s is the weighted window, in the frame of root " +
		"index m, of the window that takes at a momentum the value of f at p^s times it.",
	Deps: []registry.EntryLike{
		WittProfileFamily,
		WittFrameDescent,
		WittFrameWindowRules,
		probe_limit.ProbeLimitDescentCriterion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀L m s:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"L < m",
			"witt_frame_bound(p, κ, L, m + s, I, a, f)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    witt_frame_window(Z, p, L, m + s, I, a, f), " +
			"    witt_frame_window(Z, p, L, m, I, a, λξ:(num → real). f(λk:num. &p ^ s * ξ(k))))",
	},
		"The coordinate k reads, at the root index m + s, the profile ξ ↦ f(p^(m + s − k) · ξ), "+
			"which is what it reads at the root index m for the dilated window. So the probes of the "+
			"dilated profiles at the root index m + s satisfy every rule of a family at the root "+
			"index m, the queries included, a query at the score σ dilating to a query at the score "+
			"p^s · σ; two families have the same classes, and so have their descents. The energy of "+
			"the dilated window is that of f divided by p^s, within the bound of the root index m."),
})}

var RescaledConjugateSystemExists = rescaledConjugateSystemExistsThm{family.Add(registry.ProofEntry{
	Name: "RescaledConjugateSystemExists",
	Key:  "prop_3afe825ba6259b9d",
	Reading: "Every rescaled limit system of positive scale is read from a reference place " +
		"through conjugations over any number field E. On a large set of indices the places of " +
		"the system cut out one prime of E, a valuation ring of the algebraic numbers above p " +
		"cutting out that prime exists, and every such ring is carried onto the place of each " +
		"index of a large set by an automorphism of the algebraic numbers over E.",
	Deps: []registry.EntryLike{
		valuation_tilt.AlgebraicValuationAutomorphism,
		tensor_window.LocalSystemPlace,
		probe_limit.UltraIterateOn,
		valuation_tilt.AlgebraicValuationExists,
		valuation_tilt.AlgebraicValuationRestriction,
		number_field_places.PrimeDegreeSum,
		ultrafilter.UltraFiniteMeet,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀κ:real. " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀E:field_ops(complex).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"&0 < κ",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"nf_host(E)",
		},
		Conclusion: "(∃O:set(complex). algebraic_valuation_ring(p, O) ∧ «below»(O)) ∧ " +
			"(∀O:set(complex). " +
			"    algebraic_valuation_ring(p, O) ∧ «below»(O) ⇒ " +
			"    (∃σ:(prod(num, D) → permutation(complex)). " +
			"        jet_frame_on(H, jet_frame_of(Z, V, κ, p, O, E, σ))))",
		Abbrev: Abbrev{
			{Name: "below", Text: "λO:set(complex). " +
				"    {z:prod(num, D) | " +
				"        place_ideal(window_place(p, rescaled_system(V, Z).point(z))) ∩ nf_integers(E).carrier = " +
				"        place_ideal(O) ∩ nf_integers(E).carrier} ∈ " +
				"    rescaled_system(V, Z).filter"},
		},
	},
		"On a large set of rescaling indices the inner system is a local limit system, whose place "+
			"is, on a large set of its indices, one valuation ring above p by LocalSystemPlace; so on a "+
			"large set of the rescaled system, an ultrafilter, the place of the index is a valuation ring "+
			"above p, and the prime of E it cuts out is one of the finitely many primes of E above p. One "+
			"of them, Q, is cut out on a large set: otherwise the sets where each is not cut out would "+
			"all be large and meet in a large set, by UltraFiniteMeet, disjoint from that large set. "+
			"AlgebraicValuationExists gives a valuation ring above p cutting out Q. For a ring O that "+
			"cuts out Q, AlgebraicValuationAutomorphism gives at every index of that set an automorphism "+
			"over E carrying O onto the place of the index: choose one there and the identity elsewhere."),
})}

var WittCoefficientRealized = wittCoefficientRealizedThm{family.Add(registry.ProofEntry{
	Name: "WittCoefficientRealized",
	Key:  "prop_52c28b2558d1f43a",
	Reading: "In a rescaled limit system read from a reference place O through conjugations, take " +
		"a finite set of Witt vectors over the tilt of O and carry it at each index by its conjugation " +
		"to the place of the index. On a large set of pairs of the rescaled system the carried set is " +
		"realized in the frame: each class it needs has a representative in the number field of the " +
		"pair, the image of a vector does not depend on the representatives and is a letter of the " +
		"frame, the images of sums, products and one are the sums, products and one of the frame, and " +
		"two vectors have one image exactly when the classes of their first L coordinates agree.",
	Deps: []registry.EntryLike{
		WittFrameRing,
		tensor_window.LocalSystemPlace,
		tensor_window.WindowResidueRing,
		tensor_window.WindowQuotientGroup,
		witt_vectors.WittFunctorial,
		valuation_tilt.AlgebraicValuationPowers,
		valuation_tilt.AlgebraicValuationLaws,
		valuation_tilt.AlgebraicNumbersGaloisHost,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀F:set(num → num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"finite(F)",
			"F ⊆ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
		},
		Conclusion: "{z:prod(num, D) | " +
			"    ∀c d:(num → num → set(complex)). " +
			"        c ∈ F ∧ d ∈ F ⇒ " +
			"        «image»(z, c) ∈ «frame»(z).carrier ∧ " +
			"        (∀k:num. " +
			"            k < L ⇒ " +
			"            (∃x:complex. " +
			"                x ∈ tilt_witt_conjugate(𝒥.conjugation(z), c, k, m) ∧ " +
			"                x ∈ 𝒥.system(fst(z)).base(snd(z)).carrier) ∧ " +
			"            (∀x:complex. " +
			"                x ∈ tilt_witt_conjugate(𝒥.conjugation(z), c, k, m) ∧ " +
			"                x ∈ 𝒥.system(fst(z)).base(snd(z)).carrier ⇒ " +
			"                witt_frame_coordinates(𝒥.system(fst(z)), " +
			"                    𝒥.prime, " +
			"                    L, " +
			"                    snd(z), " +
			"                    «image»(z, c), " +
			"                    k) = " +
			"                window_quotient_map(𝒥.system(fst(z)), " +
			"                    𝒥.prime, " +
			"                    1, " +
			"                    snd(z), " +
			"                    window_residue(𝒥.system(fst(z)), " +
			"                        snd(z), " +
			"                        window_constant(𝒥.system(fst(z)), snd(z), x))))) ∧ " +
			"        «image»(z, tilt_witt_ring(𝒥.prime, 𝒥.place).add(c, d)) = " +
			"        «frame»(z).add(«image»(z, c), «image»(z, d)) ∧ " +
			"        «image»(z, tilt_witt_ring(𝒥.prime, 𝒥.place).mul(c, d)) = " +
			"        «frame»(z).mul(«image»(z, c), «image»(z, d)) ∧ " +
			"        «image»(z, tilt_witt_ring(𝒥.prime, 𝒥.place).one) = «frame»(z).one ∧ " +
			"        («image»(z, c) = «image»(z, d) ⇔ (∀k:num. k < L ⇒ c(k, m) = d(k, m)))} ∈ " +
			"jet_system(𝒥).filter",
		Abbrev: Abbrev{
			{Name: "frame", Text: "λz:prod(num, D). witt_frame(𝒥.system(fst(z)), 𝒥.prime, L, snd(z))"},
			{Name: "image", Text: "λz:prod(num, D). λc:(num → num → set(complex)). " +
				"    witt_frame_coefficient(𝒥.system(fst(z)), " +
				"        𝒥.prime, " +
				"        L, " +
				"        m, " +
				"        snd(z), " +
				"        tilt_witt_conjugate(𝒥.conjugation(z), c))"},
		},
	},
		"The classes modulo p needed are the terms m of the first L coordinates of the vectors of the "+
			"finite set: finitely many, each with an algebraic representative integral at O. At an index of "+
			"the large set σ(z) is a ring isomorphism of O onto the place of the index that keeps p, so it "+
			"carries these representatives to representatives of the carried classes, integral at the place "+
			"of the index, inside the normal closure of the field they generate, a number field contained in "+
			"the field of the index on a large set, on which the precision also exceeds the valuation of p. "+
			"There two integral elements of the field are congruent modulo p at the place exactly when their "+
			"residues differ by a multiple of p, so the class of the residue depends on the class alone and "+
			"the classes inject. The conjugate is an isomorphism of the rings of Witt vectors over the two "+
			"tilts, and the term m is a homomorphism from the tilt to the quotient of the valuation ring by "+
			"p, so the coordinates of a sum or a product are the Witt polynomials in representatives of the "+
			"coordinates of the terms, which the residue and the projection carry to the operations of the "+
			"frame. A property of the inner systems of a large set of b holds along the iterated ultrafilter."),
})}

var WittCoefficientGhost = wittCoefficientGhostThm{family.Add(registry.ProofEntry{
	Name: "WittCoefficientGhost",
	Key:  "prop_385039a9ac90b54b",
	Reading: "In the setting of WittCoefficientRealized, with a root index m ≥ L − 1, the ghost " +
		"map of the frame carries the image of a carried Witt vector of the finite set to the class " +
		"modulo p^L of the residue of the conjugate of its evaluation at O: the realization is at " +
		"the place of the index, and the image of a Witt coefficient of an integer at a label is " +
		"read as the image of the integer under the label when the conjugation fixes it.",
	Deps: []registry.EntryLike{
		WittCoefficientRealized,
		witt_evaluation.WittEvaluationLifts,
		witt_evaluation.WittEvaluationReduction,
		witt_vectors.WittGhostCongruent,
		tensor_window.WindowResidueRing,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀F:set(num → num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L ≤ m + 1",
			"finite(F)",
			"F ⊆ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
		},
		Conclusion: "{z:prod(num, D) | " +
			"    ∀c:(num → num → set(complex)). " +
			"        c ∈ F ⇒ " +
			"        (∃u:complex. u ∈ «value»(z, c) ∧ u ∈ 𝒥.system(fst(z)).base(snd(z)).carrier) ∧ " +
			"        (∀u:complex. " +
			"            u ∈ «value»(z, c) ∧ u ∈ 𝒥.system(fst(z)).base(snd(z)).carrier ⇒ " +
			"            witt_frame_ghost(𝒥.system(fst(z)), " +
			"                𝒥.prime, " +
			"                L, " +
			"                m, " +
			"                snd(z), " +
			"                witt_frame_coefficient(𝒥.system(fst(z)), " +
			"                    𝒥.prime, " +
			"                    L, " +
			"                    m, " +
			"                    snd(z), " +
			"                    tilt_witt_conjugate(𝒥.conjugation(z), c))) = " +
			"            window_quotient_map(𝒥.system(fst(z)), " +
			"                𝒥.prime, " +
			"                L, " +
			"                snd(z), " +
			"                window_residue(𝒥.system(fst(z)), " +
			"                    snd(z), " +
			"                    window_constant(𝒥.system(fst(z)), snd(z), u))))} ∈ " +
			"jet_system(𝒥).filter",
		Abbrev: Abbrev{
			{Name: "value", Text: "λz:prod(num, D). λc:(num → num → set(complex)). " +
				"    image(permutation_map(𝒥.conjugation(z)), witt_evaluation(𝒥.prime, 𝒥.place, 0, L, c))"},
		},
	},
		"At an index of the large set σ(z) carries the evaluation at O of a vector to the evaluation, "+
			"at the place of the index, of its conjugate: the ghost components are polynomials in "+
			"representatives and σ(z) keeps p. Take representatives x(k) in the field of the classes that "+
			"are the terms m of the coordinates k < L of the conjugate. The power p^(m − L + 1) of x(k) "+
			"represents the term L − 1 of the coordinate, so p^k times the power p^(m − k) of x(k) is "+
			"congruent modulo p^L to the term of index k of the ghost component the evaluation is built "+
			"on: raising to the power p turns a congruence modulo p^j into one modulo p^(j + 1). The same "+
			"holds in the ring of the index for the chosen representatives of the classes of the "+
			"residues, the terms of index at least L being multiples of p^L. So the ghost of the image is "+
			"the class of the residue of a representative of the conjugated evaluation, and two "+
			"representatives in the field differ by p^L times an integral element of the field."),
})}

var WittFrameBracket = wittFrameBracketThm{family.Add(registry.ProofEntry{
	Name: "WittFrameBracket",
	Key:  "prop_4aeff0f8dbcbc7e1",
	Reading: "In a rescaled limit system of scale κ read from a reference place through " +
		"conjugations, the pull of the weighted window of f by the image in the frame of the " +
		"conjugate of the bracket of an element of the tilt of value y is the weighted window " +
		"of the greater of the floor and f − κ · y / r: the bracket lowers the energy by κ · y.",
	Deps: []registry.EntryLike{
		WittProfileFamily,
		WittFrameWindowRules,
		WittCoefficientRealized,
		tensor_window.LocalSystemPlace,
		valuation_tilt.TiltValueStable,
		valuation_tilt.TiltValueGroup,
		valuation_tilt.AlgebraicValuationConjugate,
		probe_limit.ProbeLimitDescentCriterion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀w:(num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f)",
			"w ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ≠ tilt_ring(𝒥.prime, 𝒥.place).zero",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            λy:num. " +
			"                witt_frame(𝒥.system(fst(z)), 𝒥.prime, L, snd(z)).mul(witt_frame_coefficient( " +
			"                        𝒥.system(fst(z)), " +
			"                        𝒥.prime, " +
			"                        L, " +
			"                        m, " +
			"                        snd(z), " +
			"                        tilt_witt_conjugate(𝒥.conjugation(z), " +
			"                            witt_teichmuller(tilt_ring(𝒥.prime, 𝒥.place), w))), " +
			"                    y), " +
			"            additive_group(witt_frame(𝒥.system(fst(z)), 𝒥.prime, L, snd(z))), " +
			"            depth_site(a), " +
			"            witt_frame_window(𝒥.system, 𝒥.prime, L, m, I, a, f, z)), " +
			"    witt_frame_window(𝒥.system, " +
			"        𝒥.prime, " +
			"        L, " +
			"        m, " +
			"        I, " +
			"        a, " +
			"        λξ:(num → real). max(a, f(ξ) - 𝒥.scale * tilt_value(𝒥.prime, 𝒥.place, w) / ξ(1))))",
	},
		"The conjugate of the bracket is the bracket of the conjugate of the element, an element "+
			"of the tilt of the place of the index with the same value, the conjugation keeping "+
			"values. Its image is the bracket of the class of the term m of that element, the root of "+
			"order p^m. If that class is zero the value is at least p^m · log p, the pull is the tap "+
			"and the window on the right is the floor, the energy of f being at most p^(m − L) · κ · "+
			"log p. Otherwise a representative in the field of the index is a scalar of the inner "+
			"system whose valuation is the scale times y / p^m, the bracket of its residue lifts the "+
			"image, and the rule for brackets of a family, with the assigned valuation p^m times that "+
			"of the scalar, gives the pull on the Witt vectors over the ring, which descends."),
})}

var ProbeCorrectionGreatest = probeCorrectionGreatestThm{family.Add(registry.ProofEntry{
	Name: "ProbeCorrectionGreatest",
	Key:  "prop_d7cb6786ef8e6fd5",
	Reading: "In a limit system let F be a probe above the tap at a floor and α homomorphisms " +
		"into its groups. The correction of F along α is a probe between the tap and F which α " +
		"kills, its pull along α being the tap, and it is the greatest such probe. Its capacity " +
		"above the floor is the capacity of F less the capacity of the pull of F: the capacity " +
		"lost to the correction is that of a fresh witness, not the cost of a particular value.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeTransferOn,
		probe_lattice.ProbeTransferGreatest,
		probe_lattice.ProbeTapCopySupplied,
		probe_lattice.ProbePullOn,
		probe_limit.ProbeLimitTransferGreatest,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Z:(D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"{i:D | abelian_group_on(Z(i)) ∧ finite(Z(i).carrier) ∧ group_homomorphism(Z(i), X(i), α(i))} ∈ U",
			"probe_limit_on(U, K, ν, X, λi:D. I, F)",
			"probe_limit_below(U, K, p, «floor», F)",
		},
		Conclusion: "probe_limit_on(U, K, ν, X, λi:D. I, «corrected») ∧ " +
			"probe_limit_below(U, K, p, «floor», «corrected») ∧ " +
			"probe_limit_below(U, K, p, «corrected», F) ∧ " +
			"probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    λi:D. probe_pull(K(i), α(i), Z(i), depth_site(a), «corrected»(i)), " +
			"    «source») ∧ " +
			"(∀G:(D → cone_probe(A)). " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, G) ∧ " +
			"    probe_limit_below(U, K, p, «floor», G) ∧ " +
			"    probe_limit_below(U, K, p, G, F) ∧ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_pull(K(i), α(i), Z(i), depth_site(a), G(i)), " +
			"        «source») ⇒ " +
			"    probe_limit_below(U, K, p, G, «corrected»)) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_capacity(K(i), p(i), «corrected»(i), depth_site(a)), " +
			"    λi:D. " +
			"        probe_capacity(K(i), p(i), F(i), depth_site(a)) - " +
			"        probe_capacity(K(i), " +
			"            p(i), " +
			"            probe_pull(K(i), α(i), Z(i), depth_site(a), F(i)), " +
			"            depth_site(a)))",
		Abbrev: Abbrev{
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
			{Name: "source", Text: "λi:D. probe_tap(K(i), Z(i), I, depth_site(a))"},
			{Name: "corrected", Text: "λi:D. probe_correction(K(i), α(i), Z(i), I, depth_site(a), F(i))"},
		},
	},
		"The correction is the transfer of the tap of the source groups with the upper bound F. At "+
			"each index it is a probe, and its length is that of F less the directed defect of the pull of "+
			"F given the tap of the source, which is the capacity of the pull because the pull contains "+
			"that tap. A reading of the correction on x is a witness w tapped at the floor with F read on "+
			"x less the image of w: with w the identity the tap of x supplies it in the limit, F being "+
			"above the tap; F is supplied on the image of w and hence on x; and on an image x the witness "+
			"may be taken to be the argument. That it is the greatest is ProbeLimitTransferGreatest."),
})}

var ProbeCorrectionMeet = probeCorrectionMeetThm{family.Add(registry.ProofEntry{
	Name: "ProbeCorrectionMeet",
	Key:  "prop_fa2b0c56bc248aba",
	Reading: "Corrections are added one map at a time: in a limit system the " +
		"correction along a second family of homomorphisms of the correction along a first " +
		"is the meet of the two corrections of the probe, does not depend on the order, " +
		"and is the greatest probe between the tap and the probe that both families kill.",
	Deps: []registry.EntryLike{
		ProbeCorrectionGreatest,
		probe_limit.ProbeLimitMeetLattice,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbeMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Z₁ Z₂:(D → group_ops(num)). " +
			"∀α β:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"{i:D | " +
				"    abelian_group_on(Z₁(i)) ∧ " +
				"    finite(Z₁(i).carrier) ∧ " +
				"    group_homomorphism(Z₁(i), X(i), α(i)) ∧ " +
				"    abelian_group_on(Z₂(i)) ∧ " +
				"    finite(Z₂(i).carrier) ∧ " +
				"    group_homomorphism(Z₂(i), X(i), β(i))} ∈ " +
				"U",
			"probe_limit_on(U, K, ν, X, λi:D. I, F)",
			"probe_limit_below(U, K, p, «floor», F)",
		},
		Conclusion: "probe_limit_below(U, K, p, «both», «meet») ∧ " +
			"probe_limit_below(U, K, p, «meet», «both») ∧ " +
			"probe_limit_below(U, K, p, «both», «swapped») ∧ " +
			"probe_limit_below(U, K, p, «swapped», «both») ∧ " +
			"(∀G:(D → cone_probe(A)). " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, G) ∧ " +
			"    probe_limit_below(U, K, p, «floor», G) ∧ " +
			"    probe_limit_below(U, K, p, G, F) ∧ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_pull(K(i), α(i), Z₁(i), depth_site(a), G(i)), " +
			"        λi:D. probe_tap(K(i), Z₁(i), I, depth_site(a))) ∧ " +
			"    probe_limit_below(U, " +
			"        K, " +
			"        p, " +
			"        λi:D. probe_pull(K(i), β(i), Z₂(i), depth_site(a), G(i)), " +
			"        λi:D. probe_tap(K(i), Z₂(i), I, depth_site(a))) ⇒ " +
			"    probe_limit_below(U, K, p, G, «both»))",
		Abbrev: Abbrev{
			{Name: "floor", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(a))"},
			{Name: "first", Text: "λi:D. probe_correction(K(i), α(i), Z₁(i), I, depth_site(a), F(i))"},
			{Name: "second", Text: "λi:D. probe_correction(K(i), β(i), Z₂(i), I, depth_site(a), F(i))"},
			{Name: "both", Text: "λi:D. probe_correction(K(i), β(i), Z₂(i), I, depth_site(a), «first»(i))"},
			{Name: "swapped", Text: "λi:D. probe_correction(K(i), α(i), Z₁(i), I, depth_site(a), «second»(i))"},
			{Name: "meet", Text: "λi:D. probe_meet(K(i), «first»(i), «second»(i))"},
		},
	},
		"By ProbeCorrectionGreatest the first correction is a probe above the tap, so the "+
			"second applies to it. A probe below a correction is killed by its map, pulls being "+
			"monotone, so the double correction is below both corrections, hence below their meet; "+
			"and the meet is below the first correction and killed by the second map, hence below "+
			"the double correction, the greatest such probe. The meet is symmetric, and a probe "+
			"killed by both maps is below the first correction and then below the double one."),
})}

var ProbeCorrectionContracts = probeCorrectionContractsThm{family.Add(registry.ProofEntry{
	Name: "ProbeCorrectionContracts",
	Key:  "prop_35ab9bc44c53ceaa",
	Reading: "In a limit system the correction along a family of homomorphisms is monotone " +
		"and contracts increments: for a probe below another, both above the tap, the correction " +
		"of the lower is below that of the upper, and the difference of the capacities of the " +
		"corrections lies between zero and the difference of the capacities of the probes.",
	Deps: []registry.EntryLike{
		ProbeCorrectionGreatest,
		probe_lattice.ProbePullContracts,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Z:(D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"{i:D | abelian_group_on(Z(i)) ∧ finite(Z(i).carrier) ∧ group_homomorphism(Z(i), X(i), α(i))} ∈ U",
			"probe_limit_on(U, K, ν, X, λi:D. I, F)",
			"probe_limit_on(U, K, ν, X, λi:D. I, G)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), X(i), I, depth_site(a)), G)",
			"probe_limit_below(U, K, p, G, F)",
		},
		Conclusion: "probe_limit_below(U, K, p, «correct»(G), «correct»(F)) ∧ " +
			"ultra_below(U, λi:D. &0, λi:D. «capacity»(«correct»(F), i) - «capacity»(«correct»(G), i)) ∧ " +
			"ultra_below(U, " +
			"    λi:D. «capacity»(«correct»(F), i) - «capacity»(«correct»(G), i), " +
			"    λi:D. «capacity»(F, i) - «capacity»(G, i))",
		Abbrev: Abbrev{
			{Name: "correct", Text: "λB:(D → cone_probe(A)). λi:D. " +
				"    probe_correction(K(i), α(i), Z(i), I, depth_site(a), B(i))"},
			{Name: "capacity", Text: "λB:(D → cone_probe(A)). λi:D. " +
				"    probe_capacity(K(i), p(i), B(i), depth_site(a))"},
		},
	},
		"The correction of the lower probe is between the tap and the upper probe and is killed, so it "+
			"is below the correction of the upper one, the greatest such. By the capacity formula of "+
			"ProbeCorrectionGreatest the difference of the capacities of the corrections is the difference "+
			"of the capacities of the probes less that of their pulls, and the pull of the lower probe is "+
			"below the pull of the upper, so the latter difference is not negative as a class."),
})}

var WittColumnCapacity = wittColumnCapacityThm{family.Add(registry.ProofEntry{
	Name: "WittColumnCapacity",
	Key:  "prop_851a5a446f3eddb8",
	Reading: "Capacity from columns. In a rescaled limit system of scale κ read from a " +
		"reference place through conjugations, on the tuples of r letters of a frame, take the " +
		"master probe of constant energy κ · x on a range of radii, x the value of a bracket and at " +
		"most p^(m − L) · log p, corrected by finitely many columns of Witt vectors over the tilt " +
		"of the reference place, carried to each index by its conjugation. Its capacity above the " +
		"floor, the cost on r fresh independent letters of the frame, is the length of the quotient " +
		"of the free module of rank r by the columns, the multiples of p^L and the multiples of the " +
		"bracket, times the integral of κ / r over the range against the measure of windows.",
	Deps: []registry.EntryLike{
		ProbeCorrectionGreatest,
		ProbeCorrectionMeet,
		WittFrameWindowRules,
		WittFrameShift,
		WittFrameBracket,
		WittCoefficientRealized,
		WittFrameRing,
		witt_evaluation.TiltChainExists,
		witt_evaluation.TiltLengthOfChain,
		witt_evaluation.TiltLengthAdditive,
		witt_evaluation.TiltLengthRegular,
		witt_evaluation.WittBracketCancel,
		witt_vectors.WittFrobeniusCharacteristic,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbePullSurjective,
		window_supply.ResidueSaturation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n r:num. " +
			"∀M:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a l u:real. " +
			"∀w:(num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L < m",
			"0 < r",
			"fst(I) < snd(I)",
			"&0 < l",
			"l < u",
			"∀k j:num. k < r ∧ j < n ⇒ M(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ≠ tilt_ring(𝒥.prime, 𝒥.place).zero",
			"&0 < tilt_value(𝒥.prime, 𝒥.place, w)",
			"tilt_value(𝒥.prime, 𝒥.place, w) ≤ &𝒥.prime ^ (m - L) * log(&𝒥.prime)",
		},
		Conclusion: "tilt_finite_length(𝒥.prime, 𝒥.place, «cokernel») ∧ " +
			"ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        witt_column_probe(𝒥, " +
			"            L, " +
			"            m, " +
			"            n, " +
			"            r, " +
			"            M, " +
			"            I, " +
			"            a, " +
			"            momentum_energy_slab(a, 𝒥.scale * tilt_value(𝒥.prime, 𝒥.place, w), l, u)), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        window_integral(I, momentum_energy_slab(&0, 𝒥.scale, l, u)) * " +
			"        tilt_length(𝒥.prime, 𝒥.place, «cokernel»))",
		Abbrev: Abbrev{
			{Name: "free", Text: "free_module_record(tilt_witt_ring(𝒥.prime, 𝒥.place), {k:num | k < r})"},
			{Name: "cokernel", Text: "quotient_module(«free», " +
				"    module_span(tilt_witt_ring(𝒥.prime, 𝒥.place), " +
				"        «free», " +
				"        {λk:num. COND(k < r, M(k, j), tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | j:num | j < n} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                integer_map(tilt_witt_ring(𝒥.prime, 𝒥.place), int_of_num(𝒥.prime ^ L)), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                witt_teichmuller(tilt_ring(𝒥.prime, 𝒥.place), w), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r}))"},
		},
	},
		"The entries are finitely many Witt vectors whose conjugates are realized in the frame on a "+
			"large set; at each index the conjugation is an isomorphism of the Witt vectors over the two "+
			"tilts that keeps values, so it keeps the lengths of the quotients and the chains below. The "+
			"power p^L is zero in the frame and a column that is a multiple of the bracket kills the "+
			"master by WittFrameBracket, so the corrected probe depends on the span alone. Filter the "+
			"span and the quotient by cyclic steps, each killed by p and by a bracket of value y at most "+
			"x. Adding the column of a step lowers the capacity by that of its pull, a probe on one copy "+
			"below the master and killed by p and by the bracket of y: it is below the weighted window of "+
			"energy κ · y corrected by p, whose capacity is at most y times the integral, because on a "+
			"finite field of Witt vectors multiplication by p is truncation, Frobenius and the shift, and "+
			"the shift pulls the window back exactly. The bounds of all the steps add to the capacity r · "+
			"L · x times the integral of the master, which the whole chain removes, so each is attained."),
})}

var WittColumnLattice = wittColumnLatticeThm{family.Add(registry.ProofEntry{
	Name: "WittColumnLattice",
	Key:  "prop_8adfa282061cb7f7",
	Reading: "In the setting of WittColumnCapacity the probe of a matrix of columns depends " +
		"only on the module the columns span with the multiples of p^L and of the bracket: one " +
		"such probe is below another exactly when its module contains the other's. The probe of " +
		"two lists of columns put together is the meet of their probes, and the probe of a list " +
		"spanning the intersection of two of the modules is the join of the two probes.",
	Deps: []registry.EntryLike{
		WittColumnCapacity,
		ProbeCorrectionMeet,
		ProbeCorrectionGreatest,
		witt_evaluation.TiltLengthAdditive,
		witt_evaluation.TiltLengthBounds,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m r n₁ n₂ n₃:num. " +
			"∀M₁ M₂ M₃:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a l u:real. " +
			"∀w:(num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L < m",
			"0 < r",
			"fst(I) < snd(I)",
			"&0 < l",
			"l < u",
			"∀k j:num. " +
				"    k < r ⇒ " +
				"    M₁(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"    M₂(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"    M₃(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ≠ tilt_ring(𝒥.prime, 𝒥.place).zero",
			"&0 < tilt_value(𝒥.prime, 𝒥.place, w)",
			"tilt_value(𝒥.prime, 𝒥.place, w) ≤ &𝒥.prime ^ (m - L) * log(&𝒥.prime)",
		},
		Conclusion: "(window_below(jet_system(𝒥), «probe»(n₂, M₂), «probe»(n₁, M₁)) ⇔ " +
			"    «span»(n₁, M₁) ⊆ «span»(n₂, M₂)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    «probe»(n₁ + n₂, λk:num. λj:num. COND(j < n₁, M₁(k, j), M₂(k, j - n₁))), " +
			"    window_meet(jet_system(𝒥), «probe»(n₁, M₁), «probe»(n₂, M₂))) ∧ " +
			"(«span»(n₃, M₃) = «span»(n₁, M₁) ∩ «span»(n₂, M₂) ⇒ " +
			"    window_equal(jet_system(𝒥), " +
			"        «probe»(n₃, M₃), " +
			"        window_join(jet_system(𝒥), «probe»(n₁, M₁), «probe»(n₂, M₂))))",
		Abbrev: Abbrev{
			{Name: "probe", Text: "λn:num. λM:(num → num → num → num → set(complex)). " +
				"    witt_column_probe(𝒥, " +
				"        L, " +
				"        m, " +
				"        n, " +
				"        r, " +
				"        M, " +
				"        I, " +
				"        a, " +
				"        momentum_energy_slab(a, 𝒥.scale * tilt_value(𝒥.prime, 𝒥.place, w), l, u))"},
			{Name: "span", Text: "λn:num. λM:(num → num → num → num → set(complex)). " +
				"    module_span(tilt_witt_ring(𝒥.prime, 𝒥.place), " +
				"        free_module_record(tilt_witt_ring(𝒥.prime, 𝒥.place), {k:num | k < r}), " +
				"        {λk:num. COND(k < r, M(k, j), tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | j:num | j < n} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                integer_map(tilt_witt_ring(𝒥.prime, 𝒥.place), int_of_num(𝒥.prime ^ L)), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                witt_teichmuller(tilt_ring(𝒥.prime, 𝒥.place), w), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r})"},
		},
	},
		"Columns that kill a probe still kill it after a scalar, and sums of them kill it, so a "+
			"probe killed by a list is killed by its span, and the probe of a larger module is below "+
			"that of a smaller. The probe of two lists together is the meet, by ProbeCorrectionMeet. If "+
			"the probe of the second module is below that of the first it equals the probe of the sum of "+
			"the modules, so the two quotients have one length by WittColumnCapacity, the range of radii "+
			"having positive measure; the length of the sum modulo the second module is then zero, and a "+
			"nonzero module has positive length. The probe of the intersection is above the join, and "+
			"the lengths of a sum and an intersection with the modular law of capacities give equality."),
})}

var WittColumnPull = wittColumnPullThm{family.Add(registry.ProofEntry{
	Name: "WittColumnPull",
	Key:  "prop_d3d0610625ba2f57",
	Reading: "In the setting of WittColumnCapacity, the pull of the probe of a module of columns " +
		"along the action of a matrix of Witt vectors over the tilt of the reference place, conjugated " +
		"to each index, from the tuples of r' letters to the tuples of r letters, is the probe, under " +
		"the master of the same window on the source, of the preimage of the module under the matrix.",
	Deps: []registry.EntryLike{
		WittColumnCapacity,
		WittColumnLattice,
		ProbeCorrectionGreatest,
		WittFrameWindowRules,
		witt_evaluation.TiltLengthAdditive,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m r r' n n':num. " +
			"∀M M' N:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a l u:real. " +
			"∀w:(num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L < m",
			"0 < r",
			"0 < r'",
			"fst(I) < snd(I)",
			"&0 < l",
			"l < u",
			"∀k j:num. " +
				"    M(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"    M'(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"    N(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier",
			"w ≠ tilt_ring(𝒥.prime, 𝒥.place).zero",
			"&0 < tilt_value(𝒥.prime, 𝒥.place, w)",
			"tilt_value(𝒥.prime, 𝒥.place, w) ≤ &𝒥.prime ^ (m - L) * log(&𝒥.prime)",
			"«span»(r', n', M') = " +
				"{v:num → num → num → set(complex) | " +
				"    v ∈ free_module_record(tilt_witt_ring(𝒥.prime, 𝒥.place), {k:num | k < r'}).carrier ∧ " +
				"    (λk:num. " +
				"        COND(k < r, " +
				"            module_sum(tilt_witt_ring(𝒥.prime, 𝒥.place).add, " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero, " +
				"                {j:num | j < r'}, " +
				"                λj:num. tilt_witt_ring(𝒥.prime, 𝒥.place).mul(N(k, j), v(j))), " +
				"            tilt_witt_ring(𝒥.prime, 𝒥.place).zero)) ∈ " +
				"    «span»(r, n, M)}",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            witt_frame_matrix(𝒥.system(fst(z)), " +
			"                𝒥.prime, " +
			"                L, " +
			"                m, " +
			"                r', " +
			"                r, " +
			"                λk:num. λj:num. tilt_witt_conjugate(𝒥.conjugation(z), N(k, j)), " +
			"                snd(z)), " +
			"            witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, r', snd(z)), " +
			"            depth_site(a), " +
			"            witt_column_probe(𝒥, L, m, n, r, M, I, a, «slab», z)), " +
			"    witt_column_probe(𝒥, L, m, n', r', M', I, a, «slab»))",
		Abbrev: Abbrev{
			{Name: "slab", Text: "momentum_energy_slab(a, 𝒥.scale * tilt_value(𝒥.prime, 𝒥.place, w), l, u)"},
			{Name: "span", Text: "λr:num. λn:num. λM:(num → num → num → num → set(complex)). " +
				"    module_span(tilt_witt_ring(𝒥.prime, 𝒥.place), " +
				"        free_module_record(tilt_witt_ring(𝒥.prime, 𝒥.place), {k:num | k < r}), " +
				"        {λk:num. COND(k < r, M(k, j), tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | j:num | j < n} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                integer_map(tilt_witt_ring(𝒥.prime, 𝒥.place), int_of_num(𝒥.prime ^ L)), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r} ∪ " +
				"        {λk:num. " +
				"            COND(k = i, " +
				"                witt_teichmuller(tilt_ring(𝒥.prime, 𝒥.place), w), " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).zero) | " +
				"        i:num | " +
				"        i < r})"},
		},
	},
		"A matrix over the frame preserves the supply of the coordinate windows, by the stability "+
			"under scalars and addition, so the pull is below the master on the source, and it is "+
			"killed by every column of the preimage: it is below the probe of the preimage. Its "+
			"capacity is that of the probe of the module less that of the probe of the module with the "+
			"columns of the matrix added, the matrix being one more correction, which by "+
			"WittColumnCapacity is the integral times the length of the sum modulo the module; that "+
			"quotient is the source modulo the preimage, so the two comparable probes have one capacity."),
})}

var WittColumnLiteral = wittColumnLiteralThm{family.Add(registry.ProofEntry{
	Name: "WittColumnLiteral",
	Key:  "prop_726a73cb578eddce",
	Reading: "Restriction to arithmetic inputs. For a number field Galois over the " +
		"rationals and unramified at p, fixed by the conjugations of the system, the map " +
		"from its integers modulo p^L to the tuples of the frame given by r distinct labels " +
		"keeps, on a window that depends on the radius only and is simple for p, the whole " +
		"capacity of the master: for probes between the tap and the master the pull along it " +
		"preserves capacities and directed defects, hence the order, the meets and the joins.",
	Deps: []registry.EntryLike{
		WittFrameWindowRules,
		WittFrameShift,
		WittCoefficientRealized,
		WittFrameRing,
		witt_evaluation.WittCoefficientEmbeddings,
		galois_primes.UnramifiedEmbeddingComponents,
		probe_lattice.ProbePullInterval,
		probe_lattice.ProbePullContracts,
		window_supply.ResidueSaturation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m r:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀h:(num → permutation(complex)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀G G':(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"0 < r",
			"∀k:num. k < r ⇒ h(k) ∈ nf_group(𝒥.field).carrier",
			"∀k j:num. k < r ∧ j < r ∧ h(k) = h(j) ⇒ k = j",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f)",
			"∀ξ η:(num → real). ξ ∈ momentum_cone(I) ∧ η ∈ momentum_cone(I) ∧ ξ(1) = η(1) ⇒ f(ξ) = f(η)",
			"momentum_orbit_simple(𝒥.prime, I, a, f)",
			"«between»(G)",
			"«between»(G')",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), «pull»(G), depth_site(a)), " +
			"    window_capacity(jet_system(𝒥), G, depth_site(a))) ∧ " +
			"ultra_equal(jet_system(𝒥).filter, " +
			"    window_defect(jet_system(𝒥), «pull»(G'), «pull»(G)), " +
			"    window_defect(jet_system(𝒥), G', G))",
		Abbrev: Abbrev{
			{Name: "between", Text: "λB:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"    probe_limit_on(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        λz:prod(num, D). witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, r, snd(z)), " +
				"        λz:prod(num, D). I, " +
				"        B) ∧ " +
				"    window_below(jet_system(𝒥), " +
				"        λz:prod(num, D). " +
				"            probe_tap(window_field(jet_system(𝒥), z), " +
				"                witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, r, snd(z)), " +
				"                I, " +
				"                depth_site(a)), " +
				"        B) ∧ " +
				"    window_below(jet_system(𝒥), B, witt_frame_master(𝒥.system, 𝒥.prime, L, m, r, I, a, f))"},
			{Name: "pull", Text: "λB:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        arithmetic_frame_map(𝒥, L, m, ρ, r, h, z), " +
				"        additive_group(Q(z)), " +
				"        depth_site(a), " +
				"        B(z))"},
		},
	},
		"In an integral basis the integers modulo p^L are the tuples of integers modulo p^L, "+
			"the Witt vectors of the prime field in each coordinate, and on a window simple for p "+
			"the pull of the weighted window to those keeps its capacity: completed to a full "+
			"period, the join of the windows is the tap, by the shift and the saturation of "+
			"residues on the first digit. The coordinates in the basis and the components at the "+
			"labels of the Galois group differ by a matrix over the frame invertible because p is "+
			"unramified, the conjugation fixing the field and so carrying the coefficients at the "+
			"reference place to those at the place of the index, and matrices preserve the supply "+
			"of the coordinate windows, so the map to all the components keeps the capacity of the "+
			"master, and so does the map to r of them, the master there being below it. A pull that "+
			"preserves the increment between the ends of an interval preserves every defect in it."),
})}

var WittColumnPieces = wittColumnPiecesThm{family.Add(registry.ProofEntry{
	Name: "WittColumnPieces",
	Key:  "prop_437f1d72c72a6554",
	Reading: "Refinement. In a rescaled limit system of positive scale let two windows that " +
		"descend to the frame rise above the floor on disjoint sets of momenta. Probes on the tuples " +
		"of the frame between the tap and the masters of the two windows have additive capacity: the " +
		"capacity of their join is the sum of their capacities. And the master of the greater of the " +
		"two windows, corrected by a matrix of columns, is the join of the two corrected masters.",
	Deps: []registry.EntryLike{
		WittFrameWindowRules,
		ProbeCorrectionGreatest,
		ProbeCorrectionContracts,
		probe_lattice.ProbeContraction,
		probe_lattice.ProbePullJoin,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n r:num. " +
			"∀M:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂:((num → real) → real). " +
			"∀G₁ G₂:(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < r",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f₁)",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f₂)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f₁(ξ) = a ∨ f₂(ξ) = a",
			"∀k j:num. k < r ∧ j < n ⇒ M(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
			"«between»(G₁, f₁)",
			"«between»(G₂, f₂)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), window_join(jet_system(𝒥), G₁, G₂), depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        window_capacity(jet_system(𝒥), G₁, depth_site(a), z) + " +
			"        window_capacity(jet_system(𝒥), G₂, depth_site(a), z)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    witt_column_probe(𝒥, L, m, n, r, M, I, a, λξ:(num → real). max(f₁(ξ), f₂(ξ))), " +
			"    window_join(jet_system(𝒥), " +
			"        witt_column_probe(𝒥, L, m, n, r, M, I, a, f₁), " +
			"        witt_column_probe(𝒥, L, m, n, r, M, I, a, f₂)))",
		Abbrev: Abbrev{
			{Name: "between", Text: "λB:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λf:((num → real) → real). " +
				"    probe_limit_on(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        λz:prod(num, D). witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, r, snd(z)), " +
				"        λz:prod(num, D). I, " +
				"        B) ∧ " +
				"    window_below(jet_system(𝒥), " +
				"        λz:prod(num, D). " +
				"            probe_tap(window_field(jet_system(𝒥), z), " +
				"                witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, r, snd(z)), " +
				"                I, " +
				"                depth_site(a)), " +
				"        B) ∧ " +
				"    window_below(jet_system(𝒥), B, witt_frame_master(𝒥.system, 𝒥.prime, L, m, r, I, a, f))"},
		},
	},
		"The sum of the capacities less the capacity of the join is not negative and can only grow "+
			"when the two probes are enlarged, joins contracting increments; for the two masters it is "+
			"zero, the join being the master of the greater window, whose integral is the sum of the "+
			"two. For the corrected masters, the pull of a master along the matrix is below the master "+
			"of the same window on the source, so the additivity applies to the two pulls and to the "+
			"two corrections: the capacity of the correction of the join is the sum of those of the "+
			"corrections, which is the capacity of their join, and the join is below it by monotonicity."),
})}

var WittColumnMonotone = wittColumnMonotoneThm{family.Add(registry.ProofEntry{
	Name: "WittColumnMonotone",
	Key:  "prop_fddce59660170b1e",
	Reading: "Integration. In a rescaled limit system of positive scale, for two windows that " +
		"descend to the frame, one below the other, the master of the lower corrected by a matrix " +
		"of columns is below that of the upper, and the capacities of the two corrected masters " +
		"differ by at most r · L times the integral of the difference of the windows: the " +
		"capacity of a corrected master is continuous in the window for the distance in the mean.",
	Deps: []registry.EntryLike{
		WittFrameWindowRules,
		ProbeCorrectionContracts,
		WittCoefficientRealized,
		probe_lattice.ProbePullContracts,
		probe_lattice.ProbeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n r:num. " +
			"∀M:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < r",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f)",
			"witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, g)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ g(ξ)",
			"∀k j:num. k < r ∧ j < n ⇒ M(k, j) ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier",
		},
		Conclusion: "window_below(jet_system(𝒥), «probe»(f), «probe»(g)) ∧ " +
			"ultra_below(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        window_capacity(jet_system(𝒥), «probe»(g), depth_site(a), z) - " +
			"        window_capacity(jet_system(𝒥), «probe»(f), depth_site(a), z), " +
			"    λz:prod(num, D). &r * &L * window_integral(I, λξ:(num → real). g(ξ) - f(ξ)))",
		Abbrev: Abbrev{
			{Name: "probe", Text: "λh:((num → real) → real). witt_column_probe(𝒥, L, m, n, r, M, I, a, h)"},
		},
	},
		"The weighted window of the lower window is below that of the upper, with the "+
			"directed defect L times the integral of the difference, by WittFrameWindowRules; "+
			"the pulls along the r coordinates and their join contract defects, so the masters "+
			"are ordered with the difference of capacities at most r · L times the integral. "+
			"The correction is monotone and contracts increments, by ProbeCorrectionContracts."),
})}

var WittFrameJetCapacity = wittFrameJetCapacityThm{family.Add(registry.ProofEntry{
	Name: "WittFrameJetCapacity",
	Key:  "prop_93a664d7c775f8a9",
	Reading: "Frame jets. On one copy of the frame, for an order j, a shift s and an energy " +
		"bound n with j + n ≤ L + 1, one Witt vector over the tilt of the reference place, " +
		"conjugated to each index, serves every window that depends on the radius only, descends to " +
		"the frame and has energy at most n · κ · log p / p^s: the weighted window corrected by the " +
		"power j of the generator at the shift s is the pull of the weighted window by that vector, " +
		"and its capacity is j times the integral of the height against the measure of windows.",
	Deps: []registry.EntryLike{
		WittColumnCapacity,
		WittColumnPull,
		WittColumnPieces,
		WittColumnMonotone,
		WittFrameWindowRules,
		witt_evaluation.WittEnergyTruncation,
		witt_evaluation.TiltLengthLayers,
		witt_evaluation.SlotValueBracket,
		probe_limit.ProbeLimitClosed,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n s j:num. " +
			"∀I:prod(real, real). " +
			"∀a:real.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L < m",
			"0 < n",
			"0 < j",
			"j + n ≤ L + 1",
			"fst(I) < snd(I)",
		},
		Conclusion: "∃c:(num → num → set(complex)). " +
			"    c ∈ tilt_witt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
			"    (∀f:((num → real) → real). " +
			"        witt_frame_bound(𝒥.prime, 𝒥.scale, L, m, I, a, f) ∧ " +
			"        (∀ξ η:(num → real). " +
			"            ξ ∈ momentum_cone(I) ∧ η ∈ momentum_cone(I) ∧ ξ(1) = η(1) ⇒ f(ξ) = f(η)) ∧ " +
			"        (∀ξ:(num → real). " +
			"            ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ " +
			"            &𝒥.prime ^ s * (ξ(1) * (f(ξ) - a)) ≤ &n * (𝒥.scale * log(&𝒥.prime))) ⇒ " +
			"        window_equal(jet_system(𝒥), " +
			"            «jet»(f), " +
			"            λz:prod(num, D). " +
			"                probe_pull(window_field(jet_system(𝒥), z), " +
			"                    witt_frame_matrix(𝒥.system(fst(z)), " +
			"                        𝒥.prime, " +
			"                        L, " +
			"                        m, " +
			"                        1, " +
			"                        1, " +
			"                        λk:num. λi:num. tilt_witt_conjugate(𝒥.conjugation(z), c), " +
			"                        snd(z)), " +
			"                    witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, 1, snd(z)), " +
			"                    depth_site(a), " +
			"                    witt_frame_master(𝒥.system, 𝒥.prime, L, m, 1, I, a, f, z))) ∧ " +
			"        ultra_equal(jet_system(𝒥).filter, " +
			"            window_capacity(jet_system(𝒥), «jet»(f), depth_site(a)), " +
			"            λz:prod(num, D). &j * window_integral(I, λξ:(num → real). f(ξ) - a)))",
		Abbrev: Abbrev{
			{Name: "jet", Text: "λf:((num → real) → real). " +
				"    witt_column_probe(𝒥, " +
				"        L, " +
				"        m, " +
				"        1, " +
				"        1, " +
				"        λk:num. λi:num. " +
				"            monoid_pow(tilt_witt_ring(𝒥.prime, 𝒥.place).mul, " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).one, " +
				"                witt_xi(𝒥.prime, 𝒥.place, s), " +
				"                j), " +
				"        I, " +
				"        a, " +
				"        f)"},
		},
	},
		"Take the bracket of a root of p of value log p / p^s: its power n is a multiple of every "+
			"bracket of value at most n · log p / p^s, and p is that bracket less the generator, so p^L is "+
			"a multiple of the power j of the generator plus a multiple of the bracket of the bound; the "+
			"multiplier is the vector. Modulo p^L and a bracket of value x within the bound its kernel is "+
			"the ideal of the power, so by WittColumnPull and WittColumnCapacity, at constant energy κ · x "+
			"on a range of radii, the corrected window is the pull and its capacity is the length j · x of "+
			"j layers times the integral. WittColumnPieces gives both for steps of constant energy, and "+
			"such steps approximate the window in the mean within the bounds; the pull and the correction "+
			"contract increments, by WittColumnMonotone, so both pass to the limit."),
})}

var ArithmeticJetProbe = arithmeticJetProbeThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetProbe",
	Key:  "prop_67ad89b062c8fb95",
	Reading: "In a rescaled limit system read from a reference place through conjugations over a " +
		"number field Galois over the rationals and unramified at p, the arithmetic jet of an " +
		"admissible window at a label is a probe on the integers modulo p^L above the tap at the floor " +
		"and below the tap at any height the window does not exceed. The order zero is the tap at the " +
		"floor, the jets increase with the order, and the join of two jets of one order is the jet of " +
		"the greater of the two windows. The capacity of the jet of order j is at most j times the " +
		"integral of the height against the measure of windows, with equality for a window simple for p.",
	Deps: []registry.EntryLike{
		WittFrameJetCapacity,
		WittColumnLiteral,
		WittFrameWindowRules,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbePullContracts,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f f':((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j + 1, n, I, a, f)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j + 1, n, I, a, f')",
		},
		Conclusion: "probe_limit_on(jet_system(𝒥).filter, " +
			"    window_field(jet_system(𝒥)), " +
			"    window_valuation(jet_system(𝒥)), " +
			"    λz:prod(num, D). additive_group(Q(z)), " +
			"    λz:prod(num, D). I, " +
			"    «jet»(j, f)) ∧ " +
			"window_equal(jet_system(𝒥), «jet»(0, f), «tap»(a)) ∧ " +
			"window_below(jet_system(𝒥), «tap»(a), «jet»(j, f)) ∧ " +
			"window_below(jet_system(𝒥), «jet»(j, f), «jet»(j + 1, f)) ∧ " +
			"(∀h:real. " +
			"    (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ h) ⇒ " +
			"    window_below(jet_system(𝒥), «jet»(j, f), «tap»(h))) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    «jet»(j, λξ:(num → real). max(f(ξ), f'(ξ))), " +
			"    window_join(jet_system(𝒥), «jet»(j, f), «jet»(j, f'))) ∧ " +
			"ultra_below(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), «jet»(j, f), depth_site(a)), " +
			"    λz:prod(num, D). &j * window_integral(I, λξ:(num → real). f(ξ) - a)) ∧ " +
			"(momentum_orbit_simple(𝒥.prime, I, a, f) ⇒ " +
			"    ultra_equal(jet_system(𝒥).filter, " +
			"        window_capacity(jet_system(𝒥), «jet»(j, f), depth_site(a)), " +
			"        λz:prod(num, D). &j * window_integral(I, λξ:(num → real). f(ξ) - a)))",
		Abbrev: Abbrev{
			{Name: "jet", Text: "λj:num. λh:((num → real) → real). " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, h)"},
			{Name: "tap", Text: "λh:real. λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(h))"},
		},
	},
		"By WittFrameJetCapacity the weighted window on one copy of the frame corrected by the "+
			"power j of the generator is the pull of the window by one multiplier, with j times the "+
			"integral of the height for capacity. As a pull by a fixed scalar it takes joins, the "+
			"floor and the order from the weighted window. The pull to the integers contracts "+
			"capacity and, for a window simple for p, keeps it, by WittColumnLiteral. A probe killed "+
			"by a power of the generator is killed by the next, and the identity kills only the tap."),
})}

var ArithmeticJetFloor = arithmeticJetFloorThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetFloor",
	Key:  "prop_1ee1ebdaaefb673b",
	Reading: "Arithmetic jets commute with the restriction of the sector and " +
		"with the vertical translation of the top and the floor together, and " +
		"the join of a jet with the tap at a height above the floor is the jet, " +
		"at that height for floor, of the greater of the window and the height.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittFrameJetCapacity,
		WittProfileFamily,
		WittFrameWindowRules,
		probe_limit.ProbeRestrictOn,
		probe_lattice.ProbePullJoin,
		probe_limit.ProbeLimitPullSurjective,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I J:prod(real, real). " +
			"∀a t h:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
			"a ≤ h",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    λz:prod(num, D). probe_restrict(«jet»(I, a, f, z), J), " +
			"    «jet»(J, a, f)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    λz:prod(num, D). probe_translate(«jet»(I, a, f, z), depth_site(t)), " +
			"    «jet»(I, a + t, λξ:(num → real). f(ξ) + t)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    window_join(jet_system(𝒥), " +
			"        «jet»(I, a, f), " +
			"        λz:prod(num, D). " +
			"            probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(h))), " +
			"    «jet»(I, h, λξ:(num → real). max(f(ξ), h)))",
		Abbrev: Abbrev{
			{Name: "jet", Text: "λB:prod(real, real). λb:real. λw:((num → real) → real). " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, B, b, w)"},
		},
	},
		"The weighted profile probes on the Witt vectors restrict, translate and change floor by "+
			"the rules of a family, and the pull along the reduction, which reflects the order, gives "+
			"the same rules for the weighted window on the frame. By WittFrameJetCapacity the corrected "+
			"window is the pull of the weighted window by a fixed multiplier, and the jet its pull to "+
			"the integers; restriction, translation and the join with a tap at a higher floor commute "+
			"with pulls, the floor of a pull moving with the tap. The translated window and the window "+
			"raised to the floor h have the energies of f or less, so the same frame admits them."),
})}

var ArithmeticJetPrecision = arithmeticJetPrecisionThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetPrecision",
	Key:  "prop_82e4da7a3fe56410",
	Reading: "The common precision. An arithmetic jet does not depend on the root " +
		"index of the frame among those admissible for its window, and at a greater " +
		"admissible length it is the pull, along the reduction of the integers modulo " +
		"the greater power of p to the integers modulo p^L, of the jet at the length L.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittFrameAlignment,
		WittFrameWindowRules,
		WittColumnLiteral,
		witt_vectors.WittFrobenius,
		witt_vectors.WittTruncation,
		probe_lattice.ProbePullSurjective,
		probe_limit.ProbeLimitPullSurjective,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m m' L' m'' n j:num. " +
			"∀Q Q':(prod(num, D) → ring_ops(num)). " +
			"∀ρ ρ':(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L', Q', ρ')",
			"g ∈ nf_group(𝒥.field).carrier",
			"L ≤ L'",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m', j, n, I, a, f)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L', m'', j, n, I, a, f)",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f), " +
			"    arithmetic_jet(𝒥, L, m', Q, ρ, g, 0, j, I, a, f)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    arithmetic_jet(𝒥, L', m'', Q', ρ', g, 0, j, I, a, f), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            λq:num. ρ(z, εt:complex. t ∈ nf_integers(𝒥.field).carrier ∧ ρ'(z, t) = q), " +
			"            additive_group(Q'(z)), " +
			"            depth_site(a), " +
			"            arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f, z)))",
	},
		"Between two admissible frames, the greater in both indices, iterate the Witt Frobenius and "+
			"truncate: each step lowers both indices by one and carries the weights and the images of "+
			"the coefficients of the greater frame to those of the smaller, so the pull of the smaller "+
			"jet is below the greater. On the integers the map is the reduction, the Frobenius fixing "+
			"the coordinates of the prime field; it is onto and preserves capacity, so on a window "+
			"simple for p the two comparable probes have one capacity and agree, and joins over simple "+
			"pieces give every window. Two frames are compared through a third greater than both."),
})}

var ArithmeticJetFirstLayer = arithmeticJetFirstLayerThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetFirstLayer",
	Key:  "prop_b0abdf342d11a8d8",
	Reading: "The first layer is the ordinary window. On an arithmetic value " +
		"tapped at the floor, the jet of order one at a label is supplied exactly " +
		"when the window of the system is supplied on a value of its rings, tapped " +
		"at the floor, that lifts the image of the value under the label modulo p^L.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittCoefficientGhost,
		WittCoefficientRealized,
		WittFrameWindowRules,
		WittColumnLiteral,
		witt_evaluation.WittCoefficientEmbeddings,
		witt_evaluation.WittEvaluationKernel,
		momentum_profile.ProfileTheorem,
		momentum_profile.WindowProbeOn,
		tensor_window.TeichmullerResidueLabels,
		probe_limit.ProbeLimitPullReading,
		probe_lattice.ProbeCapacityBound,
		window_supply.WindowDescent,
		window_supply.WindowDescentRepresentative,
		momentum_profile.WindowLatticeRule,
		window_supply.ResidueLabelCapacity,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, 1, n, I, a, f)",
			"window_context(jet_system(𝒥), C)",
			"probe_limit_argument(jet_system(𝒥).filter, " +
				"    C, " +
				"    λz:prod(num, D). additive_group(Q(z)), " +
				"    λz:prod(num, D). I, " +
				"    x)",
			"window_supplied(jet_system(𝒥), " +
				"    C, " +
				"    λz:prod(num, D). " +
				"        probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(a)), " +
				"    x)",
			"window_value(jet_system(𝒥), C, I, y)",
			"window_supplied(jet_system(𝒥), C, window_tap(jet_system(𝒥), I, depth_site(a)), y)",
			"{z:prod(num, D) | " +
				"    ∀e:(num → num). ∀t:complex. " +
				"        e ∈ cone_assignments(C(z)) ∧ t ∈ nf_integers(𝒥.field).carrier ∧ ρ(z, t) = x(z, e) ⇒ " +
				"        window_quotient_map(jet_system(𝒥), 𝒥.prime, L, z, y(z, e)) = " +
				"        window_quotient_map(jet_system(𝒥), " +
				"            𝒥.prime, " +
				"            L, " +
				"            z, " +
				"            window_residue(jet_system(𝒥), " +
				"                z, " +
				"                window_constant(jet_system(𝒥), z, permutation_map(g, t))))} ∈ " +
				"jet_system(𝒥).filter",
		},
		Conclusion: "window_supplied(jet_system(𝒥), " +
			"    C, " +
			"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, 1, I, a, f), " +
			"    x) ⇔ " +
			"window_supplied(jet_system(𝒥), C, window_probe(𝒥.system, I, a, f), y)",
	},
		"The energy is at most L times the valuation of p, so the window of the system descends to "+
			"the quotient of the rings by p^L, and on values tapped at the floor it is read on the class "+
			"modulo p^L. The ghost map of the frame is a homomorphism to that quotient whose pull of the "+
			"descended window is below the weighted window, the ghost component having the weight one; "+
			"by WittCoefficientGhost it sends the image of a conjugated coefficient to the residue of "+
			"the conjugate of its evaluation, the image of the integer under the label, which the "+
			"conjugation fixes; so it kills the generator of the kernel and the pull is below the "+
			"corrected window, and on the integers it is the label followed by the residue. For the "+
			"converse on a window simple for p, a fresh variable over the integers 0, …, p − 1, "+
			"completed to a full period, has the cost of the whole capacity of the jet by the saturation "+
			"of residues, so the two comparable probes agree; joins over simple pieces give every window."),
})}

var ArithmeticJetScalars = arithmeticJetScalarsThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetScalars",
	Key:  "prop_4ef79561ccbee677",
	Reading: "Arithmetic jets and scalars. A jet supplied on two arithmetic values is " +
		"supplied on their sum, and a jet supplied on a value is supplied on its product by any " +
		"integer. For a nonzero integer c whose image under the label has the value v at the " +
		"reference place, its value at the place of every index, the conjugation fixing it, " +
		"reading the jet of order j on the product by c gives on the value the jet of the window " +
		"lowered by the energy κ · (v + (j − 1) · log p), and the jet of the window lowered by " +
		"the energy κ · (v − (j − 1) · log p), where that is positive, on the value gives the " +
		"jet on the product. An integer whose image is a unit at the place preserves the jet " +
		"both ways, and the jet reads only the image of the value under the label modulo p^L.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittFrameBracket,
		WittFrameWindowRules,
		WittColumnPull,
		witt_evaluation.WittCoefficientEmbeddings,
		witt_evaluation.WittXiResidue,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitDescentCriterion,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x x':(prod(num, D) → (num → num) → num). " +
			"∀c:complex.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"0 < j",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"window_context(jet_system(𝒥), C)",
			"«tapped»(x)",
			"«tapped»(x')",
			"c ∈ nf_integers(𝒥.field).carrier",
		},
		Conclusion: "(«reads»(f, x) ∧ «reads»(f, x') ⇒ " +
			"    «reads»(f, λz:prod(num, D). λe:(num → num). Q(z).add(x(z, e), x'(z, e)))) ∧ " +
			"(«reads»(f, x) ⇒ «reads»(f, «scaled»)) ∧ " +
			"(c ≠ &0 ∧ «reads»(f, «scaled») ⇒ " +
			"    «reads»(λξ:(num → real). " +
			"            max(a, " +
			"                f(ξ) - " +
			"                𝒥.scale * " +
			"                (place_value(𝒥.prime, 𝒥.place, permutation_map(g, c)) + " +
			"                    &(j - 1) * log(&𝒥.prime)) / " +
			"                ξ(1)), " +
			"        x)) ∧ " +
			"(c ≠ &0 ∧ " +
			"    «reads»(λξ:(num → real). " +
			"            max(a, " +
			"                f(ξ) - " +
			"                𝒥.scale * " +
			"                max(place_value(𝒥.prime, 𝒥.place, permutation_map(g, c)) - " +
			"                    &(j - 1) * log(&𝒥.prime), " +
			"                    &0) / " +
			"                ξ(1)), " +
			"        x) ⇒ " +
			"    «reads»(f, «scaled»)) ∧ " +
			"(permutation_map(g, c) ∉ place_ideal(𝒥.place) ⇒ («reads»(f, x) ⇔ «reads»(f, «scaled»))) ∧ " +
			"({z:prod(num, D) | " +
			"        ∀e:(num → num). ∀t t':complex. " +
			"            e ∈ cone_assignments(C(z)) ∧ " +
			"            t ∈ nf_integers(𝒥.field).carrier ∧ " +
			"            t' ∈ nf_integers(𝒥.field).carrier ∧ " +
			"            ρ(z, t) = x(z, e) ∧ " +
			"            ρ(z, t') = x'(z, e) ⇒ " +
			"            permutation_map(g, t - t') ∈ place_power(𝒥.prime, 𝒥.place, L)} ∈ " +
			"    jet_system(𝒥).filter ⇒ " +
			"    («reads»(f, x) ⇔ «reads»(f, x')))",
		Abbrev: Abbrev{
			{Name: "tapped", Text: "λv:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_argument(jet_system(𝒥).filter, " +
				"        C, " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        λz:prod(num, D). I, " +
				"        v) ∧ " +
				"    window_supplied(jet_system(𝒥), " +
				"        C, " +
				"        λz:prod(num, D). " +
				"            probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(a)), " +
				"        v)"},
			{Name: "reads", Text: "λh:((num → real) → real). λv:(prod(num, D) → (num → num) → num). " +
				"    window_supplied(jet_system(𝒥), C, arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, h), v)"},
			{Name: "scaled", Text: "λz:prod(num, D). λe:(num → num). Q(z).mul(ρ(z, c), x(z, e))"},
		},
	},
		"A probe supplied on two values is supplied on their sum. The map to the frame is a "+
			"homomorphism of rings and the corrected window is stable under the scalars of the frame, "+
			"being the pull of the weighted window by one multiplier. The integers modulo p^L are the "+
			"product of their completions at the primes above p; the idempotent of the other primes "+
			"maps to a multiple of the power of the generator, so the jet is supplied on values "+
			"without component at the prime of the label and descends to that component, where units "+
			"act both ways. For c a power p^e there, write the generator as the bracket of a root of "+
			"p less p: the bracket to the power e + j − 1 lies in the ideal of p^e and the power j of "+
			"the generator, and p^e in the ideal of the bracket to the power e − j + 1, where that is "+
			"positive, and that power; the brackets shift the energy by WittFrameBracket."),
})}

var ArithmeticJetProduct = arithmeticJetProductThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetProduct",
	Key:  "prop_1c345d92c6d87009",
	Reading: "At a multiplication gate the orders add. Let two arithmetic values tapped at the " +
		"floor have jets of orders j₁ and j₂ at one label supplied, and let the output be a " +
		"fragment of their product on a sector strictly between theirs. The jet of order j₁ + j₂ of " +
		"a window is supplied on the output if, at every equilibrium of the gate and every radius, " +
		"the energy of the window at the output momentum is at most the energy of each input of " +
		"positive order at its share of the momentum. An input of order zero needs no energy.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittFrameWindowRules,
		WittProfileFamily,
		WittColumnPull,
		term_circuit.GateShareFormula,
		term_circuit.ProbeLimitFragmentReading,
		term_circuit.GateTemperaturePropagation,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeLimitSuppliedShift,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j₁ j₂:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I₁ I₂ J I:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂ h:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x₁ x₂ y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₁, n, I₁, a, f₁)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₂, n, I₂, a, f₂)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₁ + j₂, n, J, a, h)",
			"sector_between(I₁, J, I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"window_context(jet_system(𝒥), C)",
			"«tempered»(I₁, x₁)",
			"«tempered»(I₂, x₂)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₁), x₁)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₂), x₂)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₁, I₁, f₁), x₁)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₂, I₂, f₂), x₂)",
			"probe_limit_fragment(jet_system(𝒥).filter, " +
				"    window_field(jet_system(𝒥)), " +
				"    window_valuation(jet_system(𝒥)), " +
				"    window_price(jet_system(𝒥)), " +
				"    C, " +
				"    λz:prod(num, D). additive_group(Q(z)), " +
				"    I, " +
				"    J, " +
				"    λz:prod(num, D). λe:(num → num). Q(z).mul(x₁(z, e), x₂(z, e)), " +
				"    y)",
			"∀s₁ s₂ s l₁ l₂ r:real. " +
				"    gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂) ∧ &0 < r ⇒ " +
				"    (0 < j₁ ⇒ " +
				"        r * (h(λk:num. r * slope_direction(s, k)) - a) ≤ " +
				"        l₁ * r * (f₁(λk:num. l₁ * r * slope_direction(s₁, k)) - a)) ∧ " +
				"    (0 < j₂ ⇒ " +
				"        r * (h(λk:num. r * slope_direction(s, k)) - a) ≤ " +
				"        l₂ * r * (f₂(λk:num. l₂ * r * slope_direction(s₂, k)) - a))",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, «jet»(j₁ + j₂, J, h), y)",
		Abbrev: Abbrev{
			{Name: "tempered", Text: "λB:prod(real, real). λv:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_tempered(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        window_price(jet_system(𝒥)), " +
				"        C, " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        B, " +
				"        v)"},
			{Name: "tap", Text: "λB:prod(real, real). λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), B, depth_site(a))"},
			{Name: "jet", Text: "λj:num. λB:prod(real, real). λw:((num → real) → real). " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, B, a, w)"},
		},
	},
		"In one frame attach the supplied readings: each input is, in the frame, a part on which the "+
			"weighted window is supplied plus the power of its order of the generator times a witness "+
			"tapped at the floor, the part being zero for an input of order zero. Expand the product. "+
			"The product of the two corrections is the power of the sum of the orders of the generator "+
			"times a product tapped at the floor, the witness of the output. In each other term a part "+
			"of positive order is paired with a value tapped at the floor: Witt multiplication is "+
			"biadditive with each coordinate homogeneous of its weight in each factor, so the weighted "+
			"window of the output is supplied on the term when the energy at the output momentum is at "+
			"most that of the part at its share. Fragments respect sums and scalar maps, the bounded jet "+
			"reads alike on every realization of the output, and the cut removes the attachments."),
})}

var ArithmeticJetProductLower = arithmeticJetProductLowerThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetProductLower",
	Key:  "prop_e86eff157c1346d2",
	Reading: "A lower order at the output of a multiplication gate. With inputs as in " +
		"ArithmeticJetProduct, the jet of an order k between one and the sum of the orders is " +
		"supplied on the output if at every equilibrium and radius the energy of the window " +
		"is at most the sum of the energies of the two inputs at their shares, at most that " +
		"of the second when the order of the first is below k, and at most that of the first " +
		"when the order of the second is below k: the loss of top is tracked by the shares.",
	Deps: []registry.EntryLike{
		ArithmeticJetProduct,
		ArithmeticJetProbe,
		WittFrameWindowRules,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j₁ j₂ k:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I₁ I₂ J I:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂ h:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x₁ x₂ y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"0 < k",
			"k ≤ j₁ + j₂",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₁, n, I₁, a, f₁)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₂, n, I₂, a, f₂)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k, n, J, a, h)",
			"sector_between(I₁, J, I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"window_context(jet_system(𝒥), C)",
			"«tempered»(I₁, x₁)",
			"«tempered»(I₂, x₂)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₁), x₁)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₂), x₂)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₁, I₁, f₁), x₁)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₂, I₂, f₂), x₂)",
			"probe_limit_fragment(jet_system(𝒥).filter, " +
				"    window_field(jet_system(𝒥)), " +
				"    window_valuation(jet_system(𝒥)), " +
				"    window_price(jet_system(𝒥)), " +
				"    C, " +
				"    λz:prod(num, D). additive_group(Q(z)), " +
				"    I, " +
				"    J, " +
				"    λz:prod(num, D). λe:(num → num). Q(z).mul(x₁(z, e), x₂(z, e)), " +
				"    y)",
			"∀s₁ s₂ s l₁ l₂ r:real. " +
				"    gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂) ∧ &0 < r ⇒ " +
				"    r * (h(λi:num. r * slope_direction(s, i)) - a) ≤ " +
				"    l₁ * r * (f₁(λi:num. l₁ * r * slope_direction(s₁, i)) - a) + " +
				"    l₂ * r * (f₂(λi:num. l₂ * r * slope_direction(s₂, i)) - a) ∧ " +
				"    (j₁ < k ⇒ " +
				"        r * (h(λi:num. r * slope_direction(s, i)) - a) ≤ " +
				"        l₂ * r * (f₂(λi:num. l₂ * r * slope_direction(s₂, i)) - a)) ∧ " +
				"    (j₂ < k ⇒ " +
				"        r * (h(λi:num. r * slope_direction(s, i)) - a) ≤ " +
				"        l₁ * r * (f₁(λi:num. l₁ * r * slope_direction(s₁, i)) - a))",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, «jet»(k, J, h), y)",
		Abbrev: Abbrev{
			{Name: "tempered", Text: "λB:prod(real, real). λv:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_tempered(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        window_price(jet_system(𝒥)), " +
				"        C, " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        B, " +
				"        v)"},
			{Name: "tap", Text: "λB:prod(real, real). λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), B, depth_site(a))"},
			{Name: "jet", Text: "λj:num. λB:prod(real, real). λw:((num → real) → real). " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, B, a, w)"},
		},
	},
		"Expand the product of the two inputs as in ArithmeticJetProduct and index a term by "+
			"the set of the factors in which the correction is taken. When the orders of those "+
			"factors sum to at least k, the power k of the generator factors out and the rest, "+
			"tapped at the floor, joins the witness. For each other term the weighted rule for "+
			"products uses the energies of the parts of the remaining factors together: both parts "+
			"when no correction is taken, the part of the second input when the correction of the "+
			"first alone has order below k, and the part of the first in the symmetric case."),
})}

var ArithmeticJetAlignment = arithmeticJetAlignmentThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetAlignment",
	Key:  "prop_4589509814dd8dca",
	Reading: "Aligning frequencies. The arithmetic jet of a window at a label, in the frame of " +
		"root index m + s, is the jet at the shift s, in the frame of root index m, of the window " +
		"dilated by p^s: readings at frequencies related by a power of p are brought into one frame, " +
		"where the reading at the label g with the shift s is on the component of the label Fr^(−s) " +
		"∘ g and its correction is the generator of the kernel of the evaluation at the shift s.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		WittFrameAlignment,
		WittCoefficientRealized,
		witt_evaluation.WittCoefficientEmbeddings,
		witt_evaluation.WittXiResidue,
		valuation_tilt.PlaceFrobeniusCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n s j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"L < m",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m + s, j, n, I, a, f)",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    arithmetic_jet(𝒥, L, m + s, Q, ρ, g, 0, j, I, a, f), " +
			"    arithmetic_jet(𝒥, " +
			"        L, " +
			"        m, " +
			"        Q, " +
			"        ρ, " +
			"        g, " +
			"        s, " +
			"        j, " +
			"        I, " +
			"        a, " +
			"        λξ:(num → real). f(λk:num. &𝒥.prime ^ s * ξ(k))))",
	},
		"By WittFrameAlignment the weighted window of f at the root index m + s is that of the dilated "+
			"window at the root index m. The image of a Witt vector in the frame of root index m + s is the "+
			"image, in the frame of root index m, of the vector whose coordinates are shifted by s terms in "+
			"the tilt, the inverse of the Frobenius applied s times. That automorphism carries the "+
			"generator at the shift zero to the generator at the shift s, and the coefficient at a label to "+
			"the coefficient at the label composed with the inverse of the Frobenius of the place s times, "+
			"by the uniqueness of the coefficients. The conjugations commute with the Frobenius of the tilt "+
			"and fix the field, so these identities at the reference place hold for the conjugated data at "+
			"every index. So the two corrected windows and the two maps from the integers agree."),
})}

var WittFrameJetTransfer = wittFrameJetTransferThm{family.Add(registry.ProofEntry{
	Name: "WittFrameJetTransfer",
	Key:  "prop_bbde268ad1e0b116",
	Reading: "Transfer between two shifts. On one copy of the frame take the weighted windows of " +
		"constant energies κ · x and κ · y on a range of radii, corrected by the power j of the " +
		"generator at the shift s and by the power k of the generator at another shift s'. The first " +
		"supplies the second exactly when y ≤ x and the power j of the first generator lies in the ideal " +
		"of the bracket of value y and the power k of the second generator. For k ≤ j it is enough that " +
		"y is at most x and at most j − k + 1 times the contact log p / p^max(s, s') of the two shifts.",
	Deps: []registry.EntryLike{
		WittColumnLattice,
		WittColumnCapacity,
		WittFrameBracket,
		witt_evaluation.SlotContact,
		witt_evaluation.SlotValueBracket,
		witt_evaluation.WittEnergyTruncation,
		witt_evaluation.WittXiRegular,
		witt_evaluation.WittThetaComplete,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n s s' j k:num. " +
			"∀I:prod(real, real). " +
			"∀a l u:real. " +
			"∀v w:(num → set(complex)).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"0 < L",
			"L < m",
			"0 < n",
			"0 < j",
			"0 < k",
			"j + n ≤ L + 1",
			"k + n ≤ L + 1",
			"s ≠ s'",
			"fst(I) < snd(I)",
			"&0 < l",
			"l < u",
			"v ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"v ≠ tilt_ring(𝒥.prime, 𝒥.place).zero ∧ " +
				"&0 < tilt_value(𝒥.prime, 𝒥.place, v)",
			"w ∈ tilt_ring(𝒥.prime, 𝒥.place).carrier ∧ " +
				"w ≠ tilt_ring(𝒥.prime, 𝒥.place).zero ∧ " +
				"&0 < tilt_value(𝒥.prime, 𝒥.place, w)",
			"&𝒥.prime ^ s * tilt_value(𝒥.prime, 𝒥.place, v) ≤ &n * log(&𝒥.prime)",
			"&𝒥.prime ^ s' * tilt_value(𝒥.prime, 𝒥.place, w) ≤ &n * log(&𝒥.prime)",
			"tilt_value(𝒥.prime, 𝒥.place, v) ≤ &𝒥.prime ^ (m - L) * log(&𝒥.prime)",
			"tilt_value(𝒥.prime, 𝒥.place, w) ≤ &𝒥.prime ^ (m - L) * log(&𝒥.prime)",
		},
		Conclusion: "(window_below(jet_system(𝒥), «jet»(s', k, w), «jet»(s, j, v)) ⇔ " +
			"    tilt_value(𝒥.prime, 𝒥.place, w) ≤ tilt_value(𝒥.prime, 𝒥.place, v) ∧ " +
			"    «power»(s, j) ∈ " +
			"    ideal_span(tilt_witt_ring(𝒥.prime, 𝒥.place), " +
			"        {witt_teichmuller(tilt_ring(𝒥.prime, 𝒥.place), w), «power»(s', k)})) ∧ " +
			"(k ≤ j ∧ " +
			"    tilt_value(𝒥.prime, 𝒥.place, w) ≤ tilt_value(𝒥.prime, 𝒥.place, v) ∧ " +
			"    tilt_value(𝒥.prime, 𝒥.place, w) ≤ &(j + 1 - k) * log(&𝒥.prime) / &𝒥.prime ^ max(s, s') ⇒ " +
			"    window_below(jet_system(𝒥), «jet»(s', k, w), «jet»(s, j, v)))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λs:num. λj:num. " +
				"    monoid_pow(tilt_witt_ring(𝒥.prime, 𝒥.place).mul, " +
				"        tilt_witt_ring(𝒥.prime, 𝒥.place).one, " +
				"        witt_xi(𝒥.prime, 𝒥.place, s), " +
				"        j)"},
			{Name: "jet", Text: "λs:num. λj:num. λz:(num → set(complex)). " +
				"    witt_column_probe(𝒥, " +
				"        L, " +
				"        m, " +
				"        1, " +
				"        1, " +
				"        λk:num. λi:num. " +
				"            monoid_pow(tilt_witt_ring(𝒥.prime, 𝒥.place).mul, " +
				"                tilt_witt_ring(𝒥.prime, 𝒥.place).one, " +
				"                witt_xi(𝒥.prime, 𝒥.place, s), " +
				"                j), " +
				"        I, " +
				"        a, " +
				"        momentum_energy_slab(a, 𝒥.scale * tilt_value(𝒥.prime, 𝒥.place, z), l, u))"},
		},
	},
		"Under the master of the greater of the two energies, the window of energy κ · x is the "+
			"greatest probe killed by the bracket of value x, by WittFrameBracket and the capacities, "+
			"so the two corrected windows are the probes of the ideals generated by the bracket and "+
			"the power for each, and by WittColumnLattice the first supplies the second exactly when "+
			"the first ideal is in the second. Both contain p^L by the choice of the length. "+
			"Evaluating the bracket of x at the second shift forces y ≤ x, and then the bracket of x "+
			"is a multiple of that of y, which leaves the condition on the power. For the sufficient "+
			"condition write the first generator as a unit times the bracket of the contact plus a "+
			"unit times the second generator: in its power j every term of degree below k in the "+
			"second generator is a multiple of the bracket of j − k + 1 times the contact."),
})}

var ArithmeticJetFrobenius = arithmeticJetFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetFrobenius",
	Key:  "prop_e80c921ed9536e80",
	Reading: "The transfer by Frobenius. Let Fr be the Frobenius of the reference place in " +
		"the Galois group, which is that of the place of every index. A jet of order j at a " +
		"label, of a window dilated by p^r, supplies at the label composed with Fr r times the " +
		"jet of any order k ≤ j of the window itself, at frequencies p^r times higher, when the " +
		"energy of the window is at most (j − k + 1) · κ · log p: an order j at the frequency u " +
		"/ p supports at the frequency u, on the Frobenius conjugate, the ordinary window of " +
		"height j · log p / u. For k = j the two jets are one probe class, so the reading back " +
		"from the higher frequency is available at equal orders and energy at most κ · log p only.",
	Deps: []registry.EntryLike{
		ArithmeticJetAlignment,
		WittFrameJetTransfer,
		WittColumnLiteral,
		WittColumnPieces,
		WittColumnMonotone,
		ArithmeticJetProbe,
		ArithmeticJetPrecision,
		witt_evaluation.SlotContact,
		valuation_tilt.PlaceFrobeniusCongruence,
		probe_limit.ProbeLimitClosed,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n r j k:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"0 < r",
			"0 < k",
			"k ≤ j",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"∀ξ:(num → real). " +
				"    ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ " +
				"    ξ(1) * (f(ξ) - a) ≤ &(j + 1 - k) * (𝒥.scale * log(&𝒥.prime))",
		},
		Conclusion: "window_below(jet_system(𝒥), «conjugate»(k), «low»(j)) ∧ " +
			"(k = j ⇒ window_below(jet_system(𝒥), «low»(j), «conjugate»(j)))",
		Abbrev: Abbrev{
			{Name: "conjugate", Text: "λk:num. " +
				"    arithmetic_jet(𝒥, " +
				"        L, " +
				"        m, " +
				"        Q, " +
				"        ρ, " +
				"        permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), r) * g, " +
				"        0, " +
				"        k, " +
				"        I, " +
				"        a, " +
				"        f)"},
			{Name: "low", Text: "λj:num. " +
				"    arithmetic_jet(𝒥, " +
				"        L, " +
				"        m, " +
				"        Q, " +
				"        ρ, " +
				"        g, " +
				"        0, " +
				"        j, " +
				"        I, " +
				"        a, " +
				"        λξ:(num → real). f(λi:num. &𝒥.prime ^ r * ξ(i)))"},
		},
	},
		"By ArithmeticJetAlignment, in a frame whose root index is lowered by r, the jet of f "+
			"at the conjugate label is the jet of the dilated window at that label with the shift "+
			"r, on the component of the label g: the same component as the jet at g without shift, "+
			"and the same dilated window. The contact of the shifts zero and r is log p / p^r, and "+
			"the energy of the dilated window is that of f divided by p^r, at most j − k + 1 times "+
			"the contact. WittFrameJetTransfer gives the comparison for constant energies in the "+
			"value group on simple ranges, in the frame and, by WittColumnLiteral, on the integers; "+
			"steps of constant energy within the bound approximate the window in the mean, and the "+
			"order is closed under limits. For k = j the condition is symmetric in the two shifts."),
})}

var ArithmeticJetLayers = arithmeticJetLayersThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetLayers",
	Key:  "prop_56e8dfeb9beaae09",
	Reading: "Counting the layers. For finitely many arithmetic jets at one label whose windows " +
		"rise above the floor on a common set of momenta simple for p^d, d the residue degree of p, " +
		"the capacity of their join is the sum, over the layers ℓ ≥ 1, of the integral against the " +
		"measure of windows of the greatest height among the jets of order at least ℓ.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		ArithmeticJetAlignment,
		WittColumnCapacity,
		WittColumnLattice,
		WittColumnPull,
		WittColumnLiteral,
		WittColumnPieces,
		witt_evaluation.WittCoefficientEmbeddings,
		witt_evaluation.TiltLengthLayers,
		probe_lattice.ProbeModularLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n d N:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀o:(num → num). " +
			"∀f:(num → (num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"0 < d",
			"∀P:set(complex). P ∈ nf_above(𝒥.field, 𝒥.prime) ⇒ nf_f(𝒥.field, P) = d",
			"fst(I) < snd(I)",
			"∀i:num. i < N ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, o(i), n, I, a, f(i))",
			"momentum_orbit_simple(𝒥.prime ^ d, " +
				"    I, " +
				"    a, " +
				"    λξ:(num → real). sup({y:real | y = a ∨ (∃i:num. i < N ∧ y = f(i, ξ))}))",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        probe_capacity(window_field(jet_system(𝒥), z), " +
			"            window_price(jet_system(𝒥), z), " +
			"            probe_list_join(window_field(jet_system(𝒥), z), " +
			"                additive_group(Q(z)), " +
			"                I, " +
			"                depth_site(a), " +
			"                λi:num. arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, o(i), I, a, f(i), z), " +
			"                N), " +
			"            depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        sum({c:num | 0 < c ∧ c ≤ L}, " +
			"            λc:num. " +
			"                window_integral(I, " +
			"                    λξ:(num → real). " +
			"                        sup({y:real | y = &0 ∨ (∃i:num. i < N ∧ c ≤ o(i) ∧ y = f(i, ξ) - a)}))))",
	},
		"At one shift in the frame, the pull by the generator of the corrected window of order j is "+
			"the corrected window of order j − 1, and the join of the list corrected by the generator is "+
			"the order-one probe of the greatest height; so the capacity of the join is the integral of "+
			"that height plus the capacity of the pull, in which every positive order has dropped by one, "+
			"and iteration gives the sum over the layers. Align the common support on a full period for p "+
			"and cut the base range at the aligned ends: on each piece the shifts that meet the support "+
			"are distinct modulo d, so the aligned readings are on distinct components, whose capacities "+
			"add, the idempotent of a component killing the jets of the others. All of them are below one "+
			"master on a simple base range, and the pull to the integers preserves the interval below it."),
})}

var ArithmeticJetTile = arithmeticJetTileThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetTile",
	Key:  "prop_6aacd10b87bcccd2",
	Reading: "Saturation of a tile. On one full period of the dilation by p^d, d the residue " +
		"degree of p, with a constant top h and energy at most κ · log p, the arithmetic jet of " +
		"order j at a label is the pull of the tap at h along the reduction of the integers, at the " +
		"prime of the label, modulo p^j: it reads the first j digits at that prime and nothing else.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		ArithmeticJetLayers,
		ArithmeticJetScalars,
		WittFrameBracket,
		witt_evaluation.WittXiResidue,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbeTapDefect,
		probe_limit.ProbeLimitDescentCriterion,
		window_supply.MomentumBandSection,
		window_supply.DilationSectionMeasure,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n d j:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a l h:real. " +
			"∀Y:(prod(num, D) → group_ops(num)). " +
			"∀π:(prod(num, D) → num → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"0 < d",
			"∀P:set(complex). P ∈ nf_above(𝒥.field, 𝒥.prime) ⇒ nf_f(𝒥.field, P) = d",
			"0 < j",
			"&0 < l",
			"a ≤ h",
			"&𝒥.prime ^ d * l * (h - a) ≤ 𝒥.scale * log(&𝒥.prime)",
			"arithmetic_jet_window(𝒥.prime, " +
				"    𝒥.scale, " +
				"    L, " +
				"    m, " +
				"    j, " +
				"    n, " +
				"    I, " +
				"    a, " +
				"    window_rectangle(a, h, momentum_band(I, l, 𝒥.prime ^ d)))",
			"{z:prod(num, D) | " +
				"    group_homomorphism(additive_group(Q(z)), Y(z), π(z)) ∧ " +
				"    abelian_group_on(Y(z)) ∧ " +
				"    finite(Y(z).carrier) ∧ " +
				"    image(π(z), Q(z).carrier) = Y(z).carrier ∧ " +
				"    (∀q:num. " +
				"        q ∈ Q(z).carrier ⇒ " +
				"        (π(z, q) = Y(z).one ⇔ " +
				"            (∀t:complex. " +
				"                t ∈ nf_integers(𝒥.field).carrier ∧ ρ(z, t) = q ⇒ " +
				"                permutation_map(g, t) ∈ place_power(𝒥.prime, 𝒥.place, j))))} ∈ " +
				"jet_system(𝒥).filter",
		},
		Conclusion: "window_equal(jet_system(𝒥), " +
			"    arithmetic_jet(𝒥, " +
			"        L, " +
			"        m, " +
			"        Q, " +
			"        ρ, " +
			"        g, " +
			"        0, " +
			"        j, " +
			"        I, " +
			"        a, " +
			"        window_rectangle(a, h, momentum_band(I, l, 𝒥.prime ^ d))), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            π(z), " +
			"            additive_group(Q(z)), " +
			"            depth_site(a), " +
			"            probe_tap(window_field(jet_system(𝒥), z), Y(z), I, depth_site(h))))",
	},
		"The energy is at most the value of p, so the bracket of a root of p kills the weighted "+
			"window by WittFrameBracket; on the component of the label p is the generator plus that "+
			"bracket, so p^j kills the jet. The multiples of p^j at the prime of the label are the "+
			"kernel of the reduction and each has a preimage tapped at the floor, so the jet "+
			"descends to the quotient, below the tap at h there. By ArithmeticJetLayers its capacity "+
			"on the full period is j · d · log p times the height and the angular mass, the capacity "+
			"of that tap on a group of p^(j · d) elements; comparable probes of one capacity agree."),
})}

var ArithmeticJetTileCost = arithmeticJetTileCostThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetTileCost",
	Key:  "prop_9f45858679949ccb",
	Reading: "The full capacity of independent digits. Let one fresh label tapped at the floor map, " +
		"with fibres of one size, onto the product of finitely many tiles, the integers modulo p^b at " +
		"the prime of a label, and finitely many finite abelian groups. Fix for each tile a lift of its " +
		"digit to the integers modulo p^L, which may depend on the whole label, read on it finitely many " +
		"jets at the label of the tile, of orders at most b and with a common support simple for p^d, " +
		"and tap each remaining variable at a height. The joint cost is the sum over the tiles and the " +
		"layers of the integral of the greatest height among the readings of the tile of order at least " +
		"the layer, plus for each remaining variable its height above the floor times the angular mass " +
		"and the logarithm of the size of its group. Two tiles may share one lift, read at two labels.",
	Deps: []registry.EntryLike{
		ArithmeticJetProbe,
		ArithmeticJetLayers,
		ArithmeticJetTile,
		ArithmeticJetPrecision,
		probe_lattice.ProbeListDeficit,
		probe_lattice.ProbeListSubprobes,
		probe_lattice.ProbeCapacityFresh,
		term_circuit.TermValueConvex,
		term_circuit.TermTranslation,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n d N M k:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀Λ:(prod(num, D) → set(num)). " +
			"∀g:(num → permutation(complex)). " +
			"∀b:(num → num). " +
			"∀lift:(prod(num, D) → num → num → num). " +
			"∀X:(num → prod(num, D) → group_ops(num)). " +
			"∀e:(prod(num, D) → num → num → num). " +
			"∀τ:(num → real). " +
			"∀tile o:(num → num). " +
			"∀f:(num → (num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"0 < d",
			"∀P:set(complex). P ∈ nf_above(𝒥.field, 𝒥.prime) ⇒ nf_f(𝒥.field, P) = d",
			"fst(I) < snd(I)",
			"∀c:num. c < N ⇒ g(c) ∈ nf_group(𝒥.field).carrier ∧ 0 < b(c) ∧ b(c) ≤ L",
			"∀i:num. i < M ⇒ a ≤ τ(i)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    tile(j) < N ∧ " +
				"    0 < o(j) ∧ " +
				"    o(j) ≤ b(tile(j)) ∧ " +
				"    arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, o(j), n, I, a, f(j))",
			"∀c:num. " +
				"    c < N ⇒ " +
				"    momentum_orbit_simple(𝒥.prime ^ d, " +
				"        I, " +
				"        a, " +
				"        λξ:(num → real). sup({y:real | y = a ∨ (∃j:num. j < k ∧ tile(j) = c ∧ y = f(j, ξ))}))",
			"{z:prod(num, D) | " +
				"    finite(Λ(z)) ∧ " +
				"    Λ(z) ≠ ∅ ∧ " +
				"    (∀i:num. i < M ⇒ abelian_group_on(X(i, z)) ∧ finite(X(i, z).carrier)) ∧ " +
				"    (∀q c:num. q ∈ Λ(z) ∧ c < N ⇒ lift(z, c, q) ∈ Q(z).carrier) ∧ " +
				"    (∀q i:num. q ∈ Λ(z) ∧ i < M ⇒ e(z, i, q) ∈ X(i, z).carrier) ∧ " +
				"    (∃F:num. " +
				"        0 < F ∧ " +
				"        (∀t:(num → complex). ∀x:(num → num). " +
				"            (∀c:num. c < N ⇒ t(c) ∈ nf_integers(𝒥.field).carrier) ∧ " +
				"            (∀i:num. i < M ⇒ x(i) ∈ X(i, z).carrier) ⇒ " +
				"            card({q:num | " +
				"                    q ∈ Λ(z) ∧ " +
				"                    (∀c:num. ∀s:complex. " +
				"                        c < N ∧ s ∈ nf_integers(𝒥.field).carrier ∧ ρ(z, s) = lift(z, c, q) ⇒ " +
				"                        permutation_map(g(c), s - t(c)) ∈ " +
				"                        place_power(𝒥.prime, 𝒥.place, b(c))) ∧ " +
				"                    (∀i:num. i < M ⇒ e(z, i, q) = x(i))}) = " +
				"            F))} ∈ " +
				"jet_system(𝒥).filter",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        probe_list_cost(window_field(jet_system(𝒥), z), " +
			"            window_price(jet_system(𝒥), z), " +
			"            cone_label(window_field(jet_system(𝒥), z), Λ(z), I, 1, λi:num. depth_site(a)), " +
			"            λj:num. " +
			"                COND(j < k, " +
			"                    arithmetic_jet(𝒥, L, m, Q, ρ, g(tile(j)), 0, o(j), I, a, f(j), z), " +
			"                    probe_tap(window_field(jet_system(𝒥), z), " +
			"                        X(j - k, z), " +
			"                        I, " +
			"                        depth_site(τ(j - k)))), " +
			"            λj:num. λy:(num → num). COND(j < k, lift(z, tile(j), y(0)), e(z, j - k, y(0))), " +
			"            k + M), " +
			"    λz:prod(num, D). " +
			"        sum({c:num | c < N}, " +
			"            λc:num. " +
			"                sum({i:num | 0 < i ∧ i ≤ L}, " +
			"                    λi:num. " +
			"                        window_integral(I, " +
			"                            λξ:(num → real). " +
			"                                sup({y:real | " +
			"                                        y = &0 ∨ " +
			"                                        (∃j:num. " +
			"                                            j < k ∧ " +
			"                                            tile(j) = c ∧ " +
			"                                            i ≤ o(j) ∧ " +
			"                                            y = f(j, ξ) - a)})))) + " +
			"        sum({i:num | i < M}, " +
			"            λi:num. " +
			"                (τ(i) - a) * sector_width(I, {depth_site(&1)}) * log(&card(X(i, z).carrier))))",
	},
		"Complete the support of each tile to a full period for p^d, read the order b of the tile "+
			"throughout the enlarged support and raise the precision to admit the new orders and energies, "+
			"lifting the arguments by sections; the readings at the original precision are the pulls by "+
			"reduction. Vary one common top from the floor to a height above every requested top, on the "+
			"full periods and on the remaining variables. The sum of the capacities is linear in the top and "+
			"bounds the joint cost. Near the floor every energy is at most the value of p, each enlarged jet "+
			"reads the tap of its own tile by ArithmeticJetTile, and the independence of the tiles and the "+
			"remaining variables gives equality whatever the dependence between the lifts; the joint cost is "+
			"convex in the tops, so equality holds up to the top. The readings of one lift are below its "+
			"enlarged jet, so by the bound for subprobes of a list without deficit the original list has the "+
			"sum of the capacities of the joins of the tiles for cost, which ArithmeticJetLayers evaluates."),
})}
