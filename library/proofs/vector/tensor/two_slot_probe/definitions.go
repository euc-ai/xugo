// definitions.go — the chapter's definitional layer: the range of radii of a
// sector; the quotient of the integers of a number field by the multiples of
// an integer on letters, the reduction between two such quotients, and the
// tuples of letters of a ring with their coordinates; the quotient of a group
// by its multiples of an integer, the prefix probe, and the overlap and the
// common probe of two readings above a prefix; the join of the jets of a list
// of labels on one input; and, on the triples, the reading of two probes on
// the first two coordinates, the taps of the two differences and of the third
// coordinate, and the jets of the double window.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// MomentumRangeDef — the momenta of the cone of the sector I whose radius r
// satisfies l ≤ r < u.
var MomentumRangeDef = momentumRangeDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumRangeDef",
	Key:   "prop_83f24ac8aed61c3",
	Const: "momentum_range",
	Type:  "prod(real, real) → real → real → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀l u:real. " +
			"    momentum_range(I, l, u) = {ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) < u}",
	},
	Reading: "The rectangle of height h on a band of relative frequencies from l to u, " +
		"in a system of scale κ, is window_rectangle(a, h, momentum_range(I, κ · l, κ · u)).",
})}

// ArithmeticModulusDef — the rings R on letters with the maps σ are the
// quotient of the integers of E by the multiples of the integer m along the
// ultrafilter U: on a large set of indices σ is a homomorphism of rings from
// the integers of E onto the finite ring R that vanishes exactly on the
// multiples of m.
var ArithmeticModulusDef = arithmeticModulusDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticModulusDef",
	Key:   "prop_c0a069216a94a1c6",
	Const: "arithmetic_modulus",
	Type: "set(set(D)) → " +
		"field_ops(complex) → " +
		"num → " +
		"(D → ring_ops(num)) → " +
		"(D → complex → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). ∀E:field_ops(complex). ∀m:num. ∀R:(D → ring_ops(num)). ∀σ:(D → complex → num). " +
			"    arithmetic_modulus(U, E, m, R, σ) ⇔ " +
			"    {i:D | " +
			"        ring_homomorphism(nf_integers(E), R(i), σ(i)) ∧ " +
			"        finite(R(i).carrier) ∧ " +
			"        image(σ(i), nf_integers(E).carrier) = R(i).carrier ∧ " +
			"        (∀t:complex. " +
			"            t ∈ nf_integers(E).carrier ⇒ " +
			"            (σ(i, t) = R(i).zero ⇔ " +
			"                (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&m) * s)))} ∈ " +
			"    U",
	},
	Reading: "With m a power p^L of a prime unramified in a Galois field E it is the coding " +
		"arithmetic_quotient asks for. A prefix is read on such a quotient with m a multiple of " +
		"its modulus, and a jet of a frame of length L on one with m a multiple of p^L.",
})}

// ArithmeticReductionDef — the reduction from the quotient of the integers of
// E coded by σ to the one coded by ρ: a letter is sent to the letter, under
// ρ, of an integer of E whose letter under σ it is.
var ArithmeticReductionDef = arithmeticReductionDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticReductionDef",
	Key:   "prop_54fae31afaf897ff",
	Const: "arithmetic_reduction",
	Type:  "field_ops(complex) → (complex → num) → (complex → num) → num → num",
	Equations: []string{
		"∀E:field_ops(complex). ∀σ ρ:(complex → num). " +
			"    arithmetic_reduction(E, σ, ρ) = λq:num. ρ(εt:complex. t ∈ nf_integers(E).carrier ∧ σ(t) = q)",
	},
	Reading: "It does not depend on the integer chosen, and is a " +
		"homomorphism of rings onto, when the modulus of ρ divides that of σ.",
})}

// ArithmeticTupleGroupDef — the group of the tuples of r letters of the ring
// R, added coordinate by coordinate, carried to letters.
var ArithmeticTupleGroupDef = arithmeticTupleGroupDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticTupleGroupDef",
	Key:   "prop_c05131d7c40daf6",
	Const: "arithmetic_tuple_group",
	Type:  "ring_ops(num) → num → group_ops(num)",
	Equations: []string{
		"∀R:ring_ops(num). ∀r:num. " +
			"    arithmetic_tuple_group(R, r) = " +
			"    mk_group(transport_binary_op(sequence_letter, «tuples».carrier, «tuples».add), " +
			"        sequence_letter(«tuples».zero), " +
			"        transport_unary_op(sequence_letter, «tuples».carrier, «tuples».neg), " +
			"        image(sequence_letter, «tuples».carrier))",
	},
	Abbrev: Abbrev{
		{Name: "tuples", Text: "free_module_record(R, {k:num | k < r})"},
	},
	Reading: "A tuple is a sequence of letters of R that is the zero of R from the " +
		"index r on, and its letter is the one sequence_letter gives it. The inputs of a " +
		"comparison on several arithmetic values are read together as one value in this group.",
})}

// ArithmeticTupleCoordinateDef — the coordinate k of a letter of the group of
// the tuples of r letters of the ring R.
var ArithmeticTupleCoordinateDef = arithmeticTupleCoordinateDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticTupleCoordinateDef",
	Key:   "prop_fe4cdc701f5152e9",
	Const: "arithmetic_tuple_coordinate",
	Type:  "ring_ops(num) → num → num → num → num",
	Equations: []string{
		"∀R:ring_ops(num). ∀r k:num. " +
			"    arithmetic_tuple_coordinate(R, r, k) = " +
			"    λy:num. inverse_on(free_module_record(R, {j:num | j < r}).carrier, sequence_letter, y)(k)",
	},
})}

// PrefixQuotientMapDef — the projection of the group X onto its quotient by
// the multiples of n, on letters: an element is sent to a chosen element of
// its class, the same for every element of the class.
var PrefixQuotientMapDef = prefixQuotientMapDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixQuotientMapDef",
	Key:   "prop_56905c921a0112fe",
	Const: "prefix_quotient_map",
	Type:  "group_ops(num) → num → num → num",
	Equations: []string{
		"∀X:group_ops(num). ∀n:num. " +
			"    prefix_quotient_map(X, n) = " +
			"    λx:num. εy:num. " +
			"        y ∈ X.carrier ∧ " +
			"        (∃w:num. w ∈ X.carrier ∧ X.mul(y, X.inv(x)) = monoid_pow(X.mul, X.one, w, n))",
	},
	Reading: "The groups of probes are written multiplicatively, so the multiple " +
		"of w by n is monoid_pow(X.mul, X.one, w, n). On the additive group of the " +
		"integers of a number field modulo a multiple of n it is the reduction modulo n.",
})}

// PrefixQuotientDef — the quotient of the group X by its multiples of n, on
// letters: its elements are the chosen representatives of the classes,
// multiplied in X and projected.
var PrefixQuotientDef = prefixQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixQuotientDef",
	Key:   "prop_dfcbed6a258135ff",
	Const: "prefix_quotient",
	Type:  "group_ops(num) → num → group_ops(num)",
	Equations: []string{
		"∀X:group_ops(num). ∀n:num. " +
			"    prefix_quotient(X, n) = " +
			"    mk_group(λy:num. λz:num. prefix_quotient_map(X, n, X.mul(y, z)), " +
			"        prefix_quotient_map(X, n, X.one), " +
			"        λy:num. prefix_quotient_map(X, n, X.inv(y)), " +
			"        image(prefix_quotient_map(X, n), X.carrier))",
	},
	Deps: []registry.EntryLike{PrefixQuotientMapDef},
})}

// PrefixProbeDef — the prefix of modulus n at the height h on the group X,
// at the floor a on the sector I: the pull, along the projection of X onto
// its quotient by the multiples of n, of the tap at the height h.
var PrefixProbeDef = prefixProbeDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixProbeDef",
	Key:   "prop_4dd926b259e88ded",
	Const: "prefix_probe",
	Type:  "field_ops(A) → group_ops(num) → num → prod(real, real) → real → real → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀X:group_ops(num). ∀n:num. ∀I:prod(real, real). ∀a h:real. " +
			"    prefix_probe(K, X, n, I, a, h) = " +
			"    probe_pull(K, " +
			"        prefix_quotient_map(X, n), " +
			"        X, " +
			"        depth_site(a), " +
			"        probe_tap(K, prefix_quotient(X, n), I, depth_site(h)))",
	},
	Deps: []registry.EntryLike{PrefixQuotientMapDef, PrefixQuotientDef},
	Reading: "It reads the argument modulo n to the depth h − a above the floor: it is " +
		"supplied on a value tapped at the floor whose reduction modulo n is tapped at the height h.",
})}

// PrefixOverlapProbeDef — the overlap above the prefix of modulus n at the
// height h of two probes M and G on the group X: the meet of the join of the
// prefix with M and of the join of the prefix with G.
var PrefixOverlapProbeDef = prefixOverlapProbeDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixOverlapProbeDef",
	Key:   "prop_a80d0ac112156f1a",
	Const: "prefix_overlap_probe",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"real → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀X:group_ops(num). ∀n:num. ∀I:prod(real, real). ∀a h:real. ∀M G:cone_probe(A). " +
			"    prefix_overlap_probe(K, X, n, I, a, h, M, G) = " +
			"    probe_meet(K, " +
			"        probe_join(K, prefix_probe(K, X, n, I, a, h), M), " +
			"        probe_join(K, prefix_probe(K, X, n, I, a, h), G))",
	},
	Deps: []registry.EntryLike{PrefixProbeDef},
})}

// PrefixCommonProbeDef — the common probe above the prefix of modulus n at
// the height h of two probes M and G on the group X, within the prefix of
// modulus q at the height u: the meet of their overlap above the prefix with
// the join of the two prefixes.
var PrefixCommonProbeDef = prefixCommonProbeDefThm{family.Define(registry.DefEntry{
	Name:  "PrefixCommonProbeDef",
	Key:   "prop_de1277b359141860",
	Const: "prefix_common_probe",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"real → " +
		"real → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀n q:num. " +
			"∀I:prod(real, real). " +
			"∀a h u:real. " +
			"∀M G:cone_probe(A). " +
			"    prefix_common_probe(K, X, n, q, I, a, h, u, M, G) = " +
			"    probe_meet(K, " +
			"        prefix_overlap_probe(K, X, n, I, a, h, M, G), " +
			"        probe_join(K, prefix_probe(K, X, n, I, a, h), prefix_probe(K, X, q, I, a, u)))",
	},
	Deps: []registry.EntryLike{PrefixProbeDef, PrefixOverlapProbeDef},
	Reading: "It is the greatest probe below the three joins of the prefix with M, with " +
		"G and with the second prefix. With q a multiple of n by a power of p the second " +
		"prefix reads that many more digits of the argument, to the height u, and the common " +
		"probe is what M and G share above the prefix among the readings of those digits.",
})}

// SlotJetJoinDef — the jets of a list of labels on one arithmetic input: the
// join, over the r labels e(i), of the arithmetic jet of order k(i) at the
// label e(i), without shift, of the window f at the floor a on the sector I,
// in the frame 𝒥.
var SlotJetJoinDef = slotJetJoinDefThm{family.Define(registry.DefEntry{
	Name:  "SlotJetJoinDef",
	Key:   "prop_f055066889b2352d",
	Const: "slot_jet_join",
	Type: "jet_frame(D) → " +
		"num → " +
		"num → " +
		"(prod(num, D) → ring_ops(num)) → " +
		"(prod(num, D) → complex → num) → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"(num → num) → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"    slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        probe_list_join(window_field(𝒥.system(fst(z)), snd(z)), " +
			"            additive_group(R(z)), " +
			"            I, " +
			"            depth_site(a), " +
			"            λi:num. arithmetic_jet(𝒥, L, m, R, χ, e(i), 0, k(i), I, a, f, z), " +
			"            r)",
	},
	Reading: "It is the reading of an order profile that is constant on one band: the " +
		"order k(i) at the label e(i) on the band where f rises above the floor. A label of " +
		"order zero adds the tap at the floor. The rings R with the maps χ code the integers " +
		"of E modulo a multiple of p^L, and the jets are read through the reduction modulo p^L.",
})}

// TuplePairReadingDef — the reading of two probes on the triples of letters
// of the ring R: the join of the pull of F₁ along the first coordinate and of
// the pull of F₂ along the second, at the floor a.
var TuplePairReadingDef = tuplePairReadingDefThm{family.Define(registry.DefEntry{
	Name:  "TuplePairReadingDef",
	Key:   "prop_f22d7393caa05e66",
	Const: "tuple_pair_reading",
	Type:  "field_ops(A) → ring_ops(num) → real → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀R:ring_ops(num). ∀a:real. ∀F₁ F₂:cone_probe(A). " +
			"    tuple_pair_reading(K, R, a, F₁, F₂) = " +
			"    probe_join(K, " +
			"        probe_pull(K, " +
			"            arithmetic_tuple_coordinate(R, 3, 0), " +
			"            arithmetic_tuple_group(R, 3), " +
			"            depth_site(a), " +
			"            F₁), " +
			"        probe_pull(K, " +
			"            arithmetic_tuple_coordinate(R, 3, 1), " +
			"            arithmetic_tuple_group(R, 3), " +
			"            depth_site(a), " +
			"            F₂))",
	},
	Deps: []registry.EntryLike{ArithmeticTupleGroupDef, ArithmeticTupleCoordinateDef},
	Reading: "The third coordinate is not read: it is " +
		"the common input the first two are compared with.",
})}

// TupleDifferenceTapsDef — the taps of the constraint rows on the triples of
// letters of the ring R: the differences of the first and of the second
// coordinate with the third are tapped at the height u and the third
// coordinate at the height t, at the floor a on the sector I.
var TupleDifferenceTapsDef = tupleDifferenceTapsDefThm{family.Define(registry.DefEntry{
	Name:  "TupleDifferenceTapsDef",
	Key:   "prop_717ff63d88eafe92",
	Const: "tuple_difference_taps",
	Type:  "field_ops(A) → ring_ops(num) → prod(real, real) → real → real → real → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀R:ring_ops(num). ∀I:prod(real, real). ∀a u t:real. " +
			"    tuple_difference_taps(K, R, I, a, u, t) = " +
			"    probe_join(K, " +
			"        probe_join(K, " +
			"            probe_pull(K, " +
			"                λy:num. " +
			"                    R.sub(arithmetic_tuple_coordinate(R, 3, 0, y), " +
			"                        arithmetic_tuple_coordinate(R, 3, 2, y)), " +
			"                arithmetic_tuple_group(R, 3), " +
			"                depth_site(a), " +
			"                probe_tap(K, additive_group(R), I, depth_site(u))), " +
			"            probe_pull(K, " +
			"                λy:num. " +
			"                    R.sub(arithmetic_tuple_coordinate(R, 3, 1, y), " +
			"                        arithmetic_tuple_coordinate(R, 3, 2, y)), " +
			"                arithmetic_tuple_group(R, 3), " +
			"                depth_site(a), " +
			"                probe_tap(K, additive_group(R), I, depth_site(u)))), " +
			"        probe_pull(K, " +
			"            arithmetic_tuple_coordinate(R, 3, 2), " +
			"            arithmetic_tuple_group(R, 3), " +
			"            depth_site(a), " +
			"            probe_tap(K, additive_group(R), I, depth_site(t))))",
	},
	Deps: []registry.EntryLike{ArithmeticTupleGroupDef, ArithmeticTupleCoordinateDef},
	Reading: "With the coordinates x₁, x₂ and y these are the rows x₁ − y, x₂ − " +
		"y and y of the pure test, at the depths u − a, u − a and t − a above the floor.",
})}

// WindowPairJetsDef — the jets of the double window 𝒲 in the frame 𝒥, on the
// triples of letters of the rings R: on the first coordinate the jets of order
// one, at the labels that restrict to the identity of the base field of 𝒲, of
// the rectangle of height h on the near band, and on the second coordinate the
// jets of the order of the far leaves, at the labels that restrict to the
// Frobenius class of 𝒲, of the rectangle of height h on the far band, the
// radii of both bands scaled by the scale of the frame. The list e of length r
// holds the labels of the group of the field of the frame, which the jets read;
// the host field of 𝒲 is not read.
var WindowPairJetsDef = windowPairJetsDefThm{family.Define(registry.DefEntry{
	Name:  "WindowPairJetsDef",
	Key:   "prop_60672f6f1a9702e7",
	Const: "window_pair_jets",
	Type: "jet_frame(D) → " +
		"num → " +
		"num → " +
		"(prod(num, D) → ring_ops(num)) → " +
		"(prod(num, D) → complex → num) → " +
		"double_window → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"prod(real, real) → " +
		"real → " +
		"real → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀𝒲:double_window. " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"    window_pair_jets(𝒥, L, m, R, χ, 𝒲, r, e, I, a, h) = " +
			"    λz:prod(num, D). " +
			"        tuple_pair_reading(window_field(𝒥.system(fst(z)), snd(z)), " +
			"            R(z), " +
			"            a, " +
			"            slot_jet_join(𝒥, " +
			"                L, " +
			"                m, " +
			"                R, " +
			"                χ, " +
			"                r, " +
			"                e, " +
			"                λi:num. " +
			"                    COND(permutation_restrict(𝒲.base.carrier, e(i)) = permutation_identity, " +
			"                        1, " +
			"                        0), " +
			"                I, " +
			"                a, " +
			"                window_rectangle(a, h, momentum_range(I, 𝒥.scale, 𝒥.scale * exp(𝒲.width))), " +
			"                z), " +
			"            slot_jet_join(𝒥, " +
			"                L, " +
			"                m, " +
			"                R, " +
			"                χ, " +
			"                r, " +
			"                e, " +
			"                λi:num. " +
			"                    COND(permutation_restrict(𝒲.base.carrier, e(i)) = 𝒲.frobenius, " +
			"                        window_far_leaves(𝒲.offset), " +
			"                        0), " +
			"                I, " +
			"                a, " +
			"                window_rectangle(a, " +
			"                    h, " +
			"                    momentum_range(I, " +
			"                        𝒥.scale * exp(𝒲.offset), " +
			"                        𝒥.scale * exp(𝒲.offset + 𝒲.width))), " +
			"                z))",
	},
	Deps: []registry.EntryLike{MomentumRangeDef, SlotJetJoinDef, TuplePairReadingDef},
	Reading: "The relative frequencies of the near band run from 1 to exp(b) and " +
		"those of the far band from exp(x) to exp(x + b); the radius of a momentum is κ " +
		"times its relative frequency. The orders are those of the order profile of the " +
		"double window: one on the near band and the number of far leaves on the far band.",
})}
