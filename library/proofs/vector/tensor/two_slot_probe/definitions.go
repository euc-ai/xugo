// definitions.go — the chapter's definitional layer: the range of radii of a
// sector; the quotient of the integers of a number field by the multiples of
// an integer on letters, the reduction between two such quotients, and the
// tuples of letters of a ring with their coordinates; the quotient of a group
// by its multiples of an integer, the prefix probe, and the overlap and the
// common probe of two readings above a prefix; the join of the jets of a list
// of labels on one input; and, on the triples, the reading of two probes on
// the first two coordinates, the taps of the two differences and of the third
// coordinate, and the jets of the double window; and the data of the jets of
// two aligned bands that the statements about a pair of slots share.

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

// SlotPairContactDef — the contact of two aligned bands at the power j of the
// prime p: log p / p^j, times the mass of reciprocal frequency 1/l − 1/u of
// the lower band, times the sum, over the pairs of a label e(i) and a label
// e(s) of the list with e(s) the power j of φ after e(i), of the order k₁(i)
// of the first on the lower band times the order k₂(s) of the second on the
// higher band.
var SlotPairContactDef = slotPairContactDefThm{family.Define(registry.DefEntry{
	Name:  "SlotPairContactDef",
	Key:   "prop_22647b155c7f38fd",
	Const: "slot_pair_contact",
	Type: "num → " +
		"num → " +
		"permutation(complex) → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"(num → num) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"real",
	Equations: []string{
		"∀p j:num. " +
			"∀φ:permutation(complex). " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀l u:real. " +
			"    slot_pair_contact(p, j, φ, r, e, k₁, k₂, l, u) = " +
			"    log(&p) / " +
			"    &p ^ j * " +
			"    (&1 / l - &1 / u) * " +
			"    (Σ_{i<r} (Σ_{s<r} COND(e(s) = permutation_pow(φ, j) * e(i), &k₁(i) * &k₂(s), &0)))",
	},
	Reading: "With φ the Frobenius of a place above p in the group of a field unramified at p, " +
		"the lower band the relative frequencies from l to u and the higher band p^j times it, this is " +
		"what the jets of the two bands share: a label of the lower band and the label of the higher " +
		"band that is the power j of the Frobenius after it lie on one component of the frame, and the " +
		"pair counts the product of its two orders. It is zero when no label is so joined, and at j = " +
		"1 the factor is log p / p and the second label is the Frobenius after the first. A label that " +
		"stands twice in the list is counted twice; the statements ask the labels to be distinct. It " +
		"is read at 0 < l < u, and it is the full contact only beyond the saturation the statements ask.",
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

// SlotPairOnDef — the data of the jets of two aligned bands: a frame at an
// unramified prime of a Galois field, a coding of its integers modulo a
// multiple of p^L, a sector, r elements of the Galois group, a band of
// relative frequencies of positive length, and for each element a jet window
// of depth h at the floor a, of order k₁ on the band and of order k₂ on the
// band p^j times higher.
var SlotPairOnDef = slotPairOnDefThm{family.Define(registry.DefEntry{
	Name:  "SlotPairOnDef",
	Key:   "prop_a0d8cd8cf244e04e",
	Const: "slot_pair_on",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"jet_frame(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(prod(num, D) → ring_ops(num)) → " +
		"(prod(num, D) → complex → num) → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"(num → num) → " +
		"(num → num) → " +
		"prod(real, real) → " +
		"real → " +
		"real → " +
		"num → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀j:num. " +
			"∀l u:real. " +
			"    slot_pair_on(H, 𝒥, L, m, n, N, R, χ, r, e, k₁, k₂, I, a, h, j, l, u) ⇔ " +
			"    jet_frame_on(H, 𝒥) ∧ " +
			"    nf_galois(𝒥.field) ∧ " +
			"    nf_unramified(𝒥.field, 𝒥.prime) ∧ " +
			"    arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ) ∧ " +
			"    𝒥.prime ^ L ∣ N ∧ " +
			"    fst(I) < snd(I) ∧ " +
			"    (∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier) ∧ " +
			"    &0 < l ∧ " +
			"    l < u ∧ " +
			"    (∀i:num. " +
			"        i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₁(i), n, I, a, «near»(h))) ∧ " +
			"    (∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₂(i), n, I, a, «far»(j, h)))",
	},
	Deps: []registry.EntryLike{ArithmeticModulusDef},
	Reading: "The hypotheses every statement about the jets of a pair of slots opens " +
		"with. The band «near»(h) is the rectangle of depth h on the relative frequencies from " +
		"l to u and «far»(j, h) the one on the band p^j times higher, p the prime of the " +
		"frame; the jets of the two bands are slot_jet_join at the orders k₁ and k₂. A member " +
		"adds what it needs beyond this: that the elements e are distinct and the band simple, " +
		"u ≤ p · l, for a capacity, and the bounds on the orders and the depths for a meet.",
})}
