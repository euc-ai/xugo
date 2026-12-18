// definitions.go — the chapter's definitional layer: the letters of sequences
// of letters; the quotient of the ring of a window system by a power of p as a
// ring, the frame of Witt vectors over the quotient by p and the ring of Witt
// vectors over the ring itself, both on letters, with their coordinates and
// the reduction between them; the weighted profiles on the Witt vectors, their
// descent to the frame and the weighted window of a rescaled system; the
// coefficient map from the Witt vectors of the tilt of the place to the frame
// and the ghost map of the frame; the conjugate of a Witt vector over the tilt
// by a permutation of the complex numbers; the powers of the frame, their
// projections and the action of a matrix of coefficients; the join of a list
// of probes, the correction of a probe along a homomorphism, the master probe
// and, in the record of the frame of a jet, the probe of a matrix of columns
// conjugated to each index; the quotient of the integers of a number field by
// a power of p on letters, its map to the frame and the arithmetic jet; and
// the hypotheses on systems, windows and bands the chapter's statements share,
// among them the frame of a jet: the conjugation of a reference place onto the
// place of each index of a rescaled system.

package arithmetic_jet

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's derivations
// read, and the pair rows its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// SequenceLetterDef — a letter for each sequence of letters that is constant
// from some index on: a chosen map from the sequences of natural numbers to
// the natural numbers that is injective on those sequences.
var SequenceLetterDef = sequenceLetterDefThm{family.Define(registry.DefEntry{
	Name:  "SequenceLetterDef",
	Key:   "prop_84a80b3e46d4116",
	Const: "sequence_letter",
	Type:  "(num → num) → num",
	Equations: []string{
		"sequence_letter = " +
			"εe:((num → num) → num). injective_on({x:num → num | ∃N c:num. ∀k:num. N ≤ k ⇒ x(k) = c}, e)",
	},
	Reading: "The sequences constant from some index on are countably many, so such a " +
		"map exists. A finite group or ring whose elements are such sequences, as the Witt " +
		"vectors of a given length over a ring on letters or the tuples of a given length of " +
		"letters, is carried along it to a group or ring on letters, the alphabet a probe has.",
})}

// WittFrameDef — the frame of length L of the index i: the ring of Witt
// vectors of length L over the quotient of the ring of the index by the
// multiples of p, carried to letters.
var WittFrameDef = wittFrameDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameDef",
	Key:   "prop_a2efb6382f10c755",
	Const: "witt_frame",
	Type:  "window_system(D) → num → num → D → ring_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    witt_frame(S, p, L, i) = " +
			"    transport_ring(sequence_letter, witt_truncated_ring(window_quotient_ring(S, p, 1, i), p, L))",
	},
	Deps: []registry.EntryLike{SequenceLetterDef},
	Reading: "The probes of the frame are probes on its additive group, " +
		"additive_group(witt_frame(S, p, L, i)). The power p^L is zero in it.",
})}

// WittFrameCoordinatesDef — the Witt coordinates of a letter of the frame of
// the index i: the Witt vector the letter stands for.
var WittFrameCoordinatesDef = wittFrameCoordinatesDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameCoordinatesDef",
	Key:   "prop_eb843fd9539a7afb",
	Const: "witt_frame_coordinates",
	Type:  "window_system(D) → num → num → D → num → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    witt_frame_coordinates(S, p, L, i) = " +
			"    λy:num. " +
			"        inverse_on(witt_truncated_ring(window_quotient_ring(S, p, 1, i), p, L).carrier, " +
			"            sequence_letter, " +
			"            y)",
	},
	Deps: []registry.EntryLike{SequenceLetterDef},
	Reading: "The coordinate k of the letter y is witt_frame_coordinates(S, p, L, i, y, k), a " +
		"representative, in the ring of the index, of a class modulo p; it is the zero class from L on.",
})}

// WittWindowRingDef — the ring of Witt vectors of length L over the ring of
// the index i, carried to letters.
var WittWindowRingDef = wittWindowRingDefThm{family.Define(registry.DefEntry{
	Name:  "WittWindowRingDef",
	Key:   "prop_e9934627af5b8c70",
	Const: "witt_window_ring",
	Type:  "window_system(D) → num → num → D → ring_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    witt_window_ring(S, p, L, i) = " +
			"    transport_ring(sequence_letter, witt_truncated_ring(S.ring(i), p, L))",
	},
	Deps: []registry.EntryLike{SequenceLetterDef},
	Reading: "The weighted profiles are probes on its additive group, on which the " +
		"coordinates of a sum are the Witt polynomials in the coordinates of the terms.",
})}

// WittWindowCoordinatesDef — the Witt coordinates of a letter of the ring of
// Witt vectors over the ring of the index i.
var WittWindowCoordinatesDef = wittWindowCoordinatesDefThm{family.Define(registry.DefEntry{
	Name:  "WittWindowCoordinatesDef",
	Key:   "prop_d320f54ff46f333",
	Const: "witt_window_coordinates",
	Type:  "window_system(D) → num → num → D → num → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    witt_window_coordinates(S, p, L, i) = " +
			"    λy:num. inverse_on(witt_truncated_ring(S.ring(i), p, L).carrier, sequence_letter, y)",
	},
	Deps: []registry.EntryLike{SequenceLetterDef},
})}

// WittFrameReductionDef — the reduction of the Witt vectors over the ring of
// the index i to the frame, on letters: each coordinate is projected to the
// quotient by the multiples of p.
var WittFrameReductionDef = wittFrameReductionDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameReductionDef",
	Key:   "prop_3836d7a7187176ca",
	Const: "witt_frame_reduction",
	Type:  "window_system(D) → num → num → D → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    witt_frame_reduction(S, p, L, i) = " +
			"    λy:num. " +
			"        sequence_letter( " +
			"            λk:num. window_quotient_map(S, p, 1, i, witt_window_coordinates(S, p, L, i, y, k)))",
	},
	Deps: []registry.EntryLike{SequenceLetterDef, WittWindowCoordinatesDef},
	Reading: "It is a homomorphism of rings of " +
		"witt_window_ring(S, p, L, i) onto witt_frame(S, p, L, i).",
})}

// WittProfileFamilyDef — W is a family of weighted profile probes on the Witt
// vectors of length L of the window system S, with the root index m: for
// every sector, floor and profile, a probe on the additive group of the Witt
// vectors above the tap at the floor, read on the coordinate k at the momentum
// scaled by p^(m − k), with the capacity, the defect, the joins and meets, the
// change of floor, the restriction, the vertical translation and the pull by a
// bracket that this weighting gives; and the probe of the profile of a query
// is supplied on a vector exactly when the queries of its coordinates are,
// the coordinate k at the score scaled by p^(k − m).
var WittProfileFamilyDef = wittProfileFamilyDefThm{family.Define(registry.DefEntry{
	Name:  "WittProfileFamilyDef",
	Key:   "prop_8e88d42009376835",
	Const: "witt_profile_family",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"(prod(real, real) → " +
		"    real → " +
		"    ((num → real) → real) → " +
		"    D → " +
		"    cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀p L m:num. " +
			"∀W:(prod(real, real) → " +
			"        real → " +
			"        ((num → real) → real) → " +
			"        D → " +
			"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    witt_profile_family(S, p, L, m, W) ⇔ " +
			"    (∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"        fst(I) < snd(I) ∧ momentum_profile(I, a, f) ⇒ " +
			"        probe_limit_on(S.filter, " +
			"            window_field(S), " +
			"            window_valuation(S), " +
			"            «group», " +
			"            λi:D. I, " +
			"            W(I, a, f)) ∧ " +
			"        window_below(S, «tap»(I, a), W(I, a, f)) ∧ " +
			"        ultra_equal(S.filter, " +
			"            window_capacity(S, W(I, a, f), depth_site(a)), " +
			"            λi:D. " +
			"                sum({k:num | k < L}, " +
			"                    λk:num. " +
			"                        capacity_integral(I, " +
			"                            λξ:(num → real). f(λj:num. &p ^ (m - k) * ξ(j)) - a))) ∧ " +
			"        (∀g:((num → real) → real). " +
			"            momentum_profile(I, a, g) ⇒ " +
			"            ultra_equal(S.filter, " +
			"                window_defect(S, W(I, a, g), W(I, a, f)), " +
			"                λi:D. " +
			"                    sum({k:num | k < L}, " +
			"                        λk:num. " +
			"                            capacity_integral(I, " +
			"                                λξ:(num → real). " +
			"                                    max(g(λj:num. &p ^ (m - k) * ξ(j)) - " +
			"                                        f(λj:num. &p ^ (m - k) * ξ(j)), " +
			"                                        &0)))) ∧ " +
			"            window_equal(S, " +
			"                W(I, a, λξ:(num → real). max(f(ξ), g(ξ))), " +
			"                window_join(S, W(I, a, f), W(I, a, g))) ∧ " +
			"            window_equal(S, " +
			"                W(I, a, λξ:(num → real). min(f(ξ), g(ξ))), " +
			"                window_meet(S, W(I, a, f), W(I, a, g)))) ∧ " +
			"        (∀h:real. " +
			"            a ≤ h ⇒ " +
			"            window_equal(S, " +
			"                window_join(S, W(I, a, f), «tap»(I, h)), " +
			"                W(I, h, λξ:(num → real). max(f(ξ), h)))) ∧ " +
			"        (∀J:prod(real, real). " +
			"            fst(J) < snd(J) ∧ sector_within(J, I) ⇒ " +
			"            window_equal(S, λi:D. probe_restrict(W(I, a, f, i), J), W(J, a, f))) ∧ " +
			"        (∀t:real. " +
			"            window_equal(S, " +
			"                λi:D. probe_translate(W(I, a, f, i), depth_site(t)), " +
			"                W(I, a + t, λξ:(num → real). f(ξ) + t))) ∧ " +
			"        (∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). ∀k:real. " +
			"            window_scalar(S, c, k) ⇒ " +
			"            window_equal(S, " +
			"                λi:D. " +
			"                    probe_pull(window_field(S, i), " +
			"                        λy:num. " +
			"                            witt_window_ring(S, p, L, i).mul(sequence_letter( " +
			"                                    witt_teichmuller(S.ring(i), window_residue(S, i, c(i)))), " +
			"                                y), " +
			"                        «group»(i), " +
			"                        depth_site(a), " +
			"                        W(I, a, f, i)), " +
			"                W(I, a, λξ:(num → real). max(a, f(ξ) - &p ^ m * k / ξ(1)))))) ∧ " +
			"    (∀I:prod(real, real). " +
			"    ∀a s:real. " +
			"    ∀B:(num → real). " +
			"    ∀u:(num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    ∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀y:(D → (num → num) → num). " +
			"        fst(I) < snd(I) ∧ " +
			"        B ∈ vec_plane ∧ " +
			"        &0 < s ∧ " +
			"        (∀k:num. k < L ⇒ window_multiplier(S, u(k), &p ^ k * s / &p ^ m)) ∧ " +
			"        window_context(S, C) ∧ " +
			"        probe_limit_argument(S.filter, C, «group», λi:D. I, y) ⇒ " +
			"        (window_supplied(S, " +
			"                C, " +
			"                W(I, " +
			"                    a, " +
			"                    λξ:(num → real). max(a, (dot⟨2⟩(real_add, real_mul, ξ, B) - s) / ξ(1))), " +
			"                y) ⇔ " +
			"            (∀k:num. " +
			"                k < L ⇒ " +
			"                window_supplied(S, " +
			"                    C, " +
			"                    window_query(S, I, u(k), depth_site(a), B), " +
			"                    λi:D. λx:(num → num). witt_window_coordinates(S, p, L, i, y(i, x), k)))))",
	},
	Abbrev: Abbrev{
		{Name: "group", Text: "λi:D. additive_group(witt_window_ring(S, p, L, i))"},
		{Name: "tap", Text: "λI:prod(real, real). λa:real. λi:D. " +
			"    probe_tap(window_field(S, i), " +
			"        additive_group(witt_window_ring(S, p, L, i)), " +
			"        I, " +
			"        depth_site(a))"},
	},
	Deps: []registry.EntryLike{SequenceLetterDef, WittWindowRingDef, WittWindowCoordinatesDef},
	Reading: "The coordinate k has the weight p^(k − m): it reads the profile ξ ↦ f(p^(m " +
		"− k) · ξ), and a bracket of a scalar of valuation v acts with the assigned valuation " +
		"p^m · v. The rules are those of a family of profile probes of the system, on the Witt " +
		"vectors in place of the ring and with the sum of the L dilated capacity measures in " +
		"place of the capacity measure. The last rule ties the family to the queries of the " +
		"system and determines it up to equality of classes. It is read at 0 < L ≤ m.",
})}

// WittProfileProbeDef — the weighted profile probes on the Witt vectors of
// length L of a window system, with the root index m: a chosen family.
var WittProfileProbeDef = wittProfileProbeDefThm{family.Define(registry.DefEntry{
	Name:  "WittProfileProbeDef",
	Key:   "prop_3ad22dfa182333cf",
	Const: "witt_profile_probe",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"(prod(real, real) → " +
		"    real → " +
		"    ((num → real) → real) → " +
		"    D → " +
		"    cone_probe(set(prod((num → num) → complex, (num → num) → complex))))",
	Equations: []string{
		"∀S:window_system(D). ∀p L m:num. " +
			"    witt_profile_probe(S, p, L, m) = " +
			"    εW:(prod(real, real) → " +
			"            real → " +
			"            ((num → real) → real) → " +
			"            D → " +
			"            cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        witt_profile_family(S, p, L, m, W)",
	},
	Deps: []registry.EntryLike{WittProfileFamilyDef},
	Reading: "witt_profile_probe(S, p, L, m, I, a, f) is the probe of the profile f at " +
		"the floor a on the sector I, a sequence of probes on the Witt vectors of the indices.",
})}

// WittFrameProfileDef — the descent to the frame of the weighted profile
// probe of f at the floor a: a chosen probe on the frame whose pull along the
// reduction is the probe on the Witt vectors over the ring.
var WittFrameProfileDef = wittFrameProfileDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameProfileDef",
	Key:   "prop_110f724e93d7c7d8",
	Const: "witt_frame_profile",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). ∀p L m:num. ∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    witt_frame_profile(S, p, L, m, I, a, f) = " +
			"    εG:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        probe_limit_descent(S.filter, " +
			"            window_field(S), " +
			"            window_valuation(S), " +
			"            window_price(S), " +
			"            λi:D. additive_group(witt_window_ring(S, p, L, i)), " +
			"            λi:D. additive_group(witt_frame(S, p, L, i)), " +
			"            witt_frame_reduction(S, p, L), " +
			"            I, " +
			"            a, " +
			"            witt_profile_probe(S, p, L, m, I, a, f), " +
			"            G)",
	},
	Deps: []registry.EntryLike{
		WittWindowRingDef,
		WittFrameDef,
		WittFrameReductionDef,
		WittProfileProbeDef,
	},
	Reading: "It is read where the profile descends: in a local limit system at the " +
		"scale t, where the energy r · (f − a) of the profile is at most p^(m − L) · t · log p.",
})}

// WittFrameWindowDef — the weighted window of f at the floor a on the frames
// of the rescaled system of the sequence Z: at the pair (b, n) the descended
// weighted profile probe, at the index n of Z(b), of f read in the rescaled
// coordinates.
var WittFrameWindowDef = wittFrameWindowDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameWindowDef",
	Key:   "prop_a89eae4fba6ed371",
	Const: "witt_frame_window",
	Type: "(num → window_system(D)) → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀Z:(num → window_system(D)). " +
			"∀p L m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"    witt_frame_window(Z, p, L, m, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        witt_frame_profile(Z(fst(z)), " +
			"            p, " +
			"            L, " +
			"            m, " +
			"            I, " +
			"            a, " +
			"            λξ:(num → real). f(λk:num. real_of_num(fst(z)) * ξ(k)), " +
			"            snd(z))",
	},
	Deps: []registry.EntryLike{WittFrameProfileDef},
	Reading: "It is the master probe on one copy of the frame, for every outer ultrafilter. " +
		"Its capacity above the floor is L times the integral of f − a against the measure of windows.",
})}

// WittFrameCoefficientDef — the image in the frame of the index i, with the
// root index m, of a Witt vector c over the tilt of a place: the letter of the
// vector whose coordinate k < L is the class modulo p of the residue of an
// algebraic number, taken in the number field of the index, of the class that
// is the term m of the coordinate k of c.
var WittFrameCoefficientDef = wittFrameCoefficientDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameCoefficientDef",
	Key:   "prop_6a27ee055656ded4",
	Const: "witt_frame_coefficient",
	Type:  "window_system(D) → num → num → num → D → (num → num → set(complex)) → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L m:num. ∀i:D. ∀c:(num → num → set(complex)). " +
			"    witt_frame_coefficient(S, p, L, m, i, c) = " +
			"    sequence_letter(λk:num. " +
			"            COND(k < L, " +
			"                window_quotient_map(S, " +
			"                    p, " +
			"                    1, " +
			"                    i, " +
			"                    window_residue(S, " +
			"                        i, " +
			"                        window_constant(S, " +
			"                            i, " +
			"                            εx:complex. x ∈ c(k, m) ∧ x ∈ S.base(i).carrier))), " +
			"                window_quotient_map(S, p, 1, i, S.ring(i).zero)))",
	},
	Deps: []registry.EntryLike{SequenceLetterDef},
	Reading: "The term m of an element of the tilt is its root of order p^m modulo p, so " +
		"this is the map that sends a bracket [z] to the bracket of the class of that root of z. " +
		"A finite set of Witt vectors is realized at an index when the classes it needs have " +
		"representatives in the number field of the index; the image does not then depend on the " +
		"representatives, and the map adds and multiplies on the set as a homomorphism of rings.",
})}

// WittFrameGhostDef — the ghost map of the frame of the index i with the root
// index m, on letters: the ghost component of index m of the coordinates of a
// letter, read in the ring of the index and projected modulo p^L.
var WittFrameGhostDef = wittFrameGhostDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameGhostDef",
	Key:   "prop_3673bb8548db4a57",
	Const: "witt_frame_ghost",
	Type:  "window_system(D) → num → num → num → D → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L m:num. ∀i:D. " +
			"    witt_frame_ghost(S, p, L, m, i) = " +
			"    λy:num. " +
			"        window_quotient_map(S, " +
			"            p, " +
			"            L, " +
			"            i, " +
			"            witt_ghost(S.ring(i), p, m, witt_frame_coordinates(S, p, L, i, y)))",
	},
	Deps: []registry.EntryLike{WittFrameCoordinatesDef},
	Reading: "For m ≥ L − 1 the value does not depend on the representatives " +
		"of the coordinates, and the map is a homomorphism of rings from the frame " +
		"to the quotient of the ring of the index by the multiples of p^L.",
})}

// TiltWittConjugateDef — the conjugate of a Witt vector c over the tilt of a
// place by the permutation σ of the complex numbers: every term of every
// coordinate, a class of the valuation ring modulo p, is carried to its image.
var TiltWittConjugateDef = tiltWittConjugateDefThm{family.Define(registry.DefEntry{
	Name:  "TiltWittConjugateDef",
	Key:   "prop_6b5a6687e4cbc9b0",
	Const: "tilt_witt_conjugate",
	Type:  "permutation(complex) → (num → num → set(complex)) → num → num → set(complex)",
	Equations: []string{
		"∀σ:permutation(complex). ∀c:(num → num → set(complex)). " +
			"    tilt_witt_conjugate(σ, c) = λk:num. λn:num. image(permutation_map(σ), c(k, n))",
	},
	Reading: "For σ an automorphism of the algebraic numbers carrying the valuation " +
		"ring O onto O' it is an isomorphism of tilt_witt_ring(p, O) onto " +
		"tilt_witt_ring(p, O'), acting on the residues, on the tilt term by term and on " +
		"the Witt coordinates coordinate by coordinate, and it keeps the values of the tilt.",
})}

// WittFramePowerDef — the group of the tuples of r letters of the frame of
// the index i, added coordinate by coordinate, carried to letters.
var WittFramePowerDef = wittFramePowerDefThm{family.Define(registry.DefEntry{
	Name:  "WittFramePowerDef",
	Key:   "prop_8b272f44d2cd4e95",
	Const: "witt_frame_power",
	Type:  "window_system(D) → num → num → num → D → group_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀p L r:num. ∀i:D. " +
			"    witt_frame_power(S, p, L, r, i) = " +
			"    mk_group(transport_binary_op(sequence_letter, «tuples».carrier, «tuples».add), " +
			"        sequence_letter(«tuples».zero), " +
			"        transport_unary_op(sequence_letter, «tuples».carrier, «tuples».neg), " +
			"        image(sequence_letter, «tuples».carrier))",
	},
	Abbrev: Abbrev{
		{Name: "tuples", Text: "free_module_record(witt_frame(S, p, L, i), {k:num | k < r})"},
	},
	Deps: []registry.EntryLike{SequenceLetterDef, WittFrameDef},
	Reading: "A tuple is a sequence of letters of the " +
		"frame that is the zero of the frame from the index r on.",
})}

// WittFrameProjectionDef — the coordinate k of a letter of the group of
// tuples of r letters of the frame.
var WittFrameProjectionDef = wittFrameProjectionDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameProjectionDef",
	Key:   "prop_e74b839c827f2693",
	Const: "witt_frame_projection",
	Type:  "window_system(D) → num → num → num → D → num → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L r:num. ∀i:D. ∀k:num. " +
			"    witt_frame_projection(S, p, L, r, i, k) = " +
			"    λy:num. " +
			"        inverse_on(free_module_record(witt_frame(S, p, L, i), {j:num | j < r}).carrier, " +
			"            sequence_letter, " +
			"            y)(k)",
	},
	Deps: []registry.EntryLike{SequenceLetterDef, WittFrameDef},
})}

// WittFrameMatrixDef — the action of a matrix M of Witt vectors over the tilt
// of a place, with r rows and n columns, from the tuples of n letters of the
// frame to the tuples of r letters: the entries act through their images in
// the frame.
var WittFrameMatrixDef = wittFrameMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameMatrixDef",
	Key:   "prop_eef56c7d1922ab9",
	Const: "witt_frame_matrix",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → num → num → set(complex)) → " +
		"D → " +
		"num → " +
		"num",
	Equations: []string{
		"∀S:window_system(D). ∀p L m n r:num. ∀M:(num → num → num → num → set(complex)). ∀i:D. " +
			"    witt_frame_matrix(S, p, L, m, n, r, M, i) = " +
			"    λy:num. " +
			"        sequence_letter(λk:num. " +
			"                COND(k < r, " +
			"                    module_sum(witt_frame(S, p, L, i).add, " +
			"                        witt_frame(S, p, L, i).zero, " +
			"                        {j:num | j < n}, " +
			"                        λj:num. " +
			"                            witt_frame(S, p, L, i).mul( " +
			"                                witt_frame_coefficient(S, p, L, m, i, M(k, j)), " +
			"                                witt_frame_projection(S, p, L, n, i, j, y))), " +
			"                    witt_frame(S, p, L, i).zero))",
	},
	Deps: []registry.EntryLike{
		SequenceLetterDef,
		WittFrameDef,
		WittFrameCoefficientDef,
		WittFrameProjectionDef,
	},
	Reading: "M(k, j) is the entry of the row k and the column j. A column of r entries " +
		"is a matrix with n = 1, and a scalar acting on one copy of the frame is n = r = 1.",
})}

// WittFrameMasterDef — the master probe of the window f at the floor a on the
// tuples of r letters of the frames of a rescaled system: the join of the
// pulls, along the r coordinates, of the weighted window on one copy.
var WittFrameMasterDef = wittFrameMasterDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameMasterDef",
	Key:   "prop_70c25ad96d6ea95e",
	Const: "witt_frame_master",
	Type: "(num → window_system(D)) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀Z:(num → window_system(D)). " +
			"∀p L m r:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"    witt_frame_master(Z, p, L, m, r, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        probe_list_join(window_field(Z(fst(z)), snd(z)), " +
			"            witt_frame_power(Z(fst(z)), p, L, r, snd(z)), " +
			"            I, " +
			"            depth_site(a), " +
			"            λk:num. " +
			"                probe_pull(window_field(Z(fst(z)), snd(z)), " +
			"                    witt_frame_projection(Z(fst(z)), p, L, r, snd(z), k), " +
			"                    witt_frame_power(Z(fst(z)), p, L, r, snd(z)), " +
			"                    depth_site(a), " +
			"                    witt_frame_window(Z, p, L, m, I, a, f, z)), " +
			"            r)",
	},
	Deps: []registry.EntryLike{
		WittFramePowerDef,
		WittFrameProjectionDef,
		WittFrameWindowDef,
	},
	Reading: "Its capacity above the floor is r times that of the weighted window on one copy.",
})}

// JetFrameData — the record `jet_frame(D)`: `jet_frame_of(Z, V, κ, p, O, E,
// σ)` is the frame the jets are read in: the sequence Z of window systems on
// the index type D, rescaled along the ultrafilter V, at the scale κ, the
// prime p, the reference place O above it, the number field E and the
// conjugations σ(z) of O onto the place of each index z of the rescaled
// system. Under a binder 𝒥 of the type the parts are `𝒥.system`,
// `𝒥.filter`, `𝒥.scale`, `𝒥.prime`, `𝒥.place`, `𝒥.field` and
// `𝒥.conjugation(z)`.
var JetFrameData = family.DefineData(registry.DataEntry{
	Name:   "JetFrame",
	Type:   "jet_frame",
	Params: []string{"D"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "jet_frame_of",
			Args: []string{
				"num → window_system(D)",
				"set(set(num))",
				"real",
				"num",
				"set(complex)",
				"field_ops(complex)",
				"prod(num, D) → permutation(complex)",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "JetFrameSystemDef", Const: "jet_frame_system", Field: "system"},
		{Name: "JetFrameFilterDef", Const: "jet_frame_filter", Field: "filter"},
		{Name: "JetFrameScaleDef", Const: "jet_frame_scale", Field: "scale"},
		{Name: "JetFramePrimeDef", Const: "jet_frame_prime", Field: "prime"},
		{Name: "JetFramePlaceDef", Const: "jet_frame_place", Field: "place"},
		{Name: "JetFrameFieldDef", Const: "jet_frame_field", Field: "field"},
		{Name: "JetFrameConjugationDef", Const: "jet_frame_conjugation", Field: "conjugation"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "JetFrameInduction",
		Recursion:      "JetFrameRecursion",
		Injective:      "JetFrameOfInjective",
		Extensionality: "JetFrameEq",
	},
	Deps: recordRows,
})

// JetSystemDef — the rescaled system of a frame: the sequence of its systems
// rescaled along its ultrafilter.
var JetSystemDef = jetSystemDefThm{family.Define(registry.DefEntry{
	Name:  "JetSystemDef",
	Key:   "prop_389c650eee66a0e1",
	Const: "jet_system",
	Type:  "jet_frame(D) → window_system(prod(num, D))",
	Equations: []string{
		"∀𝒥:jet_frame(D). jet_system(𝒥) = rescaled_system(𝒥.filter, 𝒥.system)",
	},
	Deps: []registry.EntryLike{JetFrameData.Fields[0], JetFrameData.Fields[1]},
	Reading: "Its indices are the pairs z of a rescaling index and an inner " +
		"index, and the conjugation of the frame is read at them: 𝒥.conjugation(z).",
})}

// WittColumnProbeDef — the probe of a matrix M of columns on the tuples of r
// letters of the frames of the rescaled system of the frame 𝒥: the master
// probe of the window f corrected along the action of M, a matrix with r rows
// and n columns of Witt vectors over the tilt of the reference place, carried
// at the index z to the place of the index by the conjugation of the frame.
var WittColumnProbeDef = wittColumnProbeDefThm{family.Define(registry.DefEntry{
	Name:  "WittColumnProbeDef",
	Key:   "prop_8196a34a19e1dae8",
	Const: "witt_column_probe",
	Type: "jet_frame(D) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → num → num → set(complex)) → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀𝒥:jet_frame(D). " +
			"∀L m n r:num. " +
			"∀M:(num → num → num → num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"    witt_column_probe(𝒥, L, m, n, r, M, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        probe_correction(window_field(𝒥.system(fst(z)), snd(z)), " +
			"            witt_frame_matrix(𝒥.system(fst(z)), " +
			"                𝒥.prime, " +
			"                L, " +
			"                m, " +
			"                n, " +
			"                r, " +
			"                λk:num. λj:num. tilt_witt_conjugate(𝒥.conjugation(z), M(k, j)), " +
			"                snd(z)), " +
			"            witt_frame_power(𝒥.system(fst(z)), 𝒥.prime, L, n, snd(z)), " +
			"            I, " +
			"            depth_site(a), " +
			"            witt_frame_master(𝒥.system, 𝒥.prime, L, m, r, I, a, f, z))",
	},
	Deps: []registry.EntryLike{
		WittFrameMatrixDef,
		WittFramePowerDef,
		WittFrameMasterDef,
		TiltWittConjugateDef,
		JetFrameData.Fields[0],
		JetFrameData.Fields[3],
		JetFrameData.Fields[6],
	},
	Reading: "It is the greatest probe below the master that every conjugated column kills. " +
		"With no column it is the master. Its class depends on the columns only through the module " +
		"they span together with the multiples of p^L and of a bracket of the energy of the window.",
})}

// ArithmeticQuotientDef — the rings Q on letters with the maps ρ are the
// quotient of the integers of E by the multiples of p^L along the ultrafilter
// U: E is Galois over the rationals and unramified at p, and on a large set
// of indices ρ is a homomorphism of rings from the integers of E onto the
// finite ring Q that vanishes exactly on the multiples of p^L.
var ArithmeticQuotientDef = arithmeticQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticQuotientDef",
	Key:   "prop_e8d93788a509e40",
	Const: "arithmetic_quotient",
	Type: "set(set(D)) → " +
		"field_ops(complex) → " +
		"num → " +
		"num → " +
		"(D → ring_ops(num)) → " +
		"(D → complex → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀E:field_ops(complex). " +
			"∀p L:num. " +
			"∀Q:(D → ring_ops(num)). " +
			"∀ρ:(D → complex → num). " +
			"    arithmetic_quotient(U, E, p, L, Q, ρ) ⇔ " +
			"    nf_galois(E) ∧ " +
			"    nf_unramified(E, p) ∧ " +
			"    {i:D | " +
			"        ring_homomorphism(nf_integers(E), Q(i), ρ(i)) ∧ " +
			"        finite(Q(i).carrier) ∧ " +
			"        image(ρ(i), nf_integers(E).carrier) = Q(i).carrier ∧ " +
			"        (∀t:complex. " +
			"            t ∈ nf_integers(E).carrier ⇒ " +
			"            (ρ(i, t) = Q(i).zero ⇔ " +
			"                (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&p ^ L) * s)))} ∈ " +
			"    U",
	},
	Reading: "An arithmetic input is a value in the rings Q, and the jets are " +
		"probes on their additive groups. The rings and the maps may change with the " +
		"index, as the reductions of a ring of integral vectors to its finite quotients do.",
})}

// ArithmeticFrameMapDef — the map, at the index z of the rescaled system of
// the frame 𝒥, from the quotient of the integers of its field coded by ρ(z)
// to the tuples of r letters of the frame of the index, for a list h of r
// labels of the Galois group: the coordinate k of the image of a letter is
// the image in the frame of the Witt coefficient at the reference place, at
// the label h(k), of an integer of the field with that letter, carried to the
// place of the index by the conjugation of the frame at z.
var ArithmeticFrameMapDef = arithmeticFrameMapDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticFrameMapDef",
	Key:   "prop_ec9620f43bc75d2a",
	Const: "arithmetic_frame_map",
	Type: "jet_frame(D) → " +
		"num → " +
		"num → " +
		"(prod(num, D) → complex → num) → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"prod(num, D) → " +
		"num → " +
		"num",
	Equations: []string{
		"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀r:num. " +
			"∀h:(num → permutation(complex)). " +
			"∀z:prod(num, D). " +
			"    arithmetic_frame_map(𝒥, L, m, ρ, r, h, z) = " +
			"    λq:num. " +
			"        sequence_letter(λk:num. " +
			"                COND(k < r, " +
			"                    witt_frame_coefficient(𝒥.system(fst(z)), " +
			"                        𝒥.prime, " +
			"                        L, " +
			"                        m, " +
			"                        snd(z), " +
			"                        tilt_witt_conjugate(𝒥.conjugation(z), " +
			"                            witt_coefficient(𝒥.prime, " +
			"                                𝒥.place, " +
			"                                𝒥.field, " +
			"                                h(k), " +
			"                                εt:complex. t ∈ nf_integers(𝒥.field).carrier ∧ ρ(z, t) = q))), " +
			"                    witt_frame(𝒥.system(fst(z)), 𝒥.prime, L, snd(z)).zero))",
	},
	Deps: []registry.EntryLike{
		SequenceLetterDef,
		WittFrameDef,
		WittFrameCoefficientDef,
		TiltWittConjugateDef,
		JetFrameData.Fields[0],
		JetFrameData.Fields[3],
		JetFrameData.Fields[4],
		JetFrameData.Fields[5],
		JetFrameData.Fields[6],
	},
	Reading: "The image does not depend on the integer chosen, the first L coordinates of " +
		"a Witt coefficient depending on the integer modulo p^L only. With σ an automorphism of " +
		"the algebraic numbers over E carrying O onto the place of the index, the coordinate k " +
		"reads at that place the image of the integer under h(k), which σ fixes. A reading at " +
		"the label g with the shift s is taken on the component h = Fr^(−s) ∘ g, Fr the " +
		"Frobenius of O in the group of E, which is that of the place of the index.",
})}

// ArithmeticJetDef — the arithmetic jet of order j at the label g with the
// shift s, of the window f at the floor a on the sector I, in the Witt frame
// of length L and root index m of the rescaled system of the frame 𝒥, read
// from its reference place through its conjugations: the pull, along the map
// of the label to one copy of the Witt frame, of the weighted window
// corrected by the power j of the generator of the kernel of the evaluation at
// the shift s, both carried at the index z to its place by the conjugation of
// the frame at z.
var ArithmeticJetDef = arithmeticJetDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticJetDef",
	Key:   "prop_a6dc64bc917f74dd",
	Const: "arithmetic_jet",
	Type: "jet_frame(D) → " +
		"num → " +
		"num → " +
		"(prod(num, D) → ring_ops(num)) → " +
		"(prod(num, D) → complex → num) → " +
		"permutation(complex) → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀𝒥:jet_frame(D). " +
			"∀L m:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀s j:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"    arithmetic_jet(𝒥, L, m, Q, ρ, g, s, j, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(𝒥.system(fst(z)), snd(z)), " +
			"            arithmetic_frame_map(𝒥, " +
			"                L, " +
			"                m, " +
			"                ρ, " +
			"                1, " +
			"                λk:num. " +
			"                    permutation_pow( " +
			"                        permutation_inverse(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field)), s) * " +
			"                    g, " +
			"                z), " +
			"            additive_group(Q(z)), " +
			"            depth_site(a), " +
			"            witt_column_probe(𝒥, " +
			"                L, " +
			"                m, " +
			"                1, " +
			"                1, " +
			"                λk:num. λi:num. " +
			"                    monoid_pow(tilt_witt_ring(𝒥.prime, 𝒥.place).mul, " +
			"                        tilt_witt_ring(𝒥.prime, 𝒥.place).one, " +
			"                        witt_xi(𝒥.prime, 𝒥.place, s), " +
			"                        j), " +
			"                I, " +
			"                a, " +
			"                f, " +
			"                z))",
	},
	Deps: []registry.EntryLike{
		ArithmeticFrameMapDef,
		WittColumnProbeDef,
		JetFrameData.Fields[0],
		JetFrameData.Fields[3],
		JetFrameData.Fields[4],
		JetFrameData.Fields[5],
	},
	Reading: "With s = 0 it is the jet J_j(g, I, a + h) of the window f = a + h: it reads " +
		"the weighted window on the image of the argument, at the label g, less a multiple, by the " +
		"power j of the generator, of a witness tapped at the floor. The order one is the ordinary " +
		"window on the image under g, and the order zero the tap at the floor. A jet at the shift " +
		"s reads at the label g the frequencies p^s times those of f: in the frame of root index m " +
		"it is the jet without shift, in the frame of root index m + s, of the window ξ ↦ f(ξ / " +
		"p^s). The radius of a momentum is κ times the relative frequency, κ the scale. The data " +
		"of the jet, its coefficients, its generator and the Frobenius, are taken at O; σ is meant " +
		"to be a conjugation of O onto the places of the system over E, as in jet_frame_on.",
})}

// JetFrameOnDef — the frame 𝒥 = jet_frame_of(Z, V, κ, p, O, E, σ) is
// well formed under the geometric price H: the systems Z are a rescaled limit
// system of the positive scale κ along V, read from the reference place O
// above p through the conjugations σ over the number field E: the rescaling
// index times the scale of each system is κ, and on a large set of indices z
// the permutation σ(z) is an automorphism of the algebraic numbers that fixes
// E pointwise and carries O onto the place of the index.
var JetFrameOnDef = jetFrameOnDefThm{family.Define(registry.DefEntry{
	Name:  "JetFrameOnDef",
	Key:   "prop_9e4637c5de970a62",
	Const: "jet_frame_on",
	Type:  "(site_tensor(complex, num → real) → real) → jet_frame(D) → bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). ∀𝒥:jet_frame(D). " +
			"    jet_frame_on(H, 𝒥) ⇔ " +
			"    &0 < 𝒥.scale ∧ " +
			"    algebraic_valuation_ring(𝒥.prime, 𝒥.place) ∧ " +
			"    nf_host(𝒥.field) ∧ " +
			"    (∃t:(num → real). " +
			"        rescaled_limit_system(H, 𝒥.prime, t, 𝒥.filter, 𝒥.system) ∧ " +
			"        (∀b:num. 0 < b ⇒ &b * t(b) = 𝒥.scale)) ∧ " +
			"    {z:prod(num, D) | " +
			"        𝒥.conjugation(z) ∈ " +
			"        field_automorphisms(complex_field_ops, 𝒥.field.carrier, algebraic_numbers) ∧ " +
			"        image(permutation_map(𝒥.conjugation(z)), 𝒥.place) = " +
			"        window_place(𝒥.prime, jet_system(𝒥).point(z))} ∈ " +
			"    jet_system(𝒥).filter",
	},
	Deps: []registry.EntryLike{
		JetSystemDef,
		JetFrameData.Fields[0],
		JetFrameData.Fields[1],
		JetFrameData.Fields[2],
		JetFrameData.Fields[3],
		JetFrameData.Fields[4],
		JetFrameData.Fields[5],
		JetFrameData.Fields[6],
	},
	Reading: "With 𝒥 = jet_frame_of(Z, V, κ, p, O, E, σ), the system itself is jet_system(𝒥), the " +
		"rescaled system of Z along V, and its place may change with the index. Data over the tilt of O " +
		"are read at the index z through σ(z), which carries residues, the tilt and Witt coordinates by " +
		"tilt_witt_conjugate and keeps values. As σ(z) fixes E, the prime of E below O is the prime " +
		"below the place of the index, and the Frobenius of O in the group of E is that of the place of " +
		"the index. The prime p has the rescaled valuation κ · log p, and an energy x in the units of " +
		"the valuation at a place, in which p has the value log p, is the energy κ · x of a window.",
})}

// WittFrameBoundDef — the window f at the floor a on the sector I descends to
// the frame of length L and root index m at the scale κ: 0 < L < m and the
// energy of f above the floor is at most p^(m − L) · κ · log p.
var WittFrameBoundDef = wittFrameBoundDefThm{family.Define(registry.DefEntry{
	Name:  "WittFrameBoundDef",
	Key:   "prop_2b2c5c47f9bc8883",
	Const: "witt_frame_bound",
	Type:  "num → real → num → num → prod(real, real) → real → ((num → real) → real) → bool",
	Equations: []string{
		"∀p:num. ∀κ:real. ∀L m:num. ∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    witt_frame_bound(p, κ, L, m, I, a, f) ⇔ " +
			"    fst(I) < snd(I) ∧ " +
			"    momentum_window(I, a, f) ∧ " +
			"    0 < L ∧ " +
			"    L < m ∧ " +
			"    (∀ξ:(num → real). " +
			"        ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &p ^ (m - L) * (κ * log(&p)))",
	},
})}

// ArithmeticJetWindowDef — the window f at the floor a on the sector I is
// admissible for a jet of order j in the frame of length L and root index m
// at the scale κ, with the energy bound n: it depends on the radius only, its
// energy above the floor is at most n · κ · log p and at most p^(m − L) · κ ·
// log p, and 0 < n, j + n ≤ L + 1 and 0 < L < m.
var ArithmeticJetWindowDef = arithmeticJetWindowDefThm{family.Define(registry.DefEntry{
	Name:  "ArithmeticJetWindowDef",
	Key:   "prop_8f389a76b3790dae",
	Const: "arithmetic_jet_window",
	Type: "num → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀p:num. ∀κ:real. ∀L m j n:num. ∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    arithmetic_jet_window(p, κ, L, m, j, n, I, a, f) ⇔ " +
			"    witt_frame_bound(p, κ, L, m, I, a, f) ∧ " +
			"    0 < n ∧ " +
			"    j + n ≤ L + 1 ∧ " +
			"    (∀ξ η:(num → real). " +
			"        ξ ∈ momentum_cone(I) ∧ η ∈ momentum_cone(I) ∧ ξ(1) = η(1) ⇒ f(ξ) = f(η)) ∧ " +
			"    (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &n * (κ * log(&p)))",
	},
	Deps: []registry.EntryLike{WittFrameBoundDef},
	Reading: "The requests of one comparison share the frame and the bound n, so the " +
		"length exceeds every order of the comparison by n − 1 at least: the common precision.",
})}
