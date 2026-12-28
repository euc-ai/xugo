package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/registry"
)

var AlgebraicValuationGaloisConjugate = algebraicValuationGaloisConjugateThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationGaloisConjugate",
	Key:  "prop_e48aef405c861d04",
	Reading: "Any two valuation rings of the algebraic numbers above p " +
		"are carried one to the other, inside any number field Galois over " +
		"the rationals, by an element of its Galois group, values included.",
	Deps: []registry.EntryLike{
		AlgebraicValuationConjugate,
		AlgebraicValuationRestriction,
		relative_primes.RationalPrimeFibre,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O₁ O₂:set(complex). ∀K:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O₁)",
			"algebraic_valuation_ring(p, O₂)",
			"nf_galois(K)",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_group(K).carrier ∧ " +
			"    image(permutation_map(g), O₁ ∩ K.carrier) = O₂ ∩ K.carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ K.carrier ∧ x ≠ &0 ⇒ " +
			"        place_value(p, O₂, permutation_map(g, x)) = place_value(p, O₁, x))",
	},
		"Apply AlgebraicValuationConjugate over the rational subfield. Both rings meet it in "+
			"the localization of the integers at p, the only prime of the rational subfield above p."),
})}

var UnramifiedPlaceQuotient = unramifiedPlaceQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedPlaceQuotient",
	Key:  "prop_696a5d5585a47900",
	Reading: "For a number field unramified at p, an integer of the field is a multiple " +
		"of p^L in a valuation ring above p exactly when it lies in the L-th power of the " +
		"prime under that ring. So the quotients of the integers by the powers of that " +
		"prime embed in the quotients of the valuation ring by the powers of p.",
	Deps: []registry.EntryLike{
		PlaceValueOrder,
		AlgebraicValuationPowers,
		number_field_places.PrimePowerMembership,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀E:field_ops(complex). ∀L:num. ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_host(E)",
			"nf_unramified(E, p)",
			"x ∈ nf_integers(E).carrier",
		},
		Conclusion: "x ∈ place_power(p, O, L) ⇔ x ∈ ideal_pow(nf_integers(E), place_prime(O, E), L)",
	},
		"By PlaceValueOrder the value of a nonzero x is its order at the prime "+
			"place_prime(O, E) times log p, the ramification index being one. Compare "+
			"AlgebraicValuationPowers with the description of the powers of a prime by the order."),
})}

var PlaceFrobeniusCongruence = placeFrobeniusCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PlaceFrobeniusCongruence",
	Key:  "prop_56febc7febed1d83",
	Reading: "For a number field E Galois over the rationals and unramified at p, place_frobenius " +
		"is the one element of the Galois group that acts on the integers of E as the p-th power modulo " +
		"the non-units of the valuation ring, and the congruence holds modulo p in the valuation ring.",
	Deps: []registry.EntryLike{
		galois_primes.UnramifiedFrobenius,
		AlgebraicValuationRestriction,
		PlaceValueOrder,
		AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀E:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"x ∈ nf_integers(E).carrier",
		},
		Conclusion: "place_frobenius(p, O, E) ∈ nf_group(E).carrier ∧ " +
			"permutation_map(place_frobenius(p, O, E), x) - monoid_pow(complex_mul, &1, x, p) ∈ " +
			"place_power(p, O, 1) ∧ " +
			"(∀h:permutation(complex). " +
			"    h ∈ nf_group(E).carrier ∧ " +
			"    (∀y:complex. " +
			"        y ∈ nf_integers(E).carrier ⇒ " +
			"        permutation_map(h, y) - monoid_pow(complex_mul, &1, y, p) ∈ place_ideal(O)) ⇒ " +
			"    h = place_frobenius(p, O, E))",
	},
		"The non-units of the valuation ring meet the integers of E in a prime above p "+
			"by AlgebraicValuationRestriction, and galois_primes.UnramifiedFrobenius at that "+
			"prime gives the unique element the choice names. A nonzero element of that "+
			"prime has value its order times log p (PlaceValueOrder), the ramification index "+
			"being one, hence at least log p, so it is a multiple of p in the valuation ring."),
})}

var TiltRingPerfect = tiltRingPerfectThm{family.Add(registry.ProofEntry{
	Name: "TiltRingPerfect",
	Key:  "prop_a60ec3ccf9ac8445",
	Reading: "The tilt of a valuation ring above p, the sequences of residues modulo p each " +
		"of which is the p-th power of the next under coordinatewise operations, is a perfect " +
		"ring of characteristic p. The inverse of its p-th power map drops the first coordinate.",
	Deps: []registry.EntryLike{
		AlgebraicValuationPowers,
		finite_field.FrobeniusRingHomomorphism,
		witt_vectors.RingPerfectDef,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "ring_perfect(tilt_ring(p, O), p) ∧ " +
			"(∀z:(num → set(complex)). " +
			"    z ∈ tilt_ring(p, O).carrier ⇒ " +
			"    (λn:num. z(n + 1)) ∈ tilt_ring(p, O).carrier ∧ " +
			"    monoid_pow(tilt_ring(p, O).mul, tilt_ring(p, O).one, λn:num. z(n + 1), p) = z)",
	},
		"The residue ring modulo p has characteristic p, so its p-th power map is a ring homomorphism "+
			"and the compatible sequences are closed under the coordinatewise operations. The p-th power "+
			"of the sequence with the first coordinate dropped is the sequence itself, and a sequence "+
			"whose p-th power vanishes has every coordinate zero, each being the p-th power of the next."),
})}

var TiltCoordinateOnto = tiltCoordinateOntoThm{family.Add(registry.ProofEntry{
	Name: "TiltCoordinateOnto",
	Key:  "prop_d43762e517b973a7",
	Reading: "Every residue modulo p of the valuation ring is " +
		"the n-th coordinate of an element of the tilt, for every n.",
	Deps: []registry.EntryLike{
		AlgebraicValuationRoots,
		AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x:complex. ∀n:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "∃z:(num → set(complex)). " +
			"    z ∈ tilt_ring(p, O).carrier ∧ z(n) = place_residue(p, O, 1, x)",
	},
		"Take a compatible sequence of p-power roots of x by AlgebraicValuationRoots. Put the residue of "+
			"its k-th term at coordinate n + k and the residue of the p^k-th power of x at coordinate n − k."),
})}

var TiltValueStable = tiltValueStableThm{family.Add(registry.ProofEntry{
	Name: "TiltValueStable",
	Key:  "prop_ecc5e71589fe86bb",
	Reading: "Once a coordinate of an element of the tilt is nonzero, every later coordinate " +
		"is nonzero, every lift u of the n-th coordinate has value below log p, and p^n times " +
		"that value is the same for every such n and lift: it is the value of the element.",
	Deps: []registry.EntryLike{
		AlgebraicValuationLaws,
		AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀z:(num → set(complex)). ∀n:num. ∀u:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"u ∈ O",
			"z(n) = place_residue(p, O, 1, u)",
			"z(n) ≠ place_quotient(p, O, 1).zero",
		},
		Conclusion: "z(n + 1) ≠ place_quotient(p, O, 1).zero ∧ " +
			"place_value(p, O, u) < log(&p) ∧ " +
			"tilt_value(p, O, z) = &p ^ n * place_value(p, O, u)",
	},
		"A lift of a nonzero residue is not a multiple of p, so its value is below log p, and two lifts "+
			"differ by a multiple of p, hence have the same value. The p-th power of a lift of the next "+
			"coordinate is a lift of this one, so the value there is this value divided by p and that "+
			"coordinate is nonzero. All the candidates in the choice that defines the value therefore agree."),
})}

var TiltValuation = tiltValuationThm{family.Add(registry.ProofEntry{
	Name: "TiltValuation",
	Key:  "prop_7ec4db4f05f0e92b",
	Reading: "The value on the tilt is a valuation: on nonzero elements " +
		"it is nonnegative, additive on products, which are nonzero, and at " +
		"least the minimum on a nonzero sum. It vanishes exactly on the units.",
	Deps: []registry.EntryLike{
		TiltValueStable,
		TiltRingPerfect,
		AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"w ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
			"w ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "tilt_ring(p, O).mul(z, w) ≠ tilt_ring(p, O).zero ∧ " +
			"tilt_value(p, O, tilt_ring(p, O).mul(z, w)) = tilt_value(p, O, z) + tilt_value(p, O, w) ∧ " +
			"(tilt_ring(p, O).add(z, w) ≠ tilt_ring(p, O).zero ⇒ " +
			"    min(tilt_value(p, O, z), tilt_value(p, O, w)) ≤ " +
			"    tilt_value(p, O, tilt_ring(p, O).add(z, w))) ∧ " +
			"&0 ≤ tilt_value(p, O, z) ∧ " +
			"(tilt_value(p, O, z) = &0 ⇔ ring_unit(tilt_ring(p, O), z))",
	},
		"Read both values at one coordinate n so deep that the values of the two lifts add up "+
			"to less than log p. The product of the lifts is then not a multiple of p and lifts the "+
			"coordinate of the product, and the sum of the lifts lifts the coordinate of the sum. "+
			"Apply AlgebraicValuationLaws to the lifts and TiltValueStable three times. An element "+
			"of value zero has unit lifts, whose inverses give the inverse coordinate by coordinate."),
})}

var TiltIntegralDomain = tiltIntegralDomainThm{family.Add(registry.ProofEntry{
	Name:    "TiltIntegralDomain",
	Key:     "prop_be030c89b362c0d",
	Reading: "The tilt of a valuation ring of the algebraic numbers above p is an integral domain.",
	Deps: []registry.EntryLike{
		TiltValuation,
		TiltRingPerfect,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "integral_domain_on(tilt_ring(p, O))",
	},
		"The ring is commutative by TiltRingPerfect, the product of two nonzero elements is nonzero "+
			"by TiltValuation, and one is not zero because the valuation ring is not all multiples of p."),
})}

var TiltValueGroup = tiltValueGroupThm{family.Add(registry.ProofEntry{
	Name: "TiltValueGroup",
	Key:  "prop_a78acce12c4f8e97",
	Reading: "The values of the nonzero elements of the tilt " +
		"are exactly the nonnegative rational multiples of log p.",
	Deps: []registry.EntryLike{
		TiltValueStable,
		TiltCoordinateOnto,
		AlgebraicValuationGroup,
		AlgebraicValuationRoots,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "{tilt_value(p, O, z) | " +
			"    z:(num → set(complex)) | " +
			"    z ∈ tilt_ring(p, O).carrier ∧ z ≠ tilt_ring(p, O).zero} = " +
			"{r * log(&p) | r:real | rational(r) ∧ &0 ≤ r}",
	},
		"A value is p^n times the value of a lift, a nonnegative rational multiple of log p. For a "+
			"given nonnegative rational r choose n with r below p^n and an element of the valuation ring of "+
			"value (r / p^n) log p. The tilt element whose n-th coordinate is its residue has value r log p."),
})}

var TiltDivides = tiltDividesThm{family.Add(registry.ProofEntry{
	Name: "TiltDivides",
	Key:  "prop_26f63b189c838130",
	Reading: "In the tilt a nonzero element z divides w exactly when w is zero or the value of " +
		"z is at most the value of w. A unit divides everything and zero is divisible by everything.",
	Deps: []registry.EntryLike{
		TiltValueStable,
		TiltValuation,
		AlgebraicValuationLaws,
		AlgebraicValuationPowers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"w ∈ tilt_ring(p, O).carrier",
			"z ≠ tilt_ring(p, O).zero",
		},
		Conclusion: "(∃q:(num → set(complex)). " +
			"    q ∈ tilt_ring(p, O).carrier ∧ w = tilt_ring(p, O).mul(z, q)) ⇔ " +
			"w = tilt_ring(p, O).zero ∨ tilt_value(p, O, z) ≤ tilt_value(p, O, w)",
	},
		"For coordinate r take lifts of the coordinates of index r + k of z and w, with k so large "+
			"that p^k times the gap between log p and the value of the lift of z is at least log p. The "+
			"quotient of the lifts lies in the valuation ring. Changing the lifts changes it by an "+
			"element of value at least that gap, which the p^k-th power absorbs modulo p, so the residue "+
			"of the p^k-th power of the quotient is well defined. Computed at one depth the coordinates "+
			"are compatible and multiply z to w. The converse is the additivity of TiltValuation."),
})}

var TiltCoordinateZero = tiltCoordinateZeroThm{family.Add(registry.ProofEntry{
	Name: "TiltCoordinateZero",
	Key:  "prop_a6dff7c420f8cac8",
	Reading: "The n-th coordinate of an element of the tilt vanishes " +
		"exactly when the element is zero or its value is at least p^n log " +
		"p. At n = 0 these are the multiples of an element of value log p.",
	Deps: []registry.EntryLike{
		TiltValueStable,
		AlgebraicValuationPowers,
		AlgebraicValuationLaws,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀z:(num → set(complex)). ∀n:num.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
		},
		Conclusion: "z(n) = place_quotient(p, O, 1).zero ⇔ " +
			"z = tilt_ring(p, O).zero ∨ &p ^ n * log(&p) ≤ tilt_value(p, O, z)",
	},
		"For a nonzero element take a nonzero coordinate of index N above n and a lift u of it. The "+
			"n-th coordinate is the residue of the p^(N−n)-th power of u, which is a multiple of p exactly "+
			"when p^(N−n) times the value of u is at least log p. Multiply by p^n and use TiltValueStable."),
})}
