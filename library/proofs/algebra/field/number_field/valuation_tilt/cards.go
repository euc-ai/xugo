package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/decomposition_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/registry"
)

var AlgebraicNumbersGaloisHost = algebraicNumbersGaloisHostThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicNumbersGaloisHost",
	Key:  "prop_1e887d4ceec2df56",
	Reading: "Every number field inside the complex numbers consists of algebraic numbers, and " +
		"every finite set of algebraic numbers lies in one such field that is Galois over the rationals.",
	Deps: []registry.EntryLike{
		complex_polynomial.AlgebraicallyClosed,
		algebraic_closure.SplittingFieldInClosed,
		algebraic_element.FiniteExtensionAlgebraicElements,
		algebraic_element.FiniteSubextensionOfAlgebraic,
		number_field_places.HostRationalExtension,
	},
	Build: family.Card(
		"(∀K:field_ops(complex). nf_host(K) ⇒ K.carrier ⊆ algebraic_numbers) ∧ "+
			"(∀S:set(complex). "+
			"    finite(S) ∧ S ⊆ algebraic_numbers ⇒ ∃K:field_ops(complex). nf_galois(K) ∧ S ⊆ K.carrier)",
		"A number field hosted in the complex numbers is a finite extension of the rational "+
			"subfield, so its elements are algebraic. For a finite set of algebraic numbers take the "+
			"splitting field inside the complex numbers of the product of their minimal polynomials. It "+
			"is finite and normal over the rationals, and separable because the characteristic is zero."),
})}

var AlgebraicValuationExists = algebraicValuationExistsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationExists",
	Key:  "prop_60e3b4bde545def7",
	Reading: "Every prime of a number field above p is cut out by a " +
		"valuation ring of the algebraic numbers: the non-units of the " +
		"valuation ring that are integers of the field are exactly the prime.",
	Deps: []registry.EntryLike{
		valuation_ring.ValuationRingDominates,
		algebraic_element.AlgebraicElementsSubfield,
		number_field_places.NonzeroPrimeMaximal,
		AlgebraicNumbersGaloisHost,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "∃O:set(complex). " +
			"    algebraic_valuation_ring(p, O) ∧ place_ideal(O) ∩ nf_integers(K).carrier = P",
	},
		"Apply valuation_ring.ValuationRingDominates in the field of algebraic numbers to the ring "+
			"of integers of K and its proper ideal P. The non-units of the resulting valuation ring "+
			"meet the integers of K in a proper ideal containing the maximal ideal P, and p lies in P."),
})}

var AlgebraicValuationFromPrimes = algebraicValuationFromPrimesThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationFromPrimes",
	Key:  "prop_b946be25762adc8",
	Reading: "A choice of one prime above p in every number field inside the complex numbers, given " +
		"as the traces Q ∩ K of one set Q, comes from exactly one valuation ring of the algebraic numbers.",
	Deps: []registry.EntryLike{
		AlgebraicNumbersGaloisHost,
		number_field_places.LocalizationByOrder,
		number_field_places.PrimeContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀Q:set(complex).",
		Hypotheses: []string{
			"nat_prime(p)",
			"∀K:field_ops(complex). nf_host(K) ⇒ Q ∩ K.carrier ∈ nf_above(K, p)",
		},
		Conclusion: "∃O:set(complex). " +
			"    algebraic_valuation_ring(p, O) ∧ " +
			"    (∀K:field_ops(complex). " +
			"        nf_host(K) ⇒ place_ideal(O) ∩ nf_integers(K).carrier = Q ∩ K.carrier) ∧ " +
			"    (∀V:set(complex). " +
			"        algebraic_valuation_ring(p, V) ∧ " +
			"        (∀K:field_ops(complex). " +
			"            nf_host(K) ⇒ place_ideal(V) ∩ nf_integers(K).carrier = Q ∩ K.carrier) ⇒ " +
			"        V = O)",
	},
		"Take the union over the number fields K of the localizations of their integers at Q "+
			"∩ K. The primes are compatible under inclusion of fields, so the union is directed, "+
			"a subring, and contains x or its inverse for every nonzero algebraic x. A second "+
			"valuation ring with the same primes meets every K in the same localization."),
})}

var AlgebraicValuationRestriction = algebraicValuationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationRestriction",
	Key:  "prop_ebb79cea5cad2038",
	Reading: "A valuation ring of the algebraic numbers above p meets a number field K in the " +
		"localization of its integers at a prime above p, and on K its value is the order at that " +
		"prime times log p over the ramification index: minus the normalized logarithmic absolute value.",
	Deps: []registry.EntryLike{
		valuation_ring.ValuationRingIntegrallyClosed,
		valuation_ring.ValuationNonUnitsPrime,
		number_field_places.LocalizationByOrder,
		number_field_places.FinitePlaceData,
		number_field_places.ProductFormula,
		AlgebraicNumbersGaloisHost,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_host(K)",
		},
		Conclusion: "«P» ∈ nf_above(K, p) ∧ " +
			"O ∩ K.carrier = nf_localized(K, K, «P») ∧ " +
			"(∀x:complex. x ∈ K.carrier ∧ x ≠ &0 ⇒ place_value(p, O, x) = -nf_log_abs(K, «P», x))",
		Abbrev: Abbrev{
			{Name: "P", Text: "place_ideal(O) ∩ nf_integers(K).carrier"},
		},
	},
		"A valuation ring is integrally closed and contains the integers, so it contains the "+
			"integers of K, and its non-units meet them in a prime containing p. A valuation ring of "+
			"K containing the localization at that prime and not all of K is the localization. A "+
			"power x^b divided by p^a lies in the localization exactly when a/b is at most the order "+
			"of x over the ramification index, which evaluates the supremum that defines the value."),
})}

var AlgebraicValuationLaws = algebraicValuationLawsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationLaws",
	Key:  "prop_939d880fee69b71f",
	Reading: "The value of a valuation ring above p is a valuation on the " +
		"nonzero algebraic numbers with value log p at p. The ring is the set " +
		"of elements of nonnegative value and its non-units have positive value.",
	Deps: []registry.EntryLike{
		AlgebraicValuationRestriction,
		AlgebraicNumbersGaloisHost,
		number_field_places.FinitePlaceData,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ algebraic_numbers",
			"y ∈ algebraic_numbers",
			"x ≠ &0",
			"y ≠ &0",
		},
		Conclusion: "place_value(p, O, complex_of_real(&p)) = log(&p) ∧ " +
			"place_value(p, O, x * y) = place_value(p, O, x) + place_value(p, O, y) ∧ " +
			"(x + y ≠ &0 ⇒ min(place_value(p, O, x), place_value(p, O, y)) ≤ place_value(p, O, x + y)) ∧ " +
			"(x ∈ O ⇔ &0 ≤ place_value(p, O, x)) ∧ " +
			"(x ∈ place_ideal(O) ⇔ &0 < place_value(p, O, x))",
	},
		"Put x and y in one number field and read the value there by AlgebraicValuationRestriction. "+
			"The order at a prime is a discrete valuation whose value at p is the ramification index, "+
			"and the localization consists of zero and the elements of nonnegative order."),
})}

var AlgebraicValuationGroup = algebraicValuationGroupThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationGroup",
	Key:  "prop_ff9e52a7c2220850",
	Reading: "The values of the nonzero algebraic numbers at a " +
		"valuation ring above p are exactly the rational multiples of log p.",
	Deps: []registry.EntryLike{
		AlgebraicValuationRestriction,
		AlgebraicValuationLaws,
		AlgebraicNumbersGaloisHost,
		algebraic_closure.NthRootInClosedField,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "{place_value(p, O, x) | x:complex | x ∈ algebraic_numbers ∧ x ≠ &0} = " +
			"{r * log(&p) | r:real | rational(r)}",
	},
		"On a number field the value is an integer multiple of log p over the "+
			"ramification index. Conversely a b-th root of p^a in the algebraic numbers has "+
			"value (a/b) log p by multiplicativity, and its inverse has the opposite value."),
})}

var AlgebraicValuationPowers = algebraicValuationPowersThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationPowers",
	Key:  "prop_514d48b23565edf7",
	Reading: "The multiples of p^L in a valuation ring above p are zero and the elements of value at " +
		"least L log p. They form an ideal, the quotient by it is a commutative ring, and the residue " +
		"map onto the quotient is a surjective ring homomorphism that vanishes exactly on that ideal.",
	Deps: []registry.EntryLike{
		AlgebraicValuationLaws,
		quotient_ring.IdealQuotientProjection,
		quotient_ring.CosetEqIdealIff,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀L:num. ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "(x ∈ place_power(p, O, L) ⇔ x = &0 ∨ &L * log(&p) ≤ place_value(p, O, x)) ∧ " +
			"ring_ideal(restrict_ring(complex_ring, O), place_power(p, O, L)) ∧ " +
			"ring_homomorphism(restrict_ring(complex_ring, O), " +
			"    place_quotient(p, O, L), " +
			"    place_residue(p, O, L)) ∧ " +
			"image(place_residue(p, O, L), O) = place_quotient(p, O, L).carrier ∧ " +
			"(place_residue(p, O, L, x) = place_quotient(p, O, L).zero ⇔ x ∈ place_power(p, O, L))",
	},
		"A nonzero x of the ring is p^L times an element of the ring exactly when x divided by "+
			"p^L has nonnegative value, by AlgebraicValuationLaws. The multiples of one element "+
			"form an ideal, and the remaining assertions are quotient_ring.IdealQuotientProjection "+
			"and quotient_ring.CosetEqIdealIff at that ideal."),
})}

var AlgebraicValuationResidueField = algebraicValuationResidueFieldThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationResidueField",
	Key:  "prop_6e8719fd35de5d30",
	Reading: "The non-units of a valuation ring of the algebraic numbers above p " +
		"form a maximal ideal, and the residue field is an algebraically closed field " +
		"of characteristic p every finite subset of which lies in a finite subfield.",
	Deps: []registry.EntryLike{
		valuation_ring.ValuationNonunitsIdeal,
		valuation_ring.ValuationRingIntegrallyClosed,
		valuation_ring.ValuationRootNearResidue,
		AlgebraicValuationRestriction,
		number_field_places.ResidueField,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "maximal_ideal(restrict_ring(complex_ring, O), place_ideal(O)) ∧ " +
			"algebraically_closed_field_on(«k») ∧ " +
			"ring_prime_characteristic(field_ring(«k»), p) ∧ " +
			"locally_finite_field(«k»)",
		Abbrev: Abbrev{
			{Name: "k", Text: "ideal_quotient_field(restrict_ring(complex_ring, O), place_ideal(O))"},
		},
	},
		"A monic polynomial over the residue field lifts to a monic polynomial over the "+
			"ring. It has a root among the algebraic numbers, which is integral over the ring "+
			"and so lies in it. A finite set of residues comes from one number field, whose "+
			"integers have a finite residue field at the prime under the valuation ring."),
})}

var AlgebraicValuationConjugate = algebraicValuationConjugateThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationConjugate",
	Key:  "prop_b91a5da2d00fdf9e",
	Reading: "Two valuation rings above p that agree on a number field F are carried " +
		"one to the other, inside any finite Galois extension K of F, by an automorphism " +
		"of K over F, which also carries the value of the first to the value of the second.",
	Deps: []registry.EntryLike{
		AlgebraicValuationRestriction,
		number_field_places.GaloisPrimeAction,
		number_field_places.PrimeContraction,
		number_field_places.AutomorphismOfIntegers,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O₁ O₂:set(complex). ∀F K:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O₁)",
			"algebraic_valuation_ring(p, O₂)",
			"nf_extension(F, K)",
			"galois_over(K, F.carrier, K.carrier)",
			"O₁ ∩ F.carrier = O₂ ∩ F.carrier",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_relative_group(F, K).carrier ∧ " +
			"    image(permutation_map(g), O₁ ∩ K.carrier) = O₂ ∩ K.carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ K.carrier ∧ x ≠ &0 ⇒ " +
			"        place_value(p, O₂, permutation_map(g, x)) = place_value(p, O₁, x))",
	},
		"The two rings induce primes of K above one prime of F, and the relative Galois group is "+
			"transitive on those. An automorphism carrying the first prime to the second carries the "+
			"localization to the localization. The condition that defines the value of an element of "+
			"K is a membership in the trace of the ring on K, which the automorphism transports."),
})}

var AlgebraicValuationGaloisConjugate = algebraicValuationGaloisConjugateThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationGaloisConjugate",
	Key:  "prop_e48aef405c861d04",
	Reading: "Any two valuation rings of the algebraic numbers above p " +
		"are carried one to the other, inside any number field Galois over " +
		"the rationals, by an element of its Galois group, values included.",
	Deps: []registry.EntryLike{
		AlgebraicValuationConjugate,
		AlgebraicValuationRestriction,
		number_field_places.RationalPrimeFibre,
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

var AlgebraicValuationRoots = algebraicValuationRootsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationRoots",
	Key:  "prop_8f9b6187d56e2c1e",
	Reading: "Every element of a valuation ring of the algebraic numbers has a compatible sequence " +
		"of p-power roots in the ring: r(0) is the element and each term is the p-th power of the next.",
	Deps: []registry.EntryLike{
		algebraic_closure.AlgebraicElementsAlgebraicallyClosed,
		algebraic_closure.NthRootInClosedField,
		valuation_ring.ValuationRingIntegrallyClosed,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ O",
		},
		Conclusion: "∃r:(num → complex). " +
			"    r(0) = x ∧ (∀k:num. r(k) ∈ O ∧ monoid_pow(complex_mul, &1, r(k + 1), p) = r(k))",
	},
		"The algebraic numbers are algebraically closed, so every element has a p-th root, "+
			"which is integral over the ring and lies in it. Choose the roots one after the other."),
})}

var UnramifiedPowerQuotient = unramifiedPowerQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedPowerQuotient",
	Key:  "prop_ed3442a98c86cf05",
	Reading: "At a prime p unramified in a number field the multiples of p^L are the " +
		"integers lying in the L-th power of every prime above p, residues modulo those powers " +
		"can be prescribed independently, and an integer lies in the L-th power of a prime above " +
		"p exactly when a multiple of it by an integer outside the prime is divisible by p^L.",
	Deps: []registry.EntryLike{
		number_field_places.Places,
		number_field_places.ProductFormula,
		number_field_places.PrimePowerMembership,
		number_field_places.IdealMembershipByOrders,
		number_field_places.LocalizationByOrder,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀p L:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_unramified(E, p)",
		},
		Conclusion: "{complex_of_real(&p ^ L) * y | y:complex | y ∈ nf_integers(E).carrier} = " +
			"⋂{ideal_pow(nf_integers(E), W, L) | W:set(complex) | W ∈ nf_above(E, p)} ∧ " +
			"(∀c:(set(complex) → complex). " +
			"    (∀W:set(complex). W ∈ nf_above(E, p) ⇒ c(W) ∈ nf_integers(E).carrier) ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ nf_integers(E).carrier ∧ " +
			"        (∀W:set(complex). W ∈ nf_above(E, p) ⇒ x - c(W) ∈ ideal_pow(nf_integers(E), W, L))) ∧ " +
			"(∀W:set(complex). ∀x:complex. " +
			"    W ∈ nf_above(E, p) ∧ x ∈ nf_integers(E).carrier ⇒ " +
			"    (x ∈ ideal_pow(nf_integers(E), W, L) ⇔ " +
			"        ∃s y:complex. " +
			"            s ∈ nf_integers(E).carrier ∧ " +
			"            s ∉ W ∧ " +
			"            y ∈ nf_integers(E).carrier ∧ " +
			"            s * x = complex_of_real(&p ^ L) * y))",
	},
		"The order of p at every prime above it is one and it is zero at the other primes, so "+
			"membership in the ideal of multiples of p^L is membership in every L-th power. The "+
			"powers of distinct maximal ideals are pairwise comaximal, which gives the simultaneous "+
			"residues. The last assertion reads the order of x at the prime in the localization."),
})}

var UnramifiedPlaceQuotient = unramifiedPlaceQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedPlaceQuotient",
	Key:  "prop_e33dcd349acf4af3",
	Reading: "For a number field unramified at p, an integer of the field is a multiple " +
		"of p^L in a valuation ring above p exactly when it lies in the L-th power of the " +
		"prime under that ring. So the quotients of the integers by the powers of that " +
		"prime embed in the quotients of the valuation ring by the powers of p.",
	Deps: []registry.EntryLike{
		AlgebraicValuationRestriction,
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
		Conclusion: "x ∈ place_power(p, O, L) ⇔ " +
			"x ∈ ideal_pow(nf_integers(E), place_ideal(O) ∩ nf_integers(E).carrier, L)",
	},
		"By AlgebraicValuationRestriction the value of a nonzero x is its order at the prime "+
			"times log p, the ramification index being one. Compare AlgebraicValuationPowers "+
			"with the description of the powers of a prime by the order."),
})}

var UnramifiedResidueLift = unramifiedResidueLiftThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedResidueLift",
	Key:  "prop_d2f77ace56c4426f",
	Reading: "At a prime W above an unramified p in a number field Galois over " +
		"the rationals, every automorphism of the residue ring at W is induced by " +
		"exactly one element of the Galois group, and that element fixes W.",
	Deps: []registry.EntryLike{
		number_field_places.GaloisPrimeAction,
		number_field_places.RationalPrimeFibre,
		decomposition_group.ResidueAutomorphismLift,
		decomposition_group.InertiaOrderAndFrobenius,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex). ∀u:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
			"ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
				"    ideal_quotient_ring(nf_integers(E), W), " +
				"    u)",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ " +
			"    image(permutation_map(g), W) = W ∧ " +
			"    «induces»(g) ∧ " +
			"    (∀h:permutation(complex). h ∈ nf_group(E).carrier ∧ «induces»(h) ⇒ h = g)",
		Abbrev: Abbrev{
			{Name: "induces", Text: "λσ:permutation(complex). ∀y:complex. " +
				"    y ∈ nf_integers(E).carrier ⇒ " +
				"    u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
				"    ideal_quotient_projection(nf_integers(E), W, permutation_map(σ, y))"},
		},
	},
		"A ring automorphism of the residue ring fixes the classes of the rational integers, so "+
			"number_field_places.GaloisPrimeAction over the rational subfield lifts it to the stabilizer of "+
			"W. An element inducing the given automorphism sends W into W, and two such elements differ by "+
			"an element of the inertia group, which has one element because the ramification index is one."),
})}

var UnramifiedFrobenius = unramifiedFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedFrobenius",
	Key:  "prop_80517489b691b9d5",
	Reading: "At a prime W above an unramified p in a number field Galois over the " +
		"rationals there is exactly one element g of the Galois group with g(x) ≡ x^p modulo W " +
		"on the integers. It generates the stabilizer of W, a cyclic group whose order is the " +
		"residue degree, and the element attached to the prime h(W) is the conjugate h g h⁻¹.",
	Deps: []registry.EntryLike{
		number_field_places.GaloisPrimeAction,
		number_field_places.RationalPrimeFibre,
		number_field_places.FrobeniusWeight,
		decomposition_group.InertiaOrderAndFrobenius,
		UnramifiedResidueLift,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ " +
			"    «frobenius»(g, W) ∧ " +
			"    (∀h:permutation(complex). h ∈ nf_group(E).carrier ∧ «frobenius»(h, W) ⇒ h = g) ∧ " +
			"    {h:permutation(complex) | h ∈ nf_group(E).carrier ∧ image(permutation_map(h), W) = W} = " +
			"    {monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) | k:num | k < nf_f(E, W)} ∧ " +
			"    (∀k:num. " +
			"        monoid_pow(nf_group(E).mul, nf_group(E).one, g, k) = nf_group(E).one ⇔ " +
			"        nf_f(E, W) ∣ k) ∧ " +
			"    (∀h:permutation(complex). " +
			"        h ∈ nf_group(E).carrier ⇒ " +
			"        «frobenius»(nf_group(E).mul(nf_group(E).mul(h, g), nf_group(E).inv(h)), " +
			"            image(permutation_map(h), W)))",
		Abbrev: Abbrev{
			{Name: "frobenius", Text: "λσ:permutation(complex). λV:set(complex). ∀x:complex. " +
				"    x ∈ nf_integers(E).carrier ⇒ permutation_map(σ, x) - monoid_pow(complex_mul, &1, x, p) ∈ V"},
		},
	},
		"The stabilizer of W maps isomorphically onto the automorphisms of the residue "+
			"field, the inertia group being trivial, and those form a cyclic group of order "+
			"the residue degree generated by the p-th power map. The element inducing that "+
			"map is g. Conjugating the congruence by h moves it to the prime h(W)."),
})}

var UnramifiedEmbeddingComponents = unramifiedEmbeddingComponentsThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedEmbeddingComponents",
	Key:  "prop_4ccab147f126ee28",
	Reading: "At a prime W above an unramified p in a number field E Galois over the rationals, " +
		"distinct elements of the Galois group differ modulo W on some integer, and every family of " +
		"residues modulo W^L indexed by the Galois group is realized as g ↦ Σ g(t(i)) b(i) for " +
		"finitely many integers t(i), b(i). So the integers of E with coefficients extended to the " +
		"residues modulo W^L split into one copy of those residues for each element of the group.",
	Deps: []registry.EntryLike{
		number_field_places.GaloisPrimeAction,
		number_field_places.RationalPrimeFibre,
		number_field_places.HostIntegralBasis,
		different.RamifiedDividesDiscriminant,
		UnramifiedPowerQuotient,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀p L:num. ∀W:set(complex).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
		},
		Conclusion: "(∀g h:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ h ∈ nf_group(E).carrier ∧ g ≠ h ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ nf_integers(E).carrier ∧ permutation_map(g, x) - permutation_map(h, x) ∉ W) ∧ " +
			"(∀c:(permutation(complex) → complex). " +
			"    (∀g:permutation(complex). g ∈ nf_group(E).carrier ⇒ c(g) ∈ nf_integers(E).carrier) ⇒ " +
			"    ∃n:num. ∃t b:(num → complex). " +
			"        (∀i:num. i < n ⇒ t(i) ∈ nf_integers(E).carrier ∧ b(i) ∈ nf_integers(E).carrier) ∧ " +
			"        (∀g:permutation(complex). " +
			"            g ∈ nf_group(E).carrier ⇒ " +
			"            module_sum(complex_add, " +
			"                &0, " +
			"                {i:num | i < n}, " +
			"                λi:num. permutation_map(g, t(i)) * b(i)) - " +
			"            c(g) ∈ " +
			"            ideal_pow(nf_integers(E), W, L)))",
	},
		"Two group elements that agree modulo W on the integers differ by an element of the "+
			"inertia group of a prime above p, which is trivial. For the second assertion take for "+
			"t an integral basis. The square of the determinant of the matrix of its conjugates is "+
			"the discriminant, a rational integer prime to p because p is unramified, so the "+
			"matrix is invertible modulo W^L and the coefficients b solve a linear system there."),
})}

var PlaceFrobeniusCongruence = placeFrobeniusCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PlaceFrobeniusCongruence",
	Key:  "prop_56febc7febed1d83",
	Reading: "For a number field E Galois over the rationals and unramified at p, place_frobenius " +
		"is the one element of the Galois group that acts on the integers of E as the p-th power modulo " +
		"the non-units of the valuation ring, and the congruence holds modulo p in the valuation ring.",
	Deps: []registry.EntryLike{
		UnramifiedFrobenius,
		AlgebraicValuationRestriction,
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
		"The non-units of the valuation ring meet the integers of E in a prime "+
			"above p by AlgebraicValuationRestriction, and UnramifiedFrobenius at that "+
			"prime gives the unique element the choice names. A nonzero element of "+
			"that prime has value its order times log p, the ramification index being "+
			"one, hence at least log p, so it is a multiple of p in the valuation ring."),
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

var AlgebraicValuationAutomorphism = algebraicValuationAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationAutomorphism",
	Key:  "prop_16295f89a681da74",
	Reading: "Two valuation rings of the algebraic numbers above p that cut out one prime of a " +
		"number field E are carried one onto the other by an automorphism of the algebraic numbers " +
		"that fixes E pointwise, made a permutation of the complex numbers that moves nothing else.",
	Deps: []registry.EntryLike{
		AlgebraicValuationConjugate,
		AlgebraicValuationRestriction,
		AlgebraicNumbersGaloisHost,
		number_field_places.AlgebraicNumbersCountable,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O₁ O₂:set(complex). ∀E:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O₁)",
			"algebraic_valuation_ring(p, O₂)",
			"nf_host(E)",
			"place_ideal(O₁) ∩ nf_integers(E).carrier = place_ideal(O₂) ∩ nf_integers(E).carrier",
		},
		Conclusion: "∃σ:permutation(complex). " +
			"    σ ∈ field_automorphisms(complex_field_ops, E.carrier, algebraic_numbers) ∧ " +
			"    image(permutation_map(σ), O₁) = O₂",
	},
		"Enumerate the algebraic numbers and let K_n be the normal closure over E of the field "+
			"generated over E by the first n of them: a tower of finite Galois extensions of E whose "+
			"union is the algebraic numbers. Both rings meet E in the localization at the common prime, "+
			"by AlgebraicValuationRestriction, so by AlgebraicValuationConjugate the automorphisms of K_n "+
			"over E carrying O₁ ∩ K_n onto O₂ ∩ K_n form a nonempty finite set, and restriction maps the "+
			"set at n + 1 into the set at n, K_n being normal over E. A sequence of nonempty finite sets "+
			"with such maps has a compatible choice, by König's lemma. The compatible automorphisms glue "+
			"to an automorphism of the algebraic numbers over E carrying O₁ onto O₂, each ring being the "+
			"union of its traces on the K_n; extend it by the identity outside the algebraic numbers."),
})}
