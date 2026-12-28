package valuation_tilt

import (
	"github.com/euc-ai/xugo/library/registry"
)

var AlgebraicValuationRingDef = algebraicValuationRingDefThm{family.Define(registry.DefEntry{
	Name:  "AlgebraicValuationRingDef",
	Key:   "prop_41dea673c648b9d4",
	Deps:  []registry.EntryLike{},
	Const: "algebraic_valuation_ring",
	Type:  "num → set(complex) → bool",
	Equations: []string{
		"∀p:num. ∀O:set(complex). " +
			"    algebraic_valuation_ring(p, O) ⇔ " +
			"    nat_prime(p) ∧ " +
			"    subring(restrict_ring(complex_ring, algebraic_numbers), O) ∧ " +
			"    (∀x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ⇒ x ∈ O ∨ complex_inv(x) ∈ O) ∧ " +
			"    complex_inv(complex_of_real(&p)) ∉ O",
	},
})}

var PlaceIdealDef = placeIdealDefThm{family.Define(registry.DefEntry{
	Name:  "PlaceIdealDef",
	Key:   "prop_780c082bdfe13feb",
	Deps:  []registry.EntryLike{},
	Const: "place_ideal",
	Type:  "set(complex) → set(complex)",
	Equations: []string{
		"∀O:set(complex). place_ideal(O) = {x:complex | x ∈ O ∧ (x = &0 ∨ complex_inv(x) ∉ O)}",
	},
})}

// PlacePrimeDef — the prime of a number field K that a valuation ring O cuts
// out: the non-units of O that are integers of K.
var PlacePrimeDef = placePrimeDefThm{family.Define(registry.DefEntry{
	Name: "PlacePrimeDef",
	Key:  "prop_a313cb1bc05bda0",
	Deps: []registry.EntryLike{
		PlaceIdealDef,
	},
	Const: "place_prime",
	Type:  "set(complex) → field_ops(complex) → set(complex)",
	Equations: []string{
		"∀O:set(complex). ∀K:field_ops(complex). " +
			"    place_prime(O, K) = place_ideal(O) ∩ nf_integers(K).carrier",
	},
})}

var PlaceValueDef = placeValueDefThm{family.Define(registry.DefEntry{
	Name:  "PlaceValueDef",
	Key:   "prop_2a234af7b253f1b3",
	Deps:  []registry.EntryLike{},
	Const: "place_value",
	Type:  "num → set(complex) → complex → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀x:complex. " +
			"    place_value(p, O, x) = " +
			"    sup({(&m - &n) / &b * log(&p) | " +
			"            m:num, " +
			"            n:num, " +
			"            b:num | " +
			"            0 < b ∧ " +
			"            (∃y:complex. " +
			"                y ∈ O ∧ " +
			"                monoid_pow(complex_mul, &1, x, b) * complex_of_real(&p ^ n) = " +
			"                complex_of_real(&p ^ m) * y)})",
	},
})}

var PlacePowerDef = placePowerDefThm{family.Define(registry.DefEntry{
	Name:  "PlacePowerDef",
	Key:   "prop_d77c54539e6ac079",
	Deps:  []registry.EntryLike{},
	Const: "place_power",
	Type:  "num → set(complex) → num → set(complex)",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀L:num. " +
			"    place_power(p, O, L) = {complex_of_real(&p ^ L) * y | y:complex | y ∈ O}",
	},
})}

var PlaceQuotientDef = placeQuotientDefThm{family.Define(registry.DefEntry{
	Name: "PlaceQuotientDef",
	Key:  "prop_b12c342b5eb55400",
	Deps: []registry.EntryLike{
		PlacePowerDef,
	},
	Const: "place_quotient",
	Type:  "num → set(complex) → num → ring_ops(set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀L:num. " +
			"    place_quotient(p, O, L) = " +
			"    ideal_quotient_ring(restrict_ring(complex_ring, O), place_power(p, O, L))",
	},
})}

var PlaceResidueDef = placeResidueDefThm{family.Define(registry.DefEntry{
	Name: "PlaceResidueDef",
	Key:  "prop_d66310058875cf81",
	Deps: []registry.EntryLike{
		PlacePowerDef,
	},
	Const: "place_residue",
	Type:  "num → set(complex) → num → complex → set(complex)",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀L:num. ∀x:complex. " +
			"    place_residue(p, O, L, x) = " +
			"    ideal_quotient_projection(restrict_ring(complex_ring, O), place_power(p, O, L), x)",
	},
})}

var PlaceFrobeniusDef = placeFrobeniusDefThm{family.Define(registry.DefEntry{
	Name: "PlaceFrobeniusDef",
	Key:  "prop_6668d50f7685c7c6",
	Deps: []registry.EntryLike{
		PlaceIdealDef,
	},
	Const: "place_frobenius",
	Type:  "num → set(complex) → field_ops(complex) → permutation(complex)",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀E:field_ops(complex). " +
			"    place_frobenius(p, O, E) = " +
			"    εg:permutation(complex). " +
			"        g ∈ nf_group(E).carrier ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(E).carrier ⇒ " +
			"            permutation_map(g, x) - monoid_pow(complex_mul, &1, x, p) ∈ place_ideal(O))",
	},
})}

var TiltRingDef = tiltRingDefThm{family.Define(registry.DefEntry{
	Name: "TiltRingDef",
	Key:  "prop_a5dc7f14f7058a01",
	Deps: []registry.EntryLike{
		PlaceQuotientDef,
	},
	Const: "tilt_ring",
	Type:  "num → set(complex) → ring_ops(num → set(complex))",
	Equations: []string{
		"∀p:num. ∀O:set(complex). " +
			"    tilt_ring(p, O) = " +
			"    mk_ring(λz:(num → set(complex)). λw:(num → set(complex)). λn:num. " +
			"            place_quotient(p, O, 1).add(z(n), w(n)), " +
			"        λn:num. place_quotient(p, O, 1).zero, " +
			"        λz:(num → set(complex)). λn:num. place_quotient(p, O, 1).neg(z(n)), " +
			"        λz:(num → set(complex)). λw:(num → set(complex)). λn:num. " +
			"            place_quotient(p, O, 1).mul(z(n), w(n)), " +
			"        λn:num. place_quotient(p, O, 1).one, " +
			"        λz:(num → set(complex)). λw:(num → set(complex)). λn:num. " +
			"            place_quotient(p, O, 1).sub(z(n), w(n)), " +
			"        {z:num → set(complex) | " +
			"            (∀n:num. z(n) ∈ place_quotient(p, O, 1).carrier) ∧ " +
			"            (∀n:num. " +
			"                monoid_pow(place_quotient(p, O, 1).mul, " +
			"                    place_quotient(p, O, 1).one, " +
			"                    z(n + 1), " +
			"                    p) = " +
			"                z(n))})",
	},
})}

var TiltValueDef = tiltValueDefThm{family.Define(registry.DefEntry{
	Name: "TiltValueDef",
	Key:  "prop_77f3ed0b14595866",
	Deps: []registry.EntryLike{
		PlaceValueDef,
		PlaceQuotientDef,
		PlaceResidueDef,
	},
	Const: "tilt_value",
	Type:  "num → set(complex) → (num → set(complex)) → real",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀z:(num → set(complex)). " +
			"    tilt_value(p, O, z) = " +
			"    εr:real. ∃n:num. ∃u:complex. " +
			"        u ∈ O ∧ " +
			"        z(n) = place_residue(p, O, 1, u) ∧ " +
			"        z(n) ≠ place_quotient(p, O, 1).zero ∧ " +
			"        r = &p ^ n * place_value(p, O, u)",
	},
})}
