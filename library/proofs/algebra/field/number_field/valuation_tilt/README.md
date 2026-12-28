# valuation_tilt — a valuation ring of the algebraic numbers above a prime, its unramified number fields and its tilt

The chapter fixes one place of the algebraic numbers above a rational prime p and builds the characteristic p ring attached to it. The place is given by its valuation ring O: a subring of the algebraic numbers inside the complex numbers (`algebraic_numbers`, defined in `number_field_places`) that contains every nonzero algebraic number or its inverse and in which p is not a unit (`algebraic_valuation_ring`). It is the valuation ring of one place, not the ring of all algebraic integers, which is the intersection of these rings over all places.

The first group of members relates O to the number fields inside the complex numbers. Every finite set of algebraic numbers lies in a number field Galois over the rationals (`AlgebraicNumbersGaloisHost`), and the algebraic numbers form an algebraically closed field (`AlgebraicNumbersAlgebraicallyClosed`). A prime of a number field above p extends to such a ring (`AlgebraicValuationExists`), a compatible choice of one prime in every number field is the same thing as one ring (`AlgebraicValuationFromPrimes`), and O meets each number field K in the localization at the prime `place_prime(O, K)` it cuts out, the non-units of O that are integers of K (`AlgebraicValuationRestriction`); on K its value `place_value`, normalized by value log p at p, is the order at that prime divided by the ramification index times log p (`PlaceValueOrder`). `AlgebraicValuationLaws` and `AlgebraicValuationGroup` are the valuation and its value group, the rational multiples of log p. `AlgebraicValuationPowers` describes the ideals of multiples of p^L (`place_power`), the residue rings `place_quotient` and the residue maps `place_residue` on which every finite computation of the later chapters takes place. `AlgebraicValuationResidueField` is the residue field, `AlgebraicValuationRoots` the compatible p-power roots, and `AlgebraicValuationConjugate` with `AlgebraicValuationGaloisConjugate` says that two such rings differ, on any number field, by a Galois conjugation that matches their values. Two rings that cut out one prime of a number field E are carried one onto the other by an automorphism of the algebraic numbers fixing E (`AlgebraicValuationAutomorphism`), chosen level by level along an increasing tower of Galois number fields that holds every algebraic number (`AlgebraicNumbersGaloisTower`) and glued along it (`field_automorphism.TowerUnionAutomorphism`).

The second group concerns a number field E unramified at p. `UnramifiedPowerQuotient` and `UnramifiedPlaceQuotient` identify the quotients of its integers by the powers of p and of the primes above p, and embed them in the residue rings of O. `UnramifiedResidueLift` lifts automorphisms of a residue field uniquely to the Galois group. Of the elements acting as the p-th power modulo a prime above p (`galois_primes.UnramifiedFrobenius`), `place_frobenius` names the one at the prime under O, where the congruence holds modulo p (`PlaceFrobeniusCongruence`); so an element of the Galois group that acts as the p-th power modulo the prime O cuts out of E is the one `place_frobenius` names (`PlaceFrobeniusAtPrime`).

The third group is the tilt `tilt_ring`: the sequences of residues modulo p of O in which each term is the p-th power of the next, with coordinatewise operations. It is a perfect ring of characteristic p whose inverse p-th power drops the first coordinate (`TiltRingPerfect`), every residue occurs at every coordinate (`TiltCoordinateOnto`), and p^n times the value of a lift of a nonzero n-th coordinate does not depend on n or on the lift (`TiltValueStable`). That number is `tilt_value`. It is a valuation with value group the nonnegative rational multiples of log p (`TiltValuation`, `TiltValueGroup`), so the tilt is a domain (`TiltIntegralDomain`), divisibility is comparison of values (`TiltDivides`), and a coordinate vanishes exactly above the matching value (`TiltCoordinateZero`).

## Definitions

| Member | Statement |
|---|---|
| `AlgebraicValuationRingDef` | `algebraic_valuation_ring`: num → set(complex) → bool |
| `PlaceIdealDef` | `place_ideal`: set(complex) → set(complex) |
| `PlacePrimeDef` | `place_prime`: set(complex) → field_ops(complex) → set(complex) |
| `PlaceValueDef` | `place_value`: num → set(complex) → complex → real |
| `PlacePowerDef` | `place_power`: num → set(complex) → num → set(complex) |
| `PlaceQuotientDef` | `place_quotient`: num → set(complex) → num → ring_ops(set(complex)) |
| `PlaceResidueDef` | `place_residue`: num → set(complex) → num → complex → set(complex) |
| `PlaceFrobeniusDef` | `place_frobenius`: num → set(complex) → field_ops(complex) → permutation(complex) |
| `TiltRingDef` | `tilt_ring`: num → set(complex) → ring_ops(num → set(complex)) |
| `TiltValueDef` | `tilt_value`: num → set(complex) → (num → set(complex)) → real |

## Members

### Algebraic numbers ([algebraic_numbers.go](algebraic_numbers.go))

| Member | Statement |
|---|---|
| `AlgebraicNumbersGaloisHost` | Every number field inside the complex numbers consists of algebraic numbers, and every finite set of algebraic numbers lies in one such field that is Galois over the rationals. |
| `AlgebraicNumbersGaloisTower` | Over a number field E inside ℂ there is an increasing tower of number fields, each Galois over the rationals and containing E, whose union holds every algebraic number. |
| `AlgebraicNumbersAlgebraicallyClosed` | The algebraic numbers form an algebraically closed field under the operations of ℂ. |
| `AlgebraicValuationPthRoot` | Every element of a valuation ring of the algebraic numbers above p is the p-th power of an element of the ring. |
| `AlgebraicValuationRoots` | Every element of a valuation ring of the algebraic numbers has a compatible sequence of p-power roots in the ring: r(0) is the element and each term is the p-th power of the next. |
| `AlgebraicNumbersField` | The algebraic numbers form a field under the operations of ℂ, whose ring is the ring of ℂ restricted to them. |
| `AlgebraicNumbersRing` | The algebraic numbers form a commutative ring under the operations of ℂ. |

### Valuation rings and number fields ([valuation_rings.go](valuation_rings.go))

| Member | Statement |
|---|---|
| `AlgebraicValuationIntegrallyClosed` | A valuation ring of the algebraic numbers lies in the algebraic numbers and is integrally closed in them. |
| `AlgebraicValuationIntegers` | A valuation ring of the algebraic numbers, a subring holding every nonzero algebraic number or its inverse, contains the integers of every number field inside ℂ. |
| `PlaceIdealPrime` | A valuation ring of the algebraic numbers is a commutative ring under the operations of ℂ, and its non-units `place_ideal(O)` form a prime ideal of it. |
| `AlgebraicValuationRestriction` | A valuation ring O of the algebraic numbers above p cuts out on a number field K the prime `place_prime(O, K)`, which lies above p; O meets K in the localization of its integers at that prime, and on K its value is minus the normalized logarithmic absolute value there. |
| `PlaceValueOrder` | On a number field K the value of a valuation ring O above p at a nonzero x is the order of x at `place_prime(O, K)` divided by the ramification index, times log p. |
| `AlgebraicValuationLaws` | The value of a valuation ring above p is a valuation on the nonzero algebraic numbers with value log p at p. The ring is the set of elements of nonnegative value and its non-units have positive value. |
| `AlgebraicValuationConjugate` | Two valuation rings above p that agree on a number field F are carried one to the other, inside any finite Galois extension K of F, by an automorphism of K over F, which also carries the value of the first to the value of the second. |
| `AlgebraicValuationFromPrimes` | A choice of one prime above p in every number field inside the complex numbers, given as the traces Q ∩ K of one set Q, comes from exactly one valuation ring of the algebraic numbers. |
| `AlgebraicValuationExists` | Every prime of a number field above p is cut out by a valuation ring of the algebraic numbers: the non-units of the valuation ring that are integers of the field are exactly the prime. |

### The value group and the powers of p ([value_group.go](value_group.go))

| Member | Statement |
|---|---|
| `PlaceValuePower` | The value of the n-th power of a nonzero algebraic number at a valuation ring above p is n times the value of the number. |
| `AlgebraicValuationGroup` | The values of the nonzero algebraic numbers at a valuation ring above p are exactly the rational multiples of log p. |
| `AlgebraicValuationPrimePower` | The power p^L lies in a valuation ring of the algebraic numbers above p, is not zero, and has value L log p. |
| `AlgebraicValuationPowers` | The multiples of p^L in a valuation ring above p are zero and the elements of value at least L log p. They form an ideal, the quotient by it is a commutative ring, and the residue map onto the quotient is a surjective ring homomorphism that vanishes exactly on that ideal. |

### The residue field ([residue_field.go](residue_field.go))

| Member | Statement |
|---|---|
| `AlgebraicValuationResidueField` | The non-units of a valuation ring of the algebraic numbers above p form a maximal ideal, and the residue field is an algebraically closed field of characteristic p every finite subset of which lies in a finite subfield. |

### Conjugation by an automorphism of the algebraic numbers ([valuation_automorphism.go](valuation_automorphism.go))

| Member | Statement |
|---|---|
| `AlgebraicValuationAutomorphism` | Two valuation rings of the algebraic numbers above p that cut out one prime of a number field E are carried one onto the other by an automorphism of the algebraic numbers that fixes E pointwise, made a permutation of the complex numbers that moves nothing else. |

### Unramified number fields ([unramified.go](unramified.go))

| Member | Statement |
|---|---|
| `UnramifiedResidueLift` | At a prime W above an unramified p in a number field Galois over the rationals, every automorphism of the residue ring at W is induced by exactly one element of the Galois group, and that element fixes W. |
| `UnramifiedPowerQuotient` | At a prime p unramified in a number field the multiples of p^L are the integers lying in the L-th power of every prime above p, residues modulo those powers can be prescribed independently, and an integer lies in the L-th power of a prime above p exactly when a multiple of it by an integer outside the prime is divisible by p^L. |
| `PlaceFrobeniusAtPrime` | Let E be a number field Galois over the rationals and unramified at p, and O a valuation ring of the algebraic numbers above p. An element of the Galois group of E that acts on the integers of E as the p-th power modulo the integers of E that are non-units of O, the prime O cuts out of E, is the element `place_frobenius` names at O. |

### Cards ([cards.go](cards.go))

| Member | Statement |
|---|---|
| `AlgebraicValuationGaloisConjugate` | Any two valuation rings of the algebraic numbers above p are carried one to the other, inside any number field Galois over the rationals, by an element of its Galois group, values included. — card |
| `UnramifiedPlaceQuotient` | For a number field unramified at p, an integer of the field is a multiple of p^L in a valuation ring above p exactly when it lies in the L-th power of the prime under that ring. So the quotients of the integers by the powers of that prime embed in the quotients of the valuation ring by the powers of p. — card |
| `PlaceFrobeniusCongruence` | For a number field E Galois over the rationals and unramified at p, place_frobenius is the one element of the Galois group that acts on the integers of E as the p-th power modulo the non-units of the valuation ring, and the congruence holds modulo p in the valuation ring. — card |
| `TiltRingPerfect` | The tilt of a valuation ring above p, the sequences of residues modulo p each of which is the p-th power of the next under coordinatewise operations, is a perfect ring of characteristic p. The inverse of its p-th power map drops the first coordinate. — card |
| `TiltCoordinateOnto` | Every residue modulo p of the valuation ring is the n-th coordinate of an element of the tilt, for every n. — card |
| `TiltValueStable` | Once a coordinate of an element of the tilt is nonzero, every later coordinate is nonzero, every lift u of the n-th coordinate has value below log p, and p^n times that value is the same for every such n and lift: it is the value of the element. — card |
| `TiltValuation` | The value on the tilt is a valuation: on nonzero elements it is nonnegative, additive on products, which are nonzero, and at least the minimum on a nonzero sum. It vanishes exactly on the units. — card |
| `TiltIntegralDomain` | The tilt of a valuation ring of the algebraic numbers above p is an integral domain. — card |
| `TiltValueGroup` | The values of the nonzero elements of the tilt are exactly the nonnegative rational multiples of log p. — card |
| `TiltDivides` | In the tilt a nonzero element z divides w exactly when w is zero or the value of z is at most the value of w. A unit divides everything and zero is divisible by everything. — card |
| `TiltCoordinateZero` | The n-th coordinate of an element of the tilt vanishes exactly when the element is zero or its value is at least p^n log p. At n = 0 these are the multiples of an element of value log p. — card |
