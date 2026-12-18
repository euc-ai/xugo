# characteristic_zero — the integer image in characteristic zero

The native integers map into a commutative ring by repeated addition of one. In characteristic zero the map is injective, and restriction to native integer scalars along it preserves submodules, spans, bases and finite generation ([int_lattice](../../module/int_lattice/README.md) states that). The rationals' image in a field of characteristic zero is `algebra/field/rational_image`.

The ring predicate `characteristic_zero` is defined by `ring.CharacteristicZeroDef`: no positive natural multiple of one vanishes.

## The definitions

| Member | Statement |
|---|---|
| `IntegerMapDef` | `integer_map`: ring_ops(A) → int → A |
| `IntegerImageDef` | `integer_image`: ring_ops(A) → set(A) |
| `IntegerValueDef` | `integer_value`: ring_ops(A) → A → int |

## The integer map and the integer image

| Member | Statement |
|---|---|
| `IntegerMapOfNum`, `IntegerMapNegOfNum` | Nonnegative and negative integers map to the corresponding signed additive powers of one. |
| `IntegerMapInCarrier` | Every integer maps into the ring's carrier. |
| `IntegerMapHom` | The integer map preserves the ring operations and is the unique additive map taking one to one. |
| `IntegerImageCommRing` | The integer image is a commutative subring. |
| `IntegerMapIntoImage` | The integer map is a ring homomorphism from the integer ring into the integer image. |
| `IntegerMapHomomorphism` | The integer map is a ring homomorphism from the integers into any commutative ring. |
| `IntegerMapNatural` | A ring homomorphism carries the integer map of its source to the integer map of its target. |
| `IntegerMapRestriction` | Restricting a ring to a subset keeps the image of each integer. |
| `IntegerImageRestriction` | Restricting a ring to a subset keeps its integer image. |
| `IntegerMapSum` | The integer map carries an integer sum over a finite set to the ring's sum of the images. |
| `IntegerMapPow` | The integers' map into a ring takes a ^ n to the n-th power of the image of a. |
| `IntegerValueRightInverse` | On the integer image, the integer map undoes `integer_value`. |
| `IntegerMapPositiveNonzero` | In characteristic zero, a positive natural number maps to a nonzero element. |
| `IntegerMapInjective` | In characteristic zero, distinct integers have distinct images. |
| `IntegerValueLeftInverse` | In characteristic zero, `integer_value` undoes the integer map. |
| `IntegerReduction` | In characteristic zero, the integers of R map homomorphically into any commutative ring S: each is read as the integer it is the image of, and that integer is mapped into S. |
| `IntegerRingCharacteristicZero` | The integer ring has characteristic zero: n copies of one add up to n, which is not zero for a positive n. |
| `IntegerRingRegularModule` | The integer ring is a module over itself. |

That every native integer lies in the carrier of the integer ring is stated beside the definition of `int_ring`, as `int_ring.IntegerRingCarrierUniversal`, and that every additive subgroup of the integers has a unique nonnegative generator is the division algorithm's first consequence, `int_div_rem.IntegerSubgroupPrincipal`. `IntegerRingCharacteristicZero` is stated here because it reads the embedding of the naturals, `int_embed`, which stands above `int_ring`, and `IntegerRingRegularModule` because it reads the module chapter, which `int_ring` does not import. The principal ideal domain instance is `int_lattice.IntegerRingPrincipalIdealDomain`.

## Integer scalars and separability

The integer scalar consequences are stated in `int_lattice`:
`IntegerScalarRestriction` preserves submodules, spans, bases and finite
generation along the integer map; `IntegerRationalImagesStructure` identifies
the integer image as a principal ideal domain with the rational image as its
fraction field; and `IntegerRationalImageModules` gives the ambient field its
modules over both images.

`separable_polynomial.CharZeroIrreducibleSeparable` states that irreducible
polynomials over characteristic-zero subfields are separable.
