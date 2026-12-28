# galois_primes — the Galois group on the primes of a number field: decomposition, inertia and Frobenius weights

The chapter holds the Galois side of the number fields of `number_field_places`, over the primes of an extension that `relative_primes` splits.

`GaloisPrimeSetting` lays out the setting over a prime P of F, the relative group with the integers of E and the primes above P it acts on, which `GaloisPrimeAction`, `UnramifiedReductionInjective`, `UnramifiedCongruentEqual`, `UnramifiedFrobenius`, `UnramifiedEmbeddingComponents` and `FrobeniusWeight` read. The Galois action on primes, `GaloisPrimeAction`, reads general commutative algebra from `algebra/ring/decomposition_group`, a finite group of ring automorphisms acting on the maximal ideals over one prime: transitivity from norms and an element separating finitely many maximal ideals, surjectivity onto the residue Galois group from the polynomial of a lift's conjugates, and inertia of order e with a Frobenius lift from counting the reduction's kernel. The decomposition order follows here from orbit–stabilizer and Σ e·f = [E : F]. An automorphism of E over F that carries one prime above P onto another carries orders, the localization and the logarithmic absolute value at the first to those at the second (`ConjugatePlace`).

At a prime W above a rational prime p unramified in a number field Galois over the rationals, exactly one element of the Galois group acts as the p-th power modulo W on the integers (`UnramifiedFrobenius`): the residue field has p^f elements, the element is the arithmetic Frobenius of `GaloisPrimeAction`, its powers below f are the stabilizer of W, and moving W by h conjugates it by h. The integers of E, with coefficients extended to the residues modulo W^L, map onto the families of those residues indexed by the Galois group (`UnramifiedEmbeddingComponents`), by interpolation over the elements of the group, which reduction modulo W separates.

`FrobeniusWeight` is proved over the rational subfield F of the host: the primes above p are the primes over the one prime Q of F of norm p (`relative_primes.RationalPrimeFibre`), which the Galois group permutes transitively. Each carries one Frobenius element, and moving a prime by h conjugates its Frobenius element by h (`ConjugateCongruence`). The weights of the primes are equal and sum to one (`PrimeWeightSum`), so the Frobenius elements spread the mass evenly over one conjugacy class (`EquivariantFibreMass`).

## Members

| Member | Statement |
|---|---|
| `DecompositionSubgroup` | The decomposition group of W is a subgroup of the relative group and a group under composition of permutations. |
| `ConjugatePrimeIndexAndDegree` | Two primes above P that an automorphism of E over F carries one onto the other have the same ramification index and residue degree. |
| `GaloisPrimeAction` | In a finite Galois extension the primes above P form one orbit of the Galois group. The decomposition group has order ef and maps onto the residue Galois group, with inertia kernel of order e. An arithmetic Frobenius exists, unique when e = 1. |
| `FrobeniusWeight` | At an unramified prime the local weight assigned to g is the indicator of its Frobenius conjugacy class divided by the class size. |

### The Galois action on primes

| Member | Statement |
|---|---|
| `RelativeGaloisGroup` | The relative group of a finite Galois extension E of F is its Galois group over F, a finite group of [E : F] permutations of ℂ composed as maps, whose fixed field is F |
| `GaloisPrimeSetting` | Over a prime P of F in a finite Galois extension E of F, the relative group acts by ring automorphisms fixing F on the integers of E, an integral domain computing as ℂ whose norms are integers of F, and on the finitely many primes above P, maximal ideals contracting to P |
| `UnramifiedReductionInjective` | At a prime above P of relative ramification index one, two elements of the Galois group of E over F that induce the same map from the integers of E to the residue ring at that prime are equal |
| `UnramifiedCongruentEqual` | At a prime above a rational prime unramified in a number field Galois over the rationals, two elements of the Galois group that agree modulo that prime on every integer are equal |
| `AutomorphismOfIntegers` | An automorphism of a number field E fixing a set that holds the rational integers is a ring automorphism of E fixing that set, and it restricts to a ring automorphism of the integers of E |
| `AutomorphismRestrictsToIntegers` | Every automorphism of a number field over a set restricts to a ring automorphism of its integers |

### The Frobenius element

| Member | Statement |
|---|---|
| `UnramifiedFrobenius` | At a prime W above an unramified p in a number field Galois over the rationals there is exactly one element g of the Galois group with g(x) ≡ x^p modulo W on the integers. It generates the stabilizer of W, a cyclic group whose order is the residue degree, and the element attached to the prime h(W) is the conjugate h g h⁻¹. |

### Residues indexed by the Galois group

| Member | Statement |
|---|---|
| `UnramifiedEmbeddingComponents` | At a prime W above an unramified p in a number field E Galois over the rationals, every family of residues modulo W^L indexed by the Galois group is realized as g ↦ Σ g(t(i)) b(i) for finitely many integers t(i), b(i). So the map sending t ⊗ b to the family g ↦ g(t)·b, from the integers of E with coefficients extended to the residues modulo W^L to the families of those residues indexed by the group, is onto. |

### Conjugate primes

| Member | Statement |
|---|---|
| `ConjugateOrder` | A ring automorphism of a number field E and of its integers that carries a prime W onto a prime V carries a nonzero element of E to a nonzero element whose order at V is the order of the first at W |
| `ConjugatePlace` | An automorphism of E over F that carries a prime W above P onto the prime V carries the localization at W onto the localization at V, and the order and logarithmic absolute value at W of a nonzero element to those at V of its image |

### Frobenius weights

| Member | Statement |
|---|---|
| `ConjugateCongruence` | A permutation k that is, with its inverse, a ring homomorphism of a commutative ring carries a congruence h(y) ≡ yⁿ modulo W on the ring to the same congruence for k h k⁻¹ modulo k(W) |
| `PrimeWeightSum` | The normalized weights of the primes above a rational prime p, e·f divided by the degree [K : ℚ], sum to one |
| `EquivariantFibreMass` | When a group G acts transitively on a finite set X, w is a weight on X of total mass one kept by the action, and F : X → G moves with the action as conjugation does, the fibre of F over g has mass one over the size of the conjugacy class of g when F(P) lies in that class, and none otherwise |
