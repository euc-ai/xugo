# galois_primes — the Galois group on the primes of a number field: decomposition, inertia and Frobenius weights

The chapter holds the Galois side of the number fields of `number_field_places`, over the primes of an extension that `relative_primes` splits.

`GaloisPrimeSetting` lays out the setting over a prime P of F, the relative group with the integers of E and the primes above P it acts on, which `GaloisPrimeAction` and `FrobeniusWeight` both read. The Galois action on primes, `GaloisPrimeAction`, reads general commutative algebra from `algebra/ring/decomposition_group`, a finite group of ring automorphisms acting on the maximal ideals over one prime: transitivity from norms and an element separating finitely many maximal ideals, surjectivity onto the residue Galois group from the polynomial of a lift's conjugates, and inertia of order e with a Frobenius lift from counting the reduction's kernel. The decomposition order follows here from orbit–stabilizer and Σ e·f = [E : F].

`FrobeniusWeight` is proved over the rational subfield F of the host: the primes above p are the primes over the one prime Q of F of norm p (`relative_primes.RationalPrimeFibre`), which the Galois group permutes transitively. Each carries one Frobenius element, and moving a prime by h conjugates its Frobenius element by h. The weights of the primes are equal and sum to one (`PrimeWeightSum`), so the Frobenius elements spread the mass evenly over one conjugacy class (`EquivariantFibreMass`).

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
| `AutomorphismOfIntegers` | An automorphism of a number field E fixing a set that holds the rational integers is a ring automorphism of E fixing that set, and it restricts to a ring automorphism of the integers of E |
| `AutomorphismRestrictsToIntegers` | Every automorphism of a number field over a set restricts to a ring automorphism of its integers |

### Frobenius weights

| Member | Statement |
|---|---|
| `PrimeWeightSum` | The normalized weights of the primes above a rational prime p, e·f divided by the degree [K : ℚ], sum to one |
| `EquivariantFibreMass` | When a group G acts transitively on a finite set X, w is a weight on X of total mass one kept by the action, and F : X → G moves with the action as conjugation does, the fibre of F over g has mass one over the size of the conjugacy class of g when F(P) lies in that class, and none otherwise |
