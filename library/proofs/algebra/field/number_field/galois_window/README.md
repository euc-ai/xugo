# galois_window — a Galois number field with i adjoined: restriction of automorphisms, Frobenius weights of each element and the supply of split primes

The chapter holds the arithmetic of a Galois number field L inside ℂ and of the field E it generates with i, written `restrict_field(complex_field_ops, field_adjoin(complex_field_ops, L.carrier, {complex_i}))`. A number field over any carrier reaches this setting through `number_field_places.FieldHost`, which places it inside such an L. The members are stated for the fields they hold of: a tower of Galois hosts, or one Galois host.

The first group is the tower. E is a Galois host with no real embedding, of degree 1 or 2 over L, ramified at no odd prime unramified in L (`AdjoinImaginaryUnitGalois`). For any Galois hosts L inside E, restriction is a homomorphism of the group of E onto the group of L with fibres of [E : L] elements (`GaloisTowerRestriction`), and at a prime unramified in E the Frobenius weight of an element of the group of L is the sum of the weights over its fibre (`GaloisTowerFrobeniusWeights`). The embeddings of a subfield K of L are the restrictions of the automorphisms of L, and the fibre over the inclusion is the group of L over K (`GaloisSubfieldEmbeddings`).

The second group counts primes in one Galois host K. For each element g of its group the Frobenius weights of g, summed with the weight log p over the primes up to x, give x/[K:ℚ] + o(x) (`FrobeniusWeightAsymptotics`): the prime Tauberian theorem applied to the Frobenius series of `frobenius_primes`, whose coefficient differs from the weight by the factor 1 − 1/p. Summation by parts turns this into the count of a band (A, B] with the weight log(p)/p, uniformly in the length of the band (`FrobeniusWeightBands`), and at the identity it leaves at least X/(2·[K:ℚ]·log 2X) completely split primes in every range (X, 2X] past some point (`SplitPrimeSupply`).

The last member finds, beyond any bound, two completely split primes close to each other with only principal primes above them (`PrincipalSplitPrimePair`), by averaging the degree-one prime series of `hecke_analysis` over the characters of the ideal classes.

## Members

| Member | Statement |
|---|---|
| `AdjoinImaginaryUnitGalois` | A Galois number field L inside ℂ with i adjoined is a Galois number field E with no real embedding. Its degree over L is 1 when i lies in L and 2 otherwise, and an odd prime unramified in L is unramified in E. — card |
| `GaloisTowerRestriction` | For Galois number fields L inside E, restricting an automorphism of E to L is a homomorphism of the Galois group of E onto that of L. Each of its fibres has [E : L] elements, and its kernel is the group of E over L. — card |
| `GaloisTowerFrobeniusWeights` | For Galois number fields L inside E and a prime p unramified in E, p is unramified in L, and the Frobenius weight of an element h of the group of L is the sum of the Frobenius weights of the automorphisms of E that restrict to h. — card |
| `GaloisSubfieldEmbeddings` | For a number field K inside a Galois number field L, the embeddings of K into ℂ are the restrictions to K of the automorphisms of L, each the restriction of [L : K] of them. The automorphisms that restrict to the inclusion are the group of L over K. — card |
| `FrobeniusWeightAsymptotics` | For an element g of the group of a Galois number field K, the sum over the primes p ≤ x of the Frobenius weight of g at p times log p is x/[K:ℚ] + o(x). — card |
| `FrobeniusWeightBands` | For an element g of the group of a Galois number field K and every δ > 0, past some point the sum over the primes p of a band (A, B] of the Frobenius weight of g times log(p)/p differs from log(B/A)/[K:ℚ] by at most δ·(2 + log(B/A)). The bound is uniform in the band's length. — card |
| `SplitPrimeSupply` | For all large X the number of primes in (X, 2X] that split completely in a Galois number field K is at least X/(2·[K:ℚ]·log(2X)). — card |
| `PrincipalSplitPrimePair` | Beyond any bound a Galois number field E has two completely split rational primes p < q, with every prime of E above either of them principal, whose ratio satisfies [E:ℚ]·log(q/p) ≤ 1/10. — card |
