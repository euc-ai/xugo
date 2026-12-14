# cohomology_long_exact — the long exact cohomology sequence, its connecting map, and comparisons of cohomology theories

A short exact sequence of the cochain complexes of
[cochain_complex](../cochain_complex/README.md) has a connecting map,
which raises degree by one. Chain and cochain proofs share the quotient
relation theorem and express their lift and pull-back constructions in
the corresponding cycle laws.

## The long exact sequence

| member | statement |
|---|---|
| `ShortExactCochainComplexes` | `short_exact_cochain_complexes(R, Q', Q, Q'', i, p)` — a structure with no subject, its laws under the letter, `∀S:short_exact_cochain_complexes(A, B, C, D)` |
| `ShortExactCochainSubComplex`, `ShortExactCochainMiddleComplex`, `ShortExactCochainQuotientComplex` | the three cochain complexes of a short exact sequence |
| `ShortExactCochainInclusionMap`, `ShortExactCochainProjectionMap`, `ShortExactCochainDegreewise` | its two cochain maps and degreewise short exactness |
| `CocycleLiftPullback` | every quotient cocycle at `n` has a lift whose coboundary pulls back to a cocycle at `n+1` |
| `CoconnectingHomDef` | the connecting map $H^n(Q'') \to H^{n+1}(Q')$ |
| `CoconnectingHomCoset` | the connecting map sends the class of a cocycle to the class of any pull-back of any lift |
| `CoconnectingHom` | the connecting map is a homomorphism $H^n(Q'') \to H^{n+1}(Q')$ |
| `CoLongExactStart` | the sequence starts one-to-one: `i*` on `H^0(Q')` |
| `CoLongExactMiddle` | exactness at `H^n(Q)`: `image(i*) = kernel(p*)` |
| `CoLongExactQuotient` | exactness at `H^n(Q'')`: `image(p*) = kernel(δ)` |
| `CoLongExactSub` | exactness at $H^{n+1}(Q')$: `image(δ) = kernel(i*)` |
| `CoconnectingNaturality` | a map of short exact sequences of cochain complexes commutes with the connecting maps |
| `DimensionShiftMultiple` | dimension shifting for a multiple: across a map of short exact sequences with a middle term acyclic in degree n + 1, a bound k·z lifting in degree n gives k·c a coboundary in degree n + 1 for a cocycle c of the subcomplex whose image is a coboundary |
| `CoconnectingRepresentative` | a quotient cocycle lifts to a cochain whose coboundary pulls back to a cocycle lying in the connecting class |
| `ConnectingValueOnCohomologyClass` | A connecting map evaluated through a cocycle map that sends boundaries into the preceding image depends only on the cohomology class. |
| `CohomologyTowerIdentity` | With acyclic middles, a tower endomorphism fixing the degree-zero classes of F and of Z(k) for k ≥ 1 fixes every cohomology class of F. |
| `CoconnectingTowerDef` | `coconnecting_tower(F, Z, G, i, p, ι, m, r)`: the m + 1 connecting maps down a tower 0 → Z(k) → G(k) → Z(k + 1) → 0 (k ≥ 1) with foot 0 → F → G(0) → Z(1) → 0, from $H^r(Z(m+1))$ to $H^{r+m+1}(F)$ |
| `CochainTowerMapDef` | A morphism of towers consists of cochain maps on F, on G(k) for k ≥ 0 and on Z(k) for k ≥ 1, commuting on terms with the foot inclusion ι, the projections p(k) and the inclusions i(k) for k ≥ 1. The projection at the foot is p(0). |
| `CoconnectingTowerPositiveIsomorphism` | when the middles have no cohomology in positive degrees, the tower out of a positive degree r is an isomorphism from $H^r(Z(n+1))$ onto $H^{n+r+1}(F)$ |
| `CoconnectingTowerIsomorphism` | when the middles have no cohomology in positive degrees, the tower from $H^0(Z(n+1))$ to $H^{n+1}(F)$ is a homomorphism onto whose kernel is the image of $H^0(G(n))$ under the projection |
| `CoconnectingTowerNaturality` | a map of two such towers commutes with the connecting maps down them for arbitrary middle cohomology |
| `CoconnectingZero` | the connecting map keeps the zero class |
| `NextMapVanishes` | each map of the long exact sequence (the projection, the connecting map, the inclusion one degree up) sends every class to the zero class when the map before it is onto, or when its target complex is exact (`cochain_exact_at`) in that degree |
| `CoconnectingInjective`, `CoconnectingOnto` | the connecting map out of degree n is one-to-one when the middle complex has no cohomology in degree n, and onto when it has none in degree n + 1 |
| `CoconnectingIsomorphism` | with neither, the connecting map is an isomorphism of the cohomology modules |
| `CoconnectingVanishing` | the quotient complex has no cohomology in degree n when the middle has none there and the subcomplex none in degree n + 1 |
| `SubcomplexVanishing` | the subcomplex has no cohomology in degree n + 1 when the quotient has none in degree n and the middle none in degree n + 1 |
| `CohomologyProjectionOnto` | the projection is onto the classes of degree n when the subcomplex has no cohomology in degree n + 1 |
| `SubcomplexAcyclic` | the subcomplex has no cohomology in degree n when the projection is an isomorphism on cohomology in degrees n and n − 1 |
| `ProjectionIsomorphism` | the projection is an isomorphism on cohomology in degree k when the subcomplex has no cohomology in degrees k and k + 1 |
| `CohomologyOneCokernel` | for a short exact sequence whose middle complex has no first cohomology, the first cohomology of the subcomplex is the cokernel of the projection on the degree-zero cocycles, through the connecting map |
| `FirstCohomologyOfAcyclicMiddle` | with the middle complex acyclic in degree one, and modules V, W identified with the degree-zero cohomology of the middle and quotient complexes so that f : V → W is the projection, the first cohomology of the subcomplex is the cokernel of f |
| `FirstCohomologyComparison` | two such sequences sharing V, W and f have isomorphic first cohomology of their subcomplexes |
| `CoconnectingComparison` | two short exact sequences whose middle complexes have no cohomology in degrees m and m + 1 carry an isomorphism of their quotients' cohomology in degree m to one of their subcomplexes' in degree m + 1 |
| `PositiveCohomologyComparisonInduction` | along two sequences of short exact sequences with acyclic middles, agreement in degree one at every step gives agreement in every positive degree |
| `CoconnectingCokernel` | when the middle complex has no cohomology in degree n + 1, the connecting map identifies $H^{n+1}(Q')$ with the cokernel of the projection $H^n(Q) \to H^n(Q'')$ |

## Short exact sequences from a subcomplex or a surjection

| member | statement |
|---|---|
| `SubcomplexCochainComplex` | a subcomplex N of Q, as `subcomplex(Q, N)` with the operations and coboundary of Q, is a cochain complex included by a cochain map |
| `KernelShortExact` | the kernels of a cochain map onto in each degree give a short exact sequence 0 → ker p → Q → Q″ → 0 |
| `SubcomplexShortExact` | a subcomplex and the quotient by it give a short exact sequence 0 → N → Q → Q/N → 0 |
