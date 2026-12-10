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
| `CohomologyTowerIdentity` | an endomorphism of a tower of short exact sequences 0 → Z(k) → G(k) → Z(k + 1) → 0 with 0 → F → G(0) → Z(1) → 0 at its foot, whose middles have no cohomology in positive degrees, and which is the identity on the classes of degree zero of F and of every Z(k), is the identity on the classes of F in every degree |
| `CoconnectingTowerDef` | `coconnecting_tower(F, Z, G, i, p, ι, m, r)`: the m + 1 connecting maps down a tower 0 → Z(k) → G(k) → Z(k + 1) → 0 (k ≥ 1) with foot 0 → F → G(0) → Z(1) → 0, from $H^r(Z(m+1))$ to $H^{r+m+1}(F)$ |
| `CoconnectingTowerPositiveIsomorphism` | when the middles have no cohomology in positive degrees, the tower out of a positive degree r is an isomorphism from $H^r(Z(n+1))$ onto $H^{n+r+1}(F)$ |
| `CoconnectingTowerIsomorphism` | when the middles have no cohomology in positive degrees, the tower from $H^0(Z(n+1))$ to $H^{n+1}(F)$ is a homomorphism onto whose kernel is the image of $H^0(G(n))$ under the projection |
| `CoconnectingTowerNaturality` | a map of two such towers commutes with the connecting maps down them, with no hypothesis on the middles — card |
| `CoconnectingZero` | the connecting map keeps the zero class |
| `CoconnectingInjective`, `CoconnectingOnto` | the connecting map out of degree n is one-to-one when the middle complex has no cohomology in degree n, and onto when it has none in degree n + 1 |
| `CoconnectingIsomorphism` | with neither, the connecting map is an isomorphism of the cohomology modules |
| `CoconnectingVanishing` | the quotient complex has no cohomology in degree n when the middle has none there and the subcomplex none in degree n + 1 |
| `SubcomplexVanishing` | the subcomplex has no cohomology in degree n + 1 when the quotient has none in degree n and the middle none in degree n + 1 |
| `CohomologyProjectionOnto` | the projection is onto the classes of degree n when the subcomplex has no cohomology in degree n + 1 |
| `CohomologyOneCokernel` | for a short exact sequence whose middle complex has no first cohomology, the first cohomology of the subcomplex is the cokernel of the projection on the degree-zero cocycles, through the connecting map |
| `FirstCohomologyOfAcyclicMiddle` | with the middle complex acyclic in degree one, and modules V, W identified with the degree-zero cohomology of the middle and quotient complexes so that f : V → W is the projection, the first cohomology of the subcomplex is the cokernel of f |
| `FirstCohomologyComparison` | two such sequences sharing V, W and f have isomorphic first cohomology of their subcomplexes |
| `CoconnectingComparison` | two short exact sequences whose middle complexes have no cohomology in degrees m and m + 1 carry an isomorphism of their quotients' cohomology in degree m to one of their subcomplexes' in degree m + 1 |
| `PositiveCohomologyComparisonInduction` | along two sequences of short exact sequences with acyclic middles, agreement in degree one at every step gives agreement in every positive degree |
| `CoconnectingCokernel` | when the middle complex has no cohomology in degree n + 1, the connecting map identifies $H^{n+1}(Q')$ with the cokernel of the projection $H^n(Q) \to H^n(Q'')$ |
