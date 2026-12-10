# free_complex_duality — based chain complexes, their duals with coefficients in a module, the long exact sequence of a split zigzag, and the universal coefficient theorem over a field

A based chain complex `based_chain_complex(R, P, S, e, r)` is a chain
complex P with a chosen basis in every degree: the expansion `e(n)` from
the free module on the generators `S(n)` and the coordinates `r(n)` back
are linear and inverse on the carriers. Nothing asks them to commute with
the boundaries; the boundary read in coordinates is
`r(n) ∘ P.d(n + 1) ∘ e(n + 1)`. A free complex is based by the identity,
and the total complex of a double complex and the cone of a chain map
take bases from their pieces, so the totals and cones built elsewhere
enter without being rewritten as another kind of complex.

The dual with coefficients in a module N, `free_dual_complex(R, N, P, S,
e, r)`, holds in degree n the N-valued functions on `S(n)`, zero off it,
and transposes the boundary read in coordinates. The chapter's texts write
a map φ read in coordinates, `a ↦ ρ(φ(ε(a)))`, as
`«in coordinates»(ε, φ, ρ)`, and the boundary out of degree n + 1 so read
as `«boundary in coordinates»(P, e, r, n)`. The transpose is
`hom_precompose` of [`free_module`](../free_module/README.md): a function
u on the target generators goes to `s ↦ Σ_t Φ(δ_s)(t) • u(t)`. Its laws
there — linear, adjoint to Φ under the pairing `free_lift`, contravariant,
linear in Φ, natural in N — are what every statement about the dual
reduces to.

Over a based complex lifting along a surjection needs no choice of
complement: a free module lifts generator by generator
(`free_module.FreeModuleLift`). So an acyclic based complex contracts, a
quasi-isomorphism of based complexes has a homotopy inverse (its cone is
acyclic, and a contraction of the cone yields the inverse and both
homotopies), and the dual of a quasi-isomorphism is a cochain homotopy
equivalence. Together with the dual of a degreewise split short exact
sequence this gives the long exact sequence of a split zigzag: a split
short exact sequence of based complexes, joined to a bottom row by three
quasi-isomorphisms and two squares commuting up to homotopy, dualizes to
a long exact sequence of the bottom row's cohomology with its own two
maps, starting injective in degree 0.

An N-valued cochain c of degree k pairs with a k-chain x by
`«pairing»(k, c, x)`, the linear extension of c from the generators read
at the coordinates of x. The pairing is bilinear, the coboundary is its
transpose of the boundary, cocycles pair to zero with boundaries and
coboundaries with cycles, and the cochains of degree k are exactly the
linear functionals on the k-chains. So a cocycle induces a functional on
homology, and evaluation `free_dual_evaluation(R, N, P, r, k)` sends a
cohomology class to the functional of a cocycle in it. Over a field, with
coefficients in any vector space N, evaluation is an isomorphism from the
cohomology of the dual onto the N-valued functionals on homology: the
universal coefficient theorem.

## Based chain complexes

| member | statement |
|---|---|
| `BasedChainComplex` | `based_chain_complex(R, P, S, e, r)` ⇔ a chain complex with linear, mutually inverse e(n) and r(n) — a structure, its subject `P` |
| `BasedComplexChain`, `BasedExpandHom`, `BasedCoordinatesHom`, `BasedCoordinatesExpand`, `BasedExpandCoordinates` | its five axioms |
| `BasedMapInCoordinatesHom` | a linear map between degrees of two based complexes, read in coordinates, is linear between the free modules |
| `BasedBoundaryInCoordinatesHom` | the boundary read in coordinates is linear between the free modules on consecutive degrees' generators |
| `BasedMapExpandCoordinates` | a linear map between degrees of two based complexes carries an expansion to a member of the target degree, where the target's expansion undoes its coordinates |
| `FreeComplexBased` | a free complex is based by the identity |
| `DoubleTotalBasisDef`, `DoubleTotalExpandDef`, `DoubleTotalCoordinatesDef` | the total's generators `(p, s)` with `p ≤ n`, s a generator of the cell `(p, n − p)`; expansion and coordinates cell by cell |
| `DoubleTotalBased` | a double complex with based cells has a based total — card |
| `chainConeBasisDef`, `chainConeExpandDef`, `chainConeCoordinatesDef` | the cone's generators, the target's under κ and, above degree 0, the shifted source's under ι |
| `ChainConeBased` | the cone of a chain map between based complexes is based — card |

## Contractions and homotopy inverses

| member | statement |
|---|---|
| `BasedAcyclicContractible` | an acyclic based complex has a contraction, degree 0 included — card |
| `BasedQuasiIsomorphismHomotopyEquivalence` | a quasi-isomorphism of based complexes is a chain homotopy equivalence — card |

## The dual complex

| member | statement |
|---|---|
| `FreeDualComplexDef`, `FreeDualMapDef`, `freeDualHomotopyDef` | the dual complex, the transpose of a chain map, the transpose of a homotopy at the index cochain_homotopy reads |
| `FreeDualComplexModule` | each degree of the dual is the module of N-valued functions on that degree's generators |
| `FreeDualCochainComplex` | the dual of a based complex is a cochain complex |
| `FreeDualMapIdentity`, `FreeDualCochainMap`, `FreeDualMapCompose` | the identity transposes to the identity, a chain map to a cochain map in the opposite direction, a composite to the reversed composite |
| `FreeDualHomotopy` | chain homotopies transpose to cochain homotopies |
| `FreeDualHomotopyEquivalence` | a chain homotopy equivalence transposes to a cochain homotopy equivalence |
| `FreeDualQuasiIsomorphism` | the dual of a quasi-isomorphism is a cochain homotopy equivalence and an isomorphism on cohomology — card |
| `FreeDualSplitShortExact` | a degreewise split short exact sequence dualizes to a short exact sequence of cochain complexes — card |
| `FreeDualCoefficientShortExact` | a short exact sequence of coefficient modules gives one of the duals of a based complex, with no splitting |

## The long exact sequence of a split zigzag

| member | statement |
|---|---|
| `SplitZigzagDualLongExact` | the cohomology long exact sequence of the bottom row, with the duals of its two maps and the connecting map carried by the vertical isomorphisms — card |

## The pairing and the universal coefficient theorem

| member | statement |
|---|---|
| `BasedCoordinatesIn`, `BasedExpandIn` | the coordinates of a member of a degree are a finitely supported function on its generators, and the expansion of one is a member of the degree |
| `FreeDualPairingBilinear` | the pairing of the cochains of the dual with the chains is bilinear |
| `FreeDualCoboundaryPairing` | the coboundary is the transpose of the boundary under the pairing |
| `FreeDualCocyclesKillBoundaries`, `FreeDualCoboundariesKillCycles` | a cocycle pairs to zero with every boundary, a coboundary with every cycle |
| `FreeDualPairingDetermines` | a cochain is determined by its pairings with the chains |
| `FreeDualPairingRepresents` | every linear functional on the chains is the pairing with a cochain, its values at the generators extended by zero |
| `FreeDualCocycleDescends` | pairing with a cocycle descends to a linear functional on homology |
| `FreeDualKillingCyclesIsCoboundary` | over a field, a cochain pairing to zero with every cycle is a coboundary |
| `FreeDualEvaluationDef` | the evaluation of cohomology classes on homology classes, a class going to the functional of a cocycle in it |
| `FreeDualEvaluationOfClasses` | the class of a cocycle evaluates on the class of a cycle to their pairing, over any ring |
| `FreeDualUniversalCoefficient` | over a field, evaluation is an isomorphism from the cohomology of the dual onto the dual of the homology |

The constitution's §"Structures" has the conventions a structure's axioms
and laws follow.
