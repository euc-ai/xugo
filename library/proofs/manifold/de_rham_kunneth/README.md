# de_rham_kunneth — the cohomology of a product through a finite homogeneous basis: the Künneth comparison over good covers and compact manifolds

The chapter computes the cohomology of a product M×N from the
cohomology of M and a finite homogeneous basis of the cohomology of N.
The comparison map is a finite sum of external products
([de_rham_product](../de_rham_product/README.md)). It is an isomorphism
over a chart-contractible open, passes to a union of two opens along the
Mayer–Vietoris ladder of [de_rham_cover](../de_rham_cover/README.md),
and hence holds over any open set admitting a finite smooth good cover
([good_cover](../good_cover/README.md)) and in particular over every
compact smooth manifold. The first section has the squares of that
ladder which involve the connecting map.

## The connecting map and the cohomology product

The connecting formulas also hold directly on classes. If s belongs
to Hᵏ(U∩V) and t to Hᵖ(M), the U-minus-V convention gives

$$
\delta(s\wedge t\vert_{U\cap V})=\delta(s)\wedge t,
\qquad
\delta(t\vert_{U\cap V}\wedge s)=(-1)^p t\wedge\delta(s).
$$

These use the ambient manifold's open submanifold on the intersection.
The representative formulas and the connecting map's carrier property
supply the quotient identities. Together with external-product
naturality, they give the multiplication maps needed in the
Mayer–Vietoris comparison for finite homogeneous bases. No tensor-product
module or choice of a cohomology basis is part of these operations.

| Member | Statement |
|---|---|
| `ConnectingWedgeClassRight` | Right multiplication by a global cohomology class commutes with δ — card |
| `ConnectingWedgeClassLeft` | Left multiplication by a global degree-p class commutes with δ up to (-1)^p — card |

## Finite-basis Künneth comparisons

A finite homogeneous basis E is a finite set of pairs `(degree, class)`:
each degree fibre is a basis of the corresponding cohomology module.
Finite dimensionality in every degree supplies E because cohomology
above the manifold dimension vanishes. The tags distinguish different
degrees even though all classes have the same whole-form host type.

For a first factor M and a basis of a second factor N, the coefficient
module in total degree k is the product over the fixed set E of
$H^{k-d}(M)$. A label of degree d>k instead receives the singleton zero
submodule of H^0(M). Thus negative degrees are zero, and natural-number
subtraction never turns them into an extra H^0 summand. Functions are
normalized by their factor zero outside E. This is a finite direct sum
built with [indexed module products](../../algebra/module/function_module/README.md).

The comparison sends a coefficient family a to
`Σ_(d,c)∈E, d≤k π₁*a(d,c) ∧ π₂*c`. It is linear for any finite set of
valid tagged classes and natural in the first factor. Right multiplication
by the global second-factor class commutes with the cover connecting
map without a sign.

On an open U smoothly contractible inside one compatible chart, the
comparison reduces to basis expansion followed by the second projection
isomorphism; empty opens have zero source and target. For a union of two
opens of M, the finite product of the shifted Mayer–Vietoris rows stays
exact. Naturality and the connecting formula give the ladder, and the
[five lemma](../../algebra/module/module_homomorphism/README.md) gives
the comparison isomorphism. At the bottom of each shift the injective
start supplies exactness after padding with zeros. Strong induction on
the cardinality of a finite smooth good cover then gives the comparison
on the union of the cover (`GoodCoverKunneth`).

| Member | Statement |
|---|---|
| `HomogeneousBasisDef` | a finite degree-tagged set whose fibres are cohomology bases |
| `KunnethCoefficientModuleDef` | the fixed-index product of shifted cohomology modules, zero in negative degrees |
| `KunnethMapDef` | the finite sum of external products with the tagged classes |
| `HomogeneousBasisExists` | degreewise finite cohomology has a finite homogeneous basis — card |
| `HomogeneousBasisDegreeBound` | every basis label has degree at most the manifold dimension — card |
| `KunnethCoefficientModule` | the coefficient record is a real module — card |
| `KunnethMapHom` | comparison with finitely many valid tagged classes is linear — card |
| `KunnethNaturality` | pullback in the first factor commutes with comparison — card |
| `ExternalProductConnecting` | the first-factor connecting map commutes with external product on the right — card |
| `ConvexOpenKunneth` | comparison over an open smoothly contractible in one compatible chart is an isomorphism — card |
| `EuclideanUnionKunneth` | comparisons for two manifold opens and their intersection imply comparison for their union — card |
| `GoodCoverKunneth` | comparison over an open set with a finite smooth good cover is an isomorphism — card |

## Compact manifold conclusions

A compact smooth manifold admits a finite smooth good cover
(`good_cover.CountableSmoothGoodCover`) and finite-dimensional cohomology
in every degree ([de_rham_cover](../de_rham_cover/README.md)), hence a
finite homogeneous basis. For a compact first factor and any second
manifold with a supplied finite homogeneous basis, `GoodCoverKunneth`
makes the Künneth comparison an isomorphism. In particular, every
self-product class lies in the span of external products of classes whose
nonnegative degrees sum to the total degree. Empty and disconnected
compact manifolds are allowed.

| Member | Statement |
|---|---|
| `CompactManifoldHomogeneousBasis` | a compact smooth manifold has a finite homogeneous cohomology basis — card |
| `CompactManifoldKunnethComparison` | comparison is an isomorphism for a compact first factor and a second factor with a finite homogeneous basis — card |
| `CompactManifoldKunneth` | external products span each degree of a compact manifold's self-product cohomology — card |
