# differential_form — compatible chart families of smooth forms

For a manifold `M : manifold_ops(A)`, a differential form is a function

    ω : chart(A) → (num → real) → (num → num → real) → real,

a Euclidean form (`vec_form`, the type alias of
[vec_form](../../vector/vec_form/README.md)) for every chart. The
chapters write `ω : form(A)`, this chapter's type alias for
`chart(A) → vec_form`; the degree is not in the type, and
`manifold_form_on(M, k, ω)` states it.

Each compatible chart c receives a Euclidean form on its coordinate
image. On an overlap, the c component is the pullback of the d component
along the transition from c coordinates to d coordinates. Components
vanish on incompatible charts and outside each coordinate image. This
normalization makes equality literal equality of the entire families,
including their values at inactive indices and coordinate points.

`manifold_form_on(M, k, ω)` includes the manifold condition `smooth_manifold_on(M)`.
The original atlas `M.atlas` covers the manifold, so its components determine the
whole normalized family. Compatible Euclidean forms on those original
charts extend uniquely to such a family; their values at other indices
are not prescribed. Existence uses the local criterion in
[vec_form](../../vector/vec_form/README.md), after the transition laws
make the local extensions agree. No quotient of chart representatives
or chosen maximal atlas is required.

The degree carrier is a restriction of three nested real function
modules. Wedge and exterior derivative act in every compatible chart,
and Euclidean pullback naturality preserves the transition equations.
The exterior derivative takes input degree k and produces degree k+1.
The unit has value one in each compatible coordinate image and zero
elsewhere. On an empty manifold it is the zero family; every degree
carrier then contains only that family. Degrees above `M.dim` are zero on
every manifold. Dimension and degree zero are included throughout.

For a smooth map f from M to N, `manifold_form_pullback(M, N, k, f, ω)`
selects a target chart containing the image of each source coordinate
point, then evaluates the Euclidean Jacobian pullback. The target chart
is held fixed inside that Jacobian. A whole source chart need not map
into one target chart, and the pointwise selection is not claimed to
vary continuously.

`PullbackCoordinate` replaces this choice by any fixed target chart on
a coordinate region the map carries into its domain: at each point the
chosen and the fixed chart give the same Euclidean pullback
(`PullbackTargetChange`, by the overlap equation and the chain rule).
The resulting local formula proves that the pullback is a form and is
used before any differentiation. Pullback is contravariant and commutes
with the exterior derivative; that it is linear and commutes with wedge
is stated as cards.

Restriction to an open subset U retains every compatible chart whose
domain lies in U and sets every other whole component to zero.
`OpenCompatibleChart` identifies precisely these indices with the
compatible charts of `open_submanifold(M, U)`. Restriction is pullback by
the open inclusion, composes on nested open subsets, commutes with
wedge and exterior derivative, and takes a pullback to the pullback
from the open subset. Coordinate functions and chosen inverses
outside their domains remain unconstrained; the open-domain guards and
normalization keep those values out of all asserted form laws.

## Definitions

| Member | Constant |
|---|---|
| `FormOnDef` | `manifold_form_on(M, k, ω)` |
| `FormModuleDef` | `manifold_form_module(M, k)` |
| `WedgeDef` | `manifold_form_wedge(M, p, q, α, β)` |
| `ExteriorDerivativeDef` | `manifold_exterior_derivative(M, k, ω)` |
| `UnitDef` | `manifold_form_unit(M)` |
| `RestrictDef` | `manifold_form_restrict(M, U, ω)` |
| `PullbackDef` | `manifold_form_pullback(M, N, k, f, ω)` |

## Carriers and extension

| Member | Statement |
|---|---|
| `FormManifold` | A manifold form lives on a smooth manifold |
| `FormComponent` | At a compatible chart, a manifold form's component is a Euclidean form of its degree on the chart image |
| `FormVanishesOff` | A manifold form is zero at every chart that is not compatible |
| `FormOverlap` | On the overlap of two compatible charts, one component is the pullback of the other along the transition |
| `ZeroFamilyForm` | The zero family is a k-form in every degree |
| `FormModule` | Forms of each degree form a real module |
| `FormCombination` | A linear combination a·α + β of two k-forms is a k-form |
| `FormModulePointwise` | The degree module's operations are pointwise and its carrier is the k-forms |
| `FormAdd` | The sum of two k-forms is a k-form |
| `FormAboveDimension` | A form of degree greater than `M.dim` is the zero family |
| `AtlasChartOverlapsAt` | Every coordinate point of a compatible chart lies in the overlap of that chart with some atlas chart |
| `FormExt` | Agreement on the original atlas determines the entire family |
| `FormAtlasExtension` | Compatible original-atlas components extend uniquely |
| `TransitionPullbackCompose` | A family that is σ pulled back on the overlap of d and e pulls back from d to c as σ pulls back from e to c, at every point of both overlaps |

## Wedge and exterior derivative

| Member | Statement |
|---|---|
| `WedgeForm` | Wedge adds form degrees |
| `WedgeBilinear` | Wedge is bilinear on the degree modules — card |
| `WedgeAddLeft` | Wedge is additive in its first factor |
| `WedgeZeroRight` | A form wedged with the zero family is the zero family |
| `WedgeAssociative` | Wedge is associative — card |
| `WedgeGradedCommutative` | Exchanging degrees p and q contributes $(-1)^{pq}$ — card |
| `WedgeUnit` | The normalized constant one is a zero-form and a two-sided unit — card |
| `ExteriorDerivativeForm` | Exterior derivative raises the degree by one |
| `ExteriorDerivativeLinear` | Exterior derivative is a homomorphism of degree modules |
| `ExteriorDerivativeAdd` | The exterior derivative of a sum of two k-forms is the sum of their derivatives |
| `ExteriorDerivativeSquareZero` | d² is the zero family |
| `ExteriorDerivativeLeibniz` | d(α∧β) = dα∧β + (-1)^p α∧dβ — card |
| `ExteriorDerivativeWedgeClosed` | For a closed ω, d(β∧ω) = dβ∧ω |

## Pullback and naturality

| Member | Statement |
|---|---|
| `PullbackCoordinate` | Any fixed target chart gives the pullback on a coordinate region the map carries into its domain |
| `PullbackTargetChange` | Two compatible target charts around f(x) give the same coordinate pullback at the coordinates of x |
| `PullbackForm` | Smooth pullback preserves form degree |
| `PullbackChartForm` | In a compatible chart the pullback's expression is a Euclidean k-form on the chart image |
| `PullbackOverlap` | On the overlap of compatible charts the pullback's expressions correspond by the transition |
| `PullbackOnMapDomain` | On the map domain of compatible charts c and d, the pullback's expression at c is the Euclidean pullback of ω's expression at d along the coordinate map |
| `CoordinateMapInChartImage` | A coordinate map carries its map domain into the target chart's chart image |
| `PullbackLinear` | Pullback is a homomorphism of degree modules |
| `PullbackIdentity` | Identity pullback fixes every form — card |
| `PullbackCompose` | f* g* = (g ∘ f)* |
| `PullbackFunctionForm` | Pulling back a function's 0-form along a map carrying the source's points into a space with a smooth atlas gives the 0-form of the composite: f*s = s ∘ f in degree 0 |
| `PullbackWedge` | Pullback preserves wedge — card |
| `PullbackExteriorDerivative` | Pullback commutes with exterior derivative |
| `PullbackOpenInclusion` | Open inclusion pullback equals restriction |
| `RestrictionWedge` | Restriction preserves wedge — card |
| `RestrictionExteriorDerivative` | Restriction commutes with exterior derivative |
| `FormRestrict` | Restriction gives a form on the open submanifold |
| `RestrictionCompose` | Restricting to an open U and then to a set V inside U is restricting to V |
| `RestrictionWhole` | Restricting a form to the whole space keeps it |
| `RestrictionZero` | Restriction of the zero family is the zero family |
| `RestrictionPullback` | Restricting a pullback to an open subset is the pullback from that subset |
| `RestrictionAtInnerChart` | Restricting a family of forms to U keeps its component at each compatible chart with domain in U |
| `RestrictionFromOpenSubmanifold` | Restricting to V ⊆ U from the open submanifold on an open U is restricting to V from the manifold |
| `OpenSubsetFormRestrict` | A q-form on an open U restricts to a q-form on each open V ⊆ U |
| `FormAtShrunkChart` | A form read at a compatible chart cut down to a smaller domain is the form read at the chart, on the image of the smaller domain |

## Support, weights, extension by zero and gluing

`manifold_function_form(M, f)` writes a normalized smooth scalar
function as a zero-form, whatever the frame.
Every zero-form comes from a unique such function. The scalar's zero
normalization outside the base carrier is needed for uniqueness there.
`manifold_form_weight(M, f, ω)` multiplies each active coordinate
value by f at the corresponding base point. It is the wedge of the
associated zero-form with ω and preserves ω's degree.

`manifold_form_support(M, ω)` is a closed subset of the base
manifold. It closes the locus where some active chart and frame give
a nonzero value. For a form, transition pullbacks are invertible, so
vanishing is independent of the active chart. In a compatible chart,
the support of the component relative to its open coordinate image is
the coordinate image of the base support intersected with the chart
domain. No ambient Euclidean boundary support is included in that
coordinate statement.

Weighting has support in the intersection of scalar and form supports,
and exterior differentiation cannot enlarge support. Open restriction
intersects support with the open subset. These facts use the open
complement of a closed support, where all coefficients vanish locally.
A wedge of any two families has support in the intersection of its
factors' supports: its nonzero locus lies in both of theirs, and closure
is monotone.

`manifold_form_extend_zero(M, U, ω)` reads the component at the
restriction of each ambient chart to U and puts zero outside its image.
It is a total family for every input, and restriction recovers any form
on the open submanifold; conversely a form whose support lies in U is
the extension of its restriction to U. Smoothness requires its submanifold support
to be closed in the ambient manifold. Under that condition extension
preserves support and commutes with exterior differentiation. Being
closed only in U is insufficient at the extension boundary.

`manifold_form_glue(M, U, V, ω, η)` glues two compatible k-forms on open sets
U and V covering M without Hilbert choice: at each ambient compatible chart it
reads ω on the part in U and η on the remaining part in V. `FormGlue` asserts
that when ω and η agree on U ∩ V, the glued family is the unique k-form on M
restricting to ω on U and η on V.

A finite partition near a compact set containing the form's support
writes it as a literal sum of weighted forms. Each summand has compact
support inside one covering open set. Taking the cover to be chart
domains gives compact chart-supported summands. If the compact set is
empty, the form is zero and an empty sum gives the same family.

| Member | Statement |
|---|---|
| `SupportDef` | `manifold_form_support(M, ω)` |
| `FunctionFormDef` | `manifold_function_form(M, f)` |
| `WeightDef` | `manifold_form_weight(M, f, ω)` |
| `ExtendZeroDef` | `manifold_form_extend_zero(M, U, ω)` |
| `FormGlueDef` | `manifold_form_glue(M, U, V, ω, η)` |
| `FunctionFormInChart` | A compatible chart reads a function's 0-form at the coordinates of a point of its domain as the function's value there |
| `FunctionForm` | A smooth scalar function gives a zero-form |
| `FormZeroDegree` | Every zero-form comes from a unique normalized smooth scalar function |
| `ZeroFormInChart` | In a compatible chart a zero-form is its value at the empty frame on the chart image, whatever the frame, and zero off it |
| `ZeroFormChartIndependent` | A zero-form reads one value at a point, whichever compatible charts around it and frames it is read through |
| `WeightAsWedge` | Weighting by any function is wedge multiplication by its zero-form |
| `WeightForm` | Smooth weighting preserves form degree |
| `SupportOutside` | A family vanishes in every compatible chart at the coordinates of each point off its support |
| `SupportClosed` | Base support is closed for every component family on a topology — card |
| `SupportEmpty` | A form has empty support exactly when it is the zero family — card |
| `SupportCoordinate` | Relative coordinate support is the chart image of restricted base support — card |
| `WeightSupport` | Weighting has support in the intersection of the two supports — card |
| `WedgeSupport` | A wedge of any two families has support in the intersection of their supports — card |
| `ExteriorDerivativeSupport` | Exterior derivative does not enlarge support — card |
| `SupportRestrict` | Open restriction intersects base support with the open subset — card |
| `ExtendZeroForm` | Ambient closed support makes extension by zero a form |
| `ExtendZeroRestrict` | Restricting the extended family recovers the source form — card |
| `RestrictExtendZero` | A form supported in an open subset is the extension by zero of its restriction — card |
| `FormGlue` | Two compatible forms on open sets covering M glue uniquely via `manifold_form_glue` — card |
| `WedgeRestrictExtendZero` | A wedge whose second factor is supported in an open subset is the extension by zero of the wedge of the restrictions |
| `ExtendZeroSupport` | Extension preserves support when it is ambient closed — card |
| `ExtendZeroExteriorDerivative` | Extension by zero commutes with exterior derivative under that support condition — card |
| `ExtendZeroWedgeClosed` | For a closed ω supported in U, extending β∧ω from U by zero gives a form whose derivative extends dβ∧ω |
| `ExtendZeroAdd` | Extension by zero takes sums to sums |
| `FormPartitionDecomposition` | A finite partition gives compactly supported subordinate form summands — card |

## Compact coordinate coefficients

For a form with compact base support contained in one compatible chart,
evaluation on any fixed matrix is a smooth scalar function on the whole
Euclidean space, with compact support inside the coordinate image.
The finite minor expansion gives smoothness on the image; the compact
support stays away from its boundary, so the existing zero normalization
is smooth there as well. This applies in every form degree and supplies
both top coefficients for integration and lower-degree coefficients for
Stokes in [form_integral](../form_integral/README.md).

| Member | Statement |
|---|---|
| `ChartCoefficientCompact` | Compact support inside a chart gives globally smooth compact coordinate coefficients — card |
