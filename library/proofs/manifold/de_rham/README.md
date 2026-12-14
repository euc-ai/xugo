# de_rham — the de Rham complex, cohomology classes, pullback and smooth homotopy invariance

The chapter holds the de Rham complex of a smooth manifold, its
cohomology modules and classes, the pullback of classes along smooth
maps, and smooth homotopy invariance with its first consequence, the
cohomology of a convex factor. Four chapters are cut from it:
[de_rham_cover](../de_rham_cover/README.md) has the two-open cover
sequence and finite-dimensionality,
[de_rham_product](../de_rham_product/README.md) the wedge and external
products of classes, [de_rham_kunneth](../de_rham_kunneth/README.md)
the cohomology of a product through a finite homogeneous basis, and
[de_rham_betti](../de_rham_betti/README.md) the Betti numbers and the
Euler characteristic.

The de Rham complex `de_rham_complex(M)` of a smooth manifold M is a
`complex_ops(real, form)` record. Its degree-k carrier is the existing
module of normalized manifold k-forms; its coboundary is exterior
differentiation. Addition, zero, negation and real scaling are the
same pointwise operations in every degree. The form-module and
exterior-derivative laws make this a nonnegative cochain complex (`Complex`).

The chapter uses the generic cocycles, coboundaries, quotient modules
and cohomology maps from
[cochain_complex](../../algebra/module/cochain_complex/README.md).
`de_rham_cohomology_module(M, k)` is `cohomology_module(de_rham_complex(M), k)`,
`de_rham_class(M, k, ω)` is the left coset of ω by the coboundaries, and
`de_rham_pullback(M, N, k, f)` is `cohomology_map` applied to degreewise
form pullback (`PullbackCochain`). `DeRhamCocyclesCoboundaries` identifies
the cocycles with closed k-forms, degree-zero coboundaries with `{«zero family»}`,
and successor-degree coboundaries with exact forms dη; all cohomology module,
class operation, class equality, and pullback functor laws read directly from
`cochain_complex` without redundant manifold-level wrapper cards.

Above `M.dim` every form is zero, and cohomology has its zero class alone
(`CohomologyAboveDimension`).

## Time contraction and homotopy

Time points are normalized vectors in Euclidean one-space. An open
set J contains every time point for 0 <= t <= 1. The cylinder is
`product_manifold(M, euclidean_open_manifold(1, J))`. The map j_t sends
x to `(x, time_point(t))` and is smooth whenever its time point belongs
to J. J may have additional components; no contraction of all of J is
asserted.

`manifold_form_homotopy(M, J, k, ω)` uses the Euclidean homotopy operator
of [form_homotopy](../../vector/form_homotopy/README.md) on each base
chart paired with the identity time chart. Its argument k is
its **output degree**: K takes (k+1)-forms on the cylinder to k-forms
on the base. Time is the last coordinate, but its vector is inserted
in the first form slot. This convention gives

$$
dK(\omega)+K(d\omega)=j_1^\ast\omega-j_0^\ast\omega\quad(\deg\omega>0),\qquad K(d\omega)=j_1^\ast\omega-j_0^\ast\omega\quad(\deg\omega=0).
$$

Product transitions fix time. Their horizontal Jacobian blocks are
independent of the time variable, so the finite coefficients in the
change of horizontal frame pass through the integral. This proves
that K respects compatible-chart overlap equations. Invalid base
charts and exterior coordinate values remain zero. Neither compact
support, compactness nor orientation of the base is required.

The two equations give the generic cochain homotopy between endpoint-one
and endpoint-zero pullback. The generic h(q) has input degree q,
so h(q) is K at output degree q-1 when q>0; its unused h(0) is explicitly
the zero operator. This separates the bottom-degree equation from the
successor-degree equation.

A smooth H from the cylinder to another manifold N therefore gives equal
endpoint maps on cohomology. Pull a target class back along H, apply the
endpoint cochain homotopy, then use contravariant composition. The
endpoint maps may agree with the stated f and g only on `⋃M.topology`;
cochain-map congruence supplies precisely the required identification.

## Convex factors

For a nonempty convex Euclidean open U and any smooth manifold M,
projection `product_manifold(euclidean_open_manifold(n, U), M) → M`
induces an isomorphism on cohomology. A specified point of U gives its
inverse by section pullback. Pairing the smooth convex contraction with
the identity of M gives the required homotopy; neither compactness nor
orientation is needed, and M may be empty.

A nonempty convex open has one-dimensional cohomology in degree zero
and zero cohomology in positive degrees. The empty manifold has the
zero module in every degree. Its zero class is the singleton containing
the zero form. These cases include Euclidean dimension zero.

## Definitions

| Member | Constant |
|---|---|
| `ComplexDef` | `de_rham_complex(M)` |
| `CohomologyModuleDef` | `de_rham_cohomology_module(M, k)` |
| `ClassDef` | `de_rham_class(M, k, ω)` |
| `PullbackDef` | `de_rham_pullback(M, N, k, f)` |
| `HomotopyDef` | `manifold_form_homotopy(M, J, k, ω)` |

## Classes and the cochain complex

| Member | Statement |
|---|---|
| `Complex` | Manifold forms and exterior differentiation form a cochain complex |
| `DeRhamComplexChartInvariant` | Two smooth manifolds of one dimension with the same compatible charts have the same forms and the same de Rham complex |
| `CocycleClosedForm` | The cocycles of the de Rham complex are the closed forms |
| `DeRhamCocyclesCoboundaries` | Cocycles are closed forms, 0-coboundaries are `{«zero family»}`, and (k+1)-coboundaries are exact forms dη |
| `ClassAddExact` | Adding an exact form to a closed form does not change its class |
| `CohomologyAboveDimension` | Cohomology above `M.dim` has only its zero class |

## Pullback

| Member | Statement |
|---|---|
| `PullbackCochain` | Smooth form pullback is a contravariant cochain map |
| `PullbackCocycle` | Smooth pullback carries cocycles to cocycles |

## Homotopy

| Member | Statement |
|---|---|
| `EndpointSmooth` | A time slice inside the open time set is a smooth map into the cylinder — card |
| `HomotopyForm` | Time contraction and integration give a normalized base form — card |
| `HomotopyLinear` | The homotopy operator is linear between the appropriate form degrees — card |
| `HomotopyOperator` | Positive-degree forms satisfy dK+Kd = j₁*−j₀* — card |
| `HomotopyOperatorZeroDegree` | Degree-zero forms satisfy Kd = j₁*−j₀* — card |
| `EndpointCochainHomotopy` | The degree-adjusted operator is a cochain homotopy of the endpoint pullbacks — card |
| `HomotopyInvariance` | Smoothly homotopic maps induce equal maps on de Rham cohomology — card |

## Convex factors and the empty manifold

| Member | Statement |
|---|---|
| `ConvexProductCohomology` | Projection from a nonempty convex open times any manifold induces an isomorphism, with section pullback as inverse — card |
| `EmptyCohomology` | Empty manifolds have singleton cohomology carriers and dimension zero — card |
| `ConvexOpenCohomology` | Convex Euclidean opens have the expected zero- or one-dimensional cohomology — card |
