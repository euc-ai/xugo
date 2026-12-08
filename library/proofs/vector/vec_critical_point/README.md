# vec_critical_point — critical points of smooth Euclidean maps, and Sard's theorem that their values are null

For a smooth map f from an open subset U of ℝⁿ into ℝᵐ, a point is
critical when its Jacobian does not map the n-vector carrier onto the
m-vector carrier. The definition uses `vec_jacobian_matrix` and
`matrix_act`, so rank is expressed as failure of surjectivity without
introducing another matrix-rank convention. The differential reading
is made under the smoothness hypothesis; outside differentiability,
the chosen partial derivatives have no asserted analytic meaning.

Sard's theorem says that the image of these points is a null set in
the cube-cover sense of `vec_null`. The theorem includes an empty
domain and zero dimensions. A map to ℝ⁰ has no critical points, and
when n < m every point is critical, so the theorem says the whole
image is null.

| member | statement |
|---|---|
| `CriticalPointDef` | `vec_critical_point⟨n, m⟩(f, x)`: x is an n-vector and its Jacobian fails to be onto the m-vectors |
| `CriticalPointNotZeroTarget` | a map with target ℝ⁰ has no critical points |
| `LocalNullImage` | if every point of a set has an open neighbourhood on which the image of the set is null, the whole image is null |
| `CriticalPointsClosed` | critical points form a relatively closed subset of the smooth map's open domain: each noncritical point has an open neighbourhood of noncritical points |
| `ScalarSubmersionChart` | a smooth scalar with a nonzero coordinate partial at a point is the last coordinate of a smooth chart near it |
| `NonzeroPartialCriticalImageLocalNull` | where a first partial ∂ⱼFᵢ is nonzero at a, Sard's theorem one dimension down in source and target makes the critical image null on a neighbourhood of a |
| `FirstOrderedPartialJacobian` | the ordered partial of order one of the i-th coordinate along a word whose first letter j is an active column is the Jacobian entry (i, j) |
| `FirstOrderVanishingIffJacobianZero` | the ordered partials of order one vanish at x exactly when the active Jacobian entries at x do |
| `OrderedPartialStratumWitness` | for F with coordinates smooth on U, at a point where the ordered partials through order k vanish but not all through order k + 1 do, an ordered partial of order k is smooth on U, vanishes wherever those through order k do, and has a nonzero first partial at the point |
| `OrderedPartialVanishingJacobianZero` | where the ordered partials through a positive order vanish at x, the full zero-padded Jacobian at x vanishes |
| `OrderedPartialFlatImageNull` | if m(q + 1) exceeds n, the image of the points of U where the ordered partials through order q vanish is null |
| `SmoothSard` | for open U and smooth f : U → ℝᵐ, `image(f, {x ∈ U \| vec_critical_point⟨n, m⟩(f, x)})` is null in ℝᵐ |

An ordered partial `ordered_partial_derivative(g, k, w)` is
∂_{w(k−1)} ⋯ ∂_{w(0)} g, w a word of directions (vec_smooth's
definition); the rows above read the ordered partials of F's
coordinates λz. F(z, i) so. The chapter's table names
«vanishes»(n, m, F, k, x), that those of every positive order up to k
along letters below n vanish at x, and «vanishingTo»(n, m, U, F, k),
the points of U where they do; «criticalValues»(n, m, U, f), the image
of the critical points of f in U; «sardAt»(n, m), Sard's theorem from
ℝⁿ into ℝᵐ; and «onto»(n, m, P), that P maps the n-vectors onto the
m-vectors. It reads euclidean_topology's «append».

Facts the chapter's proofs share are proved here as internal
members, lowerCamel entries cited only inside this chapter. About the
coordinate maps of ℝⁿ: `coordinatePartial` (the partial derivative of
the i-th coordinate function along the j-th axis is the i-th entry of
the j-th basis vector), `appendCoordinateSmooth` (appending a
coordinate t to an n-vector is smooth from ℝⁿ to ℝⁿ⁺¹) and
`coordinateSliceDomain` (the slice of an open subset of ℝⁿ⁺¹ at last
coordinate t is open in ℝⁿ, and appending t is smooth on it).
`criticalPrecomposition` says that precomposing with a smooth map
keeps a critical point. That truncating an (n + 1)-vector and
appending its last coordinate gives it back is
`euclidean_topology.AppendTruncation`.

The proof is induction on the source dimension. A map into ℝ⁰ has no
critical points, and a map from ℝⁿ into ℝᵐ with n < m has a null
image; these settle n = 0 and, one dimension up, m = 0. Otherwise the
critical points split by whether some Jacobian entry is nonzero. Near
a point with a nonzero entry, a nonzero first derivative straightens
one coordinate through a chart, and Sard one dimension down in source
and target, with the compact-slice theorem `vec_null.CompactNullSlices`,
makes the critical image null near the point. Where the Jacobian
vanishes, the points split into strata by the order to which their
partials vanish: on a stratum a nonzero differential of a higher
partial supplies a hypersurface, and Sard one dimension down in the
source alone makes its image null; where all partials through order
n + 1 vanish the deepest stratum is flat enough for Taylor's theorem
on segments inside a compact neighbourhood, whose uniform estimate and
a subdivision force the image volume to zero. Countable local covers
assemble these results. SmoothSard and
NonzeroPartialCriticalImageLocalNull each have a file of their own
(sard.go, nonzero_partial.go): each is one long argument whose
sections serve it alone.

The low-dimensional image theorem (`vec_null.LowerDimensionalImageNull`)
lives below this chapter and does
not use Sard. Finite differentiability at the optimal threshold and
the formulation on abstract manifolds are separate statements from
the smooth Euclidean theorem here.
