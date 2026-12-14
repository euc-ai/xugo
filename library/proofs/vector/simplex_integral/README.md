# simplex_integral — integration over the reduced simplex

The reduced m-simplex of size R is Δ_m(R) = {x ∈ ℝᵐ : xᵢ ≥ 0, Σ xᵢ ≤ R},
written «Δ»(m, R); at R = 1 it is the standard simplex Δᵐ read through its
affine coordinates (`euclidean_simplex.SimplexReading`). An integrand on it
is extended by zero outside it, and «∫Δ»(m, R, g) is the Lebesgue integral
over ℝᵐ of that extension.

The chapter computes that integral iteratively: the integral over the
simplex in ℝᵐ⁺¹ is the Riemann integral over the last coordinate
t ∈ [0, R] of the integral over the simplex of size R − t, once that is
continuous in t. Integrating out coordinates keeps a function uniformly
continuous and bounded on the simplex, and a function continuous on the
compact simplex is such a function; so the integral over the simplex adds,
and a finite sum of integrands continuous there integrates to the sum of
their integrals. Moving a coordinate to another place, or reflecting the
first coordinate across the slanted face, does not change the integral:
two neighbouring coordinates exchanged are the triangle Fubini theorem,
the region under a triangle sliced the two ways. Read with its first
coordinate moved to place j, the integral of ∂_j f over the reduced
(k + 1)-simplex integrates along segments in the direction e_j, and is f at
the slanted face minus f at the face x_j = 0: the coordinate divergence
formula. Summed over j with alternating signs, read through the affine
coordinates and the cofaces, it is Stokes's theorem for a k-form on the
reduced (k + 1)-simplex: its scalar half, the alternating sum of the
divergence formulas, is a theorem of its own, and the forms half reduces dα
and the faces of α to it.

## Abbreviations

| Abbreviation | Stands for |
|---|---|
| «Δ»(k, S) | `{y \| vec⟨k⟩(y) ∧ (∀i. i < k ⇒ &0 ≤ y(i)) ∧ Σ_{i<k} y(i) ≤ S}`, the reduced simplex of size S in ℝᵏ |
| «∫Δ»(k, S, h) | `vec_integral⟨k⟩(λx. COND(x ∈ «Δ»(k, S), h(x), &0))`, the integral of h over it |
| «bounded»(k, S, H) | `∃B. ∀y. y ∈ «Δ»(k, S) ⇒ \|H(y)\| ≤ B` |
| «uniform»(k, S, H) | H is uniformly continuous on «Δ»(k, S), in the coordinates below k |
| «append at»(k, y, s) | y with its coordinate k set to s |
| «cons»(s, y) | s followed by the coordinates of y |
| «join»(k, y, z) | the first k coordinates of y followed by those of z |
| «put»(j, x) | x with its first coordinate moved to place j |
| «swap»(p, x) | x with its coordinates p and p + 1 exchanged |
| «flip»(m, S, x) | x with its first coordinate replaced by S less the sum of its first m |

The chapter reads vec_form's table, whose «edge frame»(m) is the tangent
frame of the reduced m-simplex, its columns e₁ − e₀, …, e_m − e₀.

## The iterated integral and its additivity (integral.go)

| Member | Statement |
|---|---|
| `NestedIntegral` | The integral over «Δ»(m + 1, R) is the Riemann integral over t ∈ [0, R] of the integral over «Δ»(m, R − t) of the slice at t, once that is continuous in t |
| `PrependSum` | The coordinates of t prepended to q sum to t + Σ q |
| `PrependInSimplex` | Prepending t ∈ [0, R − Σ q] to a point q of «Δ»(k, R) gives a point of «Δ»(k + 1, R) |
| `FirstCoordinateIntegral` | Integrating out the first coordinate keeps a function bounded and uniformly continuous on the reduced simplex |
| `IntegrateOutStep` | Integrating out the first m + 1 coordinates at parameters q is integrating over t the integral of the first m at parameters (t, q) |
| `IntegrateOut` | Integrating out the first m coordinates of a function bounded and uniformly continuous on «Δ»(m + k, R) leaves one bounded and uniformly continuous on «Δ»(k, R) |
| `ReducedSimplexIntegralAdd` | For R ≥ 0 the integral over «Δ»(m, R) is additive on functions bounded and uniformly continuous there |
| `ReducedSimplexIntegralScale` | A constant factor comes out of the integral over «Δ»(m, R) |
| `ReducedSimplexIntegralCongruence` | Integrands that agree on «Δ»(m, R) have the same integral over it |
| `ReducedSimplexCompact` | «Δ»(m, R) is compact in ℝᵐ |
| `SimplexContinuousUniform` | A function continuous on «Δ»(m, R) is bounded and uniformly continuous there |
| `ReducedSimplexIntegralSum` | Over the reduced simplex of size 1, extended by zero outside it, the integral of a finite sum of integrands continuous there is the sum of their integrals |

## Invariance under moves of coordinates (symmetry.go)

| Member | Statement |
|---|---|
| `FirstCoordinateInnermost` | The integral over ℝᵏ⁺¹ is the integral over ℝᵏ of the line's integral over the first coordinate |
| `ConsInSimplex` | (t, q) lies in «Δ»(k + 1, R) exactly when q lies in «Δ»(k, R) and t ∈ [0, R − Σ q] |
| `MoveCoordinateStep` | Moving the first coordinate to place j + 1 is moving it to place j and then exchanging places j and j + 1 |
| `AdjacentSwapSum` | Exchanging two adjacent coordinates below m keeps the sum of the coordinates below m |
| `SwapInSimplex` | Exchanging two adjacent coordinates below m keeps «Δ»(m, R) |
| `PutInSimplex` | Moving the first coordinate to place j < m keeps «Δ»(m, R) |
| `SwapBoundedUniform` | Exchanging two adjacent coordinates keeps a function bounded and uniformly continuous on the reduced simplex |
| `FlipInvariance` | Replacing the first coordinate by R − Σ x does not change the integral over «Δ»(k + 1, R) |
| `TriangleSlices` | A function uniformly continuous on a triangle is continuous along its rows and its diagonals |
| `SliceIntegralUniform` | Integrating out the first coordinate keeps a function bounded and uniformly continuous on a triangle uniformly continuous |
| `TriangleLevels` | The integral over a triangle is the integral of its integrals along the levels s + t = r |
| `TriangleSymmetry` | Fubini on the triangle s, t ≥ 0, s + t ≤ b: integrating s innermost or t innermost gives the same integral |
| `IntegrateOutEverything` | Integrating out every coordinate, with no parameter left, is the integral over the reduced simplex |
| `AdjacentSwapOut` | Exchanging coordinates p and p + 1 does not change the integral over the first n coordinates at any parameters |
| `SwapInvariance` | Exchanging two adjacent coordinates does not change the integral over «Δ»(m, R) |
| `PutInvariance` | Moving the first coordinate to place p < m does not change the integral over «Δ»(m, R) |

## The coordinate divergence formula (divergence.go)

| Member | Statement |
|---|---|
| `MoveCoordinateContinuous` | Moving the first coordinate to place j < m is a continuous map of ℝᵐ |
| `CoordinateDivergence` | The integral over the reduced (k + 1)-simplex of ∂_j f, with the first coordinate moved to place j, is f at the slanted face minus f at the face x_j = 0 |
| `PutSum` | Moving the first coordinate to place p < m keeps the sum of the coordinates below m |
| `AffineCoordinatesInSimplex` | The affine coordinates carry «Δ»(k, &1) into «Δ»(k + 1, &1) |
| `SlantedFaceInvariance` | Moving the first affine coordinate of the slanted face to place j ≤ k does not change the integral of f over it |
| `SimplexDivergence` | For f smooth on a set holding the reduced (k + 1)-simplex, the integral over it of ∂_j f is the integral of f over the slanted face minus its integral over the face x_j = 0 |

## Stokes on the reduced simplex (stokes.go)

| Member | Statement |
|---|---|
| `SimplexAlternatingDivergence` | For f_0, …, f_k smooth on an open V holding the reduced (k + 1)-simplex, the integral of Σ_j (−1)^j ∂_j f_j over it is the integral over the reduced k-simplex of Σ_j (−1)^j f_j ∘ A_k plus Σ_j (−1)^(j+1) times the integral of f_j ∘ δʲ |
| `EuclideanSimplexStokes` | For a k-form α on an open U ⊆ ℝᵏ⁺² holding Δᵏ⁺¹, the integral of dα over the reduced (k + 1)-simplex, read through its affine coordinates on the tangent frame, is the alternating sum over the faces of the integrals over the reduced k-simplex of α pulled back along the cofaces |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
