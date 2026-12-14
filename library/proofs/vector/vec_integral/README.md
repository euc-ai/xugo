# vec_integral — the integral over ℝⁿ of continuous functions of rapid decay: Fubini, the changes of variables, the integral of a partial derivative and of a product, and radial integrals with the Gaussian

The integral over ℝⁿ is the iterated integral, one coordinate at a time:
`vec_integral⟨n⟩(g)` is the value at the zero vector for n = 0, and for
n + 1 the Lebesgue integral over t of the integral over ℝⁿ of the slice
x ↦ g(«append»(x, t)), t put at coordinate n. No measure on ℝⁿ is built.
The definition is a number for every g; the functions it is meant for are
the continuous ones of rapid decay, every power of 1 + ⟪x, x⟫ times |g|
bounded, written `«rapid»(n, g)` (the family's table). The estimate the
chapter rests on is IntegralWeighted: under the weight
`«weight»(x)` = Πᵢ (1 + x(i)²), whose inverse integrates to πⁿ, a
continuous function with |h|·«weight» at most C has integral at most C·πⁿ,
and continuous functions under one such C converging at every n-vector
have integrals converging to the integral of the limit. Through it every
slice integral of a function of rapid decay is again continuous, of rapid
decay and Lebesgue integrable in the last coordinate (RapidSliceIntegral),
so the iterated integral is linear and monotone. Two laws ask nothing of
the integrand, the Lebesgue integral of a multiple being the multiple of
the integral at every function: the integral of a multiple (IntegralScale)
and the integral of a product of functions of separate coordinates, the
product of their integrals (IntegralProduct). The continuous functions with
compact support, written `«Cc»(n, g)`, are of rapid decay (CcRapid); the
other members of compact_support.go are the compact-support corollaries of
the rapid-decay route, for statements made, like the change of variables on
open sets, about functions with compact support.

The order of integration is the definition's, the last coordinates
outermost; IntegralSplit groups it into blocks with no hypothesis at all,
and Fubini, the other order, is where continuity and decay are spent: by
induction on m the last coordinate is integrated innermost on both sides,
integrating it out leaving a function of rapid decay (RapidLastIntegral),
and the case of one coordinate swaps the last two coordinates on the plane,
where the measure-theoretic Fubini applies (FubiniPlane), the integral over
the others being of rapid decay there (RapidInnerIntegral). Every coordinate
fixed or moved on the way keeps rapid decay, the map doing it being
continuous and not shrinking the norm (RapidCompose). Fubini's proof names
the points it passes through: «point»(s, t), the vector (s, t) of the plane;
«appendTwo»(x, s, t), x with s put at coordinate n and t at n + 1;
«insert»(s, z), z with its coordinate n moved to n + 1 and s put in its
place; and «appendLast»(z, t), z with t put at coordinate n + m. Permuting
coordinates, translating and scaling one coordinate are then one-variable
substitutions inside an iterated integral, and Gaussian elimination makes
every invertible linear change of variables a product of them, the
integral multiplied by the absolute value of the determinant. A
diffeomorphism near a point is a linear map followed by two maps that each
change one coordinate, which the induction on the dimension handles slice
by slice; a partition of unity puts the pieces together, for functions
with compact support in the image. The integral of a partial derivative of
a function of class C¹ is 0 when the function and that derivative decrease
rapidly, the fundamental theorem of calculus in the innermost integral:
integration by parts with no boundary term. Polar coordinates in the plane,
and an induction that splits off one plane at a time, give the integral of
a function of the squared norm over ℝ²ⁿ⁺², a one-variable integral against
sⁿ with the constant πⁿ⁺¹/n!. The Gaussian integral over ℝⁿ is the n-th
power of the line's, which is √π (real/lebesgue_riemann).

## The laws of the integral (integral.go)

| member | statement |
|---|---|
| `IntegralCongruence` | `(∀x. vec⟨n⟩(x) ⇒ g(x) = h(x)) ⇒ vec_integral⟨n⟩(g) = vec_integral⟨n⟩(h)` |
| `IntegralScale` | `vec_integral⟨n⟩(λx. a * g(x)) = a * vec_integral⟨n⟩(g)`, for every g |
| `CutOffIntegralScale` | `(∀x. h(x) = r * g(x)) ⇒ vec_integral⟨n⟩(λx. COND(S(x), h(x), &0)) = r * vec_integral⟨n⟩(λx. COND(S(x), g(x), &0))`: cut off outside one set, an integrand r times another integrates to r times its integral |
| `IntegralZero` | `(∀x. vec⟨n⟩(x) ⇒ g(x) = &0) ⇒ vec_integral⟨n⟩(g) = &0` |
| `SlicesContinuous` | `continuous_map(euclidean_topology(n + 1), real_topology, h) ⇒` x ↦ h(«append»(x, t)) is continuous on ℝⁿ at each t, and t ↦ h(«append»(x, t)) on the line at each n-vector x |
| `IntegralWeighted` | h continuous with `\|h(x)\| * «weight»(x) ≤ C` on ℝⁿ `⇒ \|vec_integral⟨n⟩(h)\| ≤ C * π ^ n`; continuous h(k) under one such C converging to f at every n-vector `⇒ (λk. vec_integral⟨n⟩(h(k))) ⟶ vec_integral⟨n⟩(f)` |
| `IntegralAdd` | `«rapid»(n, g) ∧ «rapid»(n, h) ⇒ vec_integral⟨n⟩(λx. g(x) + h(x)) = vec_integral⟨n⟩(g) + vec_integral⟨n⟩(h)` |
| `IntegralSum` | each h(i), i < N, `«rapid»` `⇒ vec_integral⟨n⟩(λx. Σ_{i<N} h(i)(x)) = Σ_{i<N} vec_integral⟨n⟩(h(i))` — card |
| `IntegralMono` | `«rapid»(n, g) ∧ «rapid»(n, h)`, g ≤ h on ℝⁿ `⇒ vec_integral⟨n⟩(g) ≤ vec_integral⟨n⟩(h)` — card |
| `IntegralProduct` | `vec_integral⟨n⟩(λx. Π_{i<n} φ(i, x(i))) = Π_{i<n} lebesgue_integral(φ(i))`, for every φ — card |

## Functions of rapid decay (rapid.go)

| member | statement |
|---|---|
| `AppendDot` | `⟪«append»(x, t), «append»(x, t)⟫_(n + 1) = ⟪x, x⟫_n + t ^ 2` |
| `JoinDot` | `⟪«join»(x, y), «join»(x, y)⟫_(n + m) = ⟪x, x⟫_n + ⟪y, y⟫_m` |
| `WeightPowerBound` | `«weight»(x) ≤ (&1 + ⟪x, x⟫_n) ^ n` |
| `RapidCompose` | σ continuous from ℝᵐ to ℝⁿ, `«rapid»(n, g)`, `⟪x, x⟫_m ≤ ⟪σ(x), σ(x)⟫_n` on ℝᵐ `⇒ «rapid»(m, λx. g(σ(x)))` |
| `JoinVec` | `vec⟨m⟩(y) ⇒ vec⟨n + m⟩(«join»(x, y))` |
| `JoinContinuous` | x ↦ «join»(x, y) is continuous from ℝⁿ into ℝⁿ⁺ᵐ for an m-vector y, and y ↦ «join»(x, y) from ℝᵐ into ℝⁿ⁺ᵐ for every x |
| `JoinSlicesContinuous` | `continuous_map(euclidean_topology(n + m), real_topology, g) ⇒` x ↦ g(«join»(x, y)) is continuous on ℝⁿ at each m-vector y, and y ↦ g(«join»(x, y)) on ℝᵐ at each x |
| `RapidJoinSlice` | `«rapid»(n + m, g) ⇒ «rapid»(m, λy. g(«join»(w, y)))`, for every w |
| `RapidSliceIntegral` | `«rapid»(n + 1, g) ⇒` every slice is `«rapid»(n, …)`, and the slice integral is continuous, of rapid decay and Lebesgue integrable in t |
| `RapidInnerIntegral` | `«rapid»(n + m, g) ⇒ «rapid»(m, λy. vec_integral⟨n⟩(λx. g(«join»(x, y))))` |
| `RapidLastIntegral` | `«rapid»(n + 1, g) ⇒ «rapid»(n, λx. lebesgue_integral(λt. g(«append»(x, t))))` |

## Functions with compact support (compact_support.go)

| member | statement |
|---|---|
| `CompactSupportBound` | `vec_compactly_supported_in⟨n⟩(U, g) ⇒ ∃R. ∀x i. vec⟨n⟩(x) ∧ i < n ∧ R < \|x(i)\| ⇒ g(x) = &0` |
| `CcRapid` | `«Cc»(n, g) ⇒ «rapid»(n, g)` |
| `IntegralBound` | `&0 ≤ R`, \|g\| ≤ B on ℝⁿ, g zero off the box ⟦−R, R⟧ⁿ `⇒ \|vec_integral⟨n⟩(g)\| ≤ B * (&2 * R) ^ n` |
| `IntegralSliceContinuous` | `«Cc»(n + 1, g) ⇒` every slice is `«Cc»(n, …)`, and the slice integral is continuous in t and 0 for \|t\| large |
| `InnerIntegralContinuous` | `«Cc»(n + m, g) ⇒ «Cc»(m, λy. vec_integral⟨n⟩(λx. g(«join»(x, y))))` |

## Fubini and the linear changes of variables (fubini.go)

| member | statement |
|---|---|
| `JoinAppend` | `COND(i = n + m, t, «join»(x, y, i)) = «join»(x, λj. COND(j = m, t, y(j)), i)`: t appended at n + m to x joined to y is x joined to y with t appended at m |
| `IntegralSplit` | `vec_integral⟨n + m⟩(g) = vec_integral⟨m⟩(λy. vec_integral⟨n⟩(λx. g(«join»(x, y))))` |
| `FubiniPlane` | F Lebesgue measurable in s, continuous in t, `(&1 + s ^ 2) * (&1 + t ^ 2) * \|F(s, t)\| ≤ C` `⇒ lebesgue_integral(λs. lebesgue_integral(λt. F(s, t))) = lebesgue_integral(λt. lebesgue_integral(λs. F(s, t)))` |
| `Fubini` | `«rapid»(n + m, g) ⇒ vec_integral⟨n + m⟩(g) = vec_integral⟨n⟩(λx. vec_integral⟨m⟩(λy. g(«join»(x, y))))` |
| `IntegralPermuteCoordinates` | `«rapid»(n, g) ∧ p ∈ symmetric_group({i \| i < n}) ⇒ vec_integral⟨n⟩(λx. g(λi. x(permutation_map(p, i)))) = vec_integral⟨n⟩(g)` — card |
| `IntegralTranslate` | `«rapid»(n, g) ∧ vec⟨n⟩(a) ⇒ vec_integral⟨n⟩(λx. g(x + a)) = vec_integral⟨n⟩(g)` — card |
| `IntegralLinearChange` | `«rapid»(n, g)`, L linear on ℝⁿ with `determinant(real_ring, n, matrix_of(n, L)) ≠ &0`: `vec_integral⟨n⟩(λx. g(L(x)) * \|determinant(real_ring, n, matrix_of(n, L))\|) = vec_integral⟨n⟩(g)` — card |

## The change of variables (change_of_variables.go)

| member | statement |
|---|---|
| `ChangeOfVariablesLocal` | for a diffeomorphism φ of U onto V, open, each `a ∈ U` has an open W ⊆ U about it where the change of variables holds for every continuous g with compact support in `image(φ, W)` — card |
| `ChangeOfVariables` | φ a diffeomorphism of U onto V, open, g continuous with `vec_compactly_supported_in⟨n⟩(V, g)` `⇒ vec_integral⟨n⟩(λx. COND(x ∈ U, g(φ(x)) * \|vec_jacobian_determinant⟨n⟩(φ, x)\|, &0)) = vec_integral⟨n⟩(g)` — card |
| `IntegralPartialZero` | g of class C¹ on ℝⁿ, `«rapid»(n, g) ∧ «rapid»(n, partial_derivative(g, j)) ∧ j < n ⇒ vec_integral⟨n⟩(partial_derivative(g, j)) = &0` — card |

## Radial integrals and the Gaussian (radial.go)

| member | statement |
|---|---|
| `PolarCoordinates` | g continuous on the plane, zero from radius R: `vec_integral⟨2⟩(g) = real_integral(λr. r * real_integral(λθ. g(«polar»(r, θ)), -π, π), &0, R)` — card |
| `EvenRadialIntegral` | ψ continuous on the nonnegative reals, zero from R: `vec_integral⟨2 * n + 2⟩(λy. ψ(⟪y, y⟫_(2 * n + 2))) = π ^ (n + 1) / &factorial(n) * real_integral(λs. ψ(s) * s ^ n, &0, R)` — card |
| `GaussianIntegral` | `vec_integral⟨n⟩(λx. exp(−Σ_{i<n} x(i)²)) = √π ^ n` — card |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
