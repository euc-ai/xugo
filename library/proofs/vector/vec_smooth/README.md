# vec_smooth — smooth functions on open sets of ℝⁿ: the partial derivative as a function, the classes Cᵏ, smooth maps, the Jacobian, diffeomorphisms and the inverse function theorem, local Lipschitz bounds, ordered partials and their Taylor estimate, bump functions and partitions of unity, integrals in a parameter and Hadamard's lemma, smooth matrix families

vec_derivative states derivatives as relations: `partial_derivative_at(f, j, c, d)`
says the number d is f's partial derivative at c along coordinate j. To
speak of a function all of whose derivatives exist, the derivative has to
be a function again, so this chapter names it: `partial_derivative(f, j)`
is ∂ⱼf, the d of the relation at each point where there is one
(PartialDerivativeDef), and where there is none an unspecified real.

A real function g on ℝⁿ is of class Cᵏ on a set U,
`vec_continuously_differentiable_on⟨n⟩(U, k, g)`, by recursion on k: class 0
is continuity at the points of U; class k + 1 asks continuity, every
partial derivative at every point of U, and each ∂ⱼg of class k. It is
smooth on U, `vec_smooth_on⟨n⟩(U, g)`, when it is of every class. A map
f of ℝⁿ is of class Cᵏ on U as a map with m coordinates,
`vec_continuously_differentiable_map_on⟨n, m⟩(U, k, f)`, when each of its
first m coordinates is, nothing being asked of its values; it is smooth
on U, `vec_smooth_map_on⟨n, m⟩(U, f)`, when it carries U into ℝᵐ and its
coordinates are smooth; a diffeomorphism of U
onto V, `vec_diffeomorphic_map⟨n⟩(U, V, f)`, is a smooth bijection with a
smooth inverse. The Jacobian matrix `vec_jacobian_matrix⟨n, m⟩(f, x)` holds
the partial derivatives ∂ⱼfᵢ(x), and `vec_jacobian_determinant⟨n⟩(f, x)` is
its determinant at `real_ring`. A function has compact support in U,
`vec_compactly_supported_in⟨n⟩(U, g)`, when it vanishes at every n-vector
off a compact subset of U.

ContinuouslyDifferentiablePartial reads class k + 1 of g down to its
partial derivatives: each ∂ⱼg is of class k, and at every point of U it is
g's partial derivative there. ContinuouslyDifferentiableFromPartials goes
back up: a function continuous on an open set U whose partial derivative
along j is, at each point of U, the value of a function D(j) of class k is
of class k + 1. Its ∂ⱼ agrees with D(j) on U, not necessarily off it, and
ContinuouslyDifferentiableCongruence carries class k across an agreement on
an open set; on a set that is not open a class reads the function's values
off the set, which is why the closures below ask U open.

The closures under a sum, a product and a composite are each an induction
on the class for all functions at once. At class k + 1 the sum, product or
chain rule gives the result, at each point of U, a partial derivative along
coordinate j built from the parts and their partial derivatives, a
combination D(j) that the induction, with the closures before it, puts in
class k, and ContinuouslyDifferentiableFromPartials concludes. A finite sum
is an induction on the number of terms instead, each step the sum of two
(ContinuouslyDifferentiableAdd).

A smooth function is smooth after composing with a function of one
variable that has derivatives of every order, stated as the corpus states
higher derivatives, a sequence D(0), D(1), … each the derivative of the one
before; reciprocals and square roots are instances. The inverse function
theorem comes from vector/inverse_function's, the inverse's Jacobian being
the inverse of the map's and so as smooth as the map. The bump functions
are built from one function of one variable, 0 up to 0 and $e^{-1/t}$ after,
and the partitions of unity from the bumps.

## The partial derivative as a function (partials.go)

| member | statement |
|---|---|
| `PartialDerivativeValue` | `partial_derivative_at(f, j, c, d) ⇒ partial_derivative(f, j, c) = d` |
| `PartialDerivativeLocal` | f = g at the n-vectors within r of c `⇒` the same partial derivatives at c along j < n |
| `PartialDerivativeOpenLocal` | Functions agreeing on an open set have the same partial derivatives at its points |
| `PartialDerivativeConst` | a constant has partial derivative 0: `partial_derivative_at(λx. k, j, c, &0)` |
| `PartialDerivativeAdd` | `partial_derivative_at(f, j, c, a) ∧ partial_derivative_at(g, j, c, b) ⇒ partial_derivative_at(λx. f(x) + g(x), j, c, a + b)` |
| `PartialDerivativeMul` | the same `⇒ partial_derivative_at(λx. f(x) * g(x), j, c, a * g(c) + f(c) * b)` |
| `PartialDerivativeScale` | `partial_derivative_at(g, j, c, d) ⇒ partial_derivative_at(λx. k * g(x), j, c, k * d)` |
| `PartialDerivativeProduct` | each h(i), i < N, has partial derivative D(i) at c `⇒` Π_{i<N} h(i) has Σ_{l<N} of the product with factor l replaced by D(l) |
| `PartialDerivativeSum` | each h(i), i < N, has partial derivative D(i) at c `⇒` the sum has Σ_{i<N} D(i) |
| `PartialDerivativeSetSum` | finite(s), each h(i), i ∈ s, has partial derivative D(i) at c `⇒` the sum over s has Σ_{i∈s} D(i) |
| `ContinuouslyDifferentiableDerivative` | `vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)`, U open, `x ∈ U ⇒ vec_derivative_at⟨n, m⟩(f, x, λu. λi. COND(i < m, ⟪λj. partial_derivative(λy. f(y)(i), j, x), u⟫_n, &0))` |
| `PartialDerivativeChain` | for f of class C¹ on U open, `vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)`, carrying U into V open, and g of class C¹ on V: `partial_derivative_at(λy. g(f(y)), j, x, Σ_{i<m} partial_derivative(g, i, f(x)) * partial_derivative(λy. f(y)(i), j, x))` |
| `PartialDerivativeComposeReal` | `partial_derivative_at(g, j, c, d) ∧ real_derivative_at(F, g(c), l) ⇒ partial_derivative_at(λx. F(g(x)), j, c, l * d)` |
| `PartialDerivativeSymmetric` | g of class C² on U open: `partial_derivative(partial_derivative(g, i), j, x) = partial_derivative(partial_derivative(g, j), i, x)` |

## The classes Cᵏ (classes.go)

| member | statement |
|---|---|
| `ContinuouslyDifferentiableMono` | `l ≤ k ∧ vec_continuously_differentiable_on⟨n⟩(U, k, g) ⇒ vec_continuously_differentiable_on⟨n⟩(U, l, g)` |
| `ContinuouslyDifferentiableSubset` | `V ⊆ U` and class k on U `⇒` class k on V |
| `ContinuouslyDifferentiableLocal` | g of class k on a set about each point of U `⇒ vec_continuously_differentiable_on⟨n⟩(U, k, g)` |
| `ContinuouslyDifferentiableCongruence` | on U open, g = h on U and g of class k `⇒` h of class k |
| `ContinuouslyDifferentiablePartial` | `vec_continuously_differentiable_on⟨n⟩(U, suc(k), g) ∧ j < n ⇒` ∂ⱼg of class k on U, and `partial_derivative_at(g, j, x, partial_derivative(g, j, x))` at every x ∈ U |
| `ContinuouslyDifferentiableFromPartials` | on U open, g continuous on U with `partial_derivative_at(g, j, x, D(j, x))` at every x ∈ U and each D(j), j < n, of class k `⇒ vec_continuously_differentiable_on⟨n⟩(U, suc(k), g)` |
| `ContinuouslyDifferentiableConst` | `U ⊆ {u \| vec⟨n⟩(u)} ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, λx. c)` |
| `ContinuouslyDifferentiableAdd` | on U open, g and h of class k `⇒` g + h of class k |
| `ContinuouslyDifferentiableSum` | on U open, each h(i), i < N, of class k `⇒` `λx. Σ_{i<N} h(i)(x)` of class k |
| `ContinuouslyDifferentiableMul` | on U open, g and h of class k `⇒` g·h of class k |
| `ContinuouslyDifferentiableCompose` | `vec_continuously_differentiable_map_on⟨n, m⟩(U, k, f)`, U open, carrying U into V open, g of class k on V `⇒` g ∘ f of class k on U |
| `ContinuouslyDifferentiableComposeReal` | D(i + 1) the derivative of D(i) on a set s holding g(U), g of class k on U open `⇒ vec_continuously_differentiable_on⟨n⟩(U, k, λx. D(0)(g(x)))` |

## Local Lipschitz bounds (lipschitz.go)

| member | statement |
|---|---|
| `CompactJacobianBound` | on compact K inside a set where a map is C¹, the Jacobian action is uniformly bounded in operator norm |
| `ContinuouslyDifferentiableLocallyLipschitz` | a C¹ map on an open subset of ℝⁿ is Lipschitz on a sufficiently small open neighborhood of each point |

On a closed ball about the point inside the domain the Jacobian
action is bounded (`CompactJacobianBound`), and the mean value
inequality along segments of the ball turns that bound into a
Lipschitz constant. This is the bridge from the smooth classes to
local Lipschitz image theorems.

## Smooth functions (smooth.go and coordinate_swap.go)

| member | statement |
|---|---|
| `SmoothConst` | `U ⊆ {u \| vec⟨n⟩(u)} ⇒ vec_smooth_on⟨n⟩(U, λx. c)` |
| `SmoothCoordinate` | `U ⊆ {u \| vec⟨n⟩(u)} ⇒ vec_smooth_on⟨n⟩(U, λx. x(i))` |
| `SmoothCoordinateBlock` | On any subset of ℝⁿ, reading m coordinates starting at k with zero padding gives a smooth map into ℝᵐ. |
| `CoordinateSwap` | exchanging two active coordinates is a smooth linear involution with itself as derivative |
| `SmoothAdd`, `SmoothMul`, `SmoothSub` | on U open, g and h smooth `⇒` g + h, g·h, g − h smooth |
| `SmoothSum` | on U open, each h(i), i < N, smooth `⇒` their sum smooth |
| `SmoothSetSum` | on U open, each h(i), i in a finite s, smooth `⇒` `λx. Σ_{i∈s} h(i)(x)` smooth |
| `SmoothProduct` | on U open, each h(i), i < N, smooth `⇒` their product `λx. Π_{i<N} h(i)(x)` smooth |
| `SmoothCongruence` | U open, `g(x) = h(x)` on U, `vec_smooth_on⟨n⟩(U, g) ⇒ vec_smooth_on⟨n⟩(U, h)` |
| `SmoothCompose` | `vec_smooth_map_on⟨n, m⟩(U, f)` carrying U into V, g smooth on V, U and V open `⇒ vec_smooth_on⟨n⟩(U, λx. g(f(x)))` |
| `SmoothMapCompose` | the same for maps: `vec_smooth_map_on⟨n, k⟩(U, h ∘ f)` |
| `SmoothMapConcat` | Smooth maps on the same set into ℝᵐ and ℝⁿ give a smooth map into ℝᵐ⁺ⁿ by joining their coordinates. |
| `SmoothComposeReal` | D(i + 1) the derivative of D(i) on a set s of ℝ holding g(U), g smooth on U open `⇒ vec_smooth_on⟨n⟩(U, λx. D(0)(g(x)))` |
| `SmoothReciprocal` | g smooth without zeros on U open `⇒ vec_smooth_on⟨n⟩(U, λx. &1 / g(x))` |
| `SmoothSqrt` | g smooth and positive on U open `⇒ vec_smooth_on⟨n⟩(U, λx. real_sqrt(g(x)))` — card |
| `SmoothSubset` | `V ⊆ U ∧ vec_smooth_on⟨n⟩(U, g) ⇒ vec_smooth_on⟨n⟩(V, g)` |
| `SmoothLocal` | each point of U in a set V with g smooth on V `⇒ vec_smooth_on⟨n⟩(U, g)` |
| `VecSmoothMapSubset` | `V ⊆ U ∧ vec_smooth_map_on⟨n, m⟩(U, f) ⇒ vec_smooth_map_on⟨n, m⟩(V, f)` |
| `VecSmoothMapCongruence` | U open, `f(x) = g(x)` on U, `vec_smooth_map_on⟨n, m⟩(U, f) ⇒ vec_smooth_map_on⟨n, m⟩(U, g)` |
| `VecSmoothMapLocal` | each point of U in a set V with f smooth on V `⇒ vec_smooth_map_on⟨n, m⟩(U, f)` |
| `SmoothOnContinuous` | `vec_smooth_on⟨n⟩(U, g) ⇒ continuous_map(subtopology(euclidean_topology(n), U), real_topology, g)` |
| `VecSmoothMapContinuous` | `vec_smooth_map_on⟨n, m⟩(U, F) ⇒ continuous_map(subtopology(euclidean_topology(n), U), euclidean_topology(m), F)` |
| `SmoothMapContinuous` | `vec_smooth_map_on⟨m, n⟩({x \| vec⟨m⟩(x)}, F) ⇒ continuous_map(euclidean_topology(m), euclidean_topology(n), F)` — a map smooth on all of ℝᵐ is continuous |
| `VecSmoothMapClassOne` | `vec_smooth_map_on⟨n, m⟩(U, f) ⇒ vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)` |
| `SmoothPartial` | `vec_smooth_on⟨n⟩(U, g) ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, partial_derivative(g, j))`, and it is the partial derivative at every point of U |
| `LinearSmoothMap` | L linear, carrying ℝⁿ into ℝᵐ, `U ⊆ {u \| vec⟨n⟩(u)} ⇒ vec_smooth_map_on⟨n, m⟩(U, L)` with `vec_jacobian_matrix⟨n, m⟩(L, x) = matrix_of(n, L)` on U |
| `LinearCoordinatePartial` | `vec_linear(L) ⇒ partial_derivative_at(λx. L(x)(i), j, c, L(basis_vector(j))(i))` at every c |

## Ordered partial derivatives (ordered_partials.go, ordered_partial_bound.go, line.go, ordered_partial_slopes.go, ordered_partial_taylor.go)

An ordered partial of order k is ∂_{w(k−1)} ⋯ ∂_{w(0)} g for a word w
of indices, `ordered_partial_derivative(g, k, w)`
(OrderedPartialDerivativeDef), by recursion on k: order 0 is g, and
order k + 1 is the partial along w(k) of order k. A word is a total
function num → num, and only its first k letters are read. For g
smooth on U the ordered partials along letters below n are smooth on
U. Over a compact set finitely many words matter, so a family
determined by its words' first k letters shares one bound. The
derivative along a segment is the sum of the coordinate partials times
the direction, which bounds the slope of each order-k partial by n‖w‖
times a bound at order k + 1. Applied order by order
(`real_taylor.RealSegmentTowerBound`) this is the Taylor estimate: when
the partials of positive order below q vanish at one endpoint, the
increment of the function on a convex set is of order ‖x − y‖^q.
Sard's theorem (`vec_critical_point`) reads it on the flattest stratum
of a map.

| member | statement |
|---|---|
| `OrderedPartialDerivativeDef` | `ordered_partial_derivative(g, 0, w) = g` and `ordered_partial_derivative(g, k + 1, w) = partial_derivative(ordered_partial_derivative(g, k, w), w(k))` |
| `OrderedPartialTower` | `ordered_partial_derivative(g, k, w)` depends on w's first k letters alone, and for g smooth on U it is smooth on U when those letters are below n |
| `PrefixFamilyCompactBound` | Functions indexed by words, each determined by its first k letters and continuous on U when those letters are below n, share one bound on a compact K ⊆ U |
| `ScalarDerivativeAlongLine` | For g of class C¹ on an open U, the derivative of g along a line inside U is the sum of the coordinate partials times the direction coordinates |
| `OrderedPartialSegmentSlopes` | For g smooth on an open U, a bound b at x + t • w on the ordered partials of order k + 1 along letters below n bounds the line derivative of the order-k partial by n‖w‖b |
| `OrderedPartialTaylorBound` | If f's coordinates are smooth on an open U and their order-q ordered partials are bounded on a convex K ⊆ U, then ‖f(y) − f(x)‖ ≤ C‖y − x‖^q on K whenever the partials of positive order below q vanish at x |

## The Jacobian and diffeomorphisms (jacobian.go and inverse.go)

| member | statement |
|---|---|
| `JacobianDerivative` | `vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)`, U open, `x ∈ U ⇒ vec_derivative_at⟨n, m⟩(f, x, matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, x)))` |
| `JacobianChain` | f of class C¹ on U open as a map with m coordinates, carrying U into V open, and h of class C¹ on V as a map with k coordinates: `vec_jacobian_matrix⟨n, k⟩(h ∘ f, x) = matrix_mul(m, vec_jacobian_matrix⟨m, k⟩(h, f(x)), vec_jacobian_matrix⟨n, m⟩(f, x))` |
| `JacobianMatrixOver` | `matrix_over(real_ring, n, vec_jacobian_matrix⟨n, n⟩(f, x))` |
| `JacobianIsMatrix` | `matrix⟨m, n⟩(vec_jacobian_matrix⟨n, m⟩(f, x))`: the entries outside the active m × n block are zero |
| `JacobianOpenLocal` | Maps agreeing on an open set have the same Jacobian matrix at its points |
| `JacobianConvexLocal` | Maps of class C¹ on an open U that agree on a convex C have Jacobians at x ∈ U ∩ C that agree on every difference u − v of n-vectors of C |
| `JacobianDeterminantChain` | the hypotheses of `JacobianChain` at n = m = k: `vec_jacobian_determinant⟨n⟩(h ∘ f, x) = vec_jacobian_determinant⟨n⟩(h, f(x)) * vec_jacobian_determinant⟨n⟩(f, x)` |
| `DiffeomorphismJacobianNonzero` | `vec_diffeomorphic_map⟨n⟩(U, V, f)`, U and V open, `x ∈ U ⇒ vec_jacobian_determinant⟨n⟩(f, x) ≠ &0` — card |
| `DiffeomorphismInverse` | A diffeomorphism `f : U → V` has a diffeomorphic inverse `g : V → U`, with `g(f(x)) = x` on U and `f(g(y)) = y` on V |
| `SmoothInverseFunction` | `vec_smooth_map_on⟨n, n⟩(U, f)`, U open, `a ∈ U`, `vec_jacobian_determinant⟨n⟩(f, a) ≠ &0 ⇒ ∃V W.` open, `a ∈ V ⊆ U ∧ vec_diffeomorphic_map⟨n⟩(V, W, f)` |

## Bump functions (bump.go)

| member | statement |
|---|---|
| `FlatFunctionSmooth` | t ↦ 0 for t ≤ 0, exp(−1/t) for t > 0, has a derivative D(k + 1) of each D(k) at every real |
| `SmoothStep` | `a < b ⇒ ∃ρ.` between 0 and 1, 1 up to a, 0 from b, and `vec_smooth_on⟨n⟩(U, λx. ρ(g(x)))` for every g smooth on an open U of ℝⁿ |
| `BumpFunction` | `&0 < r ∧ r < R ⇒ ∃φ.` smooth on ℝⁿ, between 0 and 1, 1 within r of c and 0 from R |

The step is e(b − t)/(e(b − t) + e(t − a)) with e the flat function, a
quotient by a sum that has no zero; the bump about c is the step from r²
to R² read at ‖x − c‖².

## Partitions of unity (partition.go)

On a compact set K covered by open sets, the open balls of radius R(x)
about the points x of K cover K, so finitely many do, about Y(0), …,
Y(N − 1); the bump Φ(Y(i)) is 1 on the i-th ball and supported in a member
of the cover. With P(i) = Π_{j<i}(1 − Φ(Y(j))) the telescoping product,
the pieces ψ(i) = Φ(Y(i))·P(i) add up to 1 − P(N), at most 1 everywhere
and 1 on K, where some bump is 1. Nothing is divided by the sum of the
bumps, which vanishes off K; the step that makes each bump divides, by a
denominator without zeros.

On the union U of two open sets V and W the same telescope runs along a
compact exhaustion K(0), K(1), … of U: at each level a pair partition
subordinate to V and W sums to 1 on K(j), the product P(j) of the
complements of the pairs below j vanishes on K(m) for m < j, and so the
two sums of the terms are locally finite in U and smooth there
(`SmoothLocallyFiniteSum`). The partition is smooth on all of U and sums
to 1 there. Its two supports are closed relative to U and lie in V and in
W; they need not be compact or closed in ℝⁿ. This is the support condition
used to extend forms by zero across an open-cover overlap.

| member | statement |
|---|---|
| `CompactlySupportedSum` | each h(i), i < N, with compact support in U `⇒` their sum has compact support in U |
| `CompactlySupportedMul` | `vec_compactly_supported_in⟨n⟩(U, g) ⇒ vec_compactly_supported_in⟨n⟩(U, λx. g(x) * h(x))` |
| `SmoothTelescopingProduct` | f(j), j < N, smooth on U open with values in ⟦0, 1⟧ `⇒` each P(j) = `Π_{k<j} (&1 - f(k)(x))`, j ≤ N, smooth on U and nonnegative, `Σ_{j<N} f(j)(x) * P(j, x) = &1 - P(N, x)`, and P(N) = 0 where some f(m), m < N, is 1 |
| `SmoothPartitionOfUnity` | K compact, covered by open sets c `⇒ ∃N ψ.` each ψ(i) smooth, nonnegative, with compact support in a member of c, `Σ_{i<N} ψ(i)(x) ≤ &1` everywhere and `= &1` on K |
| `SmoothPartitionOfUnityPair` | K compact, V and W open, `K ⊆ V ∪ W ⇒ ∃α β.` smooth on ℝⁿ, nonnegative, with compact support in V and in W, `α(x) + β(x) ≤ &1` everywhere and `= &1` on K |
| `SmoothLocallyFiniteSum` | each h(j) smooth on U open and with compact support in V, all but finitely many vanishing on an open set about each point of U `⇒ ∃g.` g is their sum, smooth on U, its support closed in U inside V |
| `SmoothPartitionOfUnityOpen` | two open sets covering U admit a nonnegative smooth partition whose relative supports lie in the respective sets |

## Integrals in a parameter and Hadamard's lemma (parameter_integral.go)

| member | statement |
|---|---|
| `SliceHasIntegral` | U open, W holding the slices over U, G continuous at the points of W, `y ∈ U ⇒` t ↦ G(«append»(y, t)) has its integral over ⟦0, 1⟧ |
| `PartialDerivativeUnderIntegral` | H of class C¹ on W holding every `«append»(y, t)` with y ∈ U open, t ∈ ⟦0, 1⟧, `j < n`, `x ∈ U ⇒` the integral over ⟦0, 1⟧ has the integral of ∂ⱼH for its partial derivative at x |
| `SmoothParameterIntegral` | the same with H smooth `⇒ vec_smooth_on⟨n⟩(U, λy. real_integral(λt. H(«append»(y, t)), &0, &1))` |
| `ParameterIntegralContinuous` | U open, W holding every `«append»(y, t)` with y ∈ U and t ∈ ⟦0, 1⟧, H of class C⁰ on W `⇒ vec_continuously_differentiable_on⟨n⟩(U, 0, λy. real_integral(λt. H(«append»(y, t)), &0, &1))` |
| `Hadamard` | U open and convex, `a ∈ U`, g smooth on U `⇒ ∃h.` each h(j) smooth with `h(j)(a) = partial_derivative(g, j, a)` and `g(x) = g(a) + Σ_{j<n} (x(j) - a(j)) * h(j)(x)` on U — card |
| `TimeLineDerivative` | At a point (x, t) of W, a function of class 1 on W has the derivative ∂ₙ along the time line at t |
| `TimeLineNewtonLeibniz` | A function of class 1 on a set holding {x} × [0, 1] changes along the time line by the integral of ∂ₙ |

## Matrix families (matrix.go)

The determinant and adjugate entries are polynomials in the active matrix
entries, and a determinant is differentiated one column at a time. A nowhere-zero determinant makes the cofactor inverse smooth by
`SmoothReciprocal`. The size is fixed and entries outside the active block
are not read; inactive entries of the adjugate and inverse are constant zero.

| Member | Statement |
|---|---|
| `SmoothDeterminant` | A matrix family with smooth active entries has smooth determinant |
| `PartialDerivativeDeterminant` | entries with partial derivatives D at x `⇒` ∂ det = Σ over columns l of the determinant with column l replaced by D's |
| `SmoothAdjugate` | Every entry of its adjugate is smooth |
| `SmoothMatrixInverse` | Every entry of the cofactor inverse is smooth where the determinant is nowhere zero |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
