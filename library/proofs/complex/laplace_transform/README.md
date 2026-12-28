# laplace_transform — the one-sided Laplace transform of a real function on the half-line, as a Lebesgue integral

The chapter holds the one-sided Laplace transform of a real function q, the integral of q(x)·exp(−z·x) over x ≥ 0 at a complex point z, read on the Lebesgue measure of the line. It is stated by two constants, as every integral of the corpus is: `laplace_integrable(q, z)` says that the integrand is Lebesgue integrable over the half-line, so that the integral converges absolutely, and `laplace_transform(q, z)` is the value of the integral. The integrand is set to zero on x < 0, and the integral is taken over the whole line. The transform has a meaning only where the integrability holds, and a statement about it carries that hypothesis or proves it.

Absolute convergence at a point z depends on the real part of z alone and passes to every point further to the right, so the points of convergence form a right half-plane, which may be empty or the whole plane, and on its interior the transform is holomorphic. The subject of the chapter is the transform of a nonnegative function, whose half-plane of convergence reaches as far to the left as the transform continues holomorphically along the real axis. `LaplacePositivity` states it: if a function g, holomorphic on an open set that contains every real point above u, equals the transform of a nonnegative function at the real points far to the right, then the integral converges on Re z > u, is holomorphic there, and equals g at the real points above u. The continuation is asked along the real axis alone, and g may have singularities off it.

## Definitions

| Member | Statement |
|---|---|
| `LaplaceIntegrableDef` | `laplace_integrable`: (real → real) → complex → bool |
| `LaplaceTransformDef` | `laplace_transform`: (real → real) → complex → complex |

## Members

| Member | Statement |
|---|---|
| `LaplacePositivity` | Let R be nonnegative on x ≥ 0, let g be holomorphic on an open set that contains every real point above u, and let the Laplace integral of R converge and equal g at the real points above some σ₀; then the integral converges at every z with Re z > u, is holomorphic there, and equals g at every real point above u. — card |
