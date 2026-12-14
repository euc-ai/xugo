# form_homotopy — the homotopy operator on Euclidean forms, integration along the time coordinate

The chapter builds the homotopy operator K on the smooth forms of
[vec_form](../vec_form/README.md) and proves the homotopy formula
between the two endpoint slices of a cylinder. It opens with the
definition, the theorem that K takes forms to forms, K's linearity (a
card) and the differentiation of K's values under the integral; it then
computes dω at a frame led by the time vector and the pullback along a
slice, and ends with the formula in positive input degree and in degree
zero.

The point `(x, t)` is encoded by appending t at coordinate n of an
n-vector. The homotopy operator inserts that time vector in the first
column, then the k input vectors with zero time component, and integrates
from 0 to 1. Thus `vec_form_homotopy⟨n⟩(U, k, ω)` has output degree k
and takes an input of degree k+1 in dimension n+1. This convention gives

$$
dK\omega + Kd\omega = j_1^{\ast} \omega - j_0^{\ast} \omega.
$$

The input form is defined on a set W holding the cylinder U×[0,1].
About each point of the open set U a closed ball lies in U, and the
cylinder over the ball is a compact tube inside W, so smooth parameter
integration is local in x and needs no compact-support assumption or
uniform global tube. In input degree zero the formula is
`Kdω = j₁*ω − j₀*ω`; there is no negative-degree form or dK term.

Pulling a form back along a smooth contraction and applying the
homotopy formula gives the Poincaré lemma: on a smoothly contractible
set every closed form of positive degree is exact and every closed
0-form is constant.

The `manifold/de_rham` chapter applies K in each chart of a cylinder
over a manifold, and [angular_form](../angular_form/README.md) applies
it to the curvature Pfaffian along an affine path of connections.

## Members

| Member | Statement |
|---|---|
| `HomotopyDef` | `vec_form_homotopy⟨n⟩(U, k, ω)`: integral of the first-slot time contraction |
| `HomotopyForm` | K takes smooth (k+1)-forms near U×[0,1] to smooth k-forms on U |
| `HomotopyLinear` | K is a homomorphism between the corresponding real form modules — card |
| `HomotopyPartialDerivative` | On U, ∂_r of K's value at a frame is the integral of ∂_r of its integrand |
| `ExteriorDerivativeTimeFrame` | dω at a frame with the time vector first: ∂ₙ on P's block minus the signed space partials at each omitted column |
| `PullbackAppend` | The pullback along y ↦ (y, c) reads ω at (x, c) on P cut to its n×k block |
| `HomotopyOperator` | dK + Kd = j₁* − j₀* in positive input degrees |
| `HomotopyOperatorZeroDegree` | Kd = j₁* − j₀* in input degree zero |
| `PoincareLemma` | On a smoothly contractible set of ℝⁿ every closed form of positive degree is exact and every closed 0-form is constant |
