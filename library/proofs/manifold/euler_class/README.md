# euler_class — the real Euler class of the tangent bundle and the Gauss–Bonnet–Chern theorem

For an oriented smooth manifold of dimension n, the Euler form of a Riemannian metric represents a class in ordinary real de Rham cohomology of degree n. The class is independent of the metric. On the complement of the zero section it pulls back to zero, so it obstructs a nowhere-zero smooth vector field. These statements allow noncompact manifolds.

On a compact oriented manifold, integrating a representative gives the Euler number. The diagonal construction and its trace identify this number with the alternating sum of the de Rham Betti numbers. [Euler comparison](../de_rham_comparison/README.md) gives the corresponding formula for singular homology.

## Definitions

| Member | Constant |
|---|---|
| `EulerClassDef` | `tangent_euler_class(M)`, the coset of the Euler form for a chosen metric |
| `EulerNumberDef` | `tangent_euler_number(M)`, integration on that coset |

## The class and its representatives

The [Riemannian chapter](../riemannian/README.md) constructs the normalized curvature Pfaffian in positive orthonormal frames. Interpolating metrics compares the two forms on the ends of a cylinder using the pullback of the tangent bundle. In odd dimension the Pfaffian vanishes. In dimension zero the empty Pfaffian is one.

| Member | Statement |
|---|---|
| `EulerMetricIndependent` | Two metrics on an even-dimensional oriented manifold give the same Euler class — card |
| `EulerClassRepresentative` | Every metric represents the chosen class in every dimension — card |
| `EulerClassIn` | The class belongs to the top de Rham cohomology module — card |
| `EulerClassOdd` | The real Euler class vanishes in odd dimension — card |
| `EulerClassZeroDimension` | In dimension zero the unit represents the Euler class — card |
| `EulerClassNaturality` | An orientation-preserving diffeomorphism pulls the target Euler class back to the source Euler class — card |
| `EulerClassOrientationReversal` | Reflecting the orientation in positive dimension negates the class — card |

## Zero section, diagonal and vector fields

In positive even dimension the [tangent Thom form](../thom_form/README.md) restricts to the Euler form on the zero section. Transport to a diagonal neighbourhood gives the same identity on a compact manifold. On the punctured tangent bundle the negative angular form is a primitive of the pulled-back Euler form. A section there pulls this vanishing back to the base.

| Member | Statement |
|---|---|
| `EulerClassZeroSection` | The zero section pulls the ordinary class of the tangent Thom form back to the Euler class in positive even dimension — card |
| `EulerClassDiagonal` | A compact oriented manifold of positive even dimension admits a diagonal form whose class pulls back to its Euler class — card |
| `EulerClassPuncturedPullback` | The Euler class vanishes after pullback to the punctured tangent bundle — card |
| `EulerClassNowhereZeroSection` | A nowhere-zero smooth tangent field forces the class to vanish — card |

## The Euler number and Gauss–Bonnet–Chern

Compactness makes every representative compactly supported. In positive dimension Stokes kills the integral of a coboundary. In degree zero two representatives of the same class agree. The integral therefore depends only on the class. In odd dimension Poincaré duality pairs complementary Betti numbers with opposite signs.

| Member | Statement |
|---|---|
| `EulerNumberRepresentative` | Every representative of the Euler class integrates to the Euler number — card |
| `EulerNumberMetricIndependent` | The Euler form of every metric integrates to the Euler number — card |
| `GaussBonnetChernZero` | The zero-dimensional Euler integral counts the points — card |
| `GaussBonnetChern` | In even dimension the Euler-form integral equals the de Rham Euler characteristic — card |
| `TopologicalGaussBonnetChern` | In even dimension the Euler-form integral equals the topological Euler characteristic — card |
| `EulerNumberEulerCharacteristic` | In every dimension the Euler number equals the de Rham Euler characteristic — card |
| `EulerCharacteristicNowhereZeroField` | A nowhere-zero smooth field forces both Euler characteristics to vanish — card |
