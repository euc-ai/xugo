# curve_degree — the degree of an invertible pair on a curve finite over the projective line, divisors of points, and Pic⁰

On a curve finite over the projective line (scheme/algebraic_curve), the
degree of an invertible pair is deg M = χ(M) − χ(O). It is unchanged
by scaling and isomorphism, and twisting at a regular point raises it by
one, each chart and the overlap gaining the point's colength. A nonzero
section a puts a · O inside M, and the three chart quotients of M by it
force deg M ≥ 0, with M = a · O at degree zero and M = a · O(P) for a
regular point P at degree one. Additivity over products compares M and
O with their common subpair K = M ∩ O, then multiplies both inclusions
by N, which keeps the chart and overlap quotient dimensions. A divisor
is an integer multiplicity at finitely many regular points — a point is
its ideal pair, so a divisor is a function on pairs of subsets of L —
and its pair O(D) is the product of the powers $P^{-D(P)}$, a fold over
the support that does not depend on an order because the invertible
pairs commute. Rational points that are not regular, such as a cusp,
carry no multiplicity: their ideals are not invertible, so a twist
there leaves the invertible pairs and P · P⁻¹ is not O.

## Members

### The degree

| Member | Statement |
|---|---|
| `CurveDegreeDef` | `curve_degree(field_ring(L), k, A₀, A₁, A₀₁, M)`: deg M = χ(M) − χ(O) |
| `DegreeStructure` | deg O = 0 |
| `DegreeScale` | a nonzero multiple of an invertible pair has its degree |
| `DegreeIso` | a pair isomorphic to an invertible pair has its degree |
| `DegreeTwist` | twisting an invertible pair at a regular point raises its degree by one |
| `RegularPointDegree` | a regular point and its inverse are invertible, the point of degree −1 and its inverse of degree 1 |
| `PairPowerDegree` | the n-th power of an invertible pair is invertible, of n times its degree |
| `SectionChartQuotients` | a nonzero section a of an invertible pair M puts a · O inside M chart by chart with finite quotients, and their dimensions measure the degree: deg M = d₀ + d₁ − d₀₁, with d₀₁ at most d₀ and at most d₁ |
| `SectionDegreeNonneg` | an invertible pair with a nonzero section has degree at least zero |
| `DegreeZeroSectionTrivial` | an invertible pair of degree zero with a nonzero section a is a · O |
| `EqualDegreeScale` | a nonzero scalar inclusion of invertible pairs of equal degree is equality |
| `LargeDegreeHasSection` | an invertible pair of degree at least g has a nonzero section |
| `ProductQuotientDimensions` | for invertible pairs M and N and a lattice subpair K of M with finite chart quotients, multiplying by N keeps the chart and overlap quotients finite and their dimensions |
| `DegreeAdditive` | deg(M · N) = deg M + deg N for invertible pairs |
| `DegreeInverse` | deg M⁻¹ = −deg M |
| `InvertibleInsidePointsDegree` | an invertible pair inside the structure pair and inside a finite set S of regular points has degree at most −card(S) |
| `DegreeOneSectionIsPoint` | an invertible pair of degree one with a nonzero section a is a · O(P) for a regular point P — card |
| `RiemannRochEuler` | χ(M) = deg M + 1 − g |
| `NegativeDegreeNoSections` | an invertible pair of negative degree has no sections: ℓ(X) = 0 |

### Divisors

| Member | Statement |
|---|---|
| `CurveDivisorDef` | `curve_divisor(field_ring(L), k, A₀, A₁, A₀₁, D)`: integer multiplicities, nonzero at finitely many pairs and only at regular points |
| `CurveDivisorDegreeDef` | `curve_divisor_degree(D)`: deg D, the sum of the multiplicities over the support |
| `CurveDivisorDegreeIntDegree` | the degree of a divisor is the degree `int_degree` of its multiplicities as an integer function |
| `CurveDivisorPairDef` | `curve_divisor_pair(field_ring(L), A₀, A₁, A₀₁, D)`: O(D), the product of the powers $P^{-D(P)}$ over the support |
| `DivisorFoldRecursion` | the fold of D's steps over a finite set of pairs starts at O, a new pair applies its step, and every such fold is invertible |
| `DivisorLatticeInvertible` | O(D) is an invertible pair |
| `DivisorLatticeProduct` | for D with finite support at invertible pairs, O(D) is invertible and is the product over the support of the powers $P^{-D(P)}$ |
| `DivisorLatticeDegree` | deg O(D) = deg D |
| `DivisorLatticeAdd` | D + E is a divisor and O(D + E) = O(D) · O(E) |
| `DivisorLatticePoint` | the divisor n · P has degree n, and O(P) is the twist of O at P, O(−P) = P |
| `PrincipalDivisorDegree` | a divisor whose pair is a nonzero multiple of O has degree zero |

### Pic⁰

Being a nonzero multiple is an equivalence on the invertible pairs, and
its classes are the pairs up to isomorphism. Pic⁰ is the quotient of
the invertible pairs of degree zero by it — relations/equivalence's
`quotient_on` — and an abelian group under the product of classes; a
regular base point E sends a regular point P to the class of O(P − E).

| Member | Statement |
|---|---|
| `curvePairMultipleDef` | `curve_pair_multiple(L, M, N)` ⇔ N = a · M for a nonzero a of the field |
| `CurvePairClassDef` | `curve_pair_class(L, M)`: the class of M under curve_pair_multiple, its nonzero multiples |
| `CurveClassMulDef` | `curve_class_mul(L, A₀, A₁, X, Y)`: the products of members of two classes |
| `CurveClassInverseDef` | `curve_class_inverse(L, A₀, A₁, X)`: the inverses of the members of a class |
| `CurvePicZeroDef` | `curve_pic_zero(L, k, A₀, A₁, A₀₁)`: the quotient of the invertible pairs of degree zero by curve_pair_multiple |
| `CurvePicGroupDef` | `curve_pic_group(R, A₀, A₁, A₀₁)`: the classes of the invertible pairs as a group record, with the product and the inverse of classes |
| `CurvePicZeroGroupDef` | `curve_pic_zero_group(R, k, A₀, A₁, A₀₁)`: Pic⁰ as a group record — unit the class of the structure pair, carrier curve_pic_zero |
| `CurvePointClassDef` | `curve_point_class(L, A₀, A₁, E, P)`: the class of E(P) = O(P − E) |
| `CurveClassDegreeDef` | `curve_class_degree(L, k, A₀, A₁, A₀₁, X)`: the degree of a member of the class X, chosen |
| `PairMultipleEquivalenceOn` | being a nonzero multiple is an equivalence on the invertible pairs |
| `PairMultipleInvertible` | a nonzero multiple of an invertible pair is invertible |
| `InPicZero` | the members of Pic⁰ are exactly the classes of the invertible pairs of degree zero |
| `InPairClass` | membership in the class of a pair is scaling by a nonzero scalar |
| `PairClassEqIff` | two invertible pairs have one class iff one is a nonzero multiple of the other |
| `PairClassEqByInclusion` | two invertible pairs of one degree have one class iff a nonzero scalar carries each chart of the first into the second |
| `PairClassMul` | class(M) · class(N) = class(M · N) |
| `PairClassPow` | the class of a natural power of an invertible pair is the same power of its class |
| `PairClassInverse` | class(M)⁻¹ = class(M⁻¹) |
| `PicZeroGroupOn` | the record curve_pic_zero_group is a group: Pic⁰ under the product of classes, unit the class of (A₀, A₁) |
| `PicZeroAbelian` | the record curve_pic_zero_group is an abelian group |
| `PointClassDegreeZero` | for regular E and P, O(P − E) is invertible of degree zero and its class lies in Pic⁰ |
| `QuotientClassInPicZero` | for invertible I and J of one degree, the class of the twist J(I) = I⁻¹ · J lies in Pic⁰ |
| `PointClassQuotientsCleared` | for invertible P, Q, D, E and W, the class O(P − Q) of the twist Q(P) is the class of the twist W(D) times the n-th power of the class of W(E) in Pic⁰ iff Q · (D · Eⁿ) and P · (W · Wⁿ) have one class |
| `PicZeroImage` | Pic⁰ is the set of classes of the invertible pairs of degree zero |
| `PairClassHomomorphism` | For two biaffine charts with their overlap in the field, passing to classes is a homomorphism of the group of invertible pairs onto the Picard group: no curve, and no degree, is needed |
| `PicGroups` | The classes of invertible pairs form an abelian group, those of degree zero an abelian subgroup |
| `ClassDegree` | the degree of a class of invertible pairs is the degree of any of its members |
| `ClassDegreeHomomorphism` | on a curve over the line the degree of classes is a homomorphism from the Picard group to the integers, sending the class of a pair to its degree, with kernel Pic⁰ |
| `PairClassImage` | A ring endomorphism of the field keeping its nonzero elements carries the class of a pair to the class of the transported pair |
| `LargeDegreeImageNonneg` | A map keeping nonzero elements nonzero carries an invertible pair of degree at least the genus, with invertible transport, to a pair of nonnegative degree |
| `ChartAutomorphismAction` | A chart automorphism of a curve over the line acts by transport on the invertible pairs, on their classes and on the classes of degree zero by automorphisms, keeping invertibility and the degree and carrying the class of a pair to the class of its image |
| `DivisorPairImage` | a chart automorphism carries the pair of a divisor to the pair of the divisor carried along it |
| `TorsionInPicZero` | A class of pairs whose n-th power is trivial, for n positive, has degree zero |
| `TrivialClassIffSection` | a pair of degree zero has the class of the structure pair iff a nonzero function lies in both its chart modules |
| `IntegralInverseOfLargeDegree` | the class of the inverse of an invertible pair of degree at least g holds an integral pair, of the opposite degree |
| `DegreeZeroIntegralRepresentative` | at a regular point Q, a class of degree zero is the class of the twist of Q^g by J, J⁻¹ · Q^g, for an integral pair J of degree −g |

### Comparing classes of point products

The classes of two products of regular points, along lists of one length,
are compared by a section of a pole pair of bounded weight; written in a
finite basis, its coordinates are new parameters, and when the points'
ideals and residues are polynomial in parameters the comparison is a ring
formula over the constants.

| Member | Statement |
|---|---|
| `RegularPointIdeals` | the charts of a regular point are ideals of A₀ and A₁ inside them |
| `PointProductInvertible` | a product of regular points along a list is invertible, its charts inside A₀ and A₁, of degree minus the length of the list |
| `PointProductResidues` | at regular points with rational residues, the residue product v along a list lies in the first chart of the point product and v·A₀ inside it; the inverse residue product, w·v for w = inv(t)² to the length, does so in the second chart; both are nonzero |
| `PairProductCharts` | the charts of a product of pairs along a list are the products of their charts |
| `ProductClassCleared` | two products of regular points with rational residues have one class iff a nonzero u ∈ A₀ with w·u ∈ A₁ carries the charts of the first into those of the second scaled by the residue products |
| `ProductModulus` | a polynomial whose value at t is the residue product along both lists is nonzero and carries A₀ into the scaled first chart of the second product, and likewise at inv(t) in the second charts |
| `ProductClassInBasis` | in a basis E over k of the sections u of A₀ with w·u in A₁, the class comparison asks for coefficients on E in k, not all zero, whose combination carries the charts |
| `ParametricClassEqualityDefinable` | for points whose chart ideals are spanned by polynomial values in parameters θ and whose residues are polynomial in θ, the class comparison at θ is an extension of θ by the coordinates of a section passing a test D, local below some m and defined over k by a ring formula |

