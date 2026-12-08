# regular_point — local orders and pole filtrations at regular rational points

The local ring and powers of its maximal ideal define the integer order of a nonzero function. Rational points have residue field k, and the pole filtration at a regular rational point grows by at most one dimension a step. Relative pole-space criteria retain membership in a known global pole space, since orders at regular points alone do not detect singular-point regularity.

## Members

| Member | Statement |
|---|---|
| `PointLocalRingDef` | `point_local_ring`: ring_ops(A) → set(A) → set(A) → prod(set(A), set(A)) → set(A) |
| `RegularPointOrderDef` | `regular_point_order`: ring_ops(A) → set(A) → set(A) → prod(set(A), set(A)) → A → int |
| `RegularPointEvaluationDef` | `regular_point_evaluation`: ring_ops(A) → set(A) → set(A) → set(A) → prod(set(A), set(A)) → A → A |
| `SinglePointPoleSpaceDef` | `single_point_pole_space`: ring_ops(A) → set(A) → set(A) → prod(set(A), set(A)) → num → module_ops(A, A) |
| `RegularPointOrderAndFiltration` | At a regular rational point the order is a valuation, evaluation is a ring map onto k with kernel the maximal ideal, and the pole spaces L(nP) grow by at most one dimension a step, cut out by the order |
| `PointOrderImage` | a ring automorphism of a field keeps orders at points: the order of the image of g at the transported point is the order of g at the point |

## The residue field

Every function regular at a rational point differs from exactly one constant by a member of the maximal ideal; taking that constant is a ring map onto k.

| Member | Statement |
|---|---|
| `EvaluationAtRationalPoint` | At a rational point of two charts that are subrings of L holding k, the local ring has residue field k: evaluation is a ring map onto k, fixing k, with kernel the maximal ideal |
| `ClosedPointChartConstants` | Both ideals of a regular point are finitely generated in their charts, and each contains the chart's coordinate minus a constant |

## The order

At a regular rational point the local ring is the localization of the point's chart at an ideal that is rational and invertible there, so its maximal ideal is invertible, every nonzero function generates exactly one of its integer powers, and the exponent is a valuation (`subring_localization.OrderAtChartPoint`).

| Member | Statement |
|---|---|
| `OrderAtRegularPoint` | Every nonzero function generates exactly one integer power of the maximal ideal, the powers decrease strictly, and the exponent is a valuation |
| `RegularPointChart` | A regular rational point lies in a chart that is a subring holding k with fraction field L and finite principal colengths, where its ideal is rational and invertible |
| `OrderZeroAtNonzeroResidue` | A nonzero function of the local ring at P with nonzero residue has order zero at P |

## The pole filtration

L(nP) is the meet of the charts' (−n)-th powers of P's ideals; it grows by at most one dimension a step, the order at P cuts it out of L(mP), and its functions are regular at every other regular point.

| Member | Statement |
|---|---|
| `PoleSpaceCharts` | L(nP) is the meet of the two charts' (−n)-th signed powers of P's ideals |
| `RegularPointLocalRing` | At a regular point P's ideal is maximal and invertible in its chart, the local ring's maximal ideal is invertible, and P's signed powers lie in the same powers of that maximal ideal, which are fractional ideals there |
| `OrderReadsPowers` | A nonzero function lies in the j-th power of the maximal ideal exactly when j is at most its order |
| `CurveChartData` | The charts of a curve over the line are subrings holding the constants, each with the function field as its field of fractions and with finite principal colengths |
| `RegularPointDiscreteValuation` | At a regular point the order is a discrete valuation: the local ring is the functions of order at least zero, a member of the point's ideal outside its square has order one, and such a member exists |
| `DedekindPairRationalPointRegular` | On a Dedekind pair a rational point whose first ideal is not zero is regular |
| `DedekindPairChartData` | The charts of a Dedekind pair whose overlap has the field as its fraction field are subrings with that fraction field and finite principal colengths |
| `DedekindPairMaximalPoint` | Over an algebraically closed field of constants each nonzero maximal ideal of the first chart is the first ideal of a regular point |
| `DedekindPairZerosPolesFinite` | A nonzero function has nonzero order at only finitely many regular points of a Dedekind pair |
| `DedekindPairIntegrality` | Over an algebraically closed field of constants a nonzero function lies in both charts exactly when its order is nowhere negative |
| `DedekindPairInSubfield` | A Dedekind pair inside a subfield K is a Dedekind pair over the field restricted to K |
| `DedekindPairPoints` | On a Dedekind pair over an algebraically closed field the order at each regular point is a discrete valuation with a uniformizer, a nonzero function has finitely many zeros and poles, and it lies in both charts exactly when its order is nowhere negative |
| `DedekindPairInfinitelyManyPoints` | A Dedekind pair over an algebraically closed field, of finite type over k[t] with function field finite over k(t), has infinitely many regular points |
| `DedekindPairChartNotField` | The first chart of a Dedekind pair over an algebraically closed field, of finite type over k[t] with function field finite over k(t), is not a field |
| `DedekindPairPointIdeal` | At a regular point of a Dedekind pair inside a subfield K, the point's chart is a subring of L inside K and its ideal is a nonzero maximal ideal of that chart |
| `DedekindPairEmbedding` | A ring map of the function fields of two Dedekind pairs, fixing rings C₀ ⊇ k[t] and C₁ over which both pairs are unramified and mapping charts into charts, pulls each regular point back to a regular point, keeping orders, with finite fibres |
| `DedekindPairIdealOrderPositive` | At a regular point of a Dedekind pair a nonzero member of the point's ideal has positive order |
| `DedekindPairEmbeddingCofiniteImage` | For a ring map of function fields of two Dedekind pairs as in DedekindPairEmbedding, with the second pair's first chart of finite type over k[t] and its function field finite over k(t), all but finitely many regular points of the first pair are pullbacks of regular points of the second |
| `PoleFiltrationAtRegularPoint` | L(nP) grows by at most one dimension per step, is cut out by the order at P, and is regular at every other regular point |
| `PoleSpaceRegularElsewhere` | A function with poles only at P is regular at every other regular point |
| `PoleSpaceCutByLocalPower` | Within L(mP), a function lying in the (−n)-th power of the maximal ideal of the local ring at P whenever it is nonzero lies in L(nP) |
| `PoleSpaceCutByOrder` | Within L(mP), the functions that are zero or of order at least −n are L(nP) |

## Pole spaces at a regular point

The powers of the inverse of P as lattice pairs, the nested k-subspaces L(n) their sections form, their dimensions between n + 1 − g and n + 1, and the orders at P of what lies in them.

| Member | Statement |
|---|---|
| `PolePairDegree` | The n-th power of the inverse of a regular point is invertible of degree n |
| `PoleSpaceSubmodule` | Each pole space is a k-submodule of the function field |
| `PoleSpaceModule` | A pole space is a module over the constants |
| `PoleSpacesNested` | The pole spaces increase with the order of the pole |
| `SinglePointPoleFiltration` | The spaces of functions with poles of order at most n at a regular point start at the constants, add budgets under products, and grow by at most one dimension, the n-th having dimension between n + 1 - g and n + 1 |
| `PoleOrderBounds` | A nonzero function with poles of order at most n at P has order between -n and 0 there |
| `PoleOrderAdaptedBasis` | The pole space of order a has a finite k-basis of distinct orders between -a and 0 |
| `PoleProductBudget` | Poles of order at most m times poles of order at most l are poles of order at most m + l |
| `PolePowerBudget` | The n-th power of a function with poles of order at most b has poles of order at most n * b |
| `PoleBasisInField` | A basis of a pole space lies in the function field, misses zero, and is independent over k |
| `PolesHoldOne` | One lies in every pole space at a regular point |
| `PoleSpaceAdditive` | A pole space holds the constants, lies in the field, and holds the sums and differences of its members |
| `PoleStepOrder` | A section of L((n+1)P) outside L(nP) is nonzero of order exactly −(n + 1) at P |
| `PoleAtPointUnitElsewhere` | Over infinitely many constants, for l > 0 and a finite set of regular points holding P, some function has a pole of order one more than a multiple of l at P and order zero at the other points |

## Zeros of a section

Multiplication by a nonzero f with poles of order at most n at P maps N⁻¹ into the structure pair, and f · N⁻¹ stands in for the zero divisor of f, which f need not have on a model singular elsewhere: invertible of degree −n and inside the ideal of each zero of f off P, so f has at most n regular zeros off P.

| Member | Statement |
|---|---|
| `EvaluationZeroInIdeal` | At a regular point a member of the point's chart killed by evaluation lies in the point's ideal |
| `SectionZerosInside` | For a nonzero section f with poles at P, the pair f · N⁻¹ lies in the structure pair and in the ideal of every zero of f off P |
| `NonzeroSectionZeroCount` | A nonzero section with poles of order at most n at P has at most n regular zeros off P |
| `EvaluationZeroOrderPositive` | a nonzero function in the local ring vanishes at the point exactly when its order is at least one. |
| `AffineChartResidue` | At a regular point of chart zero the residue map restricts to a k-character of the chart with kernel the first point ideal. |
| `InverseCoordinateAtInfinity` | At a regular point outside the first chart, the inverse coordinate belongs to the local ring and has zero residue. |
| `AffineParameterEnvironment` | Regular functions at the free coordinates and a fixed scalar assignment at all later coordinates form one sequence of chart functions. At any regular point of chart zero the later evaluations are those scalars and the whole environment is residue-field valued. |
| `PinnedFormulaOnChart` | A projected tuple condition whose free entries are evaluations of regular functions is represented on the first chart by a ring formula in regular coordinates, with its scalar parameters supplied by constant functions. |

