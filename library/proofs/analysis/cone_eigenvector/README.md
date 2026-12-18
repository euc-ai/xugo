# cone_eigenvector — eigenvectors of positive homogeneous maps

A closed cone C of nonnegative functions on A, with coordinate bounds f(a) ≤ k(a)·f(u), that holds the translates of its functions by a commutative monoid M has a common normalized eigenvector: a function q of C with q(u) = 1, multiplicative on M, and with q(x) ≥ r for every threshold r that the given input p reaches as rⁿ ≤ p(xⁿ) infinitely often. The chapter works in the topology of pointwise convergence, where the normalized slice {q ∈ C | q(u) = 1} is compact.

The proof runs in stages. For one translation τ and one threshold b > 0, the cone recurrence S(n+1) = p + S(n)∘τ / b has partial sums in C; normalized, they give an upper comparison q∘τ ≤ b·q when their masses S(n, u) stay bounded and a lower comparison b·q ≤ q∘τ when the masses grow without bound, compactness removing the approximation errors. So every translation is comparable with every threshold, and a threshold reached infinitely often along an orbit is a lower comparison. For all translations at once, the sets where a comparison holds are closed invariant cones, since the translations commute; the invariant subcones refining the comparisons have the finite intersection property on the compact slice, so one normalized function is comparable with every translation at every threshold. Comparability with every threshold makes it multiplicative on M, and starting from the subcone that retains the orbit thresholds of x gives the lower bound on q(x).

## Members

| Member | Statement |
|---|---|
| `CommutingConeEigenvector` | For a closed cone of nonnegative functions with coordinate bounds, the monoid translations have a common normalized eigenvector that retains every positive target power threshold attained infinitely often by the given input. |
| `UnitSliceCompact` | The functions of a closed cone with coordinate bounds that take the value 1 at u form a compact set in the topology of pointwise convergence. |
| `ConeRecurrence` | For a translation that keeps a cone and a positive threshold b, the recurrence S(0) = p, S(n+1) = p + S(n)∘τ / b has a solution whose terms and successive increments lie in the cone. |
| `PartialSumComparisons` | Normalizing the partial sums of the cone recurrence gives a function of the unit slice with q∘τ ≤ b·q when the masses S(n, u) are bounded, and one with b·q ≤ q∘τ when they are unbounded. |
| `TranslationComparable` | A translation that keeps a closed cone with coordinate bounds is comparable with every positive threshold: some normalized function q of the cone has b·q ≤ q∘τ or q∘τ ≤ b·q. |
| `OrbitLowerComparison` | When the input reaches bⁿ at the n-th point of the orbit of u infinitely often, some normalized function q of the cone has b·q ≤ q∘τ. |
| `InvariantConeIntersection` | An intersection of closed cones invariant under a family of translations is again a closed invariant cone. |
| `InvariantConePairIntersection` | The intersection of two closed invariant cones is a closed invariant cone. |
| `CommutingComparisonCone` | For maps v and w that commute with the translations, the functions with b·f(v(y)) ≤ c·f(w(y)) everywhere form a closed invariant cone. |
| `RefineByComparison` | A closed invariant cone with coordinate bounds and a normalized function can be cut down, for one translation and one threshold, to a closed invariant subcone with a normalized function on which one comparison holds throughout. |
| `MonoidTranslations` | The translations of a commutative monoid, extended by the identity off the monoid, keep a cone of functions vanishing off the monoid, commute, and step the powers of x. |
| `CommonComparability` | A closed invariant cone with coordinate bounds, a normalized function and commuting translations holds one normalized function comparable with every translation at every positive threshold. |
| `RetainOrbitBounds` | A closed invariant cone has a closed invariant subcone with a normalized function on which every threshold the input reaches infinitely often along the orbit of x is a lower comparison for the translation by x. |
| `ComparableMultiplicative` | A nonnegative function with q(u) = 1 comparable with every translation of a commutative monoid at every positive threshold is multiplicative on the monoid. |
