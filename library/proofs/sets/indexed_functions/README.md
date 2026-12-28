# indexed_functions — functions on an indexed family of carriers with prescribed values outside the index set

An indexed function has a value in each active carrier and a prescribed value at every inactive coordinate. This normalization makes equality of functions agree with equality on their active coordinates; it also allows empty index sets and varying coordinate zeroes.

Laws read the definition back: an active coordinate lies in its factor, and an inactive one holds the prescribed value; two indexed functions that agree on the active indices are equal; the set depends on the factors only at the active indices; and, when the prescribed values are admissible, a function is an indexed function exactly when it departs from them only at active indices, within the factors.

`finite_coordinate_dependence(J, C, f)` says that one finite subset of the active indices determines the value of `f` throughout the carrier `C`. The finite support is fixed for the whole carrier, rather than chosen separately at each input. This is a property of total functions restricted to a carrier; it requires neither topology nor algebra. The continuity card that uses it is in [polish_space](../../topology/polish_space/README.md).

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `IndexedFunctionsDef` | definition | Functions are normalized outside the active index carrier. |
| `FiniteCoordinateDependenceDef` | definition | One finite subset of the active indices determines the function on its specified carrier. |
| `IndexedFunctionsCoordinate` | theorem | `f ∈ indexed_functions(J, z, X) ∧ i ∈ J ⇒ f(i) ∈ X(i)` |
| `IndexedFunctionsInactive` | theorem | `f ∈ indexed_functions(J, z, X) ∧ i ∉ J ⇒ f(i) = z(i)` |
| `IndexedFunctionsExtensional` | theorem | `f ∈ indexed_functions(J, z, X) ∧ g ∈ indexed_functions(J, z, X) ∧ (∀i. i ∈ J ⇒ f(i) = g(i)) ⇒ f = g` |
| `IndexedFunctionsCongruence` | theorem | `(∀i. i ∈ J ⇒ X(i) = Y(i)) ⇒ indexed_functions(J, z, X) = indexed_functions(J, z, Y)` |
| `IndexedFunctionsSingletonFactors` | theorem | `J ⊆ K ∧ (∀i. i ∈ K ∧ i ∉ J ⇒ X(i) = {z(i)}) ⇒ indexed_functions(J, z, X) = indexed_functions(K, z, X)`: indices whose factor holds the prescribed value alone may join the active ones |
| `IndexedFunctionsChangedCoordinates` | theorem | `(∀i. i ∈ J ⇒ z(i) ∈ X(i)) ⇒ (f ∈ indexed_functions(J, z, X) ⇔ ∀i. f(i) ≠ z(i) ⇒ i ∈ J ∧ f(i) ∈ X(i))` |
| `OverrideIndexedFunctions` | theorem | `(∀i. i ∈ J ⇒ v(i) ∈ X(i)) ⇒ override_on(J, v, z) ∈ indexed_functions(J, z, X)`: a restriction is an indexed function |
| `IndexedChoice` | A value of X(i) with property P at every index of J gives a point of the indexed product with P at every index. |
| `IndexedFunctionsEmpty` | theorem | `indexed_functions(∅, z, X) = {z}`: with no active index the prescribed function is the one indexed function |
| `IndexedFunctionsInsert` | theorem | `indexed_functions(insert(a, K), z, X) = {λi. COND(i = a, v, g(i)) \| v, g \| v ∈ X(a) ∧ g ∈ indexed_functions(K, z, X)}`: the functions over one more index are a value of its factor laid there over a function over the rest |
| `IndexedFunctionsFinite` | theorem | `finite(J) ∧ (∀i. i ∈ J ⇒ finite(X(i))) ⇒ finite(indexed_functions(J, z, X))`: a finite product of finite sets is finite |
| `SplicedWord` | theorem | `x, y ∈ indexed_functions(J, λt. λk. 0, L) ⇒ (λt. COND(t ∈ S, x(t), y(t))) ∈ indexed_functions(J, λt. λk. 0, L)`: splicing two words of the same labels along S, the first on S and the second off it, gives a word of those labels |
| `WordCount` | theorem | `finite(S) ∧ finite(L) ⇒ finite(indexed_functions(S, λi. d, λi. L)) ∧ card(indexed_functions(S, λi. d, λi. L)) = card(L) ^ card(S)`: there are card(L)^card(S) words on S over a finite alphabet L |
| `PaddedWordEncoding` | theorem | When every admissible array of digits — a value of R(P) at each place P of S and each coordinate below L(P) — represents exactly one letter of T, every letter of T has an admissible array unique up to agreement on those coordinates, and the represented letter depends only on them, padding the other coordinates with z matches the letters of T bijectively with the words `indexed_functions(S, λP. λj. z, λP. indexed_functions({i \| i < L(P)}, λi. z, λi. R(P)))`, each letter represented by its own word |

## Joint choices and coordinatewise fibres ([joint_choices.go](joint_choices.go), [coordinatewise_fibre.go](coordinatewise_fibre.go))

| Member | Statement |
|---|---|
| `JointChoiceRow` | A function z on the pairs of an index of J and a point of its set P(i), below r at every pair and 0 off the pairs, has at every index i of J a row x ↦ z((i, x)) that is below r(i, ·) on P(i) and 0 off it. |
| `CurriedChoices` | When at every index i of J the set F(i) is the one-to-one image under ξ(i) of the choices of a number below r(i, x) at each point x of P(i), the tuples picking a member of F(i) at every index are the one-to-one image of the choices of a number below r at each pair of an index and a point. |
| `CoordinatewiseFibre` | When Y agrees with w off J, the indexed functions over the factors X that the map applying Φ(i) at every coordinate i of J (and w off J) sends to Y are the indexed functions whose coordinate at every i of J is a point of X(i) that Φ(i) sends to Y(i). |
