# strassen_preorder — asymptotic comparison in preordered semirings

A Strassen preorder is a value `S:strassen_ops(A)` — a carrier `S.carrier` with `+`, `*`, `S.zero`, `S.one` and a preorder `≤` — of which `strassen_order_on(S)` holds: both operations are commutative monoids on the carrier, `*` distributes over `+`, and `≤` is compatible with both, lies above the summands of a sum, puts the unit below every nonzero element and every element below copies of the unit, and orders the copies of the unit by their counts. Its asymptotic order `subexp_copies(S)` compares x with y when xⁿ ≤ k·yⁿ for a number of copies k subexponential in n, and `strassen_asymptotic(S)` is S with that order. The calculus of a Strassen preorder is stated once, for every proof of the chapter: copies of the unit and powers stay in the carrier, comparisons add and multiply, powers are monotone, copies add, multiply and act as sums, and an ordinary comparison, or one with linearly many copies, is already asymptotic. [Order calculus](order_calculus.go)

An asymptotic comparison x ≲ y at a positive rate has a favorable block: one exponent p and a copy count k whose logarithm is at most the rate times p, with xᵖ ≤ k·yᵖ. Only zero lies asymptotically below zero, every element lies below some positive number of copies of the unit, and a nonzero element dominates any other after enough copies. Favorable blocks at every rate make the comparison uniform in the exponent: the complete blocks are paid at half the rate and the remainder with a fixed multiple. Blocks with a spare target factor, the (d + 1)q-th power of x below c times the dq-th power of y at every positive q, give an eventual comparison xⁿ ≤ yⁿ when y lies above the unit and some power of y above two copies of it: the powers of y stay above the unit (`UnitBelowPower`), and one spare factor of y from each block, with a common bound for the remainders (`nat_order.CommonBoundBelow`), pays for the fixed scale c (`AbsorbPowerBlocks`). [Favorable blocks](favorable_blocks.go)

The asymptotic order is compatible with sums, the powers of the sums compared term by term in their binomial expansions, and with products; it is transitive, the copy counts of two blocks multiplying. It is therefore itself a Strassen preorder, in which copies of the unit compare exactly as their counts. Composing an outer block with an inner one shows that it is idempotent: the asymptotic order of `strassen_asymptotic(S)` adds no comparison. [Asymptotic order](asymptotic_order.go)

The cancellation theorem collects the order, its idempotence and two cancellation laws. A nonzero common factor cancels: in the asymptotic order t lies between the unit and N copies of it, so iterating x·t ≲ y·t gives xⁿ ≲ N·yⁿ, a fixed number of copies. A common summand cancels: with t below N copies of y, repeating x + t ≲ y + t and cancelling the factor N compares i copies of x with i + 1 copies of y, which telescopes to linearly many copies. In both, idempotence removes the second level of asymptotic comparison. [Cancellation proof](cancellation.go)

A character separating x from y, when x is not asymptotically below y, is built in four steps. First a multiple: some n has n·x ≴ n·y + 1, for otherwise n·x ≤ (n + 1)·y for every n, which telescopes to linearly many copies; the asymptotic order is its own asymptotic order, so the gap may be taken there. [Separating character](separating_character.go)

Second, the asymptotic order is extended by the reversed comparison n·y + 1 ≤ n·x: v lies below w when v + p·t ≤ w + q·t for some t, with p = n·x and q = n·y + 1. The extension contains the order, adds, is carried by multiplication, puts q·t below p·t, and, because the asymptotic order cancels common summands and nonzero factors, absorbs no positive number of copies of the unit. [Extension](extension.go)

Third, a normalized state of the extension: a function vanishing at zero and off the carrier, nonnegative, additive and monotone, with value 1 at the unit. On a finite part of the carrier the comparisons between natural combinations of its points are finitely many; were they infeasible over the reals, Farkas' lemma with natural weights would sum them into a comparison absorbing copies of the unit. Their real solution is a normalized state on that finite part. The normalized states on the finite parts are closed sets of the product of real lines, shrinking as the part grows and meeting a compact coordinate box, so by compactness one normalized state works on the whole carrier. [Row certificates](certificates.go), [finite parts](finite_states.go), [compactness](normalized_state.go), [topology](state_topology.go)

Fourth, the states form a closed convex cone, invariant under the translations x ↦ w·x, so the commuting cone eigenvector theorem gives a normalized state that is multiplicative. Such a state is a Strassen character, and the reversed comparison n·y + 1 ≤ n·x gives f(n)·f(y) + 1 ≤ f(n)·f(x), so f(y) < f(x). [States](states.go), [multiplicative state](multiplicative_state.go)

A Strassen character sends k copies of the unit to k and the n-th power of an element to the n-th power of its value (`CharacterCopies`, `CharacterPower`). Applying a character to a power comparison bounds the powers of its two values by a subexponential number of copies, and such a count cannot reverse the order of two reals with the target nonnegative (`real_exp_log.SubexponentialFactorsKeepOrder`). Separation supplies the converse. [Comparison proof](comparison.go)

When every Strassen character is strictly smaller at x than at y, one positive copy count k gives xⁿ ≤ k·yⁿ at every positive exponent (`StrictCopies`). The characters, read as points of the product of real lines, form a compact set, cut out by closed conditions (`real_valued.ClosedWhereEq`), on which the gap f(y) − f(x) has a positive minimum; so one exponent j gives 2·f(x)ʲ ≤ f(y)ʲ at every character f. A favorable block of the comparison of 2·xʲ with yʲ then has the same scale on both sides, and iterating it, with one bound for the shorter exponents, covers every exponent. [Strict copies proof](strict_copies.go)

## Definitions

| Member | Statement |
|---|---|
| `StrassenOpsData` | `mk_strassen` packs a carrier, an addition `+`, a multiplication `*`, their identities `zero` and `one`, and a preorder `≤`; its fields project them |
| `StrassenOrderOn` | `strassen_order_on`: strassen_ops(A) → bool |
| `StrassenCharacterDef` | `strassen_character`: strassen_ops(A) → (A → real) → bool |
| `SubexpCopiesDef` | `subexp_copies`: strassen_ops(A) → A → A → bool |
| `StrassenAsymptoticDef` | `strassen_asymptotic`: strassen_ops(A) → strassen_ops(A) |
| `StrassenStatesDef` | `strassen_states`: set(A) → (A → A → A) → A → (A → A → bool) → set(A → real) |

## Members

| Member | Statement |
|---|---|
| `AbsorbPowerBlocks` | If the (d + 1)q-th power of x lies below c times the dq-th power of y at every positive q, y lies above the unit and some power of y above two copies of it, then the powers of x eventually lie below those of y. |
| `AddComparisons` | In a Strassen preorder, x ≤ y and s ≤ t give x + s ≤ y + t. |
| `AsymptoticAddMonotone` | The asymptotic order is compatible with addition: x ≲ y gives x + t ≲ y + t. |
| `AsymptoticBelowZeroIsZero` | Only zero is asymptotically below zero. |
| `AsymptoticCancelFactor` | A nonzero common factor cancels in the asymptotic order: x·t ≲ y·t gives x ≲ y. |
| `AsymptoticCancelSummand` | A common summand cancels in the asymptotic order: x + t ≲ y + t gives x ≲ y. |
| `AsymptoticCancellation` | Subexponential-copy comparison is an idempotent compatible preorder allowing cancellation of common summands and nonzero common factors. |
| `AsymptoticExtendsOrder` | An ordinary comparison x ≤ y is an asymptotic comparison. |
| `AsymptoticFavorableBlock` | An asymptotic comparison at a positive rate e has a favorable block: xᵖ ≤ k·yᵖ for a positive exponent p and a positive copy count k with log k ≤ e·p. |
| `AsymptoticIdempotent` | The asymptotic order is idempotent: its own asymptotic order compares x with y exactly when it does. |
| `AsymptoticMulMonotone` | The asymptotic order is compatible with multiplication: x ≲ y gives x·t ≲ y·t. |
| `AsymptoticOfLinearCopies` | If every power xⁿ is below n + 1 copies of yⁿ, then x is asymptotically below y. |
| `AsymptoticStrassenOrder` | The asymptotic order of a Strassen preorder is again a Strassen preorder. |
| `AsymptoticTransitive` | The asymptotic order is transitive. |
| `BelowZeroIsZero` | Only zero lies below zero in a Strassen preorder. |
| `BoundedByCopies` | Every element of the carrier lies below a positive number of copies of the unit. |
| `CharacterCopies` | A Strassen character sends k copies of the unit to k. |
| `CharacterFromGap` | If n·x is not asymptotically below n·y + 1, a Strassen character puts y strictly below x. |
| `CharacterFromState` | A state for a relation containing the order, normalized at the unit and multiplicative, is a Strassen character; if the relation puts n·y + 1 below n·x, the character puts y strictly below x. |
| `CharacterPower` | A Strassen character sends the n-th power of an element of the carrier to the n-th power of its value. |
| `CopiesAdd` | i copies of x plus j copies of x are i + j copies of x. |
| `CopiesIn` | Every number of copies of the unit lies in the carrier. |
| `CopiesMonotone` | For k ≤ l, k copies of x are below l copies of x. |
| `CopiesMul` | k copies of the unit times l copies of the unit are k·l copies. |
| `CopiesNonzero` | A positive number of copies of the unit is not zero. |
| `CopiesPow` | The n-th power of k copies of the unit is kⁿ copies. |
| `ExtensionAddComparisons` | Comparisons in the extension by a reversed comparison add. |
| `ExtensionContainsOrder` | The extension by a reversed comparison q ≤ p contains the order. |
| `ExtensionExcludesExcess` | When p ≰ q in an order that cancels common summands and nonzero factors, the extension absorbs no positive number of copies of the unit. |
| `ExtensionMulMonotone` | Multiplication by an element of the carrier keeps a comparison of the extension. |
| `ExtensionReversesComparison` | In the extension by a reversed comparison q ≤ p, q·t lies below p·t for every t in the carrier. |
| `FiniteNormalizedState` | On a finite part of the carrier holding 0 and the unit, a relation that holds at zero, adds, absorbs no copies of the unit and bounds each point by copies of the unit has a normalized state, bounded by those copies. |
| `MulComparisons` | In a Strassen preorder, x ≤ y and s ≤ t give x·s ≤ y·t. |
| `MulCopies` | x times k copies of the unit is the k-fold sum of x. |
| `MultiplicativeState` | A relation that holds at zero, adds, absorbs no copies of the unit, is carried by multiplication and bounds each point by copies of the unit has a multiplicative state normalized at the unit. |
| `NonzeroCopiesDominate` | A nonzero y dominates any x after enough copies: x ≤ B·y for some positive B. |
| `NormalizedState` | A relation that holds at zero, adds, absorbs no copies of the unit and bounds each point by copies of the unit has a state normalized at the unit. |
| `OrderRefl` | Each element of the carrier lies below itself. |
| `OrderTrans` | For carrier elements, x ≤ y and y ≤ t imply x ≤ t. |
| `PowerIn` | Every power of an element of the carrier lies in the carrier. |
| `PowerMonotone` | In a Strassen preorder, x ≤ y gives xⁿ ≤ yⁿ. |
| `RowComparisonsFeasible` | A finite system of comparisons between combinations of finitely many elements, under a relation that holds at zero, adds and absorbs no copies of the unit, has a real solution. |
| `ScaledIn` | k copies of an element of the carrier lie in the carrier. |
| `ScaledMul` | k copies of x times l copies of y are k·l copies of x·y. |
| `ScaledPow` | The n-th power of k copies of x is kⁿ copies of xⁿ. |
| `SeparatingCharacter` | If x is not asymptotically below y, some Strassen character takes a strictly larger value at x than at y. |
| `SeparatingMultiple` | If x is not asymptotically below y, some n has n·x ≰ n·y + 1. |
| `StateSpaceMembership` | A function is a state for r exactly when it vanishes at zero and off the carrier, is nonnegative, additive, and monotone for r on the carrier. |
| `StatesClosed` | The states that are additive and monotone on a part S of the carrier form a closed set of the product of real lines. |
| `StatesFormCone` | The states form a convex cone. |
| `StatesTranslationInvariant` | When multiplication carries r, the translate x ↦ f(w·x) of a state, cut off outside the carrier, is a state. |
| `StrassenPreorder` | For a Strassen preorder on a commutative semiring, comparison by every monotone character is equivalent to power comparison with a subexponential number of copies. |
| `StrassenOrderHasCharacter` | Every Strassen preorder has a character. |
| `StrictCopies` | If every Strassen character is strictly smaller at x than at y, one positive copy count k gives xⁿ ≤ k·yⁿ at every positive exponent n. |
| `TelescopeCopies` | If i copies of x are below i + 1 copies of y for every i, then i copies of xⁿ are below i + n copies of yⁿ. |
| `UniformCopiesFromBlocks` | Favorable blocks at every positive rate, with y nonzero, give at each rate e and every large n one copy count k with log k ≤ e·n bounding xⁱ by k·yⁱ for all i ≤ n. |
| `UnitBelowPower` | The powers of an element above the unit stay above the unit. |
| `ZeroPow` | Every positive power of zero is zero. |
