# field_completion — the completion of a field at an integer valuation

The completion of a field F in ℂ at an order w with values in ℤ, built from Cauchy sequences and placed back inside ℂ. It opens with the sequences of F as a commutative ring under the termwise operations and the balls about zero, closed under sums and negatives. The Cauchy sequences form a subring of it, closed under the termwise inverse away from the null sequences, and the null sequences a maximal ideal; a sequence that is not null is eventually nonzero and of one order. The completion is the quotient field carried into ℂ by a chosen injection of the sequences, and taking classes is a ring homomorphism onto it whose kernel is the null sequences. Its order is the eventual order of a representative: a valuation that restricts to w on F, for which F embeds densely by a ring homomorphism and the completion is complete. Limits of sequences close the chapter: a sequence converges to y when y − a(i) lies eventually in each ball, which is to say that a(i) − y is null; a limit is unique, sums, differences, products and constants pass to it, a convergent sequence is Cauchy, and a limit of terms eventually of order k has order k. Nothing here is about number fields: the completion of a number field at a prime, which is this construction at the order of the prime, is local_fields'.

## Definitions

| Member | Statement |
|---|---|
| `AdicBallDef` | `adic_ball`: field_ops(A) → (A → int) → num → set(A) |
| `AdicConvergesDef` | `adic_converges`: field_ops(A) → (A → int) → (num → A) → A → bool |
| `AdicSequenceRingDef` | `adic_sequence_ring`: field_ops(A) → ring_ops(num → A) |
| `AdicCauchyDef` | `adic_cauchy`: field_ops(complex) → (complex → int) → set(num → complex) |
| `AdicNullDef` | `adic_null`: field_ops(complex) → (complex → int) → set(num → complex) |
| `AdicEventualOrderDef` | `adic_eventual_order`: field_ops(A) → (A → int) → (num → A) → int → bool |
| `AdicLimitOrderDef` | `adic_limit_order`: field_ops(complex) → (complex → int) → (num → complex) → int |
| `AdicSequenceCodeDef` | `adic_sequence_code`: (num → complex) → complex |
| `AdicCosetCodeDef` | `adic_coset_code`: set(num → complex) → complex |
| `AdicClassDef` | `adic_class`: field_ops(complex) → (complex → int) → (num → complex) → complex |
| `AdicCompletionDef` | `adic_completion`: field_ops(complex) → (complex → int) → field_ops(complex) |
| `AdicCompletionOrderDef` | `adic_completion_order`: field_ops(complex) → (complex → int) → complex → int |
| `AdicCompletionMapDef` | `adic_completion_map`: field_ops(complex) → (complex → int) → complex → complex |

## Members

| Member | Statement |
|---|---|
| `AdicSequenceRingOn` | The sequences in a field form a commutative ring under termwise operations. |
| `AdicBallClosed` | A ball about zero holds x + y, −x and x − y whenever it holds x and y. |
| `AdicBallSubring` | The closed unit ball of a valuation is a subring, and the open unit ball a prime ideal of it. |
| `AdicBallMonoid` | A ball about zero is an additive monoid. |
| `AdicCauchyConstant` | A constant sequence in F is Cauchy. |
| `AdicCauchySum` | The termwise sum of two Cauchy sequences is Cauchy. |
| `AdicCauchyNegation` | The termwise negative of a Cauchy sequence is Cauchy. |
| `AdicCauchyBounded` | A Cauchy sequence is eventually zero or of order at least −k, for some k. |
| `AdicCauchyProduct` | The termwise product of two Cauchy sequences is Cauchy. |
| `AdicCauchyRing` | The Cauchy sequences form a subring of the termwise ring of sequences. |
| `AdicEventualOrder` | A Cauchy sequence that is not null is eventually nonzero and of one order. |
| `AdicCauchyInverse` | The termwise inverse of a Cauchy sequence that is not null is Cauchy. |
| `AdicNullSum` | The termwise sum of two null sequences is null. |
| `AdicNullScale` | A Cauchy sequence times a null sequence is null. |
| `AdicNullCauchy` | A null sequence is Cauchy. |
| `AdicNullEventuallyZero` | A sequence in F that is eventually zero is null. |
| `AdicOneNotNull` | The constant sequence 1 is not null. |
| `AdicNullIdeal` | The null sequences form an ideal of the ring of Cauchy sequences. |
| `AdicNullMaximal` | The null sequences form a maximal ideal of the ring of Cauchy sequences. |
| `AdicSequenceCodeInjective` | The chosen code of complex sequences is injective. |
| `AdicCosetCodeInjective` | On a family of nonempty sets any two of which are equal once they meet, the coset code is injective. |
| `AdicCompletionFieldOn` | The completion, the Cauchy sequences modulo the null sequences carried into ℂ, is a field. |
| `AdicClassHomomorphism` | Taking classes is a ring homomorphism from the Cauchy sequences to the completion. |
| `AdicClassOntoKernel` | Every point of the completion is a class, and a class is zero exactly when its sequence is null. |
| `AdicLimitOrderEq` | A sequence eventually nonzero and of order k has eventual order k. |
| `AdicNullDifferenceOrder` | A sequence differing by a null sequence from one eventually of order k is eventually of order k too. |
| `AdicClassOrder` | The class of a Cauchy sequence eventually of order k has order k. |
| `AdicEventualNotNull` | A sequence eventually nonzero and of one order is not null. |
| `AdicEventualOrderArith` | Eventual orders add under products, bound sums from below by the smaller, and give a sum the smaller one when they differ. |
| `AdicClassValuation` | The orders of classes of Cauchy sequences that are not null obey the valuation laws. |
| `AdicCompletionValuation` | The order on the completion is a valuation. |
| `AdicCompletionExtends` | On F the order of the completion is w. |
| `AdicCompletionMapHomomorphism` | F embeds into its completion by a ring homomorphism. |
| `AdicClassBall` | The class of a Cauchy sequence eventually in the ball of radius n lies in the ball of radius n of the completion. |
| `AdicCompletionDense` | F is dense in its completion: every point is within each ball of the image of an element of F. |
| `AdicBallMono` | The balls about zero shrink as the radius grows. |
| `AdicMapBall` | An element of F whose image lies in the ball of radius n of the completion lies in the ball of radius n of F. |
| `AdicApproximants` | Every sequence in the completion has approximants in F, the k-th within the ball of radius k. |
| `AdicApproximantsCauchy` | The approximants of a Cauchy sequence of the completion form a Cauchy sequence of F. |
| `AdicCompletionComplete` | The completion is complete: a Cauchy sequence converges to the class of its approximants. |
| `AdicConvergesNull` | A sequence of F converges to y exactly when y lies in F and a(i) − y is null. |
| `AdicLimitUnique` | A sequence in a field with an integer valuation has at most one limit. |
| `AdicLimitSum` | The limit of a sum is the sum of the limits. |
| `AdicLimitDifference` | The limit of a difference is the difference of the limits. |
| `AdicConvergentCauchy` | A convergent sequence is Cauchy. |
| `AdicLimitProduct` | The limit of a product is the product of the limits. |
| `AdicLimitConstant` | A constant sequence converges to its value. |
| `AdicLimitOrder` | A limit of a sequence eventually nonzero of order k is nonzero of order k. |
