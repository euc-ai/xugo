# real_int — the integers inside the reals

ℤ is built from ℕ (`int_num/int_construction`) and knows nothing of ℝ.
This chapter is where the two meet: the reals that are integers, the
map `real_of_int` sending each integer to its real, the map
`int_of_real` back, and the bridges by which a statement about integers
is read in ℝ.

## The reals that are integers

`integer x` says the magnitude of x is a natural. What every later
statement reads is the ± form, `IntegerIffPlusMinusNat`: a real is an
integer exactly when it is &n or −&n. The integers are closed under
negation, products and sums (`IntegerClosedUnderNeg`,
`IntegerClosedUnderMul`, `IntegerClosedUnderAdd`), so they are a
subring of ℝ, closed also under finite sums (`IntegerClosedUnderSum`);
closure under powers to a nonnegative integer exponent is stated where
the integer power is, `real_zpow.IntegerClosedUnderZpow`. An integer of magnitude below 1 is 0
(`IntegerAbsLessOne`), so a nonzero integer has square at least 1
(`IntegerSquareAtLeastOne`), and the square of an integer is the square of a
natural (`IntegerSquareNatural`).

## The embedding

`real_of_int` is defined at ℤ's classes: the integer a − b goes to the
real &a − &b, and two pairs with agreeing cross-sums give one real. Each
bridge is that definition at work — take every integer to the class of a
pair of naturals, let the ℤ operation and `real_of_int` act on the pairs,
and what remains is an identity of ℝ between differences of naturals.

| entry | says |
|---|---|
| `OfNumBridge` | `real_of_int(&n) = &n` |
| `NegBridge`, `AddBridge`, `SubBridge`, `MulBridge` | the ring operations cross |
| `RepresentativeInjective` | `x = y ⇔ real_of_int(x) = real_of_int(y)` |
| `LessEqBridge`, `LessThanBridge`, `GreaterEqBridge`, `GreaterBridge` | the four comparisons cross |
| `AbsBridge`, `MaxBridge`, `MinBridge`, `SgnBridge` | the conditionals cross |
| `PowBridge` | powers cross, by induction on the exponent |
| `IntSumBridge` | finite sums cross |
| `RealOfIntHom`, `RealOfIntRingHom` | the embedding is a homomorphism of additive groups and of rings |

`InReals` is the ring bridges and the comparisons as one rule set: a
chapter that borrows a theorem of ℝ for ℤ writes
`Simp(real_int.InReals, …)` and then cites the real theorem.

## The image

Every integer is ±n (`int_construction.Image`), so its image is ±&n
(`RepresentativeIsPlusMinusNat`), an integer (`RepresentativeIsInteger`).
`int_of_real` chooses the integer with a given image, so it undoes
`real_of_int` (`IntOfRealRetraction`), and a real comes back from the
round trip exactly when it is an integer (`IntOfRealMembership`).
