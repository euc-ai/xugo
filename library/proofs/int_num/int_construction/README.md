# int_construction — how ℤ is built out of ℕ

An integer is a formal difference of naturals. The pair (a, b) stands
for a − b, and two pairs stand for the same integer exactly when their
cross-sums agree, a + d = c + b. `int` is the quotient of
`prod(num, num)` by that relation, `nat_diff_eq`, with `int_of_diff` —
written ⁅p⁆, the class of the pair p — its class map. Nothing here
mentions ℝ: the reals that are integers, and the embedding of ℤ into ℝ,
are `real/real_int`'s.

## The definitions

| entry | says |
|---|---|
| `NatDiffEqDef` | `nat_diff_eq(p, q) ⇔ fst(p) + snd(q) = fst(q) + snd(p)` |
| `NatDiffEqEquivalence` | agreeing cross-sums is an equivalence |
| `IntDef` | the type `int`, the classes of `nat_diff_eq`, with its seven quotient facts |
| `IntNegDef` | the negative of a − b is b − a |
| `IntAddDef` | differences add componentwise |
| `IntSubDef` | (a − b) − (c − d) is (a + d) − (b + c) |
| `MulWellDef` | multiplying out does not depend on the pairs chosen |
| `IntMulDef` | (a − b)(c − d) multiplied out: ac + bd less ad + bc |
| `IntLeDef` | a − b ≤ c − d when a + d ≤ c + b |
| `IntLtDef` | a − b < c − d when a + d < c + b |
| `IntOfNumDef` | the natural n is the difference n − 0 |
| `NumOfIntDef` | the natural an integer is the image of, chosen |
| `IntGeDef`, `IntGtDef` | the orders read backwards |
| `IntAbsDef`, `IntSgnDef`, `IntMaxDef`, `IntMinDef` | the conditionals on the sign and the order, as ℝ defines its own |

The ring operations and the two orders are defined AT CLASSES, by what
they do to representatives, and each definition's Respects is the
arithmetic in ℕ showing that the answer does not depend on the
representatives chosen. Every one of them is linear in the components
except the product's, which is a member of its own, `MulWellDef`: each
cross-sum hypothesis is multiplied by the components of the other side's
pair, and the four products, added, are the claim. The rest is defined
in ℤ's own vocabulary.

## What the classes are

| entry | says |
|---|---|
| `Image` | every integer is a natural or the negative of one |

x is the class of some pair (a, b), and whichever of a and b is the
larger, the gap between them is the natural x is, or the negative of.
This is the sign split every nonlinear argument about ℤ goes through: a
law of products, absolute values or signs is checked once for naturals
and once for their negatives.

## Computing at representatives

`AtClasses` is the computation every law of ℤ is checked by, as one
rule set: each operation defined at classes, the numerals, equality of
classes read as agreement of cross-sums, and the components of the pairs
read off. A law stated in ℤ's ring and order vocabulary is, at
representatives ⁅p⁆, ⁅q⁆, …, a fact about the naturals fst(p), snd(p), …:
one induction per integer (`IntDef.Induct`), this rule set, and the
arithmetic of ℕ. That is how `int_ring` proves ℤ's ordered-ring
laws, and how `real_int` proves the bridges to ℝ.
