# constant_twist — the fixed constant twists of a finite Galois function field

Let L be a regular function field over a finite field k, Galois over k(t), and s an automorphism of L over k(t) of order e. On the composite of L with the field l of |k|^e elements, the lift of s that fixes l, after the lift of the |k|-th power on l that fixes L, is the twist automorphism of s, and its fixed field is the twist field. The twist acts as s on L and as the |k|-th power on the constants, with order e, and the twist field is regular over k, of degree |G| over k(t), with the same composite with the constants as L (`CyclicConstantTwistDescent`). Counting the points of the twist fields over a good open is scheme/fixed_twist_models.

## Definitions

| Member | Statement |
|---|---|
| `constantFrobeniusLiftDef` | `constant_frobenius_lift`: field_ops(A) → set(A) → set(A) → permutation(A) → permutation(A) |
| `constantAutomorphismLiftDef` | `constant_automorphism_lift`: field_ops(A) → set(A) → set(A) → permutation(A) → permutation(A) |
| `ConstantTwistAutomorphismDef` | `constant_twist_automorphism`: field_ops(A) → set(A) → set(A) → permutation(A) → permutation(A) |
| `ConstantTwistFieldDef` | `constant_twist_field`: field_ops(A) → set(A) → set(A) → permutation(A) → set(A) |

## The Frobenius of a constant extension

| Member | Statement |
|---|---|
| `ConstantFrobeniusExists` | The composite of L with the field of card(k)^e constants has an automorphism over L raising each of those constants to its card(k)-th power |
| `ConstantFrobeniusGenerator` | Such a Frobenius has order exactly e, and its powers are the Galois group of the composite over L |
| `ConstantFrobeniusFixedField` | Such a Frobenius fixes exactly L |
| `ConstantFrobeniusPowerFixedField` | The r-th power of a Frobenius of the level r·d fixes exactly the level r |
| `ClosedConstantFrobeniusExists` | The composite of L with the algebraic closure of k has an automorphism over L raising every closed constant to its card(k)-th power |
| `ClosedConstantFrobeniusUnique` | There is at most one such automorphism |
| `ClosedConstantFrobeniusRestricts` | It maps the closed constants onto themselves, and on each level it is a Frobenius of that level |
| `ClosedConstantFrobeniusFixedField` | The field its r-th power fixes, r > 0, is the composite of L with the field of card(k)^r constants |

## Descent to the twist field

| Member | Statement |
|---|---|
| `ConstantAutomorphismExtends` | An automorphism of the constants extends to the composite over L |
| `ConstantAutomorphismLiftExists` | An automorphism of L over k(t) extends to the composite fixing the constants |
| `ConstantTwistOrder` | An automorphism over any base acting as s on L and as the q-power on the constants has order e |
| `ConstantTwistActs` | The twist acts as s on L and as the q-power on the constants, and fixes its fixed field |
| `ConstantTwistFieldData` | The twisted field lies over k(t) inside the composite with index e |
| `TwistedFieldConstants` | The elements of the twisted field algebraic over k are k |
| `CyclicConstantTwistDescent` | The twisted field is regular over k, of degree \|G\| over k(t), with the same composite with the constants as L |
