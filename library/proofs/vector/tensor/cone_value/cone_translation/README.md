# cone_translation — the cone value convex in the sites, the context of one label, and translation of the sites of a context

The value of a context at every positive radius, and its cone value, are convex in the sites of the body (`ConeValueConvex`). One variable tapped at finitely many sites is the context `cone_label`, whose value is a difference of widths; and translating the sites of a context, `cone_translate`, moves its value by the width of the shift weighed by its variables, `cone_width` (`ConeValueTranslation`), read through the reference context `cone_reference` and the summed bodies `cone_sum`.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeLabelDef` | `cone_label`: field_ops(A) → set(num) → prod(real, real) → num → (num → num → real) → cone_context(A) |
| `ConeTranslateDef` | `cone_translate`: cone_context(A) → (num → real) → cone_context(A) |
| `ConeWidthDef` | `cone_width`: cone_context(A) → set(num → real) → real |
| `ConeReferenceDef` | `cone_reference`: field_ops(A) → (num → set(num)) → (num → prod(real, real)) → num → (num → real) → cone_context(A) |
| `ConeSumDef` | `cone_sum`: field_ops(A) → cone_context(A) → (num → real) → cone_context(A) |

## Members

### Convexity in the sites ([value_convex.go](value_convex.go))

| Member | Statement |
|---|---|
| `ConeValueConvex` | At every positive radius the value of a context, and in the limit its cone value, is jointly convex in the sites of the legs of its body. |

### One label ([label_context.go](label_context.go), [label_rear_value.go](label_rear_value.go), [label_value.go](label_value.go))

One variable tapped at finitely many sites has, at the radius r, the value log q times the difference of two widths (`ConeLabelRearValue`). In a direction strictly inside the slopes of the sector the support of the rear points is negative, and in a direction off them it is positive (`SectorRearSupportInside`, `SectorRearSupportOutside`), so as r grows the difference of the widths tends to the width of the sites in the sector (`SectorWidthLimit`).

| Member | Statement |
|---|---|
| `ConeLabelAssignments` | The assignments of a label give its one variable a letter of its alphabet, and two with one letter are one. |
| `ConeLabelContext` | One variable with a finite nonempty alphabet and a sector of positive length, tapped at k > 0 sites of the plane, is a context whose legs have finitely many labels and whose body is nonzero at every assignment. |
| `ConeLabelRearValue` | The value at the radius r of one variable with q letters and the sector I, tapped at k > 0 sites of the plane, is log q times the width of the sites with the rear points of I at r, less the width of the origin with those rear points. |
| `ConeLabelValue` | One variable with q letters and the sector I whose body is its taps at a finite nonempty set of sites is a context, of cone value the width of the set in I times log q. |

### A second tap of a label ([label_second_tap.go](label_second_tap.go))

| Member | Statement |
|---|---|
| `ConeLabelSecondTap` | For a variable with q letters and the sector I tapped only at the height a, a second tap at a height h ≥ a raises the cone value by exactly (h − a) times the angular mass of I times log q, the angular mass of I being the width in I of the point at height 1. |

### Translation ([reference_context.go](reference_context.go), [summed_context.go](summed_context.go), [reference_sum.go](reference_sum.go), [gathered_bound.go](gathered_bound.go), [width_sum_scale.go](width_sum_scale.go), [value_translation.go](value_translation.go))

The width of a set S weighed by the variables of C, `cone_width(C, S)`, is the sum over the variables of the logarithm of the alphabet's size times the width of S in the variable's sector. The reference context of n variables, `cone_reference`, has one leg for each variable, carrying its letter, and the summed bodies of C, `cone_sum`, are the context with no variable whose body is the sum of the bodies of C over the assignments. Gathered at a point u, C is a restriction of the reference context of its variables beside its summed bodies (`ConeGatheredRestriction`), which bounds its cone value by the width of {u}, plus one constant for all u (`ConeGatheredBound`); the cone value is convex along the line of translates, and a convex function bounded above on a line is constant, which makes the bound exact (`ConeValueTranslation`).

| Member | Statement |
|---|---|
| `ConeReferenceSuccessor` | The identity is a triangular change of variables from the product of the reference context of n variables with the single tap of the last one to the reference context of n + 1 variables, all legs at one point u, and the two have one body at every assignment. |
| `ConeReferenceContext` | The reference context of n variables with finite nonempty alphabets and sectors of positive length, all its legs at one point of the plane, is a context. |
| `ConeReferenceValue` | The reference context of n variables with finite nonempty alphabets and sectors of positive length, all its legs at one point u of the plane, is a context, and its cone value is the sum over the variables of the logarithm of the alphabet's size times the width of {u} in the variable's sector. |
| `ConeSumContext` | The summed bodies of a context, all their legs at one point of the plane, are a context. |
| `ConeSumValueInvariant` | The cone value of the summed bodies of a context does not depend on the point of the plane their legs all stand at. |
| `ConeReferenceSumAssignments` | The reference context of the variables of C beside the summed bodies of C has the assignments of C. |
| `ConeReferenceSumLift` | A choice of the labels of the body of C at an assignment e truncated at N lifts to a choice of the labels, truncated at N + 1, of the body at e of the reference context beside the summed bodies, with the same coefficient: on the reference's legs it reads the letters of the assignment whose truncated body is not zero at the choice, and on the legs of C the choice itself. |
| `ConeGatheredRestriction` | A context with all its legs gathered at a point u of the plane is, through truncations, a simultaneous integral restriction of the reference context of its variables beside its summed bodies, all at u. |
| `ConeGatheredBound` | Gathered at a point u of the plane, a context has cone value at most the width of {u} weighed by its variables plus the cone value of its summed bodies gathered at the origin. |
| `ConeWidthSumScale` | The width of a point weighed by a context scales with the point: at t·w it is t times the width at w. |
| `ConeValueTranslation` | Translating the whole body of a context by v adds to its cone value the width of {v} weighed by its variables. |
