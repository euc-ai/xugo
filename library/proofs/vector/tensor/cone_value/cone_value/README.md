# cone_value — the cone value of a context: the tensor with rear taps, the lettered tensor, the value at a radius and its limit

The cone value is built in four steps. `cone_backed(K, C, r)` is the sum over the assignments of the term with the rear taps of each variable at the radius r, and `cone_backed_value(K, p, C, r)` is the functional at that tensor less the value the rear taps have with one tap of each variable at the origin; both are read where the legs have finitely many labels, so for a context with an infinite leg at its truncations. `cone_rear_value(K, p, C, r)`, the value at the radius r, is the supremum of `cone_backed_value` over the truncations of C whose terms are nonzero, and `cone_value(K, p, C)` is its limit as r grows: the supremum over the truncations first, at each radius, and the limit in the radius second. From some level on the truncations are contexts whose values do not decrease with the level and converge to the value at the radius (`ConeTruncationLevels`), and for a context whose legs have finitely many labels every level gives one value (`ConeFiniteLegsValue`). The values at the radius r do not increase as r grows and are bounded below (`ConeRearValueDecreasing`). Where the legs have finitely many labels, the functional at the tensor with rear taps is its value at one fixed tensor placed at the sites of the legs and at r times fixed points of the plane (`ConeBackedPlacement`), and the rear reference grows linearly in r, so the value at the radius is convex in r; comparing the context with the one whose legs are all moved to the origin (`ConeOriginValueBounded`) keeps that value between two constants, and a convex function bounded above on the positive half-line does not increase. The rules of the cone value are the chapters beside this one: a shared label and translation ([cone_translation](../cone_translation/README.md)), products of separate contexts ([cone_product](../cone_product/README.md)), integral maps and blocks of legs in another order ([cone_restriction](../cone_restriction/README.md)), triangular changes of variables ([cone_reindex](../cone_reindex/README.md)), and the entropy bound for one more tap of a value ([cone_tap_bound](../cone_tap_bound/README.md)). This chapter holds what every rule is proved from: the truncations and their levels, the values rising with the level and bounded above, a context with no variable, the legs at the origin, the placed lettered tensor, and the value as the radius grows.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeRearSitesDef` | `cone_rear_sites`: cone_context(A) → real → set(num → real) — the rear sites at the radius r: the rear points of the sectors at r, and the origin |
| `ConeSitesDef` | `cone_sites`: cone_context(A) → real → set(num → real) — the sites at the radius r: the sites of the legs, and the rear sites at r |
| `ConeRearWordDef` | `cone_rear_word`: cone_context(A) → real → (num → num) → (num → real) → num → num |
| `ConeBackedDef` | `cone_backed`: field_ops(A) → cone_context(A) → real → site_tensor(A, num → real) |
| `ConeLetteredDef` | `cone_lettered`: field_ops(A) → cone_context(A) → (num → prod(num, num → real)) → num → site_tensor(A, num) — the lettered tensor F: the body beside the letters of the assignment's variables on the rear indices, summed over the assignments |
| `ConeRearPlacementDef` | `cone_rear_placement`: cone_context(A) → (num → prod(num, num → real)) → num → (num → num → real) → real → num → num → real — where F's indices stand: a leg at its site, a rear index at r times its pair's point |
| `ConeRearReferenceDef` | `cone_rear_reference`: cone_context(A) → real → real — the rear reference, the sum over the variables of the log of the alphabet's size times the width of the origin with the rear points of its sector |
| `ConeBackedValueDef` | `cone_backed_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real |
| `ConeRearValueDef` | `cone_rear_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real |
| `ConeValueDef` | `cone_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real |

## Members

### The truncations of a context ([truncation_levels.go](truncation_levels.go))

| Member | Statement |
|---|---|
| `ConeTruncationLevels` | From some level on the truncations of a context are contexts, and at each radius their values do not decrease as the level grows and converge to the value of the context at that radius, which is at least each of them. |
| `ConeFiniteLegsValue` | Where the terms of a context are nonzero and every leg of its body has finitely many labels, the body of each truncation is the body of the context, and the value at a radius is the functional at the tensor with rear taps less the rear reference: every level of truncation gives that one number. |
| `ConeLevelValueBelowRear` | At a level whose truncated terms are all nonzero, the value of the truncation at a radius is at most the value of the context there. |
| `ConeRearValueLevelBound` | A constant that bounds the values at a radius of the truncations of a context from some level on bounds the value of the context at the radius. |

### Values rising with the level ([truncation_monotone.go](truncation_monotone.go))

| Member | Statement |
|---|---|
| `ConeBackedTruncation` | The tensor with rear taps of a truncation is the sum over the assignments of the truncated body grouped at the sites, times the basis tensor of its rear word. |
| `ConeBackedValueTruncation` | The value of a truncation is p at its tensor with rear taps less the rear reference of the context. |
| `ConeBackedCut` | Between two levels, the tensor with rear taps at the lower is the one at the higher cut down to its labels (`site_cut`), for a body of one format. |
| `ConeBackedTapCoefficient` | At the tap of x and t, the tensor with rear taps reads the truncated body's nonzero coefficient at t. |
| `ConeBackedOnSites` | At a level of the context, the tensor with rear taps of the truncation is a nonzero tensor on the sites of the context. |
| `ConeBackedValueMonotone` | From a level whose truncated terms are nonzero, the value at a radius does not decrease as the level grows. |
| `ConeBackedBodies` | Two contexts with the same variables, alphabets, sectors and sites whose bodies agree at every assignment have one tensor with rear taps at every radius. |

### Values bounded above ([truncation_bound.go](truncation_bound.go))

| Member | Statement |
|---|---|
| `WordProductCoeff` | A nonzero coefficient of a tensor times a basis tensor pairs a choice of the tensor's labels with the word, and equals the tensor's coefficient there. |
| `GroupedWordProductCoeff` | The same for a grouped tensor times a word, read at the unpacked choice. |
| `ConeBackedCoefficient` | Each nonzero coefficient of the tensor with rear taps of a truncation comes from one assignment and one choice of the truncated body's labels. |
| `NumberLabelsGeometric` | The weights exp(−a·i) over labels of numbers sum to at most 1/(1 − e^(−a)). |
| `LegSumsBound` | The decay weights over the cut choices of labels of the legs are bounded independently of the level. |
| `ConeBackedCoefficientsBelow` | Under the decay at a rate e ≥ 0 from M, every nonzero coefficient of the tensor with rear taps has ν at most M. |
| `ConeBackedSupportSum` | The sum of exp((ν − M)/w) over the nonzero coefficients of the tensor with rear taps of a truncation is at most the number of assignments times the legs' bounds, uniformly in the level. |
| `ConeBackedValueBounded` | At each radius the values of the truncations whose terms are nonzero are bounded above, by one bound for every level. |

### Values at a common level ([level_values.go](level_values.go))

| Member | Statement |
|---|---|
| `ConeValueLevelSum` | If from some level on the values at every positive radius of the truncations of a context E are the sums of those of C and D, then the value of E at every positive radius is the sum of theirs, and so is its cone value. |
| `ConeValueLevelEqual` | If from some level on the values at every positive radius of the truncations of a context D are those of C, then D has the value of C at every positive radius, and the cone value of C. |

### No variables ([no_variables.go](no_variables.go))

| Member | Statement |
|---|---|
| `ConeValueNoVariables` | The cone value of a context with no variable is the limit, as the level grows, of the values of the functional at its one term truncated at the level; where every leg of the term has finitely many labels it is the value of the functional at the term. |
| `ConeUnitContext` | With no variable, no leg and the unit tensor for body, the data of a context over a field form a context, whatever alphabets, sectors and sites they carry. |
| `ConeUnitValue` | The context with no variable, no leg and the unit tensor for body is a context and has cone value zero. |
| `ConeConstantContext` | A context with no variable whose body is one fixed tensor is a context when its legs stand in the plane, the infinite legs of the tensor are among them, the tensor truncated at every level from some level on is a nonzero tensor on the legs, and its coefficients decay along its infinite legs. |

### Legs at the origin ([origin_value.go](origin_value.go))

With every leg of a context at the origin, its value at every positive radius lies between two constants. The value of a truncation at a radius is p at its tensor with rear taps less the rear reference (`ConeBackedValueTruncation`), and the rear reference is p at the tensor sharing the letters (`ConeSharedLettersValue`); neither needs the legs at the origin or a level. Both tensors live on the origin and the rear points (`ConeOriginTensorsOnSites`). The tensor with rear taps is carried by the taps: the pack of a choice of labels at the origin, and an assignment's letter elsewhere (`ConeOriginTaps`). So one matrix at the origin takes the shared letters to g times the tensor with rear taps (`ConeOriginLettersToTaps`, `ConeOriginBackedRestriction`). Another, inverting a chosen coefficient of each truncated body, takes that to g·h times the shared letters (`ConeOriginTapsToLetters`, `ConeOriginSharedRestriction`). p does not increase under a restriction over the integral elements and moves by ν(a) under scaling by a, so ν(h) ≤ value ≤ −ν(g) (`ConeOriginValueBetween`), with g, h and the choices from `ConeCommonScalings` (Integral scaling). With finitely many labels on every leg, the truncation has the context's value (`ConeOriginValueBounded`).

| Member | Statement |
|---|---|
| `ConeLettersOffSites` | Off the rear sites, every assignment shows the empty label. |
| `ConeSharedLettersValue` | p at the tensor sharing the letters is the rear reference: p(site_indicator(field_ring(K), cone_assignments(C), «letters»)) = cone_rear_reference(C, r). |
| `ConeOriginLabels` | With every leg at the origin, the labels of the tensor with rear taps at a site off the origin pair the empty label with the rear words of the assignments there. |
| `ConeOriginTaps` | With every leg at the origin, the tensor with rear taps of a truncation is carried by the taps, the pack of a choice of labels at the origin and an assignment's letter elsewhere: a nonzero coefficient sits at the tap of an assignment and a choice where the truncated body is not zero; at such a tap it reads the truncated body's coefficient; and no choice is nonzero in the truncated bodies of two assignments. |
| `ConeOriginTensorsOnSites` | With every leg at the origin, the tensor with rear taps of a truncation and the tensor sharing the letters are nonzero tensors on the origin and the rear points, the second over the integral elements, with the same labels off the origin; and the origin is one of those sites, where the letter of an assignment is the assignment. |
| `ConeOriginLettersToTaps` | One matrix at the origin takes the indicator of the letter words of a finite set to c times a tensor whose nonzero coefficients sit at the taps of the set's members. |
| `ConeOriginTapsToLetters` | One matrix at the origin, inverting a chosen nonzero coefficient at each member, takes c times a tensor whose nonzero coefficients sit at the taps of a finite set's members to c·d times the indicator of the letter words. |
| `ConeOriginBackedRestriction` | With every leg at the origin, the tensor with rear taps of a truncation, scaled by a c that makes the truncated bodies integral, is an integral restriction of the tensor sharing the letters. |
| `ConeOriginSharedRestriction` | With every leg at the origin, the tensor sharing the letters, scaled by c·d, is an integral restriction of the tensor with rear taps of a truncation scaled by c, when c makes the truncated bodies integral and d over a chosen nonzero coefficient of each is integral. |
| `ConeOriginValueBetween` | With every leg at the origin, the value at a positive radius r of a truncation lies between ν(h) and −ν(g), when g makes the truncated bodies integral and h over a chosen nonzero coefficient of each is integral. |
| `ConeOriginValueBounded` | A context with no infinite leg (`cone_finite_legs(C)`), its legs moved to the origin, has its value at the radius r between two constants for all r > 0. |

### One placed tensor ([backed_placement.go](backed_placement.go))

For a context whose legs have finitely many labels (`cone_finite_legs(C)`), F = `cone_lettered(K, C, δ, N)` is one fixed tensor on numbered indices: the legs, then one rear index for each pair of a variable with a rear point of its sector at the radius one. It is the sum over the assignments of the body beside the basis tensor of the assignment's letters on the rear indices. With the legs placed anywhere in the plane and F's rear indices at r times their pairs' points (`cone_rear_placement(C, δ, N, z, r)`), the tensor with rear taps relabels onto F, so the two have one value (`ConeBackedPlacement`).

| Member | Statement |
|---|---|
| `ConeBackedPlace` | The tensor with rear taps of a context with its legs moved has the context's assignments and rear taps, its term at an assignment being the body grouped at the new sites. |
| `ConeBackedPlaceLabels` | A label at a site of the tensor with rear taps of a context with its legs moved is the pack of a choice of the body's labels on the legs placed there, paired with the rear word there of an assignment, and every such pair is one. |
| `ConeFiniteLegsOnSites` | The tensor with rear taps of a context with `cone_finite_legs(C)` is a nonzero tensor on the sites of the context. |
| `ConePlacedOnSites` | The same with the legs placed anywhere in the plane: a nonzero tensor on the sites of the placed context. |
| `ConeLetteredLabels` | `cone_lettered(K, C, δ, N)` has the body's labels at a leg and the letters of that index's variable at a rear index. |
| `ConeLetteredOn` | `cone_lettered(K, C, δ, N)` is a tensor on the legs and the rear indices. |
| `ConeListedPairRear` | The variable of a listed pair is one of the context's, and r > 0 times the pair's point is a rear point of that variable's sector at the radius r. |
| `ConeRearPairListed` | A variable with s among the rear points of its sector at a radius r > 0 is the variable of the listed pair of it and s/r, which ι numbers below N and whose point r scales back to s. |
| `ConeRearPlacementEval` | `cone_rear_placement(C, δ, N, z, r)` puts a leg j at its site z(j) and the rear index C.legs + j of the pair δ(j), j < N, at r times the pair's point. |
| `ConeRelabelPair` | A label of the tensor with rear taps of a placed context, the pack of a choice of the body's labels beside the rear word of an assignment, relabels as the pack of the labels of the indices of F placed at that site: the body's labels at the legs and the assignment's letters at the rear indices. |
| `ConeIndexLabelsChoice` | The labels the relabeling gives the indices placed at a site, read off a choice of the body's labels there and an assignment, are a choice of the labels of `cone_lettered(K, C, δ, N)`. |
| `ConeRelabelInto` | Relabeling a label of the tensor with rear taps of the placed context at a site gives a label of the placed F there. |
| `ConeRelabelOnto` | Every label of the placed F at a site is the relabeling of a label of the tensor with rear taps of the placed context. |
| `ConeRearWordsAgree` | The rear words at the radius r of a family of assignments, read site by site, are those of one assignment x exactly when, at r times the point of each listed pair, the family gives the pair's variable the letter x gives it. |
| `ConeRelabelLabelCoefficients` | At every choice of its labels the tensor with rear taps of the placed context reads the coefficient the placed F reads at the relabeled choice. |
| `ConeLetteredNonzero` | `cone_lettered(K, C, δ, N)` is not zero when δ maps the numbers below N onto the pairs. |
| `ConeBackedPlacedValue` | When δ maps the numbers below N one-to-one onto the pairs, the value of the tensor with rear taps of the placed context at the radius r is the value of `cone_lettered(K, C, δ, N)` placed by `cone_rear_placement(C, δ, N, z, r)`. |
| `ConeBackedPlacement` | The value of the tensor with rear taps of a context whose legs have finitely many labels, its legs placed anywhere in the plane and its rear taps at the radius r, is the value of one fixed nonzero tensor on numbered indices placed at the sites of the legs and at r times fixed points of the plane. |
| `ConeBackedTruncateLabels` | At a level of a context, a label at a site of the tensor with rear taps of the truncation is the pack of a choice of the truncated body's labels on the legs at the site, at an assignment, paired with the assignment's rear word there, and every such pair is a label. |

### The rear words ([rear_words.go](rear_words.go))

| Member | Statement |
|---|---|
| `ConeRearWordOff` | At a point that is a rear point of no variable's sector, the rear word of an assignment is the empty label. |
| `ConeRearSites` | At every radius the rear sites of a context are finitely many points of the plane, and there is one. |
| `ConeSitesFinite` | At every radius the sites of a context are finitely many points of the plane, and there is one. |
| `ConeRearWordOnSites` | The basis tensor of the rear word of an assignment, its labels the rear words of all the assignments, is a tensor on the rear sites. |
| `ConeRearWordFormat` | On a finite set of sites that holds the rear points of every sector at the radius r, the rear words of the assignments at r are words of one format, with finitely many labels at each site and the empty label alone off the set. |
| `ConeRearWordInjective` | Two assignments of a context with one rear word at a positive radius are equal. |

### The value as the radius grows ([rear_value.go](rear_value.go))

| Member | Statement |
|---|---|
| `ConeBackedValueConvexBounded` | For a context whose legs have finitely many labels, the value at the radius r is convex in r > 0 and stays between two constants. |
| `ConeRearValueDecreasing` | The value of a context at the radius r, the supremum over its truncations of the value with the rear reference subtracted, does not increase as the radius grows, and is bounded below over all positive radii. |
| `ConeValueLimit` | The cone value of a context is the finite limit of its values at the radius r, and lies below each of them. |

### Common scalings ([common_scalings.go](common_scalings.go))

| Member | Statement |
|---|---|
| `ConeCommonScalings` | The truncated bodies of a context, at a level where they are nonzero tensors on the legs, have common scalings: one nonzero g making every coefficient integral, a nonzero coefficient of each body, and one nonzero h whose quotient by each chosen coefficient is integral. |

### Contexts on the same variables ([same_variables.go](same_variables.go))

| Member | Statement |
|---|---|
| `ConeSameVariables` | A context with the variables of another, each with its alphabet and sector, has its assignments, its rear words and its rear reference. |
| `ConeValueCongruence` | Two contexts on the same variables with the same sites whose bodies agree at every assignment have one value at every radius and one cone value. |
