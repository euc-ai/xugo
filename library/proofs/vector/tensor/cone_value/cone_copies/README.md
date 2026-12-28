# cone_copies — N copies of a context: their fields and value, counting their assignments, entropy and typical codes

`cone_copies(K, C, N)` sets N copies of a context side by side. The chapter holds the fields, the value and the taps of the copies, the count of their assignments, and the entropy of a value with its typical codes, which the entropy bound reads.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeEntropyDef` | `cone_entropy`: cone_context(A) → ((num → num) → num) → real |
| `ConeCopiesDef` | `cone_copies`: field_ops(A) → cone_context(A) → num → cone_context(A) |

## Members

### Copies of a context ([copies.go](copies.go), [copies_type.go](copies_type.go), [copies_tap.go](copies_tap.go))

`cone_copies(K, C, N)` sets N copies of a context side by side, each further copy the product with C. An assignment of the copies has N parts, assignments of C, and the copy i reads the part i.

| Member | Statement |
|---|---|
| `ConeCopiesValue` | N copies of a context side by side form a context whose cone value is N times the context's. |
| `ConeCopiesFields` | N copies of a context C have N times C's variables and N times its legs: the variable l of the copy i has the alphabet and the sector of C's variable l, and the leg l of the copy i stands at the site of C's leg l. |
| `ConeCopiesSites` | Every leg of N copies of C stands at the site of a leg of C, and every variable of the copies has the sector of a variable of C. |
| `ConeCopiesTapLegs` | Where a leg of C stands at a and carries at every assignment x the label of the number f(x), the same leg of each of N copies stands at a and carries at every assignment of the copies the label of f at the part that the copy reads. |
| `ConeCopiesRearReference` | The rear reference of N copies of a context at a radius is N times that of the context. |
| `ConeCopiesRearValue` | At a positive radius, N copies of a context are worth the value of no copy plus N times the value of the context. |
| `ConeCopiesExplicitTap` | Where a context has an explicit tap of f at a, its N copies have N distinct legs at a, the leg of the copy i carrying at every assignment the label of f at the part that the copy reads. |
| `ConeCopiesSitesWithin` | The sites of N copies of a context at a radius lie among the sites of the context. |
| `ConeCopiesCodeExists` | For a context C with finitely many assignments, there is a value of N copies of C that tells two of their assignments apart exactly when f differs on the part that some copy reads. |
| `ConeCopiesType` | A value of N copies of C that the N values of f on the parts determine has the type I where f has it in C. |
| `ConeCopiesTap` | N copies of a context with a tap of f at b have the cone value of the N copies with one tap at b of a value that tells apart exactly the assignments the N values of f on the parts tell apart. |

### Counting the assignments of copies ([counting.go](counting.go))

| Member | Statement |
|---|---|
| `ConeAssignmentsLogCard` | The logarithm of the number of assignments of a context with finite nonempty alphabets is the sum over its variables of the logarithms of the sizes of their alphabets. |
| `ConeProductAssignmentsSum` | Over the assignments of the product of C and D, finitely many when C and D have finitely many, the sum of a weight of the first part times a weight of the second part is the sum of the first weight over the assignments of C times the sum of the second over those of D. |
| `ConeCopiesAssignmentSplit` | An assignment of N + 1 copies of C splits into its first N copies, an assignment of N copies, and its last part, an assignment of C; a part before the last is the same part of the first N copies. |
| `ConeCopiesAssignmentParts` | Every part of an assignment of N copies of C is an assignment of C. |
| `ConeCopiesAssignmentsSum` | Over the assignments of N copies of C, finitely many when C has finitely many, the sum of the product of weights g(i, ·) of the N parts is the product over i < N of the sums of g(i, ·) over the assignments of C. |
| `ConeCopiesAssignmentsCard` | The assignments of N copies of a context with finitely many assignments are finitely many, and number the N-th power of the number of assignments of the context. |
| `ConeCopiesBoxCard` | For a context C with finitely many assignments, the assignments of N copies of C whose part i has a property B(i, ·), for every i < N, number the product over i < N of the numbers of assignments of C with the property B(i, ·). |
| `ConeCopiesCodeShare` | Among the assignments of N copies of a context with finitely many assignments, at least one, those whose parts have the values of f of the parts of x make up the product of the shares of the parts of x, the share of an assignment of C being the proportion of the assignments of C with its value of f. |

### The entropy and the typical codes ([entropy.go](entropy.go), [typical_code.go](typical_code.go))

The share of an assignment z is the proportion of the assignments with the value f(z), and the entropy H = `cone_entropy(C, f)` is the mean over the assignments of ℓ, minus the logarithm of the share (`ConeEntropyMean`). A code of the N values of f on N copies is a value of the copies that tells apart exactly the assignments whose parts differ in a value of f.

| Member | Statement |
|---|---|
| `ConeValueShareBounds` | Among finitely many assignments, the share of an assignment is positive and at most 1, so minus its logarithm is not negative. |
| `ConeEntropyMean` | The entropy of f, times the number of assignments, is the sum over the assignments of minus the logarithm of the share. |
| `ConeEntropyNonneg` | The entropy of a value on a context with finitely many assignments, at least one, is not negative. |
| `ConeEntropyExponentialMoment` | For ε > 0 there are a rate t > 0 and a margin c > 0 such that the sum over the assignments of exp(t·ℓ) is at most the number of assignments times exp(t·(H + ε) − c). |
| `ConeCopiesRareCodes` | With t > 0 and c as in that bound and F a code of the N values of f on N copies, the assignments of the copies whose class under F is small, its size times exp(N·(H + ε)) falling short of the number of all the assignments, number at most exp(−c·N) times all of them. |
| `ConeCopiesTypicalCode` | For a context with finitely many assignments, at least one, a value f and ε > 0 there is c > 0 such that every code F of the N values of f on N copies has a coarser code G below a bound q with log q ≤ N·(H + ε) + log 2: G is a function of F, determines F where it is not 0, and is 0 on at most exp(−c·N) times all the assignments. |
