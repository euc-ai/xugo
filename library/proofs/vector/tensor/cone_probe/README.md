# cone_probe — probes on a finite abelian group: the record, attaching a reading to a context, assignments, the port and the seeds, the tap probe and translation

A probe is a value of the record `cone_probe(A)`: a context `F.context` whose variable 0 is the port and whose other variables are the seeds, with a group `F.group(i)` on the alphabet of each variable. `probe_on(K, ν, X, I, F)` says F is a probe on the group X with the port sector I: the groups are abelian, the shift by an assignment and the sign are symmetries of the context (`cone_symmetry`), and the shear carries the body beside itself to the body beside itself with one side shifted by the other. `probe_on` is a structure, each of its eight clauses an axiom read at a probe (`ProbeShift`, …). A probe may have legs indexed by all natural numbers, as a context may; the symmetries and the shear are restrictions through truncations (`truncation_restriction`), each target level fed by some source level, so a symmetry need not carry a truncation to itself. The groups are written multiplicatively, as the corpus writes every group, so the sum of two letters is `X.mul` and zero is `X.one`.

A reading F(f) of a value f of a context C is attached by `probe_attach(K, C, F, f)`: the value at the port and fresh variables for the seeds. Attaching a reading needs no functional: that the attachment extends the context, with the reading occurring in it (`ProbeAttachExtension`), asks only that ν be the logarithm of a non-archimedean absolute value on K. Two contexts with the same variables, the relation `cone_same_variables` of [cone_context](../cone_value/cone_context/README.md), take the same readings, and a restriction through truncations between their bodies passes to the two contexts with one reading attached.

An assignment of a context with a reading attached, of a join and of a transfer splits into an assignment of each part, and a restriction through truncations of a probe's body lifts to the context that holds it. The seeds of a probe are a context, with the same cone value whatever letter of the group is fixed at the port.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ProbeAddDef` | `probe_add`: cone_probe(A) → (num → num) → (num → num) → num → num |
| `ProbeNegDef` | `probe_neg`: cone_probe(A) → (num → num) → num → num |
| `ProbeOn` | `probe_on`: field_ops(A) → (A → real) → group_ops(num) → prod(real, real) → cone_probe(A) → bool, a structure |
| `ProbeAttachDef` | `probe_attach`: field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → cone_context(A) |
| `ProbeSeedsDef` | `probe_seeds`: cone_probe(A) → cone_context(A) |
| `ProbeSeedValueDef` | `probe_seed_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real |
| `ProbeCostDef` | `probe_cost`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → cone_probe(A) → ((num → num) → num) → real |
| `ProbeArgumentDef` | `probe_argument`: cone_context(A) → group_ops(num) → prod(real, real) → ((num → num) → num) → bool |
| `ProbeOccurrenceDef` | `probe_occurrence`: field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → (num → num) → (num → (num → num) → num) → ((num → num) → (num → num → num) → A) → bool |
| `ProbeOccursDef` | `probe_occurs`: field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool |
| `ProbeTapDef` | `probe_tap`: field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → cone_probe(A) |
| `ProbeTranslateDef` | `probe_translate`: cone_probe(A) → (num → real) → cone_probe(A) |
| `ProbeLengthDef` | `probe_length`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real |

## Members

### The axioms of a probe ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ProbeContextOn` | The context of a probe is a context. |
| `ProbeHasPort` | A probe has a port, the variable 0. |
| `ProbePortGroup` | The group of the port is X. |
| `ProbePortSector` | The sector of the port is I. |
| `ProbeGroupsAbelian` | The group of each variable is abelian on the variable's alphabet. |
| `ProbeShift` | The shift by an assignment is a symmetry of the probe's context on some sites of the plane. |
| `ProbeSign` | The sign is a symmetry of the probe's context on some sites of the plane. |
| `ProbeShear` | On some sites of the plane, the terms at z and z' + z side by side restrict through truncations to the terms at z and z' side by side. |

### Attaching a reading ([attach.go](attach.go), [attach_parts.go](attach_parts.go), [attach_tap_swap.go](attach_tap_swap.go))

| Member | Statement |
|---|---|
| `ProbeAttachExtension` | Attaching a reading to a context gives an extension of the context along the identity, in which the reading occurs. |
| `ProbeAttachData` | The context with a reading attached has the context's variables followed by copies of the probe's seeds, with their alphabets and sectors, and the context's legs followed by the probe's at their sites; its body at an assignment is the context's body at the old part beside the probe's body at the value on the port and the fresh letters on the seeds, a coefficient being the product of the two. |
| `ProbeAttachParts` | The letters of an assignment of a context with a reading attached, on the context's variables, are an assignment of the context, and the argument's value there at the port with the copy of each seed at the seed is an assignment of the probe. |
| `ProbeAttachOnto` | Every assignment of a context is the part on the context's variables of an assignment of the context with a reading attached. |
| `ProbeAttachRestriction` | A restriction through truncations between the probe's body read along two maps of its assignments, on sites of the plane, lifts to one between the bodies of the context with the probe attached, the probe part read along the two maps, on some set of sites of the plane. |
| `ProbeCostCongruence` | Two arguments that agree at the assignments of a context cost the same there. |
| `ProbeAttachTapSwap` | Attaching a reading to a context with one more tap has the cone value of tapping, at the same site, the context with the reading attached. |

### One reading attached to two contexts ([attach_base_restriction.go](attach_base_restriction.go))

| Member | Statement |
|---|---|
| `ProbeAttachSameVariables` | One reading attached to two contexts with the same variables gives two contexts with the same variables. |
| `ProbeAttachBaseRestriction` | Where the bodies of a context D are a restriction through truncations, on sites of the plane, of the bodies of a context C with the same variables, the bodies of D with a reading attached are a restriction of the bodies of C with the same reading attached, on some set of sites of the plane. The reading is a probe at an admissible argument of C. |

### Assignments, the port and the seeds ([assignments.go](assignments.go))

| Member | Statement |
|---|---|
| `ProbePortArgument` | The port of a probe is an admissible argument in the probe's own context. |
| `ProbeArgumentProduct` | The product of two admissible arguments of a context is an admissible argument. |
| `ProbeArgumentTap` | An argument of a context is an argument of the context with one more tap. |
| `ProbeArgumentSameVariables` | An admissible argument of a context is one of every context with the same variables: the same arity and, at each variable, the same alphabet and sector. |
| `ProbeArgumentExtension` | An admissible argument of a context, read at the old part of the assignments, is one of every extension of the context. |
| `ProbeArgumentFunction` | A function of values of the sector type is an argument: where finitely many values of a context have the sector type I, a value that lies in a group Y at every assignment, and takes one value at two assignments at which each of those values does, is an admissible argument of type I with values in Y. No map from those values to it is named. |
| `ProbeArgumentSameVariablesPull` | An admissible argument of a context, read on the variables of that context, is an admissible argument of every context with the same variables. |
| `ProbeAssignmentGroup` | The sum of two assignments of a probe and the opposite of one are assignments, with -(z + d) + d = -z and -(-z) = z. |
| `ProbeFixedPortContext` | Where the context of a probe is a context with a port, fixing the port at a letter of its alphabet leaves a context on the seeds, whose assignments with the letter set at the port are assignments of the probe's context. |
| `ProbeFixedPortValue` | The seeds of a probe with the port fixed at any letter of its group have the seed value. |
| `ProbeSeedsContext` | The seeds of a probe are a context. |

### Constant arguments ([constant_cost.go](constant_cost.go))

| Member | Statement |
|---|---|
| `ProbeConstantCost` | A reading of a probe at a constant letter costs nothing in a context. |

### Taps and translations ([probe_tap.go](probe_tap.go), [translation.go](translation.go))

| Member | Statement |
|---|---|
| `ProbeTapData` | The tap at a site a on a group X with the port sector I has the port for its one variable, with the carrier of X for alphabet and I for sector, and one leg, at a; its body at an assignment is the word that carries on that leg the label of the port's letter. |
| `ProbeTapOn` | The tap at a site is a probe on any finite abelian group with any port sector. Its seed value is zero and its length is the width of the site in the sector times the logarithm of the group's order. |
| `ProbeTapOccurs` | Where a leg of a context carries at every assignment the labels of the elements of a group X, and every nonzero coefficient reads on it the label of the value f, the tap of X at the site of the leg occurs in the context at f, with any port sector. |
| `ProbeTranslateOn` | A probe translated by a vector of the plane is a probe on the same group and port sector. |
