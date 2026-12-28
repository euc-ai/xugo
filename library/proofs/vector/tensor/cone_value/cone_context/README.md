# cone_context — contexts of variables with sectors: assignments, truncations and levels, the axioms of a context, extensions and placed legs

A context is a value of the record `cone_context(A)`: `C.arity` variables, numbered from 0, each with a finite alphabet of numbers `C.alphabet(i)` and a sector `C.sector(i)`; `C.legs` legs, numbered from 0, the leg j at the site `C.site(j)`; and the body `C.body(x)`, a tensor on the legs for each assignment x of the variables. A leg has finitely many labels, or it is an infinite leg, indexed by all natural numbers: the index i is the label `number_label(i)`. The empty label `λk. 0`, which a tensor carries alone past its legs, is `number_label(0)`, the label of the number 0. `site_truncate(R, n, T)` cuts the infinite legs of a tensor to the indices below n and leaves the other legs alone, which from the level one on commutes with setting two tensors side by side (`SiteTruncateJuxtapose`), and `cone_truncate(K, n, C)` truncates the body of a context at every assignment. `cone_context_on(K, ν, C)` says the data form a context over K with the valuation -ν, a structure whose named axioms are its clauses: one format for all assignments; from some level on, levels of the context (`cone_level(K, C, n)`), at which the truncated terms are nonzero tensors over K on the legs; separating taps `J` with labels `l` among the legs with finitely many labels (`cone_separating(K, C, J, l)`); and coefficients that decay along the infinite legs at some rate e from some M (`cone_decays(K, ν, C, e, M)`), the valuation of an entry growing at least linearly in the sum of its indices. For a context whose legs all have finitely many labels the truncations are the context itself and the decay holds for every ν. A value of a context is a function of the assignment with values in the natural numbers, and `cone_type(C, I, f)` says the value f depends only on the variables whose sector lies within I. `cone_extension(K, ν, C, E, u)` says E extends C along the renumbering u of the variables, a structure on u whose axioms are its clauses (`ConeExtensionVariables`, …), the last that some renumbering w of the legs and some factor g embed the legs of C in E (`cone_leg_embedding(K, C, E, u, w, g)`). `cone_reads_along(C, D, σ)` says D has the legs of C at their sites and reads the body of C along the map σ of its assignments. `cone_same_variables(C, D)` says that the context D has the variables of the context C: the same arity and, at each variable, the same alphabet and the same sector. The legs and the bodies of the two contexts are free to differ, and so are the scalars their bodies are written over.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeAssignmentsDef` | `cone_assignments`: cone_context(A) → set(num → num) |
| `ConeTruncateDef` | `cone_truncate`: field_ops(A) → num → cone_context(A) → cone_context(A) |
| `ConeLevelDef` | `cone_level`: field_ops(A) → cone_context(A) → num → bool |
| `ConeSeparatingDef` | `cone_separating`: field_ops(A) → cone_context(A) → set(num) → (num → (num → num) → num → num) → bool — J and l are separating taps of C: legs with finitely many labels on which a nonzero coefficient of the body at x carries the label l(j, x), the labels telling the assignments apart |
| `ConeSeparatingLegs` | Separating taps are legs. |
| `ConeSeparatingFinite` | A separating tap has finitely many labels at every assignment. |
| `ConeSeparatingLabel` | A nonzero coefficient of the body at an assignment x carries the label l(j, x) on the tap j. |
| `ConeSeparatingApart` | Two assignments with the same labels on the taps are equal. |
| `ConeDecaysDef` | `cone_decays`: field_ops(A) → (A → real) → cone_context(A) → real → real → bool — the coefficients of C decay along its infinite legs at the rate e > 0 from M |
| `ConeDecaysRate` | The rate of decay is positive. |
| `ConeDecaysBound` | A nonzero coefficient of the body sits on each infinite leg at the label of a number, and its ν is at most M less e times the sum of those numbers. |
| `ConeContextOn` | `cone_context_on`: field_ops(A) → (A → real) → cone_context(A) → bool — a structure; axioms ConeAlphabets, ConeLegsInPlane, ConeOneFormat, ConeInfiniteLegs, ConeEventualLevel, ConeSeparatingTaps, ConeDecay |
| `ConeAlphabets` | Each variable of a context has a finite nonempty alphabet and a sector of positive length. |
| `ConeLegsInPlane` | The legs of a context stand in the plane. |
| `ConeOneFormat` | The body of a context has one format for all assignments. |
| `ConeInfiniteLegs` | A leg of the body with infinitely many labels is one of the legs of the context. |
| `ConeEventualLevel` | Every number from some number on is a level of the context: the body truncated there is at each assignment a nonzero tensor over the field on the legs. |
| `ConeSeparatingTaps` | Among the legs are separating taps: legs J with labels l, `cone_separating(K, C, J, l)`. |
| `ConeDecay` | The coefficients decay along the infinite legs at some rate e > 0 from some M, `cone_decays(K, ν, C, e, M)`. |
| `ConeFiniteLegsDef` | `cone_finite_legs`: cone_context(A) → bool — every leg of the body has finitely many labels at every assignment |
| `ConeTermDef` | `cone_term`: field_ops(A) → cone_context(A) → (num → num) → site_tensor(A, num → real) |
| `ConeTypeDef` | `cone_type`: cone_context(A) → prod(real, real) → ((num → num) → num) → bool |
| `ConeAssignmentPullDef` | `cone_assignment_pull`: num → (num → num) → (num → num) → num → num |
| `ConeLegEmbeddingDef` | `cone_leg_embedding`: field_ops(A) → cone_context(A) → cone_context(A) → (num → num) → (num → num) → ((num → num) → (num → num → num) → A) → bool — w and g embed the legs of C in E along u |
| `ConeLegEmbeddingOneToOne` | The legs of C go to distinct legs of E. |
| `ConeLegEmbeddingSites` | Each leg of C goes to a leg of E at its site. |
| `ConeLegEmbeddingFactorIn` | The factor takes its values in K. |
| `ConeLegEmbeddingFactorOutside` | The factor reads only the legs of E outside the image of the legs of C. |
| `ConeLegEmbeddingBody` | The body of E at an assignment is the body of C at its old part, read on the image legs, times the factor. |
| `ConeExtensionDef` | `cone_extension`: field_ops(A) → (A → real) → cone_context(A) → cone_context(A) → (num → num) → bool — E extends C along u: both are contexts, u sends the variables of C to distinct variables of E with their alphabets and sectors, and some w and g embed the legs of C in E along u; a structure on u; axioms ConeExtensionSource, ConeExtensionContext, ConeExtensionOneToOne, ConeExtensionVariables, ConeExtensionLegs |
| `ConeExtensionSource` | The context extended is a context. |
| `ConeExtensionContext` | An extension is a context. |
| `ConeExtensionOneToOne` | The renumbering of the variables is one-to-one on the variables of C. |
| `ConeExtensionVariables` | The renumbering sends each variable of C to a variable of E with its alphabet and sector. |
| `ConeExtensionLegs` | Some renumbering of the legs and some factor embed the legs of C in E along u. |
| `ConePlaceDef` | `cone_place`: cone_context(A) → (num → num → real) → cone_context(A) |
| `ConeReadsAlongDef` | `cone_reads_along`: cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool — D has the legs of C at their sites, and its body at x is the body of C at σ(x) |
| `ConeReadsAlongLegs` | D has the legs of C. |
| `ConeReadsAlongSites` | At the sites of the legs of C. |
| `ConeReadsAlongBodies` | The body of D at an assignment x is the body of C at σ(x). |
| `ConeSameVariablesDef` | `cone_same_variables`: cone_context(A) → cone_context(B) → bool |

## Members

### Coefficients of a body ([coefficients.go](coefficients.go))

| Member | Statement |
|---|---|
| `ConeCoeffAtTruncation` | A nonzero coefficient of the body of a context at an assignment is the coefficient of a truncation of the body at some level. |
| `ConeCoeffOffLegs` | At an assignment, a nonzero coefficient of the body of a context carries the label of zero at every number that is no leg. |
| `ConeCoeffInField` | Every coefficient of a term of a context at an assignment lies in the field. |
| `ConeCoeffShifted` | Read at the labels a choice y carries from the leg c on, a coefficient of the body of a context at an assignment is the coefficient at the labels y gives the legs where y carries the empty label on every index past them, and zero where it does not. |
| `ConeBodyOnLegs` | At an assignment the body of a context with `cone_finite_legs(C)` is a tensor on the legs. |
| `ConeBodyOffLegs` | Past the legs the body of a context has, at every assignment, the empty label alone. |
| `ConeBodiesAlong` | The bodies of a context over a field, read along a map of an index set into its assignments, have one format, only the empty label past the legs, coefficients in K, and nonzero coefficients only at choices of labels that are empty past the legs. |

### Extensions ([extensions.go](extensions.go))

| Member | Statement |
|---|---|
| `ConeExtensionPull` | The old part of an assignment of an extension is an assignment of the context. |
| `ConeExtensionPrefix` | Along an identity extension, truncation to the old variables is unchanged by first truncating to the new ones. Every old assignment lifts. |
| `ConeAssignmentPullIdentity` | Along the identity the old part of an assignment of a context is the assignment itself. |
| `ConeAssignmentPullTwice` | Along the identity, the old part at n variables of the old part at m ≥ n variables of an assignment is its old part at n variables. |
| `ConeExtensionSelf` | Every context extends itself along the identity. |
| `ConeExtensionCompose` | An extension of an extension of a context is an extension of it, along the composite renumbering. |
| `ConeJuxtaposeExtension` | Appending a tensor with field coefficients after the original legs gives an extension when the original variables and sites are preserved. |
| `ConeExtensionType` | A value of the type J in C, read at the old part of the assignment, has the type J in every extension of C. |
| `ConeTypeCompose` | A function of a value of the type I is a value of the type I. |

### Contexts with the same variables ([same_variables.go](same_variables.go))

| Member | Statement |
|---|---|
| `ConeAssignmentsSameVariables` | Two contexts with one arity and the same alphabet at each variable have the same assignments; the sectors are not read. |
| `ConeSameVariablesSym` | Having the same variables is symmetric: if D has the variables of C, then C has the variables of D. |

### The truncations of a context ([truncations.go](truncations.go))

| Member | Statement |
|---|---|
| `ConeTruncateContext` | A context truncated at one of its levels is again a context. |
| `ConeTruncateOnLegs` | At every level the truncated bodies of a context are tensors on the legs. |
| `ConeTapsSeparate` | Two assignments whose truncated bodies are nonzero at one choice of labels are equal. |
| `ConeBodiesSeparate` | Two assignments of a context whose bodies are both nonzero at one choice of labels are equal. |
| `ConeGroupedBodyFormat` | At a level of a context, the truncated bodies of the assignments have one format, and grouped at the sites of the legs they are tensors of one format on every finite set that holds those sites. |

### Truncated fields and levels ([truncation_levels.go](truncation_levels.go))

| Member | Statement |
|---|---|
| `ConeTruncateFields` | A truncation of a context has the context's variables, legs, sites and assignments, the truncated bodies for bodies, and finitely many labels on every leg. |
| `ConeLevelIffNonzero` | For a context, n is a level exactly when every term truncated at n is nonzero. |
| `ConeLevelUpward` | A level of a context stays a level at every higher level. |

### Contexts from contexts ([contexts.go](contexts.go))

| Member | Statement |
|---|---|
| `ConeAssignmentsFinite` | A context has finitely many assignments, and at least one. |
| `ConePlaceContext` | Placing the legs of a context at points of the plane gives a context. |
| `ConeEmbeddedContext` | Reading the body of a context along a one-to-one map of assignments into its assignments, the legs and their sites kept, gives a context, the new variables having finite nonempty alphabets and sectors of positive length. |
| `ContextLegSites` | A finite set of sites of the plane with the sites of the legs of two contexts is a finite set of sites of the plane, holding the set and the site of every leg. |
