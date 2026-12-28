# cone_tap — one more tap of a context: the tapped context, its levels and terms, monotonicity, two taps, and the tap bound at a level

One more tap of a context, `cone_tap(K, C, f, b)`: the chapter holds what the tapped context is, its levels and terms, that a tap does not lower the value (`ConeTapMonotone`), the laws of two taps, and the bound on one more tap at a level (`ConeTapLevelBound`).

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeTapDef` | `cone_tap`: field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → cone_context(A) |
| `ConeExplicitTapDef` | `cone_explicit_tap`: field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → bool |

## Members

### One more tap of a context ([tap_context.go](tap_context.go), [explicit_taps.go](explicit_taps.go), [tap_levels.go](tap_levels.go), [tap_monotone.go](tap_monotone.go))

`cone_tap(K, C, f, b)` adds to a context one leg, at the site b, that carries at each assignment the label of the value of f there: its body is the body of C beside the word of that label. The chapter's table names the word, `«tapWord»(X, f, x)`, and the labels of its one leg, `«tapLabels»(X, f)`: the labels of f's values on the assignments of X, the empty label past it.

| Member | Statement |
|---|---|
| `ConeTapContext` | Adding a tap of a value to a context gives a context that extends it along the identity and has an explicit tap of the value at the new site. |
| `ConeTapWord` | The word a tap of a value f puts beside the body of a context at an assignment is a nonzero tensor on one leg, whose labels are those of the finitely many values of f on the assignments, and is its own truncation at every level. |
| `ConeTapStructure` | A tap of f at a point b of the plane gives a context; the labels of f's values on the assignments of C are finitely many; and where the tapped body does not vanish at a choice of labels, C's body does not vanish at the labels cut back to C's legs, and the new leg reads f's value. |
| `ConeTapFiniteLegs` | The legs of a context with finitely many labels keep finitely many with one more tap. |
| `ConeTapFields` | A context with one more tap keeps the variables with their alphabets and sectors, has one more leg, at the tap's site, after the legs of the context at their sites, has for body at an assignment the body of the context beside the tap's word, and has the assignments and, at every radius, the rear words and the rear reference of the context. |
| `ConeTapLabels` | At an assignment the body of a context with one more tap carries the context's labels on the context's legs, the labels of the tapped value's values on the new leg and the empty label past it. |
| `ConeTapKeepsLegLabel` | A leg of a context that carries one label at every assignment is a leg of the context with one more tap, at the same site, and carries the same label there. |
| `ConeExtensionExplicitTap` | An explicit tap of f at a site a in C is an explicit tap, at a, of f read at the old part of the assignment in every extension of C. |
| `ConeTapKeepsExplicitTap` | Tapping a value at a site of the plane keeps every explicit tap of the context. |
| `ConeTapTruncatedBody` | At an assignment of a context and at every level, the truncated body of the context with one more tap is the truncated body of the context beside the tap's word. |
| `ConeTapLevel` | A level of a context is a level of the context with one more tap. |
| `ConeTapTermSplit` | At a level, over a set of assignments and on a finite set S of sites holding the sites of the legs and the tap's site b, the truncated body of a tap grouped at its sites is the truncated body beside the tap's word, grouped; it and the grouped body times the tap's word placed at b restrict to each other. |
| `ConeTruncateTapBacked` | At every level, the truncation of a context with one more tap and the truncation of the context with that tap added have one tensor with rear taps. |
| `ConeTapSumRestriction` | The bodies of a context are an integral restriction, through truncations, of the bodies of the context with one more tap: at every level the old truncated bodies are the tapped ones with the labels of the new leg summed, one map with every entry one. |
| `ConeTapMonotone` | One more tap of a value at a site of the plane does not lower the value of a context at any radius, nor its cone value. |

### Two taps ([two_taps.go](two_taps.go))

| Member | Statement |
|---|---|
| `ConeTapsCommute` | Two taps added to a context in either order give one cone value. |
| `ConeTapsGather` | The product of P with a tap of g at b and Q with a tap of h at b has the cone value of the product of P and Q with a tap at b of h, read at Q's part of the assignment, and then one of g, read at P's part. |
| `ConeTapsMerge` | A tap of g and then a tap of h at one site b have the cone value of one tap at b of a value that tells apart exactly the assignments the pair of g and h tells apart. |

### The terms of a tapped context ([tap_terms.go](tap_terms.go))

At a level of a context the tensor with rear taps of the truncation is the sum over the assignments of its terms, the truncated body grouped at the sites times the basis tensor of the rear word (`ConeBackedTruncation`).

| Member | Statement |
|---|---|
| `ConeTapRearSites` | The sites of a context at a radius and one more point b of the plane are finitely many points of the plane, among which stand the legs of the context, b, the origin and the rear points of every sector. |
| `ConeBackedPartOn` | At a level of a context, on a finite set S of sites that holds the sites of the legs and the rear points of the sectors at r, the terms of the tensor with rear taps are tensors on S of one format, and their sum over a nonempty part of the assignments is not zero. |
| `ConeTapPartOn` | At a level of a context, on a finite set S of sites that holds the sites of the legs, the site of one more tap and the rear points of the sectors at r, the terms of the tensor with rear taps of the tapped context are tensors on S of one format, and their sum over a nonempty part of the assignments is not zero. |
| `ConeTapTermLabel` | A nonzero coefficient of a term of the tensor with rear taps of a context with one more tap of f, at an assignment x, carries the label of f(x) on the tap's leg. |
| `ConeTapWordsRelabel` | Over a set of assignments on which a value G determines a value F, the words the taps of F put beside the body, grouped at the tap's site b, restrict simultaneously, on a finite set of sites holding b, from the words of the taps of G. |
| `ConeTapWordPlaced` | The word a tap of a value puts beside the body at an assignment, grouped at the one site b, is the basis tensor of a word of one format for all the assignments, with finitely many labels at every site and the empty label alone off b. |

### The tap bound at a level ([lettered_taps.go](lettered_taps.go), [level_bound.go](level_bound.go))

For a context whose legs have finitely many labels the tensor with rear taps has the value of its placed lettered tensor (`ConeBackedListedValue`), where a tap of the context is a tap of a tensor. A value f of type I is read there at its explicit taps and, off the letters standing at each rear point of I, at that point (`RearLettersRead`), so one more tap costs at most the width its site adds to those sites, times log q (`TapReadSitesBound`, `ConeBackedTapBound`); a truncation is such a context (`ConeTapLevelBound`).

| Member | Statement |
|---|---|
| `LetteredSupport` | Where the lettered tensor of a context does not vanish at a choice of labels, the assignment read off the choice's labels on the legs is an assignment whose body does not vanish there, and the choice carries its letters on the rear indices. |
| `LetteredTapCoefficient` | The lettered tensor of a context with one more tap of f reads, at a choice of labels, the lettered tensor of the context at the choice with the tap's leg taken out, where that leg carries the label of f at the assignment whose body does not vanish at the choice's labels on the legs, and zero where it carries another. |
| `RearLettersRead` | For a listing of the extended pairs of a context for a set of sectors holding I, a value f of type I and a rear point c of I at a radius r > 0: where the lettered tensor does not vanish at a choice of labels, an assignment spelled by the choice on the rear indices standing at c has the value of f of the assignment read off the legs. |
| `ConeBackedTapBound` | In a context whose legs have finitely many labels, with explicit taps at a set Z of sites of a value f of type I below q, at a radius r > 0 one more tap of f at b raises the functional at the tensor with rear taps by at most the increase of the width of Z with the rear points of I at r, from without b to with b, times log q. |
| `ConeTapLevelBound` | In a context with explicit taps of a value f of type I, below q, at a set Z of sites, at a level n and a radius r > 0 one more tap of f at b raises the value of the truncation at the radius by at most the increase of the width of Z with the rear points of I at r from without b to with b, times log q. |
