# cone_restriction — restrictions of the bodies of contexts, side by side and sheared, and blocks of legs in another order

The [scalar and word tensors](../../site_tensor/words.go) supply the basic
terms. [Tensor families](../../tensor_family/README.md) supply their sums,
juxtaposition and truncation. [Integral restrictions of families](../../simultaneous_restriction/README.md)
compare them by `simultaneous_restriction`, integral maps at single sites that are the same for every member of the family, which is the notion a tensor functional reads. Where legs may be infinite the terms of contexts are compared by `truncation_restriction(K, ν, S, E, X, a, Y, b)`: on a fixed finite set S of sites, every truncation of the X(e), its legs grouped at the sites a, is a simultaneous restriction of some truncation of the Y(e), grouped at the sites b, the source level and the maps not depending on e. For legs with finitely many labels the two notions agree, and restrictions through truncations compose (`TruncationRestrictionFinite`, `TruncationRestrictionCompose`).

A symmetry of a context, `cone_symmetry(K, ν, S, C, Φ)`, is a map Φ of its assignments along which its body is a restriction through truncations of itself, on the sites S. The chapter holds the restrictions of the bodies of contexts: at the levels, of the value, of two bodies side by side and sheared, of blocks of legs exchanged, and their lifts beside a body.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeSymmetryDef` | Φ is a symmetry of the context C on the sites S: the bodies of C at Φ(z), for the assignments z of C, are a restriction through truncations of the bodies at z, every leg at its site. |

## Members

### Restrictions of the bodies ([value_restriction.go](value_restriction.go))

| Member | Statement |
|---|---|
| `ConeLevelRestriction` | Under a restriction through truncations from the bodies of C to those of D, two contexts on the same variables, each level of D whose truncated terms are nonzero has a value at the radius at most that of some such level of C. |
| `ConeValueRestriction` | Between two bodies on the same variables, a simultaneous integral restriction of the terms through truncations does not increase the value at any radius, nor the cone value. |

### Restrictions of bodies side by side ([beside_restriction.go](beside_restriction.go))

| Member | Statement |
|---|---|
| `ContextRestrictionSites` | The sites of two restrictions, finite sets of the plane, together with the sites of the legs of two contexts are a finite set of the plane that holds each. |
| `ContextBesideRestriction` | If M is a symmetry of C and N one of D, on sites in the plane, each a map of the context's assignments to themselves, then the bodies at M(f(e)) and N(g(e)) side by side restrict through truncations, on a set of sites of the plane, from the bodies at f(e) and g(e) side by side, for assignments f(e) of C and g(e) of D indexed by any set. |
| `ContextShearRestriction` | If in each of two contexts the body at z beside the body at M(z′, z) restricts through truncations from the body at z beside the body at z′, for all pairs of assignments, then the bodies of the two contexts at f₁(e) and g₁(e), beside their bodies at M(f₂(e), f₁(e)) and N(g₂(e), g₁(e)), restrict through truncations, on a set of sites of the plane, from the bodies at f₁(e) and g₁(e) beside those at f₂(e) and g₂(e). |

### Lifts beside a body ([beside_lift.go](beside_lift.go))

| Member | Statement |
|---|---|
| `ProbeBesideLift` | A symmetry of a context D, a map of its assignments to themselves, lifts to the bodies of a context C beside D's, on any finite set of sites holding the symmetry's sites and the sites of the legs. |
| `ProbeOccurrenceLift` | Where the body of a context D occurs in the body of C, on some of C's legs and times a factor that reads the other legs, a restriction through truncations of pairs of D's bodies side by side, the first kept, lifts to the bodies of C beside D's, the first of the pair read at the occurrence, on any finite set of sites holding the restriction's sites and the sites of the legs. |

### Blocks of legs in another order ([swap_value.go](swap_value.go))

Each law here exchanges or merges blocks of legs, every leg keeping its site. At every level the truncated body of blocks set side by side is the truncated blocks side by side, each block having its infinite legs among its own, so grouped at their sites the two orders restrict to each other; two contexts whose terms restrict to each other at every positive level have one cone value (`ConeMutualRestrictionValue`), a truncation restricting to every higher one (`ConeTruncationCut`). A tap is a block of one leg, so two taps commute and a tap moves past a block (`ConeTapsCommute`, `ConeTapsGather`) by `ConeSwapAfterValue`.

| Member | Statement |
|---|---|
| `ConeTruncationCut` | On a finite set of sites that holds the sites of the legs, the terms of a context truncated at a level, each grouped at its sites, are a simultaneous integral restriction of the terms truncated at any higher level. |
| `ConeSwapValue` | Two contexts on the same variables whose bodies are, at each assignment x, the bodies of contexts P and Q at f(x) and g(x) side by side, P's legs first in the one and Q's first in the other, each leg at its own site, have one cone value. |
| `ConeSwapAfterValue` | Two contexts on the same variables whose bodies are, at each assignment, three blocks of legs side by side, the first block in front and the two others in the one order and in the other, each leg at its own site, have one cone value. |
| `ConeSwapReadings` | Two blocks of tensor readings following the same prefix may exchange places even when the three blocks read overlapping variables. |

### Restriction both ways at every level ([mutual_restriction.go](mutual_restriction.go))

| Member | Statement |
|---|---|
| `ConeMutualRestrictionValue` | Two contexts on the same variables whose truncated terms, grouped at their sites, restrict simultaneously to each other at every positive level, on a finite set of the plane holding the sites of both, have one value at every radius and one cone value. |
