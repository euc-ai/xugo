# cone_tap_bound — the entropy bound for one more tap of a context, the parts of a tapped tensor, and taps that cost nothing

The entropy bound (`ConeTapBound`): one more tap of a value f raises the cone value by at most the width its site adds times the entropy of f. It is read on N copies of the context, through the two parts of a tapped tensor and the tap of a coarser code; the chapter ends with the taps that cost nothing, a value read at one site and the taps below the rear cone. The chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

## Members

### A value read at one site ([site_read.go](site_read.go), [site_read_free.go](site_read_free.go))

| Member | Statement |
|---|---|
| `ConeSiteReadTapRestriction` | The bodies of a context with a tap at a site a of a value read off legs that all stand at a, each leg with finitely many labels, are a restriction through truncations of the bodies of the context. |
| `ConeSiteReadTapRearValue` | A value read off legs of a context that all stand at one site a, each leg with finitely many labels, is tapped at a with no change of the value at any radius. |
| `ConeSiteReadTapFree` | A value read off legs of a context that all stand at one site a, each leg with finitely many labels, is tapped at a with no change of the cone value. |
| `ConeSiteReadTapRearFree` | A value read off legs of a context that all stand at one site a is tapped at a with no change of the value at any positive radius, whether or not the legs have finitely many labels. |
| `ConeSiteReadTapsContext` | In a context D let m distinct legs at each point of a set W carry the labels of m values that determine a value g. For a finite subset Z of W in the plane there is a context E with the variables, alphabets, sectors and assignments of D, its legs at sites of legs of D or at points of Z, that still reads the m values at each point of W, has an explicit tap of g at every point of Z, is worth at most D at every positive radius, and in which a further tap has a cone value at least that of the same tap in D. |

### The two parts of a tapped tensor ([part_letters.go](part_letters.go), [tap_parts.go](tap_parts.go))

For a value G that determines F where G is not 0, the tensor with rear taps of a tap of F is the sum of its terms over the assignments with G ≠ 0 and of its terms over those with G = 0. The first part is a restriction of the tap of G (`ConeTapPartCoarser`). The second is bounded through the tensor sharing the letters of its assignments, by a bound that falls as their share does (`ConeTapPartBound`). The functional at the sum of the two is at most the larger of its two values plus the width of the sites times log 2 (`ConeTapSplitBound`).

| Member | Statement |
|---|---|
| `ConePartLettersRestriction` | The part of the tensor with rear taps of a tapped context that keeps a set P of assignments, at a level and the radius r, is an integral restriction of the tensor sharing the letters of P times the untapped tensor with rear taps at a radius s. |
| `ConePartLettersBound` | The part of the tensor with rear taps of a tapped context that keeps a set P of assignments, at a level and the radius r, is worth at most the tensor sharing the letters of P, at sites that hold the rear points at s and at r and the tap's site, plus the untapped tensor with rear taps at the radius s. |
| `ConeTapSplitBound` | At a level of a context, on a finite set S of sites of the plane that holds the sites of the legs, the tap's site and the rear points of the sectors at r, with the assignments split into two nonempty classes, the functional at the tensor with rear taps of a tap is at most the larger of its values at the sums of the terms over the two classes, plus the width of S times log 2. |
| `ConeTapPartRelabel` | At a level of a context, the sum over a nonempty part P of the assignments of the terms of the tensor with rear taps of the tap of F is an integral restriction of the same sum for the tap of G, once G determines F on P. |
| `ConeTapPartKept` | At a level of a context with one more tap of a value G, the sum of the terms of the tensor with rear taps over the assignments with G ≠ 0 is an integral restriction of the sum over all the assignments. |
| `ConeTapPartCoarser` | At a level of a context and a radius r, for a value G that determines F where G is not 0, the functional at the sum, over the assignments with G ≠ 0, of the terms of the tensor with rear taps of the tap of F is at most the value of the tap of G at r plus the rear reference at r. |
| `ConeTapPartBound` | The part of the tensor with rear taps of a tapped context that keeps a nonempty set P of assignments, at a level and radii s ≤ r, is worth at most the rear reference at r, plus the value of the untapped context at s with its rear reference, plus the width of the origin with the tap's site times the logarithm of the size of P, less r times log(1/σ), σ the share of P among the assignments. |
| `ConeTapRefineBound` | At a level and radii s ≤ r, the value of the truncated tap of F is at most the value at r of the tap of a value G that determines F where G is not 0, or at most a bound that falls by r times log(1/σ), σ the share of the assignments with G = 0; either way up to the width of the sites times log 2. |

### The tap of a coarser code ([coarse_bound.go](coarse_bound.go))

| Member | Statement |
|---|---|
| `ConeTapCoarseRadiusBound` | In a context with explicit taps at Z of a code G below q of type I that determines a value F where G is not 0, the value at a radius r of the context with a tap of F at b is at most the value of the context at r plus the width b adds to Z beside the rear points of I at r times log q, or at most a bound that falls by r times log(1/σ), σ the share of the assignments with G = 0; either way up to the width of the sites times log 2. |
| `ConeTapCoarseBound` | In a context whose legs at each point of Z read m values that determine F, with a coarser code G below q of type I that keeps F where it is not 0, the cone value of the context with a tap of F at b is at most the value at r plus the width b adds to Z beside the rear points of I at r times log q, or at most a bound that falls by r times log(1/σ), σ the share of the assignments with G = 0; either way up to the width of the sites times log 2. |

### The entropy bound ([tap_bound.go](tap_bound.go), [depth_tap_bound.go](depth_tap_bound.go))

N copies of the tapped context are worth N times its cone value and are the copies with one tap of a code of the N values of f (`ConeCopiesValue`, `ConeCopiesTap`). The code has a coarser code below q with log q about N times the entropy (`ConeCopiesTypicalCode`), whose tap costs at most the width added times log q, off a share of the assignments that is too small to matter past some radius (`ConeTapCoarseBound`). Dividing by N and letting N, then the radius, grow gives the bound.

| Member | Statement |
|---|---|
| `ConeTapCopiesBound` | For every ε > 0, past some radius, N copies of the tapped context are worth at most N times the value of the context at the radius plus the width the tap's site adds there times the entropy and ε, up to an error that depends on the radius and not on N. |
| `ConeTapBound` | In a context with explicit taps of a value f of type I at a finite nonempty set Z of sites, one more tap of f at a site b raises the cone value by at most the increase of the width in I from Z to Z with b, times the entropy of f. |
| `ConeEntropyLogCard` | The entropy of a reading on a nonempty finite assignment space is at most the log size of any finite alphabet containing its values. |
| `ConeDepthTapBound` | A reading in a finite alphabet Q tapped at depth zero costs at most the new depth times the sector width at unit depth times log(card Q) to tap at a nonnegative depth. |

### Taps that cost nothing ([free_taps.go](free_taps.go))

| Member | Statement |
|---|---|
| `ConeTapCopyFree` | A value of type I with an explicit tap at a site a is tapped, with no change of the cone value, at any site b such that b − a lies in the rear cone of I. |
| `ConeReadTapFree` | A value read off taps standing above a site across a sector is tapped at that site with no change of the cone value: each tap carries a label that depends only on the variables whose sectors lie within the sector, and the site, less the site of each tap, lies in the rear cone of the sector. |
| `ConeLowTapFree` | Far enough down the vertical axis, a tap of any value of a context leaves its cone value unchanged, and so does the tap of that value read at the old part in every extension of the context. |
