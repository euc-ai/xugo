# tensor_tap — taps of a tensor and the tap bound for a tensor: monotone taps, the one-time pad, the walk and the ordinary tap bound

Taps of a tensor on numbered legs: T with k taps of g, `site_tapped(R, m, q, k, T, g)` (`tensor_family`), carries on k more legs the label of a value g read off the labels of T at the choice cut at m (`label_cut`). What T with one tap carries, and T with k + 1 taps as T with k taps and one more tap, are `tensor_family`'s (`SiteTappedOnce`, `SiteTappedStep`). The chapter holds a tensor read on the legs of one tap of it, monotone taps, the one-time pad and its placements, the walk of taps from a point of a set to a new site, and the ordinary tap bound (`OrdinaryTapBound`): where T has explicit taps of g at the sites of Z (`site_explicit_taps`, `site_tensor`), one more tap of g, a value below q, raises a tensor functional by at most the width its site adds to Z times log q.

## Members

### One tap ([one_tap.go](one_tap.go))

| Member | Statement |
|---|---|
| `UntappedTensorOnTapLegs` | A tensor T on m legs beside a tensor U on m + 1 legs with T's labels below m, the legs placed in the plane and the tap at b: T is a tensor on the m + 1 legs with the empty label alone at the tap, U and T have the same labels off the tap, the m + 1 legs stand in the plane, and T grouped with the tap's sites is T grouped at its own. |

### Taps of a tensor ([tap_monotone.go](tap_monotone.go), [readable_free.go](readable_free.go))

Here T is a nonzero tensor on m numbered legs and g a value below q read off its labels. The legs stand at sites of the plane, and the value is the functional at the tensor grouped at its sites.

| Member | Statement |
|---|---|
| `TapMonotoneTensor` | One more tap of g at a site of the plane does not lower the value. |
| `TapsMonotone` | T with k taps of g is valued at least as T with j ≤ k of them. |
| `TapMovedOntoLast` | T with n ≥ 2 taps of g is valued at least as with its first tap moved onto the site of its last. |
| `ReadableTapFree` | One more tap of g at a site where T has an explicit tap of g, a leg of T carrying the label of g, leaves the value unchanged. |

### The one-time pad ([padded_tensor.go](padded_tensor.go), [padded_relabeling.go](padded_relabeling.go), [padded_tap_coefficient.go](padded_tap_coefficient.go), [padded_placements.go](padded_placements.go), [padded_bound.go](padded_bound.go))

Let T have explicit taps of g at the sites of Z: at each of them stands a leg of T carrying the label of g. The padded tensor is T beside a one-time pad of q letters: one more leg, the tap, carries g plus the pad letter modulo q, and further legs, the pads, one for each leg of T standing in Z, all carry the pad letter. Placed in three ways it has the value of T, or of T with one tap of g, plus a width times log q (`PaddedPlacementWidth`, `PaddedPlacementShift`, `PaddedPlacementTap`), and the functional is convex in the placement, which bounds a tap at a point between a point of Z and a site x (`PaddedTapBound`).

| Member | Statement |
|---|---|
| `PaddedTensorOn` | With g below q where T does not vanish, the padded tensor is a tensor on the legs below 2m + 1: T's m legs, the tap, and m legs past it, the pads among them. |
| `PaddedNonzero` | The padded tensor is not zero when T is not, g being below q where T does not vanish. |
| `PaddedShiftedCoefficient` | At a choice of T's labels and a choice of labels of the diagonal of q letters on the tap and the pads, T's coefficient times the diagonal's is the padded tensor's coefficient at the two choices side by side with the letter of each pad shifted back, modulo q, by the value of g that T reads at the pad's site. |
| `PaddedRelabeling` | Shifting the letter of each pad back by the value of g that T reads at the pad's site relabels, site by site, T placed beside the diagonal of q letters on the tap and the pads onto the padded tensor placed the same way (`site_relabeling`). |
| `PaddedTapCoefficient` | T with one tap of g, beside the diagonal of q letters on the pads, has at a choice of labels reading h at the tap and c at a pad the padded tensor's coefficient at the choice with h + c modulo q at the tap. |
| `PaddedPlacementWidth` | With the pads at the sites of Z and the tap at a site x of the plane, the padded tensor has the value of T plus the width of Z with x times log q. |
| `PaddedPlacementShift` | With the pads at the sites of Z moved by v and the tap at a point a of Z with a − v in Z, the padded tensor has the value of T plus the width of Z times log q. |
| `PaddedPlacementTap` | With the pads at the sites of Z moved by b − a, for a point a of Z, and the tap at b, the padded tensor has the value of T with one tap of g at b, plus the width of Z times log q. |
| `PaddedTapBound` | One more tap of g at b = t·x + (1 − t)·a, for points a and e of Z with b − a = (1 − t)(a − e), raises the value of T by at most t times the increase of the width from Z to Z with x, times log q. |

### The tap bound for a tensor ([walk.go](walk.go), [ordinary_bound.go](ordinary_bound.go))

With explicit taps of g at the sites of Z, taps of g are set along the walk from a point a of Z to b in n steps, the tap i at the point a + (i/n)(b − a), and W(i) is the width of Z with the point i of the walk. Each tap is bounded by the pad (`TapWalkPadded`) and the bounds telescope along the walk (`TapWalkBound`). The first two taps are a mixture, at the weight 1/n, of taps at a, which cost nothing, and of two taps at fixed points, so n times the excess of one tap at b over the width b adds to Z stays bounded for every n, and the excess is not positive (`OrdinaryTapBound`).

| Member | Statement |
|---|---|
| `TapWalkPadded` | With taps at the points 1 to k of the walk, k ≥ 2, the tap at the point k + 1 raises the value by at most half the increase of the width when the point k + 2 joins Z with the points k − 2 and k, times log q. |
| `TapWalkStep` | With taps at the points 1 to k of the walk, k ≥ 2, the tap at the point k + 1 raises the value by at most half of W(k + 2) − W(k), times log q. |
| `TapWalkBound` | With k ≥ 2 taps along the walk, the value exceeds the value with the first two of them by at most half of W(k + 1) + W(k) − W(3) − W(2), times log q. |
| `OrdinaryTapBound` | With explicit taps of g, a value below q, at every point of a nonempty set Z of sites, one more tap of g at a site b of the plane raises the value of the grouped tensor by at most the increase of the width from Z to Z with b, times log q. |

### The tap bound at a level ([read_sites.go](read_sites.go), [moved_past.go](moved_past.go), [tapped_read.go](tapped_read.go))

| Member | Statement |
|---|---|
| `TapReadSitesBound` | Let a nonzero tensor T on indices placed in the plane have explicit taps of a value g below q at the sites of Z, and let g also be read off the labels placed at each of k ≥ 1 further sites. Then one tap of g at b raises the functional by at most the increase of the width of Z with those sites from without b to with b, times log q. |
| `TapMovedPastValue` | For a nonzero tensor T on m + L indices and a value g below q read off the first m labels, T with a tap of g set at the index m, at a site b, the later indices one further on, is valued at most as T with one tap of g after all its indices, at b. |
| `TappedReadFree` | Taps of g that each read the label of g off the labels placed at their own site do not raise the functional at T. |
