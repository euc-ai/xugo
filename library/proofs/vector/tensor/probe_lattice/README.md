# probe_lattice — the cost and supply of a reading in a context, and the modular lattice of probes

The chapter measures what it costs to read a value of a context in a prescribed way, when other readings may already be there. It is stated for any tensor functional p of a field K with the valuation -ν, and every cost is a difference of cone values.

Its cost `probe_cost(K, p, C, F, f)` is the cone value after the attachment less the cone value of C and the seed value of F, the cone value of the seeds alone. `probe_supplied(K, ν, p, C, F, f)` says the cost is zero in every extension of C over K and ν, and `probe_occurs(K, C, F, f)` that the factors of the reading are already in the body, on some legs w, with some seed values h and a factor e on the other legs, which `probe_occurrence(K, C, F, f, w, h, e)` names. The rules of cost and supply are these: the cost is at least zero, an occurrence and a constant are supplied, the cut rule, the supplied arguments form a subgroup, a tap is copied to every site whose difference from it lies in the rear cone of its sector, and a value is tapped low enough while a high enough tap supplies any given probe.

**Changing the context of a reading.** Suppose that $C$ extends to $D$ by the identity on variables, with the same arity, leg count and sites. Suppose also that the bodies restrict to one another through truncations. Each restriction bounds the value of its target, giving equality of the two cone values by `ProbeBaseValue`. When one attaches the same reading to both, extend the leg map by fixing every new leg. The factor on the old legs uses the restriction of the assignment to the original variables. Give it value zero if any label beyond the last new leg is nonempty. In that case the probe coefficient vanishes there as well. This gives `ProbeAttachLift`. To carry a restriction through attachment, use the same probe body as the extra factor on the two sides and enlarge the finite set of sites to contain those of both blocks (`ProbeAttachBaseRestriction`). The identity on variables identifies the old alphabets and sectors, so an argument in $C$ is also valid in $D$. Thus `ProbeAttachParallel` recovers all the hypotheses for another reading.

`probe_length` is the cone value of a probe less its seed value, `probe_join` reads two probes on one port, and `probe_defect(K, p, G, F)` is the length of the join less the length of F. The defect is the greatest cost of G at an argument at which F is supplied (`ProbeDefectBound`, `ProbeDefectAttained`), so `probe_below`, a zero defect, is the order "supply of F gives supply of G" (`ProbeOrderSupply`), and `probe_equivalent` says two probes are below each other. With the meet `probe_meet`, a reading through a witness, the probes on one group and sector form a modular lattice on which length is a valuation (`ProbeMeetLattice`, `ProbeModularLaw`, `ProbeContraction`).

The tap at a site is the probe `probe_tap`, and `probe_above_floor(K, p, X, I, a, F)` says that a is a point of the plane and the tap at a is below F. For a probe above the floor, `probe_capacity` is the difference of the two lengths: it bounds the cost at an argument tapped at the floor and is attained at a fresh variable. `probe_list_attach` attaches the readings of a list one after another, each value read on the variables of the context. A list of readings has a joint cost `probe_list_cost` and, with floors, a deficit `probe_list_deficit`, which passing to fewer readings or smaller probes does not increase. A restriction through truncations between the bodies of two contexts with the same variables, the relation `cone_same_variables` of [cone_context](../cone_value/cone_context/README.md), passes to the two contexts with one list of readings attached. A list of taps attached to a context whose body is a word on its legs gives a word again, with one more leg for each tap.

A homomorphism α from X to Y carries probes both ways at a fixed floor: `probe_pull` reads a probe on Y at the image of a port in X, and `probe_transfer` is the greatest probe on Y below a given one whose pull is below a given probe on X. Pull preserves joins and does not increase defects or capacities, preserves both along a surjection, and is an isomorphism of intervals, up to equivalence, wherever it preserves one difference of lengths (`ProbePullInterval`).

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ProbeSuppliedDef` | `probe_supplied`: field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool |
| `ProbeJoinDef` | `probe_join`: field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A) |
| `ProbeDefectDef` | `probe_defect`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → cone_probe(A) → real |
| `ProbeBelowDef` | `probe_below`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → cone_probe(A) → bool |
| `ProbeEquivalentDef` | `probe_equivalent`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → cone_probe(A) → bool |
| `ProbeAboveFloorDef` | `probe_above_floor`: field_ops(A) → (site_tensor(A, num → real) → real) → group_ops(num) → prod(real, real) → (num → real) → cone_probe(A) → bool |
| `ProbeTransferDef` | `probe_transfer`: field_ops(A) → (num → num) → cone_probe(A) → cone_probe(A) → cone_probe(A) |
| `ProbeMeetDef` | `probe_meet`: field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A) |
| `ProbePullDef` | `probe_pull`: field_ops(A) → (num → num) → group_ops(num) → (num → real) → cone_probe(A) → cone_probe(A) |
| `ProbeCapacityDef` | `probe_capacity`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → (num → real) → real |
| `ProbeListAttachDef` | `probe_list_attach`: field_ops(A) → cone_context(A) → (num → cone_probe(A)) → (num → (num → num) → num) → num → cone_context(A) |
| `ProbeListCostDef` | `probe_list_cost`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → (num → cone_probe(A)) → (num → (num → num) → num) → num → real |
| `ProbeListDeficitDef` | `probe_list_deficit`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → (num → cone_probe(A)) → (num → (num → num) → num) → (num → num → real) → num → real |
| `ProbeListJoinDef` | `probe_list_join`: field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → (num → cone_probe(A)) → num → cone_probe(A) |
| `ProbeCorrectionDef` | `probe_correction`: field_ops(A) → (num → num) → group_ops(num) → prod(real, real) → (num → real) → cone_probe(A) → cone_probe(A) |

## Members

### The cost is at least zero ([cost_nonneg.go](cost_nonneg.go), [translated_cost.go](translated_cost.go), [tap_cost.go](tap_cost.go), [tap_determination.go](tap_determination.go))

| Member | Statement |
|---|---|
| `ProbeConstantSupplied` | Every context supplies every probe at a constant argument. |
| `ProbeCostNonneg` | The cost of a reading in a context is at least zero. |
| `ProbeTapDeterminedCost` | If the probe argument determines a label on assignments, an ordinary tap of that label at the same site costs at most the probe tap. |
| `ProbeTranslateOrigin` | A probe moved by the point of height zero on the vertical axis is the probe itself. |
| `ProbeTranslateCostConvex` | The cost of a reading of a probe moved by t along the vertical axis is convex in t. |
| `ProbeShiftSites` | The shifts of a probe by its assignments are symmetries of its context on one finite set of sites of the plane. |
| `ProbeTranslateShiftSites` | Translated by a vector, a probe's shifts are symmetries on its sites so translated. |
| `ProbeTapCopyFree` | A copy of an explicit tap of an argument, at a site whose difference from the tap's lies in the rear cone of the port's sector, costs nothing in a context and in the context with the probe's reading attached. |
| `ProbeTapCopies` | Copies of an explicit tap of an argument, at finitely many sites whose differences from the tap's lie in the rear cone of the port's sector, cost nothing in a context and in the context with the probe's reading attached. |
| `ProbeExplicitTapShift` | Where the probe's shifts are symmetries of its context on a set Z of sites of the plane and the context taps the argument explicitly at every site of Z, attaching the probe at the argument has the cone value of attaching it at the identity. |
| `ProbeExplicitTapControls` | For a probe there is a height b such that its reading costs nothing in any context with an explicit tap of the argument on the vertical axis at least b above the probe's vertical shift. |
| `ProbeLowCostZero` | Moved far enough down the vertical axis, a probe's reading costs nothing in a context. |

### Occurrences ([occurrences.go](occurrences.go), [occurrence_shear.go](occurrence_shear.go), [seed_change.go](seed_change.go))

| Member | Statement |
|---|---|
| `ProbeOccurrenceShift` | Where a reading F(f) occurs in a context, the cost of F at an argument g is its cost at the product of g and f. |
| `ProbeOccurrencePull` | Where a reading F(f) occurs in a context, it occurs in every extension of the context at the value f read on the variables of the context, which is an admissible argument there. |
| `ProbeOccurrenceSupplied` | A context supplies every reading that occurs in it. |
| `ProbeOccurrenceShear` | Where F(f) occurs in a context on the legs w, with the seed values h and the factor e, attaching the reading F(g) and shearing it, the port reading the product of g and f and the copy of each seed i multiplied by h(i), keeps the cone value. |
| `ProbeSeedChange` | Changing the copy of each fresh seed of an attached reading by a bijection of the seed's alphabet, which may read the old variables of sectors within the seed's, gives a context with the cone value of the attached context. |
| `ProbeSeedShift` | Multiplying each fresh seed of an attached reading by a value of the context, of the seed's type and in its alphabet, gives a context with the cone value of the attached context. |
| `ProbeSeedInverse` | Replacing the copy of each fresh seed of an attached reading by its inverse in the seed's group gives a context with the cone value of the attached context. |

### The cost at an inverse ([cost_inverse.go](cost_inverse.go))

| Member | Statement |
|---|---|
| `ProbeCostInverse` | A probe costs the same at an argument and at its inverse. |

### Joins ([join.go](join.go), [join_swap.go](join_swap.go))

| Member | Statement |
|---|---|
| `ProbeJoinData` | The join of two probes F and G with one group at the port has F's variables followed by G's seeds, with their alphabets and groups, F's sector at the port and F's legs followed by G's at their sites; its body at an assignment is F's body at the assignment's first part beside G's body at the port and G's seeds, and its sum and opposite act on the two parts as F's and G's do. |
| `ProbeJoinParts` | An assignment of the join of two probes F and G on one group and sector splits into an assignment of each: its letters on F's variables, and its letter at the port followed by its letters on the copies of G's seeds. |
| `ProbeJoinSeeds` | The seeds of the join of two probes with one identity at the port are the product of their two contexts of seeds. |
| `ProbeJoinOn` | The join of two probes on one group and sector is a probe on them, and its seed value is the sum of the two seed values. |
| `ProbeCapacityValuation` | Capacity at a floor is a valuation on the probes on one group and port sector: the capacities of the join and of the meet of two probes add up to the capacities of the two. |
| `ProbeJoinSwapValue` | The contexts of the joins of two probes on one group and sector, in the two orders, have one cone value. |
| `ProbeLengthIncreasing` | For G below F, the length of F exceeds the length of G by the directed defect of F given G. |
| `ProbeEqualLengthEquivalent` | Two probes on one group and sector, one below the other and of one length, are below each other. |

### Taps and translations ([tap_defect.go](tap_defect.go), [length_translation.go](length_translation.go))

| Member | Statement |
|---|---|
| `ProbeTapDefect` | The directed defect of the tap at b given the tap at a is the increase of the width in the sector from {a} to {a, b}, times the logarithm of the group's order. |
| `ProbeLengthTranslation` | A probe translated by a vector has its length grown by the width of the vector in the port sector times the logarithm of the group's order. |
| `ProbeDefectTranslation` | Translating two probes together by a vector keeps their directed defect. |

### Transfers ([transfer.go](transfer.go))

| Member | Statement |
|---|---|
| `ProbeTransferData` | The transfer of B under α with the upper bound F has for variables the port, then B's variables with the witness first, then F's seeds, each with its alphabet, sector and group, and B's legs followed by F's at their sites; its body at an assignment is B's body at the letters of B's variables beside F's body at the quotient of the port by the witness's image and at the letters of F's seeds. |
| `ProbeTransferParts` | An assignment of the transfer of a probe B under a homomorphism with the upper bound F splits into an assignment of each probe, its letters on B's variables and the quotient of the port by the witness's image followed by its letters on F's seeds, and the two parts give the assignment back. |
| `ProbeTransferPartsHom` | The sum and the opposite of assignments of a transfer act on the two parts as the sum and the opposite of the two probes do. |
| `ProbeTransferContext` | The context of the transfer of a probe on X under a homomorphism from X to Y, with upper bound a probe on Y of the same port sector, is a context. |
| `ProbeTransferAlong` | A map of the assignments of a transfer that acts on the two parts of an assignment by maps of the two probes' assignments carries symmetries of the two probes' contexts along those maps to a symmetry of the transfer's context along it, on some set of sites of the plane. |
| `ProbeTransferOn` | The transfer of a probe on X under a homomorphism from X to Y, with upper bound a probe on Y of the same port sector, is a probe on Y with that sector. |

### Independent lists of readings

| Member | Statement |
|---|---|
| `ProbeAttachBaseRestriction` | A restriction on two contexts with the same assignments and sites persists after attaching a common reading. |
| `ProbeAttachLift` | An identity extension with equal variable and leg counts persists under a common probe attachment. |
| `ProbeBaseValue` | Mutual restrictions of the two bodies compare their cone values in both directions. |
| `ProbeAttachParallel` | A common reading preserves the identity extension, matching sites and both restrictions of the bases. |
| `ProbeListBaseChange` | An ordinary list has the same price after a change of base preserving the variables, the sites and both restrictions. |
| `ProbeAttachTapData` | For a surjective reading the attached tap and the cone tap agree on the active variables, sites and bodies. |
| `ProbeBaseActive` | Changing unused entries and values outside the assignments preserves the comparison of two bases. |
| `ProbeListExtension` | Attaching a list of probes gives an extension along the identity on the original variables or the original context itself. |
| `ProbeListProductRight` | Attaching readings of the right variables commutes with adjoining an independent left factor. |
| `ProbeListCostProductRight` | A left factor independent of the readings leaves their cost unchanged. |
| `ProbeListCostSplit` | The cost of a list is the cost of its prefix plus the cost of the remaining probes on the extended context. |
| `ProbeListCostProductLeft` | Readings on the left factor cost the same in the product. A permutation moves their new variables past the right factor. |
| `ProbeListCostCongruence` | Two lists agreeing on the specified prefix have identical costs for that prefix. |
| `ProbeListProductCost` | A shuffle of two lists of independent readings costs the sum of their separate costs. |

### Lists of readings ([list_attach.go](list_attach.go), [list_translate_convex.go](list_translate_convex.go), [list_replace_bound.go](list_replace_bound.go))

| Member | Statement |
|---|---|
| `ProbeListAttachExtension` | Attaching a finite list of readings to a context gives an extension of the context along the identity, each value read on the variables of the context. |
| `ProbeListAttachArity` | Attaching readings to a context does not lower its number of variables. |
| `ProbeListAttachCongruence` | Attaching n readings reads the first n alone: two lists that agree below n, with their values, attach alike. |
| `ProbeListAttachAppend` | Attaching a list F of n readings followed by a list G is attaching G to the context with F attached, each value of G read on the variables of the context. |
| `ProbeListCostAppend` | The joint cost of a list F followed by a list G is the joint cost of F plus the joint cost of G in the context with F attached. |
| `ProbeListCostOne` | The joint cost of a list of one reading, a probe at an admissible argument of a context, is the cost of the reading. |
| `ProbeListTranslateCostConvex` | The joint cost of a list of readings is convex in the vector of their vertical displacements. |
| `ProbeListReplaceBound` | Replacing probes at fixed arguments raises the joint cost by at most the sum of the directed defects of the new probes from the old ones. |
| `ProbeListAttachAfter` | Readings attached before others add at least their seed values: the cone value of a list H attached after a list G is at least the cone value of H attached alone plus the seed values of the probes of G. |
| `ProbeListAttachOccurs` | Each reading of a finite list attached to a context occurs in the attachment of the whole list, on its value read on the variables of the context, and that value is an admissible argument there. |
| `ProbeListAttachReadsOld` | Attaching k readings reads each value at the old part of an assignment, its letters on the variables of the context: with one list of probes, two lists of values whose first k agree at every old part attach alike. |
| `ProbeListAttachBaseRestriction` | Where the bodies of a context D are a restriction through truncations, on sites of the plane, of the bodies of a context C with the same variables, attaching one finite list of readings to each, probes at admissible arguments of C, gives two contexts with the same variables, and the bodies of D with the list attached are a restriction of the bodies of C with the list attached, on some set of sites of the plane. |
| `ProbeTapListBody` | Attaching k taps to a context whose body at each assignment is a word on its legs, each tap that of a group at a site and attached at a function of the assignment, gives a context with the same variables and k more legs, the new legs at the sites of the taps. Its body at an assignment of the context is the word that carries the context's letters on the context's legs and then, on the leg of each tap, the label of the tapped value among the labels of the tap's group. Nothing is asked of the groups, the sectors or the sites. |
| `ProbeTapListFormat` | The format of the word with k taps attached is finite on each of its legs where the format of the context's word is finite on the context's legs and the groups of the taps are finite, is the zero label beyond its legs, and holds every letter of the word at an assignment where the context's format holds the context's letters and the tapped values lie in their groups. |
| `ProbeListAttachOldVariables` | Attaching a list of readings keeps the old variables: at each variable of the context the attachment has the context's alphabet and sector, and an assignment of the attachment, read on the variables of the context, is an assignment of the context. Nothing is asked of the context, the readings or their values. |

### Pulls along homomorphisms ([probe_pull.go](probe_pull.go))

| Member | Statement |
|---|---|
| `ProbeArgumentHomomorphism` | A homomorphism from X to Y carries an admissible argument of a context in X to one in Y. |
| `ProbeTapSuppliedHomomorphism` | Where a context supplies at an argument the tap of a finite abelian group X at a site of the plane, it supplies at the image of the argument under a homomorphism to a finite abelian group Y the tap of Y at that site. |
| `ProbePullCompose` | Pulls along homomorphisms of finite abelian groups compose: the pull along α of the pull along β and the pull along the composite of α and β are below each other. |

### Cards ([cards.go](cards.go))

| Member | Statement |
|---|---|
| `ProbeCutRule` | If a context supplies F(f), and with F(f) attached supplies G(g) for a value g of the context, then the context supplies G(g). — card |
| `ProbeSuppliedShift` | If a context supplies F(f), the cost of F at an argument g is its cost at the product of g and f. — card |
| `ProbeSuppliedSubgroup` | The arguments at which a context supplies a probe are closed under quotients, so they form a subgroup of the admissible arguments. — card |
| `ProbeExplicitTapSupplied` | A context with an explicit tap of a value at a site supplies the tap probe of that value there, whatever group and valid type the value is given. — card |
| `ProbeTapCopySupplied` | A value tapped at a site is tapped at every site whose difference from it lies in the rear cone of the value's sector. — card |
| `ProbeLowTapSupplied` | Every value of a context is tapped at every point of the vertical axis that is low enough. — card |
| `ProbeHighTapSupplies` | For every probe there is a height at and above which a tap of an admissible argument on the vertical axis supplies the probe at that argument. — card |
| `ProbeDefectAttained` | The directed defect of G given F is the cost of reading G at the port of F in the context of F, which supplies F at its port; it is at least zero. — card |
| `ProbeDecoupling` | Reading a probe at the product of a value of one context with a value of a separate context costs at least as much as reading it at the first value in the first context alone. — card |
| `ProbeDefectBound` | In a context that supplies F(f), the cost of G(f) is at most the directed defect of G given F. — card |
| `ProbeOrderSupply` | G is below F exactly when every context that supplies F at an admissible argument supplies G at it. — card |
| `ProbeBetweenTaps` | Every probe lies between two taps on the vertical axis: above every tap that is low enough and below every tap that is high enough. — card |
| `ProbeJoinSupply` | A context supplies the join of two probes at an argument exactly when it supplies both. — card |
| `ProbeDefectTriangle` | Directed defects obey the triangle inequality: the defect of H given F is at most that of G given F plus that of H given G. — card |
| `ProbeReplaceBound` | At one argument in one context, the cost of G is at most the cost of F plus the directed defect of G given F. — card |
| `ProbeTransferWitness` | To supply a transfer at an argument f it is enough to have a witness g at which the first probe is supplied, the second being supplied at the quotient of f by the image of g. — card |
| `ProbeTransferAttached` | With a transfer attached at an argument f, the context supplies the first probe at the fresh witness and the second at the quotient of f by the witness's image. — card |
| `ProbeMeetLattice` | The meet of two probes on one group and sector is a probe below both and above every probe below both, and length is a valuation: the lengths of join and meet sum to the lengths of the two probes. — card |
| `ProbeModularLaw` | The lattice of probes on one group and sector is modular: for U below W, the join of U with the meet of V and W and the meet with W of the join of U and V are equivalent. — card |
| `ProbeContraction` | Joining or meeting with a fixed probe does not increase a directed defect. — card |
| `ProbeCapacityDefect` | For a probe above the tap at a floor, the capacity at the floor is the directed defect of the probe given the tap, at least zero. — card |
| `ProbeCapacityBound` | For a probe above the tap at a floor, the cost of a reading at an argument tapped at the floor is at most the capacity. — card |
| `ProbeDepthCapacity` | The capacity from depth $a$ to depth $b$ is $(b-a)$ times the sector width at unit depth times the logarithm of the size of the group. The identity holds at signed depths in either order. |
| `ProbeCapacityFresh` | On a fresh variable ranging over the whole group with the port sector, tapped only at the floor and independent of the rest of the context, a probe above the floor costs exactly its capacity. — card |
| `ProbeListCostOrder` | The joint cost of a finite list of readings on values of a context does not depend on the order of the list, and is at least the joint cost of each initial part. — card |
| `ProbeListDeficit` | For a list of readings with floors, each probe above the tap at its floor and each argument tapped there, the deficit is at least zero and does not decrease when readings are adjoined. — card |
| `ProbeListSubprobes` | Lowering the probes of a list does not increase its deficit at any floors; so a list of zero deficit keeps zero deficit under passing to fewer readings and to smaller probes above the floors. — card |
| `ProbePullOn` | The pull of a probe on Y along a homomorphism from a finite abelian group X, at a floor, is a probe on X with the same port sector and the same seed value, above the tap at the floor. — card |
| `ProbePullReading` | At an argument tapped at the floor, the pull of a probe and the probe at the image of the argument have one cost and are supplied together. — card |
| `ProbePullJoin` | Pull preserves joins: the pull of a join and the join of the pulls are equivalent. — card |
| `ProbePullContracts` | Pull does not increase a directed defect, nor, for a probe above the floor, the capacity at the floor. — card |
| `ProbePullSurjective` | Along a surjective homomorphism, pull preserves the capacity of every probe above the floor and the directed defect of every two of them. — card |
| `ProbeTransferGreatest` | For probes B on X and F on Y above the floor, the transfer of B under a homomorphism with upper bound F is above the floor, below F, with pull below B, and above every such probe; its pull is the meet of B with the pull of F, and its length is that of F less the directed defect of the pull of F given B. — card |
| `ProbePullInterval` | If pull preserves the difference of lengths of two probes F₀ below F₁ above the floor, it preserves the directed defect of every two probes between them, and every probe between the two pulls is, up to equivalence, the pull of its transfer with upper bound F₁, which lies between F₀ and F₁. — card |
