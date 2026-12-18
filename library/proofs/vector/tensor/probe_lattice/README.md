# probe_lattice — probes on a finite abelian group, the cost of a reading in a context, and the modular lattice of probes

The chapter measures what it costs to read a value of a context in a prescribed way, when other readings may already be there. It is stated for any tensor functional p of a field K with the valuation -ν, and every cost is a difference of cone values.

A probe is a value of the record `cone_probe(A)`: a context `F.context` whose variable 0 is the port and whose other variables are the seeds, with a group `F.group(i)` on the alphabet of each variable. `probe_on(K, ν, X, I, F)` says F is a probe on the group X with the port sector I: the groups are abelian and integral maps at single sites carry out shift, sign and shear on all terms at once. A probe may have legs indexed by all natural numbers, as a context may; the three symmetries are restrictions through truncations (`truncation_restriction`), each target level fed by some source level, so a symmetry need not carry a truncation to itself. The groups are written multiplicatively, as the corpus writes every group, so the sum of two letters is `X.mul` and zero is `X.one`.

A reading F(f) of a value f of a context C is attached by `probe_attach(K, C, F, f)`: the value at the port and fresh variables for the seeds. Its cost `probe_cost(K, p, C, F, f)` is the cone value after the attachment less the cone value of C and the seed value of F, the cone value of the seeds alone. `probe_supplied(K, ν, p, C, F, f)` says the cost is zero in every extension of C over K and ν, and `probe_occurs(K, C, F, f)` that the factors of the reading are already in the body. The first members are the rules of cost and supply: the cost is at least zero, an occurrence and a constant are supplied, the cut rule, the supplied arguments form a subgroup, taps are copied downwards across their sector, and a value is tapped low enough while a high enough tap supplies any given probe.

`probe_length` is the cone value of a probe less its seed value, `probe_join` reads two probes on one port, and `probe_defect(K, p, G, F)` is the length of the join less the length of F. The defect is the greatest cost of G at an argument at which F is supplied (`ProbeDefectBound`, `ProbeDefectAttained`), so `probe_below`, a zero defect, is the order "supply of F gives supply of G" (`ProbeOrderSupply`). With the meet `probe_meet`, a reading through a witness, the probes on one group and sector form a modular lattice on which length is a valuation (`ProbeMeetLattice`, `ProbeModularLaw`, `ProbeContraction`).

The tap at a site is the probe `probe_tap`. For a probe above the tap at a floor, `probe_capacity` is the difference of the two lengths: it bounds the cost at an argument tapped at the floor and is attained at a fresh variable. A list of readings has a joint cost `probe_list_cost` and, with floors, a deficit `probe_list_deficit`, which passing to fewer readings or smaller probes does not increase.

A homomorphism α from X to Y carries probes both ways at a fixed floor: `probe_pull` reads a probe on Y at the image of a port in X, and `probe_transfer` is the greatest probe on Y below a given one whose pull is below a given probe on X. Pull preserves joins and does not increase defects or capacities, preserves both along a surjection, and is an isomorphism of intervals wherever it preserves one difference of lengths (`ProbePullInterval`).

## Definitions

| Member | Statement |
|---|---|
| `ConeProbeData` | the record `cone_probe_of(context, group)` |
| `ProbeAddDef` | `probe_add`: cone_probe(A) → (num → num) → (num → num) → num → num |
| `ProbeNegDef` | `probe_neg`: cone_probe(A) → (num → num) → num → num |
| `ProbeOnDef` | `probe_on`: field_ops(A) → (A → real) → group_ops(num) → prod(real, real) → cone_probe(A) → bool |
| `ProbeAttachDef` | `probe_attach`: field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → cone_context(A) |
| `ProbeSeedsDef` | `probe_seeds`: cone_probe(A) → cone_context(A) |
| `ProbeSeedValueDef` | `probe_seed_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real |
| `ProbeCostDef` | `probe_cost`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → cone_probe(A) → ((num → num) → num) → real |
| `ProbeArgumentDef` | `probe_argument`: cone_context(A) → group_ops(num) → prod(real, real) → ((num → num) → num) → bool |
| `ProbeSuppliedDef` | `probe_supplied`: field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool |
| `ProbeOccursDef` | `probe_occurs`: field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool |
| `ProbeTapDef` | `probe_tap`: field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → cone_probe(A) |
| `ProbeTranslateDef` | `probe_translate`: cone_probe(A) → (num → real) → cone_probe(A) |
| `ProbeLengthDef` | `probe_length`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real |
| `ProbeJoinDef` | `probe_join`: field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A) |
| `ProbeDefectDef` | `probe_defect`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → cone_probe(A) → real |
| `ProbeBelowDef` | `probe_below`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → cone_probe(A) → bool |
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

| Member | Statement |
|---|---|
| `ProbeAttachExtension` | Attaching a reading to a context gives an extension of the context along the identity, in which the reading occurs. — card |
| `ProbeCostNonneg` | The cost of a reading in a context is at least zero. — card |
| `ProbeOccurrenceShift` | Where a reading F(f) occurs in a context, the cost of F at an argument g is its cost at the product of g and f. — card |
| `ProbeOccurrenceSupplied` | A context supplies every reading that occurs in it. — card |
| `ProbeConstantSupplied` | Every context supplies every probe at a constant argument. — card |
| `ProbeCutRule` | If a context supplies F(f), and with F(f) attached supplies G(g) for a value g of the context, then the context supplies G(g). — card |
| `ProbeSuppliedShift` | If a context supplies F(f), the cost of F at an argument g is its cost at the product of g and f. — card |
| `ProbeCostInverse` | A probe costs the same at an argument and at its inverse. — card |
| `ProbeSuppliedSubgroup` | The arguments at which a context supplies a probe are closed under quotients, so they form a subgroup of the admissible arguments. — card |
| `ProbeTapOn` | The tap at a site is a probe on any finite abelian group with any port sector. Its seed value is zero and its length is the width of the site in the sector times the logarithm of the group's order. — card |
| `ProbeExplicitTapSupplied` | A context with an explicit tap of a value at a site supplies the tap probe of that value there, whatever group and valid type the value is given. — card |
| `ProbeTapCopySupplied` | A value tapped at a site is tapped at every site whose temperature is no higher at every slope of the value's sector. — card |
| `ProbeLowTapSupplied` | Every value of a context is tapped at every point of the vertical axis that is low enough. — card |
| `ProbeHighTapSupplies` | For every probe there is a height at and above which a tap of an admissible argument on the vertical axis supplies the probe at that argument. — card |
| `ProbeJoinOn` | The join of two probes on one group and sector is a probe on them, and its seed value is the sum of the two seed values. — card |
| `ProbeDefectAttained` | The directed defect of G given F is the cost of reading G at the port of F in the context of F, which supplies F at its port; it is at least zero. — card |
| `ProbeDecoupling` | Reading a probe at the product of a value of one context with a value of a separate context costs at least as much as reading it at the first value in the first context alone. — card |
| `ProbeDefectBound` | In a context that supplies F(f), the cost of G(f) is at most the directed defect of G given F. — card |
| `ProbeOrderSupply` | G is below F exactly when every context that supplies F at an admissible argument supplies G at it. — card |
| `ProbeBetweenTaps` | Every probe lies between two taps on the vertical axis: above every tap that is low enough and below every tap that is high enough. — card |
| `ProbeJoinSupply` | A context supplies the join of two probes at an argument exactly when it supplies both. — card |
| `ProbeDefectTriangle` | Directed defects obey the triangle inequality: the defect of H given F is at most that of G given F plus that of H given G. — card |
| `ProbeLengthIncreasing` | For G below F, the length of F exceeds the length of G by the directed defect of F given G; so two comparable probes of one length are below each other. — card |
| `ProbeReplaceBound` | At one argument in one context, the cost of G is at most the cost of F plus the directed defect of G given F. — card |
| `ProbeTransferOn` | The transfer of a probe on X under a homomorphism from X to Y, with upper bound a probe on Y of the same port sector, is a probe on Y with that sector. — card |
| `ProbeTransferWitness` | To supply a transfer at an argument f it is enough to have a witness g at which the first probe is supplied, the second being supplied at the quotient of f by the image of g. — card |
| `ProbeTransferAttached` | With a transfer attached at an argument f, the context supplies the first probe at the fresh witness and the second at the quotient of f by the witness's image. — card |
| `ProbeMeetLattice` | The meet of two probes on one group and sector is a probe below both and above every probe below both, and length is a valuation: the lengths of join and meet sum to the lengths of the two probes. — card |
| `ProbeModularLaw` | The lattice of probes on one group and sector is modular: for U below W, the join of U with the meet of V and W and the meet with W of the join of U and V are below each other. — card |
| `ProbeContraction` | Joining or meeting with a fixed probe does not increase a directed defect. — card |
| `ProbeCapacityDefect` | For a probe above the tap at a floor, the capacity at the floor is the directed defect of the probe given the tap, at least zero. — card |
| `ProbeCapacityBound` | For a probe above the tap at a floor, the cost of a reading at an argument tapped at the floor is at most the capacity. — card |
| `ProbeCapacityFresh` | On a fresh variable ranging over the whole group with the port sector, tapped only at the floor and independent of the rest of the context, a probe above the floor costs exactly its capacity. — card |
| `ProbeListCostOrder` | The joint cost of a finite list of readings on values of a context does not depend on the order of the list, and is at least the joint cost of each initial part. — card |
| `ProbeListDeficit` | For a list of readings with floors, each probe above the tap at its floor and each argument tapped there, the deficit is at least zero and does not decrease when readings are adjoined. — card |
| `ProbeListSubprobes` | Lowering the probes of a list does not increase its deficit at any floors; so a list of zero deficit keeps zero deficit under passing to fewer readings and to smaller probes above the floors. — card |
| `ProbePullOn` | The pull of a probe on Y along a homomorphism from a finite abelian group X, at a floor, is a probe on X with the same port sector and the same seed value, above the tap at the floor. — card |
| `ProbePullReading` | At an argument tapped at the floor, the pull of a probe and the probe at the image of the argument have one cost and are supplied together. — card |
| `ProbePullJoin` | Pull preserves joins: the pull of a join and the join of the pulls are below each other. — card |
| `ProbePullContracts` | Pull does not increase a directed defect, nor, for a probe above the floor, the capacity at the floor. — card |
| `ProbePullSurjective` | Along a surjective homomorphism, pull preserves the capacity of every probe above the floor and the directed defect of every two of them. — card |
| `ProbeTransferGreatest` | For probes B on X and F on Y above the floor, the transfer of B under a homomorphism with upper bound F is above the floor, below F, with pull below B, and above every such probe; its pull is the meet of B with the pull of F, and its length is that of F less the directed defect of the pull of F given B. — card |
| `ProbePullInterval` | If pull preserves the difference of lengths of two probes F₀ below F₁ above the floor, it preserves the directed defect of every two probes between them, and every probe between the two pulls is, up to being below each other, the pull of its transfer with upper bound F₁, which lies between F₀ and F₁. — card |
| `ProbeTapDefect` | The directed defect of the tap at b given the tap at a is the increase of the width in the sector from {a} to {a, b}, times the logarithm of the group's order. — card |
| `ProbeLengthTranslation` | A probe translated by a vector is a probe; its length grows by the width of the vector in the port sector times the logarithm of the group's order, and translating two probes together keeps their directed defect. — card |
