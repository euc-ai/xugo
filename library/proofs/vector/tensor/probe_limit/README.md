# probe_limit — restriction and splicing of probes across the pieces of a sector, and the calculus of probes along an ultrafilter

The chapter has two parts. The first cuts the port sector of a probe; it is stated, like the chapters it builds on, for one tensor functional p of a field K with the valuation -ν. The second passes to sequences of functionals, contexts and probes along an ultrafilter, in which costs are compared up to errors that tend to zero.

`probe_restrict(F, J)` changes the port sector of a probe to J and nothing else, so only the admissible arguments change (`ProbeRestrictOn`) and a directed defect does not grow (`ProbeRestrictDefect`). A cut of a sector I into k pieces is a sequence of slopes, `sector_cut(I, c, k)`, with the pieces `sector_piece(c, j)`. Translating a probe by a vector costs what translating a tap costs (`ProbeTranslateDefect`, and `ProbeDepthDistance` along the vertical axis), and from this the length of a probe and the directed defect of two probes are sums over the pieces of a cut (`ProbeAngularAdditivity`): order is tested on the pieces, and restriction keeps joins and meets (`ProbeRestrictLattice`). In the other direction `probe_splice(K, X, I, b, G, k)` puts probes G(j) given on the pieces together under an upper tap at the site b, with one witness for each piece and a remainder tapped at b, and it restricts to the given probes (`ProbeSpliceDecomposition`). So the probes on I are, up to the order both ways, the families of probes on the pieces. A mask `probe_mask(K, X, I, c, a, b, k)` is the splice of the taps at the sites a(j): its temperature is affine in the slope on each piece and may jump at the cuts. The members give its length and defects as sums of widths, its joins and meets, the masks that a tapped value supplies, and its behaviour under homomorphisms.

For the limit, `ultra_equal(U, a, b)` and `ultra_below(U, a, b)` compare two real sequences along an ultrafilter U up to a difference that tends to zero. The classes form a totally ordered real vector space in which a bounded class is its limit (`UltraClassOrder`, `UltraClassBounded`). Read off the two definitions, the order and the equality of classes are transitive (`UltraBelowTransitive`, `UltraEqualTransitive`), a bound passes to a sequence of the class of the bounded one (`UltraEqualBelow`), a class and a bound pass to a sequence that agrees on a large set (`UltraEqualTransfer`, `UltraBelowTransfer`), and classes subtract (`UltraEqualDifference`). Constants are compared through their classes: a constant below another along the ultrafilter is at most it (`UltraBelowConstant`), so two sequences with limits, one below the other, have their limits in that order (`UltraLimitsBelow`), and a sequence has at most one limit (`UltraLimitUnique`). Cone values, lengths, costs and defects are compared in this way as sequences, so the difference of two divergent values is kept, and a product of quantities that vary with the index is formed at each index before the comparison. A limit system `probe_limit_system(U, K, ν, p)` is an ultrafilter on an index type along which some sequence tends to infinity, with a tensor functional at each index of a large set. `probe_limit_context`, `probe_limit_on`, `probe_limit_argument` and `probe_limit_extension` say that sequences of contexts, probes, values and extensions are such, over the field and the valuation of the index, at each index of a large set, and `probe_limit_carry` reads a sequence of values in extensions. `probe_limit_supplied(U, K, ν, p, C, F, f)` is supply in the limit, the cost tending to zero in every sequence of extensions, which is a uniform estimate over the extensions at each index (`ProbeLimitSupplyUniform`). `probe_limit_below(U, K, p, G, F)` is the order of the limit, the directed defect tending to zero.

The members then carry the calculus of probes to the limit: persistence in extensions, the cut rule, the subgroup of supplied arguments, the defect bound, order as an implication between supplies, joins, meets and the modular law, pulls and the greatest transfer, the test of order on the pieces of a cut, the splice under a tap that dominates only in the limit, and the reading of a probe across a sector, `probe_limit_across`. The probes of a limit system on given groups and sectors are complete for the distance that is the limit of the sum of the two directed defects, and order and supply are closed for it (`ProbeLimitComplete`, `ProbeLimitClosed`).

Two limits in succession are one limit along `ultra_iterate(V, W)`, the iterated ultrafilter on the pairs of an outer and an inner index, where the inner ultrafilter W(b) may depend on the outer index b. Limit systems on the inner indices form the final system on the pairs (`ProbeLimitIterateSystem`). An inequality of classes, and a supply, pass from the inner systems to the final one when the error is uniform in the outer index: the tolerance is chosen first, and for it the estimate holds, in every sequence of extensions of the inner contexts, on a large set of outer indices (`UltraIterateClass`, `ProbeLimitIterateSupply`). The converse fails.

A pulled probe also reads a floor tap of its source. If these floors are supplied already, the whole list of pulled probes has the cost of the probes on the images by `ProbeLimitListPullReading`. The comparison uses the floors once for the list and preserves the order of the readings.

A probe below another at each index of a large set is below it in the order of the limit (`ProbeLimitBelowPointwise`), a reading supplied at each index of a large set is supplied in the limit (`ProbeLimitPointwiseSupplied`), and supply in the limit sees an argument only at the assignments of the contexts (`ProbeLimitSuppliedCongruence`). Finitely many readings of a limit system hold together on a large set (`ProbeLimitReadingsTogether`), the joint cost of finitely many supplied readings tends to zero (`ProbeLimitListSupplied`) and drops out of a bound between classes (`ProbeLimitSuppliedBelow`), and the join of a list of probes on the tap at a floor is supplied exactly when the tap and each probe are (`ProbeLimitListJoin`).

Homomorphisms of groups given on a large set of indices carry an argument of the limit to an argument (`ProbeLimitArgumentHomomorphism`) and a tapped argument to a tapped one (`ProbeLimitTapHomomorphism`); the pull of a probe of the limit along them is a probe of the limit (`ProbeLimitPullOn`), and a probe that is such a pull up to the order of the limit is supplied on an argument exactly when the pulled probe is supplied on its image (`ProbeLimitPullEqualSupply`).

A determined function of tapped legs is tapped for free, in a context and in every extension of it (`ProbeTapFunctionFree`), and in the limit a function of values whose taps the contexts supply is tapped where they are (`ProbeLimitTapFunctionSupplied`): a function of one tapped value at the same site (`ProbeLimitTapImageSupplied`), and a value tapped at a depth at every smaller depth (`ProbeLimitTapShallower`). The taps of finite abelian groups at sites of the plane are probes of the limit (`ProbeLimitTapOn`). A reading supplied once another is attached costs at most the other (`ProbeLimitCostAttached`), so the tap of a function of several values, all but one of them tapped, is supplied once the tap of the last is attached and costs at most that tap (`ProbeLimitTapFunctionAttached`, `ProbeLimitTapFunctionCost`). For an ordinary tap, the new leg carries the number label of its reading. Using just that leg supplies every value in a finite abelian group determined by the reading on assignments in that sector (`ProbeLimitTapDeterminedSupply`).

## Definitions

| Member | Statement |
|---|---|
| `ProbeRestrictDef` | `probe_restrict`: cone_probe(A) → prod(real, real) → cone_probe(A) |
| `SectorPieceDef` | `sector_piece`: (num → real) → num → prod(real, real) |
| `SectorCutDef` | `sector_cut`: prod(real, real) → (num → real) → num → bool |
| `ProbeSpliceDef` | `probe_splice`: field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → (num → cone_probe(A)) → num → cone_probe(A) |
| `ProbeMaskDef` | `probe_mask`: field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → (num → num → real) → (num → real) → num → cone_probe(A) |
| `UltraEqualDef` | `ultra_equal`: set(set(D)) → (D → real) → (D → real) → bool |
| `UltraBelowDef` | `ultra_below`: set(set(D)) → (D → real) → (D → real) → bool |
| `UltraIterateDef` | `ultra_iterate`: set(set(B)) → (B → set(set(D))) → set(set(prod(B, D))) |
| `ProbeLimitSystemDef` | `probe_limit_system`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → site_tensor(A, num → real) → real) → bool |
| `ProbeLimitContextDef` | `probe_limit_context`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → cone_context(A)) → bool |
| `ProbeLimitOnDef` | `probe_limit_on`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → group_ops(num)) → (D → prod(real, real)) → (D → cone_probe(A)) → bool |
| `ProbeLimitArgumentDef` | `probe_limit_argument`: set(set(D)) → (D → cone_context(A)) → (D → group_ops(num)) → (D → prod(real, real)) → (D → (num → num) → num) → bool |
| `ProbeLimitExtensionDef` | `probe_limit_extension`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → cone_context(A)) → (D → cone_context(A)) → (D → num → num) → bool |
| `ProbeLimitCarryDef` | `probe_limit_carry`: (D → cone_context(A)) → (D → num → num) → (D → (num → num) → num) → D → (num → num) → num |
| `ProbeLimitSuppliedDef` | `probe_limit_supplied`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → site_tensor(A, num → real) → real) → (D → cone_context(A)) → (D → cone_probe(A)) → (D → (num → num) → num) → bool |
| `ProbeLimitBelowDef` | `probe_limit_below`: set(set(D)) → (D → field_ops(A)) → (D → site_tensor(A, num → real) → real) → (D → cone_probe(A)) → (D → cone_probe(A)) → bool |
| `ProbeLimitAcrossDef` | `probe_limit_across`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → site_tensor(A, num → real) → real) → (D → group_ops(num)) → prod(real, real) → prod(real, real) → (num → real) → (D → cone_probe(A)) → (D → cone_probe(A)) → bool |
| `ProbeLimitDescentDef` | `probe_limit_descent`: set(set(D)) → (D → field_ops(A)) → (D → A → real) → (D → site_tensor(A, num → real) → real) → (D → group_ops(num)) → (D → group_ops(num)) → (D → num → num) → prod(real, real) → real → (D → cone_probe(A)) → (D → cone_probe(A)) → bool |

## Members

### Cards ([cards.go](cards.go))

| Member | Statement |
|---|---|
| `ProbeRestrictOn` | Restricting a probe to a sector of positive length gives a probe with that port sector, with the same seeds and the same attachment at every value: only the admissible arguments change. — card |
| `ProbeRestrictDefect` | Restriction to a sector within the port sector does not increase a directed defect. — card |
| `ProbeTranslateDefect` | Reading a probe translated by v beside the probe itself costs the width, in the port sector, of the segment from the origin to v times the logarithm of the group's order, and the other way the same with −v; so a probe is below its translate by a vector whose temperature is at least zero across the sector. — card |
| `ProbeDepthDistance` | A probe is continuous in the depth: raising it by t ≥ 0 along the vertical axis puts it above itself, at a directed defect of t times the angular mass of the port sector times the logarithm of the group's order. — card |
| `ProbeAngularAdditivity` | Cutting the port sector into finitely many pieces splits the length of a probe, and the directed defect of two probes, into the sums over the pieces of those of the restrictions; so order and equivalence of probes are tested on the pieces. — card |
| `ProbeRestrictLattice` | Restriction to a sector within the port sector commutes with joins, and carries the meet of two probes to a probe that is below and above the meet of their restrictions. — card |
| `ProbeSpliceDecomposition` | The splice of probes given on the pieces of a cut is a probe on the whole sector whose restriction to each piece is below the given probe; when the upper tap is above every given probe on its piece, the restrictions are the given probes up to the order both ways, the seed value of the splice is the sum of theirs plus the length of the upper tap, and its length is the sum of their lengths. So restriction to the pieces identifies the probes on the sector, up to the order both ways, with the families of probes on the pieces. — card |
| `ProbeMaskFormulas` | A mask is a probe on the whole sector. Its length is the sum over the pieces of the width of the piece's site in the piece, times the logarithm of the group's order, and the directed defect of one mask given another on the same cut is the sum over the pieces of the increase of that width when the second site is adjoined, times the same logarithm. — card |
| `ProbeMaskLattice` | For two masks on one cut whose sites are comparable in temperature across each piece, the join is the mask of the warmer sites and the meet the mask of the colder sites, up to the order both ways. — card |
| `ProbeMaskTapped` | A context in which a value of the sector's type is tapped at the sites of a finite nonempty set supplies every mask whose temperature, at each slope, is at most the greatest temperature of those sites. — card |
| `ProbeMaskHomomorphism` | A mask supplied on a value is supplied, with the same sites, on the image of the value under every homomorphism to a finite abelian group; and a mask supplied on the images under finitely many homomorphisms that are jointly injective is supplied on the value. So a mask on a tuple is the list of the masks on its coordinates. — card |
| `UltraClassBounded` | A real sequence that lies between two real numbers on a large set has the class of a constant, its limit along the ultrafilter, which lies between the same numbers. — card |
| `ProbeLimitPointwiseSupplied` | A reading that the contexts supply at each index of a large set is supplied in the limit. The converse fails: the tap at height zero supplies in the limit, on its own port, the taps at heights tending to zero, each at a positive cost. — card |
| `ProbeLimitSupplyUniform` | Supply in the limit is a uniform estimate: for every positive tolerance, on a large set of indices the cost of the reading is below the tolerance in every extension of the context at that index. — card |
| `ProbeLimitSameAritySupply` | An extension preserving the numbers and positions of the variables preserves supply of the same argument. |
| `ProbeLimitListBaseChange` | When matching sites and mutual restrictions hold on a large set, a list and its carries have equal costs along the filter. |
| `ProbeLimitSupplyExtension` | Supply in the limit persists in extensions: contexts that extend, on a large set, contexts supplying a reading supply it at the value read in the extension. So finitely many supplies are used together in any common extension. — card |
| `ProbeLimitCutRule` | The cut rule holds in the limit: if the contexts supply F(f), and with F(f) attached supply G(g) for a value g of the original contexts, then the original contexts supply G(g). — card |
| `ProbeLimitSuppliedShift` | Where F(f) is supplied in the limit, the costs of F at an argument g and at the product of g and f have one class; so the arguments at which the contexts supply a probe in the limit are closed under quotients. — card |
| `ProbeLimitSuppliedExchange` | When a supplied probe and an extension along the identity can be exchanged in value, attaching the probe preserves the limiting increment of the extension. |
| `UltraBelowIncrements` | Bounds for the successive increases of a nonnegative initial cost add along a finite enumeration. |
| `UltraBelowFiniteSum` | A finite sum of inequalities along the same ultrafilter remains an inequality along it. |
| `UltraEqualFiniteSum` | A finite sum preserves equality along a common ultrafilter. |
| `UltraEqualSym` | Equality in the limit is symmetric. |
| `UltraBelowRightOfEqual` | A lower bound transfers to a function equal in the limit to the bounded function. |
| `ProbeLimitCostBelowTap` | A probe supplied after one ordinary tap costs at most the increment due to that tap in the limit. |
| `ProbeLimitDefectBound` | In contexts that supply F(f) in the limit, the cost of G(f) is at most the directed defect of G given F, as classes. — card |
| `ProbeLimitOrderSupply` | G is below F in the order of the limit exactly when all contexts of the system that supply F in the limit at an admissible argument supply G at it. — card |
| `ProbeLimitJoinSupply` | Contexts supply the join of two probes at an argument in the limit exactly when they supply both. — card |
| `ProbeLimitMeetLattice` | The lattice of probes passes to the order of the limit: the meet is above every probe below both; for G below F the difference of the lengths has the class of the defect of F given G, so comparable probes of one length are below each other; and the modular law holds for F below H. — card |
| `ProbeLimitPullReading` | On an argument tapped at the floor in the limit, the pull of a probe along homomorphisms and the probe at the image of the argument have costs of one class and are supplied together. — card |
| `ProbeLimitTransferGreatest` | In the order of the limit the transfer of B under homomorphisms with upper bound F is above every probe that is above the floor, below F and whose pull is below B, also when these comparisons fail at every index. — card |
| `ProbeLimitAngular` | For cuts of the port sectors into a fixed number of pieces, the pieces detect the order of the limit: G is below F exactly when each restriction of G is below the restriction of F. — card |
| `ProbeLimitSplice` | When the upper taps are above the given probes on their pieces only in the order of the limit, the splices still restrict to the given probes up to that order, their seed values have the class of the sum of the given seed values plus the length of the upper tap, and their lengths the class of the sum of the given lengths. — card |
| `ProbeLimitAcrossExists` | Every probe of a limit system on a sector J within a fixed sector I can be read across J: some probe on I restricts to it on J and to the tap at a given site on every sector of I that meets J in at most an end, up to the order of the limit both ways. — card |
| `ProbeLimitComplete` | The probes of a limit system on given groups and sectors are complete for the distance that is the limit along the ultrafilter of the sum of the two directed defects: a sequence of them that is Cauchy converges to a sequence of actual probes. — card |
| `ProbeLimitClosed` | Order and supply are closed for the distance of probes: limits of probes that are below one another are below one another, and a limit of probes supplied at one value in one sequence of contexts is supplied at it. — card |
| `UltraIterateOn` | The iterated ultrafilter of an outer ultrafilter and inner ultrafilters, given on a large set of outer indices, is an ultrafilter on the pairs. — card |
| `UltraIterateClass` | An inequality of classes along the inner ultrafilters passes to the iterated ultrafilter when its error is uniform in the outer index: if for every positive tolerance, chosen before the outer index, the inner inequality holds up to the tolerance on a large set of outer indices, the inequality holds along the iterated ultrafilter. This covers an inner inequality on a large set of outer indices and one with real errors tending to zero along the outer ultrafilter. — card |
| `ProbeLimitIterateSystem` | Limit systems on the inner indices, given for a large set of outer indices, form a limit system on the pairs along the iterated ultrafilter: the final system. — card |
| `ProbeLimitIterateSupply` | Supply passes from the inner systems to the final system when the estimate is uniform: if for every positive tolerance, chosen before the outer index, there is a large set of outer indices at which the cost of the reading is at most the tolerance, as a class, in every sequence of extensions of the inner contexts, then the contexts supply the reading in the final system. In particular inner supply on a large set of outer indices gives final supply; the converse fails for a cost that depends on the outer index alone and tends to zero. — card |
| `ProbeLimitPullSurjective` | In a limit system let homomorphisms of finite abelian groups X(i) onto groups Y(i) be given on a large set of indices. On probes on the Y(i) above the tap at a floor, pull along them preserves the capacity above the floor and the directed defect as classes, reflects the order of the limit, and preserves meets as it preserves joins. — card |
| `ProbeLimitDescentCriterion` | In a limit system let homomorphisms of finite abelian groups X(i) onto finite abelian groups Y(i) be given on a large set of indices, and let F be a probe on the X(i) between the taps at a floor a and at a height h. Then F descends to the Y(i) exactly when every context supplies F on every value of its type that lies in the kernels and is tapped at the floor. A probe through which F descends is below the tap at h on the Y(i), and any two are below each other. — card |

### The order of classes along an ultrafilter ([ultra_class_order.go](ultra_class_order.go))

| Member | Statement |
|---|---|
| `UltraClassOrder` | Along an ultrafilter the classes of real sequences are totally ordered: of two sequences one is below the other, two sequences have one class exactly when each is below the other, and the order is transitive and is kept by adding a sequence and by multiplying by a fixed real number that is at least zero. |

### Classes of real sequences along an ultrafilter ([ultra_classes.go](ultra_classes.go))

| Member | Statement |
|---|---|
| `UltraEqualTransfer` | A sequence that agrees on a large set with a sequence of a given class has that class. |
| `UltraBelowTransfer` | A sequence below another along an ultrafilter is below every sequence that agrees with the other on a large set. |
| `UltraEqualBelow` | Along an ultrafilter, a sequence equal in the limit to a second that is at most a third is itself at most the third. |
| `UltraBelowTransitive` | The order of the classes of real sequences along an ultrafilter is transitive: a sequence below a second that is below a third is below the third. |
| `UltraEqualTransitive` | Equality of classes of real sequences along an ultrafilter is transitive: a sequence of the class of a second that has the class of a third has the class of the third. |
| `UltraEqualDifference` | Classes of real sequences along an ultrafilter subtract: if x is y − w on a large set, v is b − c at every index, and y has the class of b and w that of c, then x has the class of v. |
| `UltraBelowConstant` | Of two real numbers, if the constant sequence of the first is below that of the second along an ultrafilter, the first is at most the second. |
| `UltraLimitsBelow` | Limits compare as the sequences do: along an ultrafilter, if a sequence has the class of a constant x, a second sequence that of a constant y, and the first is below the second, then x ≤ y. |
| `UltraLimitUnique` | A real sequence has at most one limit along an ultrafilter: two real numbers whose constant sequences both have the class of the sequence are equal. |

### From almost every index to the limit ([pointwise_supply.go](pointwise_supply.go))

| Member | Statement |
|---|---|
| `ProbeLimitSuppliedCongruence` | Supply in the limit sees an argument only at the assignments of the contexts: if g agrees with f there on a large set of indices and the contexts supply a probe on f, they supply it on g. |
| `ProbeLimitBelowPointwise` | A probe below another at each index of a large set is below it in the order of the limit. |

### Lists of readings in the limit ([list_supply.go](list_supply.go), [list_translate_bound.go](list_translate_bound.go))

| Member | Statement |
|---|---|
| `ProbeLimitReadingsTogether` | Finitely many readings of a limit system hold together on a large set of indices: there the price is a tensor functional, the context is a context, and every reading is a probe on an admissible value of the context. |
| `ProbeLimitListSupplied` | Finitely many supplies are used together: if contexts supply in the limit each reading of a list of k, each a probe of the limit system on a value of the contexts, the joint cost of the list tends to zero along the ultrafilter. The number k is the same at every index. |
| `ProbeLimitSuppliedBelow` | A sequence that is, on a large set, at most another plus the joint cost of a finite list of readings that the contexts supply in the limit is below the other along the ultrafilter. |
| `ProbeLimitListJoin` | The join of a list of r probes of a limit system on finite abelian groups, formed on the tap at a floor, is a probe of the limit, and contexts supply it on a value exactly when they supply the tap at the floor and each of the r probes. |
| `ProbeLimitListTranslateBound` | If the endpoint lists supply translated layers and the interpolated layers supply a comparison list, the middle cost is bounded by the endpoint chord plus the sum of directed defects. |

### Homomorphisms of groups in the limit ([pull_homomorphism.go](pull_homomorphism.go))

| Member | Statement |
|---|---|
| `ProbeLimitArgumentHomomorphism` | The image of an argument of the limit under homomorphisms of groups given on a large set of indices is an argument of the limit on the target groups. |
| `ProbeLimitPullOn` | In a limit system, the pull of a probe of the limit along homomorphisms out of finite abelian groups, at sites of the plane, the groups, homomorphisms and sites being such on a large set of indices, is a probe of the limit on the source groups. |
| `ProbeLimitTapHomomorphism` | In the limit the image of a tapped argument is tapped. Where contexts of a limit system supply the tap of an argument at sites of the plane, they supply at the same sites, in the target groups, the tap of its image under homomorphisms of finite abelian groups given on a large set of indices. |
| `ProbeLimitPullEqualSupply` | A probe of the limit that is, up to the order of the limit both ways, the pull along homomorphisms out of finite abelian groups of a probe on the target groups is supplied on an argument tapped at the site of the pull exactly when that probe is supplied on the image of the argument. |

### Functions of tapped values ([tap_function.go](tap_function.go))

| Member | Statement |
|---|---|
| `ProbeTapFunctionFree` | A determined function of tapped legs is tapped for free. Let finitely many legs of a context carry determined labels, finitely many at each assignment and each of the sector type I, and let a site lie in the rear cone of I from the site of each of those legs. Then the context supplies at that site the tap of every value that is a function of those labels, in any finite abelian group that holds its values: the reading costs nothing in the context and in every extension of it, the quantifier of probe_supplied. The equality of cone values in one context is ConeReadTapFree; the passage from the added tap to the tap probe is ProbeExplicitTapSupplied with ProbeAttachTapSwap. With no leg the value is constant on the assignments. At the indices of a large set it gives supply in the limit. — card |
| `ProbeLimitExtensionTarget` | Along an ultrafilter, the target of a limit extension is a limit context. |
| `ProbeLimitExtensionSource` | Along an ultrafilter, the source of a limit extension is a limit context. |
| `ProbeLimitArgumentCarry` | Along an ultrafilter, a limit extension carries valid arguments to the same group and sector in the new context. |
| `ProbeLimitListSupplyBound` | If adjoining one list supplies every reading of the other, the second list costs at most the first in the limit. |
| `ProbeLimitCorrectedTapBound` | At a common sector and depth, if each requested tap is determined by some given tap and a supplied correction, the requested list costs at most the given list in the limit. See [the two-input argument](corrected_tap_bound.go). |
| `ProbeLimitListMutualSupplyCost` | If attaching either of two finite lists of readings supplies every reading of the other, the lists have the same cost in the limit. |
| `ProbeLimitTapReadback` | Given a supplied tap of W, if x and c determine each other on each fibre of W, the tap of x is supplied if and only if the tap of c is supplied at that site and sector. |
| `ProbeLimitTapReadbackExtension` | The comparison on fibres of a supplied value persists on pulling the three arguments to an extension. |
| `ProbeLimitListSelfSupply` | A valid list extends the base context and supplies all its entries there, including earlier entries pulled through later attachments. |
| `ProbeLimitListTapReadback` | Two lists of taps have the same cost when each pair has the same sector and site and determines one another on the fibres of a supplied correction. |
| `ProbeLimitListTapRecode` | Two lists of taps on the same sector at the same site cost the same in the limit when their joint readings determine each other. Their lengths and alphabets may differ. |
| `ProbeLimitListPullReading` | When the floor taps are supplied, a list of pulled probes costs as much as the list of probes on the homomorphic images. |
| `ProbeLimitListTapSingle` | When a single value distinguishes exactly the same assignments as a list, its tap costs as much as their joint taps at the same site and sector. |
| `ProbeLimitTapFunctionSupplied` | In the limit, a function of tapped values is tapped. Let contexts of a limit system supply in the limit the taps of n values, each in a finite abelian group and of the sector type I, at sites of the plane, and let a site lie in the rear cone of I from each of those sites. Then the contexts supply in the limit the tap at that site of every value that is, at each index of a large set, a function of those values, in any finite abelian group that holds its values. So a tapped value has its image under any map tapped at the same site, in whatever group the image is read, and a tuple is tapped where its coordinates are. The taps given need not be legs of the contexts: only their supply in the limit is asked. With n = 0 the value is constant on the assignments. — card |
| `ProbeLimitTapDeterminedCost` | When a supplied tap determines a label on assignments, the ordinary tap of the label at that site increases the value by at most zero in the limit. |
| `ProbeLimitTapDeterminedSupply` | After an ordinary tap on the given sector, every reading in a finite abelian group determined by its label on assignments is supplied at the same height. |
| `ProbeLimitTapImageSupplied` | In the limit, a function of one tapped value is tapped at the same site. Let contexts of a limit system supply in the limit the tap, at sites of the plane, of a value in finite abelian groups. Then they supply at the same sites the tap of every value that is, at each index of a large set, a function of that value on the assignments of the context, in any finite abelian group that holds its values. No map between the groups is named. |
| `ProbeLimitTapOn` | The taps of finite abelian groups at sites of the plane are a probe of the limit: in a limit system, if on a large set of indices the sector has positive length, the group is a finite abelian group and the site lies in the plane, the taps of the groups at the sites are a probe of the limit on those groups and sectors. |
| `ProbeLimitTapShallower` | Contexts that supply in the limit the tap at a depth t of a value in a finite abelian group supply its tap at every depth s ≤ t. |
| `ProbeLimitCostAttached` | In contexts of a limit system, a reading supplied in the limit once another reading is attached costs at most, as a class, what that other reading costs. |
| `ProbeLimitTapFunctionAttached` | Contexts that supply the taps of the first n of n + 1 values in finite abelian groups, with a value that is on a large set a function of all n + 1, supply the tap of that value at any site in the rear cone of the sector from the sites of the taps once the tap of the last value is attached. |
| `ProbeLimitTapFunctionCost` | The tap of a value that is, on a large set, a function of n + 1 values whose first n taps the contexts supply costs at most, as a class, the tap of the last value, at any site in the rear cone of the sector from the sites of the taps. |
