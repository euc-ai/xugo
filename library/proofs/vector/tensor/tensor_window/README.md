# tensor_window — window systems: limit systems with rings of residues, the probes of profiles and of windows on them, and the sensors that realize a window

A reading of a value in a finite ring of residues of a valued field can be split by momentum. The chapter mints the vocabulary in which that is said: the limit systems the readings live in, the functions of the momentum they are indexed by, the probes those functions name, and the constructions that pass from a ring to its quotients and realize a window by a polynomial tensor. Its members are the structural statements without which the constants cannot be used; the theorems about profiles and windows are stated on these definitions in other chapters. The chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

**Window systems.** A value of the record `window_system(D)` is a limit system on the index type D whose every index carries a number field `S.base(i)`, a point `S.point(i)` of a price system (a prime of the algebraic integers with a local functional), `S.variables(i)` formal variables with the real weights `S.weight(i)`, a finite ring `S.ring(i)` on letters with the lifts `S.lift(i, y)` of its letters, and a scalar `S.modulus(i)` whose valuation is the precision of the ring; `S.filter` is the ultrafilter on the indices. The scalars at the index i are the rational functions in the formal variables, `window_field(S, i)`, with the Gauss valuation `window_valuation(S, i)` (its negative, as everywhere) and the Gauss extension `window_price(S, i)` of the local functional. `window_system_on(H, p, S)` says the data are sound on a large set of indices and the precision tends to infinity; such a system is a limit system for the calculus of probes (`WindowSystemLimit`). A local limit system, `local_limit_system(H, p, t, S)`, has one place and one functional at the scale t and number fields exhausting the algebraic numbers; a rescaled limit system, `rescaled_limit_system(H, p, t, V, Z)`, is a sequence Z of local limit systems at the scales t(b) with b · t(b) bounded, read on the pairs (b, n) along the iterated ultrafilter as the one system `rescaled_system(V, Z)` (`RescaledSystemOn`). Its scale is `rescaled_scale`. At each index of a large set of a rescaled system the place of the point is a valuation ring of the algebraic numbers above p that meets the integers of every number field in the prime the point names there (`RescaledSystemPlace`).

**Residues, scalars and probes.** `window_residue(S, i, c)` is the letter of a scalar, a homomorphism onto the ring (`WindowResidueRing`); `window_constant` reads an algebraic number as a scalar, and `window_place(p, z)` is the place of a point as a valuation ring of the algebraic numbers, which ties the valuation and the residues of algebraic numbers to that ring and its quotients by the powers of p (`LocalSystemPlace`). A multiplier is a sequence of scalars of one valuation (`window_multiplier`, `rescaled_multiplier`); a scalar of the system also reduces into the rings (`window_scalar`, `rescaled_scalar`, `rescaled_scalar_infinite`) and acts on them by `window_scalar_map`. Contexts, values in the rings, probes, supply, order and the numerical sequences of a system are the notions of the limit calculus at the fields, groups and functionals of the system: `window_context`, `window_value`, `window_lifts`, `window_probe_on`, `window_supplied`, `window_below`, `window_equal`, `window_tap`, `window_join`, `window_meet`, `window_pull`, `window_cost`, `window_capacity`, `window_defect`. The tap at a site of the plane and the join of two probes are probes of the system (`WindowTapProbeOn`, `WindowJoinProbeOn`), supply passes down the order (`WindowOrderSupplied`), and a join is supplied exactly when both its probes are (`WindowJoinSupplied`). The query from a floor to a point with a multiplier is `window_query`, a probe of every window system (`WindowQueryProbe`), and `window_send` sends the powers of a lifted value. A reading on a value tapped at the floor costs between zero and the capacity (`WindowReadingBound`).

**Momenta, profiles and windows.** A momentum is a point ξ of the plane of radius ξ(1) ≥ 0 and slope in a sector: `momentum_cone(I)`. The cone of a sector within another lies in the cone of the other (`MomentumConeWithin`), and the band of a cone between two radii is a Borel set of the plane (`MomentumConeBandBorel`). The Bose measure is `bose_mass`; weighted by the radius it is `capacity_measure`, and `window_measure` is the limit dω · dr / r of its rescalings, with the integrals `capacity_integral(I, h)` and `window_integral(I, h)` over the cone of a sector. A profile at a floor a (`momentum_profile`) is a bounded measurable function of the momentum, at least a and equal to a at small radii; a window (`momentum_window`) equals its floor outside a compact range of positive radii; `profile_energy` is the radius times the temperature. `profile_family(S, W)` states the rules of the profile theorem for a family W of probes indexed by sector, floor and profile, and `profile_probe(S, I, a, f)` is the probe of a chosen family; `vertical_query_expression` is the lattice of vertical queries the family starts from. In a rescaled system `window_probe(Z, I, a, f)` reads the same function in the rescaled coordinates at every rescaling index (`WindowProbeOn`).

**Labels, quotients and sensors.** `residue_labels(p, O, m, L)` are representatives of the field of m elements at a place, the Teichmüller lifts among them (`teichmuller_labels`, `TeichmullerResidueLabels`), with the letters `window_letters`; `momentum_band` is one period of a dilation and `window_rectangle` a constant height on a set. Rectangles at one floor compare and join as their heights and their sets do (`WindowRectangleHeight`, `WindowRectangleSubset`, `WindowRectangleMax`); the greater of two windows at one floor is a window at that floor (`MomentumWindowMax`), and so is a rectangle on a Borel set of the cone whose radii are bounded and bounded away from zero (`MomentumWindowRectangle`). `probe_limit_descent` is descent of a probe along surjections of groups; the quotient of a ring by the multiples of p^L is `window_quotient` with the projection `window_quotient_map` (`WindowQuotientGroup`), `window_descended` the descent of a probe to it, `window_residue_field` the field of m elements inside the quotient by p (`WindowResidueField`) with `teichmuller_lift`, `field_probe` the probe on that field, and `periodic_maximum` the function it depends on. `tent_window` is the profile a sensor reads, `sensor_alphabet` the alphabet of its seed, `sensor_context` the context with a sensor attached, and `sensor_seed_capacity`, `sensor_baseline` and `sensor_bound` the quantities its change in value is measured by.

## Definitions

| Member | Statement |
|---|---|
| `WindowSystemData` | the record `window_system_of(filter, base, point, variables, weight, ring, lift, modulus)` |
| `WindowFieldDef` | `window_field`: window_system(D) → D → field_ops(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowValuationDef` | `window_valuation`: window_system(D) → D → set(prod((num → num) → complex, (num → num) → complex)) → real |
| `WindowPriceDef` | `window_price`: window_system(D) → D → site_tensor(set(prod((num → num) → complex, (num → num) → complex)), num → real) → real |
| `WindowGroupDef` | `window_group`: window_system(D) → D → group_ops(num) |
| `WindowConstantDef` | `window_constant`: window_system(D) → D → complex → set(prod((num → num) → complex, (num → num) → complex)) |
| `WindowCongruentDef` | `window_congruent`: window_system(D) → D → set(prod((num → num) → complex, (num → num) → complex)) → set(prod((num → num) → complex, (num → num) → complex)) → bool |
| `WindowResidueDef` | `window_residue`: window_system(D) → D → set(prod((num → num) → complex, (num → num) → complex)) → num |
| `WindowRingOnDef` | `window_ring_on`: window_system(D) → D → bool |
| `WindowSystemOnDef` | `window_system_on`: (site_tensor(complex, num → real) → real) → num → window_system(D) → bool |
| `LocalLimitSystemDef` | `local_limit_system`: (site_tensor(complex, num → real) → real) → num → real → window_system(D) → bool |
| `RescaledSystemDef` | `rescaled_system`: set(set(num)) → (num → window_system(D)) → window_system(prod(num, D)) |
| `RescaledLimitSystemDef` | `rescaled_limit_system`: (site_tensor(complex, num → real) → real) → num → (num → real) → set(set(num)) → (num → window_system(D)) → bool |
| `RescaledScaleDef` | `rescaled_scale`: set(set(num)) → (num → real) → real → bool |
| `WindowMultiplierDef` | `window_multiplier`: window_system(D) → (D → set(prod((num → num) → complex, (num → num) → complex))) → real → bool |
| `WindowScalarDef` | `window_scalar`: window_system(D) → (D → set(prod((num → num) → complex, (num → num) → complex))) → real → bool |
| `WindowScalarMapDef` | `window_scalar_map`: window_system(D) → (D → set(prod((num → num) → complex, (num → num) → complex))) → D → num → num |
| `RescaledScalarDef` | `rescaled_scalar`: set(set(num)) → (num → window_system(D)) → (prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → real → bool |
| `RescaledScalarInfiniteDef` | `rescaled_scalar_infinite`: set(set(num)) → (num → window_system(D)) → (prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → bool |
| `WindowContextDef` | `window_context`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → bool |
| `WindowValueDef` | `window_value`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → prod(real, real) → (D → (num → num) → num) → bool |
| `WindowProbeOnDef` | `window_probe_on`: window_system(D) → prod(real, real) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → bool |
| `WindowSuppliedDef` | `window_supplied`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → (num → num) → num) → bool |
| `WindowCostDef` | `window_cost`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → (num → num) → num) → D → real |
| `WindowBelowDef` | `window_below`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → bool |
| `WindowEqualDef` | `window_equal`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → bool |
| `WindowTapDef` | `window_tap`: window_system(D) → prod(real, real) → (num → real) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowJoinDef` | `window_join`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowMeetDef` | `window_meet`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowPullDef` | `window_pull`: window_system(D) → (D → set(prod((num → num) → complex, (num → num) → complex))) → (num → real) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowCapacityDef` | `window_capacity`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (num → real) → D → real |
| `WindowDefectDef` | `window_defect`: window_system(D) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → D → real |
| `WindowQueryDef` | `window_query`: window_system(D) → prod(real, real) → (D → set(prod((num → num) → complex, (num → num) → complex))) → (num → real) → (num → real) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `WindowLiftsDef` | `window_lifts`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → (D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))) → (D → (num → num) → num) → bool |
| `WindowSendDef` | `window_send`: window_system(D) → (D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → (D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))) → (D → set(prod((num → num) → complex, (num → num) → complex))) → (num → real) → D → cone_context(set(prod((num → num) → complex, (num → num) → complex))) |
| `RescaledMultiplierDef` | `rescaled_multiplier`: window_system(prod(num, D)) → (prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → real → bool |
| `MomentumConeDef` | `momentum_cone`: prod(real, real) → set(num → real) |
| `CapacityMeasureDef` | `capacity_measure`: set(num → real) → extended_nonneg_real |
| `CapacityIntegralDef` | `capacity_integral`: prod(real, real) → ((num → real) → real) → real |
| `WindowMeasureDef` | `window_measure`: set(num → real) → extended_nonneg_real |
| `WindowIntegralDef` | `window_integral`: prod(real, real) → ((num → real) → real) → real |
| `MomentumProfileDef` | `momentum_profile`: prod(real, real) → real → ((num → real) → real) → bool |
| `MomentumWindowDef` | `momentum_window`: prod(real, real) → real → ((num → real) → real) → bool |
| `ProfileEnergyDef` | `profile_energy`: ((num → real) → real) → (num → real) → real |
| `ProfileFamilyDef` | `profile_family`: window_system(D) → (prod(real, real) →     real →     ((num → real) → real) →     D →     cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → bool |
| `ProfileProbeDef` | `profile_probe`: window_system(D) → (prod(real, real) →     real →     ((num → real) → real) →     D →     cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) |
| `WindowProbeDef` | `window_probe`: (num → window_system(D)) → prod(real, real) → real → ((num → real) → real) → prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `VerticalQueryExpressionDef` | `vertical_query_expression`: window_system(D) → prod(real, real) → real → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → ((num → real) → real) → bool |
| `WindowPlaceDef` | `window_place`: num → prod(set(complex), site_tensor(complex, num → real) → real) → set(complex) |
| `ResidueLabelsDef` | `residue_labels`: num → set(complex) → num → set(complex) → bool |
| `TeichmullerLabelsDef` | `teichmuller_labels`: num → set(complex) |
| `WindowLettersDef` | `window_letters`: window_system(D) → D → set(complex) → set(num) |
| `MomentumBandDef` | `momentum_band`: prod(real, real) → real → num → set(num → real) |
| `WindowRectangleDef` | `window_rectangle`: real → real → set(num → real) → (num → real) → real |
| `WindowQuotientMapDef` | `window_quotient_map`: window_system(D) → num → num → D → num → num |
| `WindowQuotientDef` | `window_quotient`: window_system(D) → num → num → D → group_ops(num) |
| `WindowDescendedDef` | `window_descended`: window_system(D) → num → num → prod(real, real) → real → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) |
| `WindowResidueFieldDef` | `window_residue_field`: window_system(D) → num → num → D → group_ops(num) |
| `TeichmullerLiftDef` | `teichmuller_lift`: window_system(D) → num → num → D → num → complex |
| `FieldProbeDef` | `field_probe`: window_system(D) → num → num → prod(real, real) → real → (D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))) |
| `PeriodicMaximumDef` | `periodic_maximum`: num → ((num → real) → real) → (num → real) → real |
| `TentWindowDef` | `tent_window`: real → real → real → real → (num → real) → real |
| `SensorAlphabetDef` | `sensor_alphabet`: set(num) → num → (num → num) → set(num) → (num → num → num) → (num → complex) → bool |
| `SensorContextDef` | `sensor_context`: field_ops(A) → cone_context(A) → prod(real, real) → real → set(num) → (num → A) → A → A → ((num → num) → A) → ((num → num) → A) → num → cone_context(A) |
| `SensorSeedCapacityDef` | `sensor_seed_capacity`: prod(real, real) → real → real → num → real |
| `SensorBaselineDef` | `sensor_baseline`: prod(real, real) → real → real → num → num → real |
| `SensorBoundDef` | `sensor_bound`: prod(real, real) → real → real → real → real → num → num → real |
| `WindowQuotientRingDef` | `window_quotient_ring`: window_system(D) → num → num → D → ring_ops(num) |
| `MomentumEnergySlabDef` | `momentum_energy_slab`: real → real → real → real → (num → real) → real |
| `MomentumOrbitSimpleDef` | `momentum_orbit_simple`: num → prod(real, real) → real → ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `MomentumConeInteriorSeparation` | Trim two sectors of equal width by δ at both ends. If the sum of a momentum of the first trimmed cone and one of the second misses a cone that holds every equal-radius sum, the separation of the left endpoints times the difference of the radii exceeds 2δ times the total radius. |
| `MomentumConeLineEnergy` | A line raised by its left-endpoint allowance lies below the tilted envelope at the total radius; where the sum misses the output cone or leaves the band, the mean of the envelope at the doubled radii plus the two edge strips gives the same bound. |
| `WindowSystemLimit` | A window system is a limit system for the calculus of probes: along its ultrafilter some sequence of natural numbers tends to infinity, and on a large set of indices the Gauss extension is a tensor functional of the field of scalars for its valuation. On a large set of indices the group of the probes is a finite abelian group and the lifts of the ring are lifts for the corrected power query, with the modulus for precision. — card |
| `WindowResidueRing` | On a large set of indices of a window system the residue is a homomorphism of rings from the scalars that reduce into the ring of the index onto that ring: the residue of the lift of a letter is the letter, a scalar congruent to the lift of a letter has that letter for residue, and sums, products, zero and one of such scalars have the sums, products, zero and one of the residues for residue. — card |
| `WindowQueryProbe` | In a window system the query from a floor to a point with a multiplier of positive valuation at a large set of indices is a probe of the system on its rings, for every port sector, and its seed value tends to zero along the ultrafilter. — card |
| `WindowTapProbeOn` | The tap of a window system at a site of the plane, across a sector of positive length, is a probe of the system on its rings. |
| `WindowJoinProbeOn` | The join of two probes of a window system on one sector is a probe of the system. |
| `WindowOrderSupplied` | Supply passes down the order of the probes of a window system: a probe below one that the contexts supply on a value is supplied on it. |
| `WindowJoinSupplied` | The contexts of a window system supply the join of two probes on a value exactly when they supply both. |
| `RescaledSystemOn` | The system of a rescaled limit system, on the pairs of a rescaling index and an inner index along the iterated ultrafilter, is a window system. — card |
| `RescaledSystemLimit` | A rescaled limit system carries the probe calculus on the iterated ultrafilter. |
| `WindowResidueLetters` | The integers of a fixed host reduce into the residue group simultaneously on a large set of indices of a local system. |
| `RescaledResidueLetters` | The same simultaneous reduction holds on a large set of pairs in the rescaled system. |
| `LocalSystemPlace` | In a local limit system the place is one valuation ring of the algebraic numbers. On a large set of indices the valuation of a nonzero element of the number field, read as a constant, is the scale times its valuation at the place normalized by log p at p; and where the precision is L times the valuation of p, two elements of the number field integral at the place have one residue in the ring of the index exactly when they are congruent modulo p^L in the valuation ring. — card |
| `RescaledSystemPlace` | In a rescaled limit system, at each index of a large set, the place of the point is a valuation ring of the algebraic numbers above p, and its non-units meet the integers of every number field in the prime the point names there. |
| `TeichmullerResidueLabels` | At every place above p the roots of X^m − X, for m a positive power of p, are a set of residue labels for the field of m elements: the Teichmüller lifts. — card |
| `WindowQuotientGroup` | On a large set of indices of a window system the quotient of the ring by the multiples of p^L is a finite abelian group on letters, the projection is a homomorphism of the additive group of the ring onto it, and two residues have one image exactly when their difference is p^L times a residue. — card |
| `WindowResidueField` | In a local limit system, for m a positive power of p, on a large set of indices the classes modulo p of the Teichmüller lifts are a subgroup of order m of the quotient of the ring by the multiples of p, and each of its elements is the class of its Teichmüller lift. — card |
| `WindowReadingBound` | In a window system let a probe on the rings lie above the tap at the depth a. Contexts that supply its reading on a value supply the tap of the value at a; and on a value tapped at a the increment of its reading lies, as a class, between zero and its capacity above the tap. — card |
| `WindowRectangleMax` | The greater of two rectangles of one height at one floor below it is the rectangle on the union of their sets. |
| `WindowRectangleHeight` | Of two rectangles on one set at one floor, the lower is below the higher at every momentum. |
| `WindowRectangleSubset` | Of two rectangles of one height at one floor below it, the one on a subset is below the other at every momentum. |
| `MomentumWindowMax` | The greater of two windows at one floor on one sector is a window at that floor. |
| `MomentumWindowRectangle` | A rectangle of height h ≥ a at the floor a on a Borel set of the cone of a sector, whose radii lie between a positive lower bound and an upper bound, is a window at its floor. |
| `MomentumConeWithin` | The cone of a sector within another sector lies in the cone of the latter: a momentum of the inner cone has a nonnegative radius, which scales the two slope bounds to the outer sector's. |
| `MomentumConeBandBorel` | The band of the cone of a sector between two radii is a Borel set of the plane: the meet of five half-planes, each the set where a measurable linear functional of the coordinates is at least or at most a constant. |
