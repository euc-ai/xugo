# abelian_torsion — the torsion of an abelian group: its n-torsion, its p-primary part, its divisible part, the groups (ℤ/n)^s, and the fixed points of the iterates of an endomorphism

A group here is a `group_ops` record written multiplicatively. Its n-torsion `group_torsion(G, n)` is the kernel of the n-th power, its p-primary part is the members of p-power order, and its divisible part `group_divisible_part(G, l)` is the members that are an ℓ^k-th power for every k. In an abelian group the n-torsion and the p-primary part are subgroups, and in a finite abelian group the p-primary part is the Sylow p-subgroup. The ℓ^i-torsion lies in the ℓ^j-torsion for i ≤ j. Restricting a group to a part of its carrier that holds its n-torsion keeps the n-torsion, and restricting it to its ℓ-primary part keeps each ℓ^j-torsion layer, the layers covering the part. In a finite abelian group the p^k-torsion has order a power of p no larger than the p-part of the order of the group; Sylow's theorem bounds it from below ([sylow](../finite_group/sylow/README.md)). Finite ℓ-torsion makes every ℓ^k-torsion finite, since the ℓ-th power is an endomorphism whose kernel is the ℓ-torsion and each torsion layer is the preimage of the one below it. The divisible part of an abelian group is a subgroup, the intersection of the images of the ℓ^k-th powers; when the ℓ-torsion is finite the ℓ-th power maps it onto itself, and when moreover every member has ℓ-power order it has finite index. In a group of ℓ-power order, a finite kernel of a map on a part of the group, the divisible part among them, is its kernel on that part cut to every high enough ℓ^k-torsion layer. Through the ℓ-primary part, which meets every coset of the ℓ-th powers, the ℓ-th powers of an abelian group whose members have finite order and whose ℓ-torsion is finite have finite index. The fixed points of the ℓ^k-th iterates of an endomorphism σ read the ℓ-torsion: if they number at most ℓ^(c + r·k) and every ℓ-torsion point is fixed by one of them, the ℓ-torsion is finite. Where σ(z) = z·q(z) on the ℓ-torsion, its ℓ^k-th iterate is the identity times the ℓ^k-th iterate of q, the binomial expansion of (1 + q)^(ℓ^k) collapsing at the prime; and with the ℓ²-torsion fixed, σ fixes x^ℓ exactly when its ℓ-th iterate fixes x. `cyclic_power_group(n, s)` is the group (ℤ/n)^s on sequences of s residues, the shape the ℓ^k-torsion of the divisible part takes in a group of ℓ-power order with finite ℓ-torsion. Its case s = 1 is isomorphic to every cyclic group of order n and is the image of the integers under reduction modulo n; carried along a listing of a finite nonempty set, it makes that set the carrier of an abelian group. The Tate module that reads these layers is [tate_module](../../module/tate_module/README.md).

To read the exact statements and dependencies, run `xugo query family algebra/group/abelian_torsion`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GroupTorsionDef` | definition | The n-torsion of a group: the members whose n-th power is the unit. |
| `GroupPrimaryPartDef` | definition | The p-primary part of a group: the members of p-power order. |
| `GroupDivisiblePartDef` | definition | The members of a group that are an ℓ^k-th power for every k. |
| `CyclicPowerGroupDef` | definition | The group (ℤ/n)^s on the sequences of s residues modulo n. |
| `GroupTorsionKernel` | theorem | The n-torsion of a group is the kernel of its n-th power. |
| `GroupTorsionSubgroup` | theorem | The n-torsion of an abelian group is a subgroup, the kernel of the n-th power. |
| `GroupPrimaryPartSubgroup` | theorem | The p-primary part of an abelian group is a subgroup, the union of its growing p^i-torsion subgroups. |
| `HomomorphismKeepsTorsion` | theorem | A homomorphism of groups carries the n-torsion of its source into the n-torsion of its target. |
| `HomomorphismKeepsPrimaryPart` | theorem | A homomorphism of groups carries the p-primary part of its source into the p-primary part of its target. |
| `TorsionLayerInclusion` | theorem | The m-torsion of a group lies in its n-torsion when m divides n. |
| `RestrictGroupTorsion` | theorem | Restricting a group to a part of its carrier that holds its n-torsion keeps the n-torsion. |
| `PrimaryTorsionLayer` | theorem | Restricting a group to its ℓ-primary part keeps each ℓ^j-torsion layer. |
| `PrimaryTorsionCover` | theorem | The ℓ-primary part, as a group, is its own ℓ-primary part: each of its members lies in one of its ℓ^j-torsion layers. |
| `PrimePowerTorsionUpperBound` | theorem | In a finite abelian group the p^k-torsion has order a power of p no larger than the p-part of the order of the group. |
| `FiniteTorsionLayers` | theorem | If the ℓ-torsion of an abelian group is finite, so is its ℓ^k-torsion for every k. |
| `DivisiblePartSubgroup` | theorem | The divisible part of an abelian group is a subgroup. |
| `DivisiblePartPowerSurjective` | theorem | When the ℓ-torsion is finite, every member of the divisible part is the ℓ-th power of a member of the divisible part. |
| `DivisiblePartFiniteIndex` | theorem | In an abelian group whose members have ℓ-power order and whose ℓ-torsion is finite, the divisible part has finite index. |
| `PowerImagesDescend` | theorem | The images of the ℓ^j-th powers of a group descend with j. |
| `FiniteKernelInTorsionLayer` | theorem | In a group whose members have ℓ-power order, a finite kernel of a map on a part of the group is its kernel on that part cut to every high enough ℓ^k-torsion layer; the divisible part is the part it is read at. |
| `TorsionPowerIndex` | theorem | In an abelian group whose members have finite order and whose ℓ-torsion is finite, the ℓ-th powers have finite index. |
| `InfiniteFibreModuloPowers` | theorem | A map from an infinite set into a torsion abelian group with finite $\ell$-torsion has a point $r$ at which infinitely many points $p$ have $f(p) \cdot f(r)^{-1}$ an $\ell$-th power. |
| `FixedPowerStep` | theorem | For an endomorphism f of an abelian group fixing the ℓ²-torsion, and x whose difference x⁻¹·f(x) has ℓ-power order, the ℓ-th iterate of f fixes x exactly when f fixes x^ℓ. |
| `PrimePowerIterateSplit` | theorem | On the ℓ-torsion, where an endomorphism f is the identity plus an endomorphism q (f(z) = z·q(z)), the ℓ^k-th iterate of f is the identity plus the ℓ^k-th iterate of q. |
| `LinearGrowthFiniteLayer` | theorem | If the fixed points of the ℓ^k-th iterate of an endomorphism have order at most $\ell^{c + r \cdot k}$ and exhaust the ℓ-torsion, the ℓ-torsion is finite. |
| `CyclicPowerGroupAbelian` | theorem | For n > 0, the sequences of s residues modulo n, added coordinate by coordinate, form an abelian group. |
| `CyclicPowerGroupOneCarrier` | theorem | The members of (ℤ/n)^1 are the sequences (k, 0, 0, …) with k < n. |
| `CyclicIsomorphicResidues` | theorem | A cyclic group of order n is isomorphic to the residues modulo n, (ℤ/n)^1. |
| `IntegerResidueHomomorphism` | theorem | For n > 0, reduction modulo n is a homomorphism of the additive group of the integers onto (ℤ/n)^1 whose kernel is the multiples of n. |
| `FiniteSetAbelianGroup` | theorem | Every finite nonempty set is the carrier of an abelian group. |
| `PowerRootIterate` | theorem | In a group where every point is an ℓ-th power, every point is an ℓ^k-th power for each k. |
| `QuotientByPowersCyclic` | theorem | For a homomorphism of an abelian group onto the integers whose kernel consists of n-th powers, the n-th powers form a subgroup, they are the points whose degree n divides, and the quotient by them is the cyclic group of order n. |
