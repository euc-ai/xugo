# tate_module — the ℓ-adic Tate module of an abelian group as a module over the ℓ-adic integers, the structure of a group of ℓ-power order with finite ℓ-torsion, the rank read off the growth of the fixed points of an endomorphism, and divisibility by ℓ from a presentation by points

The Tate module of an abelian group G at ℓ is the inverse limit of its ℓ^k-torsion under multiplication by ℓ. Here a group is a `group_ops` record written multiplicatively, so the torsion `group_torsion(G, l ^ k)` of [abelian_torsion](../../group/abelian_torsion/README.md) is the kernel of the ℓ^k-th power and the transition map is the ℓ-th power. `tate_module(G, l)` is `adic_limit_module` of [adic_integers](../../ring/adic_integers/README.md) on that tower: its members are the sequences s with s(k) in the ℓ^k-torsion and s(k) the ℓ-th power of s(k + 1) (`TateModuleMembership`), and the operations act coordinate by coordinate, a residue sequence acting on the k-th coordinate through its k-th residue (`TateModuleCoordinates`). An abelian group is a module over the integers through its powers (`GroupIntegerModuleOn`); the Tate module of an abelian group is a module over the ℓ-adic integers, and a homomorphism of groups induces a linear map of Tate modules, `tate_module_map`, applied coordinate by coordinate (`TateModuleOn`). Read through an isomorphism Φ of an integer module M with the integer module of a group G, a linear map one-to-one onto the n-torsion of M is an isomorphism onto the n-torsion of G (`IntegerModuleTorsionIsomorphism`), and a linear map of M onto N with kernel n·M identifies N with G modulo its n-th powers (`IntegerModuleCokernelIsomorphism`).

Restricting an abelian group to its members of ℓ-power order keeps its ℓ-torsion and its Tate module (`TateModulePrimaryPart`).

A group whose members have ℓ-power order and whose ℓ-torsion is finite is a finite group times finitely many copies of the Prüfer group. The facts about the group alone are [abelian_torsion](../../group/abelian_torsion/README.md)'s: every ℓ^k-torsion is then finite, the divisible part `group_divisible_part(G, l)`, the members divisible by every power of ℓ, is a subgroup of finite index on which the ℓ-th power is onto, and the ℓ-primary part of any abelian group keeps its torsion layers. This chapter reads them through the Tate module: a coordinate of the Tate module ranges over the ℓ^k-torsion of the divisible part (`TateCoordinateImage`), the Tate module is torsion-free and finitely generated, and `FiniteLayerStructure` assembles the structure: the ℓ^k-torsion of the divisible part is `cyclic_power_group(l ^ k, s)`, the group (ℤ/ℓ^k)^s, and the Tate module is free of rank s. `PrimaryPartLayerStructure` gives the same structure to the ℓ-primary part of any abelian group with finite ℓ-torsion. An endomorphism with finite kernel on the divisible part has a kernel of order ℓ^v, where v is the valuation of the determinant of the induced map of the Tate module (`KernelOrderDeterminant`). The proof reads the kernel on a high enough torsion layer (abelian_torsion's `FiniteKernelInTorsionLayer`), counts it as the m-torsion of the cokernel of an integer lift of the matrix, a finite group whose order is the absolute value of the determinant (`IntegerMatrixQuotientTorsion`), and reads the valuation off the residues of that determinant (`AdicDeterminantResidue`, `AdicValuationFromTorsionOrder`), against the order of the p^k-torsion of a finite abelian group, at least the p-part of the order of the group by Sylow's theorem (sylow's `PrimePowerTorsionLowerBound`) and at most it (abelian_torsion's `PrimePowerTorsionUpperBound`).

Further members read the rank off a count, with no structure known in advance. Let σ be an endomorphism and G_k the fixed points of its ℓ^k-th iterate `function_iterate(σ, l ^ k)`, the iterate of [nat_arith](../../../nat_num/nat_arith/README.md). If the orders of the G_k grow at most like $\ell^{c + r \cdot k}$ and the G_k exhaust the ℓ-torsion, then the ℓ-torsion is finite (abelian_torsion's `LinearGrowthFiniteLayer`): on the ℓ-torsion, a vector space over the field of ℓ elements, the ℓ^k-th iterate minus one is the ℓ^k-th power of σ − 1 (abelian_torsion's `PrimePowerIterateSplit`), and a kernel that grew by a dimension at every step would outrun a linear bound. If the orders are eventually exactly $\ell^{c + r \cdot k}$ and the G_k exhaust G, the Tate module is free of rank r (`GrowthSlopeIsRank`). An integer matrix supplies such a count (`FixedPointDeterminantTateRank`): when the fixed points of the r-th iterate number det(I − Cʳ) for a d × d integer matrix C with determinant prime to ℓ, the multiplicity growth of [characteristic_polynomial](../characteristic_polynomial/README.md) gives the valuation of the count along the levels u·m·ℓ^j, from which the fixed points of ℓ-power order along the levels m·ℓ^j are counted ([sylow](../../group/finite_group/sylow/README.md)'s `PrimaryFixedPointTower` and `PrimaryFixedPointCount`, which read only that growth), and the Tate module is free of rank d. This is how the rank 2g of the Tate module of a curve's class group is read off its class numbers over the extensions of the constant field.

Divisibility by ℓ comes from a presentation by points (`CofiniteFibreDivisible`). A torsion abelian group with finite ℓ-torsion that is the image of the integer combinations of degree zero of an infinite set T is ℓ-divisible once each coset fibre of T modulo ℓ-th powers is finite or cofinite and the points of each finite exceptional set carry relations whose coefficient there is −(ℓk + 1): some fibre is infinite ([abelian_torsion](../../group/abelian_torsion/README.md)'s `InfiniteFibreModuloPowers`), hence cofinite, and the relations, prime to ℓ at their point, bring every point difference into the combinations whose class is an ℓ-th power.

To read the exact statements and dependencies, run `xugo query family algebra/module/tate_module`.

## The Tate module

| Member | Status | Statement and purpose |
|---|---|---|
| `GroupIntegerModuleDef` | definition | A group read as a module over the integers: an integer acts by the power. |
| `GroupIntegerModuleOn` | theorem | Integer powers give an abelian group the structure of a module over the integers. |
| `GroupIntegerModuleHom` | theorem | A homomorphism of abelian groups is linear for the integer power actions. |
| `GroupIntegerModuleAdditiveGroup` | theorem | The additive group of a group read as a module over the integers is the group itself. |
| `FieldAutomorphismUnitsIsomorphism` | theorem | An automorphism of a subfield carries a set of its nonzero members onto its image, isomorphically as modules over the integers when both are groups under the product. |
| `GroupIntegerModuleNaturalPower` | theorem | A natural number acts on a group read as a module over the integers by its ordinary power. |
| `IntegerModuleTorsionIsomorphism` | theorem | A linear map one-to-one onto the $n$-torsion of an integer module $M$, followed by an isomorphism of $M$ with the integer module of a group $G$, is an isomorphism of additive groups onto $G[n]$. |
| `IntegerModuleCokernelIsomorphism` | theorem | A linear map $\delta : M \to N$ onto, with kernel $n \cdot M$, and an isomorphism $\Phi$ of $M$ with the integer module of a group $G$ identify $N$ with $G / G^n$, $\delta(x)$ going to the coset of $\Phi(x)$. |
| `TateModuleDef` | definition | The inverse limit of the ℓ^k-torsion of a group under the ℓ-th power, with the action of the residue sequences. |
| `TateModuleMapDef` | definition | The map of sequences a map of groups induces, applied coordinate by coordinate. |
| `TateModuleMembership` | theorem | A sequence is in the Tate module exactly when its k-th term lies in the ℓ^k-torsion and is the ℓ-th power of the next term. |
| `TateModuleCoordinates` | theorem | Zero, sum, negative and scalar action of the Tate module, read at level k: the unit, the product, the inverse, and the integer power by the k-th residue. |
| `TateModuleOn` | theorem | The Tate module of an abelian group is a module over the ℓ-adic integers, its members are the compatible sequences of ℓ^k-torsion points, and a homomorphism of abelian groups induces a linear map of Tate modules. |

## Inverse limits of towers

| Member | Status | Statement and purpose |
|---|---|---|

## The ℓ-primary part

| Member | Status | Statement and purpose |
|---|---|---|
| `TateModulePrimaryPart` | theorem | Restricting an abelian group to its ℓ-primary part keeps its ℓ-torsion and its Tate module. |
| `PrimaryPartLayerStructure` | theorem | The ℓ-primary part of an abelian group with finite ℓ-torsion has the finite-layer structure of `FiniteLayerStructure`. |
| `DivisibleTorsionLayers` | theorem | If the ℓ-th power is onto, the ℓ^r-torsion is a product of cyclic groups of order ℓ^r, as many as the rank of the Tate module. |

## Groups of ℓ-power order with finite ℓ-torsion

| Member | Status | Statement and purpose |
|---|---|---|
| `TateCoordinateImage` | theorem | Evaluation at level k maps the Tate module onto the ℓ^k-torsion of the divisible part. |
| `TateCoordinateKernel` | theorem | The kernel of evaluation at level k consists exactly of the ℓ^k-multiples in the Tate module. |
| `TateModuleTorsionFree` | theorem | A nonzero ℓ-adic scalar acts injectively on the Tate module at a prime ℓ. |
| `TateModuleFinitelyGenerated` | theorem | With finite ℓ-torsion, Tate sequences lifting the finitely many points of the first layer generate the Tate module over the ℓ-adic integers. |
| `FiniteLayerStructure` | theorem | In an abelian group of ℓ-power order with finite ℓ-torsion, the divisible part is a divisible subgroup of finite index whose ℓ^k-torsion is (ℤ/ℓ^k)^s, and the Tate module is free of rank s. |

## The order of a kernel

| Member | Status | Statement and purpose |
|---|---|---|
| `AdicDeterminantResidue` | theorem | Reduction of an ℓ-adic matrix determinant agrees with the determinant of an integer lift of its entries. |
| `IntegerMatrixQuotientTorsion` | theorem | The kernel count modulo m equals the m-torsion count of the integer cokernel, whose order is the absolute determinant. |
| `AdicValuationFromTorsionOrder` | theorem | A finite primary torsion layer smaller than its modulus detects the first nonzero residue of the adic order lift. |
| `KernelOrderDeterminant` | theorem | In such a group, an endomorphism with finite kernel on the divisible part has a kernel there of order ℓ^v, where the determinant of the induced map of the Tate module is ℓ^v times a unit. |

## The rank from the growth of fixed points

| Member | Status | Statement and purpose |
|---|---|---|
| `GrowthSlopeIsRank` | theorem | If the fixed points exhaust the group and their order is $\ell^{c + r \cdot k}$ for all large k, the Tate module is free of rank r. |
| `PrimaryGrowthSlopeIsRank` | theorem | If the points of ℓ-power order fixed by the (m·ℓ^j)-th iterates of an endomorphism number $\ell^{c + r \cdot j}$ and exhaust the ℓ-primary part, the ℓ-torsion is finite and the Tate module is free of rank r. |
| `IntegerModuleIsomorphismGroups` | theorem | A module isomorphism onto the integer module of a group is a group isomorphism of the additive group onto the group. |
| `FixedPointDeterminantTateRank` | theorem | If each point of ℓ-power order is fixed by a positive iterate of an endomorphism of an abelian group, and the r-th iterate fixes finitely many points, det(I − Cʳ) in number, for a d × d integer matrix C with determinant prime to ℓ, the ℓ-torsion is finite and the Tate module is free of rank d. |

## Divisibility from a presentation by points

| Member | Status | Statement and purpose |
|---|---|---|
| `CofiniteFibreDivisible` | theorem | A torsion abelian group with finite $\ell$-torsion, generated by degree-zero integer combinations of an infinite point set whose coset fibres modulo $\ell$-th powers are finite or cofinite and whose finite exceptional sets admit coprime kernel relations, is $\ell$-divisible. |
