# residue_points — the points of a ring over a finite field with finite residues, in an algebraically closed field

A subring S of a field M over a subfield k, modulo an ideal, is a k-space. A
prime whose residues are finite-dimensional over k is maximal, and the residue
field is then a finite extension of the classes of k; when k is algebraically
closed, every residue class holds a constant. Over a finite field k of q
elements, S modulo a maximal ideal m of dimension d has q^d classes, and inside
an algebraically closed M, m is the kernel of exactly d points of S, each with
image the subfield of q^d elements, on which the automorphisms of that subfield
over k act simply and transitively. The points in the subfield of q^n elements
with kernel m are none unless d divides n, and then d. The subfields of q^d
elements, their inclusions and their automorphisms over k are finite_field's
(`finite_field.FiniteConstantsContained`,
`finite_field.FiniteConstantsAutomorphisms`).

## Members

| Member | Statement |
|---|---|
| `FiniteResiduesPrimeMaximal` | A prime ideal of a subring S of M whose residues are finite-dimensional over a subfield k inside S is maximal |
| `ResidueFieldFiniteOverConstants` | Modulo a maximal ideal of finite dimension over k, the projection maps k by a map of fields onto a subfield of the residue field, over which the residue field is a finite extension, and takes S onto the residue field |
| `ClosedConstantsResidues` | A finite-dimensional maximal residue field over algebraically closed constants has a constant in each residue class. |
| `ResidueModuleOn` | Over a subfield k of M inside a subring S, S modulo an ideal is a k-module |
| `PointKernelMaximal` | A point of S in a finite subfield has maximal kernel with finite residues over k |
| `PointResidueField` | φ: S → M with S/ker φ finite over a finite k ⇒ ker φ maximal and φ(S) a subfield of q^d elements |
| `ColengthCosetCount` | An ideal of S whose residues have dimension d over the finite field k of q elements has q^d cosets |
| `ResidueSize` | S modulo a maximal ideal of finite dimension d over the finite field k has q^d classes, and d is positive |
| `PointTwist` | An automorphism of the image of a point carries it to a point with the same kernel |
| `ResiduePointExists` | A maximal ideal of finite residue dimension over a finite field is the kernel of a point in a closed field |
| `ResiduePointImage` | A point with kernel m has image the subfield of M with q^d elements |
| `PointFactorsThroughAutomorphism` | Two points of one kernel and one image differ by an automorphism of that image over k |
| `ResiduePoints` | Exactly d points of S in M have kernel m, and each has image the subfield of M with q^d elements |
| `PointsInSubfield` | A point of S in a subfield is a point of S in M with values in that subfield |
| `ConstantPointsWithKernel` | The points of S in the subfield with q^n elements with kernel m, of residue degree d, are none unless d divides n, and then d |
