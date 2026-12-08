# curve_point_formula — lists of closed points of a curve over the line read through finitely many parameters over the constants

A list of closed points of a curve over the line, as [algebraic_curve](../algebraic_curve/README.md) holds it, is read here through a tuple of constants. Each label of the list carries a tag: a constant candidate, one of finitely many points fixed in advance, or a point of the first chart in one of two affine forms, its coordinate and basis evaluations read off the tuple. The tags of all labels form a signature, and there are finitely many signatures. On one signature the legal tuples are the zeros of finitely many polynomials over the constants, the two chart ideals of each point are spanned by polynomials in the tuple, and the residues of t and of its inverse at each point are polynomial in it too.

The members build this presentation from the inside out: the signatures of tagged coordinate blocks, the constant candidates as a polynomial system, all of them moved onto common parameter slots for one signature with the two affine forms, and the finitely many signatures covering every admissible list. The two affine forms are one affine branch presentation, `affine_branch_presentation`, which `AffinePointPolynomialBlock` gives from the characters of the first chart of [smooth_curve](../smooth_curve/README.md) and the residues at its regular points, and the signature members assume. The last members read a comparison along one signature as a formula: the comparison of the classes of two products of the points (`ParametricClassEqualityDefinable` of [curve_degree](../curve_degree/README.md)), with the coordinates of the first point pinned to its evaluations, is a ring formula over the constants in the coordinate values of that point on the first chart (`ChartPointSignatureFormula`). [geometric_curve](../geometric_curve/README.md) reads it to show that the closed points whose class lies in a coset of the n-th powers are finitely many or all but finitely many.

The statements spell the constants and the charts as rings, «K», «C0» and «C1», a tuple of constants «total», the value of a parameter polynomial «val», the vanishing of a set of them «van», the ideal the values of a family of parameter polynomials span, «span», the same for constant polynomials, «gen», and the value of a constant polynomial, «read», through the chapter's abbreviation table. The same table holds the vocabulary of the signatures: the parts of a tag «constant», «flag» and «pt», the tags «tagSet», the default tag «default», the tags a label permits «permit» and the signatures «sigs»; the row of a block «row» (blocks labelled in C, «blockRow»); the closed points «closed», those in the first chart «affine», the points a label allows «allow», a point's residues filling a tuple «pin», and a closed point holding the two coordinate differences «factors»; the point of an affine branch «aff», the point a signature reads at a label «labelPoint», and its legal tuples «legal»; a constant polynomial «con», a polynomial moved onto the global slots «mv», and the label data of a signature on them, «J0», «J1», «h0», «h1», «cl», «dl», «global0», «global1», «gc» and «gd»; and tuples agreeing on the global slots «agree» or below a bound «agreeAt», with the chart data of a signature on the first n parameters, «chartsAt».

To read the exact statements and dependencies, run `xugo query family scheme/curve_point_formula`.

## Members

### Affine points as solutions of polynomial equations

A character of the chart A₀ fixing the constants, smooth_curve's `chart_character`, has a point, `character_point`: its kernel, with the meet of A₁ and the kernel's span. When every closed point is regular, the closed points in A₀ are exactly these points, and a character is read by polynomials over k at its residues at t and at a basis of A₀, so the closed points in A₀ are the solutions of finitely many polynomial equations, each the pair of ideals that two polynomial families span at its residues.

That reading is an affine branch presentation, `affine_branch_presentation`: on each branch f, the zero branch ρ(0) = 0 or the unit branch ρ(0)ρ(i) = 1, a finite system D(f) over k in the slots, generators H on M of the first ideal and G(f) on N(f) of the second, and the residues c of t and d(f) of t⁻¹, all polynomial in the slots, such that a tuple of constants solving D(f) lies on its branch and its point, the pair of ideals the generators span at it, is a closed point in A₀ holding t − c and t⁻¹ − d(f) there; and a closed point in A₀ whose residues at t and at the basis fill the tuple's slots is that point, the tuple solving D(f).

| Member | Statement |
|---|---|
| `AffineBranchPresentationDef` | `affine_branch_presentation`: polynomial data over k in a set of slots presenting the closed points of the chart A₀ on the zero branch ρ(0) = 0 and the unit branch ρ(0)ρ(i) = 1 |
| `AffinePointCharacters` | A pair that is a regular point when it is a closed point is a closed point in the chart A₀ exactly when it is the point of a character of A₀ fixing the constants, and then its residue map is such a character |
| `CharacterIdealPolynomialFamilies` | On a curve over the line, when polynomials over k read the characters of A₀ at their residues, polynomial families on t and a basis of A₀, and on t⁻¹ and a basis of A₁, span at those residues the kernel and the second ideal of each such character's point, the second ideal being A₁ when the character kills t |
| `AffinePointCoordinateTuple` | The residues of a regular point in A₀ at t and at indexed elements of A₀ fill a tuple of constants, with the inverse of the residue of t in slot 1 when that residue is not zero |
| `CharacterCoordinateDifferences` | For a character h of A₀ fixing the constants, t − h(t) lies in the first ideal of the point of h, and when h(t)·d = 1 for a constant d, t⁻¹ − d lies in its second |
| `AffinePointBranchRows` | One finite system over k whose solutions are the residue tuples of the closed points in A₀, each point the pair of ideals two polynomial families span at its tuple, is an affine branch presentation once split at the branch |
| `AffinePointPolynomialBlock` | When every closed point is regular, the closed points in A₀ have an affine branch presentation in their residues at t and at a basis of A₀, its first family on t and the basis and its residue of t the slot of t |

### Signatures of tagged blocks

The tag of a label is a value of `prod(bool, prod(bool, prod(set(A), set(A))))`: the first flag marks a constant candidate, the second picks the affine branch, and the point is the candidate.

| Member | Statement |
|---|---|
| `FiniteTaggedBlocks` | Choosing a finite tag and a local tuple for each of finitely many coordinate blocks is choosing one finite signature and one global tuple, when each test reads only its own block's coordinates. |
| `TaggedPointAssignments` | A single signature and a global tuple realize a prescribed point assignment whenever each active block can realize its own point; a block may also prescribe some of its parameter values. |
| `FixedAndAffinePointSignatures` | A finite labeled collection is classified by constant candidates and two affine branches: fixed labels take their prescribed points, and the first label uses an affine row and recovers any affine point with the prescribed coordinates. |
| `PinnedSignatureWitnesses` | An admissible point labeling with a specified value is represented by a legal signature whose tuple has the coordinates of that point; tests may read all active labels. |

### The points of one signature as polynomial systems

The constant candidates' polynomial systems come first; `TaggedChartPointPolynomials` keeps a file of its own, the centerpiece of the section, where the data of every label of a signature, a constant candidate's or the affine branch presentation's, is moved onto common parameter slots.

| Member | Statement |
|---|---|
| `ConstantPointPolynomialBlock` | The chart ideals and the residues of t and of its inverse at a fixed regular point are given by constant polynomials over any parameter slots. |
| `ConstantPointPolynomialFamilies` | The two chart models of all constant candidates are chosen at once. |
| `TaggedChartPointPolynomials` | On a fixed signature the constant candidates and an affine branch presentation give one finite system of scalar equations over common parameter slots and two chart families: the legal tuples recover the indicated points with their two coordinate residues, and both the equations and the points read only those slots. |

### All signatures at once

| Member | Statement |
|---|---|
| `CurvePointSignatureCoverage` | Given an affine branch presentation, finitely many signatures cover every compatible list of points; for each scalar solution on the distinguished affine row the coordinate and basis evaluations determine the prescribed first point. |
| `CurvePointPolynomialPresentations` | Given an affine branch presentation, for the same finite signatures and point assignments each signature has one finite system of scalar equations, the generators of both chart ideals, and their two linear factors. |
| `CurvePointParameterSignatures` | Lists of closed points with a free first affine point and prescribed fixed entries are presented on a finite initial segment of parameters, with distinct addresses for the line coordinate and the first-chart basis and finite equations and generators on both charts for every signature. |

### The comparison along a signature as a formula

| Member | Statement |
|---|---|
| `ChartPointSignatureFormula` | On one signature with chart data, the comparison of the classes of two products of its points, with the specified coordinates pinned, is a ring formula over the constants in the coordinate values of the point on the first chart. |
