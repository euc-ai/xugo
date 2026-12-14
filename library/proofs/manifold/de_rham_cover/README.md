# de_rham_cover — two-open covers: the Mayer–Vietoris sequence, its connecting map and finite-dimensional cohomology

The chapter compares the cohomology of a manifold with that of two
open sets covering it. The cover complex of pairs of forms is the
direct product cochain complex of the two open de Rham complexes; its
two maps make a short exact sequence of cochain complexes once smooth
weights subordinate to the cover are supplied. Its long exact sequence
is Mayer–Vietoris, with a connecting map that is natural under pullback
and commutes with multiplication by a closed form up to a degree sign.
Finite-dimensional cohomology of compact smooth manifolds follows from
the existence of a finite smooth good cover ([good_cover](../good_cover/README.md))
and the sheaf–Čech comparison ([de_rham_sheaf](../de_rham_sheaf/README.md)).
The complex, its classes and their pullback are [de_rham](../de_rham/README.md)'s.

## Two-open covers and Mayer–Vietoris

For open U and V covering the manifold M, `de_rham_cover_complex(M, U, V)`
is `product_cochain_complex(de_rham_complex(open_submanifold(M, U)), de_rham_complex(open_submanifold(M, V)))`.
Its elements are pairs of normalized form families on the same base type.
The two maps are paired restriction and the **U-minus-V** difference of
restrictions to the intersection. Local agreement glues a unique global
form: a chart crossing both opens is read through its restricted charts,
since neither local form need have an active component at the whole
ambient chart.

The final surjection uses two supplied smooth scalar weights φ and ψ.
Their supports are closed in the whole manifold and contained in U and V,
respectively, and φ+ψ=1 on its carrier. For an intersection form ω, extend
ψω into U and −φω into V. Their difference is ω. Neither compact support
nor nonnegativity is needed; the support containment is what makes the
zero extensions smooth. `MayerVietoris` packages these facts as the
generic short exact sequence of cochain complexes.

`EuclideanProductMayerVietoris` supplies this sequence for
`product_manifold(open_submanifold(M, U ∪ V), N)` with arbitrary open sets
U, V of M and any smooth manifold N. A subordinate two-open partition on
`open_submanifold(M, U ∪ V)` pulls back along the first projection; neither
factor need be compact or oriented.

`cochain_complex.ProductCochainCohomologyIso` identifies the cohomology of
the cover complex with the product of the two open cohomologies. With this
identification the long exact sequence reads

$$
0\longrightarrow H^0(M)\longrightarrow H^0(U)\times H^0(V)\longrightarrow H^0(U\cap V)\longrightarrow H^1(M)\longrightarrow\cdots\longrightarrow H^k(M)\longrightarrow H^k(U)\times H^k(V)\longrightarrow H^k(U\cap V)\longrightarrow H^{k+1}(M)\longrightarrow\cdots.
$$

The first two arrows are the class restriction pair and its difference.
`de_rham_connecting` uses the generic lift, differentiate and glue map.
`ConnectingClass` computes it from any lift, and the three exactness
positions and the injective start transport across
`ProductCochainCohomologyIso`. Exactness and linearity are asserted on
cohomology carriers, not on arbitrary sets of forms.

## Natural maps and the connecting sign

A smooth map taking each source open into the corresponding target open
pulls back the two cover sequences. Full inverse-image equality is not
needed. The two cochain squares commute on their degree carriers, which
is precisely the hypothesis of the generic connecting naturality theorem.
Thus the square involving δ commutes as well as the restriction squares.

For a global closed p-form γ and a closed intersection k-form ω, let η
represent δ[ω]. The two wedge formulas are

$$
\delta[\omega\wedge\gamma\vert_{U\cap V}]=[\eta\wedge\gamma],
\qquad
\delta[\gamma\vert_{U\cap V}\wedge\omega]=(-1)^p[\gamma\wedge\eta].
$$

They are stated directly on closed representatives, including the equation
that η represents the connecting class. The Leibniz rule fixes the sign;
changing η by an exact form changes the displayed product by an exact form.

## Compact manifolds

A compact smooth manifold admits a finite smooth good cover
(`good_cover.CountableSmoothGoodCover`). Such a cover is de Rham acyclic
(`de_rham_sheaf.GoodCoverDeRhamAcyclic`), so Leray's theorem and the sheaf
de Rham theorem identify its Čech cohomology of the locally constant real
functions with the manifold's de Rham cohomology. Since the Čech cochain
and cohomology modules of a finite good cover are finite-dimensional
(`de_rham_sheaf.GoodCoverCechFiniteDimensional`), compact smooth manifolds
have finite-dimensional de Rham cohomology in every degree.

## Definitions

| Member | Constant |
|---|---|
| `CoverComplexDef` | `de_rham_cover_complex(M, U, V)` |
| `CoverRestrictionDef` | `de_rham_cover_restriction(M, U, V)` |
| `CoverDifferenceDef` | `de_rham_cover_difference(M, U, V)` |
| `ConnectingDef` | `de_rham_connecting(M, U, V, k, s)` |

## The cover sequence

| Member | Statement |
|---|---|
| `CoverGluing` | Agreeing forms on two covering opens glue uniquely — card |
| `CoverCochain` | The cover complex and its two maps are cochain objects — card |
| `CoverDifferenceSurjective` | Subordinate weights make the difference onto in every degree — card |
| `MayerVietoris` | A two-open cover with supplied weights gives a short exact sequence — card |
| `EuclideanProductMayerVietoris` | Product of a two-open union with any smooth manifold gives that sequence — card |
| `ConnectingClass` | Differentiate any lift and glue to compute the connecting class — card |
| `MayerVietorisMaps` | The three cohomology maps are linear on their carriers — card |
| `MayerVietorisExact` | Exactness at each of the three repeating positions — card |
| `MayerVietorisStart` | The first map in degree zero is injective — card |
| `CoverPullbackSquares` | Pullback along a map carrying each designated open into its counterpart gives a cochain map and two commuting squares — card |
| `ConnectingNaturality` | Pullback commutes with the connecting maps — card |
| `ConnectingWedgeRight` | Right multiplication by a closed form commutes with δ — card |
| `ConnectingWedgeLeft` | Left multiplication by a closed p-form commutes with δ up to (-1)^p — card |

## Finite-dimensional cohomology

| Member | Statement |
|---|---|
| `CompactManifoldFiniteCohomology` | Compact smooth manifolds have finite-dimensional de Rham cohomology in every degree |
