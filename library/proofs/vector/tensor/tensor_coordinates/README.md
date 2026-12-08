# tensor_coordinates — a tensor's coefficient array as the coordinates of an element of a tensor product of modules

A tensor of this domain is a coefficient array: one entry for each choice
of a label at every site. The arrays on a finite set of sites K, with the
labels Λ(s) at each site s, are the free module on those choices,
`free_module_record(R, «box»(Λ, K))`. Cut the sites J into S and J ∖ S: the
tensor product of the arrays on S with the arrays on J ∖ S, in the sense
of `algebra/module/tensor_product`, is the module of arrays on J, the pure
tensor u ⊗ v going to the juxtaposition of u and v, whose entry at a
choice is u's entry at its part on S times v's entry at its part on
J ∖ S. A linear map at one site of S acts on the juxtaposition through its
first factor alone: in these coordinates it reads as that map tensored
with the identity. So the site tensors' product and one-site maps read, in
coordinates, as the tensor product and the linear maps of modules. One cut
is stated at a time, as the binary tensor product of modules allows.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## The arrays on J as a tensor product (coordinates.go)

| Member | Statement |
|---|---|
| `BoxRestrict` | the part on K ⊆ J of a choice over J is a choice over K |
| `BoxSplit` | cutting a choice over J into its parts on S and J ∖ S is a bijection of the choices over J onto the pairs of choices over S and over J ∖ S |
| `JoinDelta` | the juxtaposition of the generators at the two parts of a choice y over J is the generator at y |
| `JoinBilinear` | the juxtaposition is bilinear, from the arrays on S and on J ∖ S to the arrays on J |
| `CutTensorInverse` | a linear map from the arrays on J into the tensor product of the arrays on S and on J ∖ S sends the juxtaposition of u and v to u ⊗ v |
| `CutTensorIsomorphism` | u ⊗ v ↦ the juxtaposition of u and v is an isomorphism of the tensor product of the arrays on S and on J ∖ S onto the arrays on J |

## Site tensors in coordinates (site_tensors.go)

| Member | Statement |
|---|---|
| `CoeffArray` | the coefficients of a tensor on K are an array on K, read over any labels that are the tensor's at the sites of K |
| `JoinProduct` | for an array u on S ⊆ J and an array v on J ∖ S, the tensor on J whose coefficients are their juxtaposition and the tensor product of the tensors of u and v are each a restriction of the other: they differ only in how a label at a site is spelled |
| `SiteMapJoin` | a linear map at a site s of S acts on the juxtaposition of an array u on S and an array v on J ∖ S through u alone: it is the juxtaposition of the map applied to u with v — read in the coordinates of `CutTensorIsomorphism`, f(u) ⊗ v |
