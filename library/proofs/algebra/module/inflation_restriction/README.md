# inflation_restriction — inflation from a quotient and restriction to a normal subgroup: descent along onto maps, the sequence in degree one and by dimension shifting above it, coefficient isomorphisms

Cochains inflate from a quotient by [group_cohomology](../group_cohomology/README.md)'s `group_cochain_pullback`. Inflation and restriction are exact in each positive degree n below which the normal subgroup has no cohomology: inflation from the quotient is one-to-one and its image is the kernel of restriction. Degree one is a computation with crossed maps; above it the coefficients are embedded in their coinduced module, all kept in one host type of functions on sequences so that the induction on the degree runs over one type of modules. The sequence is also stated along any onto homomorphism, carried there along the isomorphism the homomorphism induces on the quotient, so a group only isomorphic to a quotient applies it directly.

To read the exact statements and dependencies, run `xugo query family algebra/module/inflation_restriction`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `InflationCochainMap` | theorem | Pulling cochains back along a homomorphism φ: G → Q is a cochain map from the cochains of Q with values in N to those of G with values in M, when N sits in M linearly and Q acts on N through φ as G acts on M. |
| `InflationRestrictionExact` | theorem | For an onto homomorphism φ: G → Q whose kernel has no cohomology in the degrees strictly between 0 and n, inflation along φ, with values in the invariants of the kernel, is injective in degree n and its image is the kernel of restriction. |
| `InflationRestrictionQuotient` | theorem | The same for the quotient by a normal subgroup, along the projection onto it. |
| `InflateVanishing` | theorem | For a normal subgroup with no cohomology in degrees 1 to n, the quotient, with values in the invariants of the subgroup, has no cohomology in degree n exactly when the group has none. |
| `FactoringCochainDescends` | theorem | A cochain of G that depends only on the images of its arguments under a homomorphism onto J is pulled back from a cochain of J. |
| `inflationReflectsZero` | internal | Pulling back along a homomorphism onto J kills no nonzero cochain of J. |
| `FactoringCocycleBounds` | theorem | If J, onto which G maps, has no cohomology in a degree with values in a submodule it acts on as G does, a cocycle of G with values there that depends only on the images under the map is the coboundary of a cochain pulled back from J. |
| `IsomorphicCohomologyVanishes` | theorem | Along an isomorphism of acting groups that matches the two actions, vanishing of the cohomology in a positive degree passes from the target to the source. |
| `IsomorphicModulesCohomologyVanishes` | theorem | An isomorphism of groups together with an isomorphism of their modules that matches the two actions carries vanishing of the cohomology in a positive degree from the target pair to the source pair. |
