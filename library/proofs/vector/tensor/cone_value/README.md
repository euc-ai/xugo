# cone_value — tensor functionals of a valued field, contexts of variables with sectors, and the cone value of a context

A tensor functional of a field with a real valuation assigns a real number to each nonzero tensor placed at sites of the plane: it adds on tensor products, is the negative of the valuation on scalars, does not increase under linear maps at single sites whose entries are integral, and at a direct sum on a set of sites is the soft maximum at the mean width of the set. `tensor_functional(K, ν, p)` says so for the field K, the function ν that is the negative of the valuation, and the functional p. The local prices at the finite places of a number field and the geometric prices are tensor functionals (`LocalPriceFunctional`, `GeomPriceFunctional`), and the chapter is stated for any tensor functional, so one cone value serves them all. `TensorFunctionalMotion` is the convexity of a value in the sites of the legs.

A sector is a closed interval of slopes of positive length, written as the pair of its ends: the slope s stands for the direction (s, 1), a unit direction of positive height scaled to height one, and the temperature of a point z at s is s · z(0) + z(1). `sector_width(I, S)` is the part of the mean width of a finite set S that the directions of I contribute, and `sector_rear_points(I, r)` are the far points, on the square of radius r, at which copies of a label make the width of a set count in the sector I alone.

A context is a value of the record `cone_context(A)`: `C.arity` variables, numbered from 0, each with a finite alphabet of numbers `C.alphabet(i)` and a sector `C.sector(i)`; `C.legs` legs, numbered from 0, the leg j at the site `C.site(j)`; and the body `C.body(x)`, a tensor on the legs for each assignment x of the variables. A leg has finitely many labels, or it is an infinite leg, indexed by all natural numbers: the index i is the label `number_label(i)`. `site_truncate(R, n, T)` cuts the infinite legs of a tensor to the indices below n and leaves the other legs alone, which from the level one on commutes with setting two tensors side by side (`SiteTruncateJuxtapose`), and `cone_truncate(K, n, C)` truncates the body of a context at every assignment. `cone_context_on(K, ν, C)` says the data form a context over K with the valuation -ν: one format for all assignments; from some level on, truncated terms that are nonzero tensors over K on the legs; separating taps among the legs with finitely many labels; and coefficients that decay along the infinite legs, the valuation of an entry growing at least linearly in the sum of its indices. For a context whose legs all have finitely many labels the truncations are the context itself and the decay holds for every ν. A value of a context is a function of the assignment with values in the natural numbers, and `cone_type(C, I, f)` says the value f depends only on the variables whose sector lies within I.

Families of tensors are compared by `simultaneous_restriction`, integral maps at single sites that are the same for every member of the family, which is the notion a tensor functional reads. Where legs may be infinite the terms of contexts are compared by `truncation_restriction(K, ν, S, E, X, a, Y, b)`: on a fixed finite set S of sites, every truncation of the X(e), its legs grouped at the sites a, is a simultaneous restriction of some truncation of the Y(e), grouped at the sites b, the source level and the maps not depending on e. For legs with finitely many labels the two notions agree, and restrictions through truncations compose (`TruncationRestrictionFinite`, `TruncationRestrictionCompose`).

The cone value is built in four steps. `cone_backed(K, C, r)` is the sum over the assignments of the term with the rear taps of each variable at the radius r, and `cone_backed_value(K, p, C, r)` is the functional at that tensor less the value the rear taps have with one tap of each variable at the origin; both are read where the legs have finitely many labels, so for a context with an infinite leg at its truncations. `cone_rear_value(K, p, C, r)`, the value at the radius r, is the supremum of `cone_backed_value` over the truncations of C whose terms are nonzero, and `cone_value(K, p, C)` is its limit as r grows: the supremum over the truncations first, at each radius, and the limit in the radius second. From some level on the truncations are contexts whose values increase with the level to the value at the radius (`ConeTruncationLevels`), and for a context whose legs have finitely many labels every level gives one value (`ConeFiniteLegsValue`). The other members say the values at the radius r decrease to a finite limit, and give the rules of the cone value: a context with no variable, a shared label, products of separate contexts, integral maps, convexity in the sites of the body, translation, triangular changes of variables, and the entropy bound for one more tap of a value. The operations on contexts the rules are stated with are `cone_product`, `cone_tap`, `cone_label`, `cone_place` and `cone_translate`, and `cone_extension(K, ν, C, E, u)` says E keeps the variables and factors of C and may adjoin others.

## Definitions

| Member | Statement |
|---|---|
| `SiteScalarDef` | `site_scalar`: ring_ops(A) → A → site_tensor(A, B) |
| `SiteWordDef` | `site_word`: ring_ops(A) → (B → set(num → num)) → (B → num → num) → site_tensor(A, B) |
| `SiteFamilySumDef` | `site_family_sum`: ring_ops(A) → set(D) → (D → site_tensor(A, B)) → site_tensor(A, B) |
| `SiteJuxtaposeDef` | `site_juxtapose`: ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) → site_tensor(A, num) |
| `SimultaneousRestrictionDef` | `simultaneous_restriction`: field_ops(A) → (A → real) → set(B) → set(D) → (D → site_tensor(A, B)) → (D → site_tensor(A, B)) → bool |
| `SiteTruncateDef` | `site_truncate`: ring_ops(A) → num → site_tensor(A, num) → site_tensor(A, num) |
| `TruncationRestrictionDef` | `truncation_restriction`: field_ops(A) → (A → real) → set(B) → set(D) → (D → site_tensor(A, num)) → (num → B) → (D → site_tensor(A, num)) → (num → B) → bool |
| `TensorFunctionalDef` | `tensor_functional`: field_ops(A) → (A → real) → (site_tensor(A, num → real) → real) → bool |
| `ConeContextData` | the record `cone_context_of(arity, alphabet, sector, legs, site, body)` |
| `ConeAssignmentsDef` | `cone_assignments`: cone_context(A) → set(num → num) |
| `SlopeDirectionDef` | `slope_direction`: real → num → real |
| `DepthSiteDef` | `depth_site`: real → num → real |
| `SectorWithinDef` | `sector_within`: prod(real, real) → prod(real, real) → bool |
| `SectorWidthDef` | `sector_width`: prod(real, real) → set(num → real) → real |
| `SectorRearConeDef` | `sector_rear_cone`: prod(real, real) → set(num → real) |
| `SectorRearSideDef` | `sector_rear_side`: prod(real, real) → real → num → real → set(num → real) |
| `SectorRearPointsDef` | `sector_rear_points`: prod(real, real) → real → set(num → real) |
| `ConeTruncateDef` | `cone_truncate`: field_ops(A) → num → cone_context(A) → cone_context(A) |
| `ConeContextOnDef` | `cone_context_on`: field_ops(A) → (A → real) → cone_context(A) → bool |
| `ConeTermDef` | `cone_term`: field_ops(A) → cone_context(A) → (num → num) → site_tensor(A, num → real) |
| `ConeRearWordDef` | `cone_rear_word`: cone_context(A) → real → (num → num) → (num → real) → num → num |
| `ConeBackedDef` | `cone_backed`: field_ops(A) → cone_context(A) → real → site_tensor(A, num → real) |
| `ConeBackedValueDef` | `cone_backed_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real |
| `ConeRearValueDef` | `cone_rear_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real → real |
| `ConeValueDef` | `cone_value`: field_ops(A) → (site_tensor(A, num → real) → real) → cone_context(A) → real |
| `ConeTypeDef` | `cone_type`: cone_context(A) → prod(real, real) → ((num → num) → num) → bool |
| `ConeEntropyDef` | `cone_entropy`: cone_context(A) → ((num → num) → num) → real |
| `ConeProductDef` | `cone_product`: field_ops(A) → cone_context(A) → cone_context(A) → cone_context(A) |
| `ConeAssignmentPullDef` | `cone_assignment_pull`: num → (num → num) → (num → num) → num → num |
| `ConeExtensionDef` | `cone_extension`: field_ops(A) → (A → real) → cone_context(A) → cone_context(A) → (num → num) → bool |
| `ConeTapDef` | `cone_tap`: field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → cone_context(A) |
| `ConeExplicitTapDef` | `cone_explicit_tap`: field_ops(A) → cone_context(A) → ((num → num) → num) → (num → real) → bool |
| `ConeLabelDef` | `cone_label`: field_ops(A) → set(num) → prod(real, real) → num → (num → num → real) → cone_context(A) |
| `ConeTriangularDef` | `cone_triangular`: cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool |
| `ConePlaceDef` | `cone_place`: cone_context(A) → (num → num → real) → cone_context(A) |
| `ConeTranslateDef` | `cone_translate`: cone_context(A) → (num → real) → cone_context(A) |
| `ConeCopiesDef` | `cone_copies`: field_ops(A) → cone_context(A) → num → cone_context(A) |

## Members

| Member | Statement |
|---|---|
| `LocalPriceFunctional` | A local price at a finite place of a number field, at a positive scale t, is a tensor functional of the field: the negative of its valuation is t times the logarithm of the absolute value at the place. — card |
| `GeomPriceFunctional` | A geometric price over a field is a tensor functional of the field with the trivial valuation. — card |
| `TensorFunctionalMotion` | The value of a tensor functional at a fixed nonzero tensor is jointly convex in the sites of its legs, and does not change when all legs are translated by one vector. — card |
| `SiteTruncateJuxtapose` | From the level one on, truncation commutes with setting two tensors side by side, for tensors on numbered legs whose coefficients lie in the field. — card |
| `ConeTruncationLevels` | From some level on the truncations of a context are contexts, and at each radius their values do not decrease as the level grows and converge to the value of the context at that radius, which is at least each of them. — card |
| `ConeFiniteLegsValue` | Where the terms of a context are nonzero and every leg of its body has finitely many labels, the body of each truncation is the body of the context, and the value at a radius is the functional at the tensor with rear taps less the rear reference: every level of truncation gives that one number. — card |
| `ConeRearValueDecreasing` | The value of a context at the radius r, the supremum over its truncations of the value with the rear reference subtracted, does not increase as the radius grows, and is bounded below over all positive radii. — card |
| `ConeValueLimit` | The cone value of a context is the finite limit of its values at the radius r, and lies below each of them. — card |
| `ConeValueNoVariables` | The cone value of a context with no variable is the limit, as the level grows, of the values of the functional at its one term truncated at the level; where every leg of the term has finitely many labels it is the value of the functional at the term. — card |
| `ConeLabelValue` | One variable with q letters and the sector I whose body is its taps at a finite nonempty set of sites is a context, of cone value the width of the set in I times log q. — card |
| `ConeFreshTapRaise` | For a variable with q letters and the sector I tapped only at the height a, a second tap at a height h ≥ a raises the cone value by exactly (h − a) times the angular mass of I times log q. — card |
| `ConeValueProduct` | The product of two separate contexts is a context, and its cone value is the sum of theirs. — card |
| `TruncationRestrictionFinite` | For families of tensors whose legs have finitely many labels, restriction through truncations is the simultaneous integral restriction of the tensors grouped at their sites. — card |
| `TruncationRestrictionCompose` | Restrictions through truncations, on one set of sites and one index set, compose. — card |
| `ConeValueRestriction` | Between two bodies on the same variables, a simultaneous integral restriction of the terms through truncations does not increase the value at any radius, nor the cone value. — card |
| `ConeValueConvex` | The cone value of a context is jointly convex in the sites of the legs of its body. — card |
| `ConeValueTranslation` | Translating the whole body of a context by v adds to its cone value the sum over the variables of the logarithm of the alphabet's size times the width of {v} in the variable's sector. — card |
| `ConeValueReindex` | Reading the body of a context along a triangular change of variables gives a context with the same cone value. — card |
| `ConeTapContext` | Adding a tap of a value to a context gives a context that extends it along the identity and has an explicit tap of the value at the new site. — card |
| `ConeExtensionCompose` | An extension of an extension of a context is an extension of it, along the composite renumbering. — card |
| `ConeTapBound` | In a context with explicit taps of a value f of type I at a finite nonempty set Z of sites, one more tap of f at a site b does not lower the cone value, and raises it by at most the increase of the width in I from Z to Z with b, times the entropy of f. — card |
