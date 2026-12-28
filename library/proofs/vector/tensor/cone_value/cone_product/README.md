# cone_product — products of separate contexts and the cone value of a product

The product `cone_product(K, C, D)` of two contexts has the variables of C and then those of D, and at a pair of assignments the two bodies side by side. The chapter shows the product is a context and that its cone value is the sum of the two (`ConeValueProduct`).

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `ConeProductDef` | `cone_product`: field_ops(A) → cone_context(A) → cone_context(A) → cone_context(A) |

## Members

### Products ([product_fields.go](product_fields.go), [product_context.go](product_context.go), [product_level_value.go](product_level_value.go), [value_product.go](value_product.go))

The product of two contexts is a context (`ConeProductContext`). At a common level the tensor with rear taps of the product relabels, site by site, onto the product of the two tensors with rear taps (`ConeProductRelabeling`), where the functional adds, so the values of the truncations add (`ConeProductLevelValue`); values that add from some level on add at every radius and in the limit (`ConeValueLevelSum`).

| Member | Statement |
|---|---|
| `ConeProductFields` | The product of C and D has C's variables and then D's, with their alphabets and sectors, and C's legs and then D's, at their sites; its body at an assignment is C's body at the first part of the assignment beside D's body at the second, with coefficient C's on C's legs times D's on the legs past them. |
| `ConeProductAssignmentParts` | The two parts of an assignment of the product of C and D are assignments of C and of D. |
| `ConeProductAssignmentJoin` | An assignment of C and an assignment of D join into an assignment of the product whose two parts they are. |
| `ConeProductTruncatedBody` | At every level the truncated body of the product at an assignment is C's truncated body at the first part beside D's at the second. |
| `ConeProductExtensions` | Both factors extend to their product, the second by shifting its variables past those of the first. |
| `ConeProductContext` | The product of two contexts over K is a context. |
| `ConeProductLevel` | A common level of two contexts over a field is a level of their product. |
| `ConeProductRelabeling` | At a common level of two contexts and their product, splitting the labels at each site relabels the product's tensor with rear taps onto the product of the two contexts' tensors with rear taps (`site_relabeling`). |
| `ConeProductLevelValue` | At a level n of C, of D and of their product, the value of the product truncated at n is, at every radius, the sum of the values of C and D truncated at n. |
| `ConeValueProduct` | The product of two contexts, the variables and legs of the second numbered after the first's, is a context; its value at every positive radius is the sum of theirs, and so is its cone value. |
