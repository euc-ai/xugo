# tensor_read — formal depth, the plane profiles a derivation certifies for the elements of a ring

A depth relation assigns profiles on the plane to elements of a ring. The depth rules close it under the pointwise minimum at a sum, the infimal convolution at a product when that convolution is bounded below at some point, the pointwise maximum of two profiles of one element, and the dilation by qʲ at a qʲ-th power. The formal depth over a seed relation is the least relation that contains the seeds and obeys the rules. `FormalDepth` states that it obeys them, that it transports along a ring homomorphism carrying seeds to seeds, and that an adjoined polynomial variable u splits an element x as u + (x − u).

## Definitions

| Member | Statement |
|---|---|
| `DepthRulesDef` | `depth_rules`: ring_ops(A) → num → (A → ((num → real) → real) → bool) → bool |
| `FormalDepthDef` | `formal_depth`: ring_ops(A) → num → (A → ((num → real) → real) → bool) → A → ((num → real) → real) → bool |

## Members

| Member | Statement |
|---|---|
| `FormalDepth` | Formal depth is closed under the depth rules and transports along ring maps preserving the seeds. Adjoining a polynomial variable u realizes the exact split x=u+(x−u). — card |
