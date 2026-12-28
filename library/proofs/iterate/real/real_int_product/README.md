# real_int_product — integer products read in the reals

The chapter carries a finite product of integers into the reals: the embedding of the integers in the reals keeps multiplication and 1, so it passes through the fold of `int_product` and gives the fold of `real_product` at the images of the factors (`IntProductBridge`). It stands beside both product chapters, so that `real_product` imports neither the integers nor their embedding in the reals.

## The bridge ([int_product_bridge.go](int_product_bridge.go))

| Member | Statement |
|---|---|
| `IntProductBridge` | The real image of a finite integer product is the product of the real images. |
