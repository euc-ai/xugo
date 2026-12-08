# discrete_l2 — discrete L2 and weighted square-summable sequences

The discrete measure on arbitrary indices is defined by finite subsums, and its nonnegative integral is the weighted discrete mass (integral_convergence.DiscreteNonnegIntegral). Its complex integral agrees with the corresponding unordered sum, and strictly positive finite weights identify its L2 classes with the weighted square-summable functions of sequence_hilbert by an isometric linear bijection.

## Members

| Entry | Statement |
| --- | --- |
| `DiscreteComplexIntegral` | For nonnegative weights w on J, the complex integral of an integrable f against the discrete measure with weights w is the unordered sum of w(i)·f(i) over J — card |
| `SequenceL2Isometry` | For strictly positive weights w on J, taking a.e. classes is a linear bijection from the w-weighted square-summable functions on J onto the L² classes of the discrete measure with weights w, and it carries the weighted sequence inner product to the L² inner product — card |
