# modular_base — the modular base field of ℂ, its windows, and the powers of site tensors over it

The modular base is the field of rational numbers inside ℂ, `modular_base`. The chapter holds the layer on which `vector/tensor/tensor_rational_modular` compares rational and modular tensor formats: the definitions of the base, of the powers of a site tensor, of the windows and errors of a height and of the modular terms, maps, approximations, spectral points and lengths; that the base is a field of characteristic zero whose algebraic integers are rational integers; the windows of a height with their dyadic bounds and common denominators; the rationality of a modular term and the clearing of a matrix and its inverse to integers; the indices and powers of a site tensor; and the integers of ℂ with their sums, products and bounds. It reads the site tensors of `vector/tensor/site_tensor`, the modular indices of `vector/tensor/tensor_local_price`, the rational image of a field and the ring of integers and embeddings of a number field.

## Definitions

| Member | Statement |
|---|---|
| `ModularBaseDef` | `modular_base`: field_ops(complex) |
| `ModularPowerDef` | `modular_power`: site_tensor(complex, B) → num → site_tensor(complex, B) |
| `ModularDigitDef` | `modular_digit`: (num → num) → num → num → num |
| `ModularWindowDef` | `modular_window`: field_ops(complex) → num → complex → bool |
| `ModularErrorDef` | `modular_error`: field_ops(complex) → num → complex → bool |
| `ModularTermDef` | `modular_term`: set(B) → site_tensor(complex, B) → (B → (num → num) → (num → num) → complex) → (B → num → num) → complex |
| `ModularMapsDef` | `modular_maps`: field_ops(complex) → set(B) → num → (B → (num → num) → (num → num) → complex) → bool |
| `ModularApproxDef` | `modular_approx`: field_ops(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → num → num → num → real → ((B → (num → num) → (num → num) → complex) → bool) → bool |
| `ModularRationalDef` | `modular_rational`: set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool |
| `ModularPointDef` | `modular_point`: set(B) → (site_tensor(complex, B) → real) → bool |
| `ModularLengthDef` | `modular_length`: (site_tensor(complex, B) → real) → B → B → real |

## Members

### The modular base and its windows

| Member | Statement |
|---|---|
| `ModularBaseRing` | [Proof](modular_base.go) The scalar ring of the modular base is the ring of ℂ restricted to the rational numbers. |
| `ModularBaseField` | The modular base is a field of characteristic zero whose ring and field share one carrier, whose integers are those of ℂ and whose inverse is that of ℂ. |
| `ModularBaseEmbedding` | The carrier of the modular base is the rational image of ℂ, and the inclusion into ℂ, padded by zero off the carrier, is an embedding of the modular base. |
| `ModularBaseRational` | The modular base is its own field of rational numbers. |
| `ModularBaseIntegers` | The algebraic integers of the modular base are rational integers. |
| `ModularBaseNaturals` | Every natural number lies in the modular base. |
| `ModularPowerOn` | The powers of a site tensor over the modular base are site tensors over it. |
| `ModularPowerSucc` | The (n + 1)-st power of a site tensor is the tensor times its n-th power. |
| `WindowBound` | [Proof](modular_window.go) A scalar in a window of height h lies in the modular base and has absolute value at most 2ʰ. |
| `WindowDyadic` | A scalar in a window of height h becomes a rational integer when multiplied by 2ʰ. |
| `ScaledWindow` | Multiplied by 2ʰ, a scalar in a window of height h is a rational integer of absolute value at most 2ʰ · 2ʰ. |
| `ErrorDigit` | A scalar of the modular base within the error of height h is within 1/2ʰ of 2ʰ · t for a rational integer t, its high digit. |
| `CommonDenominator` | A finite set of scalars of the modular base has a common denominator: a positive natural number d with d · x a rational integer for each x of the set. |
| `ModularTermRational` | [Proof](rational_scalars.go) A modular term of a site tensor over the modular base, under local maps whose values lie in a window, is a scalar of the modular base. |
| `ScaledModularTerm` | Cleared by a denominator of its coefficients and by 2ʰ at every site, a modular term under local maps with values in windows of height h is an integer of ℂ whose absolute value is at most the number of indices times the coefficients' bound times 2ʰ · 2ʰ for each site. |
| `MatrixCommonDenominator` | A finite matrix of scalars of the modular base has a common denominator: a positive natural number d and an integer matrix B with d · F(i, j) = B(i, j) at every entry. |
| `ClearedMatrixInverse` | A matrix M with an inverse N, both with entries in the modular base, clears to integers: for a positive natural number d the matrix d · M is an integer matrix B₀, and an integer matrix B₁ inverts B₀ up to a positive natural number q. |

### Indices and powers of site tensors

| Member | Statement |
|---|---|
| `ProductLabelCoefficient` | [Proof](site_labels.go) A word labelled by the product of two site tensors splits, site by site, into its even coordinates, labelled by the first factor, and its odd coordinates, labelled by the second; its coefficient in the product is the product of their coefficients. |
| `PowerWordEncoding` | [Proof](modular_powers.go) n indices of a site tensor X, one for each factor of its n-th power, encode site by site an index of the power whose coefficient is the product of their coefficients. |
| `PowerIndexSplit` | An index of the (n + 1)-st power of Y splits into its even coordinates, an index of Y, and its odd coordinates, an index of the n-th power, and its coefficient is the product of theirs. |
| `PowerIndexCount` | The n-th power of a site tensor over the modular base has finitely many indices, at most Nⁿ of them for N the number of indices of the tensor. |
| `ScaledPowerCoefficients` | A scalar d that clears the coefficients of Y to integers of ℂ of absolute value at most h clears those of its n-th power: dⁿ times each is an integer of ℂ of absolute value at most hⁿ. |
| `PoweredInverse` | Matrices F and G inverse to each other up to a scalar q on the letters E are, read on the words over a finite set of k positions, inverse to each other up to qᵏ. |

### Integers in ℂ

| Member | Statement |
|---|---|
| `ComplexIntegerMap` | [Proof](complex_integers.go) The integer map of ℂ sends each integer z to the complex number z. |
| `ComplexNaturalPower` | In ℂ the n-th power of a natural number a is the natural number aⁿ. |
| `ComplexIntegerImage` | The integers of ℂ are the complex numbers k for an integer k. |
| `IntegerImageFolds` | Finite sums and finite products of integers of ℂ are integers of ℂ. |
| `IntegerProductBound` | A product of two integers of ℂ bounded by u and v in absolute value is an integer of ℂ bounded by u · v. |
| `ProductAbsBound` | A finite product of k complex numbers, each at most h in absolute value, is at most hᵏ in absolute value. |
| `IntegerFoldBounds` | For k integers of ℂ, each at most h in absolute value, their sum is an integer of ℂ at most k · h and their product one at most hᵏ in absolute value. |
| `ConstantFactorProduct` | A constant factor d comes out of a finite product of k complex numbers as dᵏ. |
