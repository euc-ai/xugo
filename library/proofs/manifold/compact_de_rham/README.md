# compact_de_rham — compact-support forms and cohomology

Compact support is imposed on whole normalized forms before taking cohomology.
Coboundaries have compactly supported primitives. Proper smooth maps pull back
classes via `cohomology_map`; open inclusions extend by zero via
`cohomology_map`. The product takes one compactly supported factor and one
ordinary de Rham factor. Integration uses an oriented manifold and only the top
degree `M.dim`.

`CompactCocyclesCoboundaries` identifies the cocycles of
`compact_de_rham_complex(M)` with closed compactly supported k-forms,
degree-zero coboundaries with `{«zero family»}`, and successor-degree
coboundaries with exterior derivatives of compactly supported k-forms. Together
with `Complex`, all compact cohomology module, class carrier, class operation,
and class equality laws read directly from
[cochain_complex](../../algebra/module/cochain_complex/README.md).

## Definitions

| Member | Constant |
|---|---|
| `ComplexDef` | `compact_de_rham_complex(M)` |
| `ModuleDef` | `compact_de_rham_module(M, k)` |
| `ClassDef` | `compact_de_rham_class(M, k, ω)` |
| `ProductDef` | `compact_de_rham_product(M, p, q, a, b)` |
| `PullbackDef` | `compact_de_rham_pullback(M, N, k, f, s)` |
| `ExtensionDef` | `compact_de_rham_extension(M, U, k, s)` |
| `IntegralDef` | `compact_de_rham_integral(M, s)` |

## Cards

| Member | Statement or role |
|---|---|
| `Complex` | Compactly supported forms and exterior differentiation form a cochain complex — card |
| `CompactCocyclesCoboundaries` | Cocycles are closed compactly supported forms, 0-coboundaries are `{«zero family»}`, and (k+1)-coboundaries are exterior derivatives of compactly supported k-forms — card |
| `ProductClass` | The mixed compact-ordinary product agrees with wedge on closed representatives — card |
| `ProperPullback` | Proper smooth pullback is a cochain map and induces a compact cohomology homomorphism in every degree — card |
| `OpenExtension` | Open extension by zero is a cochain map and induces a compact cohomology homomorphism in every degree — card |
| `IntegralClass` | Integration of compact top forms descends to compact cohomology — card |
