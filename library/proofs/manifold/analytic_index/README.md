# analytic_index — the Fredholm index descended to compactly supported cotangent classes

The symbol class is represented by a `relative_triple` over `cotangent_manifold(M)` whose map between the two pulled-back projection bundles agrees with the homogeneous symbol outside a compact neighborhood of the zero section. Changing that extension changes the triple by a compactly supported straight-line homotopy.

The analytic index `analytic_index(M, a)` is the integer obtained from any zero-order elliptic realization of the class `a`. Existence of representatives and independence under every relative-triple relation are theorems, not properties built into an abstract index theory. Elliptic regularity directly compares all integer Sobolev orders without formal adjoints, `elliptic_operator_index(M, E, F, m, D)` packages the localization- and order-independent index of an elliptic operator, and order reduction relates an arbitrary-order operator to the zero-order construction via an explicit positive order `-1` operator and `fredholm.IndexComposition`.

## Members

| Member | Statement or role |
|---|---|
| `extensionDef` | Definition of `ps_symbol_extension` |
| `tripleDef` | Definition of `ps_symbol_triple` |
| `classDef` | Definition of `ps_symbol_class` |
| `OperatorIndexDef` | Definition of `ps_operator_index` |
| `EllipticOperatorIndexDef` | Definition of `elliptic_operator_index` |
| `AnalyticIndexDef` | Definition of `analytic_index` |
| `SymbolExtensionExists` | An elliptic symbol extends to a compactly supported relative triple — card |
| `SymbolExtensionIndependent` | The compact symbol class is independent of the extension — card |
| `SymbolClassRealization` | Every compact cotangent K class has a zero-order elliptic realization — card |
| `IndexSobolevIndependent` | The Fredholm index is independent of the Sobolev order — card |
| `IndexLocalizationIndependent` | The Fredholm index is independent of the localization record — card |
| `IndexSameSymbol` | Operators with equal principal symbols have equal index — card |
| `IndexClassIndependent` | Equal compact symbol classes have equal index — card |
| `AnalyticIndexOnOperators` | The analytic class index evaluates to the index of a zero-order realization — card |
| `AnalyticIndexHomomorphism` | The analytic index is a group homomorphism — card |
| `OrderReduction` | Order reduction identifies arbitrary-order elliptic indices with the class index — card |
