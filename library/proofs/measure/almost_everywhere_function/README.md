# almost_everywhere_function — measurable functions modulo almost everywhere equality

Complex measurable functions that vanish off the carrier form a function module. Quotienting by its almost everywhere zero submodule gives one ambient space of function classes. Smaller sigma algebras enter through the inclusion map on classes, an injective module homomorphism from the classes of a sub-sigma algebra G into those of S: two G-measurable functions equal almost everywhere for S are equal almost everywhere for G.

## Members

| Entry | Statement |
| --- | --- |
| `MeasurableFunctionsDef` | measurable_functions |
| `MeasurableFunctionModuleDef` | measurable_function_module |
| `NullFunctionsDef` | null_functions |
| `AEModuleDef` | ae_module |
| `AEClassDef` | ae_class |
| `RealAEClassDef` | real_ae_class |
| `AEInclusionDef` | ae_inclusion |
| `ComplexFunctionModuleRecord` | The ambient complex function module has pointwise operations and functions vanishing outside Ω as its carrier. |
| `MeasurableFunctionModuleRecord` | The measurable restriction keeps the pointwise operations and has measurable_functions(Ω, S) as its carrier. |
| `MeasurableFunctionModule` | submodule(complex_ring, function_module(regular_module(complex_ring), Ω), measurable_functions(Ω, S)) ∧ module_on(complex_ring, measurable_function_module(Ω, S)) |
| `NullFunctionsSubgroup` | under a measure the null functions form a subgroup of the additive group of the measurable functions |
| `NormalizeOnMeasurable` | extending a complex-measurable function by zero off Ω gives a member of measurable_functions(Ω, S) |
| `NullFunctionSubmodule` | submodule(complex_ring, measurable_function_module(Ω, S), null_functions(Ω, S, μ)) ∧ module_on(complex_ring, ae_module(Ω, S, μ)) |
| `ClassEqIffAE` | ae_class(Ω, S, μ, f) ∈ ae_module(Ω, S, μ).carrier ∧ (ae_class(Ω, S, μ, f) = ae_class(Ω, S, μ, g) ⇔ measure_ae_eq(Ω, S, μ, f, g)) |
| `AEClassRepresentative` | ∃f:(A → complex). f ∈ measurable_functions(Ω, S) ∧ Q = ae_class(Ω, S, μ, f) |
| `SubSigmaClassEmbedding` | module_homomorphism(complex_ring, ae_module(Ω, G, μ), ae_module(Ω, S, μ), ae_inclusion(Ω, S, μ)) ∧ injective_on(ae_module(Ω, G, μ).carrier, ae_inclusion(Ω, S, μ)) |
| `MeasurableNormalizeOn` | extending a measurable function by zero off Ω leaves it unchanged |
| `AEClassCoset` | the class of a measurable function is its coset of the null functions in the measurable function module |
| `AEClassOwn` | a measurable function belongs to its own class |
| `AEClassMember` | every member of the class of a measurable function is measurable and agrees with it almost everywhere |
| `MeasurableFunctionsSub` | the difference of two measurable functions vanishing off Ω is one too |
| `MeasurableFunctionsSubSigma` | a function measurable for a sub-sigma algebra is measurable for the larger one |
| `NullFunctionsSubSigma` | a null function for a sub-sigma algebra is a null function for the larger one |
| `AEEqualSubSigma` | two functions measurable for a sub-sigma algebra that agree almost everywhere for the larger one agree almost everywhere for the smaller one |
| `AEInclusionClass` | the inclusion of classes sends the class of a function measurable for a sub-sigma algebra to its class for the larger one |
