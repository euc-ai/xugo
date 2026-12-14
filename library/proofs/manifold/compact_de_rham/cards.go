package compact_de_rham

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/registry"
)

var Complex = complexThm{family.Add(registry.ProofEntry{
	Name: "Complex",
	Key:  "prop_cb17040a1e1ec5a0",
	Deps: []registry.EntryLike{
		ComplexDef,
		de_rham.Complex,
		differential_form.FormModule,
		differential_form.ExteriorDerivativeLinear,
		differential_form.ExteriorDerivativeSquareZero,
		differential_form.ExteriorDerivativeSupport,
		differential_form.SupportClosed,
		differential_form.SupportEmpty,
		compact.EmptyCompact,
		compact.CompactUnion,
		compact.ClosedSubsetCompact,
		cochain_complex.CochainComplex,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "cochain_complex(real_ring, compact_de_rham_complex(M))",
	},
		"Compactly supported k-forms form a submodule of manifold_form_module(M, k): the zero "+
			"family has empty (hence compact) support, and the support of a sum, negative, or scalar "+
			"multiple lies in a finite union of the input supports, which is compact by CompactUnion "+
			"and ClosedSubsetCompact. Exterior differentiation does not enlarge base support "+
			"(ExteriorDerivativeSupport), so its linearity and d² = 0 restrict from de_rham.Complex."),
})}

var CompactCocyclesCoboundaries = compactCocyclesCoboundariesThm{family.Add(registry.ProofEntry{
	Name: "CompactCocyclesCoboundaries",
	Key:  "prop_ed1ac0aed46d35b3",
	Reading: "Bridge between generic cochain complexes and compactly supported differential " +
		"forms: cocycles are closed compactly supported k-forms, degree-zero coboundaries are the " +
		"singleton zero family, and successor-degree coboundaries are exterior derivatives of " +
		"compactly supported k-forms. Together with Complex, all compact cohomology module, class " +
		"carrier, class operation, and class equality laws read directly from cochain_complex.",
	Deps: []registry.EntryLike{
		ComplexDef,
		cochain_complex.CocyclesDef,
		cochain_complex.CoboundariesDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀k:num.",
		Conclusion: "cocycles(compact_de_rham_complex(M), k) = " +
			"{ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"    manifold_form_on(M, k, ω) ∧ " +
			"    compact_in(M.topology, manifold_form_support(M, ω)) ∧ " +
			"    manifold_exterior_derivative(M, k, ω) = «zero family»} ∧ " +
			"coboundaries(compact_de_rham_complex(M), 0) = {«zero family»} ∧ " +
			"coboundaries(compact_de_rham_complex(M), k + 1) = " +
			"{ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"    ∃η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, η) ∧ " +
			"        compact_in(M.topology, manifold_form_support(M, η)) ∧ " +
			"        ω = manifold_exterior_derivative(M, k, η)}",
	},
		"Unfold ComplexDef, CocyclesDef, and CoboundariesDef: the degree-k terms of "+
			"compact_de_rham_complex(M) are the compactly supported k-forms, the zero is the zero "+
			"family, and the differential is the exterior derivative. Thus cocycles are closed "+
			"compactly supported k-forms, degree-zero coboundaries are {«zero family»}, and "+
			"degree-(k+1) coboundaries are exterior derivatives dη of compactly supported k-forms."),
})}

var ProductClass = productClassThm{family.Add(registry.ProofEntry{
	Name: "ProductClass",
	Key:  "prop_7a51dac51ee4aee2",
	Deps: []registry.EntryLike{
		ProductDef,
		ClassDef,
		Complex,
		CompactCocyclesCoboundaries,
		de_rham.Complex,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassOfMember,
		cochain_complex.CohomologyClassDifference,
		cochain_complex.DegreeZeroClassSingleton,
		differential_form.WedgeForm,
		differential_form.WedgeBilinear,
		differential_form.WedgeSupport,
		differential_form.ExteriorDerivativeLeibniz,
		differential_form.SupportClosed,
		compact.ClosedSubsetCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_form_on(M, q, β)",
			"compact_in(M.topology, manifold_form_support(M, α))",
			"manifold_exterior_derivative(M, p, α) = «zero family»",
			"manifold_exterior_derivative(M, q, β) = «zero family»",
		},
		Conclusion: "compact_de_rham_product(M, " +
			"    p, " +
			"    q, " +
			"    compact_de_rham_class(M, p, α), " +
			"    de_rham_class(M, q, β)) = " +
			"compact_de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α, β))",
	},
		"Any member of the compact class of α differs from α by a compact exact form "+
			"(CompactCocyclesCoboundaries, CohomologyClassDifference, DegreeZeroClassSingleton), "+
			"and any member of the de Rham class of β differs from β by an exact form "+
			"(DeRhamCocyclesCoboundaries). WedgeSupport and ClosedSubsetCompact keep every "+
			"primitive compactly supported, and ExteriorDerivativeLeibniz shows both perturbations "+
			"shift the wedge by a compact coboundary, so induced_map agrees with the class of α ∧ β."),
})}

var ProperPullback = properPullbackThm{family.Add(registry.ProofEntry{
	Name: "ProperPullback",
	Key:  "prop_75b251a114555183",
	Deps: []registry.EntryLike{
		PullbackDef,
		ModuleDef,
		Complex,
		k_compact_support.ProperDef,
		smooth_manifold.SmoothMapDef,
		differential_form.PullbackLinear,
		differential_form.PullbackExteriorDerivative,
		differential_form.PullbackCoordinate,
		differential_form.SupportClosed,
		compact.ClosedSubsetCompact,
		cochain_complex.CochainMapDef,
		cochain_complex.CohomologyMapHom,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)", "kc_proper_map(M.topology, N.topology, f)"},
		Conclusion: "cochain_map(real_ring, " +
			"    compact_de_rham_complex(N), " +
			"    compact_de_rham_complex(M), " +
			"    λq:num. manifold_form_pullback(M, N, q, f)) ∧ " +
			"(∀k:num. " +
			"    module_homomorphism(real_ring, " +
			"        compact_de_rham_module(N, k), " +
			"        compact_de_rham_module(M, k), " +
			"        compact_de_rham_pullback(M, N, k, f)))",
	},
		"Pullback is linear and commutes with d (PullbackLinear, PullbackExteriorDerivative), "+
			"and its support lies in the preimage of the target support, which is compact by "+
			"properness and ClosedSubsetCompact. Hence λq. manifold_form_pullback(M, N, q, f) is "+
			"a cochain map from compact_de_rham_complex(N) to compact_de_rham_complex(M), and "+
			"CohomologyMapHom gives the module homomorphism on compact cohomology in every degree."),
})}

var OpenExtension = openExtensionThm{family.Add(registry.ProofEntry{
	Name: "OpenExtension",
	Key:  "prop_4ea081d424b74aa1",
	Deps: []registry.EntryLike{
		ExtensionDef,
		ModuleDef,
		Complex,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.SmoothManifoldHausdorff,
		differential_form.ExtendZeroDef,
		differential_form.ExtendZeroForm,
		differential_form.ExtendZeroAdd,
		differential_form.ExtendZeroSupport,
		differential_form.ExtendZeroExteriorDerivative,
		compact.CompactInSubtopology,
		compact.CompactClosed,
		cochain_complex.CochainMapDef,
		cochain_complex.CohomologyMapHom,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "cochain_map(real_ring, " +
			"    compact_de_rham_complex(open_submanifold(M, U)), " +
			"    compact_de_rham_complex(M), " +
			"    λq:num. manifold_form_extend_zero(M, U)) ∧ " +
			"(∀k:num. " +
			"    module_homomorphism(real_ring, " +
			"        compact_de_rham_module(open_submanifold(M, U), k), " +
			"        compact_de_rham_module(M, k), " +
			"        compact_de_rham_extension(M, U, k)))",
	},
		"A compact support in the open submanifold is compact and hence closed in the ambient "+
			"Hausdorff manifold (CompactInSubtopology, CompactClosed). ExtendZeroForm, "+
			"ExtendZeroSupport, ExtendZeroAdd, and ExtendZeroExteriorDerivative make λq. "+
			"manifold_form_extend_zero(M, U) a cochain map into compact_de_rham_complex(M), and "+
			"CohomologyMapHom gives the module homomorphism on compact cohomology in every degree."),
})}

var IntegralClass = integralClassThm{family.Add(registry.ProofEntry{
	Name: "IntegralClass",
	Key:  "prop_6e702d03e999db97",
	Deps: []registry.EntryLike{
		IntegralDef,
		ClassDef,
		Complex,
		CompactCocyclesCoboundaries,
		form_integral.OrientedManifoldSmooth,
		form_integral.ManifoldStokes,
		form_integral.IntegralAdd,
		differential_form.ExteriorDerivativeForm,
		differential_form.FormAboveDimension,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassOfMember,
		cochain_complex.CohomologyClassDifference,
		cochain_complex.DegreeZeroClassSingleton,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
		},
		Conclusion: "compact_de_rham_integral(M, compact_de_rham_class(M, M.dim, ω)) = " +
			"manifold_form_integral(M, ω)",
	},
		"A top-degree form is automatically closed (FormAboveDimension), so ω is a cocycle of "+
			"compact_de_rham_complex(M). In degree zero its class is {ω} (DegreeZeroClassSingleton); in "+
			"positive dimension every member of the class differs from ω by dη for a compactly supported "+
			"(M.dim − 1)-form η (CompactCocyclesCoboundaries, CohomologyClassDifference), which "+
			"ManifoldStokes annihilates, so IntegralAdd gives the same integral on every representative."),
})}
