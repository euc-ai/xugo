// product_complex.go — direct product of two cochain complexes and the
// isomorphism of its cohomology with the product of their cohomologies.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductCochainComplexDef — `product_cochain_complex(P, Q)`: the direct
// product of two cochain complexes, whose degree-n module is
// `product_module(complex_module(P, n), complex_module(Q, n))` and whose
// differential acts componentwise as `(P.d(n), Q.d(n))`.
var ProductCochainComplexDef = productCochainComplexDefThm{family.Define(registry.DefEntry{
	Name:  "ProductCochainComplexDef",
	Key:   "prop_3b1d20b85eb48faf",
	Const: "product_cochain_complex",
	Type:  "complex_ops(A, B) → complex_ops(A, C) → complex_ops(A, prod(B, C))",
	Equations: []string{
		"∀P:complex_ops(A, B). ∀Q:complex_ops(A, C). " +
			"    product_cochain_complex(P, Q) = " +
			"    pack_complex(λz:prod(B, C). λw:prod(B, C). (P.add(fst(z), fst(w)), Q.add(snd(z), snd(w))), " +
			"        (P.zero, Q.zero), " +
			"        λz:prod(B, C). (P.neg(fst(z)), Q.neg(snd(z))), " +
			"        λr:A. λz:prod(B, C). (P.smul(r, fst(z)), Q.smul(r, snd(z))), " +
			"        λn:num. set_cross(P.terms(n), Q.terms(n)), " +
			"        λn:num. λz:prod(B, C). (P.d(n)(fst(z)), Q.d(n)(snd(z))))",
	},
	Reading: "The outermost head is pack_complex so every field projection " +
		"reduces directly. In degree n, complex_module(product_cochain_complex(P, Q), " +
		"n) is identical to product_module(complex_module(P, n), complex_module(Q, n)).",
})}

// ProductCochainComplex — the direct product of two cochain complexes over R
// is a cochain complex over R, and the coordinate projections are cochain maps.
var ProductCochainComplex = productCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "ProductCochainComplex",
	Key:  "prop_3c8b0de8a3fcb3b1",
	Reading: "Holds over any ring R without commutativity or finiteness assumptions. The projection " +
		"cochain maps λq. fst and λq. snd induce the natural isomorphism of ProductCochainCohomologyIso.",
	Deps: []registry.EntryLike{
		ProductCochainComplexDef,
		CochainComplex,
		CochainMapDef,
		chain_complex.ComplexModuleDef,
		module_record.ProductModuleDef,
		module_homomorphism.ProductModuleOn,
		module_homomorphism.ModuleHomomorphismDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀P:complex_ops(A, B). ∀Q:complex_ops(A, C).",
		Hypotheses: []string{
			"cochain_complex(R, P)",
			"cochain_complex(R, Q)",
		},
		Conclusion: "cochain_complex(R, product_cochain_complex(P, Q)) ∧ " +
			"cochain_map(R, product_cochain_complex(P, Q), P, λq:num. fst) ∧ " +
			"cochain_map(R, product_cochain_complex(P, Q), Q, λq:num. snd)",
	},
		"In each degree n, complex_module(product_cochain_complex(P, Q), n) equals "+
			"product_module(complex_module(P, n), complex_module(Q, n)), which is an R-module "+
			"(ProductModuleOn). The componentwise differential (P.d(n), Q.d(n)) is R-linear because "+
			"P.d(n) and Q.d(n) are, and squares to (P.zero, Q.zero) on set_cross(P.terms(n), Q.terms(n)). "+
			"Both fst and snd are degreewise R-module homomorphisms commuting with the differentials."),
})}

// ProductCochainCohomologyIso — for two cochain complexes P, Q over R and any
// degree k, the pair of maps induced by the coordinate projections is an
// R-module isomorphism from the cohomology of product_cochain_complex(P, Q)
// onto the product of their cohomology modules.
var ProductCochainCohomologyIso = productCochainCohomologyIsoThm{family.Add(registry.ProofEntry{
	Name: "ProductCochainCohomologyIso",
	Key:  "prop_43bae85307f28dc8",
	Reading: "Elements of the source are cosets of pairs; elements of " +
		"the target are pairs of cosets. The explicit projection pair " +
		"identifies them in every degree k, including k = 0, over any ring R.",
	Deps: []registry.EntryLike{
		ProductCochainComplex,
		ProductCochainComplexDef,
		InCohomology,
		CohomologyMapHom,
		CohomologyMapCoset,
		CohomologyClassDifference,
		CoboundariesSucc,
		module_homomorphism.ProductModuleOn,
		module_homomorphism.ModuleIsomorphismDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). ∀P:complex_ops(A, B). ∀Q:complex_ops(A, C). ∀k:num.",
		Hypotheses: []string{
			"cochain_complex(R, P)",
			"cochain_complex(R, Q)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(product_cochain_complex(P, Q), k), " +
			"    product_module(cohomology_module(P, k), cohomology_module(Q, k)), " +
			"    λs:set(prod(B, C)). " +
			"        (cohomology_map(P, (λq:num. fst), k, s), cohomology_map(Q, (λq:num. snd), k, s)))",
	},
		"By ProductCochainComplex the coordinate projections are cochain maps, so "+
			"CohomologyMapHom makes each component map R-linear and hence the paired map an R-module "+
			"homomorphism into the product module. A pair (u, v) is a k-cocycle of "+
			"product_cochain_complex(P, Q) iff u and v are k-cocycles of P and Q, and a k-coboundary "+
			"iff both components are (at k = 0 both coboundary sets are singletons; at k = m + 1 by "+
			"CoboundariesSucc). By InCohomology and CohomologyMapCoset the map sends [(u, v)] to "+
			"([u], [v]), giving surjectivity, and CohomologyClassDifference gives injectivity."),
})}
