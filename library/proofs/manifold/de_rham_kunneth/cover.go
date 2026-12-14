// The comparison respects the connecting map, holds on chart-contractible opens,
// and glues over two-open covers of a smooth manifold.

package de_rham_kunneth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_sheaf"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var ExternalProductConnecting = externalProductConnectingThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductConnecting",
	Key:  "prop_e0e6a3d9459d0a4c",
	Reading: "Both cover sequences are assumed short exact. The intersection uses the " +
		"open submanifold restricted from the ambient product, matching the connecting map. " +
		"The fixed second-factor class is on the right, so this formula has no degree sign.",
	Deps: []registry.EntryLike{
		de_rham_cover.ConnectingNaturality,
		ConnectingWedgeClassRight,
		de_rham_product.ExternalProductDef,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		differential_form.PullbackCompose,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.SmoothMapRestrict,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀q p:num. " +
			"∀U V:set(A). " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀t:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ∪ V = ⋃M.topology",
			"«cover exact»",
			"«product cover exact»",
			"s ∈ «open cohomology»(U ∩ V, q).carrier",
			"t ∈ de_rham_cohomology_module(N, p).carrier",
		},
		Conclusion: "de_rham_connecting(product_manifold(M, N), " +
			"    set_cross(U, ⋃N.topology), " +
			"    set_cross(V, ⋃N.topology))(q + p, " +
			"    de_rham_wedge(«product intersection», " +
			"        q, " +
			"        p, " +
			"        de_rham_pullback(«product intersection», open_submanifold(M, U ∩ V), q, fst)(s), " +
			"        de_rham_pullback(«product intersection», N, p, snd)(t))) = " +
			"de_rham_external_product(M, N, q + 1, p, de_rham_connecting(M, U, V)(q, s), t)",
	},
		"Apply ConnectingNaturality to the first projection and the base cover. Multiply by the "+
			"global pullback of t along the second projection, using ConnectingWedgeClassRight; "+
			"pullback composition identifies its restriction with the displayed second-factor "+
			"pullback. Associativity of degree addition identifies the target degrees."),
})}

var ConvexOpenKunneth = convexOpenKunnethThm{family.Add(registry.ProofEntry{
	Name: "ConvexOpenKunneth",
	Key:  "prop_3ef8e66efaf51054",
	Reading: "U and the second manifold may be empty. For a nonempty open U " +
		"smoothly contractible inside one compatible chart, H^0(U) is spanned by " +
		"the unit and positive degrees vanish; reparametrizing time by a smooth " +
		"step extends the chart contraction to a global cylinder homotopy on U × N.",
	Deps: []registry.EntryLike{
		HomogeneousBasisDef,
		KunnethMapHom,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.HomotopyInvariance,
		de_rham.EmptyCohomology,
		de_rham_sheaf.ChartPoincareLemma,
		de_rham_sheaf.DeRhamSheafDef,
		de_rham_product.ExternalProductUnit,
		differential_form.PullbackIdentity,
		differential_form.PullbackCompose,
		differential_form.PullbackCoordinate,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.ChartOpenImage,
		smooth_manifold.ChartInjective,
		smooth_manifold.ProductManifold,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.SmoothMapConstant,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.EuclideanOpenManifold,
		vec_smooth.SmoothlyContractibleDef,
		vec_smooth.SmoothStep,
		vec_smooth.SmoothMapCompose,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCongruence,
		linear_independence.IndependentUniqueCoefficients,
		linear_independence.SpanCombinations,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀U:set(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"compatible_chart(M, c)",
			"U ⊆ fst(c)",
			"vec_smoothly_contractible⟨M.dim⟩(image(snd(c), U))",
			"de_rham_homogeneous_basis(N, E)",
		},
		Conclusion: "«open comparison»(U, k)",
	},
		"If U is empty, both source and target are zero modules by EmptyCohomology. Otherwise "+
			"ChartPoincareLemma kills positive-degree cohomology of open_submanifold(M, U) and "+
			"identifies H^0(U) with real multiples of the unit, so the only nonzero summands of "+
			"de_rham_kunneth_module(open_submanifold(M, U), k, E) are the degree-k basis elements "+
			"of N. Composing the chart contraction from SmoothlyContractibleDef with SmoothStep on "+
			"ℝ gives a smooth contraction of open_submanifold(M, U) defined for all real time, and "+
			"pairing it with the identity on N shows by HomotopyInvariance that second-projection "+
			"pullback H^k(N) → H^k(U × N) is an isomorphism. ExternalProductUnit identifies the "+
			"Künneth map with the degree-k basis expansion followed by that projection isomorphism."),
})}

var EuclideanUnionKunneth = euclideanUnionKunnethThm{family.Add(registry.ProofEntry{
	Name: "EuclideanUnionKunneth",
	Key:  "prop_a9eb701a588e06dd",
	Reading: "All three local comparisons are required in every degree. The fixed " +
		"finite label set permits shifted exact rows; when a shift first reaches zero, the " +
		"injective start is used instead of a fictitious negative-degree cohomology group.",
	Deps: []registry.EntryLike{
		KunnethMapHom,
		KunnethNaturality,
		ExternalProductConnecting,
		de_rham_cover.MayerVietoris,
		de_rham_cover.EuclideanProductMayerVietoris,
		de_rham_cover.MayerVietorisMaps,
		de_rham_cover.MayerVietorisExact,
		de_rham_cover.MayerVietorisStart,
		function_module.IndexedProductExact,
		function_module.IndexedMapIsomorphism,
		module_homomorphism.FiveLemma,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.NestedOpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.LocallyFiniteSmoothPartition,
		smooth_manifold.FunctionConstant,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀U V:set(A). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"de_rham_homogeneous_basis(N, E)",
			"∀j:num. «open comparison»(U, j)",
			"∀j:num. «open comparison»(V, j)",
			"∀j:num. «open comparison»(U ∩ V, j)",
		},
		Conclusion: "«open comparison»(U ∪ V, k)",
	},
		"Obtain a subordinate two-open partition on open_submanifold(M, U ∪ V) from "+
			"LocallyFiniteSmoothPartition (or constant 1 and 0 when U = V) and apply MayerVietoris on the "+
			"base and EuclideanProductMayerVietoris on the product. Take the finite product over E of the "+
			"degree-shifted base Mayer–Vietoris rows, extending every row by zero in negative degrees; "+
			"IndexedProductExact gives exactness. NestedOpenSubmanifold identifies the base open "+
			"submanifolds, smooth identity maps identify the restricted product opens with the factor "+
			"products, and KunnethNaturality with ExternalProductConnecting gives the commuting ladder. "+
			"Apply FiveLemma in positive degree, and its zero-padded injective start in degree zero."),
})}
