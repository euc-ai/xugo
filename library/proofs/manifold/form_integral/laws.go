// Compact top-form integration is linear and respects charts, atlases and open extension.

package form_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var IntegralSingleChart = integralSingleChartThm{family.Add(registry.ProofEntry{
	Name: "IntegralSingleChart",
	Key:  "prop_aaad9e646c9d60da",
	Deps: []registry.EntryLike{
		IntegralByPartition,
		IntegralPartitionExists,
		ChartIntegralChange,
		chartIntegralDef,
		differential_form.FormPartitionDecomposition,
		differential_form.WeightSupport,
		differential_form.ChartCoefficientCompact,
		vec_integral.IntegralSum,
		vec_integral.CcRapid,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
			"positive_manifold_chart(M, c)",
			"manifold_form_support(M, ω) ⊆ fst(c)",
		},
		Conclusion: "manifold_form_integral(M, ω) = manifold_chart_integral⟨M.dim⟩(c, ω)",
	},
		"Take a positive-chart partition of the support. Each weighted summand is supported in its "+
			"assigned chart and in c, so ChartIntegralChange moves every integral to c. Finite linearity "+
			"and the partition decomposition then give the integral of the original coefficient in c."),
})}

var IntegralZero = integralZeroThm{family.Add(registry.ProofEntry{
	Name: "IntegralZero",
	Key:  "prop_52917ca6ac9c8d20",
	Deps: []registry.EntryLike{
		IntegralValue,
		HasIntegralDef,
		integralPartitionDef,
		OrientedManifoldOn,
		differential_form.FormModule,
		differential_form.SupportEmpty,
		smooth_manifold.PartitionOfUnityDef,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A).",
		Conclusion: "manifold_form_integral(M, «zero family») = &0",
	},
		"The zero family is a top form with empty support. The empty partition "+
			"witnesses integral value zero, so IntegralValue gives the operator value."),
})}

var IntegralAdd = integralAddThm{family.Add(registry.ProofEntry{
	Name: "IntegralAdd",
	Key:  "prop_677b57a290621474",
	Deps: []registry.EntryLike{
		IntegralByPartition,
		IntegralPartitionExists,
		chartIntegralDef,
		differential_form.FormModule,
		differential_form.SupportDef,
		differential_form.SupportClosed,
		differential_form.WeightDef,
		differential_form.ChartCoefficientCompact,
		compact.CompactUnion,
		compact.ClosedSubsetCompact,
		vec_integral.IntegralAdd,
		vec_integral.CcRapid,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, M.dim, ω)",
			"manifold_form_on(M, M.dim, η)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
			"compact_in(M.topology, manifold_form_support(M, η))",
		},
		Conclusion: "manifold_form_integral(M, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        ω(c, y, P) + η(c, y, P)) = " +
			"manifold_form_integral(M, ω) + manifold_form_integral(M, η)",
	},
		"Use one finite positive-chart partition near the compact union of the "+
			"two supports. The pointwise sum is a form with support inside that "+
			"union. Each weighted coefficient is continuous and compactly supported, "+
			"so Euclidean IntegralAdd and finite distributivity give the asserted sum."),
})}

var IntegralScale = integralScaleThm{family.Add(registry.ProofEntry{
	Name: "IntegralScale",
	Key:  "prop_f12a558368a349c3",
	Deps: []registry.EntryLike{
		IntegralByPartition,
		IntegralPartitionExists,
		chartIntegralDef,
		differential_form.FormModule,
		differential_form.SupportDef,
		differential_form.SupportClosed,
		differential_form.WeightDef,
		differential_form.ChartCoefficientCompact,
		compact.ClosedSubsetCompact,
		vec_integral.IntegralScale,
		vec_integral.CcRapid,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
		},
		Conclusion: "manifold_form_integral(M, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). a * ω(c, y, P)) = " +
			"a * manifold_form_integral(M, ω)",
	},
		"The scaled form has support inside the original compact support, "+
			"including a = 0. Use a partition near that support and apply Euclidean "+
			"IntegralScale to each weighted coefficient before taking the finite sum."),
})}

var IntegralFiniteSum = integralFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "IntegralFiniteSum",
	Key:  "prop_4f18320a878c1790",
	Reading: "Orientation is a separate hypothesis even when " +
		"N = 0; the summand assumptions alone are then vacuous.",
	Deps: []registry.EntryLike{
		IntegralZero,
		IntegralAdd,
		differential_form.FormModule,
		differential_form.SupportDef,
		differential_form.SupportClosed,
		compact.CompactUnion,
		compact.ClosedSubsetCompact,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀N:num. " +
			"∀ω:(num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"∀i:num. " +
				"    i < N ⇒ " +
				"    manifold_form_on(M, M.dim, ω(i)) ∧ compact_in(M.topology, manifold_form_support(M, ω(i)))",
		},
		Conclusion: "manifold_form_integral(M, " +
			"    λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"        Σ_{i<N} ω(i, c, y, P)) = " +
			"Σ_{i<N} manifold_form_integral(M, ω(i))",
	},
		"Induct on the number of summands using IntegralZero and IntegralAdd. At each stage the sum "+
			"is a form whose closed support lies in the finite compact union of the summand supports."),
})}

var IntegralAtlasInvariant = integralAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "IntegralAtlasInvariant",
	Key:  "prop_82839b3c6b9af375",
	Deps: []registry.EntryLike{
		OrientedAtlasChange,
		IntegralSpec,
		IntegralValue,
		HasIntegralDef,
		integralPartitionDef,
		differential_form.FormOnDef,
		differential_form.SupportDef,
		differential_form.WeightDef,
		smooth_manifold.SmoothFunctionDef,
		smooth_manifold.PartitionOfUnityDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ℬ:set(prod(set(A), A → num → real)). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"oriented_manifold_on(mk_manifold(M.dim, M.topology, ℬ))",
			"∀c:prod(set(A), A → num → real). c ∈ ℬ ⇒ positive_manifold_chart(M, c)",
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
		},
		Conclusion: "manifold_form_integral(M, ω) = " +
			"manifold_form_integral(mk_manifold(M.dim, M.topology, ℬ), ω)",
	},
		"OrientedAtlasChange identifies both the smooth compatible charts and the "+
			"positive charts. Consequently the form carrier, support, scalar functions, "+
			"weights and permitted partitions coincide. A witness for either integral "+
			"relation is a witness for the other, so the selected integral values agree."),
})}

var IntegralRestriction = integralRestrictionThm{family.Add(registry.ProofEntry{
	Name: "IntegralRestriction",
	Key:  "prop_4588a63fac0a1983",
	Reading: "The right integral uses oriented_open_submanifold(M, U). Its smooth completion agrees " +
		"with open_submanifold(M, U) used by manifold_form_restrict, so the same normalized restricted " +
		"family is a form for both. A scalar weight supported inside U is already zero outside U as a " +
		"total function: support vanishing handles points in the ambient carrier, and scalar " +
		"normalization handles points outside it. The same weights can therefore serve both integrals.",
	Deps: []registry.EntryLike{
		OrientedOpenSubmanifold,
		IntegralByPartition,
		integralPartitionDef,
		differential_form.FormRestrict,
		differential_form.SupportRestrict,
		differential_form.RestrictDef,
		smooth_manifold.PartitionOfUnity,
		smooth_manifold.FunctionRestrict,
		compact.CompactInSubtopology,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
			"manifold_form_support(M, ω) ⊆ U",
		},
		Conclusion: "manifold_form_integral(M, ω) = " +
			"manifold_form_integral(oriented_open_submanifold(M, U), manifold_form_restrict(M, U, ω))",
	},
		"Choose a partition near the compact support subordinate to positive chart domains contained "+
			"in U. Its weights vanish outside U and give the same partition on the open submanifold. The "+
			"retained chart components and coordinate integral sums are identical, yielding the equality."),
})}

var IntegralExtension = integralExtensionThm{family.Add(registry.ProofEntry{
	Name: "IntegralExtension",
	Key:  "prop_9c8c0129994d758f",
	Reading: "Compactness in the open subspace gives ambient compactness. " +
		"Ambient Hausdorffness then makes the source support closed in the " +
		"whole manifold, exactly as required by the zero-extension cards.",
	Deps: []registry.EntryLike{
		OrientedOpenSubmanifold,
		IntegralRestriction,
		differential_form.ExtendZeroForm,
		differential_form.ExtendZeroRestrict,
		differential_form.ExtendZeroSupport,
		compact.CompactInSubtopology,
		compact.CompactClosed,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_form_on(oriented_open_submanifold(M, U), M.dim, ω)",
			"compact_in(subtopology(M.topology, U), manifold_form_support(oriented_open_submanifold(M, U), ω))",
		},
		Conclusion: "manifold_form_integral(M, manifold_form_extend_zero(M, U, ω)) = " +
			"manifold_form_integral(oriented_open_submanifold(M, U), ω)",
	},
		"Compact submanifold support is compact and closed in the ambient Hausdorff manifold. The common "+
			"smooth completion of the two open atlases lets the zero-extension cards apply. Restricting the "+
			"resulting ambient form recovers ω, and IntegralRestriction proves the integral equality."),
})}

var IntegralReverseOrientation = integralReverseOrientationThm{family.Add(registry.ProofEntry{
	Name: "IntegralReverseOrientation",
	Key:  "prop_e85ba09228844269",
	Reading: "The condition 0 < M.dim is essential. In dimension zero the empty determinant " +
		"is one and the reflected manifold gives the same canonical positive orientation.",
	Deps: []registry.EntryLike{
		ReflectedAtlas,
		reflectedManifoldDef,
		IntegralByPartition,
		IntegralPartitionExists,
		chartIntegralDef,
		differential_form.FormOnDef,
		differential_form.WeightDef,
		differential_form.ChartCoefficientCompact,
		vec_form.TopDegreeDeterminant,
		vec_form.PullbackDef,
		vec_integral.ChangeOfVariables,
		vec_integral.IntegralScale,
		vec_integral.CcRapid,
		determinant.DeterminantDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"0 < M.dim",
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
		},
		Conclusion: "manifold_form_integral(reflected_manifold(M), ω) = -manifold_form_integral(M, ω)",
	},
		"Reflect every chart in a partition while keeping its base weights. The "+
			"reflected manifold has the same smooth compatibility class, so these are still "+
			"the same form and weights. In positive dimension the reflection determinant is "+
			"minus one, while its absolute Jacobian is one; top-degree transformation and "+
			"Euclidean change of variables therefore negate every coordinate integral."),
})}
