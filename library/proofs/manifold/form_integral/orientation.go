// Positive charts orient overlaps, open submanifolds and reflected atlases.

package form_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var AtlasMemberPositive = atlasMemberPositiveThm{family.Add(registry.ProofEntry{
	Name: "AtlasMemberPositive",
	Key:  "prop_9eec975867ffcd33",
	Deps: []registry.EntryLike{
		OrientedManifoldOn,
		PositiveChartDef,
		smooth_manifold.AtlasMemberCompatible,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"c ∈ M.atlas"},
		Conclusion: "positive_manifold_chart(M, c)",
	},
		"The original atlas member is smoothly compatible. The ordered positivity "+
			"condition of OrientedManifoldOn supplies its transitions to every original chart."),
})}

var PositiveTransition = positiveTransitionThm{family.Add(registry.ProofEntry{
	Name: "PositiveTransition",
	Key:  "prop_ca84812c0ec25c51",
	Reading: "The original atlas cover supplies a third chart near every overlap point. Smooth " +
		"compatibility and the positive-chart predicate alone do not supply this covering hypothesis.",
	Deps: []registry.EntryLike{
		PositiveChartDef,
		OrientedManifoldOn,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.AtlasDef,
		vec_smooth.JacobianDeterminantChain,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). ∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"positive_manifold_chart(M, c)",
			"positive_manifold_chart(M, d)",
		},
		Conclusion: "vec_diffeomorphic_map⟨M.dim⟩(«overlap»(c, d), " +
			"    «overlap»(d, c), " +
			"    «transition»(c, d)) ∧ " +
			"(∀y:(num → real). " +
			"    y ∈ «overlap»(c, d) ⇒ &0 < vec_jacobian_determinant⟨M.dim⟩(«transition»(c, d), y))",
	},
		"Smooth compatibility gives the overlap diffeomorphism. At each overlap point choose an "+
			"original chart containing its base point; its two positive transitions express the desired "+
			"transition determinant as a quotient of positive determinants. The coordinate identities hold "+
			"on an open neighbourhood, so locality and the chain rule justify that determinant equation."),
})}

var PositiveChartRestrict = positiveChartRestrictThm{family.Add(registry.ProofEntry{
	Name: "PositiveChartRestrict",
	Key:  "prop_4269a2869659b50a",
	Deps: []registry.EntryLike{
		PositiveChartDef,
		smooth_manifold.ChartRestrict,
		smooth_manifold.CompatibleChartDef,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{
			"positive_manifold_chart(M, c)",
			"U ∈ M.topology",
			"U ⊆ fst(c)",
		},
		Conclusion: "positive_manifold_chart(M, (U, snd(c)))",
	},
		"The restricted chart remains compatible, and its transitions agree with the original "+
			"transitions on open restricted overlap images. Local derivative agreement preserves positivity."),
})}

var PositiveAtlas = positiveAtlasThm{family.Add(registry.ProofEntry{
	Name: "PositiveAtlas",
	Key:  "prop_84bc72c2f48a9b40",
	Deps: []registry.EntryLike{
		OrientedManifoldOn,
		PositiveChartDef,
		AtlasMemberPositive,
		PositiveTransition,
		smooth_manifold.CompatibleAtlas,
		smooth_manifold.CompatibleAtlasInvariant,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A).",
		Conclusion: "oriented_manifold_on(mk_manifold(M.dim, M.topology, «positive atlas»(M))) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    compatible_chart(mk_manifold(M.dim, M.topology, «positive atlas»(M)), c) ⇔ " +
			"    compatible_chart(M, c)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    positive_manifold_chart(mk_manifold(M.dim, M.topology, «positive atlas»(M)), c) ⇔ " +
			"    positive_manifold_chart(M, c))",
	},
		"Original charts are positive and cover the space. PositiveTransition makes all "+
			"positive charts an oriented atlas, and retaining the original cover keeps exactly "+
			"the same smooth compatibility class. Testing positivity against the original members "+
			"gives one direction of the final equivalence; PositiveTransition gives the other."),
})}

var OrientedAtlasChange = orientedAtlasChangeThm{family.Add(registry.ProofEntry{
	Name: "OrientedAtlasChange",
	Key:  "prop_c3fcf012011d1cd2",
	Reading: "The second atlas must cover the same manifold; an arbitrary " +
		"positive subfamily can lose information outside its domains.",
	Deps: []registry.EntryLike{
		PositiveChartDef,
		OrientedManifoldOn,
		PositiveTransition,
		smooth_manifold.AtlasSubcover,
		smooth_manifold.CompatibleAtlasInvariant,
		vec_smooth.JacobianDeterminantChain,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). ∀ℬ:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{
			"oriented_manifold_on(mk_manifold(M.dim, M.topology, ℬ))",
			"∀c:prod(set(A), A → num → real). c ∈ ℬ ⇒ positive_manifold_chart(M, c)",
		},
		Conclusion: "(∀c:prod(set(A), A → num → real). " +
			"    compatible_chart(M, c) ⇔ compatible_chart(mk_manifold(M.dim, M.topology, ℬ), c)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    positive_manifold_chart(M, c) ⇔ " +
			"    positive_manifold_chart(mk_manifold(M.dim, M.topology, ℬ), c))",
	},
		"The second atlas is a covering family of positive compatible charts. Local "+
			"transition composition through one of its charts preserves the full smooth "+
			"compatibility class. The same local determinant identities transfer positivity "+
			"in both directions, since both original atlases cover the whole carrier."),
})}

var OrientedOpenSubmanifold = orientedOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "OrientedOpenSubmanifold",
	Key:  "prop_881551751997dcd5",
	Reading: "The positive submanifold atlas and the atlas of all compatible submanifold " +
		"charts have the same smooth compatibility predicate. This identifies their normalized " +
		"form carriers, supports and coordinate operations without equating the atlas sets.",
	Deps: []registry.EntryLike{
		OrientedOpenSubmanifoldDef,
		PositiveChartRestrict,
		PositiveTransition,
		OrientedAtlasChange,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "oriented_manifold_on(oriented_open_submanifold(M, U)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    compatible_chart(oriented_open_submanifold(M, U), c) ⇔ " +
			"    compatible_chart(open_submanifold(M, U), c)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    positive_manifold_chart(oriented_open_submanifold(M, U), c) ⇔ " +
			"    positive_manifold_chart(M, c) ∧ fst(c) ⊆ U)",
	},
		"Restrict positive original charts to U; these cover U and lie in the defined atlas. "+
			"Their positive transitions orient the open submanifold, and their smooth completion is "+
			"the usual open-submanifold atlas. Restriction and local transition composition identify "+
			"positive charts with exactly the ambient positive charts whose domains lie in U."),
})}

var OrientedEuclidean = orientedEuclideanThm{family.Add(registry.ProofEntry{
	Name: "OrientedEuclidean",
	Key:  "prop_f409f63775ec71ea",
	Deps: []registry.EntryLike{
		OrientedManifoldOn,
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.EuclideanOpenManifoldDef,
		smooth_manifold.EuclideanAtlasDef,
		vec_smooth.PartialDerivativeLocal,
		determinant.DeterminantIdentity,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "oriented_manifold_on(euclidean_open_manifold(n, U))",
	},
		"The identity chart gives the underlying Euclidean open manifold. Its "+
			"self-transition is locally the identity, whose Jacobian determinant "+
			"is one, including the empty determinant in dimension zero."),
})}

var OrientedZeroDimension = orientedZeroDimensionThm{family.Add(registry.ProofEntry{
	Name: "OrientedZeroDimension",
	Key:  "prop_668d1e45fe28af7c",
	Reading: "This atlas convention gives the canonical positive sign to every " +
		"zero-dimensional point. It does not encode independently signed points.",
	Deps: []registry.EntryLike{
		OrientedManifoldOn,
		PositiveChartDef,
		determinant.DeterminantDef,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"M.dim = 0"},
		Conclusion: "oriented_manifold_on(M) ∧ " +
			"(∀c:prod(set(A), A → num → real). compatible_chart(M, c) ⇒ positive_manifold_chart(M, c))",
	},
		"Every zero-dimensional Jacobian has determinant one, so every smooth transition has positive "+
			"determinant. Both orientation predicates therefore reduce to their underlying smooth conditions."),
})}

var ReflectedAtlas = reflectedAtlasThm{family.Add(registry.ProofEntry{
	Name: "ReflectedAtlas",
	Key:  "prop_a7d9635d60997f93",
	Reading: "In positive dimension the reflection determinant is minus one; " +
		"in dimension zero it is one. The reflected manifold is oriented in both " +
		"cases, while integral sign reversal is asserted only in positive dimension.",
	Deps: []registry.EntryLike{
		reflectedManifoldDef,
		OrientedManifoldOn,
		PositiveChartDef,
		PositiveTransition,
		smooth_manifold.CompatibleChartDef,
		vec_smooth.LinearSmoothMap,
		vec_smooth.JacobianDeterminantChain,
		determinant.DeterminantDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A).",
		Conclusion: "oriented_manifold_on(reflected_manifold(M)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    compatible_chart(M, c) ⇔ compatible_chart(reflected_manifold(M), c)) ∧ " +
			"(∀c:prod(set(A), A → num → real). " +
			"    positive_manifold_chart(M, c) ⇒ " +
			"    positive_manifold_chart(reflected_manifold(M), «reflected chart»(c)))",
	},
		"The coordinate reflection is a smooth linear involution. Conjugating each "+
			"transition by it preserves positive determinant because its two determinant factors "+
			"cancel, and it preserves the underlying smooth compatibility class. Reflecting any "+
			"positive chart gives the corresponding positive chart of the reflected manifold."),
})}
