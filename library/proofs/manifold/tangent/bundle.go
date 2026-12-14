// The induced charts identify the total space locally with an open
// base-coordinate set times R^n, with smooth Jacobian transitions.

package tangent

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var TangentChartImage = tangentChartImageThm{family.Add(registry.ProofEntry{
	Name: "TangentChartImage",
	Key:  "prop_6653b7fb68bfc66c",
	Deps: []registry.EntryLike{
		TangentChartDef,
		TangentFromChart,
		TangentChartReconstruct,
		functions.InverseOnIn,
		functions.InverseOnRight,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "image(snd(«lift»(M, c)), fst(«lift»(M, c))) = " +
			"{z:(num → real) | vec⟨2 * M.dim⟩(z) ∧ «base block»(M.dim, z) ∈ image(snd(c), fst(c))}",
	},
		"The forward inclusion reads the two blocks of an induced coordinate vector. Conversely recover "+
			"the base point with the chart inverse and propagate the padded fiber block by TangentFromChart. "+
			"The two block projections and concatenation then recover the given padded 2*M.dim-vector."),
})}

var TangentChartInverse = tangentChartInverseThm{family.Add(registry.ProofEntry{
	Name: "TangentChartInverse",
	Key:  "prop_32a3c569dc05b8c8",
	Deps: []registry.EntryLike{
		TangentChartImage,
		TangentFromChart,
		TangentChartReconstruct,
		functions.InverseOnUnique,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀z:(num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"z ∈ image(snd(«lift»(M, c)), fst(«lift»(M, c)))",
		},
		Conclusion: "inverse_on(fst(«lift»(M, c)), snd(«lift»(M, c)), z) = " +
			"(inverse_on(fst(c), snd(c), «base block»(M.dim, z)), " +
			"    tangent_from_chart(M, " +
			"        c, " +
			"        inverse_on(fst(c), snd(c), «base block»(M.dim, z)), " +
			"        «fiber block»(M.dim, z)))",
	},
		"The displayed pair belongs to the induced chart domain and maps back to z by "+
			"TangentFromChart and the base inverse identities. Equality of induced coordinates "+
			"determines the base by chart injectivity and the tangent family by TangentChartReconstruct. "+
			"Thus this pair is the unique inverse_on value on the coordinate image."),
})}

var TangentChartTransition = tangentChartTransitionThm{family.Add(registry.ProofEntry{
	Name: "TangentChartTransition",
	Key:  "prop_d9cd5f27f282085e",
	Reading: "The coordinate formula is asserted only on the overlap image of the " +
		"two induced charts. There the base block lies in the original chart overlap, so " +
		"both the chosen inverse and transition Jacobian have the required local meaning.",
	Deps: []registry.EntryLike{
		TangentChartInverse,
		TangentVectorDef,
		TangentChartDef,
		functions.InverseOnRight,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c d:prod(set(A), A → num → real). ∀z:(num → real).",
		Hypotheses: []string{
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
			"z ∈ image(snd(«lift»(M, c)), fst(«lift»(M, c)) ∩ fst(«lift»(M, d)))",
		},
		Conclusion: "«lift transition»(M, c, d, z) = " +
			"«join»(M.dim, " +
			"    «transition»(c, d, «base block»(M.dim, z)), " +
			"    matrix_act⟨M.dim⟩( " +
			"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«transition»(c, d), «base block»(M.dim, z)), " +
			"        «fiber block»(M.dim, z)))",
	},
		"Use TangentChartInverse to recover the base point and tangent vector from z. The first "+
			"output block is the original transition; the second is exactly its Jacobian acting on "+
			"the original fiber block by tangent compatibility. Both blocks retain zero tails."),
})}

var TangentManifold = tangentManifoldThm{family.Add(registry.ProofEntry{
	Name: "TangentManifold",
	Key:  "prop_e461a7f98f571dbc",
	Reading: "Hausdorffness separates different base points using the base topology and " +
		"separates vectors over one point inside a common induced chart. Second countability " +
		"comes from a countable covering subatlas of the base, not from countability of the " +
		"full compatible-chart set. The empty manifold and M.dim=0 are included.",
	Deps: []registry.EntryLike{
		TangentManifoldDef,
		TangentChartImage,
		TangentChartInverse,
		TangentChartTransition,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.CountableAtlas,
		euclidean_topology.EuclideanHausdorff,
		euclidean_topology.EuclideanSecondCountable,
		countability.SecondCountableSubtopology,
		countability.SecondCountableOpenCover,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothCompose,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_on(tangent_manifold(M)) ∧ " +
			"⋃tangent_manifold(M).topology = tangent_bundle(M)",
	},
		"The image and inverse formulas give bijective induced charts onto open base-image "+
			"cylinders. Their transition (y,u)↦(tau(y),D tau(y)u) and its inverse are smooth by "+
			"smooth partial derivatives, products and finite sums; these compatible chart "+
			"homeomorphisms make the declared open-set family a topology with exactly the tangent "+
			"carrier. Separate points by their bases or by one fiber chart, and use the lifted "+
			"countable base subatlas together with SecondCountableOpenCover for second countability."),
})}

var TangentProjection = tangentProjectionThm{family.Add(registry.ProofEntry{
	Name: "TangentProjection",
	Key:  "prop_936ea8426ea033f",
	Deps: []registry.EntryLike{
		TangentManifold,
		TangentChartInverse,
		smooth_manifold.CompatibleTransition,
		vec_smooth.LinearSmoothMap,
		vec_smooth.SmoothMapCompose,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_map(tangent_manifold(M), M, fst)",
	},
		"In an aligned base chart the projection is the padded first-block linear map. "+
			"For another target chart it composes that projection with the base transition "+
			"on its overlap. These local formulas give continuity and all smooth chart tests."),
})}

var TangentZeroSection = tangentZeroSectionThm{family.Add(registry.ProofEntry{
	Name: "TangentZeroSection",
	Key:  "prop_2dcf3bd61b5e30aa",
	Deps: []registry.EntryLike{
		ZeroSectionDef,
		TangentModule,
		TangentManifold,
		smooth_manifold.CompatibleTransition,
		vec_smooth.SmoothConst,
		vec_smooth.SmoothMapCompose,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_map(M, tangent_manifold(M), tangent_zero_section)",
	},
		"The zero vector belongs to every fiber over a carrier point. In each "+
			"induced chart the zero section has coordinate expression y↦(tau(y),0), "+
			"with tau the relevant base transition; hence it is continuous and smooth. "+
			"Its first component is the original base point, even in dimension zero."),
})}
