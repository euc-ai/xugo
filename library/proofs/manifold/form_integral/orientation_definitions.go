// An oriented atlas selects positive compatible charts for integration.

package form_integral

import (
	_ "github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var OrientedManifoldOn = orientedManifoldOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "OrientedManifoldOn",
	Key:     "prop_b803742e8c83fd59",
	Const:   "oriented_manifold_on",
	Subject: "M",
	Type:    "manifold_ops(A) → bool",
	Reading: "Orientation is carried by an atlas whose ordered transition determinants are " +
		"positive on open overlaps. The definition includes the underlying Hausdorff, second countable " +
		"smooth manifold. In dimension zero every transition determinant is the empty determinant one.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    oriented_manifold_on(M) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀c d:prod(set(A), A → num → real). " +
			"        c ∈ M.atlas ∧ d ∈ M.atlas ⇒ " +
			"        (∀y:(num → real). " +
			"            y ∈ «overlap»(c, d) ⇒ &0 < vec_jacobian_determinant⟨M.dim⟩(«transition»(c, d), y)))",
	},
})}

var OrientedManifoldSmooth = orientedManifoldSmoothThm{family.Add(registry.ProofEntry{
	Name:  "OrientedManifoldSmooth",
	Key:   "prop_85c72457d0321e2e",
	Build: OrientedManifoldOn.Axiom("smooth_manifold_on(M)"),
})}

var PositiveChartDef = positiveChartDefThm{family.Define(registry.DefEntry{
	Name:  "PositiveChartDef",
	Key:   "prop_e4d10470e48fdc5c",
	Const: "positive_manifold_chart",
	Type:  "manifold_ops(A) → prod(set(A), A → num → real) → bool",
	Reading: "A positive chart is a smoothly compatible chart with positive " +
		"transition determinant to every original atlas chart wherever they overlap. " +
		"Empty-domain charts satisfy the sign condition vacuously. Forms remain " +
		"indexed by all smoothly compatible charts, including negatively oriented ones.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). " +
			"    positive_manifold_chart(M, c) ⇔ " +
			"    compatible_chart(M, c) ∧ " +
			"    (∀d:prod(set(A), A → num → real). " +
			"        d ∈ M.atlas ⇒ " +
			"        (∀y:(num → real). " +
			"            y ∈ «overlap»(c, d) ⇒ &0 < vec_jacobian_determinant⟨M.dim⟩(«transition»(c, d), y)))",
	},
})}

var OrientedOpenSubmanifoldDef = orientedOpenSubmanifoldDefThm{family.Define(registry.DefEntry{
	Name:  "OrientedOpenSubmanifoldDef",
	Key:   "prop_e3e5ca789969d7ac",
	Const: "oriented_open_submanifold",
	Type:  "manifold_ops(A) → set(A) → manifold_ops(A)",
	Deps:  []registry.EntryLike{PositiveChartDef},
	Reading: "Only positive compatible charts whose domains lie in U enter this " +
		"submanifold's atlas. open_submanifold(M, U) carries the same smooth structure, " +
		"but in positive dimension its full compatible atlas is generally not oriented.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀U:set(A). " +
			"    oriented_open_submanifold(M, U) = " +
			"    mk_manifold(M.dim, " +
			"        subtopology(M.topology, U), " +
			"        {c:prod(set(A), A → num → real) | positive_manifold_chart(M, c) ∧ fst(c) ⊆ U})",
	},
})}

var reflectedManifoldDef = reflectedManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "reflectedManifoldDef",
	Key:   "prop_1808b0b863af05e6",
	Const: "reflected_manifold",
	Type:  "manifold_ops(A) → manifold_ops(A)",
	Reading: "Reflect the first coordinate of every original chart. This " +
		"preserves the smooth structure in every dimension and reverses orientation " +
		"in positive dimension. It acts identically on the zero-dimensional " +
		"Euclidean carrier, so the integral sign-reversal law requires 0 < M.dim.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    reflected_manifold(M) = mk_manifold(M.dim, M.topology, image(«reflected chart», M.atlas))",
	},
})}
