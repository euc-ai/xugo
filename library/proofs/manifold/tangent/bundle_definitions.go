// Induced charts concatenate base and fiber coordinates. Their open
// images define the tangent manifold record on the paired total-space carrier.

package tangent

import (
	"github.com/euc-ai/xugo/library/registry"
)

// TangentChartDef — the chart over c with coordinates (phi_c(x), v_c).
var TangentChartDef = tangentChartDefThm{family.Define(registry.DefEntry{
	Name:  "TangentChartDef",
	Key:   "prop_f552918da86b82b",
	Const: "tangent_chart",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"    prod(A, prod(set(A), A → num → real) → num → real) → num → real)",
	Deps: []registry.EntryLike{TangentBundleDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). " +
			"    tangent_chart(M, c) = " +
			"    ({p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"            p ∈ tangent_bundle(M) ∧ fst(p) ∈ fst(c)}, " +
			"        λp:prod(A, prod(set(A), A → num → real) → num → real). " +
			"            «join»(M.dim, snd(c)(fst(p)), snd(p)(c)))",
	},
})}

// TangentManifoldDef — the tangent manifold TM of dimension 2 * M.dim,
// with topology of sets open in every induced chart and atlas of lifted
// compatible charts.
var TangentManifoldDef = tangentManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "TangentManifoldDef",
	Key:   "prop_fb35c8526456c36c",
	Const: "tangent_manifold",
	Type:  "manifold_ops(A) → manifold_ops(prod(A, prod(set(A), A → num → real) → num → real))",
	Deps: []registry.EntryLike{
		TangentBundleDef,
		TangentChartDef,
	},
	Reading: "The carrier-subset guard excludes every pair that is not a tangent " +
		"vector at its own base. Chart images are taken after intersection with that " +
		"chart's domain. The atlas lifts every compatible base chart. The construction " +
		"is asserted to be a smooth manifold only under the base-manifold hypothesis.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    tangent_manifold(M) = " +
			"    mk_manifold(2 * M.dim, " +
			"        {W:set(prod(A, prod(set(A), A → num → real) → num → real)) | " +
			"            W ⊆ tangent_bundle(M) ∧ " +
			"            (∀c:prod(set(A), A → num → real). " +
			"                compatible_chart(M, c) ⇒ " +
			"                image(snd(«lift»(M, c)), W ∩ fst(«lift»(M, c))) ∈ " +
			"                euclidean_topology(2 * M.dim))}, " +
			"        image(«lift»(M), «compatible atlas»(M)))",
	},
})}

// ZeroSectionDef — the base point paired with the zero component family.
var ZeroSectionDef = zeroSectionDefThm{family.Define(registry.DefEntry{
	Name:      "ZeroSectionDef",
	Key:       "prop_8256404a682a4a16",
	Const:     "tangent_zero_section",
	Type:      "A → prod(A, prod(set(A), A → num → real) → num → real)",
	Equations: []string{"∀x:A. tangent_zero_section(x) = (x, «zero tangent»)"},
})}
