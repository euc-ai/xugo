// A chart is its open domain and a coordinate map. Atlas compatibility
// is tested on overlap images, where the chosen inverse is determined.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/topology/continuous"
	_ "github.com/euc-ai/xugo/library/proofs/topology/countability"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	_ "github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartDef — an open domain homeomorphic to an open subset of R^n.
var ChartDef = chartDefThm{family.Define(registry.DefEntry{
	Name:  "ChartDef",
	Key:   "prop_8ab29d3687afb098",
	Const: "manifold_chart",
	Type:  "num → set(set(A)) → prod(set(A), A → num → real) → bool",
	Dim:   "n",
	Reading: "The point type A may contain points outside the space. A " +
		"chart map is constrained only on its domain; inverse_on is used only on " +
		"its coordinate image. Empty chart domains and dimension zero are allowed.",
	Equations: []string{
		"∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). " +
			"    manifold_chart⟨n⟩(T, c) ⇔ " +
			"    is_topology(T) ∧ " +
			"    fst(c) ∈ T ∧ " +
			"    «chart image»(c) ∈ euclidean_topology(n) ∧ " +
			"    homeomorphic_map(subtopology(T, fst(c)), " +
			"        subtopology(euclidean_topology(n), «chart image»(c)), " +
			"        snd(c))",
	},
})}

// ChartDomainOpen — the domain of a chart is open.
var ChartDomainOpen = chartDomainOpenThm{family.Add(registry.ProofEntry{
	Name: "ChartDomainOpen",
	Key:  "prop_db7ca67697104523",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)"},
		Conclusion: "fst(c) ∈ T",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			chart Fact,
		) {
			a.Show(
				"a chart's domain is open",
				By(chart, ChartDef.At(n, T, c)))
		}),
})}

// ChartImageOpen — the coordinate image of a chart is Euclidean open.
var ChartImageOpen = chartImageOpenThm{family.Add(registry.ProofEntry{
	Name: "ChartImageOpen",
	Key:  "prop_f659bf9c9577d46f",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)"},
		Conclusion: "«chart image»(c) ∈ euclidean_topology(n)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			chart Fact,
		) {
			a.Show(
				"a chart's image is open",
				By(chart, ChartDef.At(n, T, c)))
		}),
})}

// ChartHomeomorphism — a chart maps its domain homeomorphically onto its
// coordinate image, each with the subspace topology.
var ChartHomeomorphism = chartHomeomorphismThm{family.Add(registry.ProofEntry{
	Name: "ChartHomeomorphism",
	Key:  "prop_6911535bfe3b089e",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)"},
		Conclusion: "homeomorphic_map(subtopology(T, fst(c)), " +
			"    subtopology(euclidean_topology(n), «chart image»(c)), " +
			"    snd(c))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			chart Fact,
		) {
			a.Show(
				"a chart is a homeomorphism onto its image",
				By(chart, ChartDef.At(n, T, c)))
		}),
})}

// AtlasDef — a covering family of charts with smooth transitions.
var AtlasDef = atlasDefThm{family.Define(registry.DefEntry{
	Name:  "AtlasDef",
	Key:   "prop_a27c0d94b7bfb830",
	Const: "smooth_atlas",
	Type:  "num → set(set(A)) → set(prod(set(A), A → num → real)) → bool",
	Dim:   "n",
	Deps:  []registry.EntryLike{ChartDef},
	Reading: "The topology axiom remains explicit even for an empty atlas. Ordered pairs of " +
		"charts test both directions of each transition. The empty atlas covers only the empty space.",
	Equations: []string{
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). " +
			"    smooth_atlas⟨n⟩(T, 𝒜) ⇔ " +
			"    is_topology(T) ∧ " +
			"    (∀c:prod(set(A), A → num → real). c ∈ 𝒜 ⇒ manifold_chart⟨n⟩(T, c)) ∧ " +
			"    ⋃image(fst, 𝒜) = ⋃T ∧ " +
			"    (∀c d:prod(set(A), A → num → real). " +
			"        c ∈ 𝒜 ∧ d ∈ 𝒜 ⇒ vec_smooth_map_on⟨n, n⟩(«overlap»(c, d), «transition»(c, d)))",
	},
})}

// CompatibleChartDef — a chart whose transitions with the atlas of M are
// smooth in both directions.
var CompatibleChartDef = compatibleChartDefThm{family.Define(registry.DefEntry{
	Name:  "CompatibleChartDef",
	Key:   "prop_fd1a652fbd6befc6",
	Const: "compatible_chart",
	Type:  "manifold_ops(A) → prod(set(A), A → num → real) → bool",
	Deps: []registry.EntryLike{
		ChartDef,
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
		ManifoldOpsData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). " +
			"    compatible_chart(M, c) ⇔ " +
			"    manifold_chart⟨M.dim⟩(M.topology, c) ∧ " +
			"    (∀d:prod(set(A), A → num → real). " +
			"        d ∈ M.atlas ⇒ " +
			"        vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d)) ∧ " +
			"        vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(d, c)))",
	},
})}

// CompatibleChartIsChart — a chart compatible with M is a chart of M's
// dimension on M's topology.
var CompatibleChartIsChart = compatibleChartIsChartThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartIsChart",
	Key:  "prop_bdba1c551f2b947b",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "manifold_chart⟨M.dim⟩(M.topology, c)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			compatible Fact,
		) {
			a.Show(
				"compatibility begins with being a chart",
				By(compatible, CompatibleChartDef.At(M, c)))
		}),
})}

// SmoothMapDef — a continuous carrier map smooth in every atlas pair.
var SmoothMapDef = smoothMapDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothMapDef",
	Key:   "prop_dc586aca379ecf6f",
	Const: "smooth_manifold_map",
	Type:  "manifold_ops(A) → manifold_ops(B) → (A → B) → bool",
	Deps: []registry.EntryLike{
		SmoothManifoldOn,
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
		ManifoldOpsData.Fields[2],
	},
	Reading: "Continuity includes the carrier map and makes each source-chart preimage " +
		"of a target chart open. This is essential even when N.dim=0, where the scalar " +
		"smoothness conditions are vacuous. No value outside the source carrier is prescribed.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). " +
			"    smooth_manifold_map(M, N, f) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    smooth_manifold_on(N) ∧ " +
			"    continuous_map(M.topology, N.topology, f) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). " +
			"        c ∈ M.atlas ∧ d ∈ N.atlas ⇒ " +
			"        vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(c, d, f), «coordinate map»(c, d, f)))",
	},
})}

// SmoothMapManifolds — the source and target of a smooth map are smooth
// manifolds.
var SmoothMapManifolds = smoothMapManifoldsThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapManifolds",
	Key:  "prop_3ed00b02004212bb",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "smooth_manifold_on(M) ∧ smooth_manifold_on(N)",
	},
		func(a *Argument, M *Expr[ManifoldOps[A]], N *Expr[ManifoldOps[B]], f *Arrow[A, B], smooth Fact) {
			a.Show(
				"a smooth map is between smooth manifolds",
				By(smooth, SmoothMapDef.At(M, N, f)))
		}),
})}

// SmoothMapContinuous — a smooth map is continuous.
var SmoothMapContinuous = smoothMapContinuousThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapContinuous",
	Key:  "prop_1aa1717f9805b541",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "continuous_map(M.topology, N.topology, f)",
	},
		func(a *Argument, M *Expr[ManifoldOps[A]], N *Expr[ManifoldOps[B]], f *Arrow[A, B], smooth Fact) {
			a.Show(
				"a smooth map is continuous",
				By(smooth, SmoothMapDef.At(M, N, f)))
		}),
})}
