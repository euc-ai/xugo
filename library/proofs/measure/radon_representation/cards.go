package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/caratheodory"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/registry"
)

var PositiveExtension = positiveExtensionThm{family.Add(registry.ProofEntry{
	Name: "PositiveExtension",
	Key:  "prop_af51bc7393b8402f",
	Reading: "A finite sublinear functional on a real function space has " +
		"a dominated linear functional attaining equality at a prescribed h. " +
		"If the sublinear functional is monotone, the extension is positive.",
	Deps: []registry.EntryLike{
		compact.CompactFip,
		product_topology.Tychonoff,
	},
	Build: family.Card(Statement{
		Binders: "∀V:set(A → real). ∀L:((A → real) → real). ∀h:(A → real).",
		Hypotheses: []string{
			"h ∈ V",
			"∀f g:(A → real). ∀a:real. " +
				"    f ∈ V ∧ g ∈ V ⇒ " +
				"    (λx:A. a * f(x) + g(x)) ∈ V ∧ " +
				"    L(λx:A. f(x) + g(x)) ≤ L(f) + L(g) ∧ " +
				"    (&0 ≤ a ⇒ L(λx:A. a * f(x)) = a * L(f))",
		},
		Conclusion: "∃P:((A → real) → real). " +
			"    test_linear(V, P) ∧ " +
			"    P(h) = L(h) ∧ " +
			"    (∀f:(A → real). f ∈ V ⇒ P(f) ≤ L(f)) ∧ " +
			"    ((∀f g:(A → real). f ∈ V ∧ g ∈ V ∧ (∀x:A. f(x) ≤ g(x)) ⇒ L(f) ≤ L(g)) ⇒ " +
			"        ∀f:(A → real). f ∈ V ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ P(f))",
	},
		"P13 · §7 · Pressure/Measure/Sandwich. Begin on the span of h and extend one direction "+
			"at a time in finite dimensions. Put each coordinate g in the closed interval [−L(−g), "+
			"L(g)] and use the finite intersection property for the simultaneous extension."),
})}

var CompactCutoffs = compactCutoffsThm{family.Add(registry.ProofEntry{
	Name: "CompactCutoffs",
	Key:  "prop_dbc6ad16b541874c",
	Reading: "A finite open cover of a compact set in a second-countable locally compact " +
		"metric space admits a subordinate continuous partition of unity with compact supports.",
	Deps: []registry.EntryLike{
		compact.CompactFip,
		compact.LocallyCompactHausdorffNeighbourhood,
		metric_space.BallOpen,
		real_valued.Urysohn,
		real_valued.Tietze,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀U:set(set(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"compact_in(T, K)",
			"finite(U)",
			"U ⊆ T",
			"K ⊆ ⋃U",
		},
		Conclusion: "∃g:(set(A) → A → real). " +
			"    (∀V:set(A). " +
			"        V ∈ U ⇒ " +
			"        g(V) ∈ radon_tests(T) ∧ " +
			"        closure(T, {x:A | g(V, x) ≠ &0}) ⊆ V ∧ " +
			"        (∀x:A. &0 ≤ g(V, x) ∧ g(V, x) ≤ &1)) ∧ " +
			"    (∀x:A. x ∈ K ⇒ Σ_{V∈U} g(V, x) = &1)",
	},
		"P26 · §7 · Pressure/Measure/Sandwich. Shrink the cover using relatively "+
			"compact neighbourhoods and extract a finite subcover. Construct nonnegative "+
			"Urysohn cutoffs, divide by their locally positive sum and multiply by a "+
			"common cutoff. Verify support containment, including for a compact spectrum."),
})}

var PositiveOuterMeasure = positiveOuterMeasureThm{family.Add(registry.ProofEntry{
	Name: "PositiveOuterMeasure",
	Key:  "prop_60bd152a65a6f7ad",
	Reading: "A positive functional on compactly supported continuous functions defines a metric " +
		"outer measure. Its open-set mass is countably subadditive and additive on disjoint open sets.",
	Deps: []registry.EntryLike{
		CompactCutoffs,
		compact.CompactFip,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀d:(A → A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"test_linear(radon_tests(T), L)",
			"∀f:(A → real). f ∈ radon_tests(T) ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ L(f)",
			"metric_space(⋃T, d)",
			"T = metric_topology(⋃T, d)",
		},
		Conclusion: "outer_measure_on(⋃T, radon_outer(T, L)) ∧ " +
			"(∀B C:set(A). ∀r:real. " +
			"    B ⊆ ⋃T ∧ C ⊆ ⋃T ∧ &0 < r ∧ (∀x y:A. x ∈ B ∧ y ∈ C ⇒ r ≤ d(x, y)) ⇒ " +
			"    radon_outer(T, L, B ∪ C) = radon_outer(T, L, B) + radon_outer(T, L, C))",
	},
		"P27 · §7 · Pressure/Measure/Sandwich. Take the supremum over tests between zero "+
			"and one supported inside each open set. Split compact supports by P26, then "+
			"take the infimum over open supersets. Sets at positive distance admit disjoint "+
			"neighbourhoods. A common cutoff bounds mass on relatively compact sets."),
})}

var RadonRegularity = radonRegularityThm{family.Add(registry.ProofEntry{
	Name: "RadonRegularity",
	Key:  "prop_90a9e21b9e161708",
	Reading: "The outer measure of P27 restricts to a locally finite " +
		"Borel measure that is outer regular and inner regular by compact sets.",
	Deps: []registry.EntryLike{
		CompactCutoffs,
		PositiveOuterMeasure,
		caratheodory.MeasureOnCaratheodory,
		borel_space.BorelSetsDef,
		borel_space.ContinuousMapBorel,
		metric_space.MetricLindelofIffSecondCountable,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"test_linear(radon_tests(T), L)",
			"∀f:(A → real). f ∈ radon_tests(T) ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ L(f)",
		},
		Conclusion: "positive_radon(T, radon_outer(T, L))",
	},
		"P28 · §7 · Pressure/Measure/Sandwich. Use distance layers and alternating strips to check "+
			"the Carathéodory criterion for closed sets. Approximate open sets from inside using "+
			"compactly supported tests. Extend to Borel sets by a countable relatively compact cover."),
})}

var RadonRepresentation = radonRepresentationThm{family.Add(registry.ProofEntry{
	Name: "RadonRepresentation",
	Key:  "prop_bc914021924c045c",
	Reading: "Every positive linear functional on compactly supported " +
		"continuous functions of a second-countable locally compact metric space " +
		"is integration against a unique locally finite regular Borel measure.",
	Deps: []registry.EntryLike{
		CompactCutoffs,
		PositiveOuterMeasure,
		RadonRegularity,
		borel_space.ContinuousMapBorel,
		measure_integral.IntegralMono,
		integral_convergence.DominatedConvergence,
	},
	Build: family.Card(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"test_linear(radon_tests(T), L)",
			"∀f:(A → real). f ∈ radon_tests(T) ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ L(f)",
		},
		Conclusion: "∃m:(set(A) → extended_nonneg_real). " +
			"    positive_radon(T, m) ∧ " +
			"    (∀f:(A → real). " +
			"        f ∈ radon_tests(T) ⇒ " +
			"        real_integrable(⋃T, borel_sets(T), m, f) ∧ " +
			"        measure_integral(⋃T, borel_sets(T), m, f) = L(f)) ∧ " +
			"    (∀n:(set(A) → extended_nonneg_real). " +
			"        positive_radon(T, n) ∧ " +
			"        (∀f:(A → real). " +
			"            f ∈ radon_tests(T) ⇒ measure_integral(⋃T, borel_sets(T), n, f) = L(f)) ⇒ " +
			"        ∀B:set(A). B ∈ borel_sets(T) ⇒ n(B) = m(B))",
	},
		"P14 · §7 · Pressure/Measure/Sandwich. Use P26 on the compact support to separate "+
			"levels of a test function. Bound the functional and the P28 integral between the same "+
			"lower and upper sums. Recover signed tests by linearity. Approximate open sets by "+
			"cutoffs and use regularity for uniqueness. On compact spaces the total mass is Λ(1)."),
})}
