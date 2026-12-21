package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/caratheodory"
	"github.com/euc-ai/xugo/library/proofs/measure/integral_convergence"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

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
		"Take the supremum over tests between zero and one supported inside each open set. Split compact "+
			"supports by CompactCutoffs, then take the infimum over open supersets. Sets at positive "+
			"distance admit disjoint neighbourhoods. A common cutoff bounds mass on relatively compact sets."),
})}

var RadonRegularity = radonRegularityThm{family.Add(registry.ProofEntry{
	Name: "RadonRegularity",
	Key:  "prop_90a9e21b9e161708",
	Reading: "The outer measure of PositiveOuterMeasure restricts to a locally " +
		"finite Borel measure that is outer regular and inner regular by compact sets.",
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
		"Use distance layers and alternating strips to check the Carathéodory "+
			"criterion for closed sets. Approximate open sets from inside using compactly "+
			"supported tests. Extend to Borel sets by a countable relatively compact cover."),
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
		"Use CompactCutoffs on the compact support to separate levels of a test function. "+
			"Bound the functional and the RadonRegularity integral between the same lower and "+
			"upper sums. Recover signed tests by linearity. Approximate open sets by cutoffs "+
			"and use regularity for uniqueness. On compact spaces the total mass is Λ(1)."),
})}
