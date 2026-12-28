// regularity.go — the outer measure of a positive functional on the test
// functions of a second-countable, locally compact metrizable space is a
// positive Radon measure: a Borel measure, finite on compact sets, outer
// regular and inner regular by compact sets.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// RadonRegularity — the outer measure of a positive functional on the test
// functions of a second-countable, locally compact metrizable space is a
// positive Radon measure: a measure on the Borel sets (BorelMeasure),
// finite on compact sets (CompactOuterFinite), outer regular on every set
// (OuterRegular) and inner regular by compact sets on every Borel set
// (InnerRegular).
var RadonRegularity = radonRegularityThm{family.Add(registry.ProofEntry{
	Name: "RadonRegularity",
	Key:  "prop_a9b4d921de0927d7",
	Reading: "The outer measure of a positive functional restricts to a Borel measure, " +
		"finite on compact sets, that is outer regular and inner regular by compact sets.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "positive_radon(T, radon_outer(T, L))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, secondCountable, functional Fact,
	) {
		measure := a.Have(
			"the outer measure is a measure on the Borel sets",
			"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
			By(metrizable, locallyCompact, functional, At(BorelMeasure, T, L)))
		finite := a.Have(
			"finite on compact sets",
			"∀K:set(A). compact_in(T, K) ⇒ radon_outer(T, L, K) ≠ extended_infinity",
			By(metrizable, locallyCompact, functional, CompactOuterFinite))
		regular := a.Have(
			"outer regular and inner regular by compact sets on every Borel set",
			Statement{
				Binders:    "∀B:set(A).",
				Hypotheses: []string{"B ∈ borel_sets(T)"},
				Conclusion: "radon_outer(T, L, B) = " +
					"extended_inf({radon_outer(T, L, U):extended_nonneg_real | U:set(A) | U ∈ T ∧ B ⊆ U}) ∧ " +
					"radon_outer(T, L, B) = " +
					"extended_sup({radon_outer(T, L, K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B})",
			},
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				borelB := b.Assume()
				b.Show(
					"OuterRegular and InnerRegular at B",
					By(
						At(OuterRegular, T, L, B),
						GroupPremises(
							metrizable, locallyCompact, secondCountable, functional, borelB,
							At(InnerRegular, T, L, B))))
			}))
		a.Show(
			"the three properties of a positive Radon measure",
			Unfold(PositiveRadonDef),
			By(measure, finite, regular))
	}),
})}
