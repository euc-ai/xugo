// open_sets.go — the outer measure and open sets. On an open set it is the
// mass, and the outer measure of any set is the infimum of those of the
// open sets around it. On a metrizable, locally compact space it is an
// outer measure and every open set splits every set additively, so the
// Borel sets are Carathéodory measurable, and the outer measure is a
// measure on them.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/caratheodory"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OuterOfOpen — on an open set U the outer measure is the mass: U lies in
// the open set U, so its outer measure is at most «mass»(U), and «mass»(U)
// lies below the mass of every open set around U.
var OuterOfOpen = outerOfOpenThm{family.Add(registry.ProofEntry{
	Name: "OuterOfOpen",
	Key:  "prop_1ddb8a3fd6cac505",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀U:set(A).",
		Hypotheses: []string{"U ∈ T"},
		Conclusion: "radon_outer(T, L, U) = «mass»(U)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		U *Expr[Set[A]],
		open Fact,
	) {
		below := a.Have(
			"U lies in the open set U, so its outer measure is at most «mass»(U)",
			"radon_outer(T, L, U) ≤ «mass»(U)",
			By(open, set_order.SubsetRefl, OuterBelowOpenMass))
		above := a.Have(
			"«mass»(U) lies below the mass of each open set around U, so below their infimum",
			"«mass»(U) ≤ radon_outer(T, L, U)",
			By(MassMono, OuterAboveLowerBound))
		a.Show(
			"the two bounds meet",
			By(below, above, extended_nonneg_real.LeAntisym))
	}),
})}

// RadonOuterMeasureOn — on a metrizable, locally compact space the outer
// measure of a positive functional is an outer measure on the space:
// PositiveOuterMeasure, read at a metric of the space.
var RadonOuterMeasureOn = radonOuterMeasureOnThm{family.Add(registry.ProofEntry{
	Name: "RadonOuterMeasureOn",
	Key:  "prop_9740e29fbe4ade6f",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "outer_measure_on(⋃T, radon_outer(T, L))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
	) {
		M, d, metricOf := a.Unpack2As[Set[A], Fun[A, Fun[A, Real]]](
			a.Unfolded(metrizable, metric_space.MetrizableSpaceDef), "M", "d")
		facts := a.Conjuncts(
			metricOf,
			"d is a metric on M",
			"T is the topology of d")
		space := a.Have(
			"the space of the topology of d is M",
			"⋃T = M",
			By(Normalized, facts[1], At(metric_space.MetricTopologySpace, M, d)))
		metric := a.Have(
			"so d is a metric on the space",
			"metric_space(⋃T, d)",
			By(Normalized, space, facts[0]))
		topology := a.Have(
			"whose topology is T",
			"T = metric_topology(⋃T, d)",
			By(Normalized, space, facts[1]))
		a.Show(
			"PositiveOuterMeasure at d",
			By(locallyCompact, functional, metric, topology, At(PositiveOuterMeasure, T, L, d)))
	}),
})}

// MassSplitByOpen — in a Hausdorff space, for a set U, an open set V and a
// part s of V off U, the mass of V ∩ U and the outer measure of s add to at
// most the mass of V. A test f subordinate to V ∩ U has a compact, so
// closed, support, and V minus that support is an open set around s. A test
// g subordinate to it is never nonzero where f is, so L(f) + L(g) ≤
// «mass»(V); the bound passes to the supremum over g, and then, since s
// lies in V, over f.
var MassSplitByOpen = massSplitByOpenThm{family.Add(registry.ProofEntry{
	Name: "MassSplitByOpen",
	Key:  "prop_85ef00d17251e3d6",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀U V s:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(T)",
			"positive_functional(T, L)",
			"V ∈ T",
			"s ⊆ V",
			"s ∩ U = ∅",
		},
		Conclusion: "«mass»(V ∩ U) + radon_outer(T, L, s) ≤ «mass»(V)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		top, hausdorff, functional Fact,
		U, V, s *Expr[Set[A]],
		openV, inV, offU Fact,
	) {
		eachTest := a.Have(
			"for a test f subordinate to V ∩ U, L(f) and the outer measure of s add to at most «mass»(V)",
			Statement{
				Binders:    "∀f:(A → real).",
				Hypotheses: []string{"«subordinate»(V ∩ U, f)"},
				Conclusion: "extended_of_real(L(f)) + radon_outer(T, L, s) ≤ «mass»(V)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				fBelow := b.Assume()
				fParts := b.Conjuncts(
					fBelow,
					"f is a test",
					"the support of f lies in V ∩ U",
					"f takes values in [0, 1]")
				compactF := b.Have(
					"the support of f is compact",
					"compact_in(T, «support»(f))",
					By(top, hausdorff, fParts[0], TestSupportCompact))
				closedF := b.Have(
					"so closed",
					"closed_in(T, «support»(f))",
					By(hausdorff, top, compactF, compact.CompactClosed))
				rest := b.Have(
					"V minus the support of f is open",
					"V ∖ «support»(f) ∈ T",
					By(top, openV, closedF, topological_space.DiffOpen))
				around := b.Have(
					"and lies around s, which lies in V off U",
					"s ⊆ V ∖ «support»(f)",
					BySets(inV, offU, fParts[1]))
				outerS := b.Have(
					"so the outer measure of s is at most its mass",
					"radon_outer(T, L, s) ≤ «mass»(V ∖ «support»(f))",
					By(rest, around, OuterBelowOpenMass))
				fInV := b.Have(
					"f is subordinate to V",
					"«subordinate»(V, f)",
					BySets(fBelow))
				offF := b.Have(
					"f vanishes off its support",
					"∀x:A. x ∉ «support»(f) ⇒ f(x) = &0",
					BySets(topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | f(x) ≠ &0}"))))
				eachRest := b.Have(
					"each value at a test g subordinate to V minus the support of f adds to L(f) below «mass»(V)",
					"∀y:extended_nonneg_real. y ∈ «values»(V ∖ «support»(f)) ⇒ y + extended_of_real(L(f)) ≤ «mass»(V)",
					Derive(func(c *Argument) {
						c.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
						g, value := c.UnpackAs[Fun[A, Real]](c.Assume(), "g")
						gParts := c.Conjuncts(
							value,
							"g is a test",
							"the support of g lies in V minus the support of f",
							"g takes values in [0, 1]",
							"y is L(g)")
						gInV := c.Have(
							"g is subordinate to V",
							"«subordinate»(V, g)",
							BySets(gParts[0], gParts[1], gParts[2]))
						offG := c.Have(
							"g vanishes off its support",
							"∀x:A. x ∉ «support»(g) ⇒ g(x) = &0",
							BySets(topological_space.SubsetClosure.At(T, c.TermAs[Set[A]]("{x:A | g(x) ≠ &0}"))))
						never := c.Have(
							"g and f are never both nonzero, the support of g missing that of f",
							"∀x:A. g(x) = &0 ∨ f(x) = &0",
							BySets(gParts[1], offF, offG))
						c.Show(
							"so L(g) + L(f) ≤ «mass»(V)",
							By(
								gParts[3],
								top,
								hausdorff,
								functional,
								gInV,
								fInV,
								never,
								At(DisjointTestsBelowMass, T, L, V, g, f)))
					}))
				value := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(f))")
				outer := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, s)")
				restMass := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(V ∖ «support»(f))")
				restBound := b.Have(
					"L(f) lies below «mass»(V), so the bound passes to the supremum over g",
					"«mass»(V ∖ «support»(f)) + extended_of_real(L(f)) ≤ «mass»(V)",
					By(
						eachRest,
						GroupPremises(fInV, At(MassUpper, T, L, V, f)),
						extended_nonneg_real.SupAddLeWithBound))
				b.Show(
					"so L(f) and the outer measure of s add to at most «mass»(V)",
					By(
						outerS,
						restBound,
						extended_nonneg_real.AddLeMono.At(outer, restMass, value),
						extended_nonneg_real.AddComm.At(value, outer),
						extended_nonneg_real.LeTrans))
			}))
		each := a.Have(
			"so each value at a test subordinate to V ∩ U adds to the outer measure of s below «mass»(V)",
			"∀y:extended_nonneg_real. y ∈ «values»(V ∩ U) ⇒ y + radon_outer(T, L, s) ≤ «mass»(V)",
			Derive(func(b *Argument) {
				b.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
				f, value := b.UnpackAs[Fun[A, Real]](b.Assume(), "f")
				b.Show(
					"y is the value at a test f subordinate to V ∩ U",
					By(value, eachTest.At(f)))
			}))
		a.Show(
			"s lies in V, so its outer measure lies below «mass»(V), "+
				"and the bound passes to the supremum «mass»(V ∩ U)",
			By(each, openV, inV, OuterBelowOpenMass, extended_nonneg_real.SupAddLeWithBound))
	}),
})}

// OpenCaratheodory — on a metrizable, locally compact space every open set
// U is Carathéodory measurable for the outer measure. For a set t of the
// space and an open V around it, t ∩ U lies in the open V ∩ U and t ∖ U in
// V off U, so by MassSplitByOpen their outer measures add to at most
// «mass»(V); the bound passes to the infimum over V, the outer measure of t.
var OpenCaratheodory = openCaratheodoryThm{family.Add(registry.ProofEntry{
	Name: "OpenCaratheodory",
	Key:  "prop_2f2eb22fd0ae6b6e",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀U:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"U ∈ T",
		},
		Conclusion: "U ∈ caratheodory_sets(⋃T, radon_outer(T, L))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		U *Expr[Set[A]],
		metrizable, locallyCompact, functional, openU Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		outer := a.Have(
			"the outer measure is an outer measure on the space",
			"outer_measure_on(⋃T, radon_outer(T, L))",
			By(metrizable, locallyCompact, functional, At(RadonOuterMeasureOn, T, L)))
		inSpace := a.Have(
			"U lies in the space",
			"U ⊆ ⋃T",
			BySets(openU))
		splits := a.Have(
			"U splits every set t of the space",
			"∀t:set(A). t ⊆ ⋃T ⇒ radon_outer(T, L, t ∩ U) + radon_outer(T, L, t ∖ U) ≤ radon_outer(T, L, t)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("t")
				b.Assume()
				bound := b.Have(
					"the two outer measures add to at most the mass of each open set V around t",
					"∀V:set(A). V ∈ T ∧ t ⊆ V ⇒ radon_outer(T, L, t ∩ U) + radon_outer(T, L, t ∖ U) ≤ «mass»(V)",
					Derive(func(c *Argument) {
						V := c.FixAs[Set[A]]("V")
						parts := c.Conjuncts(
							c.Assume(),
							"V is open",
							"t lies in V")
						meet := c.Have(
							"V ∩ U is open",
							"V ∩ U ∈ T",
							By(top, parts[0], openU, topological_space.InterOpen))
						inMeet := c.Have(
							"and lies around t ∩ U",
							"t ∩ U ⊆ V ∩ U",
							BySets(parts[1]))
						first := c.Have(
							"so the outer measure of t ∩ U is at most «mass»(V ∩ U)",
							"radon_outer(T, L, t ∩ U) ≤ «mass»(V ∩ U)",
							By(meet, inMeet, OuterBelowOpenMass))
						inV := c.Have(
							"t ∖ U lies in V",
							"t ∖ U ⊆ V",
							BySets(parts[1]))
						offU := c.Have(
							"off U",
							"(t ∖ U) ∩ U = ∅",
							BySets())
						split := c.Have(
							"so «mass»(V ∩ U) and the outer measure of t ∖ U add to at most «mass»(V)",
							"«mass»(V ∩ U) + radon_outer(T, L, t ∖ U) ≤ «mass»(V)",
							By(
								top,
								hausdorff,
								functional,
								parts[0],
								inV,
								offU,
								At(MassSplitByOpen, T, L, U, V, c.TermAs[Set[A]]("t ∖ U"))))
						c.Show(
							"the first bound added to the outer measure of t ∖ U",
							By(first, split, extended_nonneg_real.AddLeMono, extended_nonneg_real.LeTrans))
					}))
				b.Show(
					"so they add to at most the infimum of those masses",
					By(bound, OuterAboveLowerBound))
			}))
		a.Show(
			"Carathéodory's criterion",
			By(outer, inSpace, splits, caratheodory.MeasurableIffLe))
	}),
})}

// BorelCaratheodory — on a metrizable, locally compact space every Borel
// set is Carathéodory measurable for the outer measure: the Carathéodory
// sets are a σ-algebra on the space (caratheodory.SigmaAlgebra) holding
// every open set (OpenCaratheodory), so one of the σ-algebras whose
// intersection is the Borel sets.
var BorelCaratheodory = borelCaratheodoryThm{family.Add(registry.ProofEntry{
	Name: "BorelCaratheodory",
	Key:  "prop_f51b54c7ca17a943",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "borel_sets(T) ⊆ caratheodory_sets(⋃T, radon_outer(T, L))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
	) {
		sigma := a.Have(
			"the Carathéodory sets are a σ-algebra on the space",
			"sigma_algebra_on(⋃T, caratheodory_sets(⋃T, radon_outer(T, L)))",
			By(
				GroupPremises(metrizable, locallyCompact, functional, At(RadonOuterMeasureOn, T, L)),
				caratheodory.SigmaAlgebra))
		opens := a.Have(
			"holding every open set",
			"∀U:set(A). U ∈ T ⇒ U ∈ caratheodory_sets(⋃T, radon_outer(T, L))",
			By(metrizable, locallyCompact, functional, OpenCaratheodory))
		a.Show(
			"so they are one of the σ-algebras whose intersection is the Borel sets",
			Simp(Fwd(borel_space.BorelSetsDef)),
			BySets(sigma, opens))
	}),
})}

// OuterRegular — the outer measure of any set B is the infimum of the
// outer measures of the open sets around it, each of which is its mass
// (OuterOfOpen): the outer measure of B lies below each of them, and their
// infimum lies below the mass of each open set around B, so below the
// infimum of those masses.
var OuterRegular = outerRegularThm{family.Add(registry.ProofEntry{
	Name: "OuterRegular",
	Key:  "prop_5b7f5cc6593b5b8c",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀B:set(A).",
		Conclusion: "radon_outer(T, L, B) = extended_inf(«opens»)",
		Abbrev: Abbrev{
			{Name: "opens", Text: "{radon_outer(T, L, U):extended_nonneg_real | U:set(A) | U ∈ T ∧ B ⊆ U}"},
		},
	}, func(a *Argument, T *Expr[Set[Set[A]]], L *Arrow[Fun[A, Real], Real], B *Expr[Set[A]]) {
		opens := a.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]]("«opens»")
		below := a.Have(
			"the outer measure of B lies below the outer measure of each open set around it",
			"∀y:extended_nonneg_real. y ∈ «opens» ⇒ radon_outer(T, L, B) ≤ y",
			Derive(func(b *Argument) {
				b.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
				W, around := b.UnpackAs[Set[A]](b.Assume(), "W")
				parts := b.Conjuncts(
					around,
					"W is open",
					"W lies around B",
					"y is the outer measure of W")
				b.Show(
					"which is the mass of W",
					By(
						parts[2],
						GroupPremises(parts[0], parts[1], OuterBelowOpenMass.At(T, L, B, W)),
						GroupPremises(parts[0], At(OuterOfOpen, T, L, W))))
			}))
		above := a.Have(
			"their infimum lies below the mass of each open set around B",
			"∀W:set(A). W ∈ T ∧ B ⊆ W ⇒ extended_inf(«opens») ≤ «mass»(W)",
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				parts := b.Conjuncts(
					b.Assume(),
					"W is open",
					"W lies around B")
				value := b.Have(
					"the outer measure of W is one of those whose infimum is taken",
					"radon_outer(T, L, W) ∈ «opens»",
					BySets(parts[0], parts[1]))
				b.Show(
					"and it is the mass of W",
					By(
						GroupPremises(value, extended_nonneg_real.InfLower.At(
							opens, b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, W)"))),
						GroupPremises(parts[0], At(OuterOfOpen, T, L, W))))
			}))
		a.Show(
			"the two bounds meet",
			By(
				GroupPremises(below, extended_nonneg_real.InfGreatest.At(
					opens, a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, B)"))),
				GroupPremises(
					above,
					At(
						OuterAboveLowerBound,
						T,
						L,
						B,
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_inf(«opens»)"))),
				extended_nonneg_real.LeAntisym))
	}),
})}

// BorelMeasure — on a metrizable, locally compact space the outer measure
// of a positive functional is a measure on the Borel sets: a measure on
// the Carathéodory sets (caratheodory.MeasureOnCaratheodory), restricted
// to the σ-algebra of Borel sets inside them (BorelCaratheodory).
var BorelMeasure = borelMeasureThm{family.Add(registry.ProofEntry{
	Name: "BorelMeasure",
	Key:  "prop_fe566956f33e3e45",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
	) {
		carath := a.Have(
			"the outer measure is a measure on its Carathéodory sets",
			"measure_on(⋃T, caratheodory_sets(⋃T, radon_outer(T, L)), radon_outer(T, L))",
			By(
				GroupPremises(metrizable, locallyCompact, functional, At(RadonOuterMeasureOn, T, L)),
				caratheodory.MeasureOnCaratheodory))
		borel := a.Conjuncts(
			borel_space.BorelSigmaAlgebra.At(T),
			"the Borel sets are a σ-algebra on the space",
			"holding the open sets")
		a.Show(
			"the Borel sets are a σ-algebra inside the Carathéodory sets",
			By(
				carath,
				borel[0],
				GroupPremises(metrizable, locallyCompact, functional, At(BorelCaratheodory, T, L)),
				measure_space.SubSigmaMeasure))
	}),
})}
