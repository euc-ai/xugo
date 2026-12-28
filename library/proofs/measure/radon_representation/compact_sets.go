// compact_sets.go — the outer measure and compact sets. A compact set has
// finite outer measure. A set of finite outer measure has open sets around
// it of mass within any e > 0 of its outer measure, so the part inside a
// compact set of a Borel set B has outer measure at most the supremum of
// those of the compact subsets of B; on a second-countable space, an
// increasing sequence of compact sets covering it makes that supremum the
// outer measure of B.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/caratheodory"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/outer_measure"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactOuterFinite — a compact set K has finite outer measure. K lies
// in the interior V of a compact set l
// (compact.LocallyCompactCompactNeighbourhood), an open set around K, and
// a cutoff φ equal to 1 on l lies above every test subordinate to V. L
// being monotone, «mass»(V) is at most L(φ), and the outer measure of K at
// most «mass»(V).
var CompactOuterFinite = compactOuterFiniteThm{family.Add(registry.ProofEntry{
	Name: "CompactOuterFinite",
	Key:  "prop_ebc44b53a6b66087",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀K:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"compact_in(T, K)",
		},
		Conclusion: "radon_outer(T, L, K) ≠ extended_infinity",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		K *Expr[Set[A]],
		metrizable, locallyCompact, functional, compactK Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"it is Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		_, _, metric := a.Unpack2(a.Unfolded(metrizable, metric_space.MetrizableSpaceDef), "M", "d")
		normal := a.Have(
			"and normal, the topology of a distance d on M",
			"normal_space(T)",
			By(Normalized, metric, real_valued.MetricNormal))
		space := a.Have(
			"the space is open",
			"⋃T ∈ T",
			By(top, topological_space.SpaceOpen))
		l, neighbourhood := a.UnpackAs[Set[A]](
			GroupPremises(locallyCompact, compactK, At(compact.LocallyCompactCompactNeighbourhood, T, K)),
			"l")
		lParts := a.Conjuncts(
			neighbourhood,
			"l is compact",
			"K lies in V, the interior of l")
		V, vDef := a.LetAs[Set[A]]("V", "interior(T, l)")
		openV := a.Have(
			"V is open",
			"V ∈ T",
			vDef.Rw(),
			By(top, topological_space.InteriorOpen))
		inside := a.Have(
			"and inside l",
			"V ⊆ l",
			vDef.Rw(),
			By(topological_space.InteriorSubset.At(T, l)))
		lInSpace := a.Have(
			"l lies in the space",
			"l ⊆ ⋃T",
			By(lParts[0], compact.CompactInDef))
		phi, _, cutoff := a.Unpack2As[Fun[A, Real], Set[A]](
			GroupPremises(
				top,
				normal,
				hausdorff,
				locallyCompact,
				lParts[0],
				space,
				lInSpace,
				At(CutoffFunction, T, l, a.TermAs[Set[A]]("⋃T"))),
			"φ", "l′")
		phiParts := a.Conjuncts(
			cutoff,
			"φ is continuous",
			"l′ is compact",
			"l′ lies in the space",
			"φ takes values in [0, 1]",
			"φ is 1 on l",
			"φ vanishes off l′")
		phiTest := a.Have(
			"φ is a test",
			"φ ∈ radon_tests(T)",
			Unfold(RadonTestsDef),
			By(phiParts[0], phiParts[1], phiParts[5]))
		below := a.Have(
			"L(φ) bounds the values at the tests subordinate to V",
			"∀y:extended_nonneg_real. y ∈ «values»(V) ⇒ y ≤ extended_of_real(L(φ))",
			Derive(func(b *Argument) {
				b.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
				g, value := b.UnpackAs[Fun[A, Real]](b.Assume(), "g")
				gParts := b.Conjuncts(
					value,
					"g is a test",
					"the support of g lies in V",
					"g takes values in [0, 1]",
					"y is L(g)")
				offG := b.Have(
					"g vanishes off its support",
					"∀x:A. x ∉ «support»(g) ⇒ g(x) = &0",
					BySets(topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | g(x) ≠ &0}"))))
				either := b.Have(
					"at each point g vanishes or φ is 1, the support of g lying in V and so in l",
					"∀x:A. g(x) = &0 ∨ φ(x) = &1",
					BySets(gParts[1], inside, offG, phiParts[4]))
				dominated := b.Have(
					"so g ≤ φ",
					"∀x:A. g(x) ≤ φ(x)",
					b.ForEach(func(x *Expr[A]) Action {
						return ByArith(either.At(x), gParts[2].At(x), phiParts[3].At(x))
					}))
				monotone := b.Have(
					"L(g) ≤ L(φ), L being monotone",
					"L(g) ≤ L(φ)",
					By(top, functional, phiTest, gParts[0], dominated, At(TestMonotone, T, L, phi, g)))
				b.Show(
					"y is L(g)",
					By(
						Normalized,
						gParts[3],
						GroupPremises(monotone, extended_nonneg_real.OfRealMono.At(
							b.TermAs[Real]("L(g)"), b.TermAs[Real]("L(φ)")))))
			}))
		bounded := a.Have(
			"so «mass»(V) ≤ L(φ), and the outer measure of K, at most «mass»(V), is at most L(φ)",
			"radon_outer(T, L, K) ≤ extended_of_real(L(φ))",
			By(
				GroupPremises(openV, lParts[1], OuterBelowOpenMass.At(T, L, K, V)),
				GroupPremises(below, extended_nonneg_real.SupLeast.At(
					a.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]]("«values»(V)"),
					a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(φ))"))),
				extended_nonneg_real.LeTrans))
		nonnegative := a.Have(
			"φ is a nonnegative test, so L(φ) ≥ 0",
			"&0 ≤ L(φ)",
			By(functional, phiTest, phiParts[3], At(PositiveFunctionalNonneg, T, L, phi)))
		a.Show(
			"a value below a real number is finite",
			By(nonnegative, bounded, extended_nonneg_real.LeOfRealFinite))
	}),
})}

// OuterApproxWithin — a set B of finite outer measure has, for each e > 0,
// an open set around it whose mass exceeds the outer measure of B by at
// most e: the outer measure is the infimum of those masses.
var OuterApproxWithin = outerApproxWithinThm{family.Add(registry.ProofEntry{
	Name: "OuterApproxWithin",
	Key:  "prop_dde1a460204262c5",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀B:set(A). ∀e:real.",
		Hypotheses: []string{
			"radon_outer(T, L, B) ≠ extended_infinity",
			"&0 < e",
		},
		Conclusion: "∃V:set(A). V ∈ T ∧ B ⊆ V ∧ «mass»(V) ≤ radon_outer(T, L, B) + extended_of_real(e)",
		Abbrev: Abbrev{
			{Name: "masses", Text: "{«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ B ⊆ U}"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		B *Expr[Set[A]],
		e *Expr[Real],
		finite, positiveE Fact,
	) {
		finiteInf := a.Unfolded(finite, RadonOuterDef)
		_, near := a.UnpackAs[extended_nonneg_real.ExtendedNonnegReal](
			GroupPremises(
				finiteInf,
				positiveE,
				extended_nonneg_real.InfApproxWithin.At(
					a.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]]("«masses»"), e)),
			"y")
		parts := a.Conjuncts(
			near,
			"y is the mass of an open set around B",
			"within e of the infimum of those masses")
		V, around := a.UnpackAs[Set[A]](parts[0], "V")
		aParts := a.Conjuncts(
			around,
			"V is open",
			"V lies around B",
			"y is the mass of V")
		definition := a.Have(
			"the outer measure of B is the infimum of those masses",
			"radon_outer(T, L, B) = extended_inf(«masses»)",
			Unfold(RadonOuterDef))
		a.Take(V)
		a.Show(
			"V is that open set",
			By(aParts[0], aParts[1], aParts[2], parts[1], definition))
	}),
})}

// CompactInnerApprox — for a Borel set B and a compact set C, the outer
// measure of B ∩ C is at most the supremum of the outer measures of the
// compact subsets of B. The rest C ∖ (B ∩ C) of C has finite outer measure,
// so for e > 0 an open V around it has mass within e of it. The compact set
// K = C ∩ (⋃T ∖ V), which is C ∖ V as C lies in the space, lies in B, and
// B ∩ C, Carathéodory measurable, splits V: the part of B ∩ C in V and the
// rest of C, which lies in V off B ∩ C, have outer measures adding to at
// most that of V, so the part has outer measure at most e. The open V
// splits B ∩ C into that part and K.
var CompactInnerApprox = compactInnerApproxThm{family.Add(registry.ProofEntry{
	Name: "CompactInnerApprox",
	Key:  "prop_e237afcfaa6738b",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀B C:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"B ∈ borel_sets(T)",
			"compact_in(T, C)",
		},
		Conclusion: "radon_outer(T, L, B ∩ C) ≤ «inner»",
		Abbrev: Abbrev{
			{Name: "inner", Text: "extended_sup( " +
				"    {radon_outer(T, L, K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B})"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		B, C *Expr[Set[A]],
		metrizable, locallyCompact, functional, borelB, compactC Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		inSpace := a.Have(
			"C lies in the space",
			"C ⊆ ⋃T",
			By(compactC, compact.CompactInDef))
		borel := a.Conjuncts(
			borel_space.BorelSigmaAlgebra.At(T),
			"the Borel sets are a σ-algebra on the space",
			"holding the open sets")
		borelPart := a.Have(
			"B ∩ C is Borel, C being compact",
			"B ∩ C ∈ borel_sets(T)",
			By(
				borelB,
				GroupPremises(top, hausdorff, compactC, At(borel_space.CompactBorel, T, C)),
				GroupPremises(
					borel[0],
					At(
						sigma_algebra.SigmaFiniteOperations,
						a.TermAs[Set[A]]("⋃T"),
						a.TermAs[Set[Set[A]]]("borel_sets(T)")))))
		measurable := a.Have(
			"so it is Carathéodory measurable",
			"B ∩ C ∈ caratheodory_sets(⋃T, radon_outer(T, L))",
			BySets(
				borelPart,
				GroupPremises(metrizable, locallyCompact, functional, At(BorelCaratheodory, T, L))))
		partSplits := a.Conjuncts(
			a.Unfolded(measurable, caratheodory.CaratheodorySetsDef),
			"B ∩ C lies in the space",
			"and splits every set of the space")
		outerParts := a.Conjuncts(
			a.Unfolded(
				GroupPremises(metrizable, locallyCompact, functional, At(RadonOuterMeasureOn, T, L)),
				outer_measure.OuterMeasureOn),
			"the empty set has outer measure 0",
			"the outer measure is monotone",
			"and countably subadditive")
		rest := a.TermAs[Set[A]]("C ∖ (B ∩ C)")
		restIn := a.Have(
			"the rest of C lies in C",
			"C ∖ (B ∩ C) ⊆ C",
			BySets())
		finiteRest := a.Have(
			"so it has finite outer measure, at most that of the compact C",
			"radon_outer(T, L, C ∖ (B ∩ C)) ≠ extended_infinity",
			By(
				GroupPremises(restIn, inSpace, outerParts[1].At(rest, C)),
				GroupPremises(
					metrizable, locallyCompact, functional, compactC, At(CompactOuterFinite, T, L, C)),
				extended_nonneg_real.LeInfinity,
				extended_nonneg_real.LeAntisym))
		lower := a.Have(
			"each compact subset of B has outer measure at most «inner»",
			"∀E:set(A). compact_in(T, E) ∧ E ⊆ B ⇒ radon_outer(T, L, E) ≤ «inner»",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("E")
				value := b.Have(
					"its outer measure is one of those whose supremum is «inner»",
					"radon_outer(T, L, E) ∈ "+
						"{radon_outer(T, L, K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B}",
					BySets(b.Assume()))
				b.Show(
					"so it lies below the supremum",
					By(value, extended_nonneg_real.SupUpper))
			}))
		approx := a.Have(
			"the outer measure of B ∩ C exceeds «inner» by at most any e > 0",
			"∀e:real. &0 < e ⇒ radon_outer(T, L, B ∩ C) ≤ «inner» + extended_of_real(e)",
			Derive(func(b *Argument) {
				e := b.FixAs[Real]("e")
				positiveE := b.Assume()
				V, around := b.UnpackAs[Set[A]](
					GroupPremises(finiteRest, positiveE, At(OuterApproxWithin, T, L, rest, e)),
					"V")
				vParts := b.Conjuncts(
					around,
					"V is open",
					"V lies around the rest of C",
					"its mass exceeds the outer measure of the rest by at most e")
				closedOut := b.Have(
					"the complement of V is closed",
					"closed_in(T, ⋃T ∖ V)",
					By(vParts[0], topological_space.OpenClosedComplement))
				K := b.TermAs[Set[A]]("C ∩ (⋃T ∖ V)")
				compactK := b.Have(
					"so K = C ∩ (⋃T ∖ V) is compact",
					"compact_in(T, C ∩ (⋃T ∖ V))",
					By(compactC, closedOut, compact.CompactInterClosed))
				inB := b.Have(
					"and lies in B, V holding the rest of C",
					"C ∩ (⋃T ∖ V) ⊆ B",
					BySets(vParts[1]))
				piece := b.Have(
					"so the outer measure of K is at most «inner»",
					"radon_outer(T, L, C ∩ (⋃T ∖ V)) ≤ «inner»",
					By(GroupPremises(compactK, inB, lower.At(K))))
				vSplits := b.Conjuncts(
					b.Unfolded(
						GroupPremises(
							metrizable, locallyCompact, functional, vParts[0], At(OpenCaratheodory, T, L, V)),
						caratheodory.CaratheodorySetsDef),
					"V lies in the space",
					"and splits every set of the space")
				sameK := b.Have(
					"the part of B ∩ C off V is K",
					"(B ∩ C) ∖ V = C ∩ (⋃T ∖ V)",
					BySets(vParts[1], inSpace))
				// The split of B ∩ C by V spells its part in V as (B ∩ C) ∩ V; the
				// split of V by B ∩ C, which bounds that part, spells it V ∩ (B ∩ C).
				sameSide := b.Have(
					"and its part in V is the part of V in B ∩ C",
					"(B ∩ C) ∩ V = V ∩ (B ∩ C)",
					BySets())
				byV := b.Have(
					"V splits B ∩ C into its part in V and K",
					"radon_outer(T, L, B ∩ C) = radon_outer(T, L, V ∩ (B ∩ C)) + radon_outer(T, L, C ∩ (⋃T ∖ V))",
					By(
						Normalized,
						GroupPremises(partSplits[0], vSplits[1].At(b.TermAs[Set[A]]("B ∩ C"))),
						sameK,
						sameSide))
				byPart := b.Have(
					"B ∩ C splits V",
					"radon_outer(T, L, V) = radon_outer(T, L, V ∩ (B ∩ C)) + radon_outer(T, L, V ∖ (B ∩ C))",
					By(GroupPremises(vSplits[0], partSplits[1].At(V))))
				restInV := b.Have(
					"the rest of C lies in V off B ∩ C",
					"C ∖ (B ∩ C) ⊆ V ∖ (B ∩ C)",
					BySets(vParts[1]))
				offInSpace := b.Have(
					"which lies in the space",
					"V ∖ (B ∩ C) ⊆ ⋃T",
					BySets(vSplits[0]))
				restMono := b.Have(
					"so the outer measure of the rest is at most that of V ∖ (B ∩ C)",
					"radon_outer(T, L, C ∖ (B ∩ C)) ≤ radon_outer(T, L, V ∖ (B ∩ C))",
					By(GroupPremises(restInV, offInSpace, outerParts[1].At(rest, b.TermAs[Set[A]]("V ∖ (B ∩ C)")))))
				kMeasure := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C ∩ (⋃T ∖ V))")
				part := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, V ∩ (B ∩ C))")
				restMeasure := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C ∖ (B ∩ C))")
				offMeasure := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, V ∖ (B ∩ C))")
				inner := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«inner»")
				eValue := b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(e)")
				inVBound := b.Have(
					"so the part of B ∩ C in V and the rest of C add to at most the outer measure of V",
					"radon_outer(T, L, V ∩ (B ∩ C)) + radon_outer(T, L, C ∖ (B ∩ C)) ≤ radon_outer(T, L, V)",
					By(
						byPart,
						GroupPremises(
							extended_nonneg_real.LeRefl.At(part),
							restMono,
							extended_nonneg_real.AddLeAdd.At(part, restMeasure, part, offMeasure))))
				vBound := b.Have(
					"which is at most «mass»(V), so at most e beyond the outer measure of the rest",
					"radon_outer(T, L, V) ≤ extended_of_real(e) + radon_outer(T, L, C ∖ (B ∩ C))",
					By(
						GroupPremises(vParts[0], set_order.SubsetRefl.At(V), OuterBelowOpenMass.At(T, L, V, V)),
						vParts[2],
						extended_nonneg_real.AddComm,
						extended_nonneg_real.LeTrans))
				small := b.Have(
					"the rest having finite outer measure, the part of B ∩ C in V has outer measure at most e",
					"radon_outer(T, L, V ∩ (B ∩ C)) ≤ extended_of_real(e)",
					By(inVBound, vBound, finiteRest, extended_nonneg_real.LeTrans, extended_nonneg_real.AddLeCancel))
				b.Show(
					"so the outer measure of B ∩ C is at most e + «inner»",
					byV.Rw(),
					By(
						GroupPremises(piece, small, extended_nonneg_real.AddLeAdd.At(kMeasure, part, inner, eValue)),
						extended_nonneg_real.AddComm.At(part, kMeasure)))
			}))
		a.Show(
			"so it is at most «inner»",
			By(approx, extended_nonneg_real.LeOfLeAddPositive))
	}),
})}

// InnerRegular — on a second-countable, locally compact metrizable space
// the outer measure of a Borel set B is the supremum of the outer measures
// of its compact subsets. Each of those lies below the outer measure of B.
// The space is the union of an increasing sequence of compact sets K(j)
// (countability.LocallyCompactExhaustion), so the Borel sets B ∩ K(j)
// increase to B and their outer measures, each at most the supremum by
// CompactInnerApprox, increase to that of B, the outer measure being a
// measure on the Borel sets.
var InnerRegular = innerRegularThm{family.Add(registry.ProofEntry{
	Name: "InnerRegular",
	Key:  "prop_e88d32e22df5b595",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀B:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"second_countable_space(T)",
			"positive_functional(T, L)",
			"B ∈ borel_sets(T)",
		},
		Conclusion: "radon_outer(T, L, B) = «inner»",
		Abbrev: Abbrev{
			{Name: "inner", Text: "extended_sup( " +
				"    {radon_outer(T, L, K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B})"},
		},
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		B *Expr[Set[A]],
		metrizable, locallyCompact, secondCountable, functional, borelB Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		measure := a.Have(
			"the outer measure is a measure on the Borel sets",
			"measure_on(⋃T, borel_sets(T), radon_outer(T, L))",
			By(metrizable, locallyCompact, functional, At(BorelMeasure, T, L)))
		borel := a.Conjuncts(
			borel_space.BorelSigmaAlgebra.At(T),
			"the Borel sets are a σ-algebra on the space",
			"holding the open sets")
		sigma := a.Conjuncts(
			a.Unfolded(borel[0], sigma_algebra.SigmaAlgebraOnDef),
			"the Borel sets are sets of the space",
			"the space is Borel",
			"the Borel sets are closed under complements in the space",
			"and under countable unions")
		inSpace := a.Have(
			"B lies in the space",
			"B ⊆ ⋃T",
			BySets(borelB, sigma[0]))
		outerParts := a.Conjuncts(
			a.Unfolded(
				GroupPremises(metrizable, locallyCompact, functional, At(RadonOuterMeasureOn, T, L)),
				outer_measure.OuterMeasureOn),
			"the empty set has outer measure 0",
			"the outer measure is monotone",
			"and countably subadditive")
		each := a.Have(
			"each compact subset of B has outer measure at most that of B",
			Statement{
				Binders: "∀y:extended_nonneg_real.",
				Hypotheses: []string{
					"y ∈ {radon_outer(T, L, K):extended_nonneg_real | K:set(A) | compact_in(T, K) ∧ K ⊆ B}",
				},
				Conclusion: "y ≤ radon_outer(T, L, B)",
			},
			Derive(func(b *Argument) {
				b.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
				E, compactE := b.UnpackAs[Set[A]](b.Assume(), "E")
				parts := b.Conjuncts(
					compactE,
					"E is compact",
					"E lies in B",
					"y is the outer measure of E")
				b.Show(
					"the outer measure is monotone",
					By(Normalized, parts[2], GroupPremises(parts[1], inSpace, outerParts[1].At(E, B))))
			}))
		below := a.Have(
			"so «inner» is at most the outer measure of B",
			"«inner» ≤ radon_outer(T, L, B)",
			By(each, extended_nonneg_real.SupLeast))
		_, exhaustion := a.UnpackAs[Fun[Nat, Set[A]]](
			GroupPremises(top, locallyCompact, secondCountable, countability.LocallyCompactExhaustion.At(T)),
			"K")
		kParts := a.Conjuncts(
			exhaustion,
			"each K(j) is compact and lies inside the interior of K(j + 1)",
			"the K(j) cover the space")
		compactK := a.Have(
			"each K(j) is compact",
			"∀j:num. compact_in(T, K(j))",
			By(kParts[0]))
		increasing := a.Have(
			"the K(j) increase",
			"∀j:num. B ∩ K(j) ⊆ B ∩ K(j + 1)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				next := b.TermAs[Set[A]]("K(j + 1)")
				b.Show(
					"K(j) lies inside the interior of K(j + 1), which lies in K(j + 1)",
					BySets(kParts[0].At(j), topological_space.InteriorSubset.At(T, next)))
			}))
		pieces := a.Have(
			"each B ∩ K(j) is Borel, K(j) being compact",
			"∀j:num. B ∩ K(j) ∈ borel_sets(T)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"B and K(j) are Borel",
					By(
						borelB,
						GroupPremises(
							top, hausdorff, compactK.At(j), At(borel_space.CompactBorel, T, b.TermAs[Set[A]]("K(j)"))),
						GroupPremises(
							borel[0],
							At(
								sigma_algebra.SigmaFiniteOperations,
								b.TermAs[Set[A]]("⋃T"),
								b.TermAs[Set[Set[A]]]("borel_sets(T)")))))
			}))
		union := a.Have(
			"the B ∩ K(j) make up B, the K(j) covering the space",
			"⋃image(λj:num. B ∩ K(j), 𝕌) = B",
			BySets(kParts[1], inSpace))
		limit := a.Have(
			"so the outer measure of B is the supremum of theirs",
			"radon_outer(T, L, B) = extended_sup(image(λj:num. radon_outer(T, L, B ∩ K(j)), 𝕌))",
			By(
				union,
				GroupPremises(measure, pieces, increasing, At(measure_space.MeasureContinuousIncreasing,
					a.TermAs[Set[A]]("⋃T"),
					a.TermAs[Set[Set[A]]]("borel_sets(T)"),
					a.TermAs[Fun[Set[A], extended_nonneg_real.ExtendedNonnegReal]]("radon_outer(T, L)"),
					a.TermAs[Fun[Nat, Set[A]]]("λj:num. B ∩ K(j)")))))
		bounded := a.Have(
			"each of which is at most «inner»",
			"∀j:num. radon_outer(T, L, B ∩ K(j)) ≤ «inner»",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"CompactInnerApprox at K(j)",
					By(
						metrizable,
						locallyCompact,
						functional,
						borelB,
						compactK.At(j),
						At(CompactInnerApprox, T, L, B, b.TermAs[Set[A]]("K(j)"))))
			}))
		above := a.Have(
			"so the outer measure of B is at most «inner»",
			"radon_outer(T, L, B) ≤ «inner»",
			limit.Rw(),
			By(bounded, extended_nonneg_real.SupSequenceLeast))
		a.Show(
			"the two bounds meet",
			By(above, below, extended_nonneg_real.LeAntisym))
	}),
})}
