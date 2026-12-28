// mutual_restriction.go — two contexts on the same variables whose truncated terms restrict to each
// other at every positive level have one value at every radius and one cone value.

package cone_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeMutualRestrictionValue — let C and D be contexts on the same variables, and S a finite set
// of the plane holding the sites of the legs of both. If at every positive level the terms of D and
// of C, truncated and grouped at their sites, restrict simultaneously to each other on S, the two
// contexts have one value at every radius and one cone value. A level n of D
// restricts to its level n + 1 (ConeTruncationCut), and that to the level n + 1 of C, so the bodies
// of D restrict to those of C through truncations, and the other way round; then each value is at
// most the other (ConeValueRestriction).
var ConeMutualRestrictionValue = coneMutualRestrictionValueThm{family.Add(registry.ProofEntry{
	Name: "ConeMutualRestrictionValue",
	Key:  "prop_8e62dbc5124a96a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"finite(S)",
			"S ⊆ vec_plane",
			"image(C.site, {j:num | j < C.legs}) ⊆ S",
			"image(D.site, {j:num | j < D.legs}) ⊆ S",
			"∀n:num. " +
				"    0 < n ⇒ mutual_simultaneous_restriction(K, ν, S, cone_assignments(C), «termD»(n), «termC»(n))",
		},
		Conclusion: "(∀r:real. cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) = cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		S *Expr[Set[Fun[Nat, Real]]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC, contextD cone_context.ConeContextFact[on.K],
		arity, variables, finiteS, planeS, sitesC, sitesD, mutual Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		oneIntegral := a.Have(
			"one is integral, ν being the logarithm of an absolute value",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		sameAssignments := a.Have(
			"D has the assignments of C, its variables having C's alphabets",
			"cone_assignments(D) = cone_assignments(C)",
			By(arity, variables, At(cone_value.ConeSameVariables, C, D)))
		toLevels := a.Have(
			"each level n of D is served by the level n + 1 of C",
			"∀n:num. ∃m:num. simultaneous_restriction(K, ν, S, cone_assignments(C), «termD»(n), «termC»(m))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				next := b.TermAs[Nat]("n + 1")
				b.Take(next)
				levels := b.Have(
					"n lies below the positive level n + 1",
					"n ≤ n + 1 ∧ 0 < n + 1",
					ByArith())
				cut := b.Have(
					"D's grouped truncations at n restrict to those at n + 1",
					"simultaneous_restriction(K, ν, S, cone_assignments(C), «termD»(n), «termD»(n + 1))",
					By(
						isField,
						oneIntegral,
						contextD,
						finiteS,
						sitesD,
						levels,
						sameAssignments,
						At(ConeTruncationCut, K, ν, D, S, n, next)))
				atNext := b.Unfolded(
					GroupPremises(levels, mutual.At(next)),
					simultaneous_restriction.MutualSimultaneousRestrictionDef)
				b.Show(
					"and those to C's at n + 1, the truncations of the two restricting to each other there",
					By(cut, atNext, simultaneous_restriction.SimultaneousRestrictionCompose))
			}))
		toC := a.Have(
			"so the bodies of D restrict through truncations to those of C",
			"truncation_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    cone_assignments(C), "+
				"    λx:(num → num). D.body(x), "+
				"    D.site, "+
				"    λx:(num → num). C.body(x), "+
				"    C.site)",
			By(toLevels, truncation_restriction.TruncationRestrictionDef))
		fromLevels := a.Have(
			"each level n of C is served by the level n + 1 of D",
			"∀n:num. ∃m:num. simultaneous_restriction(K, ν, S, cone_assignments(C), «termC»(n), «termD»(m))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				next := b.TermAs[Nat]("n + 1")
				b.Take(next)
				levels := b.Have(
					"n lies below the positive level n + 1",
					"n ≤ n + 1 ∧ 0 < n + 1",
					ByArith())
				cut := b.Have(
					"C's grouped truncations at n restrict to those at n + 1",
					"simultaneous_restriction(K, ν, S, cone_assignments(C), «termC»(n), «termC»(n + 1))",
					By(
						isField,
						oneIntegral,
						contextC,
						finiteS,
						sitesC,
						levels,
						At(ConeTruncationCut, K, ν, C, S, n, next)))
				atNext := b.Unfolded(
					GroupPremises(levels, mutual.At(next)),
					simultaneous_restriction.MutualSimultaneousRestrictionDef)
				b.Show(
					"and those to D's at n + 1, the truncations of the two restricting to each other there",
					By(cut, atNext, simultaneous_restriction.SimultaneousRestrictionCompose))
			}))
		fromC := a.Have(
			"so the bodies of C restrict through truncations to those of D, which has C's assignments",
			"truncation_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    cone_assignments(D), "+
				"    λx:(num → num). C.body(x), "+
				"    C.site, "+
				"    λx:(num → num). D.body(x), "+
				"    D.site)",
			sameAssignments.Rw(),
			By(fromLevels, truncation_restriction.TruncationRestrictionDef))
		variablesBack := a.Have(
			"C has the variables of D",
			"∀i:num. i < D.arity ⇒ C.alphabet(i) = D.alphabet(i) ∧ C.sector(i) = D.sector(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inD := b.Assume()
				b.Show(
					"D's variable i is C's variable i",
					By(inD, arity, variables.At(i)))
			}))
		below := a.Conjuncts(
			a.Have(
				"so the values of D are at most those of C",
				"(∀r:real. cone_rear_value(K, p, D, r) ≤ cone_rear_value(K, p, C, r)) ∧ "+
					"cone_value(K, p, D) ≤ cone_value(K, p, C)",
				By(
					functional,
					contextC,
					contextD,
					arity,
					variables,
					planeS,
					toC,
					ConeValueRestriction.At(K, ν, p, C, D, S))),
			"at every radius",
			"and in the limit")
		above := a.Conjuncts(
			a.Have(
				"and the values of C at most those of D",
				"(∀r:real. cone_rear_value(K, p, C, r) ≤ cone_rear_value(K, p, D, r)) ∧ "+
					"cone_value(K, p, C) ≤ cone_value(K, p, D)",
				By(
					functional,
					contextD,
					contextC,
					arity,
					variablesBack,
					planeS,
					fromC,
					ConeValueRestriction.At(K, ν, p, D, C, S))),
			"at every radius",
			"and in the limit")
		a.Show(
			"so the values are equal, at every radius and in the limit",
			SplitConj(
				Case(
					"at every radius",
					Derive(func(b *Argument) {
						r := b.FixAs[Real]("r")
						b.Show(
							"each is at most the other",
							By(below[0].At(r), above[0].At(r), real_construction.LessEqAntisym))
					})),
				Case(
					"in the limit",
					By(below[1], above[1], real_construction.LessEqAntisym))))
	}),
})}
