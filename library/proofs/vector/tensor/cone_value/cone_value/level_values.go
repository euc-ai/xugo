// level_values.go — values that add level by level add in the limit: where from some level on the
// values of the truncations of one context are, at every positive radius, the sums of those of two
// others, so are its values at each radius and its cone value.
//
// Values that agree level by level agree in the limit: where from some level on the values of the
// truncations of two contexts agree at every positive radius, so do their values at each radius and
// their cone values.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueLevelSum — if from the level N on the values at every positive radius of the truncations
// of the context E are the sums of those of C and D, then the value of E at every positive radius
// is the sum of theirs, and so is its cone value. At a radius the values of the levels converge to
// the value at the radius (ConeTruncationLevels), the sum of two convergent sequences converges to
// the sum of the limits, and E's sequence agrees with that sum from N on; the value at the radius
// tends to the cone value as the radius grows (ConeValueLimit), and E's agrees with the sum of C's
// and D's at every positive radius, which tends to the sum of the cone values.
var ConeValueLevelSum = coneValueLevelSumThm{family.Add(registry.ProofEntry{
	Name: "ConeValueLevelSum",
	Key:  "prop_ff02f57ddd62f8c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D E:cone_context(A). " +
			"∀N:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, E)",
			"∀n:num. ∀r:real. " +
				"    N ≤ n ∧ &0 < r ⇒ " +
				"    cone_backed_value(K, p, cone_truncate(K, n, E), r) = " +
				"    cone_backed_value(K, p, cone_truncate(K, n, C), r) + " +
				"    cone_backed_value(K, p, cone_truncate(K, n, D), r)",
		},
		Conclusion: "(∀r:real. " +
			"    &0 < r ⇒ " +
			"    cone_rear_value(K, p, E, r) = cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)) ∧ " +
			"cone_value(K, p, E) = cone_value(K, p, C) + cone_value(K, p, D)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D, E *Expr[ConeContext[A]],
		N *Expr[Nat],
		functional Fact,
		left, right, sum cone_context.ConeContextFact[on.K],
		levels Fact,
	) {
		_, levelsC := a.UnpackAs[Nat](
			GroupPremises(functional, left, ConeTruncationLevels.At(K, ν, p, C)), "N₁")
		_, levelsD := a.UnpackAs[Nat](
			GroupPremises(functional, right, ConeTruncationLevels.At(K, ν, p, D)), "N₂")
		_, levelsE := a.UnpackAs[Nat](
			GroupPremises(functional, sum, ConeTruncationLevels.At(K, ν, p, E)), "N₃")
		convergesC := a.Conjuncts(
			levelsC,
			"C's truncations are contexts",
			"rise",
			"stay below",
			"and converge")[3]
		convergesD := a.Conjuncts(
			levelsD,
			"D's truncations are contexts",
			"rise",
			"stay below",
			"and converge")[3]
		convergesE := a.Conjuncts(
			levelsE,
			"E's truncations are contexts",
			"rise",
			"stay below",
			"and converge")[3]
		rear := a.Have(
			"at a positive radius the value of E is the sum of those of C and D",
			Statement{
				Binders:    "∀r:real.",
				Hypotheses: []string{"&0 < r"},
				Conclusion: "cone_rear_value(K, p, E, r) = " +
					"cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				levelC := b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)")
				levelD := b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, D), r)")
				limitC := b.TermAs[Real]("cone_rear_value(K, p, C, r)")
				limitD := b.TermAs[Real]("cone_rear_value(K, p, D, r)")
				added := b.Have(
					"the sums of the values of the levels of C and D converge to the sum of their values",
					"(λn:num. "+
						"    cone_backed_value(K, p, cone_truncate(K, n, C), r) + "+
						"    cone_backed_value(K, p, cone_truncate(K, n, D), r)) ⟶ "+
						"cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)",
					By(convergesC.At(r), convergesD.At(r), real_sequences.LimitAdd.At(levelC, levelD, limitC, limitD)))
				agreed := b.Have(
					"from N on E's values are those sums, so they converge to the same limit",
					"(λn:num. cone_backed_value(K, p, cone_truncate(K, n, E), r)) ⟶ "+
						"cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)",
					By(
						added,
						positive,
						levels,
						real_sequences.LimitEventuallyEqual.At(
							b.TermAs[Fun[Nat, Real]](
								"λn:num. "+
									"    cone_backed_value(K, p, cone_truncate(K, n, C), r) + "+
									"    cone_backed_value(K, p, cone_truncate(K, n, D), r)"),
							b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, E), r)"),
							b.TermAs[Real]("cone_rear_value(K, p, C, r) + cone_rear_value(K, p, D, r)"),
							N)))
				b.Show(
					"and a sequence has one limit",
					By(agreed, convergesE.At(r), real_sequences.LimitUnique))
			}))
		toC := ConeValueLimit.At(K, ν, p, C)
		toD := ConeValueLimit.At(K, ν, p, D)
		toE := ConeValueLimit.At(K, ν, p, E)
		limitsCD := a.Have(
			"the values of C and D tend to their cone values as the radius grows",
			"(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞) ∧ "+
				"(λr:real. cone_rear_value(K, p, D, r)) ⟶ cone_value(K, p, D) (at +∞)",
			By(functional, left, right, toC, toD))
		closeness := a.Conjuncts(
			a.Unfolded(limitsCD, real_function_limits.RealLimitAtPosInfinityDef),
			"C's values approach its cone value",
			"D's values approach its cone value")
		summed := a.Have(
			"so E's values, their sums at every positive radius, tend to the sum of the cone values",
			"(λr:real. cone_rear_value(K, p, E, r)) ⟶ cone_value(K, p, C) + cone_value(K, p, D) (at +∞)",
			Simp(Fwd(real_function_limits.RealLimitAtPosInfinityDef)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("ε")
				positive := b.Assume()
				half := b.Have(
					"half of ε is positive",
					"&0 < ε / &2",
					ByArith(positive))
				_, nearC := b.UnpackAs[Real](GroupPremises(half, closeness[0].At(b.TermAs[Real]("ε / &2"))), "M₁")
				_, nearD := b.UnpackAs[Real](GroupPremises(half, closeness[1].At(b.TermAs[Real]("ε / &2"))), "M₂")
				b.Take(b.TermAs[Real]("|M₁| + |M₂|"))
				x := b.FixAs[Real]("x")
				beyond := b.Assume()
				past := b.Have(
					"x lies past M₁, past M₂ and past zero",
					"M₁ < x ∧ M₂ < x ∧ &0 < x",
					ByArith(beyond))
				b.Show(
					"at x E's value is the sum of C's and D's, each within ε / 2 of its cone value",
					ByArith(past, rear.At(x), nearC.At(x), nearD.At(x)))
			}))
		value := a.Have(
			"a function has one limit at +∞",
			"cone_value(K, p, E) = cone_value(K, p, C) + cone_value(K, p, D)",
			By(functional, sum, toE, summed, real_function_limits.LimitAtPosInfinityUnique))
		a.Show(
			"the values at each positive radius add, and so do the cone values",
			By(rear, value))
	}),
})}

// ConeValueLevelEqual — if from the level N on the values at every positive
// radius of the truncations of the context D are those of C, then D has the
// value of C at every positive radius, and the cone value of C. At a radius
// the values of the levels converge to the value at the radius
// (ConeTruncationLevels), and D's sequence agrees with C's from N on; the value
// at the radius tends to the cone value as the radius grows (ConeValueLimit),
// and D's agrees with C's at every positive radius.
var ConeValueLevelEqual = coneValueLevelEqualThm{family.Add(registry.ProofEntry{
	Name: "ConeValueLevelEqual",
	Key:  "prop_3353f81b9bcda27",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀N:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀n:num. ∀r:real. " +
				"    N ≤ n ∧ &0 < r ⇒ " +
				"    cone_backed_value(K, p, cone_truncate(K, n, D), r) = " +
				"    cone_backed_value(K, p, cone_truncate(K, n, C), r)",
		},
		Conclusion: "(∀r:real. &0 < r ⇒ cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) = cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		N *Expr[Nat],
		functional Fact,
		old, renewed cone_context.ConeContextFact[on.K],
		levels Fact,
	) {
		_, levelsC := a.UnpackAs[Nat](
			GroupPremises(functional, old, ConeTruncationLevels.At(K, ν, p, C)), "N₁")
		_, levelsD := a.UnpackAs[Nat](
			GroupPremises(functional, renewed, ConeTruncationLevels.At(K, ν, p, D)), "N₂")
		convergesC := a.Conjuncts(
			levelsC,
			"C's truncations are contexts",
			"rise",
			"stay below",
			"and converge")[3]
		convergesD := a.Conjuncts(
			levelsD,
			"D's truncations are contexts",
			"rise",
			"stay below",
			"and converge")[3]
		rear := a.Have(
			"at a positive radius D has the value of C",
			"∀r:real. &0 < r ⇒ cone_rear_value(K, p, D, r) = cone_rear_value(K, p, C, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				agreed := b.Have(
					"from N on D's values of the levels are C's, so they converge to C's value",
					"(λn:num. cone_backed_value(K, p, cone_truncate(K, n, D), r)) ⟶ cone_rear_value(K, p, C, r)",
					By(
						convergesC.At(r),
						positive,
						levels,
						real_sequences.LimitEventuallyEqual.At(
							b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, C), r)"),
							b.TermAs[Fun[Nat, Real]]("λn:num. cone_backed_value(K, p, cone_truncate(K, n, D), r)"),
							b.TermAs[Real]("cone_rear_value(K, p, C, r)"),
							N)))
				b.Show(
					"and a sequence has one limit",
					By(agreed, convergesD.At(r), real_sequences.LimitUnique))
			}))
		toC := ConeValueLimit.At(K, ν, p, C)
		toD := ConeValueLimit.At(K, ν, p, D)
		limitC := a.Have(
			"the values of C tend to its cone value as the radius grows",
			"(λr:real. cone_rear_value(K, p, C, r)) ⟶ cone_value(K, p, C) (at +∞)",
			By(functional, old, toC))
		closeness := a.Unfolded(limitC, real_function_limits.RealLimitAtPosInfinityDef)
		moved := a.Have(
			"so D's values, C's at every positive radius, tend to the cone value of C",
			"(λr:real. cone_rear_value(K, p, D, r)) ⟶ cone_value(K, p, C) (at +∞)",
			Simp(Fwd(real_function_limits.RealLimitAtPosInfinityDef)),
			Derive(func(b *Argument) {
				b.FixAs[Real]("ε")
				positive := b.Assume()
				_, near := b.UnpackAs[Real](GroupPremises(positive, closeness.At(b.TermAs[Real]("ε"))), "M")
				b.Take(b.TermAs[Real]("|M|"))
				x := b.FixAs[Real]("x")
				beyond := b.Assume()
				past := b.Have(
					"x lies past M and past zero",
					"M < x ∧ &0 < x",
					ByArith(beyond))
				b.Show(
					"at x D's value is C's, within ε of the cone value of C",
					By(Normalized, past, rear.At(x), near.At(x)))
			}))
		value := a.Have(
			"a function has one limit at +∞",
			"cone_value(K, p, D) = cone_value(K, p, C)",
			By(functional, renewed, toD, moved, real_function_limits.LimitAtPosInfinityUnique))
		a.Show(
			"the values at each positive radius agree, and so do the cone values",
			By(rear, value))
	}),
})}
