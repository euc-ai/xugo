// ultra_class_order.go — the order of the classes of real sequences along an
// ultrafilter: total, with the class equality as its symmetric part,
// transitive, and kept by adding a sequence and by scaling by a real number
// that is at least zero.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraClassOrder — the order of classes is total, has the class equality as
// its symmetric part, and is kept by a shift and by a nonnegative scaling:
// the set of indices where a is at most b is large or its complement is,
// and a sequence that is at most another on a large set is below it; the
// tolerance of a class bound is passed through the triangle inequality, a
// shift, or a positive factor, and the set where the bound holds up to the
// new tolerance contains a large set. Transitivity is the chapter's own
// UltraBelowTransitive.
var UltraClassOrder = ultraClassOrderThm{family.Add(registry.ProofEntry{
	Name: "UltraClassOrder",
	Key:  "prop_a019217f39cd7b9a",
	Reading: "Along an ultrafilter the classes of real sequences are totally ordered: " +
		"of two sequences one is below the other, two sequences have one class exactly " +
		"when each is below the other, and the order is transitive and is kept by adding " +
		"a sequence and by multiplying by a fixed real number that is at least zero.",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real). ∀t:real.",
		Hypotheses: []string{
			"ultra_on(U)",
		},
		Conclusion: "(ultra_below(U, a, b) ∨ ultra_below(U, b, a)) ∧ " +
			"(ultra_equal(U, a, b) ⇔ ultra_below(U, a, b) ∧ ultra_below(U, b, a)) ∧ " +
			"(ultra_below(U, a, b) ∧ ultra_below(U, b, c) ⇒ ultra_below(U, a, c)) ∧ " +
			"(ultra_below(U, a, b) ⇒ ultra_below(U, λi:D. a(i) + c(i), λi:D. b(i) + c(i))) ∧ " +
			"(&0 ≤ t ∧ ultra_below(U, a, b) ⇒ ultra_below(U, λi:D. t * a(i), λi:D. t * b(i)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		belowOnLarge := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀a b:(D → real).",
			Hypotheses: []string{
				"ultra_on(U)",
				"{i:D | a(i) ≤ b(i)} ∈ U",
			},
			Conclusion: "ultra_below(U, a, b)",
		}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b *Arrow[D, Real], ultra, large Fact) {
			arg.Show(
				"a lies below b up to every positive tolerance on a large set",
				Unfold(UltraBelowDef),
				Derive(func(d *Argument) {
					d.FixAs[Real]("ε")
					positive := d.Assume()
					pointwise := d.Have(
						"where a is at most b, a lies below b up to ε",
						"∀i:D. a(i) ≤ b(i) ⇒ a(i) < b(i) + ε",
						ByArith(positive))
					d.Show(
						"so the set where a is below b up to ε contains a large set, and is large",
						By(ultra, large, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
				}))
		})

		dichotomy := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(D)). ∀a b:(D → real).",
			Hypotheses: []string{"ultra_on(U)"},
			Conclusion: "ultra_below(U, a, b) ∨ ultra_below(U, b, a)",
		}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b *Arrow[D, Real], ultra Fact) {
			filterLaws := arg.Conjuncts(
				arg.Unfolded(ultra, ultrafilter.UltraOnDef),
				"the empty set is outside the ultrafilter",
				"closure under binary intersections",
				"upward closure",
				"the ultrafilter alternative")
			atMost := arg.TermAs[Set[D]]("{i:D | a(i) ≤ b(i)}")
			arg.Cases(arg.Term("{i:D | a(i) ≤ b(i)} ∈ U"))
			arg.When(
				"a is at most b on a large set",
				func(d *Argument, large Fact) {
					d.Show(
						"so a is below b",
						By(ultra, large, At(belowOnLarge, U, a, b)))
				})
			arg.Otherwise(
				"the set where a is at most b is not large",
				func(d *Argument, notLarge Fact) {
					complement := d.Have(
						"so its complement is large, by the ultrafilter alternative",
						"𝕌 ∖ {i:D | a(i) ≤ b(i)} ∈ U",
						By(notLarge, filterLaws[3].At(atMost)))
					reversed := d.Have(
						"where a is not at most b, b is at most a",
						"∀i:D. ¬(a(i) ≤ b(i)) ⇒ b(i) ≤ a(i)",
						ByArith())
					inside := d.Have(
						"so the complement lies in the set where b is at most a",
						"𝕌 ∖ {i:D | a(i) ≤ b(i)} ⊆ {i:D | b(i) ≤ a(i)}",
						BySets(reversed))
					large := d.Have(
						"which is large with it",
						"{i:D | b(i) ≤ a(i)} ∈ U",
						By(ultra, complement, inside, ultrafilter.UltraOnDef))
					d.Show(
						"so b is below a",
						By(ultra, large, At(belowOnLarge, U, b, a)))
				})
		})

		equalIffBothBelow := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(D)). ∀a b:(D → real).",
			Hypotheses: []string{"ultra_on(U)"},
			Conclusion: "ultra_equal(U, a, b) ⇔ ultra_below(U, a, b) ∧ ultra_below(U, b, a)",
		}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b *Arrow[D, Real], ultra Fact) {
			arg.Iff()
			arg.Forward(
				"a sequence of the class of another is below it and above it",
				func(d *Argument, equal Fact) {
					d.Show(
						"each bound holds up to every positive tolerance on a large set",
						SplitConj(
							Case(
								"a is below b",
								Unfold(UltraBelowDef),
								Derive(func(e *Argument) {
									e.FixAs[Real]("ε")
									positive := e.Assume()
									near := e.Have(
										"a lies within ε of b on a large set",
										"{i:D | |a(i) - b(i)| < ε} ∈ U",
										By(equal, positive, UltraEqualDef))
									pointwise := e.Have(
										"where it does, a lies below b up to ε",
										"∀i:D. |a(i) - b(i)| < ε ⇒ a(i) < b(i) + ε",
										ByArith())
									e.Show(
										"so the set where a is below b up to ε contains a large set, and is large",
										By(ultra, near, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
								})),
							Case(
								"b is below a",
								Unfold(UltraBelowDef),
								Derive(func(e *Argument) {
									e.FixAs[Real]("ε")
									positive := e.Assume()
									near := e.Have(
										"a lies within ε of b on a large set",
										"{i:D | |a(i) - b(i)| < ε} ∈ U",
										By(equal, positive, UltraEqualDef))
									pointwise := e.Have(
										"where it does, b lies below a up to ε",
										"∀i:D. |a(i) - b(i)| < ε ⇒ b(i) < a(i) + ε",
										ByArith())
									e.Show(
										"so the set where b is below a up to ε contains a large set, and is large",
										By(ultra, near, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
								})),
						))
				})
			arg.Backward(
				"two sequences each below the other have one class",
				func(d *Argument, both Fact) {
					bounds := d.Conjuncts(
						both,
						"a is below b",
						"b is below a")
					d.Show(
						"a lies within every positive tolerance of b on a large set",
						Unfold(UltraEqualDef),
						Derive(func(e *Argument) {
							e.FixAs[Real]("ε")
							positive := e.Assume()
							lower := e.Have(
								"a lies below b up to ε on a large set",
								"{i:D | a(i) < b(i) + ε} ∈ U",
								By(bounds[0], positive, UltraBelowDef))
							upper := e.Have(
								"and b below a up to ε on a large set",
								"{i:D | b(i) < a(i) + ε} ∈ U",
								By(bounds[1], positive, UltraBelowDef))
							pointwise := e.Have(
								"where both hold, a lies within ε of b",
								"∀i:D. a(i) < b(i) + ε ∧ b(i) < a(i) + ε ⇒ |a(i) - b(i)| < ε",
								ByArith())
							e.Show(
								"so the set where a is within ε of b holds the common points of two large sets, and is large",
								By(
									ultra,
									lower,
									upper,
									pointwise,
									ultrafilter.UltraLargeOfTwo.At(
										U,
										e.TermAs[Set[D]]("{i:D | a(i) < b(i) + ε}"),
										e.TermAs[Set[D]]("{i:D | b(i) < a(i) + ε}"),
										e.TermAs[Set[D]]("{i:D | |a(i) - b(i)| < ε}"))))
						}))
				})
		})

		shift := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
			Hypotheses: []string{
				"ultra_on(U)",
				"ultra_below(U, a, b)",
			},
			Conclusion: "ultra_below(U, λi:D. a(i) + c(i), λi:D. b(i) + c(i))",
		}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, below Fact) {
			arg.Show(
				"the shifted sequences compare up to every positive tolerance on a large set",
				Unfold(UltraBelowDef),
				Derive(func(d *Argument) {
					d.FixAs[Real]("ε")
					positive := d.Assume()
					large := d.Have(
						"a lies below b up to ε on a large set",
						"{i:D | a(i) < b(i) + ε} ∈ U",
						By(below, positive, UltraBelowDef))
					pointwise := d.Have(
						"adding c(i) to both sides keeps the comparison",
						"∀i:D. a(i) < b(i) + ε ⇒ a(i) + c(i) < b(i) + c(i) + ε",
						ByArith())
					d.Show(
						"so the set where the shifted sequences compare up to ε contains a large set, and is large",
						By(ultra, large, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
				}))
		})

		scale := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀a b:(D → real). ∀t:real.",
			Hypotheses: []string{
				"ultra_on(U)",
				"&0 ≤ t",
				"ultra_below(U, a, b)",
			},
			Conclusion: "ultra_below(U, λi:D. t * a(i), λi:D. t * b(i))",
		}, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			a, b *Arrow[D, Real],
			t *Expr[Real],
			ultra, nonneg, below Fact,
		) {
			arg.Cases(arg.Term("t = &0"))
			arg.When(
				"the factor vanishes",
				func(d *Argument, zero Fact) {
					d.Show(
						"both scaled sequences vanish, so they compare up to every tolerance on any large set",
						Unfold(UltraBelowDef),
						Derive(func(e *Argument) {
							e.FixAs[Real]("ε")
							positive := e.Assume()
							large := e.Have(
								"a lies below b up to ε on a large set",
								"{i:D | a(i) < b(i) + ε} ∈ U",
								By(below, positive, UltraBelowDef))
							pointwise := e.Have(
								"there the scaled sequences, both zero, compare up to ε",
								"∀i:D. a(i) < b(i) + ε ⇒ t * a(i) < t * b(i) + ε",
								ByArith(zero, positive))
							e.Show(
								"so the set where the scaled sequences compare up to ε contains a large set, and is large",
								By(ultra, large, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
						}))
				})
			arg.Otherwise(
				"the factor is positive",
				func(d *Argument, nonzero Fact) {
					positiveFactor := d.Have(
						"a nonzero factor that is at least zero is positive",
						"&0 < t",
						ByArith(nonzero, nonneg))
					d.Show(
						"the scaled sequences compare up to every positive tolerance on a large set",
						Unfold(UltraBelowDef),
						Derive(func(e *Argument) {
							e.FixAs[Real]("ε")
							positive := e.Assume()
							large := e.Have(
								"a lies below b up to ε / t on a large set",
								"{i:D | a(i) < b(i) + ε / t} ∈ U",
								ByArith(below, positive, positiveFactor, At(UltraBelowDef.Inst[D](), U, a, b)))
							pointwise := e.Have(
								"multiplying by t scales the tolerance back to ε",
								"∀i:D. a(i) < b(i) + ε / t ⇒ t * a(i) < t * b(i) + ε",
								ByArith(positiveFactor))
							e.Show(
								"so the set where the scaled sequences compare up to ε contains a large set, and is large",
								By(ultra, large, pointwise, ultrafilter.UltraOnDef, set_basic.SubsetDef))
						}))
				})
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			a, b, c *Arrow[D, Real],
			t *Expr[Real],
			ultra Fact,
		) {
			arg.Show(
				"the five laws of the order of classes",
				SplitConjAll(
					Case(
						"of two sequences one is below the other",
						By(ultra, At(dichotomy, U, a, b))),
					Case(
						"two sequences have one class exactly when each is below the other",
						By(ultra, At(equalIffBothBelow, U, a, b))),
					Case(
						"the order is transitive",
						By(ultra, UltraBelowTransitive.At(U, a, b, c))),
					Case(
						"adding a sequence keeps the order",
						By(ultra, At(shift, U, a, b, c))),
					Case(
						"multiplying by a real number that is at least zero keeps the order",
						By(ultra, At(scale, U, a, b, t))),
				))
		})
	}),
})}
