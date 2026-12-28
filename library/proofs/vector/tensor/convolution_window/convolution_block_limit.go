package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/registry"
)

// BlockLimit transfers a price gain d per copy on all sufficiently
// high truncations to a gain of d − a in cone value. The comparison block
// may lose a per copy. Both the block and the copy count may depend on the
// radius, and the source level may depend on the truncation of the block.
var BlockLimit = blockLimitThm{family.Add(registry.ProofEntry{
	Name: "BlockLimit",
	Key:  "prop_e3eeba389c37e9b2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:cone_context(A). " +
			"∀R a d:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, X)",
			"cone_context_on(K, ν, Y)",
			"∀r:real. " +
				"    R ≤ r ∧ &0 < r ⇒ " +
				"    ∃n:num. ∃C:cone_context(A). ∃N:num. " +
				"        0 < n ∧ " +
				"        cone_context_on(K, ν, C) ∧ " +
				"        &n * («rear»(X, r) - a) ≤ «rear»(C, r) ∧ " +
				"        (∀l:num. " +
				"            N ≤ l ⇒ " +
				"            ∃L:num. " +
				"                cone_level(K, «copies»(n), L) ∧ " +
				"                &n * d ≤ «level»(«copies»(n), L, r) - «level»(C, l, r))",
		},
		Conclusion: "d - a ≤ cone_value(K, p, Y) - cone_value(K, p, X)",
		Abbrev: Abbrev{
			{Name: "copies", Text: "λn:num. cone_copies(K, Y, n)"},
			{Name: "rear", Text: "λC:cone_context(A). λr:real. cone_rear_value(K, p, C, r)"},
			{Name: "level", Text: "λC:cone_context(A). λl:num. λr:real. " +
				"    cone_backed_value(K, p, cone_truncate(K, l, C), r)"},
		},
	},
		func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X, Y *Expr[ConeContext[A]],
			R, a, d *Expr[Real],
			functional, input, source, blocks Fact,
		) {
			empty := arg.TermAs[ConeContext[A]]("«copies»(0)")
			zero := arg.Have(
				"The empty product is a context of cone value zero",
				"cone_context_on(K, ν, «copies»(0)) ∧ cone_value(K, p, «copies»(0)) = &0 * cone_value(K, p, Y)",
				By(functional, source, cone_copies.ConeCopiesValue.At(K, ν, p, Y, arg.TermAs[Nat]("0"))))
			bound := arg.Have(
				"At a large radius the empty product contributes at most one extra rear value",
				"∀r:real. |R| < r ⇒ cone_value(K, p, X) + (d - a) ≤ «rear»(Y, r) + «rear»(«copies»(0), r)",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					beyond := b.Assume()
					radius := b.Have(
						"The radius is positive and admits a block",
						"R ≤ r ∧ &0 < r",
						ByArith(beyond))
					n, C, N, data := b.Unpack3As[Nat, ConeContext[A], Nat](
						GroupPremises(radius, blocks.At(r)), "n", "C", "N")
					parts := b.Conjuncts(
						data,
						"There is at least one copy",
						"The comparison block is a context",
						"The block loses at most a per copy",
						"Every sufficiently high block level has a comparison level")
					copies := b.TermAs[ConeContext[A]]("«copies»(n)")
					valid := b.Have(
						"The copies of the source form a context",
						"cone_context_on(K, ν, «copies»(n))",
						By(functional, source, cone_copies.ConeCopiesValue.At(K, ν, p, Y, n)))
					levels := b.Have(
						"All high block levels share a bound independent of their comparison levels",
						"∀l:num. N ≤ l ⇒ «level»(C, l, r) ≤ «rear»(«copies»(n), r) - &n * d",
						Derive(func(c *Argument) {
							l := c.FixAs[Nat]("l")
							high := c.Assume()
							L, comparison := c.UnpackAs[Nat](GroupPremises(high, parts[3].At(l)), "L")
							upper := c.Have(
								"The chosen level contributes to the supremum for the source",
								"«level»(«copies»(n), L, r) ≤ «rear»(«copies»(n), r)",
								By(
									functional,
									valid,
									comparison,
									cone_context.ConeLevelIffNonzero.At(K, ν, copies, L),
									cone_value.ConeLevelValueBelowRear.At(K, ν, p, copies, L, r)))
							c.Show(
								"Subtract the gain on the n copies",
								ByArith(comparison, upper))
						}))
					rear := b.Have(
						"The bound on the tail passes to the full block",
						"«rear»(C, r) ≤ «rear»(«copies»(n), r) - &n * d",
						By(
							functional,
							parts[1],
							levels,
							cone_value.ConeRearValueLevelBound.At(K, ν, p, C, N,
								b.TermAs[Real]("«rear»(«copies»(n), r) - &n * d"), r)))
					sum := b.Have(
						"Separate the term independent of the number of copies",
						"«rear»(«copies»(n), r) = «rear»(«copies»(0), r) + &n * «rear»(Y, r)",
						By(functional, source, radius, cone_copies.ConeCopiesRearValue.At(K, ν, p, Y, r, n)))
					lower := b.Have(
						"The input and empty product dominate their cone values",
						"cone_value(K, p, X) ≤ «rear»(X, r) ∧ cone_value(K, p, «copies»(0)) ≤ «rear»(«copies»(0), r)",
						By(
							functional,
							input,
							zero,
							radius,
							cone_value.ConeValueLimit.At(K, ν, p, X),
							cone_value.ConeValueLimit.At(K, ν, p, empty)))
					b.Show(
						"Dividing by n can only decrease the nonnegative empty product term",
						ByArith(parts[0], parts[2], rear, sum, zero, lower))
				}))
			sourceLimit := arg.TermAs[Real]("cone_value(K, p, Y)")
			emptyLimit := arg.TermAs[Real]("cone_value(K, p, «copies»(0))")
			sumLimit := arg.Have(
				"The source and the empty product tend to their respective cone values",
				"(λr:real. «rear»(Y, r) + «rear»(«copies»(0), r)) ⟶ "+
					"cone_value(K, p, Y) + cone_value(K, p, «copies»(0)) (at +∞)",
				By(
					functional,
					source,
					zero,
					cone_value.ConeValueLimit.At(K, ν, p, Y),
					cone_value.ConeValueLimit.At(K, ν, p, empty),
					real_function_limits.LimitAtPosInfinityAdd.At(
						arg.TermAs[Fun[Real, Real]]("«rear»(Y)"),
						arg.TermAs[Fun[Real, Real]]("«rear»(«copies»(0))"), sourceLimit, emptyLimit)))
			left := arg.TermAs[Real]("cone_value(K, p, X) + (d - a)")
			comparison := arg.Have(
				"Pass the fixed lower bound to the limit in the radius",
				"cone_value(K, p, X) + (d - a) ≤ cone_value(K, p, Y) + cone_value(K, p, «copies»(0))",
				By(
					bound,
					sumLimit,
					real_function_limits.LimitAtPosInfinityConst.At(left),
					real_function_limits.LimitAtPosInfinityLessEq.At(
						arg.TermAs[Fun[Real, Real]]("λr:real. cone_value(K, p, X) + (d - a)"),
						arg.TermAs[Fun[Real, Real]]("λr:real. «rear»(Y, r) + «rear»(«copies»(0), r)"),
						arg.TermAs[Real]("|R|"), left,
						arg.TermAs[Real]("cone_value(K, p, Y) + cone_value(K, p, «copies»(0))"))))
			arg.Show(
				"The empty product now contributes zero",
				ByArith(zero, comparison))
		}),
})}
