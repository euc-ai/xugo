package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitQuotientImage transports the discrepancy of a fragment through a group homomorphism.
// Both factors can be read on the larger sector.
var ProbeLimitQuotientImage = probeLimitQuotientImageThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitQuotientImage",
	Key:  "prop_debed5fb3f4a5c64",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀ψ:(D → num → num). " +
			"∀I J:prod(real, real). " +
			"∀f y:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∈ U",
			"sector_within(J, I)",
			"probe_limit_argument(U, C, X, λi:D. I, f)",
			"probe_limit_argument(U, C, X, λi:D. J, y)",
		},
		Conclusion: "probe_limit_argument(U, C, X, λi:D. I, probe_limit_quotient(X, f, y)) ∧ " +
			"{i:D | «natural»(i)} ∈ U",
		Abbrev: Abbrev{
			{Name: "natural", Text: "λi:D. ∀x:(num → num). " +
				"    x ∈ cone_assignments(C(i)) ⇒ " +
				"    probe_limit_quotient(Y, " +
				"        λi:D. λx:(num → num). ψ(i, f(i, x)), " +
				"        λi:D. λx:(num → num). ψ(i, y(i, x)), " +
				"        i, " +
				"        x) = " +
				"    ψ(i, probe_limit_quotient(X, f, y, i, x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			inverse := ctx.Lemma(Statement{
				Binders:    "∀C:cone_context(A). ∀X:group_ops(num). ∀I J:prod(real, real). ∀y:((num → num) → num).",
				Hypotheses: []string{"group_on(X)", "sector_within(J, I)", "probe_argument(C, X, J, y)"},
				Conclusion: "probe_argument(C, X, I, λx:(num → num). X.inv(y(x)))",
			}, func(
				a *Argument,
				C *Expr[ConeContext[A]],
				X *Expr[GroupOps[Nat]],
				I, J *Expr[Prod[Real, Real]],
				y *Arrow[Fun[Nat, Nat], Nat],
				structure, within, given Fact,
			) {
				parts := a.Conjuncts(
					a.Unfolded(given, cone_probe.ProbeArgumentDef),
					"The denominator depends on the smaller sector",
					"Its values lie in the group")
				local := a.Unfolded(parts[0], cone_context.ConeTypeDef)
				nest := a.Have(
					"Every sector inside J is inside I",
					"∀L:prod(real, real). sector_within(L, J) ⇒ sector_within(L, I)",
					Simp(Fwd(plane_sector.SectorWithinDef)),
					ByArith(a.Unfolded(within, plane_sector.SectorWithinDef)))
				a.Show(
					"Inverting the denominator preserves locality and group membership",
					Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
					SplitConj(
						Case(
							"The variables of I determine the inverse",
							Derive(func(b *Argument) {
								x := b.FixAs[Fun[Nat, Nat]]("x")
								z := b.FixAs[Fun[Nat, Nat]]("z")
								b.Show(
									"The assignments agree on J",
									By(b.Assume(), nest, local.At(x, z)))
							})),
						Case(
							"The inverse stays in the group",
							By(parts[1], group.InvIn.Read(structure)))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				C *Arrow[D, ConeContext[A]],
				X, Y *Arrow[D, GroupOps[Nat]],
				ψ *Arrow2[D, Nat, Nat],
				I, J *Expr[Prod[Real, Real]],
				f, y *Arrow2[D, Fun[Nat, Nat], Nat],
				filter, groups, within, numerator, denominator Fact,
			) {
				pointwise := a.Have(
					"The pointwise quotient is admissible and commutes with ψ",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"group_homomorphism(X(i), Y(i), ψ(i))",
							"probe_argument(C(i), X(i), I, f(i))",
							"probe_argument(C(i), X(i), J, y(i))",
						},
						Conclusion: "probe_argument(C(i), X(i), I, probe_limit_quotient(X, f, y, i)) ∧ «natural»(i)",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[D]("i")
						data := b.Conjuncts(
							b.Assume(),
							"The map preserves the group operations",
							"The numerator is admissible on I",
							"The denominator is admissible on J")
						source := X.Apply(i)
						target := Y.Apply(i)
						hom := b.TermAs[Fun[Nat, Nat]]("ψ(i)")
						top := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)")
						bottom := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("y(i)")
						inv := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X(i).inv(y(i, x))")
						structure := b.Have(
							"The source is a group",
							"group_on(X(i))",
							By(data[0], group_homomorphism.Source.At(source, target, hom)))
						valid := b.Have(
							"The inverse is admissible on the ambient sector",
							"probe_argument(C(i), X(i), I, λx:(num → num). X(i).inv(y(i, x)))",
							By(structure, within, data[2], At(inverse, C.Apply(i), source, I, J, bottom)))
						b.Show(
							"Check the product and its image",
							Simp(Fwd(ProbeLimitQuotientDef)),
							SplitConj(
								Case(
									"Multiply two arguments of type I",
									By(structure, valid, data[1], cone_probe.ProbeArgumentProduct.At(C.Apply(i), source, I, inv, top))),
								Case(
									"Apply the two homomorphism laws on the carrier",
									Derive(func(d *Argument) {
										x := d.FixAs[Fun[Nat, Nat]]("x")
										assigned := d.Assume()
										values := d.Have(
											"Both values lie in the source",
											"f(i, x) ∈ X(i).carrier ∧ y(i, x) ∈ X(i).carrier",
											By(
												assigned,
												d.Unfolded(data[1], cone_probe.ProbeArgumentDef),
												d.Unfolded(data[2], cone_probe.ProbeArgumentDef)))
										d.Show(
											"The image of a quotient is the quotient of the images",
											By(
												data[0],
												structure,
												values,
												group.InvIn.At(source, y.Apply(i, x)),
												group_homomorphism.MapInv.At(source, target, hom, y.Apply(i, x)),
												group_homomorphism.MapMul.At(
													source, target, hom, f.Apply(i, x), d.TermAs[Nat]("X(i).inv(y(i, x))"))))
									}))))
					}))
				valid := a.Have(
					"Intersect the homomorphism and argument conditions",
					"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), I, f(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), J, y(i))} ∈ "+
						"U",
					By(
						filter,
						groups,
						a.Unfolded(numerator, probe_limit.ProbeLimitArgumentDef),
						a.Unfolded(denominator, probe_limit.ProbeLimitArgumentDef),
						ultrafilter.UltraOnDef.At(U)))
				included := a.Have(
					"Both conclusions hold throughout this intersection",
					"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), I, f(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), J, y(i))} ⊆ "+
						"{i:D | probe_argument(C(i), X(i), I, probe_limit_quotient(X, f, y, i))} ∧ "+
						"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), I, f(i))} ∩ "+
						"{i:D | probe_argument(C(i), X(i), J, y(i))} ⊆ "+
						"{i:D | «natural»(i)}",
					BySets(pointwise))
				a.Show(
					"Pass to the filter",
					Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
					By(filter, valid, included, ultrafilter.UltraOnDef.At(U)))
			})
		}),
})}
