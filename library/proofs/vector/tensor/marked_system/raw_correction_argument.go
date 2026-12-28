package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCorrectionArgument — a finite sum of homomorphic images of probe
// arguments retains their sector. On the intersection of the large sets
// where each argument is valid, the sector determines each summand and
// the sum takes values in the target group.
var RawCorrectionArgument = rawCorrectionArgumentThm{family.Add(registry.ProofEntry{
	Name: "RawCorrectionArgument",
	Key:  "prop_413a24a92b5e1581",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀s:set(B). " +
			"∀Q Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:(B → D → (num → num) → num). " +
			"∀τ:(num → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"finite(s)",
			"abelian_group_on(Y)",
			"group_homomorphism(Q, Y, τ)",
			"∀v:B. v ∈ s ⇒ probe_limit_argument(U, C, λi:D. Q, λi:D. I, f(v))",
		},
		Conclusion: "probe_limit_argument(U, C, λi:D. Y, λi:D. I, «correction»)",
		Abbrev: Abbrev{
			{Name: "correction", Text: "λi:D. λx:(num → num). " +
				"    module_sum(Y.mul, Y.one, s, λv:B. τ(f(v, i, x)))"},
			{Name: "valid", Text: "λv:B. λi:D. probe_argument(C(i), Q, I, f(v, i))"},
			{Name: "common", Text: "{i:D | ∀v:B. v ∈ s ⇒ «valid»(v, i)}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			C *Arrow[D, ConeContext[A]],
			s *Expr[Set[B]],
			Q, Y *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Expr[Fun3[B, D, Fun[Nat, Nat], Nat]],
			τ *Arrow[Nat, Nat],
			ultra, finite, group, hom, inputs Fact,
		) {
			each := a.Unfolded(inputs, probe_limit.ProbeLimitArgumentDef)
			common := a.Have(
				"The arguments are simultaneously valid on a large set",
				"«common» ∈ U",
				BySets(
					finite,
					ultra,
					each,
					ultrafilter.UltraFiniteMeet.At(U, s, a.TermAs[Fun2[B, D, Bool]]("λv:B. {i:D | «valid»(v, i)}"))))
			pointwise := a.Have(
				"At a common index the correction is a probe argument",
				"∀i:D. (∀v:B. v ∈ s ⇒ «valid»(v, i)) ⇒ probe_argument(C(i), Y, I, «correction»(i))",
				Derive(func(b *Argument) {
					b.FixAs[D]("i")
					valid := b.Simplified(b.Assume(), Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
					b.Show(
						"Check sector dependence and the range of the sum",
						Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
						SplitConj(
							Case(
								"The coordinates in the sector determine the sum",
								Derive(func(c *Argument) {
									x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
									agree := c.Assume()
									equal := c.Have(
										"Each summand agrees on the two assignments",
										"∀v:B. v ∈ s ⇒ τ(f(v, i, x)) = τ(f(v, i, y))",
										Derive(func(d *Argument) {
											v := d.FixAs[B]("v")
											input := d.Conjuncts(
												GroupPremises(d.Assume(), valid.At(v)),
												"The sector determines the input",
												"The input takes values in Q")
											d.Show(
												"Apply τ to equal input values",
												By(agree, input[0].At(x, y)))
										}))
									c.Show(
										"Sum the equal terms",
										By(
											equal,
											finite_sum.ModuleSumCongruence.At(
												c.TermAs[Op[Nat]]("Y.mul"),
												c.TermAs[Nat]("Y.one"),
												s,
												c.TermAs[Fun[B, Nat]]("λv:B. τ(f(v, i, x))"),
												c.TermAs[Fun[B, Nat]]("λv:B. τ(f(v, i, y))"))))
								})),
							Case(
								"The sum takes values in Y",
								Derive(func(c *Argument) {
									x := c.FixAs[Fun[Nat, Nat]]("x")
									assigned := c.Assume()
									terms := c.Have(
										"Every summand lies in the target group",
										"∀v:B. v ∈ s ⇒ τ(f(v, i, x)) ∈ Y.carrier",
										Derive(func(d *Argument) {
											v := d.FixAs[B]("v")
											input := d.Conjuncts(
												GroupPremises(d.Assume(), valid.At(v)),
												"The sector determines the input",
												"The input takes values in Q")
											d.Show(
												"The homomorphism sends the input from Q to Y",
												By(
													assigned,
													input[1].At(x),
													group_homomorphism.MapIn.Read(hom).AsFact().At(d.TermAs[Nat]("f(v, i, x)"))))
										}))
									c.Show(
										"The target group is closed under finite sums",
										By(finite, terms, finite_sum.ModuleSumIn.Read(abelian_group.MonoidOn.Read(group))))
								}))))
				}))
			inclusion := a.Have(
				"The validity set of the correction contains the common set",
				"«common» ⊆ {i:D | probe_argument(C(i), Y, I, «correction»(i))}",
				BySets(pointwise))
			a.Show(
				"The validity set is large by upward closure",
				Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
				By(ultra, common, inclusion, ultrafilter.UltraOnDef.At(U)))
		}),
})}
