package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCorrectionSupply supplies a finite sum of recoded readings at any
// depth at or below every input, provided the sum is an admissible argument.
// The summands may be recoded by any function.
var RawCorrectionSupply = rawCorrectionSupplyThm{family.Add(registry.ProofEntry{
	Name: "RawCorrectionSupply",
	Key:  "prop_361373e1e55b6066",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀s:set(B). " +
			"∀Q Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:(B → D → (num → num) → num). " +
			"∀H:(B → real). " +
			"∀d:real. " +
			"∀τ:(num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"finite(s)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"fst(I) < snd(I)",
			"∀v:B. " +
				"    v ∈ s ⇒ " +
				"    d ≤ H(v) ∧ " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. I, f(v)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Q, I, depth_site(H(v))), f(v))",
			"probe_limit_argument(U, C, λi:D. Y, λi:D. I, «sum»)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), Y, I, depth_site(d)), " +
			"    «sum»)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λi:D. λx:(num → num). module_sum(Y.mul, Y.one, s, λv:B. τ(f(v, i, x)))"},
			{Name: "ports", Text: "λδ:(num → B). λi:D. " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(Y) ∧ " +
				"    finite(Y.carrier) ∧ " +
				"    depth_site(d) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < card(s) ⇒ " +
				"        abelian_group_on(Q) ∧ " +
				"        finite(Q.carrier) ∧ " +
				"        depth_site(H(δ(j))) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(d, k) - depth_site(H(δ(j)), k)) ∈ sector_rear_cone(I)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ «sum»(i, x) ∈ Y.carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ " +
				"        y ∈ cone_assignments(C(i)) ∧ " +
				"        (∀j:num. j < card(s) ⇒ f(δ(j), i, x) = f(δ(j), i, y)) ⇒ " +
				"        «sum»(i, x) = «sum»(i, y))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			rear := ctx.Lemma(Statement{
				Binders:    "∀I:prod(real, real). ∀c h:real.",
				Hypotheses: []string{"c ≤ h"},
				Conclusion: "(λk:num. depth_site(c, k) - depth_site(h, k)) ∈ sector_rear_cone(I)",
			}, func(a *Argument, I *Expr[Prod[Real, Real]], c, h *Expr[Real], lower Fact) {
				displacement := a.Have(
					"The difference of the sites is vertical",
					"(λk:num. depth_site(c, k) - depth_site(h, k)) = depth_site(c - h)",
					Derive(func(b *Argument) {
						b.Do(Funext())
						b.FixAs[Nat]("k")
						b.Show(
							"Subtract the heights in the second coordinate",
							ByArith(plane_sector.DepthSiteDef))
					}))
				nonpositive := a.Have(
					"Every slope reads the same nonpositive difference",
					"∀t:real. dot⟨2⟩(real_add, real_mul, depth_site(c - h), slope_direction(t)) ≤ &0",
					Derive(func(b *Argument) {
						b.FixAs[Real]("t")
						b.Show(
							"The vertical coefficient of the direction is one",
							Simp(
								Fwd(finite_polyhedra.PlaneDotCoordinates),
								Fwd(plane_sector.DepthSiteDef),
								Fwd(plane_sector.SlopeDirectionDef)),
							ByArith(lower))
					}))
				a.Show(
					"The displacement lies in the rear cone throughout the interval",
					displacement.Rw(),
					Unfold(plane_sector.SectorRearConeDef),
					BySets(nonpositive, plane_sector.DepthSiteInPlane))
			})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					s *Expr[Set[B]],
					Q, Y *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					f *Expr[Fun3[B, D, Fun[Nat, Nat], Nat]],
					H *Arrow[B, Real],
					d *Expr[Real],
					τ *Arrow[Nat, Nat],
					system, context, finite, source, finiteSource, target, finiteTarget, width, inputs, output Fact,
				) {
					_, _, listing := a.Unpack2As[Fun[Nat, B], Fun[B, Nat]](
						GroupPremises(finite, num_segment.FiniteListing.At(s)), "δ", "π")
					determined := a.Have(
						"Agreement on the list determines the sum",
						Statement{
							Binders:    "∀i:D. ∀x y:(num → num).",
							Hypotheses: []string{"∀j:num. j < card(s) ⇒ f(δ(j), i, x) = f(δ(j), i, y)"},
							Conclusion: "«sum»(i, x) = «sum»(i, y)",
						},
						Derive(func(b *Argument) {
							b.FixAs[D]("i")
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Fun[Nat, Nat]]("y")
							agree := b.Assume()
							terms := b.Have(
								"Every summand is read at its inverse index",
								"∀v:B. v ∈ s ⇒ τ(f(v, i, x)) = τ(f(v, i, y))",
								Derive(func(c *Argument) {
									c.FixAs[B]("v")
									member := c.Assume()
									c.Show(
										"The entry at π(v) is v",
										By(Normalized, member, listing, agree.At(c.TermAs[Nat]("π(v)"))))
								}))
							b.Show(
								"Sum the equal terms over the original set",
								By(
									terms,
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Nat]]("Y.mul"),
										b.TermAs[Nat]("Y.one"),
										s,
										b.TermAs[Fun[B, Nat]]("λv:B. τ(f(v, i, x))"),
										b.TermAs[Fun[B, Nat]]("λv:B. τ(f(v, i, y))"))))
						}))
					sites := a.Have(
						"The output lies behind every listed site",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < card(s)"},
							Conclusion: "depth_site(H(δ(j))) ∈ vec_plane ∧ " +
								"(λk:num. depth_site(d, k) - depth_site(H(δ(j)), k)) ∈ sector_rear_cone(I)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							inRange := b.Assume()
							height := b.TermAs[Real]("H(δ(j))")
							b.Show(
								"Apply the depth bound to the listed input",
								By(
									inRange,
									listing,
									inputs.At(b.TermAs[B]("δ(j)")),
									plane_sector.DepthSiteInPlane.At(height),
									At(rear, I, d, height)))
						}))
					pointwise := a.Have(
						"Where the sum is admissible the list meets the tap conditions",
						"∀i:D. probe_argument(C(i), Y, I, «sum»(i)) ⇒ «ports»(δ, i)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							valid := b.Assume()
							b.Show(
								"Admissibility places the determined value in the target group",
								By(
									source,
									target,
									finiteSource,
									finiteTarget,
									width,
									sites,
									determined.At(i),
									valid,
									plane_sector.DepthSiteInPlane.At(d),
									cone_probe.ProbeArgumentDef.At(C.Apply(i), Y, I, b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«sum»(i)"))))
						}))
					included := a.Have(
						"The tap conditions hold on the admissible set",
						"{i:D | probe_argument(C(i), Y, I, «sum»(i))} ⊆ {i:D | «ports»(δ, i)}",
						BySets(pointwise))
					large := a.Have(
						"The ultrafilter therefore contains the set of good indices",
						"{i:D | «ports»(δ, i)} ∈ U",
						By(
							a.Unfolded(output, probe_limit.ProbeLimitArgumentDef),
							included,
							system,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							ultrafilter.UltraOnDef.At(U)))
					supplied := a.Have(
						"Each position retains the supply of its original input",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < card(s)"},
							Conclusion: "probe_limit_argument(U, C, λi:D. Q, λi:D. I, f(δ(j))) ∧ " +
								"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), Q, I, depth_site(H(δ(j)))), f(δ(j)))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							inRange := b.Assume()
							b.Show(
								"The listed index belongs to the summation set",
								By(inRange, listing, inputs.At(b.TermAs[B]("δ(j)"))))
						}))
					a.Show(
						"Tap the sum as a function of the supplied list",
						By(
							system,
							context,
							large,
							supplied,
							probe_limit.ProbeLimitTapFunctionSupplied.At(U, K, ν, p, C,
								a.TermAs[Nat]("card(s)"),
								a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. Q"),
								a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"),
								a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
								a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λj:num. depth_site(H(δ(j)))"),
								a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(d)"),
								a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λj:num. f(δ(j), i)"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«sum»"))))
				})
		}),
})}
