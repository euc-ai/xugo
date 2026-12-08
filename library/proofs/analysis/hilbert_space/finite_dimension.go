// finite_dimension.go — two corollaries of Heine–Borel in a complex normed
// space: a finite-dimensional space is Banach, and a finite-dimensional
// submodule, complete in the distance it inherits, is closed.

package hilbert_space

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteDimensionalComplete — a finite-dimensional complex normed space is Banach.
// A Cauchy sequence lies in a closed ball, which is compact by Heine–Borel.
var FiniteDimensionalComplete = finiteDimensionalCompleteThm{family.Add(registry.ProofEntry{
	Name: "FiniteDimensionalComplete",
	Key:  "prop_9c66683f96b5b106",
	Build: family.Theorem(
		NormedSpace.Statement(Statement{
			Hypotheses: []string{"finite_dimensional(complex_ring, M)"},
			Conclusion: "complex_banach_space(M, v)",
			Abbrev: Abbrev{
				{Name: "ball", Text: "closed_ball(M.carrier, norm_distance(M, v), x(0), r)"},
				{Name: "bound", Text: "r + norm_distance(M, v, x(0), M.zero)"},
			},
		}),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			v *Arrow[A, Real],
			norm NormedSpaceFact[on.M],
			finite Fact,
		) {
			carrier := a.TermAs[Set[A]]("M.carrier")
			d := a.TermAs[Fun2[A, A, Real]]("norm_distance(M, v)")
			zero := a.TermAs[A]("M.zero")
			metric := NormMetric.Read(norm)
			moduleOn := readNormed(a, norm).moduleOn
			additive := module.AddGroupOn.Read(moduleOn)

			complete := a.Have(
				"every Cauchy sequence converges for the norm distance",
				"metric_complete(M.carrier, norm_distance(M, v))",
				Unfold(complete_metric.MetricCompleteDef),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, A]]("x")
					cauchy := b.Assume()
					bounded := b.Have(
						"the range of the Cauchy sequence is metrically bounded",
						"metric_bounded(M.carrier, norm_distance(M, v), image(x, 𝕌))",
						By(cauchy, complete_metric.CauchyBounded.Read(metric).At(x)))
					parts := b.Conjuncts(
						b.Unfolded(bounded, metric_space.MetricBoundedDef),
						"the range lies in the module carrier",
						"the distances between terms have an upper bound")
					r, diameter := b.UnpackAs[Real](parts[1], "r")
					first := b.TermAs[A]("x(0)")
					firstIn := b.Have(
						"the first term belongs to the carrier",
						"x(0) ∈ M.carrier",
						BySets(parts[0], set_image.FunInRange.At(x, b.TermAs[Nat]("0"))))
					centre := b.MemberOf[on.M](first, firstIn)
					ball := b.TermAs[Set[A]]("«ball»")
					ballDef := metric_space.ClosedBallDef.At(carrier, d, first, r)
					inBall := b.Have(
						"the ball of radius r around the first term contains every term",
						"∀n:num. x(n) ∈ «ball»",
						BySets(parts[0], diameter, ballDef))
					ballSubset := b.Have(
						"the ball lies in the module carrier",
						"«ball» ⊆ M.carrier",
						BySets(ballDef))
					ballClosed := b.Have(
						"the ball is closed in the norm topology",
						"closed_in(norm_topology(M, v), «ball»)",
						By(NormTopologyDef.At(M, v), metric_space.ClosedBallClosed.Read(metric).At(centre, r)))
					zeroIn := b.Have(
						"the zero vector belongs to the carrier",
						"M.zero ∈ M.carrier",
						By(group.OneIn.Read(additive)))
					origin := b.MemberOf[on.M](zero, zeroIn)
					normBound := b.Have(
						"the radius plus the distance of the centre from zero bounds the norm on the ball",
						"∀y:A. y ∈ «ball» ⇒ v(y) ≤ «bound»",
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							yInBall := c.Assume()
							inCarrier := c.Have(
								"a point of the ball belongs to the carrier",
								"y ∈ M.carrier",
								BySets(yInBall, ballDef))
							point := c.MemberOf[on.M](y, inCarrier)
							near := c.Have(
								"its distance from the centre is at most the radius",
								"norm_distance(M, v, x(0), y) ≤ r",
								BySets(yInBall, ballDef))
							c.Show(
								"bound the distance to zero, which is the norm, by the path through the centre",
								ByArith(
									near,
									moduleOn,
									inCarrier,
									NormDistanceZero.At(M, v, y),
									metric_space.DistSym.Read(metric).At(point, centre),
									metric_space.DistTriangle.Read(metric).At(point, centre, origin)))
						}))
					finiteCarrier := b.Have(
						"restriction to the whole carrier keeps the finite dimension",
						"finite_dimensional(complex_ring, restrict_module(M, M.carrier))",
						By(Normalized, module_record.RestrictModuleCarrier.At(M), finite))
					compact := b.Have(
						"Heine–Borel gives compactness of the closed norm-bounded ball",
						"compact_in(norm_topology(M, v), «ball»)",
						By(
							submodule.CarrierSubmodule.Read(moduleOn),
							finiteCarrier,
							ballSubset,
							ballClosed,
							normBound,
							FiniteDimensionalHeineBorel.Read(norm).At(carrier, ball, b.TermAs[Real]("«bound»"))))
					ballComplete := b.Have(
						"the compact ball is complete in the norm distance",
						"metric_complete(«ball», norm_distance(M, v))",
						By(
							NormTopologyDef.At(M, v),
							compact,
							complete_metric.CompactCompleteTotallyBounded.Read(metric).At(ball)))
					cauchyParts := b.Conjuncts(
						b.Unfolded(cauchy, complete_metric.MetricCauchyDef),
						"the terms lie in the module carrier",
						"the terms get arbitrarily close to one another")
					cauchyInBall := b.Have(
						"the sequence is Cauchy in the ball with the same distance",
						"metric_cauchy(«ball», norm_distance(M, v), x)",
						By(inBall, cauchyParts[1], complete_metric.MetricCauchyDef.At(ball, d, x)))
					l, limit := b.ObtainAs[A](
						"completeness gives a limit in the ball",
						"∃l:A. metric_converges_to(«ball», norm_distance(M, v), x, l)",
						By(ballComplete, cauchyInBall, complete_metric.MetricCompleteDef.At(ball, d)))
					nearLimit := b.Unfolded(limit, complete_metric.MetricConvergesToDef)
					limitInCarrier := b.Have(
						"the limit is a point of the module carrier",
						"l ∈ M.carrier",
						BySets(nearLimit, ballSubset))
					b.Take(l)
					b.Show(
						"the same limit and distances give convergence in the module",
						By(
							limitInCarrier,
							cauchyParts[0],
							nearLimit,
							complete_metric.MetricConvergesToDef.At(carrier, d, x, l)))
				}))
			a.Show(
				"the complete normed space is Banach",
				Unfold(BanachSpace),
				By(norm, complete))
		}),
})}

// FiniteDimensionalClosed — a finite-dimensional submodule of a complex
// normed space is closed because it is complete in the ambient distance.
var FiniteDimensionalClosed = finiteDimensionalClosedThm{family.Add(registry.ProofEntry{
	Name: "FiniteDimensionalClosed",
	Key:  "prop_7747cdd7fdb667b3",
	Build: family.Theorem(
		NormedSpace.Statement(Statement{
			Binders: "∀S:set(A).",
			Hypotheses: []string{
				"submodule(complex_ring, M, S)",
				"finite_dimensional(complex_ring, restrict_module(M, S))",
			},
			Conclusion: "closed_in(norm_topology(M, v), S)",
			Abbrev: Abbrev{
				{Name: "dS", Text: "norm_distance(restrict_module(M, S), v)"},
			},
		}),
		func(
			a *Argument,
			M *Expr[ModuleOps[Complex, A]],
			v *Arrow[A, Real],
			norm NormedSpaceFact[on.M],
			S *Expr[Set[A]],
			subspace, finite Fact,
		) {
			within := a.Have(
				"every vector of S lies in the carrier of M",
				"S ⊆ M.carrier",
				By(submodule.SubmoduleSubset.Read(subspace)))
			inclusion := a.Unfolded(within, set_basic.SubsetDef)

			laws := readNormed(a, norm)
			inherited := a.Have(
				"v is a norm on the submodule with its inherited operations",
				"complex_normed_space(restrict_module(M, S), v)",
				Simp(Fwd(NormedSpace)),
				SplitConjAll(
					Case(
						"the submodule is a complex module under the restricted operations",
						By(subspace, submodule.SubmoduleModuleOn.Read(laws.moduleOn).At(S))),
					Case(
						"the norm stays nonnegative on S",
						By(inclusion, laws.definite)),
					Case(
						"the norm detects the same zero vector",
						By(inclusion, laws.definite)),
					Case(
						"the triangle inequality holds on S",
						By(inclusion, laws.triangle)),
					Case(
						"absolute homogeneity holds on S",
						By(inclusion, laws.homogeneous))))

			banach := a.Have(
				"the finite-dimensional normed submodule is Banach",
				"complex_banach_space(restrict_module(M, S), v)",
				By(
					inherited,
					finite,
					FiniteDimensionalComplete.At(a.TermAs[ModuleOps[Complex, A]]("restrict_module(M, S)"), v)))
			restrictedComplete := a.Have(
				"S is complete in its norm distance",
				"metric_complete(S, «dS»)",
				By(a.Unfolded(banach, BanachSpace)))
			complete := a.Simplified(restrictedComplete, Fwd(NormDistanceRestrict))

			a.Show(
				"a complete subset is closed in the ambient metric topology",
				Simp(Fwd(NormTopologyDef)),
				By(within, complete, complete_metric.CompleteClosed.Read(NormMetric.Read(norm)).At(S)))
		}),
})}
