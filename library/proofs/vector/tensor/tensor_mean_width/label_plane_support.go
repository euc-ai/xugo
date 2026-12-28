// label_plane_support.go — the support function of a finite set in the
// plane: it grows with the set, the support of a union is the larger of
// the two supports, it scales with the direction, and along the circle
// of directions it is continuous.

package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaneSupportMono — the support of a nonempty set in a direction is at most the support of a
// finite set containing it: every point of the smaller set is a point of the larger one, and so
// lies below the larger set's support, which therefore bounds the smaller set's.
var PlaneSupportMono = planeSupportMonoThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportMono",
	Key:  "prop_826469253afb34ae",
	Build: family.Theorem(Statement{
		Binders: "∀A B:set(num → real). ∀u:(num → real).",
		Hypotheses: []string{
			"finite(B)",
			"A ≠ ∅",
			"A ⊆ B",
		},
		Conclusion: "plane_support(A, u) ≤ plane_support(B, u)",
	}, func(
		a *Argument,
		A, B *Expr[Set[Fun[Nat, Real]]],
		u *Arrow[Nat, Real],
		finite, inhabited, inside Fact,
	) {
		a.Show(
			"each point of A lies in B, below the support of B, which therefore bounds the support of A",
			BySets(
				finite,
				inhabited,
				inside,
				finite_polyhedra.PointBelowSupport,
				finite_polyhedra.SupportLeastBound.At(A, u, a.TermAs[Real]("plane_support(B, u)"))))
	}),
})}

// PlaneSupportUnion — the support of the union of two finite nonempty sets is the larger of the
// two supports. Every point of the union lies below one of the two supports, so the support of the
// union is at most their maximum; and each set lies in the union, whose support is at least each.
var PlaneSupportUnion = planeSupportUnionThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportUnion",
	Key:  "prop_5fb4dede484fff8",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(num → real). ∀u:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"finite(T)",
			"T ≠ ∅",
		},
		Conclusion: "plane_support(S ∪ T, u) = max(plane_support(S, u), plane_support(T, u))",
	}, func(
		a *Argument,
		S, T *Expr[Set[Fun[Nat, Real]]],
		u *Arrow[Nat, Real],
		finiteS, inhabitedS, finiteT, inhabitedT Fact,
	) {
		union := a.TermAs[Set[Fun[Nat, Real]]]("S ∪ T")
		supportS := a.TermAs[Real]("plane_support(S, u)")
		supportT := a.TermAs[Real]("plane_support(T, u)")
		finiteUnion := a.Have(
			"the union of two finite sets is finite",
			"finite(S ∪ T)",
			By(finiteS, finiteT, finite_set.FiniteUnion.At(S, T)))
		belowLarger := a.Have(
			"every point of S ∪ T lies below the support of S or of T, so below the larger of the two",
			"∀v:(num → real). v ∈ S ∪ T ⇒ ⟪v, u⟫_2 ≤ max(plane_support(S, u), plane_support(T, u))",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				inUnion := b.Assume()
				b.Show(
					"v lies in S or in T, below that set's support",
					ByArith(
						finiteS,
						finiteT,
						inUnion,
						set_basic.InUnion.At(S, T, v),
						finite_polyhedra.PointBelowSupport.At(S, v, u),
						finite_polyhedra.PointBelowSupport.At(T, v, u),
						real_sup_inf.MaxUpperBound.At(supportS, supportT)))
			}))
		upper := a.Have(
			"so the support of S ∪ T is at most the larger of the two supports",
			"plane_support(S ∪ T, u) ≤ max(plane_support(S, u), plane_support(T, u))",
			BySets(
				inhabitedS,
				belowLarger,
				finite_polyhedra.SupportLeastBound.At(
					union, u, a.TermAs[Real]("max(plane_support(S, u), plane_support(T, u))"))))
		lowerS := a.Have(
			"S lies in S ∪ T, whose support is at least that of S",
			"plane_support(S, u) ≤ plane_support(S ∪ T, u)",
			BySets(finiteUnion, inhabitedS, At(PlaneSupportMono, S, union, u)))
		lowerT := a.Have(
			"and T lies in S ∪ T, whose support is at least that of T",
			"plane_support(T, u) ≤ plane_support(S ∪ T, u)",
			BySets(finiteUnion, inhabitedT, At(PlaneSupportMono, T, union, u)))
		a.Show(
			"the support of the union is at most and at least the larger support",
			ByArith(upper, lowerS, lowerT))
	}),
})}

// PlaneSupportDirectionScale — the support of a finite nonempty set is positively homogeneous in
// the direction: in the direction c·x, c ≥ 0, it is c times the support in the direction x. Each
// dot product with c·x is c times the dot product with x, so the support in c·x is at most c
// times the support in x; and the point attaining the support in x reaches c times it in c·x.
var PlaneSupportDirectionScale = planeSupportDirectionScaleThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportDirectionScale",
	Key:  "prop_92402bbca41fb69c",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(num → real). ∀c:real. ∀x:(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
			"&0 ≤ c",
		},
		Conclusion: "plane_support(S, λk:num. c * x(k)) = c * plane_support(S, x)",
	}, func(
		a *Argument,
		S *Expr[Set[Fun[Nat, Real]]],
		c *Expr[Real],
		x *Arrow[Nat, Real],
		finite, inhabited, nonneg Fact,
	) {
		scaled := a.TermAs[Fun[Nat, Real]]("λk:num. c * x(k)")
		bounded := a.Have(
			"the dot product of a point of S with c·x is c times that with x, at most c times the support",
			"∀v:(num → real). v ∈ S ⇒ ⟪v, λk:num. c * x(k)⟫_2 ≤ c * plane_support(S, x)",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				inS := b.Assume()
				b.Show(
					"v lies below the support in the direction x, and c is not negative",
					ByArith(
						finite,
						nonneg,
						inS,
						finite_polyhedra.PointBelowSupport.At(S, v, x),
						finite_polyhedra.PlaneDotCoordinates.At(v, scaled),
						finite_polyhedra.PlaneDotCoordinates.At(v, x)))
			}))
		upper := a.Have(
			"so the support in the direction c·x is at most c times the support in x",
			"plane_support(S, λk:num. c * x(k)) ≤ c * plane_support(S, x)",
			By(
				inhabited,
				bounded,
				finite_polyhedra.SupportLeastBound.At(S, scaled, a.TermAs[Real]("c * plane_support(S, x)"))))
		w, attained := a.ObtainAs[Fun[Nat, Real]](
			"a point w of S attains the support in the direction x",
			"∃w:(num → real). w ∈ S ∧ plane_support(S, x) = ⟪w, x⟫_2",
			By(finite, inhabited, finite_polyhedra.SupportAttained.At(S, x)))
		stretched := a.Have(
			"in the direction c·x the dot product of w is c times that in the direction x",
			"⟪w, λk:num. c * x(k)⟫_2 = c * ⟪w, x⟫_2",
			ByArith(
				finite_polyhedra.PlaneDotCoordinates.At(w, scaled),
				finite_polyhedra.PlaneDotCoordinates.At(w, x)))
		a.Show(
			"w reaches c times the support in the direction c·x, so the support there is at least that",
			ByArith(finite, upper, attained, stretched, finite_polyhedra.PointBelowSupport.At(S, w, scaled)))
	}),
})}

// PlaneSupportContinuous — along the circle of directions the support of a finite nonempty set
// is continuous. A single point's support is its projection u(0)·cos t + u(1)·sin t, continuous
// as a combination of cosine and sine; a set with one more point is the union of that point and
// the set, whose support is the pointwise maximum of the two supports (PlaneSupportUnion), and
// the maximum of two continuous functions is continuous. Induction over the finite set finishes.
var PlaneSupportContinuous = planeSupportContinuousThm{family.Add(registry.ProofEntry{
	Name: "PlaneSupportContinuous",
	Key:  "prop_630d889360deb94a",
	Build: family.Sections(Statement{
		Binders: "∀S:set(num → real).",
		Hypotheses: []string{
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "real_continuous_on(𝕌, λt:real. plane_support(S, polar_direction(t)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		singleSupport := ctx.Lemma(
			"∀u:(num → real). ∀t:real. «angularSupport»({u}, t) = «projection»(u, t)",
			func(a *Argument, u *Arrow[Nat, Real], t *Expr[Real]) {
				direction := a.TermAs[Fun[Nat, Real]]("polar_direction(t)")
				coordinates := a.Have(
					"the polar direction at t has the coordinates cos t and sin t",
					"polar_direction(t, 0) = cos(t) ∧ polar_direction(t, 1) = sin(t)",
					By(polar_coordinates.PolarDirectionDef))
				a.Show(
					"the support of a single point is its dot product with the "+
						"direction, the sum of the products of the two coordinates",
					ByArith(
						coordinates,
						finite_polyhedra.PointSupport.At(u, direction),
						finite_polyhedra.PlaneDotCoordinates.At(u, direction)))
			})
		continuousProjection := ctx.Lemma(
			"∀u:(num → real). real_continuous_on(𝕌, λt:real. «projection»(u, t))",
			func(a *Argument, u *Arrow[Nat, Real]) {
				line := a.TermAs[Set[Real]]("𝕌")
				cosine := a.TermAs[Fun[Real, Real]]("real_cos")
				sine := a.TermAs[Fun[Real, Real]]("real_sin")
				xc := a.TermAs[Fun[Real, Real]]("λt:real. u(0) * cos(t)")
				ys := a.TermAs[Fun[Real, Real]]("λt:real. u(1) * sin(t)")
				first := a.Have(
					"the first coordinate scales the continuous cosine",
					"real_continuous_on(𝕌, λt:real. u(0) * cos(t))",
					By(
						At(real_continuous.ContinuousOnMul, a.TermAs[Fun[Real, Real]]("λt:real. u(0)"), cosine, line),
						At(real_continuous.ContinuousOnConst, a.TermAs[Real]("u(0)"), line),
						At(real_trigonometry.CosContinuousOn, line)))
				second := a.Have(
					"the second coordinate scales the continuous sine",
					"real_continuous_on(𝕌, λt:real. u(1) * sin(t))",
					By(
						At(real_continuous.ContinuousOnMul, a.TermAs[Fun[Real, Real]]("λt:real. u(1)"), sine, line),
						At(real_continuous.ContinuousOnConst, a.TermAs[Real]("u(1)"), line),
						At(real_trigonometry.SinContinuousOn, line)))
				a.Show(
					"the sum of the two coordinate terms is continuous",
					By(first, second, At(real_continuous.ContinuousOnAdd, xc, ys, line)))
			})
		insertSupport := ctx.Lemma(Statement{
			Binders:    "∀S:set(num → real). ∀u:(num → real). ∀t:real.",
			Hypotheses: []string{"finite(S)"},
			Conclusion: "«angularSupport»(insert(u, S), t) = " +
				"COND(S = ∅, «projection»(u, t), max(«projection»(u, t), «angularSupport»(S, t)))",
		}, func(
			a *Argument,
			S *Expr[Set[Fun[Nat, Real]]],
			u *Arrow[Nat, Real],
			t *Expr[Real],
			finite Fact,
		) {
			a.Cases(a.TermAs[Bool]("S = ∅"))
			a.When(
				"with S empty the new set is the single point u",
				func(b *Argument, empty Fact) {
					b.Show(
						"whose support is the projection of u",
						By(empty, At(singleSupport, u, t)))
				})
			a.Otherwise(
				"with S nonempty the new set is the union of the single point u and S",
				func(b *Argument, nonempty Fact) {
					point := b.Have(
						"the single point is a finite nonempty set, and the new set is its union with S",
						"finite({u}) ∧ {u} ≠ ∅ ∧ insert(u, S) = {u} ∪ S",
						BySets(finite_set.FiniteSing.At(u)))
					b.Show(
						"the support of a union is the larger of the two supports, the single point's the projection of u",
						By(
							finite,
							nonempty,
							point,
							At(singleSupport, u, t),
							PlaneSupportUnion.At(
								b.TermAs[Set[Fun[Nat, Real]]]("{u}"), S, b.TermAs[Fun[Nat, Real]]("polar_direction(t)"))))
				})
		})

		return ctx.Theorem(headline, func(a *Argument, S *Expr[Set[Fun[Nat, Real]]], given Fact) {
			data := a.Conjuncts(
				given,
				"S has finitely many points",
				"and at least one")
			property := a.TermAs[Set[Set[Fun[Nat, Real]]]](
				"λU:set(num → real). U ≠ ∅ ⇒ real_continuous_on(𝕌, λt:real. «angularSupport»(U, t))")
			a.Show(
				"by induction on the finite set, one point added at a time",
				ByInduction(At(finite_set.FiniteInductStrong.Inst[Fun[Nat, Real]](), property), data[0], data[1],
					Case(
						"for the empty set there is nothing to show",
						Basic()),
					Case(
						"with one more point the support is a single projection or a pointwise maximum",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							s := b.FixAs[Set[Fun[Nat, Real]]]("s")
							previous := b.Assume()
							b.Assume()
							line := b.TermAs[Set[Real]]("𝕌")
							proj := b.TermAs[Fun[Real, Real]]("λt:real. «projection»(x, t)")
							next := b.TermAs[Fun[Real, Real]]("λt:real. «angularSupport»(insert(x, s), t)")
							b.Cases(b.TermAs[Bool]("s = ∅"))
							b.When(
								"a single point has its own projection as support",
								func(c *Argument, empty Fact) {
									agrees := c.Have(
										"the inserted support equals the projection at each angle",
										"∀t:real. t ∈ 𝕌 ⇒ «projection»(x, t) = «angularSupport»(insert(x, s), t)",
										Derive(func(d *Argument) {
											t := d.FixAs[Real]("t")
											d.Assume()
											d.Show(
												"over the empty set the formula is the new point's projection",
												By(empty, previous, At(insertSupport, s, x, t)))
										}))
									c.Show(
										"the projection of a single point is continuous",
										By(
											agrees,
											At(continuousProjection, x),
											At(real_continuous.ContinuousOnCongruence, line, proj, next)))
								})
							b.Otherwise(
								"a further point takes the maximum with the support so far",
								func(c *Argument, nonempty Fact) {
									agrees := c.Have(
										"after insertion, each angle reads the larger support value",
										Statement{
											Binders: "∀t:real.", Hypotheses: []string{"t ∈ 𝕌"},
											Conclusion: "max(«projection»(x, t), «angularSupport»(s, t)) = «angularSupport»(insert(x, s), t)",
										},
										Derive(func(d *Argument) {
											t := d.FixAs[Real]("t")
											d.Assume()
											d.Show(
												"over a nonempty set the formula is the maximum",
												By(nonempty, previous, At(insertSupport, s, x, t)))
										}))
									oldContinuous := c.Have(
										"the induction hypothesis gives continuity of the old support",
										"real_continuous_on(𝕌, λt:real. «angularSupport»(s, t))",
										By(nonempty, previous))
									maximum := c.TermAs[Fun[Real, Real]]("λt:real. max(«projection»(x, t), «angularSupport»(s, t))")
									old := c.TermAs[Fun[Real, Real]]("λt:real. «angularSupport»(s, t)")
									maxContinuous := c.Have(
										"the pointwise maximum is continuous",
										"real_continuous_on(𝕌, λt:real. max(«projection»(x, t), «angularSupport»(s, t)))",
										By(oldContinuous, At(continuousProjection, x), real_continuous.ContinuousOnMax.At(proj, old, line)))
									c.Show(
										"and the new support is that maximum at each angle",
										By(maxContinuous, agrees, At(real_continuous.ContinuousOnCongruence, line, maximum, next)))
								})
						}))))
		})
	}),
})}
