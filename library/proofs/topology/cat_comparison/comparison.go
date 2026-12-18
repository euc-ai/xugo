package cat_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_completeness"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CATComparison extends the squared midpoint estimate to all interpolation
// parameters and gives convexity of distance and the four-point bound.
var CATComparison = cATComparisonThm{family.Add(registry.ProofEntry{
	Name: "CATComparison",
	Key:  "prop_69e339d89c28fa3e",
	Reading: "A geodesic metric with the squared midpoint inequality has full quadratic " +
		"comparison, convex distances between interpolants, and the four-point difference bound.",
	Build: family.Sections(Statement{
		Binders: "∀M:set(A). ∀d:(A → A → real).",
		Hypotheses: []string{
			"metric_space(M, d)",
			"«Geodesic»",
			"«Midpoint inequality»",
		},
		Conclusion: "cat_space(M, d) ∧ " +
			"(∀a b x y z w:A. ∀t:real. " +
			"    a ∈ M ∧ " +
			"    b ∈ M ∧ " +
			"    x ∈ M ∧ " +
			"    y ∈ M ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ &1 ∧ " +
			"    metric_interpolant(M, d, a, b, t, w) ∧ " +
			"    metric_interpolant(M, d, x, y, t, z) ⇒ " +
			"    d(w, z) ≤ (&1 - t) * d(a, x) + t * d(b, y)) ∧ " +
			"(∀a b x y:A. " +
			"    a ∈ M ∧ b ∈ M ∧ x ∈ M ∧ y ∈ M ⇒ " +
			"    |d(a, x) ^ 2 + d(b, y) ^ 2 - d(a, y) ^ 2 - d(b, x) ^ 2| ≤ &2 * d(a, b) * d(x, y))",
		Abbrev: Abbrev{
			{Name: "Quadratic", Text: "λρ:(A → A → real). λu v b:A. λr:real. " +
				"    (&1 - r) * ρ(b,u) ^ 2 + r * ρ(b,v) ^ 2 - r * (&1 - r) * ρ(u,v) ^ 2"},
			{Name: "Residual", Text: "λρ:(A → A → real). λu v b p:A. λr:real. " +
				"    ρ(b,p) ^ 2 - «Quadratic»(ρ,u,v,b,r)"},
			{Name: "Diagonal difference", Text: "λρ:(A → A → real). λa b x y:A. " +
				"    ρ(a,y) ^ 2 + ρ(b,x) ^ 2 - ρ(a,x) ^ 2 - ρ(b,y) ^ 2"},
			{Name: "Geodesic", Text: "∀u v:A. ∀r:real. " +
				"    u ∈ M ∧ v ∈ M ∧ &0 ≤ r ∧ r ≤ &1 ⇒ ∃p:A. metric_interpolant(M, d, u, v, r, p)"},
			{Name: "Midpoint inequality", Text: "∀u v p b:A. " +
				"    u ∈ M ∧ v ∈ M ∧ b ∈ M ∧ metric_interpolant(M, d, u, v, &1 / &2, p) ⇒ " +
				"    &4 * d(b, p) ^ 2 ≤ &2 * (d(b, u) ^ 2 + d(b, v) ^ 2) - d(u, v) ^ 2"},
			{Name: "Comparison", Text: "∀u v p b:A. ∀r:real. " +
				"    u ∈ M ∧ v ∈ M ∧ b ∈ M ∧ &0 ≤ r ∧ r ≤ &1 ∧ metric_interpolant(M, d, u, v, r, p) ⇒ " +
				"    d(b, p) ^ 2 ≤ «Quadratic»(d, u, v, b, r)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			reverse := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀x y z:A. ∀t:real.",
				Hypotheses: []string{
					"metric_space(M, d)",
					"x ∈ M",
					"y ∈ M",
					"metric_interpolant(M, d, x, y, t, z)",
				},
				Conclusion: "metric_interpolant(M, d, y, x, &1 - t, z)",
			}, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				x, y, z *Expr[A],
				t *Expr[Real],
				metric, xIn, yIn, interpolant Fact,
			) {
				distances := a.Have(
					"read the original distances",
					"z ∈ M ∧ d(x,z) = t * d(x,y) ∧ d(z,y) = (&1 - t) * d(x,y)",
					By(interpolant, MetricInterpolantDef.At(M, d, x, y, t, z)))
				base := a.Have(
					"reverse the base length",
					"d(y,x) = d(x,y)",
					By(metric, xIn, yIn, metric_space.DistSym.At(M, d, y, x)))
				reversed := a.Have(
					"the two distances exchange their fractions",
					"z ∈ M ∧ d(y,z) = (&1 - t) * d(y,x) ∧ d(z,x) = (&1 - (&1 - t)) * d(y,x)",
					base.Rw(),
					ByArith(
						metric,
						xIn,
						yIn,
						distances,
						metric_space.DistSym.At(M, d, x, z),
						metric_space.DistSym.At(M, d, z, y)))
				a.Show(
					"the reversed base uses the complementary fraction",
					By(reversed, MetricInterpolantDef.At(M, d, y, x, a.TermAs[Real]("&1 - t"), z)))
			})

			// Extend the first half of the base through the given point.
			doubleFromStart := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀x y z w:A. ∀t:real.",
				Hypotheses: []string{
					"metric_space(M, d)",
					"«Geodesic»",
					"«Midpoint inequality»",
					"x ∈ M",
					"y ∈ M",
					"w ∈ M",
					"&0 ≤ t",
					"t ≤ &1 / &2",
					"metric_interpolant(M, d, x, y, t, z)",
				},
				Conclusion: "∃q:A. " +
					"    metric_interpolant(M, d, x, y, &2 * t, q) ∧ " +
					"    &2 * «Residual»(d,x,y,w,z,t) ≤ «Residual»(d,x,y,w,q,&2 * t)",
			}, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				x, y, z, w *Expr[A],
				t *Expr[Real],
				metric, geodesics, midpoint, xIn, yIn, wIn, tNonnegative, firstHalf, interpolant Fact,
			) {
				distances := a.Have(
					"z divides the original base at t",
					"z ∈ M ∧ d(x,z) = t * d(x,y) ∧ d(z,y) = (&1 - t) * d(x,y)",
					By(interpolant, MetricInterpolantDef.At(M, d, x, y, t, z)))
				fraction, fractionDef := a.LetAs[Real]("s", "t / (&1 - t)")
				unit := a.Have(
					"the rescaled fraction lies in the unit interval",
					"&0 ≤ s ∧ s ≤ &1",
					ByArith(tNonnegative, firstHalf, fractionDef))
				somePoint := a.Have(
					"choose a point on the second part of the base",
					"∃q:A. metric_interpolant(M, d, z, y, s, q)",
					By(yIn, distances, unit, geodesics.At(z, y, fraction)))
				q, second := a.UnpackAs[A](somePoint, "q")
				secondDistances := a.Have(
					"read the distances along the second part",
					"q ∈ M ∧ d(z,q) = s * d(z,y) ∧ d(q,y) = (&1 - s) * d(z,y)",
					By(second, MetricInterpolantDef.At(M, d, z, y, fraction, q)))
				newDistances := a.Have(
					"rescaling gives the two distances along the original base",
					"d(z,q) = t * d(x,y) ∧ d(q,y) = (&1 - &2 * t) * d(x,y)",
					Derive(func(b *Argument) {
						parts := b.Conjuncts(
							distances,
							"z lies in the metric space",
							"distance from x",
							"distance to y")
						b.Show(
							"substitute the remaining length of the original base",
							parts[2].Rw(),
							ByArith(firstHalf, fractionDef, secondDistances))
					}))
				upper := a.Have(
					"the detour through z bounds the length from x to q above",
					"d(x,q) ≤ d(x,z) + d(z,q)",
					By(metric, xIn, distances, secondDistances, metric_space.DistTriangle.At(M, d, x, z, q)))
				lower := a.Have(
					"the detour through q bounds the length from x to q below",
					"d(x,y) ≤ d(x,q) + d(q,y)",
					By(metric, xIn, yIn, secondDistances, metric_space.DistTriangle.At(M, d, x, q, y)))
				twice := a.Have(
					"q lies twice as far from x as z",
					"d(x,q) = &2 * t * d(x,y)",
					ByArith(distances, newDistances, upper, lower))
				doubled := a.Have(
					"q is an interpolant at twice the fraction",
					"metric_interpolant(M, d, x, y, &2 * t, q)",
					By(
						secondDistances,
						newDistances,
						twice,
						MetricInterpolantDef.At(M, d, x, y, a.TermAs[Real]("&2 * t"), q)))
				halfPoint := a.Have(
					"z is a midpoint of x and q",
					"metric_interpolant(M, d, x, q, &1 / &2, z)",
					ByArith(
						distances,
						newDistances,
						twice,
						MetricInterpolantDef.At(M, d, x, q, a.TermAs[Real]("&1 / &2"), z)))
				estimate := a.Have(
					"apply the midpoint inequality on the base from x to q",
					"&4 * d(w,z) ^ 2 ≤ &2 * (d(w,x) ^ 2 + d(w,q) ^ 2) - d(x,q) ^ 2",
					By(xIn, wIn, secondDistances, halfPoint, midpoint.At(x, q, z, w)))
				growth := a.Have(
					"the midpoint estimate doubles the residual",
					"&2 * «Residual»(d,x,y,w,z,t) ≤ «Residual»(d,x,y,w,q,&2 * t)",
					twice.Rw(),
					ByArith(estimate))
				a.Take(q)
				a.Show(
					"the doubled fraction supplies the required residual",
					By(doubled, growth))
			})

			doubleResidual := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀x y z w:A. ∀t:real.",
				Hypotheses: []string{
					"metric_space(M, d)",
					"«Geodesic»",
					"«Midpoint inequality»",
					"x ∈ M",
					"y ∈ M",
					"w ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
					"metric_interpolant(M, d, x, y, t, z)",
				},
				Conclusion: "∃v:real. ∃q:A. " +
					"    &0 ≤ v ∧ " +
					"    v ≤ &1 ∧ " +
					"    metric_interpolant(M, d, x, y, v, q) ∧ " +
					"    &2 * «Residual»(d,x,y,w,z,t) ≤ «Residual»(d,x,y,w,q,v)",
			}, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				x, y, z, w *Expr[A],
				t *Expr[Real],
				metric, geodesics, midpoint, xIn, yIn, wIn, tNonnegative, tAtMostOne, interpolant Fact,
			) {
				a.Cases(a.Term("t ≤ &1 / &2"))
				a.When(
					"the fraction lies in the first half",
					func(b *Argument, early Fact) {
						q, growth := b.UnpackAs[A](b.Have(
							"extend the interpolation from its first endpoint",
							"∃q:A. "+
								"    metric_interpolant(M, d, x, y, &2 * t, q) ∧ "+
								"    &2 * «Residual»(d,x,y,w,z,t) ≤ «Residual»(d,x,y,w,q,&2 * t)",
							By(
								metric,
								geodesics,
								midpoint,
								xIn,
								yIn,
								wIn,
								tNonnegative,
								early,
								interpolant,
								At(doubleFromStart, M, d, x, y, z, w, t))), "q")
						unit := b.Have(
							"the doubled fraction lies in the unit interval",
							"&0 ≤ &2 * t ∧ &2 * t ≤ &1",
							ByArith(tNonnegative, early))
						b.Take(b.TermAs[Real]("&2 * t"))
						b.Take(q)
						b.Show(
							"use both the doubled fraction and its interpolant",
							By(unit, growth))
					})
				a.Otherwise(
					"reverse the base when the fraction lies in its second half",
					func(b *Argument, late Fact) {
						r, reflected := b.LetAs[Real]("r", "&1 - t")
						unit := b.Have(
							"the complementary fraction lies in the first half",
							"&0 ≤ r ∧ r ≤ &1 / &2",
							ByArith(tAtMostOne, late, reflected))
						reversed := b.Have(
							"the given point interpolates the reversed base",
							"metric_interpolant(M, d, y, x, r, z)",
							By(Normalized, metric, xIn, yIn, interpolant, reflected, At(reverse, M, d, x, y, z, t)))
						q, growth := b.UnpackAs[A](b.Have(
							"extend along the reversed base",
							"∃q:A. "+
								"    metric_interpolant(M, d, y, x, &2 * r, q) ∧ "+
								"    &2 * «Residual»(d,y,x,w,z,r) ≤ «Residual»(d,y,x,w,q,&2 * r)",
							By(
								metric,
								geodesics,
								midpoint,
								xIn,
								yIn,
								wIn,
								unit,
								reversed,
								At(doubleFromStart, M, d, y, x, z, w, r))), "q")
						point := b.Have(
							"put the new interpolation back in the original direction",
							"metric_interpolant(M, d, x, y, &1 - &2 * r, q)",
							By(metric, xIn, yIn, growth, At(reverse, M, d, y, x, q, b.TermAs[Real]("&2 * r"))))
						parameter := b.Have(
							"the reflected doubled fraction lies in the unit interval",
							"&0 ≤ &1 - &2 * r ∧ &1 - &2 * r ≤ &1",
							ByArith(unit))
						symmetry := b.Have(
							"the base length does not depend on its orientation",
							"d(y,x) = d(x,y)",
							By(metric, xIn, yIn, metric_space.DistSym.At(M, d, y, x)))
						estimate := b.Have(
							"the residual is unchanged by reversing both base and parameter",
							"&2 * «Residual»(d,x,y,w,z,t) ≤ «Residual»(d,x,y,w,q,&1 - &2 * r)",
							symmetry.Rw(),
							ByArith(reflected, growth))
						b.Take(b.TermAs[Real]("&1 - &2 * r"))
						b.Take(q)
						b.Show(
							"use the interpolation in the original orientation",
							reflected.RwRev(),
							By(point, parameter, estimate))
					})
			})

			// The detour through the first endpoint bounds all residuals for these endpoints and probe.
			uniformBound := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀x y z w:A. ∀t:real.",
				Hypotheses: []string{
					"metric_space(M, d)",
					"x ∈ M",
					"y ∈ M",
					"w ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
					"metric_interpolant(M, d, x, y, t, z)",
				},
				Conclusion: "«Residual»(d,x,y,w,z,t) ≤ (d(w,x) + d(x,y)) ^ 2 + d(x,y) ^ 2",
			}, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				x, y, z, w *Expr[A],
				t *Expr[Real],
				metric, xIn, yIn, wIn, tNonnegative, tAtMostOne, interpolant Fact,
			) {
				distances := a.Have(
					"read the two distances from the interpolant",
					"z ∈ M ∧ d(x,z) = t * d(x,y) ∧ d(z,y) = (&1 - t) * d(x,y)",
					By(interpolant, MetricInterpolantDef.At(M, d, x, y, t, z)))
				triangle := a.Have(
					"measure the detour through x",
					"d(w,z) ≤ d(w,x) + d(x,z)",
					By(metric, xIn, wIn, distances, metric_space.DistTriangle.At(M, d, w, x, z)))
				initial := a.Have(
					"the initial part is at most the full base",
					"d(x,z) ≤ d(x,y)",
					ByArith(
						metric,
						xIn,
						yIn,
						tAtMostOne,
						distances,
						metric_space.DistNonneg.At(M, d, x, y),
						real_order_ring.LessEqMulLeft.At(
							a.TermAs[Real]("d(x,y)"), t, a.TermAs[Real]("&1"))))
				detour := a.Have(
					"bound the probe distance by the full detour",
					"d(w,z) ≤ d(w,x) + d(x,y)",
					ByArith(triangle, initial))
				square := a.Have(
					"square the bound on the probe distance",
					"d(w,z) ^ 2 ≤ (d(w,x) + d(x,y)) ^ 2",
					ByArith(
						metric,
						wIn,
						distances,
						detour,
						metric_space.DistNonneg.At(M, d, w, z),
						real_pow.PowMonoBase.At(
							a.TermAs[Real]("d(w,z)"), a.TermAs[Real]("d(w,x) + d(x,y)"), a.TermAs[Nat]("2"))))
				coefficient := a.Have(
					"the base-square coefficient is at most one",
					"t * (&1 - t) ≤ &1",
					ByArith(tNonnegative, tAtMostOne))
				correction := a.Have(
					"the correction is at most the square of the base",
					"t * (&1 - t) * d(x,y) ^ 2 ≤ d(x,y) ^ 2",
					ByArith(
						coefficient,
						real_order_ring.LessEqMulLeft.At(a.TermAs[Real]("d(x,y) ^ 2"),
							a.TermAs[Real]("t * (&1 - t)"), a.TermAs[Real]("&1"))))
				a.Show(
					"the weighted squared distances at the endpoints are nonnegative",
					ByArith(
						tNonnegative,
						tAtMostOne,
						square,
						correction,
						real_construction.LessEqMul.At(a.TermAs[Real]("&1 - t"), a.TermAs[Real]("d(w,x) ^ 2")),
						real_construction.LessEqMul.At(t, a.TermAs[Real]("d(w,y) ^ 2"))))
			})

			// A positive supremum would increase under doubling.
			fullComparison := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀x y z w:A. ∀t:real.",
				Hypotheses: []string{
					"metric_space(M, d)",
					"«Geodesic»",
					"«Midpoint inequality»",
					"x ∈ M",
					"y ∈ M",
					"w ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
					"metric_interpolant(M, d, x, y, t, z)",
				},
				Conclusion: "d(w,z) ^ 2 ≤ «Quadratic»(d,x,y,w,t)",
			}, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				x, y, z, w *Expr[A],
				t *Expr[Real],
				metric, geodesics, midpoint, xIn, yIn, wIn, tNonnegative, tAtMostOne, interpolant Fact,
			) {
				residuals, residualsDef := a.LetAs[Set[Real]]("P",
					"λe:real. ∃r:real. ∃p:A. "+
						"    &0 ≤ r ∧ r ≤ &1 ∧ metric_interpolant(M,d,x,y,r,p) ∧ e = «Residual»(d,x,y,w,p,r)")
				initial := a.Have(
					"the given interpolation contributes one residual",
					"P(«Residual»(d,x,y,w,z,t))",
					residualsDef.Rw(),
					Derive(func(b *Argument) {
						b.Take(t)
						b.Take(z)
						b.Show(
							"use the given parameter and point",
							By(tNonnegative, tAtMostOne, interpolant))
					}))
				inhabited := a.Have(
					"there is at least one residual",
					"∃e:real. P(e)",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("«Residual»(d,x,y,w,z,t)"))
						b.Show(
							"use the given interpolation",
							By(initial))
					}))
				bounded := a.Have(
					"the detour bound applies to every residual",
					"∃c:real. ∀e:real. P(e) ⇒ e ≤ c",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("(d(w,x) + d(x,y)) ^ 2 + d(x,y) ^ 2"))
						b.FixAs[Real]("e")
						member := b.Assume()
						source := b.Have(
							"write the residual using its parameter and point",
							"∃r:real. ∃p:A. &0 ≤ r ∧ r ≤ &1 ∧ metric_interpolant(M,d,x,y,r,p) ∧ e = «Residual»(d,x,y,w,p,r)",
							residualsDef.Rw(),
							By(member))
						r, p, data := b.Unpack2As[Real, A](source, "r", "p")
						b.Show(
							"the uniform detour bound applies at this point",
							ByArith(metric, xIn, yIn, wIn, data, At(uniformBound, M, d, x, y, p, w, r)))
					}))
				_, supremum := a.Unpack(a.Have(
					"take the least upper bound of the residuals",
					"∃h:real. (∀e:real. P(e) ⇒ e ≤ h) ∧ (∀c:real. (∀e:real. P(e) ⇒ e ≤ c) ⇒ h ≤ c)",
					By(inhabited, bounded, real_completeness.RealComplete.At(residuals))), "h")
				bounds := a.Conjuncts(
					supremum,
					"h bounds every residual",
					"h is the least upper bound")
				half := a.Have(
					"half the least upper bound still bounds every residual",
					"∀e:real. P(e) ⇒ e ≤ h / &2",
					Derive(func(b *Argument) {
						b.FixAs[Real]("e")
						member := b.Assume()
						source := b.Have(
							"write the residual using an interpolant",
							"∃r:real. ∃p:A. &0 ≤ r ∧ r ≤ &1 ∧ metric_interpolant(M,d,x,y,r,p) ∧ e = «Residual»(d,x,y,w,p,r)",
							residualsDef.Rw(),
							By(member))
						r, p, data := b.Unpack2As[Real, A](source, "r", "p")
						v, q, doubled := b.Unpack2As[Real, A](b.Have(
							"find a residual at least twice as large",
							"∃v:real. ∃q:A. "+
								"    &0 ≤ v ∧ v ≤ &1 ∧ metric_interpolant(M,d,x,y,v,q) ∧ &2 * e ≤ «Residual»(d,x,y,w,q,v)",
							By(metric, geodesics, midpoint, xIn, yIn, wIn, data, At(doubleResidual, M, d, x, y, p, w, r))),
							"v",
							"q")
						larger := b.Have(
							"the larger residual is among those bounded above",
							"P(«Residual»(d,x,y,w,q,v))",
							residualsDef.Rw(),
							Derive(func(c *Argument) {
								c.Take(v)
								c.Take(q)
								c.Show(
									"use the new parameter and point",
									By(doubled))
							}))
						upper := b.Have(
							"the larger residual is at most the least upper bound",
							"«Residual»(d,x,y,w,q,v) ≤ h",
							By(larger, bounds[0].At(b.TermAs[Real]("«Residual»(d,x,y,w,q,v)"))))
						b.Show(
							"twice the original residual is at most the least upper bound",
							ByArith(upper, doubled))
					}))
				least := a.Have(
					"leastness bounds the supremum by its own half",
					"h ≤ h / &2",
					By(half, bounds[1].At(a.TermAs[Real]("h / &2"))))
				a.Show(
					"the least upper bound is nonpositive, so the given residual is nonpositive",
					ByArith(initial, least, bounds[0].At(a.TermAs[Real]("«Residual»(d,x,y,w,z,t)"))))
			})

			components := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real).",
				Hypotheses: []string{
					"cat_space(M, d)",
				},
				Conclusion: "metric_space(M, d) ∧ «Geodesic» ∧ «Comparison»",
			}, func(a *Argument, M *Expr[Set[A]], d *Arrow2[A, A, Real], cat Fact) {
				a.Show(
					"a CAT space is a geodesic metric space with quadratic comparison",
					By(cat, CatSpaceDef.At(M, d)))
			})

			commonStart := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀a b y w z:A. ∀t:real.",
				Hypotheses: []string{
					"cat_space(M, d)",
					"a ∈ M",
					"b ∈ M",
					"y ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
					"metric_interpolant(M,d,a,b,t,w)",
					"metric_interpolant(M,d,a,y,t,z)",
				},
				Conclusion: "d(w,z) ≤ t * d(b,y)",
			}, func(
				arg *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				a, b, y, w, z *Expr[A],
				t *Expr[Real],
				cat, aIn, bIn, yIn, tNonnegative, tAtMostOne, wInterpolates, zInterpolates Fact,
			) {
				space := arg.Conjuncts(
					GroupPremises(cat, At(components, M, d)),
					"d is a metric on M",
					"every base has an interpolant at every fraction",
					"every interpolant satisfies quadratic comparison")
				metric, compare := space[0], space[2]
				distances := arg.Have(
					"read the distances from w to the endpoints",
					"w ∈ M ∧ d(a,w) = t * d(a,b) ∧ d(w,b) = (&1 - t) * d(a,b)",
					By(wInterpolates, MetricInterpolantDef.At(M, d, a, b, t, w)))
				atZ := arg.Have(
					"compare at z with probe w",
					"d(w,z) ^ 2 ≤ «Quadratic»(d,a,y,w,t)",
					By(aIn, yIn, tNonnegative, tAtMostOne, zInterpolates, distances, compare.At(a, y, z, w, t)))
				atW := arg.Have(
					"compare at w with probe y",
					"d(y,w) ^ 2 ≤ «Quadratic»(d,a,b,y,t)",
					By(aIn, bIn, yIn, tNonnegative, tAtMostOne, wInterpolates, compare.At(a, b, w, y, t)))
				scaled := arg.Have(
					"multiply the second comparison by the parameter",
					"t * d(y,w) ^ 2 ≤ t * «Quadratic»(d,a,b,y,t)",
					By(
						tNonnegative,
						atW,
						real_order_ring.LessEqMulLeft.At(t, arg.TermAs[Real]("d(y,w) ^ 2"),
							arg.TermAs[Real]("«Quadratic»(d,a,b,y,t)"))))
				startW := arg.Have(
					"reverse the distance from w to the start",
					"d(w,a) = d(a,w)",
					By(metric, aIn, distances, metric_space.DistSym.At(M, d, w, a)))
				startY := arg.Have(
					"reverse the distance from y to the start",
					"d(y,a) = d(a,y)",
					By(metric, aIn, yIn, metric_space.DistSym.At(M, d, y, a)))
				between := arg.Have(
					"reverse the distance between the probes",
					"d(w,y) = d(y,w)",
					By(metric, yIn, distances, metric_space.DistSym.At(M, d, w, y)))
				ends := arg.Have(
					"reverse the distance between the endpoints",
					"d(y,b) = d(b,y)",
					By(metric, bIn, yIn, metric_space.DistSym.At(M, d, y, b)))
				squared := arg.Have(
					"the base-square terms cancel in the two comparisons",
					"d(w,z) ^ 2 ≤ (t * d(b,y)) ^ 2",
					Derive(func(b *Argument) {
						parts := b.Conjuncts(
							distances,
							"w lies in the metric space",
							"distance from the start",
							"distance to the end")
						b.Show(
							"substitute the endpoint distance and add the scaled comparisons",
							startW.Rw(),
							startY.Rw(),
							between.Rw(),
							parts[1].Rw(),
							ends.Rw(),
							ByArith(atZ, scaled))
					}))
				nonnegative := arg.Have(
					"the proposed bound is nonnegative",
					"&0 ≤ t * d(b,y)",
					ByArith(
						metric,
						bIn,
						yIn,
						tNonnegative,
						metric_space.DistNonneg.At(M, d, b, y),
						real_construction.LessEqMul.At(t, arg.TermAs[Real]("d(b,y)"))))
				arg.Show(
					"take square roots of the comparison between nonnegative lengths",
					ByArith(
						nonnegative,
						squared,
						real_pow.PowMonoBaseStrict.At(
							arg.TermAs[Real]("t * d(b,y)"), arg.TermAs[Real]("d(w,z)"), arg.TermAs[Nat]("2"))))
			})

			convexDistance := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀a b x y z w:A. ∀t:real.",
				Hypotheses: []string{
					"cat_space(M, d)",
					"a ∈ M",
					"b ∈ M",
					"x ∈ M",
					"y ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
					"metric_interpolant(M,d,a,b,t,w)",
					"metric_interpolant(M,d,x,y,t,z)",
				},
				Conclusion: "d(w,z) ≤ (&1 - t) * d(a,x) + t * d(b,y)",
			}, func(
				arg *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				a, b, x, y, z, w *Expr[A],
				t *Expr[Real],
				cat, aIn, bIn, xIn, yIn, tNonnegative, tAtMostOne, wInterpolates, zInterpolates Fact,
			) {
				space := arg.Conjuncts(
					GroupPremises(cat, At(components, M, d)),
					"d is a metric on M",
					"every base has an interpolant at every fraction",
					"every interpolant satisfies quadratic comparison")
				metric, geodesics := space[0], space[1]
				p, bridge := arg.UnpackAs[A](arg.Have(
					"choose the point at the same fraction on the base from a to y",
					"∃p:A. metric_interpolant(M,d,a,y,t,p)",
					By(aIn, yIn, tNonnegative, tAtMostOne, geodesics.At(a, y, t))), "p")
				fromStart := arg.Have(
					"the two bases starting at a contract the distance between b and y",
					"d(w,p) ≤ t * d(b,y)",
					By(
						cat,
						aIn,
						bIn,
						yIn,
						tNonnegative,
						tAtMostOne,
						wInterpolates,
						bridge,
						At(commonStart, M, d, a, b, y, w, p, t)))
				fromY := arg.Have(
					"reverse the base joining a and y",
					"metric_interpolant(M,d,y,a,&1 - t,p)",
					By(metric, aIn, yIn, bridge, At(reverse, M, d, a, y, p, t)))
				towardX := arg.Have(
					"reverse the base joining x and y",
					"metric_interpolant(M,d,y,x,&1 - t,z)",
					By(metric, xIn, yIn, zInterpolates, At(reverse, M, d, x, y, z, t)))
				parameter := arg.Have(
					"the complementary fraction is in the unit interval",
					"&0 ≤ &1 - t ∧ &1 - t ≤ &1",
					ByArith(tNonnegative, tAtMostOne))
				fromEnd := arg.Have(
					"the reversed bases contract the distance between a and x",
					"d(p,z) ≤ (&1 - t) * d(a,x)",
					By(
						cat,
						aIn,
						xIn,
						yIn,
						parameter,
						fromY,
						towardX,
						At(commonStart, M, d, y, a, x, p, z, arg.TermAs[Real]("&1 - t"))))
				wIn := arg.Have(
					"the first interpolation point lies in the space",
					"w ∈ M",
					By(wInterpolates, MetricInterpolantDef.At(M, d, a, b, t, w)))
				pIn := arg.Have(
					"the bridge point lies in the space",
					"p ∈ M",
					By(bridge, MetricInterpolantDef.At(M, d, a, y, t, p)))
				zIn := arg.Have(
					"the second interpolation point lies in the space",
					"z ∈ M",
					By(zInterpolates, MetricInterpolantDef.At(M, d, x, y, t, z)))
				triangle := arg.Have(
					"apply the triangle inequality through the bridge point",
					"d(w,z) ≤ d(w,p) + d(p,z)",
					By(metric, wIn, pIn, zIn, metric_space.DistTriangle.At(M, d, w, p, z)))
				arg.Show(
					"add the endpoint estimates along the bridge",
					ByArith(triangle, fromStart, fromEnd))
			})

			// Compare the two interpolants and then compare one with both endpoints of the other diagonal.
			weightedDiagonals := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀a b x y:A. ∀t:real.",
				Hypotheses: []string{
					"cat_space(M, d)",
					"a ∈ M",
					"b ∈ M",
					"x ∈ M",
					"y ∈ M",
					"&0 ≤ t",
					"t ≤ &1",
				},
				Conclusion: "t * (&1 - t) * «Diagonal difference»(d,a,b,x,y) ≤ " +
					"(&1 - t) ^ 2 * d(a,b) ^ 2 + t ^ 2 * d(x,y) ^ 2",
			}, func(
				arg *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				a, b, x, y *Expr[A],
				t *Expr[Real],
				cat, aIn, bIn, xIn, yIn, tNonnegative, tAtMostOne Fact,
			) {
				space := arg.Conjuncts(
					GroupPremises(cat, At(components, M, d)),
					"d is a metric on M",
					"every base has an interpolant at every fraction",
					"every interpolant satisfies quadratic comparison")
				metric, geodesics, compare := space[0], space[1], space[2]
				j, first := arg.UnpackAs[A](arg.Have(
					"choose the point at t on the diagonal from a to y",
					"∃j:A. metric_interpolant(M,d,a,y,t,j)",
					By(aIn, yIn, tNonnegative, tAtMostOne, geodesics.At(a, y, t))), "j")
				k, second := arg.UnpackAs[A](arg.Have(
					"choose the point at t on the diagonal from b to x",
					"∃k:A. metric_interpolant(M,d,b,x,t,k)",
					By(bIn, xIn, tNonnegative, tAtMostOne, geodesics.At(b, x, t))), "k")
				kIn := arg.Have(
					"the point on the second diagonal lies in the space",
					"k ∈ M",
					By(second, MetricInterpolantDef.At(M, d, b, x, t, k)))
				between := arg.Have(
					"compare the two diagonal points",
					"d(k,j) ^ 2 ≤ «Quadratic»(d,a,y,k,t)",
					By(aIn, yIn, kIn, tNonnegative, tAtMostOne, first, compare.At(a, y, j, k, t)))
				near := arg.Have(
					"compare the second diagonal point with a",
					"d(a,k) ^ 2 ≤ «Quadratic»(d,b,x,a,t)",
					By(aIn, bIn, xIn, tNonnegative, tAtMostOne, second, compare.At(b, x, k, a, t)))
				far := arg.Have(
					"compare the second diagonal point with y",
					"d(y,k) ^ 2 ≤ «Quadratic»(d,b,x,y,t)",
					By(bIn, xIn, yIn, tNonnegative, tAtMostOne, second, compare.At(b, x, k, y, t)))
				nearScaled := arg.Have(
					"multiply the first endpoint comparison by one minus t",
					"(&1 - t) * d(a,k) ^ 2 ≤ (&1 - t) * «Quadratic»(d,b,x,a,t)",
					ByArith(
						tAtMostOne,
						near,
						real_order_ring.LessEqMulLeft.At(arg.TermAs[Real]("&1 - t"), arg.TermAs[Real]("d(a,k) ^ 2"),
							arg.TermAs[Real]("«Quadratic»(d,b,x,a,t)"))))
				farScaled := arg.Have(
					"multiply the second endpoint comparison by t",
					"t * d(y,k) ^ 2 ≤ t * «Quadratic»(d,b,x,y,t)",
					ByArith(
						tNonnegative,
						far,
						real_order_ring.LessEqMulLeft.At(t, arg.TermAs[Real]("d(y,k) ^ 2"),
							arg.TermAs[Real]("«Quadratic»(d,b,x,y,t)"))))
				toStart := arg.Have(
					"reverse the distance between k and a",
					"d(k,a) = d(a,k)",
					By(metric, aIn, kIn, metric_space.DistSym.At(M, d, k, a)))
				toEnd := arg.Have(
					"reverse the distance between k and y",
					"d(k,y) = d(y,k)",
					By(metric, yIn, kIn, metric_space.DistSym.At(M, d, k, y)))
				xy := arg.Have(
					"read the second base length from x to y",
					"d(y,x) = d(x,y)",
					By(metric, xIn, yIn, metric_space.DistSym.At(M, d, y, x)))
				by := arg.Have(
					"read the edge from b to y in the stated direction",
					"d(y,b) = d(b,y)",
					By(metric, bIn, yIn, metric_space.DistSym.At(M, d, y, b)))
				arg.Show(
					"substitute the endpoint comparisons and use the "+
						"nonnegative squared distance between the diagonals",
					toStart.Rw(),
					toEnd.Rw(),
					xy.Rw(),
					by.Rw(),
					ByArith(between, nearScaled, farScaled, real_pow.PowTwoNonneg.At(arg.TermAs[Real]("d(k,j)"))))
			})

			// Choose the fraction that makes the edge terms add to the product bound.
			signedBound := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀a b x y:A.",
				Hypotheses: []string{
					"cat_space(M, d)",
					"a ∈ M",
					"b ∈ M",
					"x ∈ M",
					"y ∈ M",
				},
				Conclusion: "«Diagonal difference»(d,a,b,x,y) ≤ &2 * d(a,b) * d(x,y)",
			}, func(
				arg *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				a, b, x, y *Expr[A],
				cat, aIn, bIn, xIn, yIn Fact,
			) {
				space := arg.Conjuncts(
					GroupPremises(cat, At(components, M, d)),
					"d is a metric on M",
					"every base has an interpolant at every fraction",
					"every interpolant satisfies quadratic comparison")
				metric := space[0]
				nonzeroFirst := arg.Unless(
					arg.Term("d(a,b) = &0"),
					"a zero first base makes the two endpoints coincide",
					Given(func(c *Argument, zero Fact) {
						same := c.Have(
							"the endpoints coincide",
							"a = b",
							By(metric, aIn, bIn, zero, metric_space.DistZeroIff.At(M, d, a, b)))
						c.Show(
							"the diagonal difference vanishes",
							same.Rw(),
							ByArith(zero))
					}))
				nonzeroSecond := arg.Unless(
					arg.Term("d(x,y) = &0"),
					"a zero second base makes the two endpoints coincide",
					Given(func(c *Argument, zero Fact) {
						same := c.Have(
							"the endpoints coincide",
							"x = y",
							By(metric, xIn, yIn, zero, metric_space.DistZeroIff.At(M, d, x, y)))
						c.Show(
							"the diagonal difference vanishes",
							same.Rw(),
							ByArith(zero))
					}))
				positive := arg.Have(
					"both base lengths are positive",
					"&0 < d(a,b) ∧ &0 < d(x,y)",
					ByArith(
						metric,
						aIn,
						bIn,
						xIn,
						yIn,
						nonzeroFirst,
						nonzeroSecond,
						metric_space.DistNonneg.At(M, d, a, b),
						metric_space.DistNonneg.At(M, d, x, y)))
				t, fraction := arg.LetAs[Real]("t", "d(a,b) / (d(a,b) + d(x,y))")
				unit := arg.Have(
					"the fraction is strictly inside the unit interval",
					"&0 < t ∧ t < &1",
					ByArith(positive, fraction))
				weight := arg.Have(
					"the product of the two weights is positive",
					"&0 < t * (&1 - t)",
					ByArith(unit, real_order_ring.MulPos.At(t, arg.TermAs[Real]("&1 - t"))))
				weighted := arg.Have(
					"apply the weighted comparison at this fraction",
					"t * (&1 - t) * «Diagonal difference»(d,a,b,x,y) ≤ (&1 - t) ^ 2 * d(a,b) ^ 2 + t ^ 2 * d(x,y) ^ 2",
					ByArith(cat, aIn, bIn, xIn, yIn, unit, At(weightedDiagonals, M, d, a, b, x, y, t)))
				balance := arg.Have(
					"at this fraction the two edge terms give the product bound",
					"(&1 - t) ^ 2 * d(a,b) ^ 2 + t ^ 2 * d(x,y) ^ 2 = t * (&1 - t) * (&2 * d(a,b) * d(x,y))",
					ByArith(positive, fraction))
				arg.Show(
					"cancel the positive weight",
					ByArith(weight, weighted, balance))
			})

			absoluteBound := ctx.Lemma(Statement{
				Binders: "∀M:set(A). ∀d:(A → A → real). ∀a b x y:A.",
				Hypotheses: []string{
					"cat_space(M, d)",
					"a ∈ M",
					"b ∈ M",
					"x ∈ M",
					"y ∈ M",
				},
				Conclusion: "|d(a,x) ^ 2 + d(b,y) ^ 2 - d(a,y) ^ 2 - d(b,x) ^ 2| ≤ &2 * d(a,b) * d(x,y)",
			}, func(
				arg *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				a, b, x, y *Expr[A],
				cat, aIn, bIn, xIn, yIn Fact,
			) {
				space := arg.Conjuncts(
					GroupPremises(cat, At(components, M, d)),
					"d is a metric on M",
					"every base has an interpolant at every fraction",
					"every interpolant satisfies quadratic comparison")
				metric := space[0]
				reverseLength := arg.Have(
					"swapping the final two points preserves their distance",
					"d(x,y) = d(y,x)",
					By(metric, xIn, yIn, metric_space.DistSym.At(M, d, x, y)))
				upper := arg.Have(
					"bound the signed difference from above",
					"«Diagonal difference»(d,a,b,y,x) ≤ &2 * d(a,b) * d(x,y)",
					reverseLength.Rw(),
					ByArith(cat, aIn, bIn, xIn, yIn, At(signedBound, M, d, a, b, y, x)))
				lower := arg.Have(
					"bound the negative of the signed difference from above",
					"«Diagonal difference»(d,a,b,x,y) ≤ &2 * d(a,b) * d(x,y)",
					By(cat, aIn, bIn, xIn, yIn, At(signedBound, M, d, a, b, x, y)))
				arg.Show(
					"the two signed estimates give the absolute bound",
					ByArith(
						upper,
						lower,
						real_sgn_abs.AbsBounds.At(
							arg.TermAs[Real]("d(a,x) ^ 2 + d(b,y) ^ 2 - d(a,y) ^ 2 - d(b,x) ^ 2"),
							arg.TermAs[Real]("&2 * d(a,b) * d(x,y)"))))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[Set[A]],
				d *Arrow2[A, A, Real],
				metric, geodesics, midpoint Fact,
			) {
				comparison := a.Have(
					"extend the squared comparison from midpoints to every fraction",
					"«Comparison»",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						z := b.FixAs[A]("z")
						w := b.FixAs[A]("w")
						t := b.FixAs[Real]("t")
						bounds := b.Assume()
						b.Show(
							"apply the uniform residual comparison",
							By(metric, geodesics, midpoint, bounds, At(fullComparison, M, d, x, y, z, w, t)))
					}))
				cat := a.Have(
					"the full comparison gives a CAT space",
					"cat_space(M,d)",
					By(metric, geodesics, comparison, CatSpaceDef.At(M, d)))
				a.Do(SplitConjAll(
					Case(
						"the space is CAT(0)",
						By(cat)),
					Case(
						"distances between interpolants are convex",
						By(cat, At(convexDistance, M, d))),
					Case(
						"the four-point difference is bounded",
						By(cat, At(absoluteBound, M, d))),
				))
			})
		}),
})}
