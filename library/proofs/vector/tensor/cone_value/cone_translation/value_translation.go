package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueTranslation — translating the whole body of a context by a point v of the plane adds to
// its cone value the width of {v} weighed by its variables, cone_width(C, {v}). Gathered at any
// point u of the plane, the context has cone value at most the width of {u} plus the cone value of
// its summed bodies at the origin, one constant for all u (ConeGatheredBound). The legs translated
// by w stand halfway between the legs at twice their sites and all the legs gathered at 2w, so by
// joint convexity (ConeValueConvex) the translate by w exceeds the width of {w} by at most one
// constant. Along the line through 0 and v the cone value of the translate by t·v less t times the
// width of {v} is then convex and bounded above, the width of a point being homogeneous
// (ConeWidthSumScale), hence constant, and its values at 1 and 0 give the rule.
var ConeValueTranslation = coneValueTranslationThm{family.Add(registry.ProofEntry{
	Name: "ConeValueTranslation",
	Key:  "prop_5a950fd9b2846388",
	Reading: "Translating the whole body of a context by v adds to its cone value " +
		"the width of {v} weighed by its variables: the sum over the variables of the " +
		"logarithm of the alphabet's size times the width of {v} in the variable's sector.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"v ∈ vec_plane",
		},
		Conclusion: "cone_value(K, p, cone_translate(C, v)) = cone_value(K, p, C) + cone_width(C, {v})",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A rule of translation bounded by the width is exact: if translating by a point w of the
		// plane raises the cone value by at most the width of {w} plus one constant for all w, the
		// translation by v raises it by exactly the width of {v}. Along the line through 0 and v
		// let g(t) be the cone value of the translate by t·v less t times the width of {v}. The
		// cone value is jointly convex in the sites of the legs and the translates by a mix of two
		// multiples of v are the mix of the two placements, so g is convex; the width of {t·v} is
		// t times the width of {v}, so the bound keeps g below the constant; a convex function on
		// the line bounded above is constant, and g(1) = g(0), the translate by 0·v being the
		// context itself.
		boundedExact := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀v:(num → real).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"v ∈ vec_plane",
				"∃B:real. ∀w:(num → real). " +
					"    w ∈ vec_plane ⇒ cone_value(K, p, cone_translate(C, w)) ≤ cone_width(C, {w}) + B",
			},
			Conclusion: "cone_value(K, p, cone_translate(C, v)) = cone_value(K, p, C) + cone_width(C, {v})",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			v *Arrow[Nat, Real],
			functional Fact,
			context cone_context.ConeContextFact[on.K],
			inPlane, excess Fact,
		) {
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			B, below := a.UnpackAs[Real](excess, "B")
			moved := a.Have(
				"the legs translated by any multiple of v stand in the plane",
				"∀t:real. ∀j:num. j < C.legs ⇒ (λk:num. C.site(j, k) + t * v(k)) ∈ vec_plane",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					j := b.FixAs[Nat]("j")
					leg := b.Assume()
					b.Show(
						"the sum of a point of the plane and a multiple of one",
						By(
							leg,
							inPlane,
							cone_context.ConeLegsInPlane.Read(context).At(j),
							euclidean.PlaneScale.At(t, v),
							euclidean.PlaneAdd.At(
								b.TermAs[Fun[Nat, Real]]("C.site(j)"),
								b.TermAs[Fun[Nat, Real]]("λk:num. t * v(k)"))))
				}))
			g, gDef := a.LetAs[Fun[Real, Real]](
				"g",
				"λt:real. cone_value(K, p, cone_translate(C, λk:num. t * v(k))) - t * cone_width(C, {v})")
			convex := a.Have(
				"g is convex on the line: the legs translated by a mix of "+
					"x·v and y·v are the mix of the two translated placements",
				"real_convex_on(𝕌, g)",
				Simp(Fwd(real_convex.RealConvexOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					y := b.FixAs[Real]("y")
					c := b.FixAs[Real]("c")
					weights := b.Assume()
					mixed := b.Have(
						"the mix at the weight c of the legs translated by "+
							"y·v and by x·v is the legs translated by the mix",
						"(λj:num. λk:num. (&1 - c) * (C.site(j, k) + y * v(k)) + c * (C.site(j, k) + x * v(k))) = "+
							"(λj:num. λk:num. C.site(j, k) + (c * x + (&1 - c) * y) * v(k))",
						Funext(),
						ByArith())
					yv := b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. C.site(j, k) + y * v(k)")
					xv := b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. C.site(j, k) + x * v(k)")
					both := b.Have(
						"both translates place the legs in the plane",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < C.legs"},
							Conclusion: "(λk:num. C.site(j, k) + y * v(k)) ∈ vec_plane ∧ " +
								"(λk:num. C.site(j, k) + x * v(k)) ∈ vec_plane",
						},
						By(moved.At(y), moved.At(x)))
					convexSites := b.Have(
						"the cone value is jointly convex in the sites of the legs",
						"cone_value(K, "+
							"    p, "+
							"    cone_place(C, "+
							"        λj:num. λk:num. "+
							"            (&1 - c) * (C.site(j, k) + y * v(k)) + c * (C.site(j, k) + x * v(k)))) ≤ "+
							"(&1 - c) * cone_value(K, p, cone_place(C, λj:num. λk:num. C.site(j, k) + y * v(k))) + "+
							"c * cone_value(K, p, cone_place(C, λj:num. λk:num. C.site(j, k) + x * v(k)))",
						By(both, weights, context, functional, ConeValueConvex.At(K, ν, p, C, yv, xv, c)))
					placed := b.Have(
						"each placement is a translate, the mix the translate by the mix",
						"cone_value(K, p, cone_translate(C, λk:num. (c * x + (&1 - c) * y) * v(k))) ≤ "+
							"(&1 - c) * cone_value(K, p, cone_translate(C, λk:num. y * v(k))) + "+
							"c * cone_value(K, p, cone_translate(C, λk:num. x * v(k)))",
						By(
							convexSites,
							mixed,
							ConeTranslateDef.At(C, b.TermAs[Fun[Nat, Real]]("λk:num. (c * x + (&1 - c) * y) * v(k)")),
							ConeTranslateDef.At(C, b.TermAs[Fun[Nat, Real]]("λk:num. y * v(k)")),
							ConeTranslateDef.At(C, b.TermAs[Fun[Nat, Real]]("λk:num. x * v(k)"))))
					b.Show(
						"the subtracted multiples of the width of {v} mix alike",
						ByArith(gDef, placed))
				}))
			bounded := a.Have(
				"g is bounded above by B: at t·v, a point of the plane, the "+
					"cone value exceeds t times the width of {v} by at most B",
				"∃B:real. ∀t:real. g(t) ≤ B",
				Witness(B),
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"the bound at the translate by t·v",
						ByArith(
							below.At(b.TermAs[Fun[Nat, Real]]("λk:num. t * v(k)")),
							At(ConeWidthSumScale, K, ν, C, t, v),
							context,
							gDef,
							inPlane,
							euclidean.PlaneScale.At(t, v)))
				}))
			constant := a.Have(
				"a convex function on the line bounded above is constant: g(1) = g(0)",
				"g(&1) = g(&0)",
				By(convex, bounded, real_convex.ConvexBoundedAboveConstant.At(g, one, zero)))
			unmoved := a.Have(
				"the legs translated by 0·v stay at their sites",
				"(λj:num. λk:num. C.site(j, k) + &0 * v(k)) = C.site",
				Funext(),
				ByArith())
			still := a.Have(
				"so translating by 0·v gives the context back",
				"cone_translate(C, λk:num. &0 * v(k)) = C",
				By(unmoved, ConeTranslateDef, cone_context.ConePlaceDef, cone_context.ConeContextData.Ext))
			unit := a.Have(
				"and 1·v is v",
				"(λk:num. &1 * v(k)) = v",
				Funext(),
				ByArith())
			a.Show(
				"g(1) = g(0) says the translate by v exceeds the context by the width of {v}",
				ByArith(still, unit, gDef, constant))
		})

		// A bound on the gathered contexts is a bound on the translates: if gathering all the legs
		// at a point u of the plane gives a cone value at most the width of {u} plus one constant
		// for all u, translating by v raises the cone value by exactly the width of {v}. The legs
		// translated by w stand halfway between the legs at twice their sites and all the legs
		// gathered at 2w, so by joint convexity the cone value of the translate is at most half
		// the value at twice the sites, one number, plus half the value gathered at 2w, which is
		// at most the width of {2w}, twice the width of {w}, plus the constant.
		fromGathered := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C:cone_context(A). " +
				"∀v:(num → real).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, C)",
				"v ∈ vec_plane",
				"∃B:real. ∀u:(num → real). " +
					"    u ∈ vec_plane ⇒ cone_value(K, p, cone_place(C, λj:num. u)) ≤ cone_width(C, {u}) + B",
			},
			Conclusion: "cone_value(K, p, cone_translate(C, v)) = cone_value(K, p, C) + cone_width(C, {v})",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			v *Arrow[Nat, Real],
			functional Fact,
			context cone_context.ConeContextFact[on.K],
			inPlane, gathered Fact,
		) {
			two := a.TermAs[Real]("&2")
			_, belowGathered := a.UnpackAs[Real](gathered, "β")
			doubled := a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. &2 * C.site(j, k)")
			translates := a.Have(
				"translating by a point w of the plane raises the cone "+
					"value by at most the width of {w} and one constant",
				"∃B:real. ∀w:(num → real). "+
					"    w ∈ vec_plane ⇒ cone_value(K, p, cone_translate(C, w)) ≤ cone_width(C, {w}) + B",
				Witness(
					a.TermAs[Real]("(cone_value(K, p, cone_place(C, λj:num. λk:num. &2 * C.site(j, k))) + β) / &2")),
				Derive(func(b *Argument) {
					w := b.FixAs[Fun[Nat, Real]]("w")
					wIn := b.Assume()
					twice := b.TermAs[Fun[Nat, Real]]("λk:num. &2 * w(k)")
					sites := b.Have(
						"twice the sites of the legs and the point 2w lie in the plane",
						"∀j:num. j < C.legs ⇒ (λk:num. &2 * C.site(j, k)) ∈ vec_plane ∧ (λk:num. &2 * w(k)) ∈ vec_plane",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							leg := c.Assume()
							c.Show(
								"a multiple of a point of the plane",
								By(
									leg,
									wIn,
									cone_context.ConeLegsInPlane.Read(context).At(j),
									euclidean.PlaneScale.At(two, c.TermAs[Fun[Nat, Real]]("C.site(j)")),
									euclidean.PlaneScale.At(two, w)))
						}))
					halfway := b.Have(
						"the legs translated by w stand halfway between the "+
							"legs at twice their sites and all the legs at 2w",
						"(λj:num. λk:num. (&1 - &1 / &2) * (&2 * C.site(j, k)) + &1 / &2 * (&2 * w(k))) = "+
							"(λj:num. λk:num. C.site(j, k) + w(k))",
						Funext(),
						ByArith())
					convexSites := b.Have(
						"the cone value is jointly convex in the sites of the legs",
						"cone_value(K, "+
							"    p, "+
							"    cone_place(C, "+
							"        λj:num. λk:num. (&1 - &1 / &2) * (&2 * C.site(j, k)) + &1 / &2 * (&2 * w(k)))) ≤ "+
							"(&1 - &1 / &2) * cone_value(K, p, cone_place(C, λj:num. λk:num. &2 * C.site(j, k))) + "+
							"&1 / &2 * cone_value(K, p, cone_place(C, λj:num. λk:num. &2 * w(k)))",
						By(
							sites,
							context,
							functional,
							ConeValueConvex.At(
								K,
								ν,
								p,
								C,
								doubled,
								b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λk:num. &2 * w(k)"),
								b.TermAs[Real]("&1 / &2"))))
					midpoint := b.Have(
						"so the cone value of the translate by w is at most the mean of the two",
						"cone_value(K, p, cone_translate(C, w)) ≤ "+
							"(&1 - &1 / &2) * cone_value(K, p, cone_place(C, λj:num. λk:num. &2 * C.site(j, k))) + "+
							"&1 / &2 * cone_value(K, p, cone_place(C, λj:num. λk:num. &2 * w(k)))",
						By(halfway, convexSites, ConeTranslateDef.At(C, w)))
					b.Show(
						"gathered at 2w the value is at most the width of {2w}, twice that of {w}, plus β",
						ByArith(
							belowGathered.At(twice),
							At(ConeWidthSumScale, K, ν, C, two, w),
							context,
							midpoint,
							euclidean.PlaneScale.At(two, w),
							wIn))
				}))
			a.Show(
				"and a translation bounded so is exact",
				By(translates, inPlane, context, functional, At(boundedExact, K, ν, p, C, v)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			v *Arrow[Nat, Real],
			functional Fact,
			context cone_context.ConeContextFact[on.K],
			inPlane Fact,
		) {
			gathered := a.Have(
				"gathered at a point u of the plane the cone value is at most the width of {u} and one constant",
				"∃B:real. ∀u:(num → real). "+
					"    u ∈ vec_plane ⇒ cone_value(K, p, cone_place(C, λj:num. u)) ≤ cone_width(C, {u}) + B",
				Witness(a.TermAs[Real]("cone_value(K, p, cone_sum(K, C, λk:num. &0))")),
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					inU := b.Assume()
					b.Show(
						"the summed bodies at the origin bound the excess",
						By(functional, context, inU, At(ConeGatheredBound, K, ν, p, C, u)))
				}))
			a.Show(
				"and a translation bounded so is exact",
				By(functional, context, inPlane, gathered, At(fromGathered, K, ν, p, C, v)))
		})
	}),
})}
