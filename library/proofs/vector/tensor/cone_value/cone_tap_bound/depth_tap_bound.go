// depth_tap_bound.go — the cost of reading a finite alphabet at a new depth.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeEntropyLogCard — the entropy of a value is bounded by the logarithm
// of the size of any finite alphabet Q containing its range. Sum the
// tangent bound for −p log p at p = 1/|Q| over the attained values.
var ConeEntropyLogCard = coneEntropyLogCardThm{family.Add(registry.ProofEntry{
	Name: "ConeEntropyLogCard",
	Key:  "prop_ecfcd80814f55780",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀f:((num → num) → num). ∀Q:set(num).",
		Hypotheses: []string{
			"finite(cone_assignments(C))",
			"cone_assignments(C) ≠ ∅",
			"finite(Q)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ Q",
		},
		Conclusion: "cone_entropy(C, f) ≤ log(&card(Q))",
		Abbrev: Abbrev{
			{Name: "values", Text: "image(f, cone_assignments(C))"},
			{Name: "fibre", Text: "λc:num. {x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}"},
			{Name: "weight", Text: "&1 / &card(cone_assignments(C))"},
			{Name: "uniform", Text: "&1 / &card(Q)"},
			{Name: "mass", Text: "λc:num. &card(«fibre»(c)) / &card(cone_assignments(C))"},
			{Name: "term", Text: "λc:num. «mass»(c) * log(«mass»(c))"},
			{Name: "slope", Text: "&1 - log(&card(Q))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		Q *Expr[Set[Nat]],
		finiteC, nonempty, finiteQ, maps Fact,
	) {
		all := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		values := a.TermAs[Set[Nat]]("«values»")
		rangeIn := a.Have(
			"the values attained form a finite nonempty subset of the alphabet",
			"finite(«values») ∧ «values» ≠ ∅ ∧ «values» ⊆ Q",
			BySets(finiteC, nonempty, maps, finite_set.FiniteImageNonempty.At(all, f)))
		counts := a.Have(
			"there is at least one assignment and between one and card(Q) values",
			"1 ≤ card(cone_assignments(C)) ∧ 1 ≤ card(«values») ∧ card(«values») ≤ card(Q)",
			ByArith(
				finiteC,
				nonempty,
				finiteQ,
				rangeIn,
				cardinality.CardEqZero.At(all),
				cardinality.CardEqZero.At(values),
				cardinality.CardSubset.At(values, Q)))
		size := a.Have(
			"the alphabet has positive size and bounds the number of values",
			"&0 < &card(Q) ∧ &card(«values») ≤ &card(Q)",
			ByArith(counts))
		weight := a.TermAs[Real]("«weight»")
		mass := a.TermAs[Fun[Nat, Real]]("«mass»")
		fibreMass := a.Have(
			"each fibre receives the uniform weight of each of its assignments",
			"∀c:num. Σ_{x∈«fibre»(c)} «weight» = «mass»(c)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				b.Show(
					"sum the common weight over the fibre",
					ByArith(
						finiteC,
						counts,
						finite_set.FiniteRestrict.At(all, b.TermAs[Set[Fun[Nat, Nat]]]("λx:(num → num). f(x) = c")),
						real_sum.Const.At(b.TermAs[Set[Fun[Nat, Nat]]]("«fibre»(c)"), weight)))
			}))
		total := a.Have(
			"grouping the assignments by value preserves their total mass of one",
			"sum(«values», «mass») = &1",
			ByArith(
				finiteC,
				fibreMass,
				counts,
				real_sum.Const.At(all, weight),
				real_sum.Fibres.At(
					all, f, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λx:(num → num). «weight»")),
				real_sum.CongruenceEverywhere.At(
					values,
					a.TermAs[Fun[Nat, Real]]("λc:num. Σ_{x∈«fibre»(c)} «weight»"),
					mass)))
		uniform := a.TermAs[Real]("«uniform»")
		tangent := a.Have(
			"the tangent at the uniform mass bounds the entropy contribution of each value",
			"∀c:num. c ∈ «values» ⇒ «slope» * «mass»(c) - «term»(c) ≤ «uniform»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("c")
				attained := b.Assume()
				x, value := b.ObtainAs[Fun[Nat, Nat]](
					"choose an assignment with this value",
					"∃x:(num → num). c = f(x) ∧ x ∈ cone_assignments(C)",
					By(attained, set_basic.InImage))
				positive := b.Have(
					"the mass of c is the positive share of this assignment",
					"&0 < «mass»(c)",
					By(finiteC, value, cone_copies.ConeValueShareBounds.At(C, f, x)))
				logBound := b.Have(
					"apply the exponential tangent at zero to the log of the uniform mass divided by the actual mass",
					"&1 + log(«uniform» / «mass»(c)) ≤ «uniform» / «mass»(c)",
					ByArith(
						size,
						positive,
						real_exp_log.ExpTangent.At(b.TermAs[Real]("log(«uniform» / «mass»(c))")),
						real_exp_log.ExpLog.At(b.TermAs[Real]("«uniform» / «mass»(c)"))))
				b.Show(
					"expand the logarithm and multiply through by the mass of c",
					ByArith(
						size,
						positive,
						logBound,
						real_exp_log.LogDiv.At(uniform, b.TermAs[Real]("«mass»(c)")),
						real_exp_log.LogDiv.At(b.TermAs[Real]("&1"), b.TermAs[Real]("&card(Q)")),
						real_exp_log.LogOne))
			}))
		summed := a.Have(
			"summing the tangent bounds leaves one copy of the uniform mass for each attained value",
			"«slope» + cone_entropy(C, f) ≤ &card(«values») * («uniform»)",
			ByArith(
				rangeIn,
				total,
				tangent,
				real_sum.Bound.At(
					values, a.TermAs[Fun[Nat, Real]]("λc:num. «slope» * «mass»(c) - «term»(c)"), uniform),
				real_sum.Sub.At(
					values,
					a.TermAs[Fun[Nat, Real]]("λc:num. «slope» * «mass»(c)"),
					a.TermAs[Fun[Nat, Real]]("«term»")),
				real_sum.ScalarLeft.At(a.TermAs[Real]("«slope»"), mass, values),
				cone_copies.ConeEntropyDef.At(C, f)))
		a.Show(
			"these uniform masses sum to at most one",
			ByArith(summed, size))
	}),
})}

// ConeDepthTapBound — when f is already read at depth zero, tapping it at
// nonnegative depth h costs at most h times the sector width of the unit
// depth site times the log size of the alphabet.
var ConeDepthTapBound = coneDepthTapBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeDepthTapBound",
	Key:  "prop_cfa67fa0444ae5bf",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Q:set(num). " +
			"∀h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"fst(I) < snd(I)",
			"cone_type(C, I, f)",
			"finite(Q)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ Q",
			"cone_explicit_tap(K, C, f, depth_site(&0))",
			"&0 ≤ h",
		},
		Conclusion: "cone_value(K, p, «tapped») ≤ " +
			"cone_value(K, p, C) + h * sector_width(I, {depth_site(&1)}) * log(&card(Q))",
		Abbrev: Abbrev{
			{Name: "origin", Text: "{depth_site(&0)}"},
			{Name: "tip", Text: "{depth_site(h)}"},
			{Name: "gain", Text: "sector_width(I, «origin» ∪ «tip») - sector_width(I, «origin»)"},
			{Name: "withoutTip", Text: "λr:real. «origin» ∪ sector_rear_points(I, r)"},
			{Name: "withTip", Text: "λr:real. «origin» ∪ «tip» ∪ sector_rear_points(I, r)"},
			{Name: "added", Text: "λr:real. plane_width(«withTip»(r)) - plane_width(«withoutTip»(r))"},
			{Name: "tapped", Text: "cone_tap(K, C, f, depth_site(h))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		depthWidth := ctx.Lemma(Statement{
			Binders:    "∀I:prod(real, real). ∀h:real.",
			Hypotheses: []string{"fst(I) < snd(I)", "&0 ≤ h"},
			Conclusion: "&0 ≤ «gain» ∧ «gain» = h * sector_width(I, {depth_site(&1)})",
		}, func(a *Argument, I *Expr[Prod[Real, Real]], h *Expr[Real], ordered, nonnegative Fact) {
			zero := a.TermAs[Real]("&0")
			origin := a.TermAs[Set[Fun[Nat, Real]]]("«origin»")
			tip := a.TermAs[Set[Fun[Nat, Real]]]("«tip»")
			both := a.TermAs[Set[Fun[Nat, Real]]]("«origin» ∪ «tip»")
			top := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
			points := a.Have(
				"each singleton of sites is finite and nonempty",
				"finite(«origin») ∧ «origin» ≠ ∅ ∧ finite(«tip») ∧ «tip» ≠ ∅",
				BySets(
					finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Real]]("depth_site(&0)")),
					finite_set.FiniteSing.At(top)))
			vertical := a.Have(
				"the depth sites lie on the vertical axis",
				"∀t:real. depth_site(t) = λk:num. t * depth_site(&1, k)",
				Unfold(plane_sector.DepthSiteDef),
				ByArith())
			scale := a.Have(
				"the width of a depth site scales with its depth",
				"∀t:real. sector_width(I, {depth_site(t)}) = t * sector_width(I, {depth_site(&1)})",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"scale the unit depth site by t",
						ByArith(
							ordered,
							vertical.At(t),
							plane_sector.SectorWidthPointScale.At(I, t, b.TermAs[Fun[Nat, Real]]("depth_site(&1)"))))
				}))
			support := a.Have(
				"every slope direction pairs with a depth site to give its depth",
				"∀t s:real. plane_support({depth_site(t)}, slope_direction(s)) = t",
				Derive(func(b *Argument) {
					b.FixAs[Real]("t")
					b.FixAs[Real]("s")
					b.Show(
						"only the vertical coordinate contributes to the dot product",
						Simp(
							Fwd(finite_polyhedra.PointSupport),
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(plane_sector.DepthSiteDef),
							Fwd(plane_sector.SlopeDirectionDef)),
						ByArith())
				}))
			sameSupport := a.Have(
				"the site at depth h attains the support in every slope direction",
				"∀s:real. "+
					"    plane_support(«origin» ∪ «tip», slope_direction(s)) = "+
					"    plane_support(«tip», slope_direction(s))",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					b.Show(
						"the maximum of zero and h is h",
						ByArith(
							points,
							nonnegative,
							support.At(zero, s),
							support.At(h, s),
							tensor_mean_width.PlaneSupportUnion.At(
								origin, tip, b.TermAs[Fun[Nat, Real]]("slope_direction(s)"))))
				}))
			sameWidth := a.Have(
				"so the width of the two sites equals the width at depth h",
				"sector_width(I, «origin» ∪ «tip») = sector_width(I, «tip»)",
				By(sameSupport, plane_sector.SectorWidthCongruence.At(I, both, tip)))
			increasing := a.Have(
				"beside the rear points at any radius, adding a site can only increase plane width",
				"∀r:real. &0 ≤ «added»(r)",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					nested := b.Have(
						"the larger set is finite and contains the nonempty smaller set",
						"finite(«withTip»(r)) ∧ «withoutTip»(r) ≠ ∅ ∧ «withoutTip»(r) ⊆ «withTip»(r)",
						BySets(
							points,
							plane_sector.SectorRearPointsFinite.At(I, r),
							finite_set.FiniteUnionImp.At(origin, tip),
							finite_set.FiniteUnionImp.At(both, b.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)"))))
					b.Show(
						"apply monotonicity to the two sets with the same rear points",
						ByArith(
							nested,
							tensor_mean_width.PlaneWidthMonotone.At(
								b.TermAs[Set[Fun[Nat, Real]]]("«withoutTip»(r)"),
								b.TermAs[Set[Fun[Nat, Real]]]("«withTip»(r)"))))
				}))
			gain := a.Have(
				"the increase in sector width is the limit of these nonnegative differences",
				"&0 ≤ «gain»",
				By(
					increasing,
					ordered,
					points,
					plane_sector.RearWidthIncreaseLimit.At(I, origin, top),
					real_function_limits.LimitAtPosInfinityConst.At(zero),
					real_function_limits.LimitAtPosInfinityLessEq.At(a.TermAs[Fun[Real, Real]]("λr:real. &0"),
						a.TermAs[Fun[Real, Real]]("«added»"), zero, zero, a.TermAs[Real]("«gain»"))))
			a.Show(
				"subtract the zero width of the origin from the width at depth h",
				ByArith(gain, sameWidth, scale.At(zero), scale.At(h)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			Q *Expr[Set[Nat]],
			h *Expr[Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			ordered, typed, finiteQ, maps, atZero, nonnegative Fact,
		) {
			explicit := a.Have(
				"the origin gives a finite nonempty set of explicit taps of f",
				"finite(«origin») ∧ «origin» ≠ ∅ ∧ (∀a:(num → real). a ∈ «origin» ⇒ cone_explicit_tap(K, C, f, a))",
				BySets(atZero, finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Real]]("depth_site(&0)"))))
			cost := a.Have(
				"the extra tap costs at most the added sector width times the entropy of f",
				"cone_value(K, p, «tapped») ≤ cone_value(K, p, C) + «gain» * cone_entropy(C, f)",
				By(
					functional,
					context,
					ordered,
					typed,
					explicit,
					plane_sector.DepthSiteInPlane.At(h),
					ConeTapBound.At(
						K,
						ν,
						p,
						C,
						I,
						f,
						a.TermAs[Set[Fun[Nat, Real]]]("«origin»"),
						a.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
			entropy := a.Have(
				"the alphabet bounds the entropy on this finite nonempty assignment space",
				"cone_entropy(C, f) ≤ log(&card(Q))",
				By(finiteQ, maps, cone_context.ConeAssignmentsFinite.Read(context), ConeEntropyLogCard.At(C, f, Q)))
			a.Show(
				"use the entropy bound with the nonnegative width added at depth h",
				ByArith(ordered, nonnegative, entropy, cost, At(depthWidth, I, h)))
		})
	}),
})}
