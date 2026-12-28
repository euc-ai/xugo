package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeGateSectors — down to any fixed depth, each pair of children
// admits equal slope intervals whose momenta add into the parent at
// equal vertical radii. Each retains the root's vertical width up to
// a loss linear in the pitch. Angles translate exactly at each turn,
// while the slope and vertical width estimates are uniform on the tree.
var TreeGateSectors = treeGateSectorsThm{family.Add(registry.ProofEntry{
	Name: "TreeGateSectors",
	Key:  "prop_ee65fb3b3270905d",
	Build: family.Sections(Statement{
		Binders: "∀n:num.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀η:real. ∀J:prod(real, real). " +
			"        &0 < η ∧ " +
			"        η ≤ e ∧ " +
			"        (J = root_sector(η) ∨ (∃d j:num. d < n ∧ j < 2 ^ d ∧ J = far_sector(η, d, j))) ⇒ " +
			"        ∃I₁ I₂:prod(real, real). " +
			"            sector_within(I₁, gate_child(η, J, 0)) ∧ " +
			"            sector_within(I₂, gate_child(η, J, 1)) ∧ " +
			"            fst(I₁) < snd(I₁) ∧ " +
			"            snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂) ∧ " +
			"            (∀ξ ψ:(num → real). " +
			"                ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ " +
			"                (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)) ∧ " +
			"            (&1 - c * η) * sector_width(root_sector(η), «unit») ≤ " +
			"            min(sector_width(I₁, «unit»), sector_width(I₂, «unit»)))",
		Abbrev: Abbrev{
			{Name: "mid", Text: "(arctan(fst(J)) + arctan(snd(J))) / &2"},
			{Name: "center", Text: "tan(«mid»)"},
			{Name: "radius", Text: "(&1 - &16 * s) * (η ^ 2 / &2)"},
			{Name: "edge", Text: "COND(k = 0, -η, η)"},
			{Name: "lo", Text: "«edge» - η ^ 2 / &2"},
			{Name: "hi", Text: "«edge» + η ^ 2 / &2"},
			{Name: "rise", Text: "(&1 - s) * η ^ 2"},
			{Name: "reach", Text: "&2 * (&d + &2) * η"},
			{Name: "parent", Text: "far_sector(η, d, div(j, 2))"},
			{Name: "unit", Text: "{depth_site(&1)}"},
			{Name: "rootMass", Text: "sector_width(root_sector(η), «unit»)"},
			{Name: "density", Text: "λx:real. " +
				"    plane_support(«unit», slope_direction(x)) / (&2 * (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2))"},
			{Name: "floor", Text: "(&1 - &3 * s) / &2"},
			{Name: "scale", Text: "&8 * (&n + &2)"},
			{Name: "cost", Text: "&19 * («scale»)"},
			{Name: "cutoff", Text: "(&1 / &64) / («scale»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		arcLength := ctx.Lemma(Statement{
			Binders: "∀s x y:real.",
			Hypotheses: []string{
				"-s ≤ x",
				"x < y",
				"y ≤ s",
				"s ≤ &1 / &64",
			},
			Conclusion: "(&1 - s) * (y - x) ≤ arctan(y) - arctan(x) ∧ arctan(y) - arctan(x) ≤ y - x",
		}, func(a *Argument, s, x, y *Expr[Real], lower, ordered, upper, small Fact) {
			arc := a.TermAs[Fun[Real, Real]]("real_arctan")
			rate := a.TermAs[Fun[Real, Real]]("λt:real. real_inv(&1 + t ^ 2)")
			z, mean := a.ObtainAs[Real](
				"the angular increment is the slope increment times the derivative at an intermediate point",
				"∃z:real. x < z ∧ z < y ∧ arctan(y) - arctan(x) = real_inv(&1 + z ^ 2) * (y - x)",
				By(
					ordered,
					real_derivative.MeanValue.At(arc, rate, x, y),
					real_derivative.DerivativeContinuousOn.At(arc, rate, a.TermAs[Set[Real]]("⟦x, y⟧")),
					real_inverse_trigonometry.ArctanDerivative))
			square := a.Have(
				"the intermediate slope has square at most s",
				"&0 ≤ z ^ 2 ∧ z ^ 2 ≤ s",
				ByArith(mean, lower, upper, small, real_order_ring.SquareNonneg.At(z)))
			bounds := a.Have(
				"the derivative lies between one minus s and one",
				"&1 - s ≤ real_inv(&1 + z ^ 2) ∧ real_inv(&1 + z ^ 2) ≤ &1",
				ByArith(square))
			a.Show(
				"multiply the derivative bounds by the positive slope increment",
				ByArith(ordered, mean, bounds))
		})
		smallSlope := ctx.Lemma(Statement{
			Binders: "∀s x:real.",
			Hypotheses: []string{
				"&0 < s",
				"s ≤ &1 / &64",
				"-(s / &2) ≤ arctan(x)",
				"arctan(x) ≤ s / &2",
			},
			Conclusion: "-s ≤ x ∧ x ≤ s",
		}, func(a *Argument, s, x *Expr[Real], positive, small, lower, upper Fact) {
			ends := a.Have(
				"the angles at the two limiting slopes enclose the half-sized interval",
				"s / &2 ≤ arctan(s) ∧ arctan(-s) ≤ -(s / &2)",
				ByArith(
					positive,
					small,
					At(arcLength, s, a.TermAs[Real]("&0"), s),
					real_inverse_trigonometry.ArctanZero,
					real_inverse_trigonometry.ArctanNeg.At(s)))
			a.Show(
				"a slope beyond either end has its angle outside that interval",
				ByArith(
					lower,
					upper,
					ends,
					real_inverse_trigonometry.ArctanStrictlyIncreasing.At(x, a.TermAs[Real]("-s")),
					real_inverse_trigonometry.ArctanStrictlyIncreasing.At(s, x)))
		})
		rotation := ctx.Lemma(Statement{
			Binders: "∀θ u v η s:real.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
				"-(s / &2) ≤ θ - &2 * η",
				"θ + &2 * η ≤ s / &2",
				"-(&2 * η) ≤ u",
				"v ≤ &2 * η",
				"v - u = η ^ 2",
			},
			Conclusion: "arctan(tan(θ + arctan(u))) = θ + arctan(u) ∧ " +
				"arctan(tan(θ + arctan(v))) = θ + arctan(v) ∧ " +
				"-(&2 * η) ≤ arctan(u) ∧ " +
				"arctan(v) ≤ &2 * η ∧ " +
				"«rise» ≤ arctan(v) - arctan(u)",
		}, func(
			a *Argument,
			θ, u, v, η, s *Expr[Real],
			pitch, narrow, small, left, right, lower, upper, gap Fact,
		) {
			inside := a.Have(
				"the two local slopes are ordered and lie in the small interval",
				"u < v ∧ -s ≤ u ∧ v ≤ s",
				ByArith(pitch, narrow, lower, upper, gap))
			swing := a.Have(
				"the two angular offsets stay within two pitches",
				"-(&2 * η) ≤ arctan(u) ∧ arctan(v) ≤ &2 * η",
				Derive(func(b *Argument) {
					mono := b.Have(
						"arctangent preserves weak inequalities",
						"∀a b:real. a ≤ b ⇒ arctan(a) ≤ arctan(b)",
						Derive(func(arg *Argument) {
							x := arg.FixAs[Real]("a")
							y := arg.FixAs[Real]("b")
							cases := arg.Have(
								"the slopes coincide or are strictly ordered",
								"a = b ∨ a < b",
								ByArith(arg.Assume()))
							arg.Do(cases.SplitDisj(LeftHolds(
								"equal slopes have equal angles",
								Given(func(d *Argument, same Fact) {
									d.Show(
										"substitute the common slope",
										ByArith(same))
								})), RightHolds(
								"strict order passes to angles",
								Given(func(d *Argument, strict Fact) {
									d.Show(
										"apply strict monotonicity",
										ByArith(strict, real_inverse_trigonometry.ArctanStrictlyIncreasing.At(x, y)))
								}))))
						}))
					limit := b.TermAs[Real]("&2 * η")
					b.Show(
						"compare both offsets with the arctangent of two pitches and its negative",
						ByArith(
							pitch,
							narrow,
							small,
							lower,
							upper,
							At(arcLength, s, b.TermAs[Real]("&0"), limit),
							real_inverse_trigonometry.ArctanZero,
							real_inverse_trigonometry.ArctanNeg.At(limit),
							mono.At(v, limit),
							mono.At(b.TermAs[Real]("-(&2 * η)"), u)))
				}))
			width := a.Have(
				"the local angular width retains at least one minus s of the slope width",
				"arctan(u) < arctan(v) ∧ «rise» ≤ arctan(v) - arctan(u)",
				ByArith(
					inside,
					small,
					gap,
					At(arcLength, s, u, v),
					real_inverse_trigonometry.ArctanStrictlyIncreasing.At(u, v)))
			branch := a.Have(
				"the enclosing angle stays on the principal branch",
				"s / &2 < π / &2",
				ByArith(
					pitch,
					narrow,
					small,
					At(arcLength, s, a.TermAs[Real]("&0"), s),
					real_inverse_trigonometry.ArctanZero,
					real_inverse_trigonometry.ArctanBounds.At(s)))
			a.Show(
				"both translated angles are recovered by arctangent",
				ByArith(
					branch,
					swing,
					width,
					left,
					right,
					real_inverse_trigonometry.ArctanTan.At(a.TermAs[Real]("θ + arctan(u)")),
					real_inverse_trigonometry.ArctanTan.At(a.TermAs[Real]("θ + arctan(v)"))))
		})
		childAngles := ctx.Lemma(Statement{
			Binders: "∀J:prod(real, real). ∀η s p:real. ∀k:num.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
				"p + &2 * η ≤ s / &2",
				"-p ≤ «mid»",
				"«mid» ≤ p",
			},
			Conclusion: "-(p + &2 * η) ≤ arctan(fst(gate_child(η, J, k))) ∧ " +
				"arctan(snd(gate_child(η, J, k))) ≤ p + &2 * η ∧ " +
				"«rise» ≤ arctan(snd(gate_child(η, J, k))) - arctan(fst(gate_child(η, J, k)))",
		}, func(
			a *Argument,
			J *Expr[Prod[Real, Real]],
			η, s, p *Expr[Real],
			k *Expr[Nat],
			pitch, narrow, small, room, left, right Fact,
		) {
			endpoints := a.Have(
				"the child rotates its two local slopes through the middle angle",
				"fst(gate_child(η, J, k)) = tan(«mid» + arctan(«lo»)) ∧ "+
					"snd(gate_child(η, J, k)) = tan(«mid» + arctan(«hi»))",
				By(GateChildDef, pairs.Fst, pairs.Snd))
			bounds := a.Have(
				"either sign of the pitch gives the same local width and range",
				"-(&2 * η) ≤ «lo» ∧ «hi» ≤ &2 * η ∧ («hi») - («lo») = η ^ 2",
				ByArith(pitch, narrow, small))
			a.Show(
				"translation adds at most two pitches to the angular range and preserves angular width",
				ByArith(
					endpoints,
					bounds,
					pitch,
					narrow,
					small,
					room,
					left,
					right,
					At(rotation, a.TermAs[Real]("«mid»"), a.TermAs[Real]("«lo»"), a.TermAs[Real]("«hi»"), η, s)))
		})
		rootAngles := ctx.Lemma(Statement{
			Binders: "∀η s:real.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
			},
			Conclusion: "-(&2 * η) ≤ arctan(fst(root_sector(η))) ∧ " +
				"arctan(snd(root_sector(η))) ≤ &2 * η ∧ " +
				"«rise» ≤ arctan(snd(root_sector(η))) - arctan(fst(root_sector(η)))",
		}, func(a *Argument, η, s *Expr[Real], pitch, narrow, small Fact) {
			ends := a.Have(
				"the root slopes are opposite",
				"fst(root_sector(η)) = -(η ^ 2 / &2) ∧ snd(root_sector(η)) = η ^ 2 / &2",
				By(RootSectorDef, pairs.Fst, pairs.Snd))
			size := a.Have(
				"the positive endpoint lies within two pitches",
				"&0 < η ^ 2 / &2 ∧ η ^ 2 / &2 ≤ &2 * η",
				ByArith(pitch, narrow, small))
			half := a.TermAs[Real]("η ^ 2 / &2")
			a.Show(
				"double the angular increment on the positive half",
				ByArith(
					ends,
					size,
					narrow,
					small,
					At(arcLength, s, a.TermAs[Real]("&0"), half),
					real_inverse_trigonometry.ArctanZero,
					real_inverse_trigonometry.ArctanNeg.At(half)))
		})
		treeAngles := ctx.Lemma(Statement{
			Binders: "∀η s:real.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
			},
			Conclusion: "∀d j:num. " +
				"    &2 * (&d + &2) * η ≤ s / &2 ⇒ " +
				"    -(&2 * (&d + &2) * η) ≤ arctan(fst(far_sector(η, d, j))) ∧ " +
				"    arctan(snd(far_sector(η, d, j))) ≤ &2 * (&d + &2) * η ∧ " +
				"    «rise» ≤ arctan(snd(far_sector(η, d, j))) - arctan(fst(far_sector(η, d, j)))",
		}, func(a *Argument, η, s *Expr[Real], pitch, narrow, small Fact) {
			positive := a.Have(
				"the lower bound for angular width is positive",
				"&0 < «rise»",
				ByArith(pitch, small))
			a.Induct("d")
			a.Base(
				"the first far sector is a child of the root",
				func(b *Argument) {
					b.FixAs[Nat]("j")
					room := b.Assume()
					b.Show(
						"the root and one rotation together use at most four pitches",
						ByArith(
							room,
							positive,
							pitch,
							narrow,
							small,
							At(rootAngles, η, s),
							At(
								childAngles,
								b.TermAs[Prod[Real, Real]]("root_sector(η)"),
								η,
								s,
								b.TermAs[Real]("&2 * η"),
								b.TermAs[Nat]("1")),
							FarSectorDef))
				})
			a.Step(
				"one additional turn uses at most two more pitches",
				func(b *Argument, previous Fact) {
					b.FixAs[Nat]("j")
					room := b.Assume()
					step := b.Have(
						"the angular allowance grows by two pitches per level",
						"«reach» + &2 * η = &2 * (&suc(d) + &2) * η",
						ByArith())
					parent := b.Have(
						"the parent at half the index fits in the preceding allowance",
						"-(«reach») ≤ arctan(fst(«parent»)) ∧ "+
							"arctan(snd(«parent»)) ≤ «reach» ∧ "+
							"«rise» ≤ arctan(snd(«parent»)) - arctan(fst(«parent»))",
						ByArith(step, room, pitch, previous.At(b.TermAs[Nat]("div(j, 2)"))))
					b.Show(
						"the remainder selects the child and the same estimate holds on both sides",
						ByArith(
							step,
							room,
							positive,
							parent,
							pitch,
							narrow,
							small,
							At(
								childAngles,
								b.TermAs[Prod[Real, Real]]("«parent»"),
								η,
								s,
								b.TermAs[Real]("«reach»"),
								b.TermAs[Nat]("rem(j, 2)")),
							FarSectorDef))
				})
		})
		slopeSpan := ctx.Lemma(Statement{
			Binders: "∀s x y:real.",
			Hypotheses: []string{
				"&0 < s",
				"s ≤ &1 / &64",
				"-(s / &2) ≤ arctan(x)",
				"arctan(x) < arctan(y)",
				"arctan(y) ≤ s / &2",
			},
			Conclusion: "-s ≤ x ∧ y ≤ s ∧ arctan(y) - arctan(x) ≤ y - x",
		}, func(a *Argument, s, x, y *Expr[Real], positive, small, lower, ordered, upper Fact) {
			first := a.TermAs[Real]("arctan(x)")
			second := a.TermAs[Real]("arctan(y)")
			slopes := a.Have(
				"the tangent recovers the two slopes in the same order",
				"x < y",
				ByArith(
					ordered,
					real_inverse_trigonometry.ArctanBounds.At(x),
					real_inverse_trigonometry.ArctanBounds.At(y),
					real_inverse_trigonometry.TanStrictlyIncreasing.At(first, second),
					real_inverse_trigonometry.TanArctan.At(x),
					real_inverse_trigonometry.TanArctan.At(y)))
			a.Show(
				"the small slopes are at least as far apart as their angles",
				ByArith(
					positive,
					small,
					lower,
					ordered,
					upper,
					slopes,
					At(smallSlope, s, x),
					At(smallSlope, s, y),
					At(arcLength, s, x, y)))
		})
		parentRadii := ctx.Lemma(Statement{
			Binders: "∀J:prod(real, real). ∀η s:real.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
				"-(s / &2) ≤ arctan(fst(J))",
				"arctan(snd(J)) ≤ s / &2",
				"«rise» ≤ arctan(snd(J)) - arctan(fst(J))",
			},
			Conclusion: "-s ≤ «center» ∧ " +
				"«center» ≤ s ∧ " +
				"fst(J) ≤ «center» - «radius» ∧ " +
				"«center» + «radius» ≤ snd(J)",
		}, func(
			a *Argument,
			J *Expr[Prod[Real, Real]],
			η, s *Expr[Real],
			pitch, narrow, small, lower, upper, width Fact,
		) {
			middle := a.Have(
				"the angular midpoint lies strictly between the two angles on the principal branch",
				"arctan(fst(J)) < «mid» ∧ «mid» < arctan(snd(J)) ∧ -(π / &2) < «mid» ∧ «mid» < π / &2",
				ByArith(
					pitch,
					small,
					width,
					real_inverse_trigonometry.ArctanBounds.At(a.TermAs[Real]("fst(J)")),
					real_inverse_trigonometry.ArctanBounds.At(a.TermAs[Real]("snd(J)")),
					real_order_ring.MulPos.At(a.TermAs[Real]("&1 - s"), a.TermAs[Real]("η ^ 2"))))
			angle := a.Have(
				"the central slope recovers the midpoint",
				"arctan(«center») = «mid»",
				By(middle, real_inverse_trigonometry.ArctanTan))
			retained := a.Have(
				"the required radius is at most half the guaranteed angular width",
				"«radius» ≤ «rise» / &2",
				ByArith(pitch, narrow, real_order_ring.SquareNonneg.At(η)))
			center := a.TermAs[Real]("«center»")
			a.Show(
				"each half of the angle gives at least the required slope radius",
				ByArith(
					angle,
					middle,
					pitch,
					narrow,
					small,
					lower,
					upper,
					width,
					retained,
					At(slopeSpan, s, a.TermAs[Real]("fst(J)"), center),
					At(slopeSpan, s, center, a.TermAs[Real]("snd(J)"))))
		})
		densityBounds := ctx.Lemma(Statement{
			Binders: "∀s x:real.",
			Hypotheses: []string{
				"&0 < s",
				"s ≤ &1 / &64",
				"-s ≤ x",
				"x ≤ s",
			},
			Conclusion: "«floor» ≤ «density»(x) ∧ «density»(x) ≤ &1 / &2",
		}, func(a *Argument, s, x *Expr[Real], positive, small, lower, upper Fact) {
			support := a.Have(
				"only the vertical coordinate contributes at unit depth",
				"plane_support(«unit», slope_direction(x)) = &1",
				Simp(
					Fwd(finite_polyhedra.PointSupport),
					Fwd(finite_polyhedra.PlaneDotCoordinates),
					Fwd(plane_sector.DepthSiteDef),
					Fwd(plane_sector.SlopeDirectionDef)),
				ByArith())
			square := a.Have(
				"the squared slope is at most s",
				"&1 ≤ &1 + x ^ 2 ∧ &1 + x ^ 2 ≤ &1 + s",
				ByArith(positive, small, lower, upper, real_order_ring.SquareNonneg.At(x)))
			base := a.TermAs[Real]("&1 + x ^ 2")
			root := a.Have(
				"the square root obeys the same bounds",
				"&1 ≤ real_sqrt(&1 + x ^ 2) ∧ real_sqrt(&1 + x ^ 2) ≤ &1 + s",
				ByArith(
					square,
					positive,
					real_sqrt.SqrtLowerBound.At(a.TermAs[Real]("&1"), base),
					real_sqrt.SqrtUpperBound.At(base, a.TermAs[Real]("&1 + s"))))
			denominator := a.Have(
				"the two factors together are at most one plus three times s",
				"&1 ≤ (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2) ∧ (&1 + x ^ 2) * real_sqrt(&1 + x ^ 2) ≤ &1 + &3 * s",
				ByArith(root, square, positive, small))
			a.Show(
				"divide the unit support by twice this positive product",
				ByArith(support, root, square, denominator, positive, small))
		})
		massBounds := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀s:real.",
			Hypotheses: []string{
				"&0 < s",
				"s ≤ &1 / &64",
				"-s ≤ fst(I)",
				"fst(I) < snd(I)",
				"snd(I) ≤ s",
			},
			Conclusion: "«floor» * (snd(I) - fst(I)) ≤ sector_width(I, «unit») ∧ " +
				"sector_width(I, «unit») ≤ &1 / &2 * (snd(I) - fst(I))",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			s *Expr[Real],
			positive, small, lower, ordered, upper Fact,
		) {
			density := a.TermAs[Fun[Real, Real]]("«density»")
			left := a.TermAs[Real]("fst(I)")
			right := a.TermAs[Real]("snd(I)")
			continuous := a.Have(
				"the width integrand for the singleton is continuous on this interval",
				"real_continuous_on(⟦fst(I), snd(I)⟧, «density»)",
				BySets(
					finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Real]]("depth_site(&1)")),
					plane_sector.SectorWidthIntegrandContinuous.At(a.TermAs[Set[Fun[Nat, Real]]]("«unit»")),
					real_continuous.ContinuousOnSubset.At(
						density, a.TermAs[Set[Real]]("𝕌"), a.TermAs[Set[Real]]("⟦fst(I), snd(I)⟧"))))
			integral := a.Have(
				"integrating the density gives the vertical sector width",
				"real_has_integral(«density», fst(I), snd(I), sector_width(I, «unit»))",
				ByArith(
					continuous,
					ordered,
					real_integral.ContinuousHasIntegral.At(density, left, right),
					plane_sector.SectorWidthDef))
			interval := a.Have(
				"the interval is ordered",
				"fst(I) ≤ snd(I)",
				ByArith(ordered))
			bounds := a.Have(
				"the density bounds apply at every intervening slope",
				"∀x:real. fst(I) ≤ x ∧ x ≤ snd(I) ⇒ «floor» ≤ «density»(x) ∧ «density»(x) ≤ &1 / &2",
				Derive(func(b *Argument) {
					x := b.FixAs[Real]("x")
					inside := b.Assume()
					b.Show(
						"use the outer bounds on the endpoints",
						ByArith(inside, lower, upper, positive, small, At(densityBounds, s, x)))
				}))
			mass := a.TermAs[Real]("sector_width(I, «unit»)")
			a.Show(
				"compare with the integrals of the two constants",
				By(
					bounds,
					interval,
					integral,
					real_integral.HasIntegralConst.At(left, right, a.TermAs[Real]("«floor»")),
					real_integral.HasIntegralConst.At(left, right, a.TermAs[Real]("&1 / &2")),
					real_integral.HasIntegralLessEq.At(
						a.TermAs[Fun[Real, Real]]("λx:real. «floor»"),
						density,
						left,
						right,
						a.TermAs[Real]("«floor» * (snd(I) - fst(I))"),
						mass),
					real_integral.HasIntegralLessEq.At(
						density,
						a.TermAs[Fun[Real, Real]]("λx:real. &1 / &2"),
						left,
						right,
						mass,
						a.TermAs[Real]("&1 / &2 * (snd(I) - fst(I))"))))
		})
		retainedMass := ctx.Lemma(Statement{
			Binders: "∀J I:prod(real, real). ∀η s:real. ∀k:num.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
				"&2 * η ≤ s / &4",
				"-(s / &4) ≤ «mid»",
				"«mid» ≤ s / &4",
				"fst(gate_child(η, J, k)) ≤ fst(I)",
				"snd(I) ≤ snd(gate_child(η, J, k))",
				"fst(I) < snd(I)",
				"snd(I) - fst(I) = (&1 - &16 * s) * η ^ 2",
			},
			Conclusion: "(&1 - &19 * s) * «rootMass» ≤ sector_width(I, «unit»)",
		}, func(
			a *Argument,
			J, I *Expr[Prod[Real, Real]],
			η, s *Expr[Real],
			k *Expr[Nat],
			pitch, narrow, small, room, left, right, lower, upper, ordered, length Fact,
		) {
			angles := a.Have(
				"the whole child stays inside the half-sized angular interval",
				"-(s / &2) ≤ arctan(fst(gate_child(η, J, k))) ∧ "+
					"arctan(snd(gate_child(η, J, k))) ≤ s / &2 ∧ "+
					"«rise» ≤ arctan(snd(gate_child(η, J, k))) - arctan(fst(gate_child(η, J, k)))",
				ByArith(
					pitch,
					narrow,
					small,
					room,
					left,
					right,
					At(childAngles, J, η, s, a.TermAs[Real]("s / &4"), k)))
			slopes := a.Have(
				"the child lies in the slope range of the density estimate",
				"-s ≤ fst(gate_child(η, J, k)) ∧ snd(gate_child(η, J, k)) ≤ s",
				ByArith(
					pitch,
					narrow,
					small,
					angles,
					real_order_ring.MulPos.At(a.TermAs[Real]("&1 - s"), a.TermAs[Real]("η ^ 2")),
					At(
						slopeSpan,
						s,
						a.TermAs[Real]("fst(gate_child(η, J, k))"),
						a.TermAs[Real]("snd(gate_child(η, J, k))"))))
			retained := a.Have(
				"the prescribed length contributes at least the minimum density times that length",
				"«floor» * ((&1 - &16 * s) * η ^ 2) ≤ sector_width(I, «unit»)",
				ByArith(slopes, pitch, narrow, small, lower, upper, ordered, length, At(massBounds, I, s)))
			ends := a.Have(
				"the root has symmetric endpoints",
				"fst(root_sector(η)) = -(η ^ 2 / &2) ∧ snd(root_sector(η)) = η ^ 2 / &2",
				By(RootSectorDef, pairs.Fst, pairs.Snd))
			full := a.Have(
				"the root has slope length equal to the squared pitch and density at most one half",
				"«rootMass» ≤ η ^ 2 / &2",
				ByArith(
					ends,
					pitch,
					narrow,
					small,
					At(massBounds, a.TermAs[Prod[Real, Real]]("root_sector(η)"), s)))
			a.Show(
				"the linear losses add and the quadratic correction is nonnegative",
				ByArith(
					retained,
					full,
					pitch,
					narrow,
					small,
					real_order_ring.SquareNonneg.At(a.TermAs[Real]("s * η"))))
		})
		subsectors := ctx.Lemma(Statement{
			Binders: "∀J:prod(real, real). ∀η s:real.",
			Hypotheses: []string{
				"&0 < η",
				"&2 * η ≤ s",
				"s ≤ &1 / &64",
				"&2 * η ≤ s / &4",
				"-(s / &4) ≤ arctan(fst(J))",
				"arctan(snd(J)) ≤ s / &4",
				"«rise» ≤ arctan(snd(J)) - arctan(fst(J))",
			},
			Conclusion: "∃I₁ I₂:prod(real, real). " +
				"    sector_within(I₁, gate_child(η, J, 0)) ∧ " +
				"    sector_within(I₂, gate_child(η, J, 1)) ∧ " +
				"    fst(I₁) < snd(I₁) ∧ " +
				"    snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂) ∧ " +
				"    (∀ξ ψ:(num → real). " +
				"        ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ " +
				"        (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)) ∧ " +
				"    (&1 - &19 * s) * «rootMass» ≤ min(sector_width(I₁, «unit»), sector_width(I₂, «unit»))",
		}, func(
			a *Argument,
			J *Expr[Prod[Real, Real]],
			η, s *Expr[Real],
			pitch, narrow, small, room, lower, upper, width Fact,
		) {
			radii := a.Have(
				"the parent contains the needed interval about its central slope",
				"-s ≤ «center» ∧ «center» ≤ s ∧ fst(J) ≤ «center» - «radius» ∧ «center» + «radius» ≤ snd(J)",
				ByArith(pitch, narrow, small, lower, upper, width, At(parentRadii, J, η, s)))
			first, second, children := a.Obtain2As[Prod[Real, Real], Prod[Real, Real]](
				"take equal slope intervals whose momenta add into the parent",
				"∃I₁ I₂:prod(real, real). "+
					"    fst(gate_child(η, J, 0)) ≤ fst(I₁) ∧ "+
					"    snd(I₁) ≤ snd(gate_child(η, J, 0)) ∧ "+
					"    fst(gate_child(η, J, 1)) ≤ fst(I₂) ∧ "+
					"    snd(I₂) ≤ snd(gate_child(η, J, 1)) ∧ "+
					"    fst(I₁) < snd(I₁) ∧ "+
					"    fst(I₂) < snd(I₂) ∧ "+
					"    snd(I₁) - fst(I₁) = (&1 - &16 * s) * η ^ 2 ∧ "+
					"    snd(I₂) - fst(I₂) = (&1 - &16 * s) * η ^ 2 ∧ "+
					"    (∀ξ ψ:(num → real). "+
					"        ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ "+
					"        (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J))",
				ByArith(radii, pitch, narrow, small, GateChildSubsectors.At(J, η, s)))
			a.Take(first)
			a.Take(second)
			middle := a.Have(
				"the middle angle lies between the outer bounds",
				"-(s / &4) ≤ «mid» ∧ «mid» ≤ s / &4",
				ByArith(
					lower,
					upper,
					width,
					pitch,
					small,
					real_order_ring.MulPos.At(a.TermAs[Real]("&1 - s"), a.TermAs[Real]("η ^ 2"))))
			mass := a.Have(
				"both intervals retain the stated fraction of the vertical width",
				"(&1 - &19 * s) * «rootMass» ≤ min(sector_width(I₁, «unit»), sector_width(I₂, «unit»))",
				ByArith(
					middle,
					children,
					pitch,
					narrow,
					small,
					room,
					At(retainedMass, J, first, η, s, a.TermAs[Nat]("0")),
					At(retainedMass, J, second, η, s, a.TermAs[Nat]("1"))))
			a.Show(
				"the endpoint inclusions give containment and the prescribed lengths agree",
				By(mass, children, plane_sector.SectorWithinDef))
		})

		return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat]) {
			a.Take(a.TermAs[Real]("«cost»"))
			a.Take(a.TermAs[Real]("«cutoff»"))
			positive := a.Have(
				"the depth scale and both constants are positive",
				"&0 < «scale» ∧ &0 < «cost» ∧ &0 < «cutoff»",
				ByArith())
			a.Do(SplitConj(
				Case(
					"these constants are admissible",
					By(positive)),
				Case(
					"the same constants work at every allowed parent",
					Derive(func(b *Argument) {
						η := b.FixAs[Real]("η")
						J := b.FixAs[Prod[Real, Real]]("J")
						given := b.Assume()
						s, scale := b.LetAs[Real]("s", "«scale» * η")
						small := b.Have(
							"the cutoff keeps the slope range small and leaves room for two more pitches",
							"&2 * η ≤ s ∧ s ≤ &1 / &64 ∧ &2 * η ≤ s / &4",
							ByArith(positive, given, scale))
						angles := b.Have(
							"every eligible parent lies in the inner angular interval with the required width",
							"-(s / &4) ≤ arctan(fst(J)) ∧ arctan(snd(J)) ≤ s / &4 ∧ «rise» ≤ arctan(snd(J)) - arctan(fst(J))",
							Derive(func(c *Argument) {
								data := c.Conjuncts(
									given,
									"the pitch is positive",
									"the pitch satisfies the cutoff",
									"the parent belongs to the tree")
								c.Do(data[2].SplitDisj(LeftHolds(
									"the root lies within two pitches",
									Given(func(d *Argument, root Fact) {
										d.Show(
											"use the symmetry of the root",
											ByArith(root, data[0], small, At(rootAngles, η, s)))
									})), RightHolds(
									"the parent is a far sector below the prescribed depth",
									Given(func(branch *Argument, far Fact) {
										d, j, address := branch.Unpack2As[Nat, Nat](far, "d", "j")
										room := branch.Have(
											"the depth allowance fits in a quarter of the range",
											"«reach» ≤ s / &4",
											ByArith(scale, data[0], address))
										branch.Show(
											"apply the bound for that row of the tree",
											ByArith(room, data[0], address, small, At(treeAngles, η, s, d, j)))
									}))))
							}))
						loss := b.Have(
							"the loss at this slope scale is the chosen coefficient times the pitch",
							"«cost» * η = &19 * s",
							ByArith(scale))
						b.Show(
							"apply the two-child construction at this parent",
							By(loss, angles, small, given, At(subsectors, J, η, s)))
					}))))
		})
	}),
})}

// TreeGatePitch gives one pitch cutoff for the share and width estimates
// at every gate. The extra row of the share estimate also puts the last
// far sectors between children, so their slope intervals have positive length.
var TreeGatePitch = treeGatePitchThm{family.Add(registry.ProofEntry{
	Name: "TreeGatePitch",
	Key:  "prop_4891e2af2d56e541",
	Build: family.Theorem(Statement{
		Binders: "∀n:num.",
		Conclusion: "∃c e:real. " +
			"    &1 ≤ c ∧ " +
			"    &0 < e ∧ " +
			"    (∀η:real. " +
			"        &0 < η ∧ η ≤ e ⇒ " +
			"        c * η ≤ &1 / &8 ∧ " +
			"        &0 ≤ sector_width(root_sector(η), «unit») ∧ " +
			"        (∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ fst(far_sector(η, a, i)) < snd(far_sector(η, a, i))) ∧ " +
			"        (∀L J R:prod(real, real). " +
			"            L = gate_child(η, root_sector(η), 0) ∧ " +
			"            J = root_sector(η) ∧ " +
			"            R = far_sector(η, 0, 0) ∨ " +
			"            (∃d j:num. " +
			"                d < n ∧ " +
			"                j < 2 ^ d ∧ " +
			"                L = far_sector(η, suc(d), 2 * j) ∧ " +
			"                J = far_sector(η, d, j) ∧ " +
			"                R = far_sector(η, suc(d), 2 * j + 1)) ⇒ " +
			"            fst(L) < snd(L) ∧ " +
			"            fst(R) < snd(R) ∧ " +
			"            sector_between(L, J, R) ∧ " +
			"            sector_width(J, «unit») ≤ sector_width(root_sector(η), «unit») ∧ " +
			"            &1 / &3 ≤ gate_share(L, R, J) ∧ " +
			"            &1 / &3 ≤ gate_share(R, L, J) ∧ " +
			"            &1 / &2 - c * η ≤ gate_share(L, R, J) ∧ " +
			"            &1 / &2 - c * η ≤ gate_share(R, L, J) ∧ " +
			"            (∃I₁ I₂:prod(real, real). " +
			"                sector_within(I₁, L) ∧ " +
			"                sector_within(I₂, R) ∧ " +
			"                fst(I₁) < snd(I₁) ∧ " +
			"                snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂) ∧ " +
			"                (∀ξ ψ:(num → real). " +
			"                    ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ " +
			"                    (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)) ∧ " +
			"                (&1 - c * η) * sector_width(root_sector(η), «unit») ≤ " +
			"                min(sector_width(I₁, «unit»), sector_width(I₂, «unit»)))))",
		Abbrev: Abbrev{
			{Name: "unit", Text: "{depth_site(&1)}"},
			{Name: "rootMass", Text: "sector_width(root_sector(η), «unit»)"},
		},
	},
		func(a *Argument, n *Expr[Nat]) {
			_, _, shares := a.Unpack2As[Real, Real](TreeSectorShares.At(a.TermAs[Nat]("suc(n)")), "A", "δ")
			tree := a.Conjuncts(
				shares,
				"The share coefficient is positive",
				"The share cutoff is positive",
				"The share and width estimates extend one row beyond the leaves")
			_, _, sectors := a.Unpack2As[Real, Real](TreeGateSectors.At(n), "B", "ε")
			intervals := a.Conjuncts(
				sectors,
				"The width loss coefficient is positive",
				"The interval cutoff is positive",
				"Each gate admits equal intervals with compatible momenta")
			C, sum := a.LetAs[Real]("C", "&1 + A + B")
			bounds := a.Have(
				"One coefficient dominates both losses",
				"&1 ≤ C ∧ A ≤ C ∧ B ≤ C",
				ByArith(sum, tree[0], intervals[0]))
			a.Take(C)
			a.Take(a.TermAs[Real]("min(min(δ, ε), (&1 / &8) / C)"))
			a.Do(SplitConj(
				Case(
					"Both cutoffs and the reciprocal bound are positive",
					ByArith(tree[1], intervals[1], bounds)),
				Case(
					"Use the common cutoff throughout the tree",
					Derive(func(b *Argument) {
						η := b.FixAs[Real]("η")
						pitch := b.Assume()
						small := b.Have(
							"Both estimates apply and the loss is at most one eighth",
							"η ≤ δ ∧ η ≤ ε ∧ C * η ≤ &1 / &8",
							ByArith(pitch, bounds))
						gates := b.Conjuncts(
							GroupPremises(pitch, small, tree[2].At(η)),
							"The root width has a quadratic lower bound",
							"The root width has a quadratic upper bound",
							"The root lies between its children",
							"The near share is close to half",
							"The far share is close to half",
							"The near width has a lower bound",
							"The near width is at most the root width",
							"Every far width is bounded by the root width",
							"The children straddle each far parent with both shares close to half")
						mass := b.Have(
							"The quadratic lower bound makes the root width nonnegative",
							"&0 ≤ «rootMass»",
							ByArith(gates[0]))
						b.Do(SplitConj(
							Case(
								"The pitch and all far intervals satisfy the uniform bounds",
								SplitConj(
									Case(
										"Retain the pitch and root bounds",
										By(mass, small)),
									Case(
										"Even the last far row consists of parents in the extended tree",
										Derive(func(c *Argument) {
											level := c.FixAs[Nat]("a")
											i := c.FixAs[Nat]("i")
											node := c.Assume()
											c.Show(
												"The middle sector between two children has positive length",
												ByArith(
													node,
													gates[8].At(level, i),
													term_circuit.SectorBetweenDef.At(
														c.TermAs[Prod[Real, Real]]("far_sector(η, suc(a), 2 * i)"),
														c.TermAs[Prod[Real, Real]]("far_sector(η, a, i)"),
														c.TermAs[Prod[Real, Real]]("far_sector(η, suc(a), 2 * i + 1)"))))
										})))),
							Case(
								"Each gate admits the same bounds and a pair of inner intervals",
								Derive(func(c *Argument) {
									L := c.FixAs[Prod[Real, Real]]("L")
									J := c.FixAs[Prod[Real, Real]]("J")
									R := c.FixAs[Prod[Real, Real]]("R")
									triple := c.Assume()
									parent := c.Have(
										"The middle sector is a parent of the prescribed tree",
										"J = root_sector(η) ∨ (∃d j:num. d < n ∧ j < 2 ^ d ∧ J = far_sector(η, d, j))",
										By(triple))
									geometry := c.Have(
										"Identify the two children and read off the width and both share estimates",
										"L = gate_child(η, J, 0) ∧ "+
											"R = gate_child(η, J, 1) ∧ "+
											"sector_between(L, J, R) ∧ "+
											"sector_width(J, «unit») ≤ «rootMass» ∧ "+
											"|gate_share(L, R, J) - &1 / &2| ≤ A * η ∧ "+
											"|gate_share(R, L, J) - &1 / &2| ≤ A * η",
										Derive(func(d *Argument) {
											d.Do(triple.SplitDisj(
												LeftHolds(
													"At the root the first far sector is the right child",
													Given(func(e *Argument, root Fact) {
														e.Show(
															"Use the two root shares and the root width itself",
															By(
																root,
																gates[2],
																gates[3],
																gates[4],
																FarSectorDef,
																real_order_ring.LessEqRefl.At(e.TermAs[Real]("«rootMass»"))))
													})),
												RightHolds(
													"Far children have consecutive binary indices",
													Given(func(e *Argument, far Fact) {
														depth, j, address := e.Unpack2As[Nat, Nat](far, "d", "j")
														two := e.TermAs[Nat]("2")
														indices := e.Have(
															"Both indices have quotient j and their remainders distinguish the sides",
															"div(2 * j, 2) = j ∧ rem(2 * j, 2) = 0 ∧ div(2 * j + 1, 2) = j ∧ rem(2 * j + 1, 2) = 1",
															ByArith(
																nat_div_mod.DivModUniq.At(e.TermAs[Nat]("2 * j"), two, j, e.TermAs[Nat]("0")),
																nat_div_mod.DivModUniq.At(e.TermAs[Nat]("2 * j + 1"), two, j, e.TermAs[Nat]("1"))))
														children := e.Have(
															"The recursion gives the left and right children of this parent",
															"L = gate_child(η, J, 0) ∧ R = gate_child(η, J, 1)",
															By(indices, address, FarSectorDef))
														e.Show(
															"Apply the straddling and width estimates at the parent address",
															ByArith(address, children, gates[8].At(depth, j), gates[7].At(depth, j)))
													}))))
										}))
									left, right, inner := c.Unpack2As[Prod[Real, Real], Prod[Real, Real]](
										GroupPremises(pitch, small, parent, intervals[2].At(η, J)), "I₁", "I₂")
									ordered := c.Have(
										"The equally long inner intervals force both children to have positive length",
										"fst(L) < snd(L) ∧ fst(R) < snd(R)",
										ByArith(
											geometry,
											inner,
											plane_sector.SectorWithinDef.At(left, L),
											plane_sector.SectorWithinDef.At(right, R)))
									c.Do(SplitConj(
										Case(
											"A loss of at most one eighth leaves each share above one third",
											ByArith(ordered, pitch, small, bounds, geometry)),
										Case(
											"Keep the inner intervals and allow the common loss coefficient",
											Derive(func(d *Argument) {
												d.Take(left)
												d.Take(right)
												d.Do(SplitConj(
													Case(
														"The inclusions, equal lengths and momentum condition persist",
														By(geometry, inner)),
													Case(
														"The width estimate weakens with the larger coefficient",
														Derive(func(e *Argument) {
															fraction := e.Have(
																"The retained fraction can only decrease",
																"&1 - C * η ≤ &1 - B * η",
																ByArith(pitch, bounds))
															e.Show(
																"Scale the comparison by the nonnegative root width",
																ByArith(mass, fraction, inner))
														}))))
											}))))
								}))))
					}))))
		}),
})}
