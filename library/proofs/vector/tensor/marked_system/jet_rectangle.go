package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// JetRectangleWindow — a rectangular reading on the band of radii
// from l to u is an admissible jet window. On the cone its energy
// above the floor is at most u times the height.
var JetRectangleWindow = jetRectangleWindowThm{family.Add(registry.ProofEntry{
	Name: "JetRectangleWindow",
	Key:  "prop_8888a1c4f7ee2890",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀κ:real. ∀L m j n:num. ∀I:prod(real, real). ∀a ε l u:real.",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"&0 < l",
			"l < u",
			"&0 ≤ ε",
			"0 < L",
			"0 < n",
			"j + n ≤ L + 1",
			"L < m",
			"n ≤ p ^ (m - L)",
			"u * ε ≤ &n * (κ * log(&p))",
		},
		Conclusion: "arithmetic_jet_window(p, κ, L, m, j, n, I, a, «profile»)",
		Abbrev: Abbrev{
			{Name: "Borel", Text: "borel_sets(euclidean_topology(2))"},
			{Name: "band", Text: "{ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) ≤ u}"},
			{Name: "profile", Text: "window_rectangle(a, a + ε, «band»)"},
			{Name: "inner", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ l ≤ ξ(1)}"},
			{Name: "outer", Text: "{ξ:num → real | ξ ∈ vec_plane ∧ ξ(1) ≤ u}"},
			{Name: "display", Text: "λξ:(num → real). COND(ξ ∈ momentum_cone(I), «profile»(ξ), a)"},
			{Name: "indicator", Text: "λξ:(num → real). COND(ξ ∈ «band», ε, &0)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			measurable := ctx.Lemma("∀I:prod(real, real). ∀a ε l u:real. "+
				"    real_measurable(vec_plane, «Borel», «display»)",
				func(arg *Argument, I *Expr[Prod[Real, Real]], a, ε, l, u *Expr[Real]) {
					plane := arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
					borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«Borel»")
					sigma := arg.Have(
						"the Borel sets form a sigma algebra on the plane",
						"sigma_algebra_on(vec_plane, «Borel»)",
						Simp(Fwd(euclidean.VecPlaneDef)),
						By(product_coordinates.BorelSetsSigmaAlgebra))
					radius := arg.Have(
						"the second coordinate gives a measurable radius",
						"real_measurable(vec_plane, «Borel», λξ:(num → real). ξ(1))",
						Simp(Fwd(euclidean.VecPlaneDef)),
						By(product_coordinates.CoordinateMeasurable))
					inner := arg.Have(
						"the lower cutoff is Borel",
						"«inner» ∈ «Borel»",
						By(sigma, radius, measurable_function.RealMeasurableAtLeast))
					outer := arg.Have(
						"the upper cutoff is Borel",
						"«outer» ∈ «Borel»",
						By(sigma, radius, measurable_function.RealMeasurableAtMost))
					region := arg.Have(
						"cut the cone by the two half planes",
						"«band» = momentum_cone(I) ∩ «inner» ∩ «outer»",
						Simp(Fwd(tensor_window.MomentumConeDef)),
						BySets())
					band := arg.Have(
						"finite intersections preserve measurability",
						"«band» ∈ «Borel»",
						By(
							region,
							window_product_formula.MomentumConeBorel.At(I),
							inner,
							outer,
							sigma,
							sigma_algebra.SigmaFiniteOperations.At(plane, borel)))
					formula := arg.Have(
						"the extended profile is a constant plus a scaled indicator",
						"«display» = λξ:(num → real). a + «indicator»(ξ)",
						Simp(Fwd(tensor_window.WindowRectangleDef)),
						Funext(),
						Derive(func(b *Argument) {
							b.Fix("ξ")
							inside := b.Have(
								"the band lies inside the cone",
								"ξ ∈ «band» ⇒ ξ ∈ momentum_cone(I)",
								BySets())
							b.Show(
								"the extension leaves the indicator unchanged",
								ByArith(inside))
						}))
					arg.Show(
						"add the floor to the measurable indicator",
						formula.Rw(),
						By(
							sigma,
							band,
							measurable_function.RealMeasurableConst.At(plane, borel, a),
							measurable_function.RealMeasurableIndicator.At(
								plane, borel, arg.TermAs[Set[Fun[Nat, Real]]]("«band»"), ε),
							measurable_function.RealMeasurableAdd.At(
								plane,
								borel,
								arg.TermAs[Fun[Fun[Nat, Real], Real]]("λξ:(num → real). a"),
								arg.TermAs[Fun[Fun[Nat, Real], Real]]("«indicator»"))))
				})
			return ctx.Theorem(headline, func(
				arg *Argument,
				p *Expr[Nat],
				κ *Expr[Real],
				L, m, j, n *Expr[Nat],
				I *Expr[Prod[Real, Real]],
				a, ε, l, u *Expr[Real],
				sector, positive, ordered, height, nonzero, precision, length, root, power, budget Fact,
			) {
				values := arg.Have(
					"on the cone only the two radial cutoffs matter",
					"∀ξ:(num → real). ξ ∈ momentum_cone(I) ⇒ «profile»(ξ) = COND(l ≤ ξ(1) ∧ ξ(1) ≤ u, a + ε, a)",
					Simp(Fwd(tensor_window.WindowRectangleDef)),
					BySets())
				outside := arg.Have(
					"outside the band the profile equals the floor",
					"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ «profile»(ξ) = a",
					arg.ForEach(func(ξ *Expr[Fun[Nat, Real]]) Action { return ByArith(values.At(ξ)) }))
				bounded := arg.Have(
					"the floor and the top bound all values",
					"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ a ≤ «profile»(ξ) ∧ «profile»(ξ) ≤ a + ε",
					arg.ForEach(func(ξ *Expr[Fun[Nat, Real]]) Action { return ByArith(values.At(ξ), height) }))
				radial := arg.Have(
					"points of equal radius have equal readings",
					Statement{
						Binders:    "∀ξ η:(num → real).",
						Hypotheses: []string{"ξ ∈ momentum_cone(I)", "η ∈ momentum_cone(I)", "ξ(1) = η(1)"},
						Conclusion: "«profile»(ξ) = «profile»(η)",
					},
					Derive(func(b *Argument) {
						ξ := b.FixAs[Fun[Nat, Real]]("ξ")
						η := b.FixAs[Fun[Nat, Real]]("η")
						b.Show(
							"apply the same cutoffs to both points",
							By(values.At(ξ), values.At(η)))
					}))
				energy := arg.Have(
					"energy above the floor cannot exceed the outer radius times the height",
					"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * («profile»(ξ) - a) ≤ u * ε",
					arg.ForEach(func(ξ *Expr[Fun[Nat, Real]]) Action {
						return ByArith(values.At(ξ), height, ordered, positive)
					}))
				window := arg.Have(
					"the profile is a window supported away from the origin",
					"momentum_window(I, a, «profile»)",
					Unfold(tensor_window.MomentumWindowDef),
					Unfold(tensor_window.MomentumProfileDef),
					SplitConjAll(
						Case(
							"the extension by the floor is measurable",
							By(At(measurable, I, a, ε, l, u))),
						Case(
							"the top gives a uniform bound",
							Witness(arg.TermAs[Real]("a + ε")),
							By(bounded)),
						Case(
							"the inner cutoff is positive",
							Witness(l),
							By(outside, positive)),
						Case(
							"use the endpoints as a compact radial range",
							Witness(l),
							Witness(u),
							By(outside, ordered, positive))))
				capacity := arg.Have(
					"the precision fits in the root index",
					"&n ≤ &p ^ (m - L)",
					ByArith(power, real_pow.OfNumPow.At(p, arg.TermAs[Nat]("m - L"))))
				unit := arg.Have(
					"The positive precision and nonnegative energy force a nonnegative unit cost",
					"&0 ≤ κ * log(&p)",
					ByArith(precision, positive, ordered, height, budget))
				limit := arg.Have(
					"the root power therefore covers the energy budget",
					"u * ε ≤ &p ^ (m - L) * (κ * log(&p))",
					ByArith(capacity, unit, budget))
				frame := arg.Have(
					"the profile descends to the frame",
					Statement{
						Binders:    "∀ξ:(num → real).",
						Hypotheses: []string{"ξ ∈ momentum_cone(I)", "&0 < ξ(1)"},
						Conclusion: "ξ(1) * («profile»(ξ) - a) ≤ &p ^ (m - L) * (κ * log(&p))",
					},
					arg.ForEach(func(ξ *Expr[Fun[Nat, Real]]) Action { return ByArith(energy.At(ξ), limit) }))
				request := arg.Have(
					"the precision covers the energy on every ray",
					Statement{
						Binders:    "∀ξ:(num → real).",
						Hypotheses: []string{"ξ ∈ momentum_cone(I)", "&0 < ξ(1)"},
						Conclusion: "ξ(1) * («profile»(ξ) - a) ≤ &n * (κ * log(&p))",
					},
					arg.ForEach(func(ξ *Expr[Fun[Nat, Real]]) Action { return ByArith(energy.At(ξ), budget) }))
				arg.Show(
					"the radial window fits both the frame and the jet order",
					Unfold(arithmetic_jet.ArithmeticJetWindowDef),
					Unfold(arithmetic_jet.WittFrameBoundDef),
					By(sector, window, nonzero, root, frame, precision, length, radial, request))
			})
		}),
})}

// GateJetProduct — a fragment of the product of two rectangular jets carries
// their combined order at a third of the height. The two input bands accommodate
// every equilibrium share within ε of one half.
var GateJetProduct = gateJetProductThm{family.Add(registry.ProofEntry{
	Name: "GateJetProduct",
	Key:  "prop_ba47572cadb3e3c",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j₁ j₂:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I₁ I₂ J I:prod(real, real). " +
			"∀ε τ a b:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x₁ x₂ y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₁, n, I₁, &0, «child»(I₁))",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₂, n, I₂, &0, «child»(I₂))",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j₁ + j₂, n, J, &0, «parent»)",
			"sector_between(I₁, J, I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"window_context(jet_system(𝒥), C)",
			"«tempered»(I₁, x₁)",
			"«tempered»(I₂, x₂)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₁), x₁)",
			"window_supplied(jet_system(𝒥), C, «tap»(I₂), x₂)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₁, I₁, «child»(I₁)), x₁)",
			"window_supplied(jet_system(𝒥), C, «jet»(j₂, I₂, «child»(I₂)), x₂)",
			"probe_limit_fragment(jet_system(𝒥).filter, " +
				"    window_field(jet_system(𝒥)), " +
				"    window_valuation(jet_system(𝒥)), " +
				"    window_price(jet_system(𝒥)), " +
				"    C, " +
				"    λz:prod(num, D). additive_group(Q(z)), " +
				"    I, " +
				"    J, " +
				"    λz:prod(num, D). λe:(num → num). Q(z).mul(x₁(z, e), x₂(z, e)), " +
				"    y)",
			"&1 / &2 - ε ≤ gate_share(I₁, I₂, J)",
			"&1 / &2 - ε ≤ gate_share(I₂, I₁, J)",
			"ε ≤ &1 / &6",
			"&0 ≤ τ",
			"&0 ≤ a",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, «jet»(j₁ + j₂, J, «parent»), y)",
		Abbrev: Abbrev{
			{Name: "tempered", Text: "λB:prod(real, real). λv:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_tempered(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        window_price(jet_system(𝒥)), " +
				"        C, " +
				"        λz:prod(num, D). additive_group(Q(z)), " +
				"        B, " +
				"        v)"},
			{Name: "tap", Text: "λB:prod(real, real). λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), B, depth_site(&0))"},
			{Name: "jet", Text: "λj:num. λB:prod(real, real). λw:((num → real) → real). " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, B, &0, w)"},
			{Name: "child", Text: "λB:prod(real, real). " +
				"    window_rectangle(&0, " +
				"        τ, " +
				"        {ξ:num → real | " +
				"            ξ ∈ momentum_cone(B) ∧ (&1 / &2 - ε) * a ≤ ξ(1) ∧ ξ(1) ≤ (&1 / &2 + ε) * b})"},
			{Name: "parent", Text: "window_rectangle(&0, " +
				"    τ / &3, " +
				"    {ξ:num → real | ξ ∈ momentum_cone(J) ∧ a ≤ ξ(1) ∧ ξ(1) ≤ b})"},
		},
	},
		func(
			arg *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			𝒥 *Expr[arithmetic_jet.JetFrame[D]],
			L, m, n, j1, j2 *Expr[Nat],
			Q *Arrow[Prod[Nat, D], module_record.RingOps[Nat]],
			ρ *Arrow2[Prod[Nat, D], Complex, Nat],
			g *Expr[Permutation[Complex]],
			I1, I2, J, I *Expr[Prod[Real, Real]],
			ε, τ, a, b *Expr[Real],
			C *Arrow[Prod[Nat, D], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			x1, x2, y *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
			frame, quotient, label, first, second, output, between, withinFirst, withinSecond Fact,
			context, temperedFirst, temperedSecond, tappedFirst, tappedSecond, suppliedFirst, suppliedSecond Fact,
			fragment, lowerFirst, lowerSecond, small, top, start Fact,
		) {
			heights := arg.Have(
				"each child of positive order covers the output height at every equilibrium",
				Statement{
					Binders: "∀s₁ s₂ s l₁ l₂ r:real.",
					Hypotheses: []string{
						"gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂)",
						"&0 < r",
					},
					Conclusion: "(0 < j₁ ⇒ " +
						"    r * («parent»(λk:num. r * slope_direction(s, k)) - &0) ≤ " +
						"    l₁ * r * («child»(I₁, λk:num. l₁ * r * slope_direction(s₁, k)) - &0)) ∧ " +
						"(0 < j₂ ⇒ " +
						"    r * («parent»(λk:num. r * slope_direction(s, k)) - &0) ≤ " +
						"    l₂ * r * («child»(I₂, λk:num. l₂ * r * slope_direction(s₂, k)) - &0))",
				},
				Derive(func(point *Argument) {
					s1, s2, s := point.FixAs[Real]("s₁"), point.FixAs[Real]("s₂"), point.FixAs[Real]("s")
					l1, l2, r := point.FixAs[Real]("l₁"), point.FixAs[Real]("l₂"), point.FixAs[Real]("r")
					equilibrium := point.Assume()
					point.Show(
						"apply the weighted rectangle bound at this radius",
						ByArith(
							equilibrium,
							lowerFirst,
							lowerSecond,
							small,
							top,
							start,
							GateJetRectangle.At(I1, I2, J, s1, s2, s, l1, l2, ε, r, τ, a, b)))
				}))
			arg.Show(
				"the fragment of the product carries the sum of the two orders",
				By(
					frame,
					quotient,
					label,
					first,
					second,
					output,
					between,
					withinFirst,
					withinSecond,
					context,
					temperedFirst,
					temperedSecond,
					tappedFirst,
					tappedSecond,
					suppliedFirst,
					suppliedSecond,
					fragment,
					heights,
					arithmetic_jet.ArithmeticJetProduct.At(
						H,
						𝒥,
						L,
						m,
						n,
						j1,
						j2,
						Q,
						ρ,
						g,
						I1,
						I2,
						J,
						I,
						arg.TermAs[Real]("&0"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("«child»(I₁)"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("«child»(I₂)"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("«parent»"),
						C,
						x1,
						x2,
						y)),
			)
		}),
})}
