package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketGradientComparison transfers a field estimate through the
// filtered reading and the shadow. The quotient cost X and the field cost Y
// come as the two curves of a raw packet: both convex in the gradient, the
// field cost between zero and a bound growing with the share error, and the
// two agreeing beyond a gradient threshold. W includes the field degree.
// The common threshold precedes the packet, the system, and both curves.
// The comparison of the curves is needed only after the gain separates the
// remainder terms from the requested digits.
var RawPacketGradientComparison = rawPacketGradientComparisonThm{family.Add(registry.ProofEntry{
	Name: "RawPacketGradientComparison",
	Key:  "prop_71b343bd0f93da83",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀A:num. ∀R:real.",
		Hypotheses: []string{
			"nf_galois(E)",
			"&1 ≤ R",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀W:real. " +
			"∀r:real. " +
			"∀q:real. " +
			"∀K:real. " +
			"∀c:real. " +
			"∀d:real. " +
			"∀U:set(set(D)). " +
			"∀X:(real → D → real). " +
			"∀Y:(real → D → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, E, Θ, V, C) ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    tree_packet_on(E, x, G, B) ∧ " +
			"    B.markers = 0 ∧ " +
			"    &0 < «mass»(G) ∧ " +
			"    &0 ≤ h ∧ " +
			"    &0 ≤ W ∧ " +
			"    «target»(W, h) ≤ R * &G ^ 400 ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ R ∧ " +
			"    &0 ≤ q ∧ " +
			"    q ≤ R ∧ " +
			"    &0 ≤ K ∧ " +
			"    K ≤ R * &calibration_batch(G) * &G ^ 100 ∧ " +
			"    &0 ≤ c ∧ " +
			"    c ≤ R ∧ " +
			"    &0 ≤ d ∧ " +
			"    d ≤ R ∧ " +
			"    «charge»(C, Θ, G, δ, μ, B, h, «literal»(G)) ≤ «target»(W, h) ∧ " +
			"    ultra_on(U) ∧ " +
			"    «convex»(U, X) ∧ " +
			"    «convex»(U, Y) ∧ " +
			"    (∀z:real. " +
			"        ultra_below(U, λi:D. &0, Y(z)) ∧ " +
			"        ultra_below(U, " +
			"            Y(z), " +
			"            λi:D. " +
			"                (h + r * (c * «η»(G)) * |z|) * " +
			"                sector_width(root_sector(«η»(G)), {depth_site(&1)}) * " +
			"                (&calibration_batch(G) * W))) ∧ " +
			"    (∀z:real. " +
			"        &0 ≤ z ∧ &2 * (q * K) * h ≤ z ∧ &2 * (r * (c * «η»(G))) * (q * K) ≤ &1 ⇒ " +
			"        ultra_equal(U, X(z), Y(z))) ∧ " +
			"    ultra_below(U, λi:D. «mass»(G) * («target»(W, h) - «loss»(G, W, h, d)), Y(&0)) ∧ " +
			"    ultra_below(U, X(&0), λi:D. «mass»(G) * («charge»(C, Θ, G, δ, μ, B, h, f) + «η»(G))) ⇒ " +
			"    |«charge»(C, Θ, G, δ, μ, B, h, f) - «target»(W, h)| ≤ &1 / &G ^ A ∧ " +
			"    |«charge»(C, Θ, G, δ, μ, B, h, «literal»(G)) - «target»(W, h)| ≤ &1 / &G ^ A",
		Abbrev: Abbrev{
			{Name: "frame", Text: "λΘ:set(real). " +
				"λG:num. " +
				"λδ:complex. " +
				"λμ:(num → num → num → complex). " +
				"λB:tree_packet. " +
				"    packet_frame(E, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "λΘ:set(real). " +
				"λG:num. " +
				"λδ:complex. " +
				"λμ:(num → num → num → complex). " +
				"λB:tree_packet. " +
				"    packet_output(E, Θ, x, G, δ, μ, B)"},
			{Name: "literal", Text: "λG:num. literal_code(E, calibration_batch(G))"},
			{Name: "charge", Text: "λC:(window_test → real). " +
				"λΘ:set(real). " +
				"λG:num. " +
				"λδ:complex. " +
				"λμ:(num → num → num → complex). " +
				"λB:tree_packet. " +
				"λh:real. " +
				"λu:((num → complex) → num). " +
				"    packet_net_cost(C, " +
				"        E, " +
				"        Θ, " +
				"        x, " +
				"        G, " +
				"        δ, " +
				"        μ, " +
				"        1, " +
				"        λα:num. B, " +
				"        1, " +
				"        λj:num. λy:(num → num → complex). u(y(0)), " +
				"        λj:num. h)"},
			{Name: "η", Text: "λG:num. calibration_pitch(G)"},
			{Name: "mass", Text: "λG:num. " +
				"    &calibration_batch(G) * sector_width(root_sector(«η»(G)), {depth_site(&1)})"},
			{Name: "target", Text: "λW:real. λh:real. W * h"},
			{Name: "convex", Text: "λU:set(set(D)). λP:(real → D → real). ∀s v a:real. " +
				"    &0 ≤ a ∧ a ≤ &1 ⇒ " +
				"    ultra_below(U, P((&1 - a) * s + a * v), λi:D. (&1 - a) * P(s, i) + a * P(v, i))"},
			{Name: "slope", Text: "λG:num. λW:real. λr:real. λc:real. «mass»(G) * W * r * (c * «η»(G))"},
			{Name: "loss", Text: "λG:num. λW:real. λh:real. λd:real. " +
				"    «target»(W, h) * d * (&1 / real_sqrt(&calibration_batch(G)) + «η»(G))"},
			{Name: "gap", Text: "λG:num. λr:real. λc:real. λq:real. λK:real. " +
				"    &2 * (&2 * r * (c * «η»(G))) * (q * K) ≤ &1"},
			{Name: "rise", Text: "λG:num. λW:real. λh:real. λr:real. λc:real. λu:real. " +
				"    (h + r * (c * «η»(G)) * |u|) * " +
				"    sector_width(root_sector(«η»(G)), {depth_site(&1)}) * " +
				"    (&calibration_batch(G) * W)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		equalBelow := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀f g:(D → real).",
			Hypotheses: []string{
				"ultra_on(U)",
				"ultra_equal(U, f, g)",
			},
			Conclusion: "ultra_below(U, f, g)",
		}, func(a *Argument, U *Expr[Set[Set[D]]], f, g *Arrow[D, Real], filter, equal Fact) {
			a.Do(Unfold(probe_limit.UltraBelowDef))
			e := a.FixAs[Real]("e")
			positive := a.Assume()
			distance := a.Unfolded(equal, probe_limit.UltraEqualDef)
			oneSide := a.Have(
				"Absolute error bounds each directed error",
				"∀i:D. |f(i) - g(i)| < e ⇒ f(i) < g(i) + e",
				ByArith())
			larger := a.Have(
				"The comparison holds on a larger set",
				"{i:D | |f(i) - g(i)| < e} ⊆ {i:D | f(i) < g(i) + e}",
				BySets(oneSide))
			a.Show(
				"The larger set still belongs to the filter",
				By(filter, distance.At(e), positive, larger, ultrafilter.UltraOnDef.At(U)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			A *Expr[Nat],
			R *Expr[Real],
			galois, unit Fact,
		) {
			_, budget := a.UnpackAs[Nat](GroupPremises(unit, RawUniformBudget.At(A, R)), "J")
			_, frames := a.UnpackAs[Nat](GroupPremises(galois, PacketShadowExists.At(E, x)), "L")
			a.Take(a.TermAs[Nat]("J + L"))
			H := a.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
			Θ := a.FixAs[Set[Real]]("Θ")
			V := a.FixAs[Set[Set[Nat]]]("V")
			C := a.FixAs[Fun[WindowTest, Real]]("C")
			G := a.FixAs[Nat]("G")
			δ := a.FixAs[Complex]("δ")
			μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
			B := a.FixAs[TreePacket]("B")
			f := a.FixAs[Fun[Fun[Nat, Complex], Nat]]("f")
			a.FixAs[Real]("h")
			a.FixAs[Real]("W")
			r := a.FixAs[Real]("r")
			q := a.FixAs[Real]("q")
			K := a.FixAs[Real]("K")
			c := a.FixAs[Real]("c")
			d := a.FixAs[Real]("d")
			U := a.FixAs[Set[Set[D]]]("U")
			X := a.FixAs[Fun2[Real, D, Real]]("X")
			Y := a.FixAs[Fun2[Real, D, Real]]("Y")

			p := a.Conjuncts(
				a.Assume(),
				"The joint threshold is reached",
				"The zero-scale cost",
				"The batch ring",
				"The packet",
				"There are no markers",
				"Positive normalizing mass",
				"Nonnegative height",
				"Nonnegative width with degree included",
				"The capacity growth bound",
				"Nonnegative depth",
				"The depth bound",
				"Nonnegative reciprocal share",
				"The reciprocal share bound",
				"Nonnegative digit count",
				"The bound on the largest digit count",
				"Nonnegative error coefficient for the shares",
				"The share coefficient bound",
				"Nonnegative field deficit coefficient",
				"The field coefficient bound",
				"The upper bound from the leaves",
				"The realizing ultrafilter",
				"The quotient cost is convex",
				"The field cost is convex",
				"The field cost is nonnegative and grows at most with the share error",
				"Beyond the gradient threshold the two costs agree",
				"The field estimate at zero gradient",
				"The shadow comparison at zero gradient")
			threshold, cost, ring, packet, empty := p[0], p[1], p[2], p[3], p[4]
			positiveMass, heightSign, widthSign, capacityBound := p[5], p[6], p[7], p[8]
			depthSign, depthBound, shareSign, shareBound := p[9], p[10], p[11], p[12]
			countSign, countBound := p[13], p[14]
			shareErrorSign, shareErrorBound, fieldErrorSign, fieldErrorBound := p[15], p[16], p[17], p[18]
			literalUpper, filter := p[19], p[20]
			convexQuotient, convexField, bounds, agree := p[21], p[22], p[23], p[24]
			fieldLower, shadowUpper := p[25], p[26]
			large := a.Have(
				"The budget and the frame construction apply together",
				"J ≤ G ∧ L ≤ G",
				ByArith(threshold))
			shadow := a.Have(
				"Use the chosen frame and its output",
				"packet_shadow(E, Θ, x, G, δ, μ, B, «frame»(Θ, G, δ, μ, B), «output»(Θ, G, δ, μ, B))",
				By(large, ring, packet, frames.At(G, Θ, δ, μ, B), PacketShadowChoice.At(E, Θ, x, G, δ, μ, B)))
			order := a.Have(
				"The literal label determines the given output label",
				"«charge»(C, Θ, G, δ, μ, B, h, f) ≤ «charge»(C, Θ, G, δ, μ, B, h, «literal»(G))",
				By(
					cost,
					a.Unfolded(shadow, PacketShadowDef),
					empty,
					positiveMass,
					RawPacketLiteralDominates.At(H, E, Θ, V, C, x, G, δ, μ, B, f, a.TermAs[Real]("h"))))
			mass := a.TermAs[Real]("«mass»(G)")
			target := a.TermAs[Real]("«target»(W, h)")
			nonnegative := a.Have(
				"Both the mass and the target are nonnegative",
				"&0 ≤ «mass»(G) ∧ &0 ≤ «target»(W, h)",
				ByArith(positiveMass, heightSign, widthSign))
			errors := a.Have(
				"The same budget gives the gap and bounds the three losses",
				"«gap»(G, r, c, q, K) ∧ "+
					"«mass»(G) * («loss»(G, W, h, d) + «η»(G)) + "+
					"&2 * («mass»(G) * «target»(W, h) * r * (c * «η»(G))) * (&2 * (q * K)) ≤ "+
					"«mass»(G) * (&1 / &G ^ A)",
				By(
					large,
					nonnegative,
					capacityBound,
					depthSign,
					depthBound,
					shareSign,
					shareBound,
					countSign,
					countBound,
					shareErrorSign,
					shareErrorBound,
					fieldErrorSign,
					fieldErrorBound,
					budget.At(G, mass, target, r, q, K, c, d)))
			b, radius := a.LetAs[Real]("b", "&2 * (q * K) * h")
			twice := a.TermAs[Real]("&2 * b")
			growth := a.Have(
				"The field cost at any gradient is bounded by its value at the radius plus a linear term",
				"∀u:real. ultra_below(U, Y(u), λi:D. Y(b, i) + «mass»(G) * W * h + «slope»(G, W, r, c) * |u|)",
				Derive(func(on *Argument) {
					u := on.FixAs[Real]("u")
					shift := on.Have(
						"The upper bound shifted by the nonnegative cost at the radius",
						"ultra_below(U, "+
							"    λi:D. «rise»(G, W, h, r, c, u), "+
							"    λi:D. Y(b, i) + «mass»(G) * W * h + «slope»(G, W, r, c) * |u|)",
						Derive(func(in *Argument) {
							in.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
							in.FixAs[Real]("e")
							positive := in.Assume()
							estimate := in.Have(
								"Where the cost at the radius is almost nonnegative the shifted bound dominates",
								Statement{
									Binders:    "∀i:D.",
									Hypotheses: []string{"&0 < Y(b, i) + e"},
									Conclusion: "«rise»(G, W, h, r, c, u) < " +
										"Y(b, i) + «mass»(G) * W * h + «slope»(G, W, r, c) * |u| + e",
								},
								ByArith())
							inclusion := in.Have(
								"The lower comparison set suffices",
								"{i:D | &0 < Y(b, i) + e} ⊆ "+
									"{i:D | «rise»(G, W, h, r, c, u) < Y(b, i) + «mass»(G) * W * h + «slope»(G, W, r, c) * |u| + e}",
								BySets(estimate))
							lower := in.Simplified(bounds, Fwd(probe_limit.UltraBelowDef))
							in.Show(
								"Use the lower comparison at the same tolerance",
								By(filter, lower.At(b), positive, inclusion, ultrafilter.UltraOnDef.At(U)))
						}))
					on.Show(
						"Apply the upper estimate at the signed gradient",
						By(
							filter,
							bounds.At(u),
							shift,
							probe_limit.UltraBelowTransitive.At(
								U,
								on.TermAs[Fun[D, Real]]("Y(u)"),
								on.TermAs[Fun[D, Real]]("λi:D. «rise»(G, W, h, r, c, u)"),
								on.TermAs[Fun[D, Real]]("λi:D. Y(b, i) + «mass»(G) * W * h + «slope»(G, W, r, c) * |u|"))))
				}))
			midpoint := a.Have(
				"The quotient cost at the radius lies below the chord from zero to twice the radius",
				"ultra_below(U, X(b), λi:D. (X(&0, i) + X(&2 * b, i)) / &2)",
				Derive(func(on *Argument) {
					average := on.Have(
						"Both affine combinations are midpoints",
						"(&1 - &1 / &2) * &0 + &1 / &2 * (&2 * b) = b ∧ "+
							"(λi:D. (&1 - &1 / &2) * X(&0, i) + &1 / &2 * X(&2 * b, i)) = λi:D. (X(&0, i) + X(&2 * b, i)) / &2",
						ByArith())
					unit := on.Have(
						"The half weight lies in the unit interval",
						"&0 ≤ &1 / &2 ∧ &1 / &2 ≤ &1",
						ByArith())
					on.Show(
						"Apply convexity at equal weights",
						By(average, unit, convexQuotient.At(on.TermAs[Real]("&0"), twice, on.TermAs[Real]("&1 / &2"))))
				}))
			tail := a.Have(
				"At the radius and twice the radius the two costs agree, so each lies below the other",
				"ultra_below(U, Y(b), X(b)) ∧ ultra_below(U, X(&2 * b), Y(&2 * b))",
				Derive(func(on *Argument) {
					valid := on.Have(
						"Both radii lie in the region of agreement",
						"&0 ≤ b ∧ b ≤ b ∧ &0 ≤ &2 * b ∧ b ≤ &2 * b ∧ &2 * (r * (c * «η»(G))) * (q * K) ≤ &1",
						ByArith(radius, countSign, heightSign, shareSign, errors))
					on.Show(
						"Read the agreement in the two opposite directions",
						By(
							filter,
							valid,
							agree.At(b),
							agree.At(twice),
							probe_limit.UltraEqualSym.At(U, on.TermAs[Fun[D, Real]]("X(b)"), on.TermAs[Fun[D, Real]]("Y(b)")),
							At(equalBelow, U, on.TermAs[Fun[D, Real]]("Y(b)"), on.TermAs[Fun[D, Real]]("X(b)")),
							At(equalBelow, U, on.TermAs[Fun[D, Real]]("X(&2 * b)"), on.TermAs[Fun[D, Real]]("Y(&2 * b)"))))
				}))
			pitch := a.Have(
				"The pitch is positive",
				"&0 < «η»(G)",
				By(CalibrationPitchDef.At(G), real_exp_log.ExpPositive.At(a.TermAs[Real]("-log(&G) ^ 4"))))
			signs := a.Have(
				"Both the comparison distance and the slope bound are nonnegative",
				"&0 ≤ b ∧ &0 ≤ «slope»(G, W, r, c)",
				ByArith(
					radius,
					positiveMass,
					heightSign,
					widthSign,
					depthSign,
					shareSign,
					countSign,
					shareErrorSign,
					pitch))
			total := a.Have(
				"Include the height in the distance to the comparison point",
				"«mass»(G) * («loss»(G, W, h, d) + «η»(G)) + &2 * «slope»(G, W, r, c) * b ≤ "+
					"«mass»(G) * (&1 / &G ^ A)",
				ByArith(radius, errors))
			a.Show(
				"Extrapolate and use the two one-sided bounds for the packet costs",
				By(
					filter,
					signs,
					convexField,
					growth,
					midpoint,
					tail,
					positiveMass,
					fieldLower,
					shadowUpper,
					order,
					literalUpper,
					total,
					RawCostBounds.At(
						U,
						X,
						Y,
						b,
						a.TermAs[Real]("«slope»(G, W, r, c)"),
						a.TermAs[Real]("«mass»(G) * W * h"),
						mass,
						target,
						a.TermAs[Real]("«loss»(G, W, h, d)"),
						a.TermAs[Real]("«η»(G)"),
						a.TermAs[Real]("«charge»(C, Θ, G, δ, μ, B, h, f)"),
						a.TermAs[Real]("«charge»(C, Θ, G, δ, μ, B, h, «literal»(G))"),
						a.TermAs[Real]("&1 / &G ^ A"))))
		})
	}),
})}
