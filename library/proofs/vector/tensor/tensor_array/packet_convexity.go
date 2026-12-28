package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketNetCostConvex — along affine depths, a uniform estimate for every
// zero-scale cost ensures that the readings are marker tests whenever the
// normalizing mass is positive. Their convexity survives the fixed offsets.
var PacketNetCostConvex = packetNetCostConvexThm{family.Add(registry.ProofEntry{
	Name: "PacketNetCostConvex",
	Key:  "prop_2f1b560778518ef9",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀w:(real → num → real). " +
			"∀s:set(real). " +
			"∀f y:real. " +
			"∀g:(real → real).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"&0 ≤ «width»",
			"∀a b r:real. w(r * a + (&1 - r) * b) = (λi:num. r * w(a, i) + (&1 - r) * w(b, i))",
			"∀u:real. " +
				"    u ∈ s ⇒ " +
				"    ∀D:(window_test → real). window_zero_cost(H, K, Θ, V, D) ⇒ |«net»(D, w(u)) - f - g(u)| ≤ y",
		},
		Conclusion: "real_convex_on(s, λu:real. «net»(C, w(u)) - f)",
		Abbrev: Abbrev{
			{Name: "width", Text: "sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "mass", Text: "&N * &calibration_batch(G) * «width»"},
			{Name: "reading", Text: "λz:(num → real). " +
				"    packet_reading(K, Θ, x, G, δ, μ, N, P, calibration_marker_top(G), 2 * N, φ, z)"},
			{Name: "net", Text: "λD:(window_test → real). λz:(num → real). " +
				"    packet_net_cost(D, K, Θ, x, G, δ, μ, N, P, 2 * N, φ, z)"},
			{Name: "background", Text: "window_test_pile(N, λα:num. packet_frame(K, Θ, x, G, δ, μ, P(α)))"},
			{Name: "capacity", Text: "Σ_{α<N} packet_capacity(x, G, P(α))"},
			{Name: "charge", Text: "λz:real. C(«reading»(w(z)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		marker := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀C:(window_test → real). " +
				"∀x:real. " +
				"∀G:num. " +
				"∀δ:complex. " +
				"∀μ:(num → num → num → complex). " +
				"∀N:num. " +
				"∀P:(num → tree_packet). " +
				"∀φ:(num → (num → num → complex) → num). " +
				"∀a:(num → real). " +
				"∀f g y:real.",
			Hypotheses: []string{
				"window_zero_cost(H, K, Θ, V, C)",
				"&0 < «mass»",
				"∀D:(window_test → real). window_zero_cost(H, K, Θ, V, D) ⇒ |«net»(D, a) - f - g| ≤ y",
			},
			Conclusion: "window_marker_test_on(K, Θ, «reading»(a))",
		}, func(
			arg *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			N *Expr[Nat],
			P *Arrow[Nat, TreePacket],
			φ *Arrow2[Nat, Fun2[Nat, Nat, Complex], Nat],
			a *Arrow[Nat, Real],
			f, g, y *Expr[Real],
			cost, positive, bound Fact,
		) {
			top := arg.TermAs[Real]("calibration_marker_top(G)")
			count := arg.TermAs[Nat]("2 * N")
			legs := arg.Have(
				"positive mass gives at least one packet and hence extra legs",
				"«reading»(a).legs ≠ «background».legs",
				ByArith(positive, At(marked_system.PacketReadingLegs, K, Θ, x, G, δ, μ, N, P, top, count, φ, a)))
			distinct := arg.Have(
				"The test differs from its background",
				"«background» ≠ «reading»(a)",
				By(legs))
			uniform := arg.Simplified(bound, Fwd(marked_system.PacketNetCostDef))
			upper := arg.Have(
				"Undo the normalization to bound the charge above the background",
				Statement{
					Binders:    "∀D:(window_test → real).",
					Hypotheses: []string{"window_zero_cost(H, K, Θ, V, D)"},
					Conclusion: "D(«reading»(a)) - D(«background») ≤ «capacity» + «mass» * (f + g + y)",
				},
				Derive(func(b *Argument) {
					D := b.FixAs[Fun[WindowTest, Real]]("D")
					admissible := b.Assume()
					net := b.Have(
						"Use the upper side of the discrepancy estimate",
						"(D(«reading»(a)) - D(«background») - «capacity») / «mass» ≤ f + g + y",
						ByArith(admissible, uniform.At(D)))
					unscaled := b.Have(
						"Multiply by the positive mass",
						"D(«reading»(a)) - D(«background») - «capacity» ≤ (f + g + y) * «mass»",
						By(
							net,
							positive,
							real_order_field.LessEqDivMulRight.At(
								b.TermAs[Real]("D(«reading»(a)) - D(«background») - «capacity»"),
								b.TermAs[Real]("f + g + y"),
								b.TermAs[Real]("«mass»"))))
					b.Show(
						"Restore the marker capacity",
						ByArith(unscaled))
				}))
			arg.Show(
				"the uniform estimate forces admissibility and all windows are markers",
				By(
					distinct,
					upper,
					cost,
					At(
						WindowTestOnOfUniformBound,
						H,
						K,
						Θ,
						V,
						C,
						arg.TermAs[WindowTest]("«reading»(a)"),
						arg.TermAs[WindowTest]("«background»"),
						arg.TermAs[Real]("«capacity» + «mass» * (f + g + y)")),
					At(marked_system.PacketReadingMarkerOn, K, Θ, x, G, δ, μ, N, P, top, count, φ, a)))
		})
		mixture := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀C:(window_test → real). " +
				"∀x:real. " +
				"∀G:num. " +
				"∀δ:complex. " +
				"∀μ:(num → num → num → complex). " +
				"∀N:num. " +
				"∀P:(num → tree_packet). " +
				"∀φ:(num → (num → num → complex) → num). " +
				"∀a b:(num → real). " +
				"∀r:real.",
			Hypotheses: []string{
				"window_zero_cost(H, K, Θ, V, C)",
				"window_marker_test_on(K, Θ, «reading»(a))",
				"window_marker_test_on(K, Θ, «reading»(b))",
				"&0 ≤ r",
				"r ≤ &1",
			},
			Conclusion: "C(«reading»(λi:num. r * a(i) + (&1 - r) * b(i))) ≤ " +
				"r * C(«reading»(a)) + (&1 - r) * C(«reading»(b))",
		}, func(
			arg *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			N *Expr[Nat],
			P *Arrow[Nat, TreePacket],
			φ *Arrow2[Nat, Fun2[Nat, Nat, Complex], Nat],
			a, b *Arrow[Nat, Real],
			r *Expr[Real],
			cost, left, right, lower, upper Fact,
		) {
			first := arg.Simplified(left, Fwd(marked_system.PacketReadingDef))
			second := arg.Simplified(right, Fwd(marked_system.PacketReadingDef))
			arg.Show(
				"both readings tap the same pile with the same letters",
				Simp(Fwd(marked_system.PacketReadingDef)),
				By(upper, lower, first, second, cost, WindowTapsConvexAt))
		})
		normalize := ctx.Lemma(Statement{
			Binders:    "∀a b c d e f g t:real.",
			Hypotheses: []string{"&0 < d", "c ≤ t * a + (&1 - t) * b"},
			Conclusion: "(c - e - f) / d - g ≤ t * ((a - e - f) / d - g) + (&1 - t) * ((b - e - f) / d - g)",
		}, func(arg *Argument, a, b, c, d, e, f, g, t *Expr[Real], positive, convex Fact) {
			arg.Show(
				"subtract the common charges and divide by a positive mass",
				ByArith(positive, convex))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			N *Expr[Nat],
			P *Arrow[Nat, TreePacket],
			φ *Arrow2[Nat, Fun2[Nat, Nat, Complex], Nat],
			w *Arrow2[Real, Nat, Real],
			s *Expr[Set[Real]],
			f, y *Expr[Real],
			g *Arrow[Real, Real],
			cost, width, affine, bound Fact,
		) {
			a.Do(Unfold(real_convex.RealConvexOnDef))
			u, v, t := a.FixAs[Real]("u"), a.FixAs[Real]("v"), a.FixAs[Real]("t")
			segment := a.Assume()
			nonzero := a.Unless(
				a.TermAs[Bool]("«mass» = &0"),
				"zero mass gives a constant charge",
				Given(func(b *Argument, zero Fact) {
					b.Show(
						"each quotient by zero vanishes",
						Simp(Fwd(marked_system.PacketNetCostDef)),
						zero.Rw(),
						Simp(Fwd(real_field.RealDivDef), Fwd(real_construction.InvZero)),
						ByArith())
				}))
			nonneg := a.Have(
				"the mass is nonnegative",
				"&0 ≤ «mass»",
				ByArith(width))
			positive := a.Have(
				"the remaining mass is positive",
				"&0 < «mass»",
				ByArith(nonzero, nonneg))
			first := a.TermAs[Fun[Nat, Real]]("w(u)")
			second := a.TermAs[Fun[Nat, Real]]("w(v)")
			left := a.Have(
				"the estimate at the first endpoint gives a marker test",
				"window_marker_test_on(K, Θ, «reading»(w(u)))",
				By(
					positive,
					segment,
					cost,
					bound.At(u),
					At(marker, H, K, Θ, V, C, x, G, δ, μ, N, P, φ, first, f, g.Apply(u), y)))
			right := a.Have(
				"the second endpoint also gives a marker test",
				"window_marker_test_on(K, Θ, «reading»(w(v)))",
				By(
					positive,
					segment,
					cost,
					bound.At(v),
					At(marker, H, K, Θ, V, C, x, G, δ, μ, N, P, φ, second, f, g.Apply(v), y)))
			charged := a.Have(
				"the affine depths give the weighted reading",
				"«charge»(t * u + (&1 - t) * v) ≤ t * «charge»(u) + (&1 - t) * «charge»(v)",
				By(
					segment,
					left,
					right,
					cost,
					affine.At(u, v, t),
					At(mixture, H, K, Θ, V, C, x, G, δ, μ, N, P, φ, first, second, t)))
			a.Show(
				"normalize by the same mass throughout",
				Simp(Fwd(marked_system.PacketNetCostDef)),
				By(
					charged,
					positive,
					At(
						normalize,
						a.TermAs[Real]("«charge»(u)"),
						a.TermAs[Real]("«charge»(v)"),
						a.TermAs[Real]("«charge»(t * u + (&1 - t) * v)"),
						a.TermAs[Real]("«mass»"),
						a.TermAs[Real]("C(«background»)"),
						a.TermAs[Real]("«capacity»"),
						f,
						t)))
		})
	}),
})}
