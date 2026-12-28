package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketRaisedBound passes an upper bound on the cost of raising the
// frame to the net cost of a label. The tapped frame does not lose value under
// the raising, while the label costs at most zero in the limit afterwards.
var RawPacketRaisedBound = rawPacketRaisedBoundThm{family.Add(registry.ProofEntry{
	Name: "RawPacketRaisedBound",
	Key:  "prop_5fe0cbf6d44a5490",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀T:window_test. " +
			"∀R:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"ultra_on(«U»)",
			"∀J:window_test. " +
				"    window_test_on(K, Θ, J) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, J), λz:prod(num, num). C(J))",
			"window_test_on(K, Θ, «frame»)",
			"«frame».masks = 0",
			"«frame».windows = 0",
			"B.markers = 0",
			"&0 < «mass»",
			"{z:prod(num, num) | " +
				"    «value»(T, z) ≤ «value»(«frame», z) + «mass» * R ∧ «value»(«direct», z) ≤ «after»(z)} ∈ " +
				"«U»",
			"ultra_below(«U», λz:prod(num, num). «after»(z) - «value»(T, z), λz:prod(num, num). &0)",
		},
		Conclusion: "«net» ≤ R",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "direct", Text: "window_test_taps(«frame», " +
				"    1, " +
				"    λj:num. λy:(num → num). f(«output»(y)), " +
				"    λj:num. h)"},
			{Name: "mass", Text: "&calibration_batch(G) * " +
				"sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "net", Text: "packet_net_cost(C, " +
				"    K, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    1, " +
				"    λα:num. B, " +
				"    1, " +
				"    λj:num. λy:(num → num → complex). f(y(0)), " +
				"    λj:num. h)"},
			{Name: "value", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_value(window_field(rescaled_system(V, Z), z), " +
				"        window_price(rescaled_system(V, Z), z), " +
				"        window_test_body(window_field(rescaled_system(V, Z), z), T))"},
			{Name: "after", Text: "λz:prod(num, num). " +
				"    cone_value(window_field(rescaled_system(V, Z), z), " +
				"        window_price(rescaled_system(V, Z), z), " +
				"        cone_tap(window_field(rescaled_system(V, Z), z), " +
				"            window_test_body(window_field(rescaled_system(V, Z), z), T), " +
				"            λy:(num → num). f(«output»(y)), " +
				"            depth_site(h)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		compare := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀F G X Y:(D → real). ∀a b:real.",
			Hypotheses: []string{
				"ultra_on(U)",
				"«bounds» ∈ U",
				"ultra_equal(U, λi:D. X(i) - F(i), λi:D. a)",
				"ultra_below(U, λi:D. Y(i) - G(i), λi:D. &0)",
			},
			Conclusion: "a ≤ b",
			Abbrev:     Abbrev{{Name: "bounds", Text: "{i:D | G(i) ≤ F(i) + b ∧ X(i) ≤ Y(i)}"}},
		},
			func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				F, G, X, Y *Arrow[D, Real],
				a, b *Expr[Real],
				proper, large, first, second Fact) {
				close := arg.Have(
					"The two approximation errors bound the excess",
					"∀e:real. &0 < e ⇒ a - b < &2 * e",
					Derive(func(c *Argument) {
						c.FixAs[Real]("e")
						positive := c.Assume()
						left := c.Have(
							"The original increment is near its limit",
							"{i:D | |X(i) - F(i) - a| < e} ∈ U",
							By(positive, c.Simplified(first, Fwd(probe_limit.UltraEqualDef))))
						right := c.Have(
							"The extra cost after raising is below the tolerance",
							"{i:D | Y(i) - G(i) < e} ∈ U",
							ByArith(positive, c.Simplified(second, Fwd(probe_limit.UltraBelowDef)).At(c.TermAs[Real]("e"))))
						_, near := c.ObtainAs[D](
							"Three large sets share an index; both estimates hold at one satisfying the frame bounds",
							"∃i:D. G(i) ≤ F(i) + b ∧ X(i) ≤ Y(i) ∧ |X(i) - F(i) - a| < e ∧ Y(i) - G(i) < e",
							By(
								proper,
								large,
								left,
								right,
								ultrafilter.UltraCommonIndex.At(
									U,
									c.TermAs[Set[D]]("«bounds»"),
									c.TermAs[Set[D]]("{i:D | |X(i) - F(i) - a| < e}"),
									c.TermAs[Set[D]]("{i:D | Y(i) - G(i) < e}"))))
						c.Show(
							"Compare the two values there",
							ByArith(near))
					}))
				arg.Show(
					"Half of a positive excess would contradict this bound",
					ByArith(close.At(arg.TermAs[Real]("(a - b) / &2"))))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			f *Arrow[Fun[Nat, Complex], Nat],
			h *Expr[Real],
			T *Expr[WindowTest],
			R *Expr[Real],
			cost, ultra, limits, frame, masks, windows, empty, positive, bounds, free Fact,
		) {

			limit := a.Have(
				"The increment on the original frame represents the net cost times the mass",
				"ultra_equal(«U», "+
					"    λz:prod(num, num). «value»(«direct», z) - «value»(«frame», z), "+
					"    λz:prod(num, num). «mass» * «net»)",
				By(
					cost,
					ultra,
					limits,
					frame,
					masks,
					windows,
					empty,
					positive,
					RawPacketTapLimit.At(H, K, Θ, V, C, Z, x, G, δ, μ, B, f, h)))
			bound := a.Have(
				"Only the charge for raising the frame remains",
				"«mass» * «net» ≤ «mass» * R",
				By(
					ultra,
					bounds,
					limit,
					free,
					At(
						ctx.AtTypeVars(compare, TypeBinder.BindD[Prod[Nat, Nat]]()),
						a.TermAs[Set[Set[Prod[Nat, Nat]]]]("«U»"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(«frame»)"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(T)"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(«direct»)"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«after»"),
						a.TermAs[Real]("«mass» * «net»"),
						a.TermAs[Real]("«mass» * R"))))
			a.Show(
				"Cancel the positive mass",
				ByArith(bound, positive))
		})
	}),
})}
