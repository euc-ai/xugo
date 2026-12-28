package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// PacketReadingLegs — the packet windows preserve the frame legs. Only the
// final readings add new ones.
var PacketReadingLegs = packetReadingLegsThm{family.Add(registry.ProofEntry{
	Name: "PacketReadingLegs",
	Key:  "prop_41edadef44664c29",
	Build: family.Theorem("∀E:field_ops(complex). "+
		"∀Θ:set(real). "+
		"∀x:real. "+
		"∀G:num. "+
		"∀δ:complex. "+
		"∀μ:(num → num → num → complex). "+
		"∀N:num. "+
		"∀P:(num → tree_packet). "+
		"∀τ:real. "+
		"∀k:num. "+
		"∀φ:(num → (num → num → complex) → num). "+
		"∀u:(num → real). "+
		"    packet_reading(E, Θ, x, G, δ, μ, N, P, τ, k, φ, u).legs = "+
		"    window_test_pile(N, λα:num. packet_frame(E, Θ, x, G, δ, μ, P(α))).legs + k",
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			N *Expr[Nat],
			P *Arrow[Nat, TreePacket],
			τ *Expr[Real],
			k *Expr[Nat],
			φ *Arrow2[Nat, Fun2[Nat, Nat, Complex], Nat],
			u *Arrow[Nat, Real],
		) {

			a.Do(Simp(
				Fwd(PacketReadingDef),
				Fwd(WindowTestTapsDef),
				Fwd(PacketPileDef),
				Fwd(window_product_formula.WindowTestLegsDef)))
			a.Induct(N)
			a.Base(
				"an empty pile has only the final taps",
				Simp(Fwd(WindowTestPileDef), Fwd(window_product_formula.WindowTestLegsDef)),
				Basic())
			a.Step(
				"the next packet contributes exactly its frame legs",
				func(b *Argument, earlier Fact) {
					b.Do(Simp(
						Fwd(WindowTestPileDef),
						Fwd(WindowTestJoinDef),
						Fwd(PacketTestDef),
						Fwd(window_product_formula.WindowTestLegsDef)))
					b.Show(
						"add the same number of legs on both sides",
						ByArith(b.Simplified(earlier, Fwd(PacketTestDef))))
				})
		}),
})}

// PacketReadingMarkerOn — the windows of a packet all use the same top and
// the entire designated sector. Their unit denominators let admissibility
// supply integrality of the readings.
var PacketReadingMarkerOn = packetReadingMarkerOnThm{family.Add(registry.ProofEntry{
	Name: "PacketReadingMarkerOn",
	Key:  "prop_d8977e665e271f01",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀τ:real. " +
			"∀k:num. " +
			"∀φ:(num → (num → num → complex) → num). " +
			"∀u:(num → real).",
		Hypotheses: []string{
			"window_test_on(E, Θ, «reading»)",
		},
		Conclusion: "window_marker_test_on(E, Θ, «reading»)",
		Abbrev: Abbrev{
			{Name: "reading", Text: "packet_reading(E, Θ, x, G, δ, μ, N, P, τ, k, φ, u)"},
			{Name: "tests", Text: "λα:num. packet_test(E, Θ, x, G, δ, μ, P(α), τ)"},
			{Name: "common", Text: "λT:window_test. ∀j:num. ∀ξ:(num → real). " +
				"    j < T.windows ⇒ " +
				"    T.denominator(j) = complex_of_real(&1) ∧ " +
				"    T.window_across(j) = T.window_type(j) ∧ " +
				"    T.top(j, ξ) = τ"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			admissible := ctx.Lemma(Statement{
				Binders:    "∀T:window_test. ∀K:field_ops(complex). ∀Θ:set(real). ∀τ:real.",
				Hypotheses: []string{"window_test_on(K, Θ, T)", "«common»(T)"},
				Conclusion: "window_marker_test_on(K, Θ, T)",
			}, func(
				a *Argument,
				T *Expr[WindowTest],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				τ *Expr[Real],
				test, common Fact,
			) {
				zero := a.TermAs[Fun[Nat, Real]]("λi:num. &0")
				numerator := a.Have(
					"the input equals its numerator",
					Statement{
						Binders: "∀j:num. ∀y:(num → num).",
						Hypotheses: []string{
							"j < T.windows",
						},
						Conclusion: "window_test_input(T, j, y) = T.number(j, T.tapped(T.window_leg(j), y))",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.FixAs[Fun[Nat, Nat]]("y")
						inside := b.Assume()
						b.Show(
							"the denominator is one",
							Simp(Fwd(window_product_formula.WindowTestInputDef)),
							ByArith(inside, common.At(j, zero)))
					}))
				integral := a.Have(
					"admissibility makes the numerator integral",
					"window_test_integral(K, T)",
					Simp(Fwd(window_product_formula.WindowTestIntegralDef)),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						valid := b.Assume()
						b.Show(
							"apply the window clause at this assignment",
							By(numerator.At(j, y), valid, test, window_product_formula.WindowTestOnDef.At(K, Θ, T)))
					}))
				constant := a.Have(
					"the top is constant on each window rectangle",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < T.windows",
						},
						Conclusion: "T.window_across(j) = T.window_type(j) ∧ " +
							"(∃c:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ T.top(j, ξ) = c)",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						inside := b.Assume()
						b.Show(
							"the common value is τ",
							By(common.At(j, zero), common.At(j), inside))
					}))
				a.Show(
					"these are the marker conditions",
					By(constant, integral, test, window_product_formula.WindowMarkerTestOnDef.At(K, Θ, T)))
			})
			join := ctx.Lemma(Statement{
				Binders:    "∀T U:window_test. ∀τ:real.",
				Hypotheses: []string{"«common»(T)", "«common»(U)"},
				Conclusion: "«common»(window_test_join(T, U))",
			}, func(a *Argument, T, U *Expr[WindowTest], τ *Expr[Real], left, right Fact) {
				j := a.FixAs[Nat]("j")
				ξ := a.FixAs[Fun[Nat, Real]]("ξ")
				inside := a.Assume()
				a.Do(Simp(
					Fwd(WindowTestJoinDef),
					Fwd(window_product_formula.WindowTestDenominatorDef),
					Fwd(window_product_formula.WindowTestWindowAcrossDef),
					Fwd(window_product_formula.WindowTestWindowTypeDef),
					Fwd(window_product_formula.WindowTestTopDef)))
				length := a.Have(
					"the join concatenates the windows",
					"window_test_join(T, U).windows = T.windows + U.windows",
					Simp(Fwd(WindowTestJoinDef), Fwd(window_product_formula.WindowTestWindowsDef)),
					Basic())
				a.Cases(a.TermAs[Bool]("j < T.windows"))
				a.When(
					"a window from T",
					func(b *Argument, early Fact) {
						b.Show(
							"read its original data",
							By(early, left.At(j, ξ)))
					})
				a.Otherwise(
					"a window from U",
					func(b *Argument, late Fact) {
						index := b.Have(
							"the offset locates a window of U",
							"j - T.windows < U.windows",
							ByArith(late, inside, length))
						b.Show(
							"read the data at the offset",
							By(late, index, right.At(b.TermAs[Nat]("j - T.windows"), ξ)))
					})
			})
			pile := ctx.Lemma(Statement{
				Binders:    "∀F:(num → window_test). ∀τ:real. ∀N:num.",
				Hypotheses: []string{"∀α:num. «common»(F(α))"},
				Conclusion: "«common»(window_test_pile(N, F))",
			}, func(a *Argument, F *Arrow[Nat, WindowTest], τ *Expr[Real], N *Expr[Nat], each Fact) {
				a.Induct(N)
				a.Base(
					"an empty pile has no windows",
					Simp(Fwd(WindowTestPileDef), Fwd(window_product_formula.WindowTestWindowsDef)),
					ByArith())
				a.Step(
					"adjoin one more test with the same data",
					func(b *Argument, earlier Fact) {
						b.Show(
							"concatenation preserves the common data",
							Simp(Fwd(WindowTestPileDef)),
							By(earlier, each.At(N), At(join, b.TermAs[WindowTest]("window_test_pile(N, F)"), F.Apply(N), τ)))
					})
			})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					N *Expr[Nat],
					P *Arrow[Nat, TreePacket],
					τ *Expr[Real],
					k *Expr[Nat],
					φ *Arrow2[Nat, Fun2[Nat, Nat, Complex], Nat],
					u *Arrow[Nat, Real],
					test Fact,
				) {

					each := a.Have(
						"the packet formula assigns the same top, unit denominator and full sector to each window",
						"∀α:num. «common»(«tests»(α))",
						Simp(Fwd(PacketTestDef)),
						Basic())
					all := a.Have(
						"the final taps leave the pile windows unchanged",
						"«common»(«reading»)",
						Simp(
							Fwd(PacketReadingDef),
							Fwd(WindowTestTapsDef),
							Fwd(PacketPileDef),
							Fwd(window_product_formula.WindowTestWindowsDef),
							Fwd(window_product_formula.WindowTestDenominatorDef),
							Fwd(window_product_formula.WindowTestWindowAcrossDef),
							Fwd(window_product_formula.WindowTestWindowTypeDef),
							Fwd(window_product_formula.WindowTestTopDef)),
						By(each, At(pile, a.TermAs[Fun[Nat, WindowTest]]("«tests»"), τ, N)))
					a.Show(
						"use admissibility to finish the marker test",
						By(all, test, At(admissible, a.TermAs[WindowTest]("«reading»"), E, Θ, τ)))
				})
		}),
})}
