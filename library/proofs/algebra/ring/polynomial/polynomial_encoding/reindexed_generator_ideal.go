package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ReindexedGeneratorIdeal moves the polynomials for each local generator
// into global slots, preserving the ideal obtained by specialization.
var ReindexedGeneratorIdeal = reindexedGeneratorIdealThm{family.Add(registry.ProofEntry{
	Name: "ReindexedGeneratorIdeal",
	Key:  "prop_2b82f8716b551802",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "moved", Text: "λb:B. λi:C. " +
				"    polynomial_algebra_eval(R, " +
				"        polynomial_algebra_ring(R, S), " +
				"        polynomial_algebra_const(R), " +
				"        λz:num. polynomial_algebra_var(R, j(b, z)), " +
				"        H(b, i))"},
			{Name: "row", Text: "λρ:(num → A). λb:B. λz:num. ρ(j(b, z))"},
			{Name: "generates", Text: "λθ:(num → A). λb:B. λf:(C → (num → num) → A). " +
				"    ideal_span(R, image(λi:C. polynomial_value(R, f(i), θ), U(b)))"},
		},
			Binders: "∀R:ring_ops(A). " +
				"∀I:set(B). " +
				"∀T S:set(num). " +
				"∀j:(B → num → num). " +
				"∀U:(B → set(C)). " +
				"∀H:(B → C → (num → num) → A).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"∀b:B. b ∈ I ⇒ ∀z:num. z ∈ T ⇒ j(b, z) ∈ S",
				"∀b:B. ∀i:C. b ∈ I ∧ i ∈ U(b) ⇒ H(b, i) ∈ polynomial_algebra(R, T)",
			},
			Conclusion: "(∀b:B. ∀i:C. b ∈ I ∧ i ∈ U(b) ⇒ «moved»(b, i) ∈ polynomial_algebra(R, S)) ∧ " +
				"(∀b:B. ∀ρ:(num → A). " +
				"    b ∈ I ∧ (∀z:num. ρ(z) ∈ R.carrier) ⇒ " +
				"    «generates»(ρ, b, «moved»(b)) = «generates»(«row»(ρ, b), b, H(b))) ∧ " +
				"(∀b:B. ∀ρ τ:(num → A). " +
				"    b ∈ I ∧ (∀z:num. z ∈ S ⇒ ρ(z) ∈ R.carrier ∧ ρ(z) = τ(z)) ⇒ " +
				"    «generates»(ρ, b, «moved»(b)) = «generates»(τ, b, «moved»(b)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[B]],
			T, S *Expr[Set[Nat]],
			j *Expr[Fun[B, Fun[Nat, Nat]]],
			U *Expr[Fun[B, Set[C]]],
			H *Expr[Fun[B, Fun[C, Fun[Fun[Nat, Nat], A]]]],
			h Fact,
		) {
			type poly = Fun[Fun[Nat, Nat], A]
			hs := a.Conjuncts(
				h,
				"the chart is a commutative ring",
				"the active blocks use global slots",
				"each local generator is a polynomial in its active slots")
			data := a.Have(
				"renaming takes each generator into the global chart algebra and preserves its values",
				Statement{
					Binders: "∀b:B. ∀i:C.",
					Hypotheses: []string{
						"b ∈ I",
						"i ∈ U(b)",
					},
					Conclusion: "«moved»(b, i) ∈ polynomial_algebra(R, S) ∧ " +
						"(∀ρ:(num → A). " +
						"    (∀z:num. ρ(z) ∈ R.carrier) ⇒ " +
						"    polynomial_value(R, «moved»(b, i), ρ) = polynomial_value(R, H(b, i), «row»(ρ, b)))",
				},
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					i := z.FixAs[C]("i")
					active := z.Assume()
					z.Show(
						"evaluate the renamed generator",
						By(
							hs[0],
							active,
							hs[1].At(b),
							hs[2].At(b, i),
							RenameParameters.At(R, T, S, z.TermAs[Fun[Nat, Nat]]("j(b)"), z.TermAs[poly]("H(b, i)"))))
				}))
			over := a.Have(
				"the renamed generator family belongs to the destination algebra",
				"∀b:B. ∀i:C. b ∈ I ∧ i ∈ U(b) ⇒ «moved»(b, i) ∈ polynomial_algebra(R, S)",
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					i := z.FixAs[C]("i")
					active := z.Assume()
					z.Show(
						"read the destination carrier",
						By(active, data.At(b, i)))
				}))
			values := a.Have(
				"the specialized ideal is the original ideal at the local coordinates",
				Statement{
					Binders: "∀b:B. ∀ρ:(num → A).",
					Hypotheses: []string{
						"b ∈ I",
						"∀z:num. ρ(z) ∈ R.carrier",
					},
					Conclusion: "«generates»(ρ, b, «moved»(b)) = «generates»(«row»(ρ, b), b, H(b))",
				},
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					cond := z.Conjuncts(
						z.Assume(),
						"the generator system is active",
						"the parameters lie in the chart ring")
					same := z.Have(
						"all the evaluated generators agree",
						Statement{
							Binders: "∀i:C.",
							Hypotheses: []string{
								"i ∈ U(b)",
							},
							Conclusion: "polynomial_value(R, «moved»(b, i), ρ) = polynomial_value(R, H(b, i), «row»(ρ, b))",
						},
						Derive(func(y *Argument) {
							i := y.FixAs[C]("i")
							active := y.Assume()
							g := y.Conjuncts(
								GroupPremises(cond[0], active, data.At(b, i)),
								"the polynomial is in the destination algebra",
								"its value uses the local inputs")
							y.Show(
								"read the value",
								By(cond[1], g[1].At(rho)))
						}))
					z.Show(
						"equal generator images generate the same ideal",
						By(
							same,
							set_image.ImageCongruence.At(
								z.TermAs[Fun[C, A]]("λi:C. polynomial_value(R, «moved»(b, i), ρ)"),
								z.TermAs[Fun[C, A]]("λi:C. polynomial_value(R, H(b, i), «row»(ρ, b))"),
								z.TermAs[Set[C]]("U(b)"))))
				}))
			locality := a.Have(
				"the specialized ideal reads only the global slots",
				Statement{
					Binders: "∀b:B. ∀ρ τ:(num → A).",
					Hypotheses: []string{
						"b ∈ I",
						"∀z:num. z ∈ S ⇒ ρ(z) ∈ R.carrier ∧ ρ(z) = τ(z)",
					},
					Conclusion: "«generates»(ρ, b, «moved»(b)) = «generates»(τ, b, «moved»(b))",
				},
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					tau := z.FixAs[Fun[Nat, A]]("τ")
					cond := z.Conjuncts(
						z.Assume(),
						"the generator system is active",
						"the two assignments agree on its global chart slots")
					same := z.Have(
						"each generator reads only those slots",
						"∀i:C. i ∈ U(b) ⇒ polynomial_value(R, «moved»(b, i), ρ) = polynomial_value(R, «moved»(b, i), τ)",
						Derive(func(y *Argument) {
							i := y.FixAs[C]("i")
							active := y.Assume()
							y.Show(
								"use agreement on the variables of the generator",
								By(
									hs[0],
									cond[0],
									active,
									over.At(b, i),
									cond[1],
									ParameterEvaluationOnSlots.At(R, S, y.TermAs[poly]("«moved»(b, i)"), rho, tau)))
						}))
					z.Show(
						"equal generator images generate the same ideal",
						By(
							same,
							set_image.ImageCongruence.At(
								z.TermAs[Fun[C, A]]("λi:C. polynomial_value(R, «moved»(b, i), ρ)"),
								z.TermAs[Fun[C, A]]("λi:C. polynomial_value(R, «moved»(b, i), τ)"),
								z.TermAs[Set[C]]("U(b)"))))
				}))
			a.Show(
				"combine the polynomial, specialization and locality conclusions",
				By(over, values, locality))
		}),
})}
