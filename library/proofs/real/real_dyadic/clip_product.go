package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ClipProduct — a product of at most N numbers, each at most 2^(C·w) in size and expanded in at
// most 2^(C·w) terms 2^e·v with integers v at most 2^(C·w) in size, scaled by 2^d with d ≤ 0, is
// within 2^-(C·w·N) modulo 2 of the sum, over the choices of one term from each expansion, of the
// clipped products: those with d ≥ −L·w·N, with at most N/B factors at a deep exponent (2e ≤ −L·w),
// and with a total exponent at most 0, once 8B(C + 2) ≤ L. For d below −L·w·N nothing survives and
// 2^d·Π x is already within the error. Otherwise the choices with too many deep factors add up to
// at most 2^-(C·w·N) (IndexedProductsTail, each factor split by ClipFactorBounds), and among the
// others a positive total exponent leaves an even integer (DyadicPositiveVanish).
var ClipProduct = clipProductThm{family.Add(registry.ProofEntry{
	Name: "ClipProduct",
	Key:  "prop_3542ddc75a058eba",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀m:(A → num). ∀e v:(A → num → int). ∀x:(A → real). ∀B C L w N:num. ∀d:int.",
		Hypotheses: []string{
			"finite(I)",
			"0 < B",
			"0 < w",
			"8 * B * (C + 2) ≤ L",
			"d ≤ 0",
			"card(I) ≤ N",
			"∀i:A. i ∈ I ⇒ m(i) ≤ 2 ^ (C * w)",
			"∀i:A. i ∈ I ⇒ |x(i)| ≤ &2 ^ (C * w)",
			"∀i:A. ∀j:num. i ∈ I ∧ j < m(i) ⇒ |v(i, j)| ≤ 2 ^ (C * w)",
			"∀i:A. i ∈ I ⇒ x(i) = Σ_{j<m(i)} real_zpow(&2, e(i, j)) * real_of_int(v(i, j))",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ (C * w * N), " +
			"    real_zpow(&2, d) * Π_{i∈I} x(i), " +
			"    Σ_{z∈«clipped»} «summand»(z))",
		Abbrev: Abbrev{
			{Name: "range", Text: "λi:A. {j:num | j < m(i)}"},
			{Name: "choices", Text: "indexed_functions(I, λi:A. 0, «range»)"},
			{Name: "low", Text: "λz:A → num. {i:A | i ∈ I ∧ 2 * e(i, z(i)) ≤ -(L * w)}"},
			{Name: "exponent", Text: "λz:A → num. d + Σ_{i∈I} e(i, z(i))"},
			{Name: "clipped", Text: "{z:A → num | " +
				"    z ∈ «choices» ∧ -(L * w * N) ≤ d ∧ B * card(«low»(z)) ≤ N ∧ «exponent»(z) ≤ 0}"},
			{Name: "summand", Text: "λz:A → num. " +
				"    real_zpow(&2, «exponent»(z)) * real_of_int(Π_{i∈I} v(i, z(i)))"},
			// Read by the proof alone.
			{Name: "term", Text: "λi:A. λj:num. real_zpow(&2, e(i, j)) * real_of_int(v(i, j))"},
			{Name: "good", Text: "{z:A → num | z ∈ «choices» ∧ B * card(«low»(z)) ≤ N}"},
			{Name: "bad", Text: "{z:A → num | z ∈ «choices» ∧ ¬(B * card(«low»(z)) ≤ N)}"},
			{Name: "deep", Text: "λi:A. {j:num | j ∈ «range»(i) ∧ 2 * e(i, j) ≤ -(L * w)}"},
			{Name: "rest", Text: "λi:A. {j:num | j ∈ «range»(i) ∧ ¬(2 * e(i, j) ≤ -(L * w))}"},
		},
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			m *Arrow[A, Nat],
			e, v *Arrow2[A, Nat, Int],
			x *Arrow[A, Real],
			B, C, L, w, N *Expr[Nat],
			d *Expr[Int],
			finite, positiveB, positiveW, wide, nonpositive, few, short, boundedX, boundedV, expansions Fact,
		) {
			two := a.TermAs[Real]("&2")
			twoNonzero := a.Have(
				"2 is not zero",
				"&2 ≠ &0",
				ByArith())
			scale := a.TermAs[Real]("real_zpow(&2, d)")
			reciprocal := a.Have(
				"the error is 2^-(C·w·N)",
				"real_zpow(&2, -(C * w * N)) = &1 / &2 ^ (C * w * N)",
				ByArith(
					real_zpow.ZpowNeg.At(two, a.TermAs[Int]("int_of_num(C * w * N)")),
					real_zpow.ZpowOfNum.At(two, a.TermAs[Nat]("C * w * N"))))

			a.Cases(a.TermAs[Bool]("-(L * w * N) ≤ d"))
			a.Otherwise(
				"for d below −L·w·N nothing is clipped in, and 2^d·Π x is already within the error",
				func(b *Argument, deepScale Fact) {
					nothing := b.Have(
						"no choice survives the clip",
						"«clipped» = ∅",
						BySets(deepScale))
					inputs := b.Have(
						"each input is at most 2^(C·w), a power of two at an integer exponent",
						"∀i:A. i ∈ I ⇒ |x(i)| ≤ real_zpow(&2, C * w)",
						By(boundedX, real_zpow.ZpowOfNum.At(two, b.TermAs[Nat]("C * w"))))
					product := b.Have(
						"so the product of the inputs is at most 2^(card(I)·C·w)",
						"|Π_{i∈I} x(i)| ≤ real_zpow(&2, int_of_num(card(I)) * int_of_num(C * w))",
						By(finite, inputs, At(real_zpow.DyadicProductBound, I, x, b.TermAs[Int]("int_of_num(C * w)"))))
					scaled := b.Have(
						"2C ≤ L scaled by w·N, and card(I) ≤ N scaled by C·w",
						"2 * C * w * N ≤ L * w * N ∧ card(I) * (C * w) ≤ N * (C * w)",
						ByArith(positiveB, few, wide))
					exponent := b.Have(
						"so d + card(I)·C·w < −L·w·N + N·C·w ≤ −C·w·N",
						"d + int_of_num(card(I)) * int_of_num(C * w) ≤ -(C * w * N)",
						ByArith(deepScale, scaled))
					inputProduct := b.TermAs[Real]("Π_{i∈I} x(i)")
					power := b.TermAs[Int]("int_of_num(card(I)) * int_of_num(C * w)")
					small := b.Have(
						"so 2^d·Π x is at most 2^(d + card(I)·C·w) ≤ 2^-(C·w·N) in size",
						"|real_zpow(&2, d) * Π_{i∈I} x(i)| ≤ &1 / &2 ^ (C * w * N)",
						ByArith(
							reciprocal,
							exponent,
							product,
							real_sgn_abs.AbsMul.At(scale, inputProduct),
							real_sgn_abs.AbsFixedIffNonneg.At(scale),
							real_zpow.ZpowPos.At(two, d),
							real_sgn_abs.AbsNonneg.At(inputProduct),
							real_order_ring.LessEqMul2.At(
								scale,
								scale,
								b.TermAs[Real]("|Π_{i∈I} x(i)|"),
								b.TermAs[Real]("real_zpow(&2, int_of_num(card(I)) * int_of_num(C * w))")),
							real_zpow.ZpowAdd.At(two, d, power),
							real_zpow.ZpowMonoExp.At(
								two,
								b.TermAs[Int]("d + int_of_num(card(I)) * int_of_num(C * w)"),
								b.TermAs[Int]("-(C * w * N)"))))
					b.Do(Simp(Fwd(RealNearDef)))
					b.Take(b.TermAs[Real]("&0"))
					b.Show(
						"the clipped sum is empty, and 0 is the multiple of 2",
						ByArith(nothing, small, real_sum.Clauses, real_int.IntegerOfNum.At(b.TermAs[Nat]("0"))))
				})
			a.When(
				"for d at least −L·w·N, the choices with few deep factors are kept and the others are small",
				func(b *Argument, shallowScale Fact) {
					term := b.TermAs[Fun2[A, Nat, Real]]("«term»")
					ranges := b.TermAs[Fun[A, Set[Nat]]]("«range»")
					choices := b.TermAs[Set[Fun[A, Nat]]]("«choices»")
					good := b.TermAs[Set[Fun[A, Nat]]]("«good»")
					bad := b.TermAs[Set[Fun[A, Nat]]]("«bad»")
					termProduct := b.TermAs[Fun[Fun[A, Nat], Real]]("λz:A → num. Π_{i∈I} «term»(i, z(i))")
					summand := b.TermAs[Fun[Fun[A, Nat], Real]]("«summand»")

					// The product of the expansions is the sum over the choices.
					finiteRanges := b.Have(
						"each expansion has finitely many terms",
						"∀i:A. i ∈ I ⇒ finite(«range»(i))",
						By(num_segment.FiniteBelowStrict))
					finiteChoices := b.Have(
						"so there are finitely many choices of one term from each",
						"finite(«choices»)",
						By(
							finite,
							finiteRanges,
							indexed_functions.IndexedFunctionsFinite.At(I, b.TermAs[Fun[A, Nat]]("λi:A. 0"), ranges)))
					expanded := b.Have(
						"the product of the inputs is the sum over the choices of the products of their terms",
						"Π_{i∈I} x(i) = Σ_{z∈«choices»} Π_{i∈I} «term»(i, z(i))",
						By(
							finite,
							finiteRanges,
							expansions,
							real_product.Congruence.At(
								I,
								x,
								b.TermAs[Fun[A, Real]]("λi:A. Σ_{j<m(i)} «term»(i, j)")),
							real_product.IndexedProductsSum.At(I, ranges, b.TermAs[Fun[A, Nat]]("λi:A. 0"), term)))
					summands := b.Have(
						"each summand is 2^d times the product of the terms of its choice",
						"∀z:A → num. «summand»(z) = real_zpow(&2, d) * Π_{i∈I} «term»(i, z(i))",
						Derive(func(c *Argument) {
							c.FixAs[Fun[A, Nat]]("z")
							powers := c.Have(
								"the powers of two multiply to 2 to the sum of the exponents",
								"Π_{i∈I} real_zpow(&2, e(i, z(i))) = real_zpow(&2, Σ_{i∈I} e(i, z(i)))",
								By(
									finite,
									twoNonzero,
									At(real_zpow.ProductOfIntegerPowers, two, I, c.TermAs[Fun[A, Int]]("λi:A. e(i, z(i))"))))
							split := c.Have(
								"so the product of the terms is that power times the product of the coefficients",
								"Π_{i∈I} «term»(i, z(i)) = real_zpow(&2, Σ_{i∈I} e(i, z(i))) * real_of_int(Π_{i∈I} v(i, z(i)))",
								By(
									finite,
									powers,
									real_product.Pointwise.At(
										I,
										c.TermAs[Fun[A, Real]]("λi:A. real_zpow(&2, e(i, z(i)))"),
										c.TermAs[Fun[A, Real]]("λi:A. real_of_int(v(i, z(i)))")),
									real_int_product.IntProductBridge.At(I, c.TermAs[Fun[A, Int]]("λi:A. v(i, z(i))"))))
							c.Show(
								"and 2^d·2^Σ e = 2^(d + Σ e)",
								ByArith(split, real_zpow.ZpowAdd.At(two, d, c.TermAs[Int]("Σ_{i∈I} e(i, z(i))"))))
						}))
					whole := b.Have(
						"so 2^d·Π x is the sum of the summands over all choices",
						"real_zpow(&2, d) * Π_{i∈I} x(i) = Σ_{z∈«choices»} «summand»(z)",
						By(
							expanded,
							summands,
							real_sum.ScalarLeft.At(scale, termProduct, choices),
							real_sum.CongruenceEverywhere))
					parts := b.Have(
						"the choices split into those with at most N/B deep factors and the others",
						"Σ_{z∈«choices»} «summand»(z) = Σ_{z∈«good»} «summand»(z) + Σ_{z∈«bad»} «summand»(z)",
						ByArith(
							finiteChoices,
							real_sum.Restrict.At(
								choices,
								b.TermAs[Fun[Fun[A, Nat], Bool]]("λz:A → num. B * card(«low»(z)) ≤ N"),
								summand),
							real_sum.Restrict.At(
								choices,
								b.TermAs[Fun[Fun[A, Nat], Bool]]("λz:A → num. ¬(B * card(«low»(z)) ≤ N)"),
								summand),
							real_sum.Add.At(
								b.TermAs[Fun[Fun[A, Nat], Real]]("λz:A → num. COND(B * card(«low»(z)) ≤ N, «summand»(z), &0)"),
								b.TermAs[Fun[Fun[A, Nat], Real]](
									"λz:A → num. COND(¬(B * card(«low»(z)) ≤ N), «summand»(z), &0)"),
								choices),
							real_sum.CongruenceEverywhere))

					// The choices with too many deep factors.
					badScaled := b.Have(
						"the others are 2^d times a sum of products of terms",
						"Σ_{z∈«bad»} «summand»(z) = real_zpow(&2, d) * Σ_{z∈«bad»} Π_{i∈I} «term»(i, z(i))",
						By(summands, real_sum.ScalarLeft.At(scale, termProduct, bad), real_sum.CongruenceEverywhere))
					factors := b.Have(
						"each factor's deep terms sum to at most 2^-(2B(C + 2)·w), and the rest to at most 2^(C·w + 1)",
						Statement{
							Binders: "∀i:A.",
							Hypotheses: []string{
								"i ∈ I",
							},
							Conclusion: "|Σ_{j∈«deep»(i)} «term»(i, j)| ≤ real_zpow(&2, -(2 * B * (C + 2) * w)) ∧ " +
								"|Σ_{j∈«rest»(i)} «term»(i, j)| ≤ real_zpow(&2, C * w + 1)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							inI := c.Assume()
							c.Show(
								"by the bounds on the i-th input and its expansion",
								By(
									inI,
									positiveB,
									wide,
									short.At(i),
									boundedX.At(i),
									boundedV.At(i),
									expansions.At(i),
									At(
										ClipFactorBounds,
										m.Apply(i),
										c.TermAs[Fun[Nat, Int]]("λj:num. e(i, j)"),
										c.TermAs[Fun[Nat, Int]]("λj:num. v(i, j)"),
										x.Apply(i),
										B,
										C,
										L,
										w)))
						}))
					cost := b.Have(
						"more than N/B deep factors cost more than the C·w + 2 the others add",
						Statement{
							Binders: "∀S:set(A).",
							Hypotheses: []string{
								"S ⊆ I",
								"¬(B * card(S) ≤ N)",
							},
							Conclusion: "int_of_num(card(I)) * (int_of_num(C * w + 1) + 1) - " +
								"int_of_num(card(S)) * (int_of_num(C * w + 1) - -int_of_num(2 * B * (C + 2) * w)) ≤ " +
								"-int_of_num(C * w * N)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Set[A]]("S")
							omitted := c.Assume()
							scaled := c.Have(
								"N + 1 ≤ B·card(S) scaled by 2(C + 2)·w, card(I) ≤ N scaled by C·w + 2, and N ≤ w·N",
								"2 * (C + 2) * w * (N + 1) ≤ 2 * (C + 2) * w * (B * card(S)) ∧ "+
									"card(I) * (C * w + 2) ≤ N * (C * w + 2) ∧ "+
									"N ≤ w * N",
								ByArith(omitted, few, positiveW))
							c.Show(
								"collecting the terms",
								ByArith(scaled))
						}))
					tail := b.Have(
						"so the products of the choices with too many deep factors sum to at most 2^-(C·w·N)",
						"|Σ_{z∈«bad»} Π_{i∈I} «term»(i, z(i))| ≤ real_zpow(&2, -(C * w * N))",
						By(
							finite,
							finiteRanges,
							factors,
							cost,
							At(
								IndexedProductsTail,
								I,
								ranges,
								b.TermAs[Fun[A, Nat]]("λi:A. 0"),
								term,
								b.TermAs[Fun2[A, Nat, Bool]]("λi:A. λj:num. 2 * e(i, j) ≤ -(L * w)"),
								b.TermAs[Fun[Set[A], Bool]]("λS:set(A). ¬(B * card(S) ≤ N)"),
								b.TermAs[Int]("int_of_num(C * w + 1)"),
								b.TermAs[Int]("-int_of_num(2 * B * (C + 2) * w)"),
								b.TermAs[Int]("-int_of_num(C * w * N)"))))
					badSum := b.TermAs[Real]("Σ_{z∈«bad»} Π_{i∈I} «term»(i, z(i))")
					badSmall := b.Have(
						"and scaled by 2^d ≤ 1 the others are within the error",
						"|Σ_{z∈«bad»} «summand»(z)| ≤ &1 / &2 ^ (C * w * N)",
						ByArith(
							badScaled,
							tail,
							reciprocal,
							nonpositive,
							real_zpow.ZpowMonoExp.At(two, d, b.TermAs[Int]("int_of_num(0)")),
							real_zpow.ZpowZero.At(two),
							real_zpow.ZpowPos.At(two, d),
							real_zpow.ZpowPos.At(two, b.TermAs[Int]("-(C * w * N)")),
							real_sgn_abs.AbsMul.At(scale, badSum),
							real_sgn_abs.AbsFixedIffNonneg.At(scale),
							real_sgn_abs.AbsNonneg.At(badSum),
							real_order_ring.LessEqMul2.At(
								scale,
								b.TermAs[Real]("&1"),
								b.TermAs[Real]("|Σ_{z∈«bad»} Π_{i∈I} «term»(i, z(i))|"),
								b.TermAs[Real]("real_zpow(&2, -(C * w * N))"))))

					// The choices with few deep factors.
					finiteGood := b.Have(
						"finitely many choices have at most N/B deep factors",
						"finite(«good»)",
						By(finiteChoices, finite_set.FiniteRestrict))
					vanish := b.Have(
						"among them the summands at a positive exponent vanish modulo 2",
						"real_near(1, "+
							"    &0, "+
							"    Σ_{z∈«good»} «summand»(z), "+
							"    Σ_{z∈{z:A → num | z ∈ «good» ∧ «exponent»(z) ≤ 0}} «summand»(z))",
						By(
							finiteGood,
							At(
								DyadicPositiveVanish,
								good,
								b.TermAs[Fun[Fun[A, Nat], Int]]("«exponent»"),
								b.TermAs[Fun[Fun[A, Nat], Int]]("λz:A → num. Π_{i∈I} v(i, z(i))"))))
					kept := b.Have(
						"since −L·w·N ≤ d, the clipped choices are those among them at exponent at most 0",
						"«clipped» = {z:A → num | z ∈ «good» ∧ «exponent»(z) ≤ 0}",
						BySets(shallowScale))
					k, even := b.UnpackAs[Real](b.Unfolded(vanish, RealNearDef), "k")
					b.Do(Simp(Fwd(RealNearDef)))
					b.Take(k)
					b.Show(
						"2^d·Π x less the clipped sum is 2k plus the others, which are within the error",
						ByArith(kept, whole, parts, badSmall, even))
				})
		}),
})}
