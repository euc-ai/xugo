package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BinaryWordCollision is the pigeonhole principle for binary words: a map that codes each of the 2^card(J)
// binary words on a finite set J by a word on a finite set I over N letters, with N^card(I) < 2^card(J), codes
// two different words alike.
var BinaryWordCollision = binaryWordCollisionThm{family.Add(registry.ProofEntry{
	Name: "BinaryWordCollision",
	Key:  "prop_46ad0897c768a534",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(C). ∀I:set(A). ∀N:num. ∀F:((C → num) → A → num).",
		Hypotheses: []string{
			"finite(J)",
			"finite(I)",
			"N ^ card(I) < 2 ^ card(J)",
			"∀v:(C → num). v ∈ «binaryWords» ⇒ F(v) ∈ «codeWords»",
		},
		Conclusion: "∃v w:(C → num). v ∈ «binaryWords» ∧ w ∈ «binaryWords» ∧ v ≠ w ∧ F(v) = F(w)",
		Abbrev: Abbrev{
			{Name: "binaryWords", Text: "indexed_functions(J, λj:C. 0, λj:C. {b:num | b < 2})"},
			{Name: "codeWords", Text: "indexed_functions(I, λi:A. 0, λi:A. {b:num | b < N})"},
		},
	},
		func(
			a *Argument,
			J *Expr[Set[C]],
			I *Expr[Set[A]],
			N *Expr[Nat],
			F *Arrow2[Fun[C, Nat], A, Nat],
			finiteColumns, finiteRows, fewerCodes, coded Fact,
		) {
			binary := a.TermAs[Set[Fun[C, Nat]]]("«binaryWords»")
			codes := a.TermAs[Set[Fun[A, Nat]]]("«codeWords»")
			inputs := a.Have(
				"there are 2^card(J) binary words on J",
				"finite(«binaryWords») ∧ card(«binaryWords») = 2 ^ card(J)",
				By(
					finiteColumns,
					indexed_functions.WordCount.At(J, a.TermAs[Set[Nat]]("{b:num | b < 2}"), a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2")),
					num_segment.CardBelowStrict.At(a.TermAs[Nat]("2"))),
			)
			outputs := a.Have(
				"there are N^card(I) code words",
				"finite(«codeWords») ∧ card(«codeWords») = N ^ card(I)",
				By(
					finiteRows,
					indexed_functions.WordCount.At(I, a.TermAs[Set[Nat]]("{b:num | b < N}"), a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(N),
					num_segment.CardBelowStrict.At(N)),
			)
			image := a.Have(
				"F carries the binary words into the code words",
				"image(F, «binaryWords») ⊆ «codeWords»",
				BySets(coded),
			)
			notInjective := a.Have(
				"F is not one-to-one on the binary words",
				"¬injective_on(«binaryWords», F)",
				Derive(func(b *Argument) {
					injective := b.SupposeNot()
					imageSize := b.Have(
						"a one-to-one F has 2^card(J) values on the binary words",
						"card(image(F, «binaryWords»)) = 2 ^ card(J)",
						By(injective, inputs, cardinality.CardImageInj.At(F, binary)),
					)
					b.Show(
						"yet its values are among the N^card(I) < 2^card(J) code words",
						ByArith(
							fewerCodes,
							imageSize,
							cardinality.CardSubset.At(b.TermAs[Set[Fun[A, Nat]]]("image(F, «binaryWords»)"), codes),
							image,
							outputs),
					)
				}),
			)
			a.Show(
				"two different binary words share their code",
				By(notInjective, functions.InjectiveOnDef.At(binary, F)),
			)
		}),
})}

// SignedKernelVector is a signed form of Siegel's lemma: finitely many integer rows on a finite set J of columns,
// with entries bounded by H and few enough that (2 card(J) H + 1)^card(I) < 2^card(J), annihilate a nonzero vector
// with coordinates −1, 0 and 1. The row measurements of the 2^card(J) binary words take fewer values than there
// are words, so two words collide, and their difference is the vector.
var SignedKernelVector = signedKernelVectorThm{family.Add(registry.ProofEntry{
	Name: "SignedKernelVector",
	Key:  "prop_59566028811b7f9",
	Build: family.Sections(Statement{
		Binders: "∀I:set(A). ∀J:set(C). ∀H:num. ∀P:(A → C → int).",
		Hypotheses: []string{
			"finite(I)",
			"finite(J)",
			"∀i:A. ∀j:C. i ∈ I ∧ j ∈ J ⇒ |real_of_int(P(i, j))| ≤ &H",
			"(2 * card(J) * H + 1) ^ card(I) < 2 ^ card(J)",
		},
		Conclusion: "∃v:(C → int). " +
			"    (∀j:C. j ∈ J ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1) ∧ " +
			"    (∃j:C. j ∈ J ∧ v(j) ≠ 0) ∧ " +
			"    (∀i:A. i ∈ I ⇒ Σ_{j∈J} P(i, j) * v(j) = 0)",
		Abbrev: Abbrev{
			{Name: "binaryWords", Text: "indexed_functions(J, λj:C. 0, λj:C. {b:num | b < 2})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A row of bounded entries measures a binary word within the bound times the number of columns.
			binaryRowBound := ctx.Lemma(Statement{
				Binders: "∀J:set(C). ∀H:real. ∀a:(C → int). ∀v:(C → num).",
				Hypotheses: []string{
					"finite(J)",
					"&0 ≤ H",
					"∀j:C. j ∈ J ⇒ |real_of_int(a(j))| ≤ H",
					"∀j:C. j ∈ J ⇒ v(j) < 2",
				},
				Conclusion: "|real_of_int(Σ_{j∈J} a(j) * v(j))| ≤ &card(J) * H",
			},
				func(
					arg *Argument,
					J *Expr[Set[C]],
					H *Expr[Real],
					a *Arrow[C, Int],
					v *Arrow[C, Nat],
					finiteColumns, nonnegative, bounded, binary Fact,
				) {
					summands := arg.Have(
						"each summand a(j) · v(j) is at most H in absolute value",
						"∀j:C. j ∈ J ⇒ |(λj:C. real_of_int(a(j) * v(j)))(j)| ≤ H",
						Derive(func(b *Argument) {
							j := b.FixAs[C]("j")
							column := b.Assume()
							digit := b.Have(
								"v(j) is a bit",
								"v(j) = 0 ∨ v(j) = 1",
								ByArith(binary.At(j), column))
							b.Show(
								"a bit times an entry bounded by H is bounded by H",
								ByArith(
									Normalized,
									nonnegative,
									column,
									bounded.At(j),
									digit,
									real_int.MulBridge.At(b.TermAs[Int]("a(j)"), b.TermAs[Int]("v(j)")),
									real_int.OfNumBridge.At(b.TermAs[Nat]("v(j)"))),
							)
						}),
					)
					arg.Show(
						"the triangle inequality over the columns",
						By(
							summands,
							finiteColumns,
							real_int.IntSumBridge.At(J, arg.TermAs[Fun[C, Int]]("λj:C. a(j) * v(j)")),
							real_sum.TriangleBound.At(J, arg.TermAs[Fun[C, Real]]("λj:C. real_of_int(a(j) * v(j))"), H)),
					)
				})
			// A nonnegative integer below N is the natural number it stands for, below N.
			naturalIndex := ctx.Lemma(Statement{
				Binders: "∀z:int. ∀N:num.",
				Hypotheses: []string{
					"0 ≤ z",
					"z < N",
				},
				Conclusion: "num_of_int(z) < N ∧ num_of_int(z) = z",
			},
				func(a *Argument, z *Expr[Int], N *Expr[Nat], nonnegative, below Fact) {
					n, natural := a.ObtainAs[Nat](
						"z is a natural number n",
						"∃n:num. z = n",
						By(nonnegative, int_embed.OfNumExists.At(z)),
						Named("n"),
					)
					a.Show(
						"num_of_int recovers n, and n < N",
						By(Normalized, natural, below, int_embed.OfNumRetract.At(n), int_embed.OfNumLt.At(n, N)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					I *Expr[Set[A]],
					J *Expr[Set[C]],
					H *Expr[Nat],
					P *Arrow2[A, C, Int],
					finiteRows, finiteColumns, bounded, counting Fact,
				) {
					zero := a.TermAs[Fun[C, Nat]]("λj:C. 0")
					bits := a.TermAs[Fun2[C, Nat, Bool]]("λj:C. {b:num | b < 2}")
					v, w, collision := a.Obtain2As[Fun[C, Nat], Fun[C, Nat]](
						"rows of bounded entries, few enough, measure two different binary words alike",
						"∃v w:(C → num). "+
							"    v ∈ «binaryWords» ∧ "+
							"    w ∈ «binaryWords» ∧ "+
							"    v ≠ w ∧ "+
							"    (∀i:A. i ∈ I ⇒ Σ_{j∈J} P(i, j) * v(j) = Σ_{j∈J} P(i, j) * w(j))",
						Derive(func(arg *Argument) {
							codeLetters := arg.TermAs[Fun2[A, Nat, Bool]]("λi:A. {b:num | b < 2 * card(J) * H + 1}")
							_, rowDef := arg.LetAs[Fun2[Fun[C, Nat], A, Int]](
								"row", "λv:(C → num). λi:A. Σ_{j∈J} P(i, j) * v(j)")
							measured := arg.Have(
								"each row measures a binary word within card(J) · H",
								"∀v:(C → num). ∀i:A. v ∈ «binaryWords» ∧ i ∈ I ⇒ |real_of_int(row(v, i))| ≤ &card(J) * &H",
								Derive(func(b *Argument) {
									v := b.FixAs[Fun[C, Nat]]("v")
									b.FixAs[A]("i")
									given := b.Conjuncts(
										b.Assume(),
										"v is a binary word",
										"i is a row")
									word, row := given[0], given[1]
									entries := b.Have(
										"the entries of the row i are bounded by H",
										"∀j:C. j ∈ J ⇒ |real_of_int(P(i, j))| ≤ &H",
										By(bounded, row),
									)
									digits := b.Have(
										"the letters of a binary word are bits",
										"∀j:C. j ∈ J ⇒ v(j) < 2",
										BySets(Normalized, word, indexed_functions.IndexedFunctionsDef.At(J, zero, bits)),
									)
									measurement := b.Have(
										"the row i measures v by the sum of P(i, j) · v(j)",
										"row(v, i) = Σ_{j∈J} P(i, j) * v(j)",
										By(Normalized, rowDef),
									)
									nonnegative := b.Have(
										"the bound H is nonnegative",
										"&0 ≤ &H",
										ByArith())
									b.Show(
										"a row of bounded entries measures bits within card(J) · H",
										By(
											measurement,
											finiteColumns,
											nonnegative,
											entries,
											digits,
											At(binaryRowBound, J, b.TermAs[Real]("&H"), b.TermAs[Fun[C, Int]]("λj:C. P(i, j)"), v)),
									)
								}),
							)
							code, codeDef := arg.LetAs[Fun2[Fun[C, Nat], A, Nat]](
								"code", "λv:(C → num). λi:A. COND(i ∈ I, num_of_int(card(J) * H + row(v, i)), 0)")
							shifted := arg.Have(
								"shifted by card(J) · H, a measurement is a natural number below 2 card(J) H + 1",
								Statement{
									Binders: "∀v:(C → num). ∀i:A.",
									Hypotheses: []string{
										"v ∈ «binaryWords»",
										"i ∈ I",
									},
									Conclusion: "num_of_int(card(J) * H + row(v, i)) < 2 * card(J) * H + 1 ∧ " +
										"num_of_int(card(J) * H + row(v, i)) = card(J) * H + row(v, i)",
								},
								Derive(func(b *Argument) {
									v := b.FixAs[Fun[C, Nat]]("v")
									i := b.FixAs[A]("i")
									given := b.Conjuncts(
										b.Assume(),
										"v is a binary word",
										"i is a row")
									word, row := given[0], given[1]
									shift := b.TermAs[Int]("card(J) * H + row(v, i)")
									magnitude := b.Have(
										"the row measures v within card(J) · H",
										"|real_of_int(row(v, i))| ≤ &card(J) * &H",
										By(measured.At(v, i), word, row),
									)
									shiftReal := b.Have(
										"in ℝ the shifted measurement is card(J) · H plus the measurement",
										"real_of_int(card(J) * H + row(v, i)) = &card(J) * &H + real_of_int(row(v, i))",
										ByArith(
											real_int.AddBridge.At(b.TermAs[Int]("card(J) * H"), b.TermAs[Int]("row(v, i)")),
											real_int.OfNumBridge.At(b.TermAs[Nat]("card(J) * H"))),
									)
									inRange := b.Have(
										"so it lies in [0, 2 card(J) H + 1) in ℝ",
										"&0 ≤ real_of_int(card(J) * H + row(v, i)) ∧ "+
											"real_of_int(card(J) * H + row(v, i)) < &(2 * card(J) * H + 1)",
										ByArith(shiftReal, magnitude),
									)
									inRangeInt := b.Have(
										"and in ℤ",
										"0 ≤ card(J) * H + row(v, i) ∧ card(J) * H + row(v, i) < 2 * card(J) * H + 1",
										By(
											inRange,
											real_int.OfNumBridge.At(b.TermAs[Nat]("0")),
											real_int.OfNumBridge.At(b.TermAs[Nat]("2 * card(J) * H + 1")),
											real_int.LessEqBridge.At(b.TermAs[Int]("0"), shift),
											real_int.LessThanBridge.At(shift, b.TermAs[Int]("2 * card(J) * H + 1"))),
									)
									b.Show(
										"a nonnegative integer below 2 card(J) H + 1 is a natural number below it",
										By(inRangeInt, At(naturalIndex, shift, b.TermAs[Nat]("2 * card(J) * H + 1"))),
									)
								}),
							)
							codeWords := arg.Have(
								"the code of a binary word is a word on I over 2 card(J) H + 1 letters",
								Statement{
									Binders: "∀v:(C → num).",
									Hypotheses: []string{
										"v ∈ «binaryWords»",
									},
									Conclusion: "code(v) ∈ indexed_functions(I, λi:A. 0, λi:A. {b:num | b < 2 * card(J) * H + 1})",
								},
								Derive(func(b *Argument) {
									v := b.FixAs[Fun[C, Nat]]("v")
									word := b.Assume()
									letters := b.Have(
										"on I its letters are below 2 card(J) H + 1",
										"∀i:A. i ∈ I ⇒ code(v, i) < 2 * card(J) * H + 1",
										Derive(func(c *Argument) {
											i := c.FixAs[A]("i")
											row := c.Assume()
											c.Show(
												"the letter is the shifted measurement",
												By(shifted.At(v, i), codeDef, word, row))
										}),
									)
									padding := b.Have(
										"off I its letters are 0",
										"∀i:A. i ∉ I ⇒ code(v, i) = 0",
										Derive(func(c *Argument) {
											c.FixAs[A]("i")
											beyond := c.Assume()
											c.Show(
												"the code pads with 0",
												By(codeDef, beyond))
										}),
									)
									b.Show(
										"a word with these letters and this padding is a code word",
										BySets(
											Normalized,
											letters,
											padding,
											indexed_functions.IndexedFunctionsDef.At(I, b.TermAs[Fun[A, Nat]]("λi:A. 0"), codeLetters)),
									)
								}),
							)
							v, w, collision := arg.Obtain2As[Fun[C, Nat], Fun[C, Nat]](
								"two different binary words have the same code",
								"∃v w:(C → num). v ∈ «binaryWords» ∧ w ∈ «binaryWords» ∧ v ≠ w ∧ code(v) = code(w)",
								By(
									finiteColumns,
									finiteRows,
									counting,
									codeWords,
									BinaryWordCollision.At(J, I, arg.TermAs[Nat]("2 * card(J) * H + 1"), code)),
								Named("v", "w"),
							)
							words := arg.Conjuncts(
								collision,
								"v is a binary word",
								"w is a binary word",
								"v and w differ",
								"v and w have the same code")
							arg.Take(v)
							arg.Take(w)
							sameRows := arg.Have(
								"the codes agree, so the rows measure v and w alike",
								"∀i:A. i ∈ I ⇒ row(v, i) = row(w, i)",
								Derive(func(b *Argument) {
									i := b.FixAs[A]("i")
									row := b.Assume()
									sameLetter := b.Have(
										"the shifted measurements are the same natural number",
										"num_of_int(card(J) * H + row(v, i)) = num_of_int(card(J) * H + row(w, i))",
										By(codeDef, words[3], row),
									)
									decodeV := b.Have(
										"which is the shifted measurement of v",
										"num_of_int(card(J) * H + row(v, i)) = card(J) * H + row(v, i)",
										By(shifted.At(v, i), words[0], row),
									)
									decodeW := b.Have(
										"and the shifted measurement of w",
										"num_of_int(card(J) * H + row(w, i)) = card(J) * H + row(w, i)",
										By(shifted.At(w, i), words[1], row),
									)
									b.Show(
										"cancel the shift",
										ByArith(sameLetter, decodeV, decodeW))
								}),
							)
							arg.Show(
								"v and w are the two words",
								By(words[0], words[1], words[2], sameRows, rowDef),
							)
						}),
						Named("v", "w"),
					)
					words := a.Conjuncts(
						collision,
						"v is a binary word",
						"w is a binary word",
						"v and w differ",
						"v and w have the same measurements")
					digits := a.Have(
						"the letters of v and w are bits",
						"∀j:C. j ∈ J ⇒ v(j) < 2 ∧ w(j) < 2",
						BySets(
							Normalized,
							words[0],
							words[1],
							At(
								indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[C]()),
								J,
								zero,
								bits)),
					)
					d, dDef := a.LetAs[Fun[C, Int]]("d", "λj:C. &v(j) - w(j)")
					signed := a.Have(
						"the coordinates of d = v − w are −1, 0 and 1",
						"∀j:C. j ∈ J ⇒ -1 ≤ d(j) ∧ d(j) ≤ 1",
						Derive(func(b *Argument) {
							j := b.FixAs[C]("j")
							column := b.Assume()
							b.Show(
								"a difference of bits",
								ByArith(Normalized, dDef, column, digits.At(j), int_embed.OfNumLt, int_embed.OfNumLe))
						}),
					)
					nonzero := a.Have(
						"d is nonzero where v and w differ",
						"∃j:C. j ∈ J ∧ d(j) ≠ 0",
						Derive(func(b *Argument) {
							j, differ := b.ObtainAs[C](
								"two different binary words differ at a letter on J",
								"∃j:C. j ∈ J ∧ v(j) ≠ w(j)",
								BySets(
									Normalized,
									words[2],
									words[0],
									words[1],
									indexed_functions.IndexedFunctionsExtensional.At(J, zero, bits, v, w)),
								Named("j"),
							)
							letter := b.Conjuncts(
								differ,
								"j ∈ J",
								"v(j) ≠ w(j)")
							b.Take(j)
							b.Show(
								"different bits have a nonzero difference",
								ByArith(
									Normalized,
									dDef,
									letter[0],
									letter[1],
									int_embed.OfNumEq.At(b.TermAs[Nat]("v(j)"), b.TermAs[Nat]("w(j)"))),
							)
						}),
					)
					kernel := a.Have(
						"every row of I annihilates v − w",
						"∀i:A. i ∈ I ⇒ Σ_{j∈J} P(i, j) * (&v(j) - w(j)) = 0",
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							row := b.Assume()
							termwise := b.Have(
								"each summand of the difference is the difference of the summands",
								Statement{
									Binders: "∀j:C.",
									Hypotheses: []string{
										"j ∈ J",
									},
									Conclusion: "(λj:C. P(i, j) * (&v(j) - w(j)))(j) = " +
										"(λj:C. (λj:C. P(i, j) * v(j))(j) - (λj:C. P(i, j) * w(j))(j))(j)",
								},
								ByArith(),
							)
							difference := b.TermAs[Fun[C, Int]]("λj:C. P(i, j) * (&v(j) - w(j))")
							summands := b.Have(
								"so the sum of the difference is the sum of the differences",
								"Σ_{j∈J} P(i, j) * (&v(j) - w(j)) = "+
									"Σ_{j∈J} ((λj:C. P(i, j) * v(j))(j) - (λj:C. P(i, j) * w(j))(j))",
								By(
									termwise,
									int_sum.IntModuleSum,
									finiteColumns,
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Int]]("int_add"),
										b.TermAs[Int]("0"),
										J,
										difference,
										b.TermAs[Fun[C, Int]]("λj:C. (λj:C. P(i, j) * v(j))(j) - (λj:C. P(i, j) * w(j))(j)"))),
							)
							b.Show(
								"which is the difference of the two equal measurements",
								ByArith(
									Normalized,
									row,
									words[3].At(i),
									summands,
									int_sum.Sub.At(
										J,
										b.TermAs[Fun[C, Int]]("λj:C. P(i, j) * v(j)"),
										b.TermAs[Fun[C, Int]]("λj:C. P(i, j) * w(j)")),
									finiteColumns),
							)
						}),
					)
					a.Take(d)
					a.Show(
						"d is the signed kernel vector",
						By(signed, nonzero, kernel, dDef),
					)
				})
		}),
})}
