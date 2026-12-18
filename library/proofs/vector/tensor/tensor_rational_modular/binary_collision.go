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

// BinaryWordCollision is the pigeonhole principle for binary words: a map that codes each of the 2^M binary
// words of length M by a word of length K over N letters, with N^K < 2^M, codes two different words alike.
var BinaryWordCollision = binaryWordCollisionThm{family.Add(registry.ProofEntry{
	Name: "BinaryWordCollision",
	Key:  "prop_e047866a24374057",
	Build: family.Theorem(Statement{
		Binders: "∀M K N:num. ∀F:((num → num) → num → num).",
		Hypotheses: []string{
			"N ^ K < 2 ^ M",
			"∀v:(num → num). v ∈ «binaryWords» ⇒ F(v) ∈ «codeWords»",
		},
		Conclusion: "∃v w:(num → num). v ∈ «binaryWords» ∧ w ∈ «binaryWords» ∧ v ≠ w ∧ F(v) = F(w)",
		Abbrev: Abbrev{
			{Name: "binaryWords", Text: "indexed_functions({j:num | j < M}, " +
				"    λj:num. 0, " +
				"    λj:num. {j:num | j < 2})"},
			{Name: "codeWords", Text: "indexed_functions({j:num | j < K}, λj:num. 0, λj:num. {j:num | j < N})"},
		},
	},
		func(a *Argument, M, K, N *Expr[Nat], F *Arrow2[Fun[Nat, Nat], Nat, Nat], fewerCodes, coded Fact) {
			binary := a.TermAs[Set[Fun[Nat, Nat]]]("«binaryWords»")
			codes := a.TermAs[Set[Fun[Nat, Nat]]]("«codeWords»")
			inputs := a.Have(
				"there are 2^M binary words of length M",
				"finite(«binaryWords») ∧ card(«binaryWords») = 2 ^ M",
				By(
					indexed_functions.WordCount.At(a.TermAs[Set[Nat]]("{j:num | j < M}"),
						a.TermAs[Set[Nat]]("{j:num | j < 2}"),
						a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(M),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2")),
					num_segment.CardBelowStrict.At(M),
					num_segment.CardBelowStrict.At(a.TermAs[Nat]("2"))),
			)
			outputs := a.Have(
				"there are N^K code words",
				"finite(«codeWords») ∧ card(«codeWords») = N ^ K",
				By(
					indexed_functions.WordCount.At(a.TermAs[Set[Nat]]("{j:num | j < K}"),
						a.TermAs[Set[Nat]]("{j:num | j < N}"),
						a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(K),
					num_segment.FiniteBelowStrict.At(N),
					num_segment.CardBelowStrict.At(K),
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
						"a one-to-one F has 2^M values on the binary words",
						"card(image(F, «binaryWords»)) = 2 ^ M",
						By(injective, inputs, cardinality.CardImageInj.At(F, binary)),
					)
					b.Show(
						"yet its values are among the N^K < 2^M code words",
						ByArith(
							fewerCodes,
							imageSize,
							cardinality.CardSubset.At(b.TermAs[Set[Fun[Nat, Nat]]]("image(F, «binaryWords»)"), codes),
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

// SignedKernelVector is a signed form of Siegel's lemma: finitely many integer rows of length M with entries
// bounded by H, few enough that (2MH + 1)^card(I) < 2^M, annihilate a nonzero vector with coordinates −1, 0
// and 1. The row measurements of the 2^M binary words take fewer values than there are words, so two words
// collide, and their difference is the vector.
var SignedKernelVector = signedKernelVectorThm{family.Add(registry.ProofEntry{
	Name: "SignedKernelVector",
	Key:  "prop_b0046e28266b5b24",
	Build: family.Sections(Statement{
		Binders: "∀M H:num. ∀I:set(A). ∀P:(A → num → int).",
		Hypotheses: []string{
			"finite(I)",
			"∀i:A. ∀j:num. i ∈ I ∧ j < M ⇒ |real_of_int(P(i, j))| ≤ &H",
			"(2 * M * H + 1) ^ card(I) < 2 ^ M",
		},
		Conclusion: "∃v:(num → int). " +
			"    (∀j:num. j < M ⇒ -1 ≤ v(j) ∧ v(j) ≤ 1) ∧ " +
			"    (∃j:num. j < M ∧ v(j) ≠ 0) ∧ " +
			"    (∀i:A. i ∈ I ⇒ Σ_{j<M} P(i, j) * v(j) = 0)",
		Abbrev: Abbrev{
			{Name: "binaryWords", Text: "indexed_functions({j:num | j < M}, " +
				"    λj:num. 0, " +
				"    λj:num. {j:num | j < 2})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A row of bounded entries measures a binary word within the bound times its length.
			binaryRowBound := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀H:real. ∀a:(num → int). ∀v:(num → num).",
				Hypotheses: []string{
					"&0 ≤ H",
					"∀j:num. j < m ⇒ |real_of_int(a(j))| ≤ H",
					"∀j:num. j < m ⇒ v(j) < 2",
				},
				Conclusion: "|real_of_int(Σ_{j<m} a(j) * v(j))| ≤ &m * H",
			},
				func(
					arg *Argument,
					m *Expr[Nat],
					H *Expr[Real],
					a *Arrow[Nat, Int],
					v *Arrow[Nat, Nat],
					nonnegative, bounded, binary Fact,
				) {
					summands := arg.Have(
						"each summand a(j) · v(j) is at most H in absolute value",
						"∀j:num. j ∈ {j:num | j < m} ⇒ |(λj:num. real_of_int(a(j) * v(j)))(j)| ≤ H",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							inRange := b.Assume()
							below := b.Have(
								"j < m",
								"j < m",
								BySets(inRange))
							digit := b.Have(
								"v(j) is a bit",
								"v(j) = 0 ∨ v(j) = 1",
								ByArith(binary.At(j), below))
							b.Show(
								"a bit times an entry bounded by H is bounded by H",
								ByArith(
									Normalized,
									nonnegative,
									below,
									bounded.At(j),
									digit,
									real_int.MulBridge.At(b.TermAs[Int]("a(j)"), b.TermAs[Int]("v(j)")),
									real_int.OfNumBridge.At(b.TermAs[Nat]("v(j)"))),
							)
						}),
					)
					segment := arg.TermAs[Set[Nat]]("{j:num | j < m}")
					arg.Show(
						"the triangle inequality over the m summands",
						By(
							summands,
							num_segment.FiniteBelowStrict.At(m),
							num_segment.CardBelowStrict.At(m),
							real_int.IntSumBridge.At(segment, arg.TermAs[Fun[Nat, Int]]("λj:num. a(j) * v(j)")),
							real_sum.TriangleBound.At(
								segment, arg.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(a(j) * v(j))"), H)),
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
			// Rows of bounded entries, few enough, measure two different binary words alike.
			rowsCollision := ctx.Lemma(Statement{
				Binders: "∀M K H:num. ∀P:(num → num → int).",
				Hypotheses: []string{
					"∀i j:num. i < K ∧ j < M ⇒ |real_of_int(P(i, j))| ≤ &H",
					"(2 * M * H + 1) ^ K < 2 ^ M",
				},
				Conclusion: "∃v w:(num → num). " +
					"    v ∈ «binaryWords» ∧ " +
					"    w ∈ «binaryWords» ∧ " +
					"    v ≠ w ∧ " +
					"    (∀i:num. i < K ⇒ Σ_{j<M} P(i, j) * v(j) = Σ_{j<M} P(i, j) * w(j))",
			},
				func(a *Argument, M, K, H *Expr[Nat], P *Arrow2[Nat, Nat, Int], bounded, counting Fact) {
					segM := a.TermAs[Set[Nat]]("{j:num | j < M}")
					segK := a.TermAs[Set[Nat]]("{j:num | j < K}")
					zero := a.TermAs[Fun[Nat, Nat]]("λj:num. 0")
					bits := a.TermAs[Fun2[Nat, Nat, Bool]]("λj:num. {j:num | j < 2}")
					codeLetters := a.TermAs[Fun2[Nat, Nat, Bool]]("λj:num. {j:num | j < 2 * M * H + 1}")
					_, rowDef := a.LetAs[Fun2[Fun[Nat, Nat], Nat, Int]](
						"row", "λv:(num → num). λi:num. Σ_{j<M} P(i, j) * v(j)")
					measured := a.Have(
						"each row measures a binary word within M · H",
						"∀v:(num → num). ∀i:num. v ∈ «binaryWords» ∧ i < K ⇒ |real_of_int(row(v, i))| ≤ &M * &H",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Nat]]("v")
							i := b.FixAs[Nat]("i")
							given := b.Conjuncts(
								b.Assume(),
								"v is a binary word",
								"i < K")
							word, rowIndex := given[0], given[1]
							entries := b.Have(
								"the entries of the row i are bounded by H",
								"∀j:num. j < M ⇒ |real_of_int(P(i, j))| ≤ &H",
								By(bounded, rowIndex),
							)
							digits := b.Have(
								"the letters of a binary word are bits",
								"∀j:num. j < M ⇒ v(j) < 2",
								BySets(Normalized, word, indexed_functions.IndexedFunctionsDef.At(segM, zero, bits)),
							)
							measurement := b.Have(
								"the row i measures v by the sum of P(i, j) · v(j)",
								"row(v, i) = Σ_{j<M} P(i, j) * v(j)",
								By(rowDef),
							)
							nonnegative := b.Have(
								"the bound H is nonnegative",
								"&0 ≤ &H",
								ByArith())
							b.Show(
								"a row of bounded entries measures bits within M · H",
								By(
									measurement,
									nonnegative,
									entries,
									digits,
									At(binaryRowBound, M, b.TermAs[Real]("&H"), b.TermAs[Fun[Nat, Int]]("λj:num. P(i, j)"), v)),
							)
							_ = i
						}),
					)
					code, codeDef := a.LetAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
						"code", "λv:(num → num). λi:num. COND(i < K, num_of_int(M * H + row(v, i)), 0)")
					shifted := a.Have(
						"shifted by M · H, a measurement is a natural number below 2MH + 1",
						Statement{
							Binders: "∀v:(num → num). ∀i:num.",
							Hypotheses: []string{
								"v ∈ «binaryWords»",
								"i < K",
							},
							Conclusion: "num_of_int(M * H + row(v, i)) < 2 * M * H + 1 ∧ " +
								"num_of_int(M * H + row(v, i)) = M * H + row(v, i)",
						},
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Nat]]("v")
							i := b.FixAs[Nat]("i")
							given := b.Conjuncts(
								b.Assume(),
								"v is a binary word",
								"i < K")
							word, rowIndex := given[0], given[1]
							shift := b.TermAs[Int]("M * H + row(v, i)")
							magnitude := b.Have(
								"the row measures v within M · H",
								"|real_of_int(row(v, i))| ≤ &M * &H",
								By(measured.At(v, i), word, rowIndex),
							)
							shiftReal := b.Have(
								"in ℝ the shifted measurement is M · H plus the measurement",
								"real_of_int(M * H + row(v, i)) = &M * &H + real_of_int(row(v, i))",
								ByArith(
									real_int.AddBridge.At(b.TermAs[Int]("M * H"), b.TermAs[Int]("row(v, i)")),
									real_int.OfNumBridge.At(b.TermAs[Nat]("M * H"))),
							)
							inRange := b.Have(
								"so it lies in [0, 2MH + 1) in ℝ",
								"&0 ≤ real_of_int(M * H + row(v, i)) ∧ real_of_int(M * H + row(v, i)) < &(2 * M * H + 1)",
								ByArith(shiftReal, magnitude),
							)
							inRangeInt := b.Have(
								"and in ℤ",
								"0 ≤ M * H + row(v, i) ∧ M * H + row(v, i) < 2 * M * H + 1",
								By(
									inRange,
									real_int.OfNumBridge.At(b.TermAs[Nat]("0")),
									real_int.OfNumBridge.At(b.TermAs[Nat]("2 * M * H + 1")),
									real_int.LessEqBridge.At(b.TermAs[Int]("0"), shift),
									real_int.LessThanBridge.At(shift, b.TermAs[Int]("2 * M * H + 1"))),
							)
							b.Show(
								"a nonnegative integer below 2MH + 1 is a natural number below it",
								By(inRangeInt, At(naturalIndex, shift, b.TermAs[Nat]("2 * M * H + 1"))),
							)
						}),
					)
					codeWords := a.Have(
						"the code of a binary word is a word of length K over 2MH + 1 letters",
						Statement{
							Binders: "∀v:(num → num).",
							Hypotheses: []string{
								"v ∈ «binaryWords»",
							},
							Conclusion: "code(v) ∈ " +
								"indexed_functions({j:num | j < K}, λj:num. 0, λj:num. {j:num | j < 2 * M * H + 1})",
						},
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Nat]]("v")
							word := b.Assume()
							letters := b.Have(
								"below K its letters are below 2MH + 1",
								"∀i:num. i < K ⇒ code(v, i) < 2 * M * H + 1",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									rowIndex := c.Assume()
									c.Show(
										"the letter is the shifted measurement",
										By(shifted.At(v, i), codeDef, word, rowIndex))
								}),
							)
							padding := b.Have(
								"from K on its letters are 0",
								"∀i:num. ¬(i < K) ⇒ code(v, i) = 0",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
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
									indexed_functions.IndexedFunctionsDef.At(segK, zero, codeLetters)),
							)
						}),
					)
					v, w, collision := a.Obtain2As[Fun[Nat, Nat], Fun[Nat, Nat]](
						"two different binary words have the same code",
						"∃v w:(num → num). v ∈ «binaryWords» ∧ w ∈ «binaryWords» ∧ v ≠ w ∧ code(v) = code(w)",
						By(counting, codeWords, BinaryWordCollision.At(M, K, a.TermAs[Nat]("2 * M * H + 1"), code)),
						Named("v", "w"),
					)
					words := a.Conjuncts(
						collision,
						"v is a binary word",
						"w is a binary word",
						"v and w differ",
						"v and w have the same code")
					a.Take(v)
					a.Take(w)
					sameRows := a.Have(
						"the codes agree, so the rows measure v and w alike",
						"∀i:num. i < K ⇒ row(v, i) = row(w, i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							rowIndex := b.Assume()
							sameLetter := b.Have(
								"the shifted measurements are the same natural number",
								"num_of_int(M * H + row(v, i)) = num_of_int(M * H + row(w, i))",
								By(codeDef, words[3], rowIndex),
							)
							decodeV := b.Have(
								"which is the shifted measurement of v",
								"num_of_int(M * H + row(v, i)) = M * H + row(v, i)",
								By(shifted.At(v, i), words[0], rowIndex),
							)
							decodeW := b.Have(
								"and the shifted measurement of w",
								"num_of_int(M * H + row(w, i)) = M * H + row(w, i)",
								By(shifted.At(w, i), words[1], rowIndex),
							)
							b.Show(
								"cancel the shift",
								ByArith(sameLetter, decodeV, decodeW))
						}),
					)
					a.Show(
						"v and w are the two words",
						By(words[0], words[1], words[2], sameRows, rowDef),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					M, H *Expr[Nat],
					I *Expr[Set[A]],
					P *Arrow2[A, Nat, Int],
					finiteRows, bounded, counting Fact,
				) {
					_, numbering := a.ObtainAs[Fun[Nat, A]](
						"number the rows of I by the indices below card(I)",
						"∃e:(num → A). (∀i:num. i < card(I) ⇒ e(i) ∈ I) ∧ (∀x:A. x ∈ I ⇒ ∃i:num. i < card(I) ∧ e(i) = x)",
						By(finiteRows, num_segment.FiniteEnumeration.At(I)),
						Named("e"),
					)
					rows := a.Conjuncts(
						numbering,
						"each numbered row is a row of I",
						"each row of I is numbered")
					segM := a.TermAs[Set[Nat]]("{j:num | j < M}")
					zero := a.TermAs[Fun[Nat, Nat]]("λj:num. 0")
					bits := a.TermAs[Fun2[Nat, Nat, Bool]]("λj:num. {j:num | j < 2}")
					numberedBound := a.Have(
						"the numbered rows keep the entry bound H",
						"∀i j:num. i < card(I) ∧ j < M ⇒ |real_of_int((λi:num. λj:num. P(e(i), j))(i, j))| ≤ &H",
						By(bounded, rows[0]),
					)
					v, w, collision := a.Obtain2As[Fun[Nat, Nat], Fun[Nat, Nat]](
						"two different binary words have the same measurement on every numbered row",
						"∃v w:(num → num). "+
							"    v ∈ «binaryWords» ∧ "+
							"    w ∈ «binaryWords» ∧ "+
							"    v ≠ w ∧ "+
							"    (∀i:num. "+
							"        i < card(I) ⇒ "+
							"        Σ_{j<M} (λi:num. λj:num. P(e(i), j))(i, j) * v(j) = "+
							"        Σ_{j<M} (λi:num. λj:num. P(e(i), j))(i, j) * w(j))",
						By(
							numberedBound,
							counting,
							At(
								rowsCollision,
								M,
								a.TermAs[Nat]("card(I)"),
								H,
								a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λj:num. P(e(i), j)"))),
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
						"∀j:num. j < M ⇒ v(j) < 2 ∧ w(j) < 2",
						BySets(
							Normalized,
							words[0],
							words[1],
							At(
								indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[Nat]()),
								segM,
								zero,
								bits)),
					)
					d, dDef := a.LetAs[Fun[Nat, Int]]("d", "λj:num. &v(j) - w(j)")
					signed := a.Have(
						"the coordinates of d = v − w are −1, 0 and 1",
						"∀j:num. j < M ⇒ -1 ≤ d(j) ∧ d(j) ≤ 1",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							below := b.Assume()
							b.Show(
								"a difference of bits",
								ByArith(Normalized, dDef, below, digits.At(j), int_embed.OfNumLt, int_embed.OfNumLe))
						}),
					)
					nonzero := a.Have(
						"d is nonzero where v and w differ",
						"∃j:num. j < M ∧ d(j) ≠ 0",
						Derive(func(b *Argument) {
							j, differ := b.ObtainAs[Nat](
								"two different binary words differ at a letter below M",
								"∃j:num. j < M ∧ v(j) ≠ w(j)",
								BySets(
									Normalized,
									words[2],
									words[0],
									words[1],
									indexed_functions.IndexedFunctionsExtensional.At(segM, zero, bits, v, w)),
								Named("j"),
							)
							letter := b.Conjuncts(
								differ,
								"j < M",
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
						"∀i:A. i ∈ I ⇒ Σ_{j<M} P(i, j) * (&v(j) - w(j)) = 0",
						Derive(func(b *Argument) {
							b.FixAs[A]("i")
							row := b.Assume()
							k, numbered := b.ObtainAs[Nat](
								"the row i is numbered k",
								"∃k:num. k < card(I) ∧ e(k) = i",
								By(row, rows[1]),
								Named("k"),
							)
							index := b.Conjuncts(
								numbered,
								"k < card(I)",
								"e(k) = i")
							same := b.Have(
								"v and w have the same measurement at the row i",
								"Σ_{j<M} P(i, j) * v(j) = Σ_{j<M} P(i, j) * w(j)",
								By(index[0], index[1], words[3].At(k)),
							)
							termwise := b.Have(
								"each summand of the difference is the difference of the summands",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j ∈ {j:num | j < M}",
									},
									Conclusion: "(λj:num. P(i, j) * (&v(j) - w(j)))(j) = " +
										"(λj:num. (λj:num. P(i, j) * v(j))(j) - (λj:num. P(i, j) * w(j))(j))(j)",
								},
								ByArith(),
							)
							segment := b.TermAs[Set[Nat]]("{j:num | j < M}")
							difference := b.TermAs[Fun[Nat, Int]]("λj:num. P(i, j) * (&v(j) - w(j))")
							summands := b.Have(
								"so the sum of the difference is the sum of the differences",
								"Σ_{j<M} P(i, j) * (&v(j) - w(j)) = "+
									"Σ_{j<M} ((λj:num. P(i, j) * v(j))(j) - (λj:num. P(i, j) * w(j))(j))",
								By(
									termwise,
									int_sum.IntModuleSum,
									num_segment.FiniteBelowStrict.At(M),
									finite_sum.ModuleSumCongruence.At(
										b.TermAs[Op[Int]]("int_add"),
										b.TermAs[Int]("0"),
										segment,
										difference,
										b.TermAs[Fun[Nat, Int]]("λj:num. (λj:num. P(i, j) * v(j))(j) - (λj:num. P(i, j) * w(j))(j)"))),
							)
							b.Show(
								"which is the difference of the two equal measurements",
								ByArith(
									Normalized,
									same,
									summands,
									int_sum.Sub.At(
										segment,
										b.TermAs[Fun[Nat, Int]]("λj:num. P(i, j) * v(j)"),
										b.TermAs[Fun[Nat, Int]]("λj:num. P(i, j) * w(j)")),
									num_segment.FiniteBelowStrict.At(M)),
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
