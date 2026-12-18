package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CutRestriction: restricting a word on S to a part U of S, padding off U, gives a word on U.
var CutRestriction = cutRestrictionThm{family.Add(registry.ProofEntry{
	Name: "CutRestriction",
	Key:  "prop_626991b76996038a",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool). ∀x:(B → A).",
		Hypotheses: []string{
			"U ⊆ S",
			"x ∈ indexed_functions(S, λi:B. z, L)",
		},
		Conclusion: "normalize_on(U, z, x) ∈ indexed_functions(U, λi:B. z, L)",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Arrow2[B, A, Bool],
			x *Arrow[B, A],
			UInS, word Fact,
		) {
			onCut := a.Have(
				"normalizing to the cut preserves the label at each cut site",
				"∀i:B. i ∈ U ⇒ normalize_on(U, z, x, i) ∈ L(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[B]("i")
					inU := b.Assume()

					inS := b.Have(
						"a site on the cut belongs to the full site set",
						"i ∈ S",
						BySets(UInS, inU),
					)
					b.Do(
						By(
							Normalized,
							word,
							inS,
							inU,
							At(
								indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
								S,
								a.TermAs[Fun[B, A]]("λi:B. z"),
								L,
								i,
								x),
							At(functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()), U, z, x, i)),
					)

				}),
			)
			offCut := a.Have(
				"the other coordinates take the default value",
				"∀i:B. i ∉ U ⇒ normalize_on(U, z, x, i) = z",
				By(functions.NormalizeOnOut),
			)
			a.Show(
				"combine the cut labels with zero padding outside the cut",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(Normalized, onCut, offCut),
			)
		}),
})}

// CutJoin: a word on U and a word on S ∖ U join, by reading the first on U and the second off U, into
// a word on S.
var CutJoin = cutJoinThm{family.Add(registry.ProofEntry{
	Name: "CutJoin",
	Key:  "prop_61b1fbb24a58ceda",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool). ∀p q:(B → A).",
		Hypotheses: []string{
			"U ⊆ S",
			"p ∈ indexed_functions(U, λi:B. z, L)",
			"q ∈ indexed_functions(S ∖ U, λi:B. z, L)",
		},
		Conclusion: "(λi:B. COND(i ∈ U, p(i), q(i))) ∈ indexed_functions(S, λi:B. z, L)",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Arrow2[B, A, Bool],
			p, q *Arrow[B, A],
			UInS, left, right Fact,
		) {
			active := a.Have(
				"the joined word has a permitted label at every active site",
				"∀i:B. i ∈ S ⇒ COND(i ∈ U, p(i), q(i)) ∈ L(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[B]("i")
					inS := b.Assume()

					b.Cases(b.TermAs[Bool]("i ∈ U"))
					b.When(
						"take the label from the left word",
						func(c *Argument, inU Fact) {
							c.Do(
								By(
									inU,
									left,
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
										U,
										a.TermAs[Fun[B, A]]("λi:B. z"),
										L,
										i,
										p)),
							)
						})
					b.Otherwise(
						"take the label from the right word",
						func(c *Argument, notInU Fact) {

							inComplement := c.Have(
								"the active site outside the left side belongs to the right side",
								"i ∈ S ∖ U",
								BySets(inS, notInU),
							)
							c.Do(
								By(
									notInU,
									inComplement,
									right,
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
										a.TermAs[Set[B]]("S ∖ U"),
										a.TermAs[Fun[B, A]]("λi:B. z"),
										L,
										i,
										q)),
							)

						})

				}),
			)
			inactive := a.Have(
				"the joined word is zero off the active sites",
				"∀i:B. i ∉ S ⇒ COND(i ∈ U, p(i), q(i)) = z",
				Derive(func(b *Argument) {
					i := b.FixAs[B]("i")
					notInS := b.Assume()

					neitherSide := b.Have(
						"an inactive site belongs to neither side",
						"i ∉ U ∧ i ∉ S ∖ U",
						BySets(UInS, notInS),
					)
					b.Do(
						By(
							neitherSide,
							right,
							At(
								indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
								a.TermAs[Set[B]]("S ∖ U"),
								a.TermAs[Fun[B, A]]("λi:B. z"),
								L,
								i,
								q)),
					)

				}),
			)
			a.Show(
				"combine the active labels and inactive padding",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(Normalized, active, inactive),
			)
		}),
})}

// CutRecombine: a word on S is the join of its restrictions to U and to S ∖ U.
var CutRecombine = cutRecombineThm{family.Add(registry.ProofEntry{
	Name: "CutRecombine",
	Key:  "prop_6f7f82e1e2da0659",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool). ∀x:(B → A).",
		Hypotheses: []string{
			"U ⊆ S",
			"x ∈ indexed_functions(S, λi:B. z, L)",
		},
		Conclusion: "(λi:B. COND(i ∈ U, normalize_on(U, z, x, i), normalize_on(S ∖ U, z, x, i))) = x",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Arrow2[B, A, Bool],
			x *Arrow[B, A],
			UInS, word Fact,
		) {
			a.Do(Funext())
			i := a.FixAs[B]("i")

			a.Cases(a.TermAs[Bool]("i ∈ U"))
			a.When(
				"the join reads the left projection at a site in the cut",
				func(b *Argument, inU Fact) {
					b.Do(
						By(inU, At(functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()), U, z, x, i)),
					)
				})
			a.Otherwise(
				"outside the left cut the join reads the right projection",
				func(b *Argument, notInU Fact) {

					b.Cases(b.TermAs[Bool]("i ∈ S"))
					b.When(
						"an active site outside the left cut is in the right cut",
						func(c *Argument, inS Fact) {

							inComplement := c.Have(
								"record that the position belongs to the right side",
								"i ∈ S ∖ U",
								BySets(inS, notInU),
							)
							c.Do(
								By(
									notInU,
									inComplement,
									At(
										functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
										a.TermAs[Set[B]]("S ∖ U"),
										z,
										x,
										i)),
							)

						})
					b.Otherwise(
						"an inactive site is padded with zero",
						func(c *Argument, notInS Fact) {

							notInComplement := c.Have(
								"an inactive position does not belong to the right side",
								"i ∉ S ∖ U",
								BySets(notInS),
							)
							c.Do(
								By(
									Normalized,
									notInS,
									notInU,
									notInComplement,
									word,
									At(
										functions.NormalizeOnOut.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
										a.TermAs[Set[B]]("S ∖ U"),
										z,
										x,
										i),
									At(
										indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
										S,
										a.TermAs[Fun[B, A]]("λi:B. z"),
										L,
										i,
										x)),
							)

						})

				})

		}),
})}

// CutComplement: padding a word on S over U is restricting it to S ∖ U.
var CutComplement = cutComplementThm{family.Add(registry.ProofEntry{
	Name: "CutComplement",
	Key:  "prop_a59bfb95612f9ad1",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool). ∀x:(B → A).",
		Hypotheses: []string{
			"x ∈ indexed_functions(S, λi:B. z, L)",
		},
		Conclusion: "(λi:B. COND(i ∈ U, z, x(i))) = normalize_on(S ∖ U, z, x)",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Arrow2[B, A, Bool],
			x *Arrow[B, A],
			word Fact,
		) {
			a.Do(Funext())
			i := a.FixAs[B]("i")

			a.Cases(a.TermAs[Bool]("i ∈ U"))
			a.When(
				"the conditional is the default value on the chosen cut",
				func(b *Argument, inU Fact) {

					notInComplement := b.Have(
						"a site in the cut is outside its complement",
						"i ∉ S ∖ U",
						BySets(inU),
					)
					b.Do(
						By(
							inU,
							notInComplement,
							At(
								functions.NormalizeOnOut.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
								a.TermAs[Set[B]]("S ∖ U"),
								z,
								x,
								i)),
					)

				})
			a.Otherwise(
				"compare the complement projection outside the chosen cut",
				func(b *Argument, notInU Fact) {

					b.Cases(b.TermAs[Bool]("i ∈ S"))
					b.When(
						"retain the word at a site in the complementary cut",
						func(c *Argument, inS Fact) {

							inComplement := c.Have(
								"a site in the tensor domain outside the cut belongs to its complement",
								"i ∈ S ∖ U",
								BySets(inS, notInU),
							)
							c.Do(
								By(
									notInU,
									inComplement,
									At(
										functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
										a.TermAs[Set[B]]("S ∖ U"),
										z,
										x,
										i)),
							)

						})
					b.Otherwise(
						"both projections default outside the tensor domain",
						func(c *Argument, notInS Fact) {

							outsideComplement := c.Have(
								"a site outside the tensor domain is outside the complementary cut",
								"i ∉ S ∖ U",
								BySets(notInS),
							)
							c.Do(
								By(
									Normalized,
									notInS,
									notInU,
									outsideComplement,
									word,
									At(
										functions.NormalizeOnOut.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
										a.TermAs[Set[B]]("S ∖ U"),
										z,
										x,
										i),
									At(
										indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
										S,
										a.TermAs[Fun[B, A]]("λi:B. z"),
										L,
										i,
										x)),
							)

						})

				})

		}),
})}

// CutJoinRestrictions: restricting the join of a word p on U and a word q on S ∖ U to U gives back p,
// and to S ∖ U gives back q.
var CutJoinRestrictions = cutJoinRestrictionsThm{family.Add(registry.ProofEntry{
	Name: "CutJoinRestrictions",
	Key:  "prop_f69e06f642deac55",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → bool). ∀p q:(B → A).",
		Hypotheses: []string{
			"p ∈ indexed_functions(U, λi:B. z, L)",
			"q ∈ indexed_functions(S ∖ U, λi:B. z, L)",
		},
		Conclusion: "normalize_on(U, z, λi:B. COND(i ∈ U, p(i), q(i))) = p ∧ " +
			"normalize_on(S ∖ U, z, λi:B. COND(i ∈ U, p(i), q(i))) = q",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Arrow2[B, A, Bool],
			p, q *Arrow[B, A],
			left, right Fact,
		) {
			a.Show(
				"evaluate both functions at the same input",
				SplitConj(
					Case(
						"the first projection recovers the left input word",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[B]("i")
							b.Cases(b.TermAs[Bool]("i ∈ U"))
							b.When(
								"use the left word at a site in the cut",
								func(c *Argument, inU Fact) {
									c.Do(
										By(
											inU,
											At(
												functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
												U,
												z,
												a.TermAs[Fun[B, A]]("λi:B. COND(i ∈ U, p(i), q(i))"),
												i)),
									)
								})
							b.Otherwise(
								"the left word defaults outside the cut",
								func(c *Argument, notInU Fact) {
									c.Do(
										By(
											Normalized,
											notInU,
											left,
											At(
												functions.NormalizeOnOut.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
												U,
												z,
												a.TermAs[Fun[B, A]]("λi:B. COND(i ∈ U, p(i), q(i))"),
												i),
											At(
												indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
												U,
												a.TermAs[Fun[B, A]]("λi:B. z"),
												L,
												i,
												p)),
									)
								})
						}),
					),
					Case(
						"the complementary projection recovers the right input word",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[B]("i")
							b.Cases(b.TermAs[Bool]("i ∈ S ∖ U"))
							b.When(
								"use the right word at a site in the complementary cut",
								func(c *Argument, inComplement Fact) {

									notInU := c.Have(
										"a complementary site is outside the left cut",
										"i ∉ U",
										BySets(inComplement),
									)
									c.Do(
										By(
											inComplement,
											notInU,
											At(
												functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
												a.TermAs[Set[B]]("S ∖ U"),
												z,
												a.TermAs[Fun[B, A]]("λi:B. COND(i ∈ U, p(i), q(i))"),
												i)),
									)

								})
							b.Otherwise(
								"the right word defaults outside the complementary cut",
								func(c *Argument, notInComplement Fact) {
									c.Do(
										By(
											Normalized,
											notInComplement,
											right,
											At(
												functions.NormalizeOnOut.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
												a.TermAs[Set[B]]("S ∖ U"),
												z,
												a.TermAs[Fun[B, A]]("λi:B. COND(i ∈ U, p(i), q(i))"),
												i),
											At(
												indexed_functions.IndexedFunctionsInactive.Inst(TypeBinder.BindA[A](), TypeBinder.BindI[B]()),
												a.TermAs[Set[B]]("S ∖ U"),
												a.TermAs[Fun[B, A]]("λi:B. z"),
												L,
												i,
												q)),
									)
								})
						}),
					),
				),
			)
		}),
})}
