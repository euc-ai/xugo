package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The sites and words of the relabelling
// ---------------------------------------------------------------------------

// relabelledCoordinates tracks membership in S through the relabelling and its inverse.
var relabelledCoordinates = relabelledCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "relabelledCoordinates",
	Key:  "prop_4a82587c854916b3",
	Build: family.Theorem(Statement{
		Binders:    "∀Y S:set(C). ∀u:(C → B).",
		Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)"},
		Conclusion: "(∀c:C. c ∈ Y ⇒ (u(c) ∈ image(u, S) ⇔ c ∈ S)) ∧ " +
			"(∀b:B. " +
			"    b ∈ image(u, Y) ⇒ " +
			"    inverse_on(Y, u, b) ∈ Y ∧ " +
			"    u(inverse_on(Y, u, b)) = b ∧ " +
			"    (b ∈ image(u, S) ⇔ inverse_on(Y, u, b) ∈ S))",
	}, func(a *Argument, Y, S *Expr[Set[C]], u *Arrow[C, B], subset, injective Fact) {
		membership := a.Have(
			"injectivity detects membership in the image of S",
			"∀c:C. c ∈ Y ⇒ (u(c) ∈ image(u, S) ⇔ c ∈ S)",
			Derive(func(b *Argument) {
				b.FixAs[C]("c")
				inY := b.Assume()
				b.Show(
					"c is its image's only preimage in Y",
					BySets(subset, injective, inY, functions.InjectiveOnDef.At(Y, u)))
			}))
		a.Show(
			"the coordinate correspondence and its inverse",
			SplitConj(
				Case(
					"membership is preserved and reflected along u",
					By(membership)),
				Case(
					"the inverse lies in Y and maps back to the selected coordinate",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						inImage := b.Assume()
						c := b.TermAs[C]("inverse_on(Y, u, x)")
						b.Show(
							"read membership at the inverse",
							By(
								Normalized,
								inImage,
								membership.At(c),
								functions.InverseOnIn.At(Y, u, x),
								functions.InverseOnRight.At(Y, u, x)))
					}))))
	}),
})}

// paddedSourceRoundTrip — a word on the sites C that is zero off Y selects a word on the sites B
// that is zero off the image of Y and pulls back to it: the inverse of u recovers each site of Y.
var paddedSourceRoundTrip = paddedSourceRoundTripThm{family.Add(registry.ProofEntry{
	Name: "paddedSourceRoundTrip",
	Key:  "prop_b65258d4801cb7e5",
	Build: family.Theorem(Statement{
		Binders:    "∀Y:set(C). ∀u:(C → B). ∀y:(C → num → num).",
		Hypotheses: []string{"injective_on(Y, u)", "∀c:C. c ∉ Y ⇒ y(c) = (λk:num. 0)"},
		Conclusion: "(∀b:B. b ∉ image(u, Y) ⇒ «selected word»(y, b) = (λk:num. 0)) ∧ " +
			"«source word»(«selected word»(y)) = y",
	}, func(
		a *Argument,
		Y *Expr[Set[C]],
		u *Arrow[C, B],
		y *Arrow[C, Fun[Nat, Nat]],
		injective, padded Fact,
	) {
		a.Show(
			"relabelling pads the word with zeros and retains its original coordinates",
			SplitConj(
				Case(
					"the selected word is zero outside the image",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						outside := b.Assume()
						b.Show(
							"the padded branch is zero",
							By(outside))
					})),
				Case(
					"the selected word pulls back to the original",
					Funext(),
					Derive(func(b *Argument) {
						c := b.FixAs[C]("c")
						b.FixAs[Nat]("k")
						b.Cases(b.TermAs[Bool]("c ∈ Y"))
						b.When(
							"on Y the inverse recovers c",
							func(d *Argument, active Fact) {
								inImage := d.Have(
									"the site has an image",
									"u(c) ∈ image(u, Y)",
									BySets(active))
								d.Show(
									"the relabelled word has the same coordinate",
									By(Normalized, active, inImage, injective, functions.InverseOnLeft.At(Y, u, c)))
							})
						b.Otherwise(
							"outside Y both words are zero",
							func(d *Argument, inactive Fact) {
								d.Show(
									"the padding agrees",
									By(Normalized, inactive, padded.At(c)))
							})
					}))))
	}),
})}

// paddedSelectedRoundTrip — a word on the sites B that is zero off the image of Y is the selected
// word of the word it pulls back to: at a site of the image the inverse of u leads back to that
// site, and every other site carries the zero label on both sides.
var paddedSelectedRoundTrip = paddedSelectedRoundTripThm{family.Add(registry.ProofEntry{
	Name: "paddedSelectedRoundTrip",
	Key:  "prop_306e5f3af8b140b4",
	Build: family.Theorem(Statement{
		Binders:    "∀Y:set(C). ∀u:(C → B). ∀z:(B → num → num).",
		Hypotheses: []string{"∀b:B. b ∉ image(u, Y) ⇒ z(b) = (λk:num. 0)"},
		Conclusion: "«selected word»(«source word»(z)) = z",
	}, func(a *Argument, Y *Expr[Set[C]], u *Arrow[C, B], z *Arrow[B, Fun[Nat, Nat]], padded Fact) {
		a.Do(Funext())
		x := a.FixAs[B]("x")
		a.FixAs[Nat]("k")
		a.Cases(a.TermAs[Bool]("x ∈ image(u, Y)"))
		a.When(
			"at a selected site the inverse maps back to x",
			func(b *Argument, active Fact) {
				b.Show(
					"the two words agree at x",
					By(Normalized, active, functions.InverseOnIn.At(Y, u, x), functions.InverseOnRight.At(Y, u, x)))
			})
		a.Otherwise(
			"every other site is padded with zero",
			func(b *Argument, inactive Fact) {
				b.Show(
					"the padding agrees",
					By(Normalized, inactive, padded.At(x)))
			})
	}),
})}

// ---------------------------------------------------------------------------
// What the relabelled tensor reads
// ---------------------------------------------------------------------------

// relabelledLabels — relabelling along a map injective on Y gives the image of a site of Y the
// label set the site had: the relabelled tensor reads its labels at the inverse of the map.
var relabelledLabels = relabelledLabelsThm{family.Add(registry.ProofEntry{
	Name: "relabelledLabels",
	Key:  "prop_6636a029f6dd72f9",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Y:set(C). ∀u:(C → B). ∀T:site_tensor(A, C). ∀c:C.",
		Hypotheses: []string{"injective_on(Y, u)", "c ∈ Y"},
		Conclusion: "«relabel tensor»(T).labels(u(c)) = T.labels(c)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Y *Expr[Set[C]],
		u *Arrow[C, B],
		T *Expr[SiteTensor[A, C]],
		c *Expr[C],
		injective, cIn Fact,
	) {
		inImage := a.Have(
			"the image of the site is in the relabelled carrier",
			"u(c) ∈ image(u, Y)",
			BySets(cIn))
		a.Show(
			"read the alphabet at the original site, which the inverse recovers",
			Simp(Fwd(site_tensor.SiteLabelsDef)),
			By(Normalized, injective, cIn, inImage, functions.InverseOnLeft.At(Y, u, c)))
	}),
})}

// relabelledCoefficient — a word that is zero off the image of Y has, in the relabelled tensor,
// the coefficient its pullback to the original sites has in the original tensor.
var relabelledCoefficient = relabelledCoefficientThm{family.Add(registry.ProofEntry{
	Name: "relabelledCoefficient",
	Key:  "prop_7f6c9522afb4d660",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Y:set(C). ∀u:(C → B). ∀T:site_tensor(A, C). ∀z:(B → num → num).",
		Hypotheses: []string{"∀b:B. b ∉ image(u, Y) ⇒ z(b) = λk:num. 0"},
		Conclusion: "«relabel tensor»(T).coeff(z) = T.coeff(«source word»(z))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Y *Expr[Set[C]],
		u *Arrow[C, B],
		T *Expr[SiteTensor[A, C]],
		z *Arrow2[B, Nat, Nat],
		padding Fact,
	) {
		a.Show(
			"read the coefficient at the original word",
			Simp(Fwd(site_tensor.SiteCoeffDef)),
			By(padding))
	}),
})}

// relabelledTensorData carries the format of a tensor on S to the image of S: the relabelled
// tensor is a tensor there, and its words are the padded words whose pullbacks are words of T.
var relabelledTensorData = relabelledTensorDataThm{family.Add(registry.ProofEntry{
	Name: "relabelledTensorData",
	Key:  "prop_34f3c5f436bcc991",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀Y S:set(C). ∀u:(C → B). ∀T:site_tensor(A, C).",
		Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)", "site_tensor_on(R, S, T)"},
		Conclusion: "site_tensor_on(R, image(u, S), «relabel tensor»(T)) ∧ " +
			"(∀z:(B → num → num). " +
			"    z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, «relabel tensor»(T).labels) ⇔ " +
			"    (∀b:B. b ∉ image(u, Y) ⇒ z(b) = λk:num. 0) ∧ " +
			"    «source word»(z) ∈ indexed_functions(S, λc:C. λk:num. 0, T.labels))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		wordConditions := ctx.Lemma(
			"∀S:set(C). ∀L:(C → set(num → num)). ∀z:(C → num → num). "+
				"    z ∈ indexed_functions(S, λc:C. λk:num. 0, L) ⇔ "+
				"    (∀c:C. c ∈ S ⇒ z(c) ∈ L(c)) ∧ (∀c:C. c ∉ S ⇒ z(c) = λk:num. 0)",
			func(b *Argument, S *Expr[Set[C]], L *Arrow2[C, Fun[Nat, Nat], Bool], z *Arrow2[C, Nat, Nat]) {
				b.Show(
					"a choice reads a label on active sites and zero outside",
					BySets(
						indexed_functions.IndexedFunctionsDef.At(S, b.TermAs[Fun2[C, Nat, Nat]]("λc:C. λk:num. 0"), L)))
			})
		wordMembership := ctx.Lemma(Statement{
			Binders: "∀Y S:set(C). " +
				"∀u:(C → B). " +
				"∀L:(C → set(num → num)). " +
				"∀M:(B → set(num → num)). " +
				"∀z:(B → num → num).",
			Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)", "∀c:C. c ∈ Y ⇒ M(u(c)) = L(c)"},
			Conclusion: "z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, M) ⇔ " +
				"(∀b:B. b ∉ image(u, Y) ⇒ z(b) = λk:num. 0) ∧ " +
				"«source word»(z) ∈ indexed_functions(S, λc:C. λk:num. 0, L)",
		}, func(
			a *Argument,
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			L *Arrow2[C, Fun[Nat, Nat], Bool],
			M *Arrow2[B, Fun[Nat, Nat], Bool],
			z *Arrow2[B, Nat, Nat],
			subset, injective, labelMatch Fact,
		) {
			coordinates := a.Conjuncts(
				GroupPremises(subset, injective, relabelledCoordinates.At(Y, S, u)),
				"membership in S is read at the source site",
				"the inverse of a selected site is a source site with the same membership")
			sourceMembership, selectedMembership := coordinates[0], coordinates[1]
			IS := a.TermAs[Set[B]]("image(u, S)")
			zeroB := a.TermAs[Fun2[B, Nat, Nat]]("λb:B. λk:num. 0")
			subImage := a.Have(
				"the active selected sites are inside the relabelled carrier",
				"image(u, S) ⊆ image(u, Y)",
				By(subset, set_image.ImageSubset.At(u, S, Y)))
			a.Iff()
			a.Forward(
				"a selected word is zero off the image and reads as a source word",
				func(b *Argument, word Fact) {
					b.Show(
						"read the selected word at the corresponding sites",
						SplitConj(
							Case(
								"off the image its value is zero",
								Derive(func(c *Argument) {
									x := c.FixAs[B]("x")
									outside := c.Assume()
									c.Show(
										"off the image it is outside the active sites",
										BySets(outside, subImage, indexed_functions.IndexedFunctionsInactive.At(IS, zeroB, M, x, z), word))
								})),
							Case(
								"the source word chooses labels on S and vanishes off S",
								Simp(Fwd(wordConditions)),
								SplitConj(
									Case(
										"at a site of S read the matching selected label",
										Derive(func(c *Argument) {
											s := c.FixAs[C]("s")
											inS := c.Assume()
											inY := c.Have(
												"the active site belongs to Y",
												"s ∈ Y",
												BySets(subset, inS))
											us := c.TermAs[B]("u(s)")
											c.Show(
												"the selected label is an original label",
												By(
													Normalized,
													inS,
													inY,
													word,
													sourceMembership.At(s),
													labelMatch.At(s),
													indexed_functions.IndexedFunctionsCoordinate.At(IS, zeroB, M, us, z)))
										})),
									Case(
										"off S the source word is zero",
										Derive(func(c *Argument) {
											s := c.FixAs[C]("s")
											out := c.Assume()
											c.Cases(c.TermAs[Bool]("s ∈ Y"))
											c.When(
												"inside Y the image site is inactive",
												func(d *Argument, inY Fact) {
													us := d.TermAs[B]("u(s)")
													d.Show(
														"read the zero at its selected site",
														By(
															out,
															inY,
															word,
															sourceMembership.At(s),
															indexed_functions.IndexedFunctionsInactive.At(IS, zeroB, M, us, z)))
												})
											c.Otherwise(
												"outside Y the source word is padded",
												func(d *Argument, outY Fact) {
													d.Show(
														"the padding is zero",
														By(outY))
												})
										}))))))
				})
			a.Backward(
				"a padded word whose source word is admissible chooses the selected labels",
				func(b *Argument, paddedSource Fact) {
					data := b.Conjuncts(
						paddedSource,
						"the selected word is padded",
						"the source word is admissible")
					padded, admissible := data[0], data[1]
					sourceWord := b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)")
					zeroC := b.TermAs[Fun2[C, Nat, Nat]]("λc:C. λk:num. 0")
					b.Show(
						"test the image word on and off its active sites",
						Simp(Fwd(ctx.AtTypeVars(wordConditions, TypeBinder.BindC[B]()))),
						SplitConj(
							Case(
								"on the image of S use the label at the inverse site",
								Derive(func(c *Argument) {
									x := c.FixAs[B]("x")
									active := c.Assume()
									inY := c.Have(
										"the active image site lies in the carrier image",
										"x ∈ image(u, Y)",
										BySets(active, subImage))
									s := c.TermAs[C]("inverse_on(Y, u, x)")
									c.Show(
										"the original label reads as the selected label",
										By(
											active,
											inY,
											admissible,
											selectedMembership.At(x),
											labelMatch.At(s),
											indexed_functions.IndexedFunctionsCoordinate.At(S, zeroC, L, s, sourceWord)))
								})),
							Case(
								"off the image of S the word is zero",
								Derive(func(c *Argument) {
									x := c.FixAs[B]("x")
									inactive := c.Assume()
									c.Cases(c.TermAs[Bool]("x ∈ image(u, Y)"))
									c.When(
										"inside the carrier image the inverse site is inactive",
										func(d *Argument, inY Fact) {
											s := d.TermAs[C]("inverse_on(Y, u, x)")
											d.Show(
												"the source word is zero at its inactive coordinate",
												By(
													inactive,
													inY,
													admissible,
													selectedMembership.At(x),
													indexed_functions.IndexedFunctionsInactive.At(S, zeroC, L, s, sourceWord)))
										})
									c.Otherwise(
										"outside the carrier image the given padding applies",
										func(d *Argument, outY Fact) {
											d.Show(
												"read the zero padding",
												By(outY, padded.At(x)))
										})
								}))))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			T *Expr[SiteTensor[A, C]],
			subset, injective, onS Fact,
		) {
			oldLabels := a.TermAs[Fun2[C, Fun[Nat, Nat], Bool]]("T.labels")
			newLabels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("«relabel tensor»(T).labels")
			words := a.Have(
				"a relabelled word chooses labels precisely when its old word does and it is padded",
				"∀z:(B → num → num). "+
					"    z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, «relabel tensor»(T).labels) ⇔ "+
					"    (∀b:B. b ∉ image(u, Y) ⇒ z(b) = λk:num. 0) ∧ "+
					"    «source word»(z) ∈ indexed_functions(S, λc:C. λk:num. 0, T.labels)",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					b.Show(
						"the relabelled labels are the original labels at corresponding sites",
						By(
							subset,
							injective,
							At(relabelledLabels, R, Y, u, T),
							At(wordMembership, Y, S, u, oldLabels, newLabels, z)))
				}))
			coordinates := a.Conjuncts(
				GroupPremises(subset, injective, relabelledCoordinates.At(Y, S, u)),
				"membership in S is read at the source site",
				"the inverse of a selected site is a source site with the same membership")
			inSource := coordinates[1]
			outside := a.Have(
				"outside the active image the label set is the unit singleton",
				"∀b:B. b ∉ image(u, S) ⇒ «relabel tensor»(T).labels(b) = {λk:num. 0}",
				Derive(func(b *Argument) {
					x := b.FixAs[B]("x")
					out := b.Assume()
					b.Cases(b.TermAs[Bool]("x ∈ image(u, Y)"))
					b.When(
						"inside the carrier image the inverse site is inactive",
						func(c *Argument, inImage Fact) {
							s := c.TermAs[C]("inverse_on(Y, u, x)")
							c.Show(
								"use the original unit label off S",
								Simp(Fwd(site_tensor.SiteLabelsDef)),
								By(out, inImage, onS, inSource.At(x), site_tensor.OnOutside.At(R, S, T, s)))
						})
					b.Otherwise(
						"outside the carrier image use the padded singleton",
						func(c *Argument, outImage Fact) {
							c.Show(
								"relabelling inserts a unit slot",
								Simp(Fwd(site_tensor.SiteLabelsDef)),
								By(outImage))
						})
				}))
			onImage := a.Have(
				"the relabelled tensor is on the image of its site set",
				"site_tensor_on(R, image(u, S), «relabel tensor»(T))",
				Simp(Fwd(site_tensor.SiteTensorOnDef)),
				SplitConjAll(
					Case(
						"the image of the original finite sites is finite",
						By(onS, site_tensor.OnFinite.At(R, S, T), finite_set.FiniteImage.At(u, S))),
					Case(
						"each new label set is finite",
						Derive(func(b *Argument) {
							b.FixAs[B]("x")
							b.Cases(b.TermAs[Bool]("x ∈ image(u, Y)"))
							b.When(
								"an image site's label set comes from its inverse site",
								func(c *Argument, inImage Fact) {
									s := c.TermAs[C]("inverse_on(Y, u, x)")
									c.Show(
										"the source label set is finite",
										By(onS, inImage, site_tensor.OnLabelsFinite.At(R, S, T, s)))
								})
							b.Otherwise(
								"every other site has the one padding label",
								func(c *Argument, outImage Fact) {
									c.Show(
										"a singleton label set is finite",
										By(outImage, finite_set.FiniteSing.At(c.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
								})
						})),
					Case(
						"sites outside the active image have the unit label",
						By(outside, site_tensor.SiteLabelsDef)),
					Case(
						"an admissible word reads a coefficient in the carrier",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun2[B, Nat, Nat]]("z")
							word := b.Assume()
							y := b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)")
							b.Show(
								"the admissible word's original coefficient is in the carrier",
								By(
									onS,
									word,
									words.At(z),
									site_tensor.SiteLabelsDef,
									site_tensor.SiteCoeffDef,
									site_tensor.OnChoiceCoeff.At(R, S, T, y)))
						})),
					Case(
						"all other words have coefficient zero",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun2[B, Nat, Nat]]("z")
							word := b.Assume()
							y := b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)")
							b.Show(
								"failure to be padded or failure of original membership forces zero",
								By(
									onS,
									word,
									words.At(z),
									site_tensor.SiteLabelsDef,
									site_tensor.SiteCoeffDef,
									site_tensor.OnOffChoiceZero.At(R, S, T, y)))
						}))))
			a.Show(
				"collect the relabelled format and word correspondence",
				By(onImage, words))
		})
	}),
})}

// ---------------------------------------------------------------------------
// Relabelling commutes with the diagonal and with grouping
// ---------------------------------------------------------------------------

// tensorEqOnChoices — two tensors on J with the same labels are equal when their coefficients agree
// at every word of the common format: off the format both coefficients are zero. The laws below
// compare tensors this way.
var tensorEqOnChoices = tensorEqOnChoicesThm{family.Add(registry.ProofEntry{
	Name: "tensorEqOnChoices",
	Key:  "prop_9466815bb16fb107",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)", "T.labels = U.labels",
			"∀z:(B → num → num). z ∈ indexed_functions(J, λb:B. λk:num. 0, T.labels) ⇒ T.coeff(z) = U.coeff(z)",
		},
		Conclusion: "T = U",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, sameLabels, sameCoefficients Fact,
	) {
		a.Show(
			"the labels and every coefficient agree",
			Simp(Fwd(site_tensor.SiteTensorData.Ext)),
			SplitConj(
				Case(
					"the labels define the same format",
					By(sameLabels)),
				Case(
					"compare coefficients on and off the common format",
					Funext(),
					Derive(func(b *Argument) {
						z := b.FixAs[Fun2[B, Nat, Nat]]("z")
						b.Cases(b.TermAs[Bool]("z ∈ indexed_functions(J, λb:B. λk:num. 0, T.labels)"))
						b.When(
							"on the common format use the given agreement",
							func(c *Argument, onWord Fact) {
								c.Show(
									"the chosen-word coefficients agree",
									By(onWord, sameCoefficients.At(z)))
							})
						b.Otherwise(
							"off the common format both coefficients are zero",
							func(c *Argument, offWord Fact) {
								c.Show(
									"both tensors have zero coefficients there",
									By(
										Normalized,
										offWord,
										onT,
										onU,
										sameLabels,
										site_tensor.OnOffChoiceZero.At(R, J, T, z),
										site_tensor.OnOffChoiceZero.At(R, J, U, z)))
							})
					}))))
	}),
})}

// relabelledDiagonal carries a diagonal to the image of its site set under an
// injective relabelling, with unit slots at the sites outside the image.
var relabelledDiagonal = relabelledDiagonalThm{family.Add(registry.ProofEntry{
	Name: "relabelledDiagonal",
	Key:  "prop_fce3017e2cce996",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀Y S:set(C). ∀u:(C → B). ∀L:set(num → num).",
		Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)"},
		Conclusion: "«relabel tensor»(site_diagonal(R, S, L)) = site_diagonal(R, image(u, S), L)",
		Abbrev: Abbrev{
			{Name: "source constant", Text: "λw:(num → num). λc:C. COND(c ∈ S, w, λk:num. 0)"},
			{Name: "selected constant", Text: "λw:(num → num). λb:B. COND(b ∈ image(u, S), w, λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		paddedConstant := ctx.Lemma(Statement{
			Binders:    "∀Y S:set(C). ∀u:(C → B). ∀w:(num → num).",
			Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)"},
			Conclusion: "«selected word»(«source constant»(w)) = «selected constant»(w)",
		}, func(
			a *Argument,
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			w *Expr[Fun[Nat, Nat]],
			subset, injective Fact,
		) {
			a.Do(Funext())
			a.FixAs[B]("x")
			a.FixAs[Nat]("k")
			a.Cases(a.TermAs[Bool]("x ∈ image(u, Y)"))
			a.When(
				"on the image of Y, membership in S determines the coordinate",
				func(b *Argument, active Fact) {
					b.Show(
						"the two words use the same branch",
						By(Normalized, subset, injective, active, relabelledCoordinates.At(Y, S, u)))
				})
			a.Otherwise(
				"outside the image of Y, neither word uses w",
				func(b *Argument, inactive Fact) {
					b.Show(
						"both words are zero",
						BySets(subset, inactive, set_image.ImageSubset.At(u, S, Y)))
				})
		})
		constantWord := ctx.Lemma(Statement{
			Binders:    "∀Y S:set(C). ∀u:(C → B). ∀z:(B → num → num). ∀w:(num → num).",
			Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)"},
			Conclusion: "z = «selected constant»(w) ⇔ " +
				"(∀b:B. b ∉ image(u, Y) ⇒ z(b) = (λk:num. 0)) ∧ «source word»(z) = «source constant»(w)",
		}, func(a *Argument, Y, S *Expr[Set[C]], u *Arrow[C, B], z *Arrow[B, Fun[Nat, Nat]],
			w *Expr[Fun[Nat, Nat]], subset, injective Fact) {
			constant := a.TermAs[Fun[C, Fun[Nat, Nat]]]("«source constant»(w)")
			a.Iff()
			a.Forward(
				"a constant word on the image is padded and pulls back to a constant word",
				func(b *Argument, onImage Fact) {
					padded := b.Have(
						"the source constant vanishes outside Y",
						"∀c:C. c ∉ Y ⇒ «source constant»(w, c) = (λk:num. 0)",
						BySets(subset))
					b.Show(
						"pull back the selected source constant",
						By(
							subset,
							injective,
							onImage,
							padded,
							At(paddedConstant, Y, S, u, w),
							paddedSourceRoundTrip.At(Y, u, constant)))
				})
			a.Backward(
				"a padded word with constant pullback is the selected constant",
				func(b *Argument, onSource Fact) {
					b.Show(
						"relabel the pullback to recover the word",
						By(
							subset,
							injective,
							onSource,
							At(paddedConstant, Y, S, u, w),
							paddedSelectedRoundTrip.At(Y, u, z)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			L *Expr[Set[Fun[Nat, Nat]]],
			subset, injective Fact,
		) {
			a.Do(Simp(
				Fwd(site_tensor.SiteDiagonalDef),
				Fwd(site_tensor.SiteTensorData.Inj),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Show(
				"the image diagonal has the relabelled alphabet and the same constant words",
				SplitConj(
					Case(
						"the alphabet at each site is determined by membership in the image of S",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[B]("x")
							b.FixAs[Fun[Nat, Nat]]("v")
							b.Cases(b.TermAs[Bool]("x ∈ image(u, Y)"))
							b.When(
								"inside the ambient image, use the corresponding source alphabet",
								func(c *Argument, active Fact) {
									c.Show(
										"membership agrees",
										By(Normalized, subset, injective, active, relabelledCoordinates.At(Y, S, u)))
								})
							b.Otherwise(
								"outside the ambient image, the alphabet contains only zero",
								func(c *Argument, inactive Fact) {
									c.Show(
										"membership agrees",
										BySets(subset, inactive, set_image.ImageSubset.At(u, S, Y)))
								})
						})),
					Case(
						"a word contributes one in both coefficient functions precisely when it has a constant label",
						Derive(func(b *Argument) {
							pointwise := b.Have(
								"the coefficient functions agree on every word",
								"∀z:(B → num → num). "+
									"    COND(∀x:B. x ∉ image(u, Y) ⇒ z(x) = (λk:num. 0), "+
									"        COND(∃w:(num → num). w ∈ L ∧ «source word»(z) = «source constant»(w), R.one, R.zero), "+
									"        R.zero) = "+
									"    COND(∃w:(num → num). w ∈ L ∧ z = «selected constant»(w), R.one, R.zero)",
								Derive(func(c *Argument) {
									z := c.FixAs[Fun[B, Fun[Nat, Nat]]]("z")
									word := c.Have(
										"the same label witnesses constancy in either description",
										"(∃w:(num → num). w ∈ L ∧ z = «selected constant»(w)) ⇔ "+
											"(∀x:B. x ∉ image(u, Y) ⇒ z(x) = (λk:num. 0)) ∧ "+
											"(∃w:(num → num). w ∈ L ∧ «source word»(z) = «source constant»(w))",
										Derive(func(d *Argument) {
											d.Iff()
											d.Forward(
												"pull back the constant word and its padding",
												func(e *Argument, selected Fact) {
													w, constant := e.UnpackAs[Fun[Nat, Nat]](selected, "w")
													e.Show(
														"w also witnesses source constancy",
														SplitConj(
															Case(
																"the image word has zero padding",
																By(subset, injective, constant, At(constantWord, Y, S, u, z, w))),
															Case(
																"the pullback uses w",
																Witness(w),
																By(subset, injective, constant, At(constantWord, Y, S, u, z, w)))))
												})
											d.Backward(
												"the padded source constant gives a constant image word",
												func(e *Argument, source Fact) {
													parts := e.Conjuncts(
														source,
														"the word is zero off the image",
														"the pullback is constant")
													padded, constantPullback := parts[0], parts[1]
													w, constant := e.UnpackAs[Fun[Nat, Nat]](constantPullback, "w")
													e.Take(w)
													e.Show(
														"w remains the constant label after relabelling",
														By(subset, injective, padded, constant, At(constantWord, Y, S, u, z, w)))
												})
										}))
									c.Show(
										"both coefficients read the same constant-word condition",
										By(word))
								}))
							b.Show(
								"pointwise equality identifies the coefficients",
								By(pointwise))
						}))))
		})
	}),
})}

// groupRelabelling commutes with grouping because corresponding fibres
// contain the same active indices.
var groupRelabelling = groupRelabellingThm{family.Add(registry.ProofEntry{
	Name: "groupRelabelling",
	Key:  "prop_69b5de212803faac",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀I:set(num). " +
			"∀Y:set(C). " +
			"∀u:(C → B). " +
			"∀T:site_tensor(A, num). " +
			"∀p:(num → C). " +
			"∀q:(num → B).",
		Hypotheses: []string{
			"finite(Y)",
			"injective_on(Y, u)",
			"site_tensor_on(R, I, T)",
			"image(p, I) ⊆ Y",
			"q = λi:num. u(p(i))",
		},
		Conclusion: "«relabel tensor»(site_group(R, T, p)) = site_group(R, T, q)",
		Abbrev: Abbrev{
			{Name: "words", Text: "indexed_functions(I, λi:num. λk:num. 0, T.labels)"},
			{Name: "p pack", Text: "λt:(num → num → num). λc:C. " +
				"    label_pack(λi:num. COND(p(i) = c, t(i), λk:num. 0))"},
			{Name: "q pack", Text: "λt:(num → num → num). λx:B. " +
				"    label_pack(λi:num. COND(q(i) = x, t(i), λk:num. 0))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[Nat]],
		Y *Expr[Set[C]],
		u *Arrow[C, B],
		T *Expr[SiteTensor[A, Nat]],
		p *Arrow[Nat, C],
		q *Arrow[Nat, B],
		finiteY, injective, onI, pInY, compose Fact,
	) {
		r := a.TermAs[RingOps[A]]("R")
		U, uDef := a.LetAs[SiteTensor[A, C]]("U", "site_group(R, T, p)")
		V, vDef := a.LetAs[SiteTensor[A, B]]("V", "site_group(R, T, q)")
		W, wDef := a.LetAs[SiteTensor[A, B]]("W", "«relabel tensor»(U)")
		Yimage := a.TermAs[Set[B]]("image(u, Y)")
		qInY := a.Have(
			"every active index's selected site lies in the image of Y",
			"image(q, I) ⊆ image(u, Y)",
			BySets(pInY, compose))
		onU := a.Have(
			"the source grouping is a tensor on Y",
			"site_tensor_on(R, Y, U)",
			By(
				Normalized,
				R,
				onI,
				uDef,
				pInY,
				finiteY,
				index_placement.GroupOn.At(r, I, T, p),
				site_tensor.OnMono.At(r, a.TermAs[Set[C]]("image(p, I)"), Y, U)))
		onV := a.Have(
			"the selected grouping is a tensor on the image of Y",
			"site_tensor_on(R, image(u, Y), V)",
			By(
				Normalized,
				R,
				onI,
				vDef,
				qInY,
				finiteY,
				finite_set.FiniteImage.At(u, Y),
				index_placement.GroupOn.At(r, I, T, q),
				site_tensor.OnMono.At(r, a.TermAs[Set[B]]("image(q, I)"), Yimage, V)))
		sourceRelabel := a.Have(
			"relabelling preserves the format and labels of the source grouping",
			"site_tensor_on(R, image(u, Y), «relabel tensor»(U)) ∧ "+
				"(∀c:C. c ∈ Y ⇒ «relabel tensor»(U).labels(u(c)) = U.labels(c))",
			By(
				onU,
				injective,
				set_order.SubsetRefl.At(Y),
				relabelledTensorData.At(r, Y, Y, u, U),
				At(relabelledLabels, r, Y, u, U)))
		onW := a.Have(
			"the relabelled grouping is on the image of Y and retains its selected labels",
			"site_tensor_on(R, image(u, Y), W) ∧ (∀c:C. c ∈ Y ⇒ W.labels(u(c)) = U.labels(c))",
			wDef.Rw(),
			By(sourceRelabel))
		wParts := a.Conjuncts(
			onW,
			"the relabelled grouping is on its image",
			"selected labels read as source labels")
		onImageW, atSource := wParts[0], wParts[1]
		indices := a.Have(
			"an active index is in the source fibre exactly when it is in the selected fibre",
			"∀c:C. c ∈ Y ⇒ ∀i:num. i ∈ I ⇒ (p(i) = c ⇔ q(i) = u(c))",
			Derive(func(b *Argument) {
				b.FixAs[C]("c")
				inY := b.Assume()
				b.FixAs[Nat]("i")
				inI := b.Assume()
				b.Show(
					"use injectivity at the source points in Y",
					BySets(inY, inI, pInY, compose, functions.InjectiveOnDef.At(Y, u), injective))
			}))
		oldOutside := a.Have(
			"each index outside I has its original unit label",
			"∀i:num. i ∉ I ⇒ T.labels(i) = {λk:num. 0}",
			By(onI, At(site_tensor.OnOutside, r, I, T)))
		labels := a.Have(
			"relabelling and grouping have the same label sets",
			"W.labels = V.labels",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				b.Cases(b.TermAs[Bool]("x ∈ image(u, Y)"))
				b.When(
					"at a selected site compare the associated fibres",
					func(c *Argument, inImage Fact) {
						s := c.TermAs[C]("inverse_on(Y, u, x)")
						inverse := c.Have(
							"the inverse travels between corresponding sites",
							"inverse_on(Y, u, x) ∈ Y ∧ u(inverse_on(Y, u, x)) = x",
							By(inImage, functions.InverseOnIn.At(Y, u, x), functions.InverseOnRight.At(Y, u, x)))
						choices := c.Have(
							"the fibres agree up to indices with a unit label",
							"indexed_functions({i:num | p(i) = inverse_on(Y, u, x)}, λi:num. λk:num. 0, T.labels) = "+
								"indexed_functions({i:num | q(i) = x}, λi:num. λk:num. 0, T.labels)",
							Derive(func(d *Argument) {
								G := d.TermAs[Set[Nat]]("{i:num | p(i) = inverse_on(Y, u, x)}")
								H := d.TermAs[Set[Nat]]("{i:num | q(i) = x}")
								meet := d.TermAs[Set[Nat]]("{i:num | p(i) = inverse_on(Y, u, x)} ∩ I")
								pad := d.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
								lab := d.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels")
								cuts := d.Have(
									"both fibres extend their common active indices by unit labels",
									"({i:num | p(i) = inverse_on(Y, u, x)} ∩ I) ⊆ {i:num | p(i) = inverse_on(Y, u, x)} ∧ "+
										"({i:num | p(i) = inverse_on(Y, u, x)} ∩ I) ⊆ {i:num | q(i) = x} ∧ "+
										"(∀i:num. "+
										"    i ∈ {j:num | p(j) = inverse_on(Y, u, x)} ∧ i ∉ ({j:num | p(j) = inverse_on(Y, u, x)} ∩ I) ⇒ "+
										"    T.labels(i) = {λk:num. 0}) ∧ "+
										"(∀i:num. "+
										"    i ∈ {j:num | q(j) = x} ∧ i ∉ ({j:num | p(j) = inverse_on(Y, u, x)} ∩ I) ⇒ "+
										"    T.labels(i) = {λk:num. 0})",
									BySets(inverse, indices.At(s), oldOutside))
								d.Show(
									"adding unit labels does not change the available choices",
									By(
										cuts,
										indexed_functions.IndexedFunctionsSingletonFactors.At(meet, G, pad, lab),
										indexed_functions.IndexedFunctionsSingletonFactors.At(meet, H, pad, lab)))
							}))
						groupLabels := c.Have(
							"the labels are the packs of the same choices",
							"U.labels(inverse_on(Y, u, x)) = V.labels(x)",
							uDef.Rw(),
							vDef.Rw(),
							Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
							By(Normalized, choices))
						c.Show(
							"the relabelled slot has the selected label set",
							By(Normalized, inverse, atSource.At(s), groupLabels))
					})
				b.Otherwise(
					"off the selected sites both tensors have the unit label",
					func(c *Argument, offImage Fact) {
						c.Show(
							"apply both formats at the inactive site",
							By(
								Normalized,
								offImage,
								onImageW,
								onV,
								site_tensor.OnOutside.At(r, Yimage, W, x),
								site_tensor.OnOutside.At(r, Yimage, V, x)))
					})
			}))

		pChoices := a.Have(
			"packing a source word preserves its coefficient in the source grouping",
			"∀t:(num → num → num). t ∈ «words» ⇒ U.coeff(«p pack»(t)) = T.coeff(t)",
			uDef.Rw(),
			By(oldOutside, pInY, index_placement.GroupChoices.At(r, I, Y, T, p)))
		qChoices := a.Have(
			"the selected grouped words are the packs of the original words, with their original coefficients",
			"image(«q pack», «words») = indexed_functions(image(u, Y), λx:B. λk:num. 0, V.labels) ∧ "+
				"(∀t:(num → num → num). t ∈ «words» ⇒ V.coeff(«q pack»(t)) = T.coeff(t))",
			vDef.Rw(),
			By(oldOutside, qInY, index_placement.GroupChoices.At(r, I, Yimage, T, q)))
		qParts := a.Conjuncts(
			qChoices,
			"every selected grouped word is the pack of an original word",
			"packing retains the original coefficient")
		packedWords, packedCoefficient := qParts[0], qParts[1]
		coefficients := a.Have(
			"every admissible grouped word has the same coefficient on both sides",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"z ∈ indexed_functions(image(u, Y), λx:B. λk:num. 0, W.labels)",
				},
				Conclusion: "W.coeff(z) = V.coeff(z)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[B, Nat, Nat]]("z")
				word := b.Assume()
				t, packed := b.ObtainAs[Fun2[Nat, Nat, Nat]](
					"unpack the selected grouped word",
					"∃t:(num → num → num). t ∈ «words» ∧ z = «q pack»(t)",
					BySets(word, labels, packedWords))
				packParts := b.Conjuncts(
					packed,
					"the unpacked word is a choice of T's original labels",
					"packing it gives z")
				tWord, zPack := packParts[0], packParts[1]
				inactive := b.Have(
					"the unpacked word carries the zero label off I",
					"∀i:num. i ∉ I ⇒ t(i) = λk:num. 0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						outI := c.Assume()
						c.Show(
							"read the inactive coordinate of the unpacked word",
							By(
								outI,
								tWord,
								indexed_functions.IndexedFunctionsInactive.At(
									I,
									c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0"),
									c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels"),
									i,
									t)))
					}))
				// The fibres determine which entries are packed. Pulling back the
				// packed word then identifies the two coefficients.
				packsBack := b.Have(
					"pulling back the selected pack gives the original pack",
					"«source word»(z) = «p pack»(t)",
					Funext(),
					Derive(func(c *Argument) {
						s := c.FixAs[C]("s")
						c.FixAs[Nat]("k")
						c.Cases(c.TermAs[Bool]("s ∈ Y"))
						c.When(
							"inside Y the two packs read corresponding fibres",
							func(d *Argument, inY Fact) {
								sameFibre := d.Have(
									"an original word has the same restriction to both fibres",
									"(λi:num. COND(p(i) = s, t(i), λk:num. 0)) = (λi:num. COND(q(i) = u(s), t(i), λk:num. 0))",
									Funext(),
									Derive(func(e *Argument) {
										i := e.FixAs[Nat]("i")
										e.FixAs[Nat]("j")
										e.Cases(e.TermAs[Bool]("i ∈ I"))
										e.When(
											"at any active index the fibre tests agree",
											func(f *Argument, inI Fact) {
												f.Show(
													"both restrictions choose the same label",
													By(Normalized, inY, inI, indices.At(s)))
											})
										e.Otherwise(
											"an inactive index contributes a zero label",
											func(f *Argument, outI Fact) {
												f.Show(
													"either fibre test selects zero",
													By(Normalized, outI, inactive.At(i)))
											})
									}))
								d.Show(
									"the two packed labels agree",
									zPack.Rw(),
									sameFibre.Rw(),
									By(inY))
							})
						c.Otherwise(
							"outside Y the original fibre has no active index",
							func(d *Argument, outY Fact) {
								zeroFibre := d.Have(
									"the original word restricts to zero there",
									"(λi:num. COND(p(i) = s, t(i), λk:num. 0)) = (λi:num. λj:num. 0)",
									Funext(),
									Derive(func(e *Argument) {
										i := e.FixAs[Nat]("i")
										e.FixAs[Nat]("j")
										e.Cases(e.TermAs[Bool]("i ∈ I"))
										e.When(
											"an active index cannot land at s",
											func(f *Argument, inI Fact) {
												outsideFibre := f.Have(
													"the original placement lies in Y",
													"p(i) ≠ s",
													BySets(outY, inI, pInY))
												f.Show(
													"the restriction is zero",
													By(outsideFibre))
											})
										e.Otherwise(
											"an inactive index has zero original label",
											func(f *Argument, outI Fact) {
												f.Show(
													"the restricted word is zero there",
													By(Normalized, outI, inactive.At(i)))
											})
									}))
								d.Show(
									"the pack of the zero word is zero",
									By(outY, zeroFibre, index_placement.LabelPackZero))
							})
					}))
				padded := b.Have(
					"an admissible selected word is zero off the image",
					"∀x:B. x ∉ image(u, Y) ⇒ z(x) = λk:num. 0",
					Derive(func(c *Argument) {
						x := c.FixAs[B]("x")
						out := c.Assume()
						c.Show(
							"read the inactive coordinate of the selected word",
							By(
								word,
								out,
								indexed_functions.IndexedFunctionsInactive.At(
									Yimage,
									c.TermAs[Fun2[B, Nat, Nat]]("λx:B. λk:num. 0"),
									c.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("W.labels"),
									x,
									z)))
					}))
				wCoeff := b.Have(
					"the padded coefficient is read at the pulled back word",
					"W.coeff(z) = U.coeff(«source word»(z))",
					wDef.Rw(),
					By(padded, relabelledCoefficient.At(r, Y, u, U, z)))
				b.Show(
					"both coefficients equal the coefficient of the unpacked word",
					By(wCoeff, packsBack, tWord, zPack, pChoices.At(t), packedCoefficient.At(t)))
			}))
		a.Show(
			"the two grouped tensors agree on their common format",
			By(onImageW, onV, labels, coefficients, tensorEqOnChoices.At(r, Yimage, W, V)))
	}),
})}

// ---------------------------------------------------------------------------
// The spectrum pulled back along the relabelling
// ---------------------------------------------------------------------------

// relabelledSpectrum — relabelling along a map injective on Y keeps a tensor on a part S of Y on the
// image of S, nonzero exactly when it was, and pulls a spectral point on the image of S back to a
// spectral point on S: relabelling keeps the unit, a diagonal, and commutes with products, direct
// sums and one-site maps, so with the restrictions those maps build.
var relabelledSpectrum = relabelledSpectrumThm{family.Add(registry.ProofEntry{
	Name: "relabelledSpectrum",
	Key:  "prop_7cd0db616c9d6596",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀Y S:set(C). ∀u:(C → B).",
		Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)"},
		Conclusion: "(∀T:site_tensor(A, C). " +
			"    site_tensor_on(R, S, T) ⇒ " +
			"    site_tensor_on(R, image(u, S), «relabel tensor»(T)) ∧ " +
			"    (site_nonzero(R, «relabel tensor»(T)) ⇔ site_nonzero(R, T))) ∧ " +
			"(∀F:(site_tensor(A, B) → real). " +
			"    asymptotic_spectrum(R, image(u, S), F) ⇒ " +
			"    asymptotic_spectrum(R, S, λT:site_tensor(A, C). F(«relabel tensor»(T))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		alignLabels := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀S:set(C). ∀u:(C → B). ∀P Q:site_tensor(A, B).",
			Hypotheses: []string{"site_tensor_on(R, image(u, S), P)", "site_tensor_on(R, image(u, S), Q)",
				"∀c:C. c ∈ S ⇒ P.labels(u(c)) = Q.labels(u(c))"},
			Conclusion: "P.labels = Q.labels",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			S *Expr[Set[C]],
			u *Arrow[C, B],
			P, Q *Expr[SiteTensor[A, B]],
			onP, onQ, agree Fact,
		) {
			J := a.TermAs[Set[B]]("image(u, S)")
			a.Do(Funext())
			x := a.FixAs[B]("x")
			a.Cases(a.TermAs[Bool]("x ∈ image(u, S)"))
			a.When(
				"at an active site use a preimage in S",
				func(b *Argument, active Fact) {
					c, preimage := b.ObtainAs[C](
						"choose the source site",
						"∃c:C. c ∈ S ∧ u(c) = x",
						BySets(active))
					b.Show(
						"the active preimage supplies equal labels",
						By(Normalized, preimage, agree.At(c)))
				})
			a.Otherwise(
				"at an inactive site both tensors have the unit label",
				func(b *Argument, outside Fact) {
					b.Show(
						"the labels agree by padding",
						By(
							Normalized,
							onP,
							onQ,
							outside,
							site_tensor.OnOutside.At(R, J, P, x),
							site_tensor.OnOutside.At(R, J, Q, x)))
				})
		})
		projectCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀Y:set(C). " +
				"∀u:(C → B). " +
				"∀T:site_tensor(A, C). " +
				"∀z:(B → num → num). " +
				"∀f:(num → num).",
			Hypotheses: []string{"∀b:B. b ∉ image(u, Y) ⇒ z(b) = λk:num. 0"},
			Conclusion: "«relabel tensor»(T).coeff(λb:B. λk:num. z(b, f(k))) = " +
				"T.coeff(λc:C. λk:num. «source word»(z, c, f(k)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			Y *Expr[Set[C]],
			u *Arrow[C, B],
			T *Expr[SiteTensor[A, C]],
			z *Arrow2[B, Nat, Nat],
			f *Arrow[Nat, Nat],
			padding Fact,
		) {
			projected := a.TermAs[Fun2[B, Nat, Nat]]("λb:B. λk:num. z(b, f(k))")
			padded := a.Have(
				"selecting entries of a zero label retains zero padding",
				"∀b:B. b ∉ image(u, Y) ⇒ (λk:num. z(b, f(k))) = (λk:num. 0)",
				Derive(func(b *Argument) {
					x := b.FixAs[B]("b")
					outside := b.Assume()
					b.Show(
						"read the padding entries",
						By(Normalized, outside, padding.At(x)))
				}))
			commutes := a.Have(
				"selection of entries commutes with pulling back the word",
				"«source word»(λb:B. λk:num. z(b, f(k))) = (λc:C. λk:num. «source word»(z, c, f(k)))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[C]("c")
					b.FixAs[Nat]("k")
					b.Cases(b.TermAs[Bool]("c ∈ Y"))
					b.When(
						"inside Y both words read the image coordinate",
						func(c *Argument, inY Fact) {
							c.Show(
								"the entries coincide",
								By(inY))
						})
					b.Otherwise(
						"outside Y both words are padded",
						func(c *Argument, outY Fact) {
							c.Show(
								"the entries are zero",
								By(outY))
						})
				}))
			a.Show(
				"read the projected coefficient at the original projected word",
				commutes.RwRev(),
				By(padded, relabelledCoefficient.At(R, Y, u, T, projected)))
		})
		product := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀Y S:set(C). ∀u:(C → B). ∀T U:site_tensor(A, C).",
			Hypotheses: []string{
				"S ⊆ Y",
				"injective_on(Y, u)",
				"site_tensor_on(R, S, T)",
				"site_tensor_on(R, S, U)",
			},
			Conclusion: "«relabel tensor»(site_product(R, T, U)) = " +
				"site_product(R, «relabel tensor»(T), «relabel tensor»(U))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			T, U *Expr[SiteTensor[A, C]],
			subset, injective, onT, onU Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(u, S)")
			X := a.TermAs[SiteTensor[A, C]]("site_product(R, T, U)")
			PT, ptDef := a.LetAs[SiteTensor[A, B]]("PT", "«relabel tensor»(T)")
			PU, puDef := a.LetAs[SiteTensor[A, B]]("PU", "«relabel tensor»(U)")
			P, pDef := a.LetAs[SiteTensor[A, B]]("P", "«relabel tensor»(site_product(R, T, U))")
			Q, qDef := a.LetAs[SiteTensor[A, B]]("Q", "site_product(R, PT, PU)")
			onX := a.Have(
				"the source product is on S",
				"site_tensor_on(R, S, site_product(R, T, U))",
				By(R, onT, onU, site_tensor.ProductOn.At(r, S, T, U)))
			onBoth := a.Have(
				"both ways of making the selected product have the same support",
				"site_tensor_on(R, image(u, S), P) ∧ site_tensor_on(R, image(u, S), Q)",
				pDef.Rw(),
				qDef.Rw(),
				By(
					R,
					subset,
					injective,
					onT,
					onU,
					onX,
					ptDef,
					puDef,
					relabelledTensorData.At(r, Y, S, u, T),
					relabelledTensorData.At(r, Y, S, u, U),
					relabelledTensorData.At(r, Y, S, u, X),
					site_tensor.ProductOn.At(r, J, PT, PU)))
			selectedLabels := a.Have(
				"at every active image site both alphabets are products of the source alphabets",
				"∀c:C. c ∈ S ⇒ P.labels(u(c)) = Q.labels(u(c))",
				Derive(func(b *Argument) {
					c := b.FixAs[C]("c")
					inS := b.Assume()
					inY := b.Have(
						"an active site belongs to Y",
						"c ∈ Y",
						BySets(subset, inS))
					alphabets := b.Have(
						"the three selected alphabets read as the source alphabets",
						"P.labels(u(c)) = site_product(R, T, U).labels(c) ∧ "+
							"PT.labels(u(c)) = T.labels(c) ∧ "+
							"PU.labels(u(c)) = U.labels(c)",
						pDef.Rw(),
						ptDef.Rw(),
						puDef.Rw(),
						By(
							injective,
							inY,
							relabelledLabels.At(r, Y, u, X, c),
							relabelledLabels.At(r, Y, u, T, c),
							relabelledLabels.At(r, Y, u, U, c)))
					b.Show(
						"both products pair the same label sets",
						qDef.Rw(),
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
						By(alphabets, site_tensor.SiteProductDef.At(r, T, U), site_tensor.SiteLabelsDef))
				}))
			labels := a.Have(
				"the selected product formats agree",
				"P.labels = Q.labels",
				By(onBoth, selectedLabels, At(alignLabels, r, S, u, P, Q)))
			coeff := a.Have(
				"the chosen-word coefficients agree",
				Statement{
					Binders: "∀z:(B → num → num).",
					Hypotheses: []string{
						"z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, P.labels)",
					},
					Conclusion: "P.coeff(z) = Q.coeff(z)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					word := b.Assume()
					y := b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)")
					wordOnLift := b.Have(
						"the selected word is admissible on the relabelled construction",
						"z ∈ "+
							"indexed_functions(image(u, S), λb:B. λk:num. 0, «relabel tensor»(site_product(R, T, U)).labels)",
						pDef.RwRev(),
						By(word))
					parts := b.Have(
						"the admissible product word is padded and pulls back to the original product word",
						"(∀x:B. x ∉ image(u, Y) ⇒ z(x) = λk:num. 0) ∧ "+
							"«source word»(z) ∈ indexed_functions(S, λc:C. λk:num. 0, site_product(R, T, U).labels) ∧ "+
							"P.coeff(z) = site_product(R, T, U).coeff(«source word»(z))",
						pDef.Rw(),
						By(
							subset,
							injective,
							onX,
							wordOnLift,
							relabelledTensorData.At(r, Y, S, u, X),
							relabelledCoefficient.At(r, Y, u, X, z)))
					left := b.Have(
						"the even coefficient is the original tensor's coefficient",
						"PT.coeff(λb:B. λk:num. z(b, 2 * k)) = T.coeff(λc:C. λk:num. «source word»(z, c, 2 * k))",
						ptDef.Rw(),
						By(parts, At(projectCoefficient, r, Y, u, T, z, b.TermAs[Fun[Nat, Nat]]("λk:num. 2 * k"))))
					right := b.Have(
						"the odd coefficient is the original tensor's coefficient",
						"PU.coeff(λb:B. λk:num. z(b, 2 * k + 1)) = U.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1))",
						puDef.Rw(),
						By(parts, At(projectCoefficient, r, Y, u, U, z, b.TermAs[Fun[Nat, Nat]]("λk:num. 2 * k + 1"))))
					onFactors := b.Have(
						"both relabelled factors are on the selected sites",
						"site_tensor_on(R, image(u, S), PT) ∧ site_tensor_on(R, image(u, S), PU)",
						ptDef.Rw(),
						puDef.Rw(),
						By(
							subset,
							injective,
							onT,
							onU,
							relabelledTensorData.At(r, Y, S, u, T),
							relabelledTensorData.At(r, Y, S, u, U)))
					selectedWord := b.Have(
						"the selected word belongs to the selected product format",
						"z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, site_product(R, PT, PU).labels)",
						qDef.RwRev(),
						labels.RwRev(),
						By(word))
					originalValue := b.Have(
						"the original product multiplies the two original coefficient values",
						"P.coeff(z) = "+
							"T.coeff(λc:C. λk:num. «source word»(z, c, 2 * k)) * "+
							"U.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1))",
						By(
							parts,
							onX,
							site_tensor.WordsOfFormat.At(r, S, X),
							tensor_spectrum_geometry.ProductWordComponents.At(r, T, U, y)))
					selectedValue := b.Have(
						"the selected product multiplies the two selected coefficient values",
						"Q.coeff(z) = PT.coeff(λb:B. λk:num. z(b, 2 * k)) * PU.coeff(λb:B. λk:num. z(b, 2 * k + 1))",
						qDef.Rw(),
						By(
							R,
							onFactors,
							selectedWord,
							site_tensor.ProductOn.At(r, J, PT, PU),
							site_tensor.WordsOfFormat.At(r, J, b.TermAs[SiteTensor[A, B]]("site_product(R, PT, PU)")),
							tensor_spectrum_geometry.ProductWordComponents.At(r, PT, PU, z)))
					b.Show(
						"multiply the equal coefficients",
						By(left, right, originalValue, selectedValue))
				}))
			a.Show(
				"the product equals the relabelled product on every choice of labels",
				By(onBoth, labels, coeff, pDef, qDef, ptDef, puDef, tensorEqOnChoices.At(r, J, P, Q)))
		})

		tags := ctx.Lemma(Statement{
			Binders:    "∀Y S:set(C). ∀u:(C → B). ∀z:(B → num → num). ∀n:num.",
			Hypotheses: []string{"S ⊆ Y"},
			Conclusion: "(∀b:B. b ∈ image(u, S) ⇒ (λk:num. z(b, 2 * k)) = number_label(n)) ⇔ " +
				"(∀c:C. c ∈ S ⇒ (λk:num. «source word»(z, c, 2 * k)) = number_label(n))",
		}, func(
			a *Argument,
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			z *Arrow2[B, Nat, Nat],
			n *Expr[Nat],
			inside Fact,
		) {
			a.Iff()
			a.Forward(
				"uniform selected tags give uniform original tags",
				func(b *Argument, selected Fact) {
					b.FixAs[C]("c")
					inS := b.Assume()
					corresponds := b.Have(
						"the site belongs to Y and its image belongs to the selected sites",
						"c ∈ Y ∧ u(c) ∈ image(u, S)",
						BySets(inside, inS))
					b.Show(
						"read the selected tag",
						By(Normalized, corresponds, selected.At(b.TermAs[B]("u(c)"))))
				})
			a.Backward(
				"uniform original tags give uniform selected tags",
				func(b *Argument, original Fact) {
					b.FixAs[B]("x")
					inImage := b.Assume()
					c, preimage := b.ObtainAs[C](
						"take a preimage active site",
						"∃c:C. c ∈ S ∧ u(c) = x",
						BySets(inImage))
					inY := b.Have(
						"the original site lies in Y",
						"c ∈ Y",
						BySets(inside, preimage))
					b.Show(
						"read the original tag at the preimage",
						By(Normalized, preimage, inY, original.At(c)))
				})
		})
		directSum := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀Y S:set(C). ∀u:(C → B). ∀T U:site_tensor(A, C).",
			Hypotheses: []string{
				"S ⊆ Y",
				"injective_on(Y, u)",
				"site_tensor_on(R, S, T)",
				"site_tensor_on(R, S, U)",
			},
			Conclusion: "«relabel tensor»(site_direct_sum(R, S, T, U)) = " +
				"site_direct_sum(R, image(u, S), «relabel tensor»(T), «relabel tensor»(U))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			T, U *Expr[SiteTensor[A, C]],
			subset, injective, onT, onU Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(u, S)")
			X := a.TermAs[SiteTensor[A, C]]("site_direct_sum(R, S, T, U)")
			PT, ptDef := a.LetAs[SiteTensor[A, B]]("PT", "«relabel tensor»(T)")
			PU, puDef := a.LetAs[SiteTensor[A, B]]("PU", "«relabel tensor»(U)")
			P, pDef := a.LetAs[SiteTensor[A, B]]("P", "«relabel tensor»(site_direct_sum(R, S, T, U))")
			Q, qDef := a.LetAs[SiteTensor[A, B]]("Q", "site_direct_sum(R, image(u, S), PT, PU)")
			onX := a.Have(
				"the source direct sum is on S",
				"site_tensor_on(R, S, site_direct_sum(R, S, T, U))",
				By(R, onT, onU, site_tensor.DirectSumOn.At(r, S, T, U)))
			onBoth := a.Have(
				"both selected sums are on the image of S",
				"site_tensor_on(R, image(u, S), P) ∧ site_tensor_on(R, image(u, S), Q)",
				pDef.Rw(),
				qDef.Rw(),
				By(
					R,
					subset,
					injective,
					onT,
					onU,
					onX,
					ptDef,
					puDef,
					relabelledTensorData.At(r, Y, S, u, T),
					relabelledTensorData.At(r, Y, S, u, U),
					relabelledTensorData.At(r, Y, S, u, X),
					site_tensor.DirectSumOn.At(r, J, PT, PU)))
			atSites := a.Have(
				"the tagged alphabets agree at each active site",
				"∀c:C. c ∈ S ⇒ P.labels(u(c)) = Q.labels(u(c))",
				Derive(func(b *Argument) {
					c := b.FixAs[C]("c")
					inS := b.Assume()
					coords := b.Have(
						"an active site lies in Y and its image is active",
						"c ∈ Y ∧ u(c) ∈ image(u, S)",
						BySets(subset, inS))
					labelSets := b.Have(
						"all source and selected alphabets correspond",
						"P.labels(u(c)) = site_direct_sum(R, S, T, U).labels(c) ∧ "+
							"PT.labels(u(c)) = T.labels(c) ∧ "+
							"PU.labels(u(c)) = U.labels(c)",
						pDef.Rw(),
						ptDef.Rw(),
						puDef.Rw(),
						By(
							injective,
							coords,
							relabelledLabels.At(r, Y, u, X, c),
							relabelledLabels.At(r, Y, u, T, c),
							relabelledLabels.At(r, Y, u, U, c)))
					b.Show(
						"the two constructions tag the same alphabets",
						qDef.Rw(),
						Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
						By(inS, coords, labelSets, site_tensor.SiteDirectSumDef.At(r, S, T, U), site_tensor.SiteLabelsDef))
				}))
			labels := a.Have(
				"the sum alphabets agree",
				"P.labels = Q.labels",
				By(onBoth, atSites, At(alignLabels, r, S, u, P, Q)))
			coeff := a.Have(
				"the sum coefficients agree on their chosen words",
				Statement{
					Binders: "∀z:(B → num → num).",
					Hypotheses: []string{
						"z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, P.labels)",
					},
					Conclusion: "P.coeff(z) = Q.coeff(z)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					word := b.Assume()
					y := b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)")
					wordOnLift := b.Have(
						"the selected word is admissible on the relabelled construction",
						"z ∈ "+
							"indexed_functions(image(u, S), "+
							"    λb:B. λk:num. 0, "+
							"    «relabel tensor»(site_direct_sum(R, S, T, U)).labels)",
						pDef.RwRev(),
						By(word))
					parts := b.Have(
						"the selected word is padded and gives an admissible source word",
						"(∀x:B. x ∉ image(u, Y) ⇒ z(x) = λk:num. 0) ∧ "+
							"«source word»(z) ∈ indexed_functions(S, λc:C. λk:num. 0, site_direct_sum(R, S, T, U).labels) ∧ "+
							"P.coeff(z) = site_direct_sum(R, S, T, U).coeff(«source word»(z))",
						pDef.Rw(),
						By(
							subset,
							injective,
							onX,
							wordOnLift,
							relabelledTensorData.At(r, Y, S, u, X),
							relabelledCoefficient.At(r, Y, u, X, z)))
					odd := b.TermAs[Fun[Nat, Nat]]("λk:num. 2 * k + 1")
					payloadCoeffs := b.Have(
						"both payload coefficients can be read on the source tensors",
						"PT.coeff(λb:B. λk:num. z(b, 2 * k + 1)) = "+
							"T.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1)) ∧ "+
							"PU.coeff(λb:B. λk:num. z(b, 2 * k + 1)) = U.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1))",
						ptDef.Rw(),
						puDef.Rw(),
						By(parts, At(projectCoefficient, r, Y, u, T, z, odd), At(projectCoefficient, r, Y, u, U, z, odd)))
					selectedWord := b.Have(
						"the selected word belongs to the selected direct-sum format",
						"z ∈ "+
							"indexed_functions(image(u, S), λb:B. λk:num. 0, site_direct_sum(R, image(u, S), PT, PU).labels)",
						qDef.RwRev(),
						labels.RwRev(),
						By(word))
					originalValue := b.Have(
						"read both source tag tests and the original payload coefficients",
						"P.coeff(z) = "+
							"COND(∀c:C. c ∈ S ⇒ (λk:num. «source word»(z, c, 2 * k)) = number_label(0), "+
							"    T.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1)), "+
							"    COND(∀c:C. c ∈ S ⇒ (λk:num. «source word»(z, c, 2 * k)) = number_label(1), "+
							"        U.coeff(λc:C. λk:num. «source word»(z, c, 2 * k + 1)), "+
							"        R.zero))",
						By(parts, tensor_spectrum_geometry.DirectSumCoefficientByTags.At(r, S, T, U, y)))
					selectedValue := b.Have(
						"read both selected tag tests and the selected payload coefficients",
						"Q.coeff(z) = "+
							"COND(∀b:B. b ∈ image(u, S) ⇒ (λk:num. z(b, 2 * k)) = number_label(0), "+
							"    PT.coeff(λb:B. λk:num. z(b, 2 * k + 1)), "+
							"    COND(∀b:B. b ∈ image(u, S) ⇒ (λk:num. z(b, 2 * k)) = number_label(1), "+
							"        PU.coeff(λb:B. λk:num. z(b, 2 * k + 1)), "+
							"        R.zero))",
						qDef.Rw(),
						By(selectedWord, tensor_spectrum_geometry.DirectSumCoefficientByTags.At(r, J, PT, PU, z)))
					tagZero := b.Have(
						"tag zero occurs uniformly in the selected word exactly when it does in the source word",
						"(∀b:B. b ∈ image(u, S) ⇒ (λk:num. z(b, 2 * k)) = number_label(0)) ⇔ "+
							"(∀c:C. c ∈ S ⇒ (λk:num. «source word»(z, c, 2 * k)) = number_label(0))",
						By(subset, At(tags, Y, S, u, z, b.TermAs[Nat]("0"))))
					tagOne := b.Have(
						"tag one occurs uniformly in the selected word exactly when it does in the source word",
						"(∀b:B. b ∈ image(u, S) ⇒ (λk:num. z(b, 2 * k)) = number_label(1)) ⇔ "+
							"(∀c:C. c ∈ S ⇒ (λk:num. «source word»(z, c, 2 * k)) = number_label(1))",
						By(subset, At(tags, Y, S, u, z, b.TermAs[Nat]("1"))))
					payload := b.Conjuncts(
						payloadCoeffs,
						"the left payload coefficients agree",
						"the right payload coefficients agree")
					leftPayload, rightPayload := payload[0], payload[1]
					b.Show(
						"both sums use the same tag tests and payload coefficients",
						originalValue.Rw(),
						selectedValue.Rw(),
						tagZero.Rw(),
						tagOne.Rw(),
						leftPayload.Rw(),
						rightPayload.Rw(),
						Basic())
				}))
			a.Show(
				"the direct sums are equal on their common formats",
				By(onBoth, labels, coeff, pDef, qDef, ptDef, puDef, tensorEqOnChoices.At(r, J, P, Q)))
		})

		localMap := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀Y S:set(C). " +
				"∀u:(C → B). " +
				"∀s:C. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀T:site_tensor(A, C).",
			Hypotheses: []string{
				"S ⊆ Y",
				"injective_on(Y, u)",
				"s ∈ S",
				"finite(L)",
				"∀v w:(num → num). M(v, w) ∈ R.carrier",
				"site_tensor_on(R, S, T)",
			},
			Conclusion: "«relabel tensor»(site_map(R, s, L, M, T)) = " +
				"site_map(R, u(s), L, M, «relabel tensor»(T))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			s *Expr[C],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			T *Expr[SiteTensor[A, C]],
			subset, injective, sIn, finiteL, entries, onT Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(u, S)")
			us := a.TermAs[B]("u(s)")
			X := a.TermAs[SiteTensor[A, C]]("site_map(R, s, L, M, T)")
			PT, ptDef := a.LetAs[SiteTensor[A, B]]("PT", "«relabel tensor»(T)")
			P, pDef := a.LetAs[SiteTensor[A, B]]("P", "«relabel tensor»(site_map(R, s, L, M, T))")
			Q, qDef := a.LetAs[SiteTensor[A, B]]("Q", "site_map(R, u(s), L, M, PT)")
			active := a.Have(
				"the mapped site and its image are inside the chosen carriers",
				"s ∈ Y ∧ u(s) ∈ image(u, S) ∧ u(s) ∈ image(u, Y)",
				BySets(subset, sIn))
			onX := a.Have(
				"the original mapped tensor is on S",
				"site_tensor_on(R, S, site_map(R, s, L, M, T))",
				By(R, onT, sIn, finiteL, entries, site_tensor.MapOn.At(r, S, s, L, M, T)))
			onPT := a.Have(
				"the relabelled operand is on the selected sites",
				"site_tensor_on(R, image(u, S), PT)",
				ptDef.Rw(),
				By(subset, injective, onT, relabelledTensorData.At(r, Y, S, u, T)))
			onBoth := a.Have(
				"both selected mapped tensors are on the image of S",
				"site_tensor_on(R, image(u, S), P) ∧ site_tensor_on(R, image(u, S), Q)",
				pDef.Rw(),
				qDef.Rw(),
				By(
					R,
					subset,
					injective,
					finiteL,
					entries,
					active,
					onX,
					onPT,
					relabelledTensorData.At(r, Y, S, u, X),
					site_tensor.MapOn.At(r, J, us, L, M, PT)))
			updatedLabels := a.Have(
				"the mapping changes the same alphabet at corresponding sites",
				"∀c:C. c ∈ S ⇒ P.labels(u(c)) = Q.labels(u(c))",
				Derive(func(b *Argument) {
					c := b.FixAs[C]("c")
					inS := b.Assume()
					coords := b.Have(
						"active coordinates lie in Y and the updated coordinate is detected by injectivity",
						"c ∈ Y ∧ (u(c) = u(s) ⇔ c = s)",
						BySets(subset, injective, inS, active, functions.InjectiveOnDef.At(Y, u)))
					sourceLabels := b.Have(
						"the selected alphabets read as the source alphabets",
						"P.labels(u(c)) = site_map(R, s, L, M, T).labels(c) ∧ PT.labels(u(c)) = T.labels(c)",
						pDef.Rw(),
						ptDef.Rw(),
						By(injective, coords, relabelledLabels.At(r, Y, u, X, c), relabelledLabels.At(r, Y, u, T, c)))
					b.Show(
						"both constructions replace the alphabet only where the map acts",
						qDef.Rw(),
						Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
						By(
							Normalized,
							coords,
							sourceLabels,
							site_tensor.SiteMapDef.At(r, s, L, M, T),
							site_tensor.SiteLabelsDef))
				}))
			labels := a.Have(
				"the selected mapped alphabets agree",
				"P.labels = Q.labels",
				By(onBoth, updatedLabels, At(alignLabels, r, S, u, P, Q)))
			coeff := a.Have(
				"the two mapped tensors have the same chosen-word coefficients",
				Statement{
					Binders: "∀z:(B → num → num).",
					Hypotheses: []string{
						"z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, P.labels)",
					},
					Conclusion: "P.coeff(z) = Q.coeff(z)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					word := b.Assume()
					y, yDef := b.LetAs[Fun2[C, Nat, Nat]]("y", "«source word»(z)")
					wordOnLift := b.Have(
						"the selected word is admissible on the relabelled construction",
						"z ∈ "+
							"indexed_functions(image(u, S), λb:B. λk:num. 0, «relabel tensor»(site_map(R, s, L, M, T)).labels)",
						pDef.RwRev(),
						By(word))
					parts := b.Have(
						"the admissible selected word is padded and pulls back to the mapped source word",
						"(∀x:B. x ∉ image(u, Y) ⇒ z(x) = λk:num. 0) ∧ "+
							"y ∈ indexed_functions(S, λc:C. λk:num. 0, site_map(R, s, L, M, T).labels) ∧ "+
							"P.coeff(z) = site_map(R, s, L, M, T).coeff(y)",
						pDef.Rw(),
						yDef.Rw(),
						By(
							subset,
							injective,
							onX,
							wordOnLift,
							relabelledTensorData.At(r, Y, S, u, X),
							relabelledCoefficient.At(r, Y, u, X, z)))
					atMap := b.Have(
						"both word labels at the mapped site agree",
						"y(s) = z(u(s))",
						yDef.Rw(),
						By(active))
					alphabet := b.Have(
						"the sum over old labels uses the original alphabet",
						"PT.labels(u(s)) = T.labels(s)",
						ptDef.Rw(),
						By(injective, active, relabelledLabels.At(r, Y, u, T, s)))
					integrands := b.Have(
						"each term of the two coefficient sums agrees",
						"(λv:(num → num). M(y(s), v) * T.coeff(λc:C. COND(c = s, v, y(c)))) = "+
							"(λv:(num → num). M(z(u(s)), v) * PT.coeff(λb:B. COND(b = u(s), v, z(b))))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("v")
							padded := c.Have(
								"substituting at the selected site preserves the padding",
								"∀x:B. x ∉ image(u, Y) ⇒ COND(x = u(s), v, z(x)) = (λk:num. 0)",
								Derive(func(d *Argument) {
									d.FixAs[B]("x")
									out := d.Assume()
									d.Show(
										"only the selected site was changed",
										By(active, out, parts))
								}))
							commutes := c.Have(
								"substitution in the selected word pulls back to substitution at the original site",
								"«source word»(λb:B. COND(b = u(s), v, z(b))) = (λc:C. COND(c = s, v, y(c)))",
								Funext(),
								Derive(func(d *Argument) {
									d.FixAs[C]("t")
									d.FixAs[Nat]("k")
									d.Cases(d.TermAs[Bool]("t ∈ Y"))
									d.When(
										"inside Y injectivity detects the updated site",
										func(e *Argument, inY Fact) {
											match := e.Have(
												"both equality tests specify the same site",
												"u(t) = u(s) ⇔ t = s",
												By(injective, active, inY, functions.InjectiveOnDef.At(Y, u)))
											e.Show(
												"the same coordinate is replaced",
												By(Normalized, inY, match, yDef))
										})
									d.Otherwise(
										"outside Y the word remains padded",
										func(e *Argument, outY Fact) {
											e.Show(
												"the original updated site belongs to Y",
												By(outY, active, yDef))
										})
								}))
							value := c.Have(
								"the selected coefficient of the substituted word is the original one",
								"PT.coeff(λb:B. COND(b = u(s), v, z(b))) = T.coeff(λc:C. COND(c = s, v, y(c)))",
								ptDef.Rw(),
								commutes.RwRev(),
								By(
									padded,
									relabelledCoefficient.At(r, Y, u, T, c.TermAs[Fun2[B, Nat, Nat]]("λb:B. COND(b = u(s), v, z(b))"))))
							c.Show(
								"equal entries multiply equal coefficients",
								atMap.Rw(),
								value.Rw(),
								Basic())
						}))
					selectedWord := b.Have(
						"the selected word belongs to the selected mapped format",
						"z ∈ indexed_functions(image(u, S), λb:B. λk:num. 0, site_map(R, u(s), L, M, PT).labels)",
						qDef.RwRev(),
						labels.RwRev(),
						By(word))
					sourceSum := b.Have(
						"the selected coefficient of the relabelled map is the sum in original coordinates",
						"P.coeff(z) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    T.labels(s), "+
							"    λv:(num → num). M(y(s), v) * T.coeff(λc:C. COND(c = s, v, y(c))))",
						By(onT, sIn, parts, tensor_spectrum_geometry.SiteMapCoefficient.At(r, S, T, s, L, M, y)))
					selectedSum := b.Have(
						"the selected map's coefficient is the sum in selected coordinates",
						"Q.coeff(z) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    PT.labels(u(s)), "+
							"    λv:(num → num). M(z(u(s)), v) * PT.coeff(λb:B. COND(b = u(s), v, z(b))))",
						qDef.Rw(),
						By(
							active,
							selectedWord,
							onPT,
							tensor_spectrum_geometry.SiteMapCoefficient.At(r, J, PT, us, L, M, z)))
					b.Show(
						"both sums have the same alphabet and summands",
						sourceSum.Rw(),
						selectedSum.Rw(),
						alphabet.Rw(),
						integrands.Rw(),
						Basic())
				}))
			a.Show(
				"the local map commutes with relabelling",
				By(onBoth, labels, coeff, pDef, qDef, ptDef, tensorEqOnChoices.At(r, J, P, Q)))
		})

		restriction := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀Y S:set(C). ∀u:(C → B). ∀T U:site_tensor(A, C).",
			Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)", "site_restriction(R, S, T, U)"},
			Conclusion: "site_restriction(R, image(u, S), «relabel tensor»(T), «relabel tensor»(U))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			T, U *Expr[SiteTensor[A, C]],
			subset, injective, restricts Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(u, S)")
			_, pDef := a.LetAs[Fun[SiteTensor[A, C], SiteTensor[A, B]]]("P", "«relabel tensor»")
			step, stepDef := a.LetAs[Fun2[SiteTensor[A, C], SiteTensor[A, C], Bool]]("step",
				"λX Z:site_tensor(A, C). ∃s:C. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
					"    s ∈ S ∧ finite(L) ∧ (∀v w:(num → num). M(v, w) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Z)")
			rel, relDef := a.LetAs[Fun2[SiteTensor[A, C], SiteTensor[A, C], Bool]]("rel",
				"λX Z:site_tensor(A, C). "+
					"    site_tensor_on(R, S, Z) ⇒ "+
					"    site_tensor_on(R, S, X) ∧ site_restriction(R, image(u, S), P(X), P(Z))")
			transportOn := a.Have(
				"relabelling preserves being on the site set",
				"∀Z:site_tensor(A, C). site_tensor_on(R, S, Z) ⇒ site_tensor_on(R, image(u, S), P(Z))",
				Derive(func(b *Argument) {
					Z := b.FixAs[SiteTensor[A, C]]("Z")
					onZ := b.Assume()
					b.Show(
						"apply the relabelled format theorem",
						pDef.Rw(),
						By(subset, injective, onZ, relabelledTensorData.At(r, Y, S, u, Z)))
				}))
			single := a.Have(
				"the relation holds for one local map",
				"∀X Z:site_tensor(A, C). step(X, Z) ⇒ rel(X, Z)",
				Derive(func(b *Argument) {
					b.FixAs[SiteTensor[A, C]]("X")
					Z := b.FixAs[SiteTensor[A, C]]("Z")
					one := b.Assume()
					b.Do(relDef.Rw())
					onZ := b.Assume()
					data := b.Have(
						"a local step applies a matrix at one site",
						"∃s:C. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
							"    s ∈ S ∧ finite(L) ∧ (∀v w:(num → num). M(v, w) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Z)",
						By(Normalized, one, stepDef))
					s, L, M, withMap := b.Unpack3As[C, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
						data, "s", "L", "M")
					us := b.TermAs[B]("u(s)")
					imageSite := b.Have(
						"the mapped site remains active",
						"u(s) ∈ image(u, S)",
						BySets(withMap))
					actualMap := b.Have(
						"the tensor X is the mapped tensor",
						"X = site_map(R, s, L, M, Z)",
						By(withMap))
					commutes := b.Have(
						"relabelling commutes with the local map",
						"P(X) = site_map(R, u(s), L, M, P(Z))",
						actualMap.Rw(),
						pDef.Rw(),
						By(R, subset, injective, onZ, withMap, At(localMap, r, Y, S, u, s, L, M, Z)))
					PZ := b.TermAs[SiteTensor[A, B]]("P(Z)")
					b.Show(
						"this is a restriction at the corresponding selected site",
						By(
							R,
							onZ,
							imageSite,
							withMap,
							commutes,
							transportOn.At(Z),
							site_tensor.MapOn.At(r, S, s, L, M, Z),
							site_tensor.RestrictionRefl.At(r, J, PZ),
							site_tensor.RestrictionMap.At(r, J, us, L, M, PZ, PZ)))
				}))
			compose := a.Have(
				"two consecutive relations compose",
				"∀X W Z:site_tensor(A, C). rel(X, W) ∧ rel(W, Z) ⇒ rel(X, Z)",
				Derive(func(b *Argument) {
					b.FixAs[SiteTensor[A, C]]("X")
					b.FixAs[SiteTensor[A, C]]("W")
					b.FixAs[SiteTensor[A, C]]("Z")
					chain := b.Assume()
					b.Do(relDef.Rw())
					onZ := b.Assume()
					b.Show(
						"the first restriction has a valid format and the selected restrictions compose",
						By(
							relDef,
							chain,
							onZ,
							site_tensor.RestrictionTrans.At(
								r,
								J,
								b.TermAs[SiteTensor[A, B]]("P(X)"),
								b.TermAs[SiteTensor[A, B]]("P(W)"),
								b.TermAs[SiteTensor[A, B]]("P(Z)"))))
				}))
			original := a.Have(
				"the original restriction is a chain of local maps",
				"site_tensor_on(R, S, U) ∧ reflexive_transitive_closure(step, T, U)",
				stepDef.Rw(),
				By(restricts, site_tensor.SiteRestrictionDef.At(r, S, T, U)))
			relAtEnds := a.Have(
				"the chain induces the same relation between its endpoints",
				"rel(T, U)",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("T = U"))
					b.When(
						"a reflexive restriction preserves the relabelled tensor",
						func(c *Argument, same Fact) {
							c.Show(
								"use reflexivity at the relabelled format",
								relDef.Rw(),
								same.Rw(),
								By(
									original,
									transportOn.At(U),
									site_tensor.RestrictionRefl.At(r, J, c.TermAs[SiteTensor[A, B]]("P(U)"))))
						})
					b.Otherwise(
						"induct over the nonempty chain of local maps",
						func(c *Argument, different Fact) {
							c.Show(
								"the relation holds of each step and survives composition",
								By(
									original,
									different,
									single,
									compose,
									closure.ReflexiveTransitiveClosureDef.At(step, T, U),
									closure.TransitiveClosureInduct.At(step, rel, T, U)))
						})
				}))
			transferred := a.Simplified(relAtEnds, Fwd(relDef))
			a.Show(
				"read the restriction on the relabelled endpoints",
				By(original, transferred))
		})

		nonzero := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀Y S:set(C). ∀u:(C → B). ∀T:site_tensor(A, C).",
			Hypotheses: []string{"S ⊆ Y", "injective_on(Y, u)", "site_tensor_on(R, S, T)"},
			Conclusion: "site_nonzero(R, «relabel tensor»(T)) ⇔ site_nonzero(R, T)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			T *Expr[SiteTensor[A, C]],
			subset, injective, onS Fact,
		) {
			a.Do(Simp(Fwd(site_tensor.SiteNonzeroDef)))
			a.Iff()
			a.Forward(
				"a nonzero selected coefficient gives a nonzero original coefficient",
				func(b *Argument, nonzero Fact) {
					_, witness := b.UnpackAs[Fun2[B, Nat, Nat]](nonzero, "z")
					b.Take(b.TermAs[Fun2[C, Nat, Nat]]("«source word»(z)"))
					b.Show(
						"a nonzero selected coefficient reads the original coefficient",
						By(witness, site_tensor.SiteCoeffDef))
				})
			a.Backward(
				"extend a word with a nonzero coefficient by zero padding",
				func(b *Argument, nonzero Fact) {
					y, witness := b.UnpackAs[Fun2[C, Nat, Nat]](nonzero, "y")
					chosen := b.Have(
						"a nonzero coefficient occurs at a choice of original labels",
						"y ∈ indexed_functions(S, λc:C. λk:num. 0, T.labels)",
						By(onS, witness, site_tensor.OnOffChoiceZero.At(R, S, T, y)))
					originalPadding := b.Have(
						"outside Y the original word is already zero",
						"∀c:C. c ∉ Y ⇒ y(c) = λk:num. 0",
						Derive(func(c *Argument) {
							x := c.FixAs[C]("c")
							out := c.Assume()
							outS := c.Have(
								"a site outside Y is outside S",
								"c ∉ S",
								BySets(subset, out))
							c.Show(
								"the word's inactive coordinate is zero",
								By(
									chosen,
									outS,
									indexed_functions.IndexedFunctionsInactive.At(S, c.TermAs[Fun2[C, Nat, Nat]]("λc:C. λk:num. 0"),
										c.TermAs[Fun2[C, Fun[Nat, Nat], Bool]]("T.labels"), x, y)))
						}))
					z := b.TermAs[Fun2[B, Nat, Nat]]("«selected word»(y)")
					roundTrip := b.Have(
						"the selected word is padded and pulls back to the original word",
						"(∀x:B. x ∉ image(u, Y) ⇒ «selected word»(y, x) = λk:num. 0) ∧ "+
							"«source word»(«selected word»(y)) = y",
						By(injective, originalPadding, paddedSourceRoundTrip.At(Y, u, y)))
					wordFacts := b.Conjuncts(
						roundTrip,
						"the selected word is padded outside the image",
						"the pullback is the original word")
					selectedPadded, pullsBack := wordFacts[0], wordFacts[1]
					paddedValue := b.Have(
						"the padded word reads its pullback coefficient",
						"«relabel tensor»(T).coeff(«selected word»(y)) = T.coeff(«source word»(«selected word»(y)))",
						By(selectedPadded, relabelledCoefficient.At(R, Y, u, T, z)))
					coefficient := b.Have(
						"the padded word reads the original coefficient",
						"«relabel tensor»(T).coeff(«selected word»(y)) = T.coeff(y)",
						By(pullsBack, paddedValue))
					b.Take(z)
					b.Show(
						"the padded word retains the chosen nonzero coefficient",
						By(coefficient, witness))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			Y, S *Expr[Set[C]],
			u *Arrow[C, B],
			subset, injective Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(u, S)")
			oldUnit := a.Have(
				"the source unit is the one-label diagonal",
				"site_unit⟨A:A, B:C⟩(R) = site_diagonal(R, S, {λk:num. 0})",
				By(site_tensor.UnitDiagonal.At(r, S)))
			newUnit := a.Have(
				"the selected unit is the one-label diagonal",
				"site_unit⟨A:A, B:B⟩(R) = site_diagonal(R, image(u, S), {λk:num. 0})",
				By(site_tensor.UnitDiagonal.At(r, J)))
			one := a.Have(
				"the unit is preserved because it is the zero-label diagonal",
				"«relabel tensor»(site_unit⟨A:A, B:C⟩(R)) = site_unit⟨A:A, B:B⟩(R)",
				oldUnit.Rw(),
				newUnit.Rw(),
				By(
					subset,
					injective,
					relabelledDiagonal.At(r, Y, S, u, a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}"))))
			a.Show(
				"a spectral point reads back along the relabelling",
				SplitConj(
					Case(
						"relabelling preserves the site format and detects nonzero tensors",
						Derive(func(b *Argument) {
							T := b.FixAs[SiteTensor[A, C]]("T")
							onT := b.Assume()
							b.Show(
								"relabelling preserves format and nonzero",
								By(subset, injective, onT, relabelledTensorData.At(r, Y, S, u, T), At(nonzero, r, Y, S, u, T)))
						})),
					Case(
						"each spectral law is preserved",
						Derive(func(b *Argument) {
							F := b.FixAs[Fun[SiteTensor[A, B], Real]]("F")
							spectrum := b.Assume()
							b.Show(
								"nonnegativity, unit, restriction, multiplication and addition on the image",
								Simp(Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
								SplitConjAll(
									Case(
										"nonnegativity holds at every tensor on the source sites",
										Derive(func(c *Argument) {
											T := c.FixAs[SiteTensor[A, C]]("T")
											onT := c.Assume()
											relabelledT := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(T)")
											c.Show(
												"the selected tensor is on the image sites",
												By(
													subset,
													injective,
													onT,
													spectrum,
													relabelledTensorData.At(r, Y, S, u, T),
													asymptotic_spectrum.SpectralNonneg.At(r, J, F, relabelledT)))
										})),
									Case(
										"the unit keeps its spectral value",
										By(one, spectrum, asymptotic_spectrum.SpectralUnit.At(r, J, F))),
									Case(
										"restriction is transported along the selected sites",
										Derive(func(c *Argument) {
											T, U := c.FixAs[SiteTensor[A, C]]("T"), c.FixAs[SiteTensor[A, C]]("U")
											relabelledT := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(T)")
											relabelledU := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(U)")
											restricts := c.Assume()
											c.Show(
												"apply the selected spectrum to the transported restriction",
												By(
													R,
													subset,
													injective,
													spectrum,
													restricts,
													At(restriction, r, Y, S, u, T, U),
													asymptotic_spectrum.SpectralMonotone.At(r, J, F, relabelledT, relabelledU)))
										})),
									Case(
										"multiplication is preserved",
										Derive(func(c *Argument) {
											T, U := c.FixAs[SiteTensor[A, C]]("T"), c.FixAs[SiteTensor[A, C]]("U")
											relabelledT := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(T)")
											relabelledU := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(U)")
											formats := c.Assume()
											c.Show(
												"the relabelled product has the product value",
												By(
													R,
													subset,
													injective,
													spectrum,
													formats,
													relabelledTensorData.At(r, Y, S, u, T),
													relabelledTensorData.At(r, Y, S, u, U),
													At(product, r, Y, S, u, T, U),
													asymptotic_spectrum.SpectralProduct.At(r, J, F, relabelledT, relabelledU)))
										})),
									Case(
										"direct addition is preserved",
										Derive(func(c *Argument) {
											T, U := c.FixAs[SiteTensor[A, C]]("T"), c.FixAs[SiteTensor[A, C]]("U")
											relabelledT := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(T)")
											relabelledU := c.TermAs[SiteTensor[A, B]]("«relabel tensor»(U)")
											formats := c.Assume()
											c.Show(
												"the relabelled direct sum has the sum value",
												By(
													R,
													subset,
													injective,
													spectrum,
													formats,
													relabelledTensorData.At(r, Y, S, u, T),
													relabelledTensorData.At(r, Y, S, u, U),
													At(directSum, r, Y, S, u, T, U),
													asymptotic_spectrum.SpectralDirectSum.At(r, J, F, relabelledT, relabelledU)))
										}))))
						}))))
		})
	}),
})}
