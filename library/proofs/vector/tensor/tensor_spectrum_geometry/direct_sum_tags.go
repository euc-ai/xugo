package tensor_spectrum_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// A label of a direct sum pairs a summand tag, number_label(0) or number_label(1), with a label of
// that summand: its even places are the tag and its odd places the payload. The laws below read a
// label, and a word of labels, by its tags.

// SummandTagsDistinct — the tags of the two summands of a direct sum are different labels: at the
// first place the first reads 0 and the second 1.
var SummandTagsDistinct = summandTagsDistinctThm{family.Add(registry.ProofEntry{
	Name: "SummandTagsDistinct",
	Key:  "prop_a7d28aa02e85796d",
	Build: family.Theorem("number_label(0) ≠ number_label(1)", func(a *Argument) {
		zero := a.TermAs[Nat]("0")
		a.Show(
			"the two tags differ at the first place",
			ByArith(
				Normalized,
				site_tensor.NumberLabelDef.At(zero, zero),
				site_tensor.NumberLabelDef.At(a.TermAs[Nat]("1"), zero)))
	}),
})}

// DirectSumLabels — at an active site a label of a direct sum is the first tag paired with a label of
// the first summand or the second tag paired with a label of the second, and the label it pairs is its
// payload: the labels of the sum there are the two tagged images, and the odd places of a paired label
// are its second component.
var DirectSumLabels = directSumLabelsThm{family.Add(registry.ProofEntry{
	Name: "DirectSumLabels",
	Key:  "prop_fda506d10d6f37b2",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
		Hypotheses: []string{"s ∈ J"},
		Conclusion: "w ∈ site_direct_sum(R, J, T, V).labels(s) ⇔ " +
			"«payload»(w) ∈ T.labels(s) ∧ w = label_pair(number_label(0), «payload»(w)) ∨ " +
			"(«payload»(w) ∈ V.labels(s) ∧ w = label_pair(number_label(1), «payload»(w)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		s *Expr[B],
		w *Arrow[Nat, Nat],
		_ Fact,
	) {
		a.Do(Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)))
		a.Iff()
		a.Forward(
			"a label of the sum tags its payload",
			func(b *Argument) {
				tagged := b.Have(
					"the label is a tagged label of one summand",
					"(∃u:(num → num). u ∈ T.labels(s) ∧ w = label_pair(number_label(0), u)) ∨ "+
						"(∃v:(num → num). v ∈ V.labels(s) ∧ w = label_pair(number_label(1), v))",
					SetTacMembership())
				b.Do(tagged.SplitDisj(
					LeftHolds(
						"a label of the first block",
						Given(func(c *Argument, first Fact) {
							u, tagging := c.Unpack(first, "u")
							c.Show(
								"the payload is the label tagged",
								By(tagging, At(site_tensor.LabelPairEval, c.TermAs[Fun[Nat, Nat]]("number_label(0)"), u)))
						})),
					RightHolds(
						"a label of the second block",
						Given(func(c *Argument, second Fact) {
							v, tagging := c.Unpack(second, "v")
							c.Show(
								"the payload is the label tagged",
								By(tagging, At(site_tensor.LabelPairEval, c.TermAs[Fun[Nat, Nat]]("number_label(1)"), v)))
						}))))
			})
		a.Backward(
			"a tagged label of a summand is a label of the sum",
			SetTacMembership())
	}),
})}

// DirectSumLabelTags — at an active site a label of a direct sum lies in the block of the first
// summand exactly when its tag is the first tag, and in the block of the second exactly when its tag
// is the second: a tagged label reads its tag at its even places, and the two tags differ.
var DirectSumLabelTags = directSumLabelTagsThm{family.Add(registry.ProofEntry{
	Name: "DirectSumLabelTags",
	Key:  "prop_3d3bf3020f3f3ff4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
		Hypotheses: []string{
			"s ∈ J",
			"w ∈ site_direct_sum(R, J, T, V).labels(s)",
		},
		Conclusion: "((∃u:(num → num). u ∈ T.labels(s) ∧ w = label_pair(number_label(0), u)) ⇔ " +
			"    «tag»(w) = number_label(0)) ∧ " +
			"((∃u:(num → num). u ∈ V.labels(s) ∧ w = label_pair(number_label(1), u)) ⇔ " +
			"    «tag»(w) = number_label(1))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		s *Expr[B],
		w *Arrow[Nat, Nat],
		active, labelled Fact,
	) {
		blocks := a.Have(
			"the label tags its payload, a label of one summand",
			"«payload»(w) ∈ T.labels(s) ∧ w = label_pair(number_label(0), «payload»(w)) ∨ "+
				"(«payload»(w) ∈ V.labels(s) ∧ w = label_pair(number_label(1), «payload»(w)))",
			By(active, labelled, DirectSumLabels.At(R, J, T, V, s, w)))
		first := a.TermAs[Fun[Nat, Nat]]("number_label(0)")
		second := a.TermAs[Fun[Nat, Nat]]("number_label(1)")
		payload := a.TermAs[Fun[Nat, Nat]]("«payload»(w)")
		a.Show(
			"each block is read off the tag",
			SplitConj(
				Case(
					"the first block carries the first tag",
					Derive(func(b *Argument) {
						b.Iff()
						b.Forward(
							"a label of the first block reads the first tag",
							func(c *Argument, inFirst Fact) {
								u, tagging := c.Unpack(inFirst, "u")
								c.Show(
									"the even places read the tag",
									By(Normalized, tagging, At(site_tensor.LabelPairEval, first, u)))
							})
						b.Backward(
							"the first tag puts the label in the first block",
							func(c *Argument, tag Fact) {
								c.Do(blocks.SplitDisj(
									LeftHolds(
										"the payload is the label tagged",
										Given(func(d *Argument, inFirst Fact) {
											d.Take(payload)
											d.Show(
												"the payload witnesses the block",
												By(inFirst))
										})),
									RightHolds(
										"the second tag does not read as the first",
										Given(func(d *Argument, inSecond Fact) {
											d.Show(
												"the two tags differ",
												By(SummandTagsDistinct, tag, inSecond, At(site_tensor.LabelPairEval, second, payload)))
										}))))
							})
					})),
				Case(
					"the second block carries the second tag",
					Derive(func(b *Argument) {
						b.Iff()
						b.Forward(
							"a label of the second block reads the second tag",
							func(c *Argument, inSecond Fact) {
								u, tagging := c.Unpack(inSecond, "u")
								c.Show(
									"the even places read the tag",
									By(Normalized, tagging, At(site_tensor.LabelPairEval, second, u)))
							})
						b.Backward(
							"the second tag puts the label in the second block",
							func(c *Argument, tag Fact) {
								c.Do(blocks.SplitDisj(
									LeftHolds(
										"the first tag does not read as the second",
										Given(func(d *Argument, inFirst Fact) {
											d.Show(
												"the two tags differ",
												By(SummandTagsDistinct, tag, inFirst, At(site_tensor.LabelPairEval, first, payload)))
										})),
									RightHolds(
										"the payload is the label tagged",
										Given(func(d *Argument, inSecond Fact) {
											d.Take(payload)
											d.Show(
												"the payload witnesses the block",
												By(inSecond))
										}))))
							})
					}))))
	}),
})}

// UniformTagsExclusive — on a nonempty set of sites no word carries the first tag at every active site
// and the second tag at every active site: at one active site the two tags would agree.
var UniformTagsExclusive = uniformTagsExclusiveThm{family.Add(registry.ProofEntry{
	Name: "UniformTagsExclusive",
	Key:  "prop_4e9992b3bf5fcce0",
	Build: family.Theorem(Statement{
		Binders:    "∀J:set(B). ∀y:(B → num → num).",
		Hypotheses: []string{"J ≠ ∅"},
		Conclusion: "¬(«uniformTag»(J, y, 0) ∧ «uniformTag»(J, y, 1))",
		Abbrev: Abbrev{
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
		},
	}, func(a *Argument, J *Expr[Set[B]], y *Arrow2[B, Nat, Nat], nonempty Fact) {
		_, active := a.ObtainAs[B](
			"choose an active site",
			"∃s:B. s ∈ J",
			BySets(nonempty))
		a.Show(
			"the word cannot carry both tags at the chosen site",
			By(active, SummandTagsDistinct))
	}),
})}

// DirectSumCoefficientByTags — the coefficient of a word of a direct sum is the first summand's
// coefficient at its payloads when it carries the first tag at every active site, the second
// summand's when it carries the second tag at every active site, and zero otherwise: the sum's
// coefficient tests whether every active label lies in one block, and a label lies in a block exactly
// when it carries that block's tag.
var DirectSumCoefficientByTags = directSumCoefficientByTagsThm{family.Add(registry.ProofEntry{
	Name: "DirectSumCoefficientByTags",
	Key:  "prop_4b203b053e322618",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"y ∈ indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, T, V).labels)",
		},
		Conclusion: "site_direct_sum(R, J, T, V).coeff(y) = " +
			"COND(«uniformTag»(J, y, 0), " +
			"    T.coeff(«payloads»(y)), " +
			"    COND(«uniformTag»(J, y, 1), V.coeff(«payloads»(y)), R.zero))",
		Abbrev: Abbrev{
			{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		word Fact,
	) {
		zero := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")
		sumLabels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_direct_sum(R, J, T, V).labels")
		inactive := a.Have(
			"off the sites the word reads the zero label",
			"∀s:B. s ∉ J ⇒ y(s) = λk:num. 0",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				outside := b.Assume()
				b.Show(
					"the word is a word of the sum",
					By(outside, word, indexed_functions.IndexedFunctionsInactive.At(J, zero, sumLabels, s, y)))
			}))
		// At an active site the word's label lies in the sum, so it lies in a block exactly when it
		// carries that block's tag.
		readTag := func(b *Argument, s *Expr[B]) []any {
			return []any{
				word,
				DirectSumLabelTags.At(R, J, T, V, s, b.TermAs[Fun[Nat, Nat]]("y(s)")),
				indexed_functions.IndexedFunctionsCoordinate.At(J, zero, sumLabels, s, y),
			}
		}
		firstBlock := a.Have(
			"the word lies in the first block exactly when it carries the first tag at every active site",
			"(∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ T.labels(s) ∧ y(s) = label_pair(number_label(0), u)) ⇔ "+
				"«uniformTag»(J, y, 0)",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a label of the first block carries the first tag",
					func(c *Argument, inBlock Fact) {
						s := c.FixAs[B]("s")
						active := c.Assume()
						c.Show(
							"read the tag at the site",
							By(append([]any{active, inBlock.At(s)}, readTag(c, s)...)...))
					})
				b.Backward(
					"the first tag puts the label in the first block",
					func(c *Argument, tagged Fact) {
						s := c.FixAs[B]("s")
						active := c.Assume()
						c.Show(
							"read the block at the site",
							By(append([]any{active, tagged.At(s)}, readTag(c, s)...)...))
					})
			}))
		secondBlock := a.Have(
			"the word lies in the second block exactly when it carries the second tag at every active site",
			"(∀s:B. s ∈ J ⇒ ∃u:(num → num). u ∈ V.labels(s) ∧ y(s) = label_pair(number_label(1), u)) ⇔ "+
				"«uniformTag»(J, y, 1)",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a label of the second block carries the second tag",
					func(c *Argument, inBlock Fact) {
						s := c.FixAs[B]("s")
						active := c.Assume()
						c.Show(
							"read the tag at the site",
							By(append([]any{active, inBlock.At(s)}, readTag(c, s)...)...))
					})
				b.Backward(
					"the second tag puts the label in the second block",
					func(c *Argument, tagged Fact) {
						s := c.FixAs[B]("s")
						active := c.Assume()
						c.Show(
							"read the block at the site",
							By(append([]any{active, tagged.At(s)}, readTag(c, s)...)...))
					})
			}))
		a.Show(
			"the sum's coefficient tests the two blocks, which are the two uniform tags",
			Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteCoeffDef)),
			firstBlock.Rw(),
			secondBlock.Rw(),
			By(inactive))
	}),
})}

// FirstSummandPayloads — a word of a direct sum that carries the first tag at every active site reads,
// in its payload at every site, a label of the first summand: at an active site its label is the first
// tag over such a label, and off the sites both are the zero label.
var FirstSummandPayloads = firstSummandPayloadsThm{family.Add(registry.ProofEntry{
	Name: "FirstSummandPayloads",
	Key:  "prop_a54a793e0779abe0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"y ∈ indexed_functions(J, λt:B. λk:num. 0, site_direct_sum(R, J, T, V).labels)",
			"«uniformTag»(J, y, 0)",
		},
		Conclusion: "«payload»(y(s)) ∈ T.labels(s)",
		Abbrev: Abbrev{
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onT, word, firstTags Fact,
		s *Expr[B],
	) {
		zero := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		sumLabels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_direct_sum(R, J, T, V).labels")
		a.Cases(a.TermAs[Bool]("s ∈ J"))
		a.When(
			"at an active site the word reads the first tag over a label of the first summand",
			func(b *Argument, active Fact) {
				labelled := b.Have(
					"the word reads a label of the sum at the site",
					"y(s) ∈ site_direct_sum(R, J, T, V).labels(s)",
					By(active, word, indexed_functions.IndexedFunctionsCoordinate.At(J, zero, sumLabels, s, y)))
				u, tagging := b.Obtain(
					"the label tags a label of the first summand",
					"∃u:(num → num). u ∈ T.labels(s) ∧ y(s) = label_pair(number_label(0), u)",
					By(
						active,
						labelled,
						firstTags.At(s),
						DirectSumLabelTags.At(R, J, T, V, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))))
				b.Show(
					"its payload is that label",
					By(tagging, At(site_tensor.LabelPairEval, b.TermAs[Fun[Nat, Nat]]("number_label(0)"), u)))
			})
		a.Otherwise(
			"off the sites the word and the summand read the zero label",
			func(b *Argument, outside Fact) {
				b.Show(
					"the payload of the zero label is the zero label",
					BySets(
						outside,
						word,
						onT,
						site_tensor.OnOutside.At(R, J, T, s),
						indexed_functions.IndexedFunctionsInactive.At(J, zero, sumLabels, s, y)))
			})
	}),
})}

// SecondSummandPayloads — a word of a direct sum that carries the second tag at every active site
// reads, in its payload at every site, a label of the second summand: at an active site its label is
// the second tag over such a label, and off the sites both are the zero label.
var SecondSummandPayloads = secondSummandPayloadsThm{family.Add(registry.ProofEntry{
	Name: "SecondSummandPayloads",
	Key:  "prop_d631687940b559bd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, V)",
			"y ∈ indexed_functions(J, λt:B. λk:num. 0, site_direct_sum(R, J, T, V).labels)",
			"«uniformTag»(J, y, 1)",
		},
		Conclusion: "«payload»(y(s)) ∈ V.labels(s)",
		Abbrev: Abbrev{
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onV, word, secondTags Fact,
		s *Expr[B],
	) {
		zero := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		sumLabels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_direct_sum(R, J, T, V).labels")
		a.Cases(a.TermAs[Bool]("s ∈ J"))
		a.When(
			"at an active site the word reads the second tag over a label of the second summand",
			func(b *Argument, active Fact) {
				labelled := b.Have(
					"the word reads a label of the sum at the site",
					"y(s) ∈ site_direct_sum(R, J, T, V).labels(s)",
					By(active, word, indexed_functions.IndexedFunctionsCoordinate.At(J, zero, sumLabels, s, y)))
				u, tagging := b.Obtain(
					"the label tags a label of the second summand",
					"∃u:(num → num). u ∈ V.labels(s) ∧ y(s) = label_pair(number_label(1), u)",
					By(
						active,
						labelled,
						secondTags.At(s),
						DirectSumLabelTags.At(R, J, T, V, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))))
				b.Show(
					"its payload is that label",
					By(tagging, At(site_tensor.LabelPairEval, b.TermAs[Fun[Nat, Nat]]("number_label(1)"), u)))
			})
		a.Otherwise(
			"off the sites the word and the summand read the zero label",
			func(b *Argument, outside Fact) {
				b.Show(
					"the payload of the zero label is the zero label",
					BySets(
						outside,
						word,
						onV,
						site_tensor.OnOutside.At(R, J, V, s),
						indexed_functions.IndexedFunctionsInactive.At(J, zero, sumLabels, s, y)))
			})
	}),
})}

// LabelledWordOnSites — a choice of a label of a tensor on a set of sites at every site is a word of
// the tensor: off the sites the tensor's only label is the zero label.
var LabelledWordOnSites = labelledWordOnSitesThm{family.Add(registry.ProofEntry{
	Name: "LabelledWordOnSites",
	Key:  "prop_e86155fed9a372cd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀t:B. y(t) ∈ T.labels(t)",
		},
		Conclusion: "y ∈ indexed_functions(J, λt:B. λk:num. 0, T.labels)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onT, labelled Fact,
	) {
		zeroOff := a.Have(
			"off the sites the word reads the zero label",
			"∀t:B. t ∉ J ⇒ y(t) = λk:num. 0",
			Derive(func(b *Argument) {
				t := b.FixAs[B]("t")
				outside := b.Assume()
				b.Show(
					"the tensor's only label there is the zero label",
					BySets(outside, onT, labelled.At(t), site_tensor.OnOutside.At(R, J, T, t)))
			}))
		a.Show(
			"the word reads a label at each active site and the zero label elsewhere",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(labelled, zeroOff))
	}),
})}
