package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// DirectSumAssociativityUpToRestriction — over a commutative ring the two bracketings of a direct sum
// of three tensors on a nonempty set of sites restrict to each other: regrouping the tags of every
// label moves a label of the first summand out of the inner sum and a label of the third into one, a
// bijection of the labels, and a word keeps its innermost payloads and its coefficient.
var DirectSumAssociativityUpToRestriction = directSumAssociativityUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name:    "DirectSumAssociativityUpToRestriction",
	Key:     "prop_fc65d86b809bf6d2",
	Reading: "Either parenthesization of a finite-site tensor direct sum restricts to the other.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V H:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, V)",
			"site_tensor_on(R, J, H)",
		},
		Conclusion: "site_restriction(R, " +
			"    J, " +
			"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H), " +
			"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H))) ∧ " +
			"site_restriction(R, " +
			"    J, " +
			"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)), " +
			"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H))",
		// A label of a direct sum pairs a summand tag with a label of that summand. Regrouping takes a
		// label of the left bracketing to the right one: the first summand's labels lose their outer
		// tag, the second's move from the first block of the outer sum to the first block of the inner
		// one, the third's gain a second tag; ungrouping is the inverse.
		Abbrev: Abbrev{
			{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
			{Name: "regroup", Text: "λw:(num → num). " +
				"    COND(«tag»(w) = number_label(0), " +
				"        COND(«tag»(«payload»(w)) = number_label(0), " +
				"            «payload»(w), " +
				"            label_pair(number_label(1), label_pair(number_label(0), «payload»(«payload»(w))))), " +
				"        label_pair(number_label(1), label_pair(number_label(1), «payload»(w))))"},
			{Name: "ungroup", Text: "λw:(num → num). " +
				"    COND(«tag»(w) = number_label(0), " +
				"        label_pair(number_label(0), w), " +
				"        COND(«tag»(«payload»(w)) = number_label(0), " +
				"            label_pair(number_label(0), label_pair(number_label(1), «payload»(«payload»(w)))), " +
				"            «payload»(w)))"},
			{Name: "regroupedWord", Text: "λJ:set(B). λy:(B → num → num). λs:B. " +
				"    COND(s ∈ J, «regroup»(y(s)), λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		taggedLabels := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T V H:site_tensor(A, B). ∀s:B. ∀u:(num → num).",
			Hypotheses: []string{"s ∈ J"},
			Conclusion: "(u ∈ T.labels(s) ⇒ " +
				"    label_pair(number_label(0), label_pair(number_label(0), u)) ∈ " +
				"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s) ∧ " +
				"    label_pair(number_label(0), u) ∈ " +
				"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s)) ∧ " +
				"(u ∈ V.labels(s) ⇒ " +
				"    label_pair(number_label(0), label_pair(number_label(1), u)) ∈ " +
				"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s) ∧ " +
				"    label_pair(number_label(1), label_pair(number_label(0), u)) ∈ " +
				"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s)) ∧ " +
				"(u ∈ H.labels(s) ⇒ " +
				"    label_pair(number_label(1), u) ∈ " +
				"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s) ∧ " +
				"    label_pair(number_label(1), label_pair(number_label(1), u)) ∈ " +
				"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			s *Expr[B],
			u *Arrow[Nat, Nat],
			_ Fact,
		) {
			a.Show(
				"a label tagged by its block lies in both bracketings",
				Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
				SetTacMembership())
		})

		regroupTagged := ctx.Lemma(
			"∀u:(num → num). "+
				"    «regroup»(label_pair(number_label(0), label_pair(number_label(0), u))) = "+
				"    label_pair(number_label(0), u) ∧ "+
				"    «regroup»(label_pair(number_label(0), label_pair(number_label(1), u))) = "+
				"    label_pair(number_label(1), label_pair(number_label(0), u)) ∧ "+
				"    «regroup»(label_pair(number_label(1), u)) = "+
				"    label_pair(number_label(1), label_pair(number_label(1), u)) ∧ "+
				"    «ungroup»(label_pair(number_label(0), u)) = "+
				"    label_pair(number_label(0), label_pair(number_label(0), u)) ∧ "+
				"    «ungroup»(label_pair(number_label(1), label_pair(number_label(0), u))) = "+
				"    label_pair(number_label(0), label_pair(number_label(1), u)) ∧ "+
				"    «ungroup»(label_pair(number_label(1), label_pair(number_label(1), u))) = "+
				"    label_pair(number_label(1), u)",
			func(a *Argument, u *Arrow[Nat, Nat]) {
				a.Show(
					"read the tags and payloads of each tagged label off its halves",
					Simp(Fwd(site_tensor.LabelPairEval)),
					By(SummandTagsDistinct))
			})

		regroupLabel := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V H:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"w ∈ site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s)",
			},
			Conclusion: "«regroup»(w) ∈ site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s) ∧ " +
				"(«tag»(w) = number_label(0) ∧ " +
				"    «tag»(«payload»(w)) = number_label(0) ∧ " +
				"    «tag»(«regroup»(w)) = number_label(0) ∧ " +
				"    «payload»(«regroup»(w)) = «payload»(«payload»(w)) ∨ " +
				"    («tag»(w) = number_label(0) ∧ " +
				"        «tag»(«payload»(w)) = number_label(1) ∧ " +
				"        «tag»(«regroup»(w)) = number_label(1) ∧ " +
				"        «tag»(«payload»(«regroup»(w))) = number_label(0) ∧ " +
				"        «payload»(«payload»(«regroup»(w))) = «payload»(«payload»(w))) ∨ " +
				"    («tag»(w) = number_label(1) ∧ " +
				"        «tag»(«regroup»(w)) = number_label(1) ∧ " +
				"        «tag»(«payload»(«regroup»(w))) = number_label(1) ∧ " +
				"        «payload»(«payload»(«regroup»(w))) = «payload»(w)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			active, labelled Fact,
		) {
			blocks := a.Have(
				"the label is a label of one summand, tagged twice in the inner sum or once in the outer",
				"(∃u:(num → num). "+
					"    u ∈ T.labels(s) ∧ w = label_pair(number_label(0), label_pair(number_label(0), u))) ∨ "+
					"(∃v:(num → num). "+
					"    v ∈ V.labels(s) ∧ w = label_pair(number_label(0), label_pair(number_label(1), v))) ∨ "+
					"(∃h:(num → num). h ∈ H.labels(s) ∧ w = label_pair(number_label(1), h))",
				By(
					active,
					labelled,
					DirectSumLabels.At(R, J, a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)"), H, s, w),
					DirectSumLabels.At(R, J, T, V, s, a.TermAs[Fun[Nat, Nat]]("«payload»(w)"))))
			tagged := ctx.AtTypeVars(taggedLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			// A label of a block is an explicit tagged label: regroup it and read its tags.
			regroupBlock := func(b *Argument, block Fact, name string) {
				x, inBlock := b.Unpack(block, name)
				parts := b.Conjuncts(
					inBlock,
					"the payload is a label of its summand",
					"the label tags the payload")
				b.Show(
					"regroup the tagged label and read its tags",
					parts[1].Rw(),
					Simp(Fwd(regroupTagged), Fwd(site_tensor.LabelPairEval)),
					By(active, parts[0], At(tagged, R, J, T, V, H, s, x), SummandTagsDistinct))
			}
			a.Do(blocks.SplitDisj(
				LeftHolds(
					"a label of the inner sum",
					Given(func(b *Argument, inner Fact) {
						b.Do(inner.SplitDisj(
							LeftHolds(
								"a label of the first summand loses its outer tag",
								Given(func(c *Argument, first Fact) { regroupBlock(c, first, "u") })),
							RightHolds(
								"a label of the second summand moves into the inner sum",
								Given(func(c *Argument, second Fact) { regroupBlock(c, second, "v") }))))
					})),
				RightHolds(
					"a label of the third summand gains its inner tag",
					Given(func(b *Argument, third Fact) { regroupBlock(b, third, "h") }))))
		})

		ungroupLabel := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V H:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"w ∈ site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s)",
			},
			Conclusion: "«ungroup»(w) ∈ site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s) ∧ " +
				"«regroup»(«ungroup»(w)) = w",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			active, labelled Fact,
		) {
			blocks := a.Have(
				"the label is a label of one summand, tagged once in the outer sum or twice in the inner",
				"(∃u:(num → num). u ∈ T.labels(s) ∧ w = label_pair(number_label(0), u)) ∨ "+
					"(∃v:(num → num). "+
					"    v ∈ V.labels(s) ∧ w = label_pair(number_label(1), label_pair(number_label(0), v))) ∨ "+
					"(∃h:(num → num). "+
					"    h ∈ H.labels(s) ∧ w = label_pair(number_label(1), label_pair(number_label(1), h)))",
				By(
					active,
					labelled,
					DirectSumLabels.At(R, J, T, a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, H)"), s, w),
					DirectSumLabels.At(R, J, V, H, s, a.TermAs[Fun[Nat, Nat]]("«payload»(w)"))))
			tagged := ctx.AtTypeVars(taggedLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			// A label of a block is an explicit tagged label: ungroup it and regroup it back.
			ungroupBlock := func(b *Argument, block Fact, name string) {
				x, inBlock := b.Unpack(block, name)
				parts := b.Conjuncts(
					inBlock,
					"the payload is a label of its summand",
					"the label tags the payload")
				b.Show(
					"ungroup the tagged label and regroup it back",
					parts[1].Rw(),
					Simp(Fwd(regroupTagged)),
					By(active, parts[0], At(tagged, R, J, T, V, H, s, x)))
			}
			a.Do(blocks.SplitDisj(
				LeftHolds(
					"a label of the first summand or of the second",
					Given(func(b *Argument, firstOrSecond Fact) {
						b.Do(firstOrSecond.SplitDisj(
							LeftHolds(
								"a label of the first summand gains its outer tag back",
								Given(func(c *Argument, first Fact) { ungroupBlock(c, first, "u") })),
							RightHolds(
								"a label of the second summand moves back into the outer sum",
								Given(func(c *Argument, second Fact) { ungroupBlock(c, second, "v") }))))
					})),
				RightHolds(
					"a label of the third summand loses its inner tag",
					Given(func(b *Argument, third Fact) { ungroupBlock(b, third, "h") }))))
		})

		leftCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V H:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{
				"J ≠ ∅",
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, V)",
				"y ∈ " +
					"indexed_functions(J, " +
					"    λs:B. λk:num. 0, " +
					"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels)",
			},
			Conclusion: "site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).coeff(y) = " +
				"COND(«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 0), " +
				"    T.coeff(«payloads»(«payloads»(y))), " +
				"    COND(«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 1), " +
				"        V.coeff(«payloads»(«payloads»(y))), " +
				"        COND(«uniformTag»(J, y, 1), H.coeff(«payloads»(y)), R.zero)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
			nonempty, onT, onV, word Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			firstSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)")
			payloads := a.TermAs[Fun2[B, Nat, Nat]]("«payloads»(y)")
			outer := a.Have(
				"the outer sum reads its coefficient off the outer tags",
				"site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).coeff(y) = "+
					"COND(«uniformTag»(J, y, 0), "+
					"    site_direct_sum(R, J, T, V).coeff(«payloads»(y)), "+
					"    COND(«uniformTag»(J, y, 1), H.coeff(«payloads»(y)), R.zero))",
				By(word, DirectSumCoefficientByTags.At(ops, J, firstSum, H, y)))
			a.Do(outer.Rw())
			a.Cases(a.TermAs[Bool]("«uniformTag»(J, y, 0)"))
			a.When(
				"a word of the inner sum is read off its inner tags",
				func(b *Argument, first Fact) {
					payloadWord := b.Have(
						"its payloads are a word of the inner sum",
						"«payloads»(y) ∈ indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, T, V).labels)",
						By(
							onT,
							onV,
							site_tensor.DirectSumOn.Read(R).At(J, T, V),
							word,
							first,
							At(FirstSummandPayloads.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, firstSum, H, y),
							LabelledWordOnSites.At(ops, J, firstSum, payloads)))
					inner := b.Have(
						"the inner sum reads its coefficient off the inner tags",
						"site_direct_sum(R, J, T, V).coeff(«payloads»(y)) = "+
							"COND(«uniformTag»(J, «payloads»(y), 0), "+
							"    T.coeff(«payloads»(«payloads»(y))), "+
							"    COND(«uniformTag»(J, «payloads»(y), 1), V.coeff(«payloads»(«payloads»(y))), R.zero))",
						By(payloadWord, DirectSumCoefficientByTags.At(ops, J, T, V, payloads)))
					b.Show(
						"the word carries no second outer tag",
						inner.Rw(),
						By(first, nonempty, UniformTagsExclusive.At(J, y)))
				})
			a.Otherwise(
				"a word off the inner sum fails the inner tests too",
				func(b *Argument, notFirst Fact) {
					b.Show(
						"both sides test only the third summand",
						Simp(Fwd(notFirst)),
						Refl())
				})
		})

		rightCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V H:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, V)",
				"site_tensor_on(R, J, H)",
				"y ∈ " +
					"indexed_functions(J, " +
					"    λs:B. λk:num. 0, " +
					"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels)",
			},
			Conclusion: "site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).coeff(y) = " +
				"COND(«uniformTag»(J, y, 0), " +
				"    T.coeff(«payloads»(y)), " +
				"    COND(«uniformTag»(J, y, 1) ∧ «uniformTag»(J, «payloads»(y), 0), " +
				"        V.coeff(«payloads»(«payloads»(y))), " +
				"        COND(«uniformTag»(J, y, 1) ∧ «uniformTag»(J, «payloads»(y), 1), " +
				"            H.coeff(«payloads»(«payloads»(y))), " +
				"            R.zero)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
			onV, onH, word Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			lastSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, H)")
			payloads := a.TermAs[Fun2[B, Nat, Nat]]("«payloads»(y)")
			outer := a.Have(
				"the outer sum reads its coefficient off the outer tags",
				"site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).coeff(y) = "+
					"COND(«uniformTag»(J, y, 0), "+
					"    T.coeff(«payloads»(y)), "+
					"    COND(«uniformTag»(J, y, 1), site_direct_sum(R, J, V, H).coeff(«payloads»(y)), R.zero))",
				By(word, DirectSumCoefficientByTags.At(ops, J, T, lastSum, y)))
			a.Do(outer.Rw())
			a.Cases(a.TermAs[Bool]("«uniformTag»(J, y, 1)"))
			a.When(
				"a word of the inner sum is read off its inner tags",
				func(b *Argument, second Fact) {
					payloadWord := b.Have(
						"its payloads are a word of the inner sum",
						"«payloads»(y) ∈ indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, V, H).labels)",
						By(
							onV,
							onH,
							site_tensor.DirectSumOn.Read(R).At(J, V, H),
							word,
							second,
							At(SecondSummandPayloads.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, T, lastSum, y),
							LabelledWordOnSites.At(ops, J, lastSum, payloads)))
					inner := b.Have(
						"the inner sum reads its coefficient off the inner tags",
						"site_direct_sum(R, J, V, H).coeff(«payloads»(y)) = "+
							"COND(«uniformTag»(J, «payloads»(y), 0), "+
							"    V.coeff(«payloads»(«payloads»(y))), "+
							"    COND(«uniformTag»(J, «payloads»(y), 1), H.coeff(«payloads»(«payloads»(y))), R.zero))",
						By(payloadWord, DirectSumCoefficientByTags.At(ops, J, V, H, payloads)))
					b.Show(
						"the inner tests decide the inner summand",
						inner.Rw(),
						By(second))
				})
			a.Otherwise(
				"a word off the inner sum fails the inner tests too",
				func(b *Argument, notSecond Fact) {
					b.Show(
						"both sides test only the first summand",
						Simp(Fwd(notSecond)),
						Refl())
				})
		})

		matchingChoices := ctx.Lemma(Statement{
			Binders: "∀z x₁ x₂ x₃ y₁ y₂ y₃:A. ∀p₁ p₂ p₃ q₁ q₂ q₃:bool.",
			Hypotheses: []string{
				"p₁ ⇔ q₁",
				"p₂ ⇔ q₂",
				"p₃ ⇔ q₃",
				"p₁ ⇒ x₁ = y₁",
				"p₂ ⇒ x₂ = y₂",
				"p₃ ⇒ x₃ = y₃",
			},
			Conclusion: "COND(p₁, x₁, COND(p₂, x₂, COND(p₃, x₃, z))) = " +
				"COND(q₁, y₁, COND(q₂, y₂, COND(q₃, y₃, z)))",
		}, func(
			a *Argument,
			z, x1, x2, x3, y1, y2, y3 *Expr[A],
			p1, p2, p3, q1, q2, q3 *Expr[Bool],
			firstTest, secondTest, thirdTest, firstValue, secondValue, thirdValue Fact,
		) {
			a.Show(
				"the matching tests select matching values",
				By(Normalized, firstTest, secondTest, thirdTest, firstValue, secondValue, thirdValue))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			nonempty, onT, onV, onH Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			firstSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)")
			lastSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, H)")
			leftSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, site_direct_sum(R, J, T, V), H)")
			rightSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, site_direct_sum(R, J, V, H))")
			regroupAt := ctx.AtTypeVars(regroupLabel, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			ungroupAt := ctx.AtTypeVars(ungroupLabel, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			forward := a.Have(
				"regrouping sends labels of the left bracketing to labels of the right",
				Statement{
					Binders: "∀s:B. ∀w:(num → num).",
					Hypotheses: []string{
						"s ∈ J",
						"w ∈ site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s)",
					},
					Conclusion: "«regroup»(w) ∈ site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					w := b.FixAs[Fun[Nat, Nat]]("w")
					labelled := b.Assume()
					b.Show(
						"regroup the label",
						By(labelled, At(regroupAt, ops, J, T, V, H, s, w)))
				}))
			backward := a.Have(
				"ungrouping sends labels of the right bracketing back, and regrouping undoes it",
				Statement{
					Binders: "∀s:B. ∀w:(num → num).",
					Hypotheses: []string{
						"s ∈ J",
						"w ∈ site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s)",
					},
					Conclusion: "«ungroup»(w) ∈ site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels(s) ∧ " +
						"«regroup»(«ungroup»(w)) = w",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					w := b.FixAs[Fun[Nat, Nat]]("w")
					labelled := b.Assume()
					b.Show(
						"ungroup the label",
						By(labelled, At(ungroupAt, ops, J, T, V, H, s, w)))
				}))
			coefficients := a.Have(
				"regrouping keeps every coefficient",
				Statement{
					Binders: "∀y:(B → num → num).",
					Hypotheses: []string{
						"y ∈ " +
							"indexed_functions(J, " +
							"    λs:B. λk:num. 0, " +
							"    site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels)",
					},
					Conclusion: "site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).coeff(y) = " +
						"site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).coeff(«regroupedWord»(J, y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					word := b.Assume()
					zero := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")
					leftLabels := b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]](
						"site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).labels")
					regrouped := b.TermAs[Fun2[B, Nat, Nat]]("«regroupedWord»(J, y)")
					sites := b.Have(
						"at each active site the word's label regroups",
						Statement{
							Binders:    "∀s:B.",
							Hypotheses: []string{"s ∈ J"},
							Conclusion: "«regroup»(y(s)) ∈ site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels(s) ∧ " +
								"(«tag»(y(s)) = number_label(0) ∧ " +
								"    «tag»(«payload»(y(s))) = number_label(0) ∧ " +
								"    «tag»(«regroup»(y(s))) = number_label(0) ∧ " +
								"    «payload»(«regroup»(y(s))) = «payload»(«payload»(y(s))) ∨ " +
								"    («tag»(y(s)) = number_label(0) ∧ " +
								"        «tag»(«payload»(y(s))) = number_label(1) ∧ " +
								"        «tag»(«regroup»(y(s))) = number_label(1) ∧ " +
								"        «tag»(«payload»(«regroup»(y(s)))) = number_label(0) ∧ " +
								"        «payload»(«payload»(«regroup»(y(s)))) = «payload»(«payload»(y(s)))) ∨ " +
								"    («tag»(y(s)) = number_label(1) ∧ " +
								"        «tag»(«regroup»(y(s))) = number_label(1) ∧ " +
								"        «tag»(«payload»(«regroup»(y(s)))) = number_label(1) ∧ " +
								"        «payload»(«payload»(«regroup»(y(s)))) = «payload»(y(s))))",
						},
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							active := c.Assume()
							c.Show(
								"read the word's label at the site and regroup it",
								By(
									active,
									word,
									At(regroupAt, ops, J, T, V, H, s, c.TermAs[Fun[Nat, Nat]]("y(s)")),
									indexed_functions.IndexedFunctionsCoordinate.At(J, zero, leftLabels, s, y)))
						}))
					admissible := b.Have(
						"the regrouped word is a word of the right bracketing",
						"«regroupedWord»(J, y) ∈ "+
							"indexed_functions(J, "+
							"    λs:B. λk:num. 0, "+
							"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels)",
						Derive(func(c *Argument) {
							regroupEverywhere := c.TermAs[Fun2[B, Nat, Nat]]("λs:B. «regroup»(y(s))")
							overridden := c.Have(
								"overriding the regrouped labels off the sites by zero gives a word",
								"override_on(J, λs:B. «regroup»(y(s)), λs:B. λk:num. 0) ∈ "+
									"indexed_functions(J, "+
									"    λs:B. λk:num. 0, "+
									"    site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels)",
								By(
									sites,
									indexed_functions.OverrideIndexedFunctions.At(
										J,
										regroupEverywhere,
										zero,
										c.TermAs[Fun2[B, Fun[Nat, Nat], Bool]](
											"site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).labels"))))
							c.Show(
								"the override is the regrouped word",
								By(overridden, functions.OverrideOnDef.At(J, regroupEverywhere, zero)))
						}))
					// A test holds at every active site of the word exactly when the matching test holds at every
					// active site of the regrouped word: read both off the regrouped label at each site.
					atEachSite := func(given Fact) Action {
						return Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							active := c.Assume()
							c.Show(
								"read the blocks at the site",
								By(active, sites.At(s), given, SummandTagsDistinct))
						})
					}
					firstTest := b.Have(
						"the word lies in the first block exactly when the regrouped word does",
						"«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 0) ⇔ "+
							"«uniformTag»(J, «regroupedWord»(J, y), 0)",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"a word of the first block regroups into the first block",
								func(d *Argument, inBlock Fact) {
									d.Show(
										"regroup at each site",
										atEachSite(inBlock))
								})
							c.Backward(
								"a regrouped word in the first block came from the first block",
								func(d *Argument, regroupedIn Fact) {
									d.Show(
										"read both tags at each site",
										SplitConj(
											Case(
												"the outer tags are the first",
												atEachSite(regroupedIn)),
											Case(
												"the inner tags are the first",
												atEachSite(regroupedIn))))
								})
						}))
					secondTest := b.Have(
						"the word lies in the second block exactly when the regrouped word does",
						"«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 1) ⇔ "+
							"«uniformTag»(J, «regroupedWord»(J, y), 1) ∧ «uniformTag»(J, «payloads»(«regroupedWord»(J, y)), 0)",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"a word of the second block regroups into the second block",
								func(d *Argument, inBlock Fact) {
									d.Show(
										"read both regrouped tags at each site",
										SplitConj(
											Case(
												"the outer tags are the second",
												atEachSite(inBlock)),
											Case(
												"the inner tags are the first",
												atEachSite(inBlock))))
								})
							c.Backward(
								"a regrouped word in the second block came from the second block",
								func(d *Argument, regroupedIn Fact) {
									d.Show(
										"read both tags at each site",
										SplitConj(
											Case(
												"the outer tags are the first",
												atEachSite(regroupedIn)),
											Case(
												"the inner tags are the second",
												atEachSite(regroupedIn))))
								})
						}))
					thirdTest := b.Have(
						"the word lies in the third block exactly when the regrouped word does",
						"«uniformTag»(J, y, 1) ⇔ "+
							"«uniformTag»(J, «regroupedWord»(J, y), 1) ∧ «uniformTag»(J, «payloads»(«regroupedWord»(J, y)), 1)",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"a word of the third block regroups into the third block",
								func(d *Argument, inBlock Fact) {
									d.Show(
										"read both regrouped tags at each site",
										SplitConj(
											Case(
												"the outer tags are the second",
												atEachSite(inBlock)),
											Case(
												"the inner tags are the second",
												atEachSite(inBlock))))
								})
							c.Backward(
								"a regrouped word in the third block came from the third block",
								func(d *Argument, regroupedIn Fact) {
									d.Show(
										"regroup back at each site",
										atEachSite(regroupedIn))
								})
						}))
					// In each block the regrouped word carries the word's innermost payloads: at an active
					// site the block's tags select the matching case of the regrouped label, and off the
					// sites both words read the zero label.
					payloadsAgree := func(inBlock Fact) Action {
						return Derive(func(d *Argument) {
							t := d.FixAs[B]("t")
							d.Cases(d.TermAs[Bool]("t ∈ J"))
							d.When(
								"at an active site the label regroups within its block",
								func(e *Argument, active Fact) {
									e.Show(
										"read the block at the site",
										By(active, sites.At(t), inBlock, SummandTagsDistinct))
								})
							d.Otherwise(
								"off the sites both labels are zero",
								func(e *Argument, off Fact) {
									e.Show(
										"both payloads are zero",
										By(off, word, indexed_functions.IndexedFunctionsInactive.At(J, zero, leftLabels, t, y)))
								})
						})
					}
					firstValue := b.Have(
						"in the first block both read the first summand at the same payloads",
						Statement{
							Hypotheses: []string{"«uniformTag»(J, y, 0)", "«uniformTag»(J, «payloads»(y), 0)"},
							Conclusion: "T.coeff(«payloads»(«payloads»(y))) = T.coeff(«payloads»(«regroupedWord»(J, y)))",
						},
						Derive(func(c *Argument) {
							inBlock := c.Assume()
							same := c.Have(
								"the regrouped word's payloads are the word's innermost payloads",
								"«payloads»(«regroupedWord»(J, y)) = «payloads»(«payloads»(y))",
								Funext(),
								payloadsAgree(inBlock))
							c.Show(
								"equal words have equal coefficients",
								By(same))
						}))
					secondValue := b.Have(
						"in the second block both read the second summand at the same payloads",
						Statement{
							Hypotheses: []string{"«uniformTag»(J, y, 0)", "«uniformTag»(J, «payloads»(y), 1)"},
							Conclusion: "V.coeff(«payloads»(«payloads»(y))) = " +
								"V.coeff(«payloads»(«payloads»(«regroupedWord»(J, y))))",
						},
						Derive(func(c *Argument) {
							inBlock := c.Assume()
							same := c.Have(
								"the regrouped word's innermost payloads are the word's",
								"«payloads»(«payloads»(«regroupedWord»(J, y))) = «payloads»(«payloads»(y))",
								Funext(),
								payloadsAgree(inBlock))
							c.Show(
								"equal words have equal coefficients",
								By(same))
						}))
					thirdValue := b.Have(
						"in the third block both read the third summand at the same payloads",
						Statement{
							Hypotheses: []string{"«uniformTag»(J, y, 1)"},
							Conclusion: "H.coeff(«payloads»(y)) = H.coeff(«payloads»(«payloads»(«regroupedWord»(J, y))))",
						},
						Derive(func(c *Argument) {
							inBlock := c.Assume()
							same := c.Have(
								"the regrouped word's innermost payloads are the word's payloads",
								"«payloads»(«payloads»(«regroupedWord»(J, y))) = «payloads»(y)",
								Funext(),
								payloadsAgree(inBlock))
							c.Show(
								"equal words have equal coefficients",
								By(same))
						}))
					original := b.Have(
						"the left bracketing reads its coefficient off two levels of tags",
						"site_direct_sum(R, J, site_direct_sum(R, J, T, V), H).coeff(y) = "+
							"COND(«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 0), "+
							"    T.coeff(«payloads»(«payloads»(y))), "+
							"    COND(«uniformTag»(J, y, 0) ∧ «uniformTag»(J, «payloads»(y), 1), "+
							"        V.coeff(«payloads»(«payloads»(y))), "+
							"        COND(«uniformTag»(J, y, 1), H.coeff(«payloads»(y)), R.zero)))",
						By(
							R,
							nonempty,
							onT,
							onV,
							word,
							At(
								ctx.AtTypeVars(leftCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops, J, T, V, H, y)))
					regroupedCoefficient := b.Have(
						"the right bracketing reads its coefficient off two levels of tags",
						"site_direct_sum(R, J, T, site_direct_sum(R, J, V, H)).coeff(«regroupedWord»(J, y)) = "+
							"COND(«uniformTag»(J, «regroupedWord»(J, y), 0), "+
							"    T.coeff(«payloads»(«regroupedWord»(J, y))), "+
							"    COND(«uniformTag»(J, «regroupedWord»(J, y), 1) ∧ "+
							"        «uniformTag»(J, «payloads»(«regroupedWord»(J, y)), 0), "+
							"        V.coeff(«payloads»(«payloads»(«regroupedWord»(J, y)))), "+
							"        COND(«uniformTag»(J, «regroupedWord»(J, y), 1) ∧ "+
							"            «uniformTag»(J, «payloads»(«regroupedWord»(J, y)), 1), "+
							"            H.coeff(«payloads»(«payloads»(«regroupedWord»(J, y)))), "+
							"            R.zero)))",
						By(
							R,
							onV,
							onH,
							admissible,
							At(
								ctx.AtTypeVars(rightCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops, J, T, V, H, regrouped)))
					b.Show(
						"the three tests and the three coefficients match",
						original.Rw(),
						regroupedCoefficient.Rw(),
						By(
							ctx.AtTypeVars(matchingChoices, TypeBinder.BindA[A]()),
							firstTest,
							secondTest,
							thirdTest,
							firstValue,
							secondValue,
							thirdValue))
				}))
			a.Show(
				"regroup the labels in both directions",
				By(
					forward,
					backward,
					coefficients,
					onT,
					onV,
					onH,
					site_tensor.DirectSumOn.Read(R).At(J, T, V),
					site_tensor.DirectSumOn.Read(R).At(J, firstSum, H),
					site_tensor.DirectSumOn.Read(R).At(J, V, H),
					site_tensor.DirectSumOn.Read(R).At(J, T, lastSum),
					site_tensor.RestrictionBothWays.Read(R).At(
						J,
						leftSum,
						rightSum,
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «regroup»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «ungroup»"))))
		})
	}),
})}
