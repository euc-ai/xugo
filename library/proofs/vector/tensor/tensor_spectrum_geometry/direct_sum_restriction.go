package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// DirectSumPreservesBothRestrictions — over a commutative ring, on a nonempty set of sites, a
// restriction of each summand gives a restriction of the direct sums: a local map of the first summand
// is the local map of the sum that acts by its matrix on the first block of labels and as the identity
// on the second, so the restriction chain of the first summand lifts step by step to the sum, and
// exchanging the summands, which is a restriction both ways, carries the second restriction across.
var DirectSumPreservesBothRestrictions = directSumPreservesBothRestrictionsThm{family.Add(registry.ProofEntry{
	Name: "DirectSumPreservesBothRestrictions",
	Key:  "prop_bf92c06eb698d68f",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V K:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_restriction(R, J, T, U)",
			"site_restriction(R, J, V, K)",
		},
		Conclusion: "site_restriction(R, J, site_direct_sum(R, J, T, V), site_direct_sum(R, J, U, K))",
		// A label of a direct sum pairs a summand tag with a label of that summand. A local matrix M of
		// the first summand acts on the sum as the block matrix: M on the first block, the identity on
		// the second, and nothing across. A word updated at one site replaces its label there.
		Abbrev: Abbrev{
			{Name: "blockMatrix", Text: "λR:ring_ops(A). " +
				"λM:((num → num) → (num → num) → A). " +
				"λa b:(num → num). " +
				"    COND(«tag»(a) = «tag»(b), " +
				"        COND(«tag»(a) = number_label(0), " +
				"            M(«payload»(a), «payload»(b)), " +
				"            COND(«payload»(a) = «payload»(b), R.one, R.zero)), " +
				"        R.zero)"},
			{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			labelCases := DirectSumLabels.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			recognizedTag := DirectSumLabelTags.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			tagTests := DirectSumCoefficientByTags.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			sumOverFirstBlock := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀s:B. ∀f:((num → num) → A).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, V)",
					"s ∈ J",
					"∀w:(num → num). f(w) ∈ R.carrier",
					"∀w:(num → num). «tag»(w) ≠ number_label(0) ⇒ f(w) = R.zero",
				},
				Conclusion: "module_sum(R.add, R.zero, site_direct_sum(R, J, T, V).labels(s), f) = " +
					"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). f(label_pair(number_label(0), u)))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				f *Arrow[Fun[Nat, Nat], A],
				onT, onV, active, inCarrier, offFirstVanishes Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				zero := a.TermAs[Fun[Nat, Nat]]("number_label(0)")
				tagFirst := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
					"λu:(num → num). label_pair(number_label(0), u)")
				labelsT := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
				firstBlock := a.TermAs[Set[Fun[Nat, Nat]]](
					"image(λu:(num → num). label_pair(number_label(0), u), T.labels(s))")
				sumLabels := a.TermAs[Set[Fun[Nat, Nat]]]("site_direct_sum(R, J, T, V).labels(s)")
				firstByTag := a.Have(
					"a label of the sum lies in the first block exactly when its tag is zero",
					Statement{
						Binders:    "∀w:(num → num).",
						Hypotheses: []string{"w ∈ site_direct_sum(R, J, T, V).labels(s)"},
						Conclusion: "w ∈ image(λu:(num → num). label_pair(number_label(0), u), T.labels(s)) ⇔ " +
							"«tag»(w) = number_label(0)",
					},
					Derive(func(b *Argument) {
						w := b.FixAs[Fun[Nat, Nat]]("w")
						labelled := b.Assume()
						b.Show(
							"a label of the sum is a tagged label of one summand",
							By(
								active,
								labelled,
								At(labelCases, ops, J, T, V, s, w),
								At(recognizedTag, ops, J, T, V, s, w),
								set_basic.InImage.At(tagFirst, labelsT, w)))
					}))
				firstBlockInSum := a.Have(
					"the first block lies among the labels of the sum",
					"image(λu:(num → num). label_pair(number_label(0), u), T.labels(s)) ⊆ "+
						"site_direct_sum(R, J, T, V).labels(s)",
					BySets(active))
				offFirstBlock := a.Have(
					"off the first block the summand vanishes",
					Statement{
						Binders: "∀w:(num → num).",
						Hypotheses: []string{
							"w ∈ site_direct_sum(R, J, T, V).labels(s)",
							"w ∉ image(λu:(num → num). label_pair(number_label(0), u), T.labels(s))",
						},
						Conclusion: "f(w) = R.zero",
					},
					Derive(func(b *Argument) {
						w := b.FixAs[Fun[Nat, Nat]]("w")
						outside := b.Assume()
						b.Show(
							"a label outside the first block has a nonzero tag",
							By(firstByTag.At(w), offFirstVanishes.At(w), outside))
					}))
				injective := a.Have(
					"tagging a label of the first summand is one-to-one",
					"injective_on(T.labels(s), λu:(num → num). label_pair(number_label(0), u))",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						sameTagged := b.Assume()
						b.Show(
							"a pair determines its halves",
							By(sameTagged, site_tensor.LabelPairInjective.At(zero, x, zero, y)))
					}))
				sumOn := a.Have(
					"the direct sum lies on the sites",
					"site_tensor_on(R, J, site_direct_sum(R, J, T, V))",
					By(onT, onV, At(site_tensor.DirectSumOn.Read(R), J, T, V)))
				toFirstBlock := a.Have(
					"the sum over the labels of the sum is the sum over the first block",
					"module_sum(R.add, R.zero, site_direct_sum(R, J, T, V).labels(s), f) = "+
						"module_sum(R.add, R.zero, image(λu:(num → num). label_pair(number_label(0), u), T.labels(s)), f)",
					By(
						At(site_tensor.OnLabelsFinite.Read(sumOn), s),
						firstBlockInSum,
						inCarrier,
						offFirstBlock,
						At(finite_sum.ModuleSumSupport.Read(comm_ring.AddMonoidOn.Read(R)), sumLabels, firstBlock, f)))
				a.Show(
					"reindex the first block by the labels of the first summand",
					By(
						toFirstBlock,
						At(site_tensor.OnLabelsFinite.Read(onT), s),
						injective,
						inCarrier,
						At(finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(R)), labelsT, tagFirst, f)))
			})
			updatedWordOn := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀J:set(B). " +
					"∀T:site_tensor(A, B). " +
					"∀s:B. " +
					"∀y:(B → num → num). " +
					"∀w:(num → num).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"s ∈ J",
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
					"w ∈ T.labels(s)",
				},
				Conclusion: "«updated»(y, s, w) ∈ indexed_functions(J, λt:B. λk:num. 0, T.labels)",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				T *Expr[SiteTensor[A, B]],
				s *Expr[B],
				y *Arrow2[B, Nat, Nat],
				w *Arrow[Nat, Nat],
				onT, active, oldLabels, newLabel Fact,
			) {
				everywhere := a.Have(
					"at every site the updated word reads a label of the tensor",
					"∀t:B. «updated»(y, s, w, t) ∈ T.labels(t)",
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						b.Cases(b.TermAs[Bool]("t = s"))
						b.When(
							"at the updated site it reads the new label",
							func(c *Argument, here Fact) {
								c.Show(
									"the new label is a label there",
									By(Normalized, here, newLabel))
							})
						b.Otherwise(
							"elsewhere it reads the old label",
							func(c *Argument, elsewhere Fact) {
								c.Show(
									"the old word reads a label there",
									By(elsewhere, oldLabels.At(t)))
							})
					}))
				outside := a.Have(
					"off the sites the updated word reads the zero label",
					"∀t:B. t ∉ J ⇒ «updated»(y, s, w, t) = λk:num. 0",
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						inactive := b.Assume()
						b.Show(
							"an inactive site is not the updated one, and there the tensor has only the zero label",
							BySets(inactive, active, onT, oldLabels.At(t), site_tensor.OnOutside.At(R, J, T, t)))
					}))
				a.Show(
					"a word reads a label at every active site and the zero label elsewhere",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(outside, everywhere))
			})
			payloadsOfUpdate := ctx.Lemma(
				"∀s:B. ∀y:(B → num → num). ∀w:(num → num). "+
					"    «payloads»(«updated»(y, s, w)) = «updated»(«payloads»(y), s, «payload»(w))",
				func(a *Argument, s *Expr[B], y *Arrow2[B, Nat, Nat], w *Arrow[Nat, Nat]) {
					a.Show(
						"compare the two words site by site",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[B]("t")
							b.Cases(b.TermAs[Bool]("t = s"))
							b.When(
								"at the updated site both read the new payload",
								func(c *Argument, here Fact) {
									c.Show(
										"read the new label",
										By(here))
								})
							b.Otherwise(
								"elsewhere both read the old payload",
								func(c *Argument, elsewhere Fact) {
									c.Show(
										"read the old label",
										By(elsewhere))
								})
						}))
				})
			updateKeepsUniformTag := ctx.Lemma(Statement{
				Binders:    "∀J:set(B). ∀s:B. ∀y:(B → num → num). ∀w:(num → num).",
				Hypotheses: []string{"«tag»(w) = «tag»(y(s))"},
				Conclusion: "(«uniformTag»(J, «updated»(y, s, w), 0) ⇔ «uniformTag»(J, y, 0)) ∧ " +
					"(«uniformTag»(J, «updated»(y, s, w), 1) ⇔ «uniformTag»(J, y, 1))",
			}, func(
				a *Argument,
				J *Expr[Set[B]],
				s *Expr[B],
				y *Arrow[B, Fun[Nat, Nat]],
				w *Arrow[Nat, Nat],
				sameTag Fact,
			) {
				sameTags := a.Have(
					"the update keeps the tag at every site",
					"∀t:B. «tag»(«updated»(y, s, w, t)) = «tag»(y(t))",
					Derive(func(b *Argument) {
						b.FixAs[B]("t")
						b.Show(
							"compare the tags letter by letter",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("k")
								c.Cases(c.TermAs[Bool]("t = s"))
								c.When(
									"at the updated site the new label has the old tag",
									func(d *Argument, here Fact) {
										d.Show(
											"the tags agree there",
											By(Normalized, here, sameTag))
									})
								c.Otherwise(
									"elsewhere the label is unchanged",
									func(d *Argument, elsewhere Fact) {
										d.Show(
											"the label is the old one",
											By(elsewhere, sameTag))
									})
							}))
					}))
				uniformBothWays := func() Action {
					return Derive(func(b *Argument) {
						b.Iff()
						b.Forward(
							"a uniform tag of the updated word is one of the word",
							func(c *Argument, uniform Fact) {
								t := c.FixAs[B]("t")
								inJ := c.Assume()
								c.Show(
									"the tag at the site is unchanged",
									By(sameTags.At(t), uniform.At(t), inJ))
							})
						b.Backward(
							"a uniform tag of the word is one of the updated word",
							func(c *Argument, uniform Fact) {
								t := c.FixAs[B]("t")
								inJ := c.Assume()
								c.Show(
									"the tag at the site is unchanged",
									By(sameTags.At(t), uniform.At(t), inJ))
							})
					})
				}
				a.Show(
					"the tag tests read the same tags",
					SplitConj(
						Case(
							"the test for the first summand's tag",
							uniformBothWays()),
						Case(
							"the test for the second summand's tag",
							uniformBothWays())))
			})
			mapCoefficientAtWord := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀T:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀y:(B → num → num).",
				Hypotheses: []string{
					"y(s) ∈ L",
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
				},
				Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
					"module_sum(R.add, R.zero, T.labels(s), λw:(num → num). M(y(s), w) * T.coeff(«updated»(y, s, w)))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				T *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], A]],
				y *Arrow[B, Fun[Nat, Nat]],
				newLabel, oldLabels Fact,
			) {
				a.Show(
					"the local map sums the matrix row against the coefficients of the updated words",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
					By(oldLabels, newLabel))
			})
			sumLabelIsTaggedPair := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
				Hypotheses: []string{
					"s ∈ J",
					"w ∈ site_direct_sum(R, J, T, V).labels(s)",
				},
				Conclusion: "label_pair(«tag»(w), «payload»(w)) = w",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				w *Arrow[Nat, Nat],
				active, labelled Fact,
			) {
				payload := a.TermAs[Fun[Nat, Nat]]("«payload»(w)")
				tagged := a.Have(
					"a label of the sum is a tagged label of one summand",
					"«payload»(w) ∈ T.labels(s) ∧ w = label_pair(number_label(0), «payload»(w)) ∨ "+
						"(«payload»(w) ∈ V.labels(s) ∧ w = label_pair(number_label(1), «payload»(w)))",
					By(active, labelled, At(labelCases, R, J, T, V, s, w)))
				a.Show(
					"in either summand the tag and the payload are the halves of the pair",
					tagged.SplitDisj(
						LeftHolds(
							"a label of the first summand",
							Given(func(b *Argument, first Fact) {
								b.Show(
									"its halves are the first tag and its payload",
									By(first, At(site_tensor.LabelPairEval, a.TermAs[Fun[Nat, Nat]]("number_label(0)"), payload)))
							})),
						RightHolds(
							"a label of the second summand",
							Given(func(b *Argument, second Fact) {
								b.Show(
									"its halves are the second tag and its payload",
									By(second, At(site_tensor.LabelPairEval, a.TermAs[Fun[Nat, Nat]]("number_label(1)"), payload)))
							}))))
			})
			firstBlockSum := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A,B). " +
					"∀s:B. " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"«uniformTag»(J, x, 0)",
					"∀w:(num → num). " +
						"    w ∈ site_direct_sum(R, J, T, V).labels(s) ∧ «tag»(w) = «tag»(x(s)) ⇒ " +
						"    site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = " +
						"    COND(«uniformTag»(J, x, 0), " +
						"        T.coeff(«updated»(«payloads»(x), s, «payload»(w))), " +
						"        COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(w))), R.zero))",
					"«tag»(x(s)) = number_label(0)",
					"s ∈ J",
				},
				Conclusion: "module_sum(R.add, " +
					"    R.zero, " +
					"    T.labels(s), " +
					"    λu:(num → num). " +
					"        «blockMatrix»(R, M, x(s), label_pair(number_label(0), u)) * " +
					"        site_direct_sum(R, J, T, V).coeff(«updated»(x, s, label_pair(number_label(0), u)))) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    T.labels(s), " +
					"    λu:(num → num). M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u)))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				firstUniform, sumCoefficient, firstTag, active Fact,
			) {
				zero := a.TermAs[Fun[Nat, Nat]]("number_label(0)")
				termwise := a.Have(
					"term by term the block matrix acts by M on the first block",
					Statement{
						Binders:    "∀u:(num → num).",
						Hypotheses: []string{"u ∈ T.labels(s)"},
						Conclusion: "«blockMatrix»(R, M, x(s), label_pair(number_label(0), u)) * " +
							"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, label_pair(number_label(0), u))) = " +
							"M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u))",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Nat, Nat]]("u")
						labelled := b.Assume()
						tagged := b.TermAs[Fun[Nat, Nat]]("label_pair(number_label(0), u)")
						halves := At(site_tensor.LabelPairEval, zero, u)
						inSum := b.Have(
							"the tagged label is a label of the sum",
							"label_pair(number_label(0), u) ∈ site_direct_sum(R, J, T, V).labels(s)",
							By(labelled, active, halves, At(labelCases, a.TermAs[RingOps[A]]("R"), J, T, V, s, tagged)))
						entry := b.Have(
							"the block matrix entry is the entry of M",
							"«blockMatrix»(R, M, x(s), label_pair(number_label(0), u)) = M(«payload»(x(s)), u)",
							By(firstTag, halves))
						coefficient := b.Have(
							"the coefficient of the sum is the coefficient of the first summand",
							"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, label_pair(number_label(0), u))) = "+
								"T.coeff(«updated»(«payloads»(x), s, u))",
							By(sumCoefficient.At(tagged), firstUniform, firstTag, inSum, halves))
						b.Show(
							"multiply the entry by the coefficient",
							By(entry, coefficient))
					}))
				a.Show(
					"sum the terms over the labels of the first summand",
					By(
						termwise,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[A]]("R.add"),
							a.TermAs[A]("R.zero"),
							a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
							a.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). "+
									"    «blockMatrix»(R, M, x(s), label_pair(number_label(0), u)) * "+
									"    site_direct_sum(R, J, T, V).coeff(«updated»(x, s, label_pair(number_label(0), u)))"),
							a.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u))"))))
			})
			mappedFirstSummandCoefficient := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀T:site_tensor(A,B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"∀t:B. t ≠ s ⇒ site_map(R, s, L, M, T).labels(t) = T.labels(t)",
					"∀t:B. «payload»(x(t)) ∈ site_map(R, s, L, M, T).labels(t)",
				},
				Conclusion: "site_map(R, s, L, M, T).coeff(«payloads»(x)) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    T.labels(s), " +
					"    λu:(num → num). M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u)))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				T *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				unchangedLabels, payloadLabels Fact,
			) {
				outputLabels := a.Have(
					"at the mapped site the labels are the output labels",
					"site_map(R, s, L, M, T).labels(s) = L",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
					Arith(),
					TrivialNormalized())
				atSite := a.Have(
					"the payload at the mapped site is an output label",
					"«payload»(x(s)) ∈ L",
					By(payloadLabels.At(s), outputLabels))
				elsewhere := a.Have(
					"elsewhere the payload is a label of the tensor",
					"∀t:B. t ≠ s ⇒ «payload»(x(t)) ∈ T.labels(t)",
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						other := b.Assume()
						b.Show(
							"the local map keeps the labels there",
							By(payloadLabels.At(t), unchangedLabels.At(t), other))
					}))
				a.Show(
					"read the coefficient of the local map at the payloads",
					By(
						atSite,
						elsewhere,
						At(
							ctx.AtTypeVars(mapCoefficientAtWord, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							R,
							T,
							s,
							L,
							M,
							a.TermAs[Fun2[B, Nat, Nat]]("«payloads»(x)"))))
			})
			offDiagonalSecondBlock := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A,B). " +
					"∀s:B. " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num). " +
					"∀w:(num → num).",
				Hypotheses: []string{
					"site_tensor_on(R, J, site_direct_sum(R, J, T, V))",
					"«tag»(x(s)) ≠ number_label(0)",
					"label_pair(«tag»(x(s)), «payload»(x(s))) = x(s)",
					"s ∈ J",
					"w ∈ site_direct_sum(R, J, T, V).labels(s)",
					"w ≠ x(s)",
				},
				Conclusion: "«blockMatrix»(R, M, x(s), w) * " +
					"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = " +
					"R.zero",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				w *Arrow[Nat, Nat],
				sumOn, secondTag, xIsPair, active, labelled, notX Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				noEntry := a.Have(
					"off the diagonal the identity block has no entry",
					"«blockMatrix»(R, M, x(s), w) = R.zero",
					Derive(func(b *Argument) {
						b.Cases(b.TermAs[Bool]("«tag»(w) = «tag»(x(s))"))
						b.When(
							"with the same tag the payloads differ",
							func(c *Argument, sameTag Fact) {
								wIsPair := c.Have(
									"the label is the pair of its tag and payload",
									"label_pair(«tag»(w), «payload»(w)) = w",
									By(
										active,
										labelled,
										At(
											ctx.AtTypeVars(sumLabelIsTaggedPair, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											V,
											s,
											w)))
								otherPayload := c.Have(
									"two distinct pairs with one tag differ in the payload",
									"«payload»(w) ≠ «payload»(x(s))",
									By(wIsPair, xIsPair, sameTag, notX))
								c.Show(
									"the identity block is zero off the diagonal",
									By(sameTag, otherPayload, secondTag))
							})
						b.Otherwise(
							"different tags lie in different blocks",
							func(c *Argument, otherTag Fact) {
								c.Show(
									"the block matrix is zero across the blocks",
									By(otherTag))
							})
					}))
				a.Show(
					"a zero entry kills the term",
					noEntry.Rw(),
					By(
						sumOn,
						At(
							site_tensor.OnCoeffIn.Read(R),
							J,
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)"),
							a.TermAs[Fun2[B, Nat, Nat]]("«updated»(x, s, w)")),
						At(
							comm_ring.MulLeftZeroOn.Read(R),
							a.TermAs[A]("site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w))"))))
			})
			secondBlockDiagonalTerm := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A,B). " +
					"∀s:B. " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"¬«uniformTag»(J, x, 0)",
					"«uniformTag»(J, x, 1)",
					"∀w:(num → num). " +
						"    w ∈ site_direct_sum(R, J, T, V).labels(s) ∧ «tag»(w) = «tag»(x(s)) ⇒ " +
						"    site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = " +
						"    COND(«uniformTag»(J, x, 0), " +
						"        T.coeff(«updated»(«payloads»(x), s, «payload»(w))), " +
						"        COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(w))), R.zero))",
					"«tag»(x(s)) ≠ number_label(0)",
					"x(s) ∈ site_direct_sum(R, J, T, V).labels(s)",
					"site_tensor_on(R, J, V)",
				},
				Conclusion: "«blockMatrix»(R, M, x(s), x(s)) * " +
					"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, x(s))) = " +
					"V.coeff(«payloads»(x))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				notFirst, secondUniform, sumCoefficient, secondTag, labelled, onV Fact,
			) {
				unitEntry := a.Have(
					"on the diagonal of the second block the entry is one",
					"«blockMatrix»(R, M, x(s), x(s)) = R.one",
					By(secondTag))
				ownLabel := a.Have(
					"updating the payloads at s by their own label changes nothing",
					"«updated»(«payloads»(x), s, «payload»(x(s))) = «payloads»(x)",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[B]("t")
						b.Cases(b.TermAs[Bool]("t = s"))
						b.When(
							"at s the label is its own",
							func(c *Argument, here Fact) {
								c.Show(
									"read the label at s",
									By(here))
							})
						b.Otherwise(
							"elsewhere nothing is updated",
							func(c *Argument, elsewhere Fact) {
								c.Show(
									"read the old label",
									By(elsewhere))
							})
					}))
				testsAtX := a.Have(
					"read the coefficient of the sum by the tag tests",
					"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, x(s))) = "+
						"COND(«uniformTag»(J, x, 0), "+
						"    T.coeff(«updated»(«payloads»(x), s, «payload»(x(s)))), "+
						"    COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(x(s)))), R.zero))",
					By(sumCoefficient.At(a.TermAs[Fun[Nat, Nat]]("x(s)")), labelled))
				coefficient := a.Have(
					"the word has the second tag, so the sum reads the second summand",
					"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, x(s))) = V.coeff(«payloads»(x))",
					testsAtX.Rw(),
					ownLabel.Rw(),
					By(notFirst, secondUniform))
				a.Show(
					"the unit entry keeps the coefficient",
					By(
						unitEntry,
						coefficient,
						onV,
						At(site_tensor.OnCoeffIn.Read(R), J, V, a.TermAs[Fun2[B, Nat, Nat]]("«payloads»(x)")),
						At(ring.OneMulOn.Read(comm_ring.RingOn.Read(R)), a.TermAs[A]("V.coeff(«payloads»(x))"))))
			})
			mixedTagTermsVanish := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A,B). " +
					"∀s:B. " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num). " +
					"∀w:(num → num).",
				Hypotheses: []string{
					"¬«uniformTag»(J, x, 0)",
					"¬«uniformTag»(J, x, 1)",
					"∀a b:(num → num). «blockMatrix»(R, M, a, b) ∈ R.carrier",
					"∀w:(num → num). " +
						"    «tag»(w) ≠ «tag»(x(s)) ⇒ " +
						"    «blockMatrix»(R, M, x(s), w) * site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = R.zero",
					"∀w:(num → num). " +
						"    w ∈ site_direct_sum(R, J, T, V).labels(s) ∧ «tag»(w) = «tag»(x(s)) ⇒ " +
						"    site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = " +
						"    COND(«uniformTag»(J, x, 0), " +
						"        T.coeff(«updated»(«payloads»(x), s, «payload»(w))), " +
						"        COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(w))), R.zero))",
					"w ∈ site_direct_sum(R, J, T, V).labels(s)",
				},
				Conclusion: "«blockMatrix»(R, M, x(s), w) * " +
					"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = " +
					"R.zero",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				w *Arrow[Nat, Nat],
				notFirst, notSecond, entriesIn, acrossBlocks, sumCoefficient, labelled Fact,
			) {
				a.Cases(a.TermAs[Bool]("«tag»(w) = «tag»(x(s))"))
				a.When(
					"with the tag of x(s) the updated word still has mixed tags",
					func(b *Argument, sameTag Fact) {
						byTests := b.Have(
							"the sum reads the coefficient of the updated word by the tag tests of the word",
							"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = "+
								"COND(«uniformTag»(J, x, 0), "+
								"    T.coeff(«updated»(«payloads»(x), s, «payload»(w))), "+
								"    COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(w))), R.zero))",
							By(sumCoefficient.At(w), labelled, sameTag))
						noCoefficient := b.Have(
							"neither tag test holds, so the sum has no coefficient there",
							"site_direct_sum(R, J, T, V).coeff(«updated»(x, s, w)) = R.zero",
							byTests.Rw(),
							By(notFirst, notSecond))
						b.Show(
							"a zero coefficient kills the term",
							noCoefficient.Rw(),
							By(
								entriesIn.At(b.TermAs[Fun[Nat, Nat]]("x(s)"), w),
								At(comm_ring.MulRightZeroOn.Read(R), b.TermAs[A]("«blockMatrix»(R, M, x(s), w)"))))
					})
				a.Otherwise(
					"with another tag the term lies across the blocks",
					func(b *Argument, otherTag Fact) {
						b.Show(
							"the block matrix is zero across the blocks",
							By(acrossBlocks.At(w), otherTag))
					})
			})
			mapKeepsOtherLabels := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀T:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀t:B.",
				Hypotheses: []string{"t ≠ s"},
				Conclusion: "site_map(R, s, L, M, T).labels(t) = T.labels(t)",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				T *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				t *Expr[B],
				other Fact,
			) {
				a.Show(
					"a local map replaces the labels at its own site alone",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
					By(other))
			})
			blockEntriesIn := ctx.Lemma(Statement{
				Binders:    "∀R:comm_ring_on(A). ∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{"∀a b:(num → num). M(a, b) ∈ R.carrier"},
				Conclusion: "∀a b:(num → num). «blockMatrix»(R, M, a, b) ∈ R.carrier",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				entriesM Fact,
			) {
				a.Show(
					"its entries are entries of M, one or zero",
					a.ForEach(func(x *Expr[Fun[Nat, Nat]]) Action {
						return a.ForEach(func(y *Expr[Fun[Nat, Nat]]) Action {
							return By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R), entriesM)
						})
					}))
			})
			liftedLabels := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{"s ∈ J"},
				Conclusion: "«lifted».labels = «mappedSum».labels",
				Abbrev: Abbrev{
					{Name: "sum", Text: "site_direct_sum(R, J, T, V)"},
					{Name: "mappedSum", Text: "site_direct_sum(R, J, site_map(R, s, L, M, T), V)"},
					{Name: "lifted", Text: "site_map(R, s, «mappedSum».labels(s), «blockMatrix»(R, M), «sum»)"},
				},
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				active Fact,
			) {
				a.Show(
					"compare the labels site by site",
					Funext(),
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						b.Cases(b.TermAs[Bool]("t = s"))
						b.When(
							"at s the lifted map takes the labels of the mapped sum",
							func(c *Argument, here Fact) {
								c.Show(
									"the output labels of the lifted map are those of the mapped sum",
									Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
									here.Rw(),
									By(active))
							})
						b.Otherwise(
							"elsewhere both keep the labels of the sum",
							func(c *Argument, other Fact) {
								unchanged := c.Have(
									"away from s the mapped summand has the labels of the summand",
									"«mappedSum».labels(t) = «sum».labels(t)",
									Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
									Derive(func(d *Argument) {
										keeps := At(
											ctx.AtTypeVars(mapKeepsOtherLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, T, s, L, M, t)
										d.Cases(d.TermAs[Bool]("t ∈ J"))
										d.When(
											"on an active site",
											func(e *Argument, inJ Fact) {
												e.Show(
													"the first summand keeps its labels there",
													By(inJ, other, keeps))
											})
										d.Otherwise(
											"off the sites",
											func(e *Argument, outJ Fact) {
												e.Show(
													"the sum has the zero label there",
													By(outJ, other, keeps))
											})
									}))
								c.Show(
									"the lifted map keeps the labels there",
									Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
									By(other, unchanged))
							})
					}))
			})
			liftedCoefficientAtWord := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀x:(B → num → num).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, V)",
					"s ∈ J",
					"finite(L)",
					"∀a b:(num → num). M(a, b) ∈ R.carrier",
					"x ∈ indexed_functions(J, λt:B. λk:num. 0, «mappedSum».labels)",
				},
				Conclusion: "«lifted».coeff(x) = «mappedSum».coeff(x)",
				Abbrev: Abbrev{
					{Name: "sum", Text: "site_direct_sum(R, J, T, V)"},
					{Name: "mappedSum", Text: "site_direct_sum(R, J, site_map(R, s, L, M, T), V)"},
					{Name: "lifted", Text: "site_map(R, s, «mappedSum».labels(s), «blockMatrix»(R, M), «sum»)"},
					{Name: "term", Text: "λw:(num → num). " +
						"    «blockMatrix»(R, M, x(s), w) * «sum».coeff(«updated»(x, s, w))"},
				},
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				x *Expr[Fun2[B, Nat, Nat]],
				onT, onV, active, finiteL, entriesM, isWord Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				mapped := a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)")
				sum := a.TermAs[SiteTensor[A, B]]("«sum»")
				mappedSum := a.TermAs[SiteTensor[A, B]]("«mappedSum»")
				sumLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«sum».labels(s)")
				term := a.TermAs[Fun[Fun[Nat, Nat], A]]("«term»")
				xs := a.TermAs[Fun[Nat, Nat]]("x(s)")
				sumMonoid := comm_ring.AddMonoidOn.Read(R)
				mappedOn := a.Have(
					"the local map keeps the first summand on the sites",
					"site_tensor_on(R, J, site_map(R, s, L, M, T))",
					By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
				sumOn := a.Have(
					"the direct sum lies on the sites",
					"site_tensor_on(R, J, «sum»)",
					By(onT, onV, At(site_tensor.DirectSumOn.Read(R), J, T, V)))
				mappedSumOn := a.Have(
					"the direct sum with the mapped summand lies on the sites",
					"site_tensor_on(R, J, «mappedSum»)",
					By(mappedOn, onV, At(site_tensor.DirectSumOn.Read(R), J, mapped, V)))
				entriesIn := a.Have(
					"the block matrix takes values in the ring",
					"∀a b:(num → num). «blockMatrix»(R, M, a, b) ∈ R.carrier",
					By(R, entriesM, At(ctx.AtTypeVars(blockEntriesIn, TypeBinder.BindA[A]()), ops, M)))
				wordLabels := a.Have(
					"the word reads a label of the mapped sum at every site",
					"∀t:B. x(t) ∈ «mappedSum».labels(t)",
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						b.Show(
							"a word reads a label at every site",
							By(
								mappedSumOn,
								isWord,
								At(
									WordLabelAtSite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									mappedSum,
									x,
									t)))
					}))
				sameLabels := a.Have(
					"the lifted map and the mapped sum have the same labels",
					"«lifted».labels = «mappedSum».labels",
					By(
						active,
						At(
							ctx.AtTypeVars(liftedLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, T, V, s, L, M)))
				otherLabels := a.Have(
					"away from s the word reads labels of the sum",
					"∀t:B. t ≠ s ⇒ x(t) ∈ «sum».labels(t)",
					Derive(func(b *Argument) {
						t := b.FixAs[B]("t")
						other := b.Assume()
						liftKeeps := At(
							ctx.AtTypeVars(mapKeepsOtherLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops,
							sum,
							s,
							a.TermAs[Set[Fun[Nat, Nat]]]("«mappedSum».labels(s)"),
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«blockMatrix»(R, M)"),
							t)
						b.Show(
							"the lifted map keeps the labels of the sum there",
							By(wordLabels.At(t), liftKeeps, other, sameLabels))
					}))
				liftedCoefficient := a.Have(
					"the lifted map sums the block matrix row against the sum",
					"«lifted».coeff(x) = module_sum(R.add, R.zero, «sum».labels(s), «term»)",
					By(
						wordLabels.At(s),
						otherLabels,
						At(ctx.AtTypeVars(mapCoefficientAtWord, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops, sum, s, a.TermAs[Set[Fun[Nat, Nat]]]("«mappedSum».labels(s)"),
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«blockMatrix»(R, M)"), x)))
				mappedSumCoefficient := a.Have(
					"the mapped sum reads its coefficient by the tag tests",
					"«mappedSum».coeff(x) = "+
						"COND(«uniformTag»(J, x, 0), "+
						"    site_map(R, s, L, M, T).coeff(«payloads»(x)), "+
						"    COND(«uniformTag»(J, x, 1), V.coeff(«payloads»(x)), R.zero))",
					By(isWord, At(tagTests, ops, J, mapped, V, x)))
				termsIn := a.Have(
					"every term lies in the ring",
					"∀w:(num → num). «term»(w) ∈ R.carrier",
					Derive(func(b *Argument) {
						w := b.FixAs[Fun[Nat, Nat]]("w")
						b.Show(
							"a product of an entry and a coefficient",
							By(
								sumOn,
								entriesIn.At(xs, w),
								At(site_tensor.OnCoeffIn.Read(R), J, sum, b.TermAs[Fun2[B, Nat, Nat]]("«updated»(x, s, w)")),
								At(comm_ring.MulIn.Read(R),
									b.TermAs[A]("«blockMatrix»(R, M, x(s), w)"),
									b.TermAs[A]("«sum».coeff(«updated»(x, s, w))"))))
					}))
				acrossBlocks := a.Have(
					"a term across the blocks vanishes",
					"∀w:(num → num). «tag»(w) ≠ «tag»(x(s)) ⇒ «term»(w) = R.zero",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("w")
						otherTag := b.Assume()
						noEntry := b.Have(
							"the block matrix is zero across the blocks",
							"«blockMatrix»(R, M, x(s), w) = R.zero",
							By(otherTag))
						b.Show(
							"a zero entry kills the term",
							noEntry.Rw(),
							By(
								sumOn,
								At(site_tensor.OnCoeffIn.Read(R), J, sum, b.TermAs[Fun2[B, Nat, Nat]]("«updated»(x, s, w)")),
								At(comm_ring.MulLeftZeroOn.Read(R), b.TermAs[A]("«sum».coeff(«updated»(x, s, w))"))))
					}))
				finiteLabels := a.Have(
					"the sum has finitely many labels at s",
					"finite(«sum».labels(s))",
					By(At(site_tensor.OnLabelsFinite.Read(sumOn), s)))
				sumCoefficient := a.Have(
					"updating the word at s by a label of the same tag keeps the tag tests",
					Statement{
						Binders: "∀w:(num → num).",
						Hypotheses: []string{
							"w ∈ «sum».labels(s)",
							"«tag»(w) = «tag»(x(s))",
						},
						Conclusion: "«sum».coeff(«updated»(x, s, w)) = " +
							"COND(«uniformTag»(J, x, 0), " +
							"    T.coeff(«updated»(«payloads»(x), s, «payload»(w))), " +
							"    COND(«uniformTag»(J, x, 1), V.coeff(«updated»(«payloads»(x), s, «payload»(w))), R.zero))",
					},
					Derive(func(b *Argument) {
						w := b.FixAs[Fun[Nat, Nat]]("w")
						labelledSameTag := b.Assume()
						updated := b.TermAs[Fun2[B, Nat, Nat]]("«updated»(x, s, w)")
						byTests := b.Have(
							"the sum reads the coefficient of the updated word by its tag tests",
							"«sum».coeff(«updated»(x, s, w)) = "+
								"COND(«uniformTag»(J, «updated»(x, s, w), 0), "+
								"    T.coeff(«payloads»(«updated»(x, s, w))), "+
								"    COND(«uniformTag»(J, «updated»(x, s, w), 1), "+
								"        V.coeff(«payloads»(«updated»(x, s, w))), "+
								"        R.zero))",
							By(
								labelledSameTag,
								At(
									ctx.AtTypeVars(updatedWordOn, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, sum, s, x, w),
								sumOn,
								active,
								otherLabels,
								At(tagTests, ops, J, T, V, updated)))
						keeps := b.Conjuncts(
							GroupPremises(
								labelledSameTag, At(ctx.AtTypeVars(updateKeepsUniformTag, TypeBinder.BindB[B]()), J, s, x, w)),
							"the update keeps the test for the first tag",
							"the update keeps the test for the second tag")
						b.Show(
							"rewrite the tag tests and the payloads of the updated word",
							byTests.Rw(),
							keeps[0].Rw(),
							keeps[1].Rw(),
							Cite(ctx.AtTypeVars(payloadsOfUpdate, TypeBinder.BindB[B]())))
					}))
				a.Cases(a.TermAs[Bool]("«uniformTag»(J, x, 0)"))
				a.When(
					"a word of the first summand: the block matrix acts by M",
					func(b *Argument, firstUniform Fact) {
						firstTag := b.Have(
							"the word carries the first tag at s",
							"«tag»(x(s)) = number_label(0)",
							By(firstUniform.At(s), active))
						offFirst := b.Have(
							"off the first block the terms vanish",
							"∀w:(num → num). «tag»(w) ≠ number_label(0) ⇒ «term»(w) = R.zero",
							Derive(func(c *Argument) {
								w := c.FixAs[Fun[Nat, Nat]]("w")
								otherTag := c.Assume()
								c.Show(
									"such a term lies across the blocks",
									By(acrossBlocks.At(w), firstTag, otherTag))
							}))
						toFirstSummand := b.Have(
							"the row sum runs over the first block",
							"module_sum(R.add, R.zero, «sum».labels(s), «term») = "+
								"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). «term»(label_pair(number_label(0), u)))",
							By(
								R,
								onT,
								onV,
								active,
								termsIn,
								offFirst,
								At(
									ctx.AtTypeVars(sumOverFirstBlock, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									T,
									V,
									s,
									term)))
						firstBlock := b.Have(
							"on the first block the block matrix is M",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    T.labels(s), "+
								"    λu:(num → num). «term»(label_pair(number_label(0), u))) = "+
								"module_sum(R.add, "+
								"    R.zero, "+
								"    T.labels(s), "+
								"    λu:(num → num). M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u)))",
							By(
								R,
								firstUniform,
								sumCoefficient,
								firstTag,
								active,
								At(
									ctx.AtTypeVars(firstBlockSum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									T,
									V,
									s,
									M,
									x)))
						payloadLabels := b.Have(
							"the payloads of the word read labels of the mapped summand",
							"∀t:B. «payload»(x(t)) ∈ site_map(R, s, L, M, T).labels(t)",
							By(
								mappedOn,
								isWord,
								firstUniform,
								At(
									FirstSummandPayloads.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									mapped,
									V,
									x)))
						mappedCoefficient := b.Have(
							"the mapped summand sums M against the summand at the payloads",
							"site_map(R, s, L, M, T).coeff(«payloads»(x)) = "+
								"module_sum(R.add, "+
								"    R.zero, "+
								"    T.labels(s), "+
								"    λu:(num → num). M(«payload»(x(s)), u) * T.coeff(«updated»(«payloads»(x), s, u)))",
							By(
								At(
									ctx.AtTypeVars(mapKeepsOtherLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, T, s, L, M),
								payloadLabels,
								At(
									ctx.AtTypeVars(mappedFirstSummandCoefficient, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									T,
									s,
									L,
									M,
									x)))
						b.Show(
							"both sides are the same row sum",
							By(
								firstUniform,
								mappedSumCoefficient,
								mappedCoefficient,
								liftedCoefficient,
								firstBlock,
								toFirstSummand))
					})
				a.Otherwise(
					"not a word of the first summand",
					func(b *Argument, notFirst Fact) {
						b.Cases(b.TermAs[Bool]("«uniformTag»(J, x, 1)"))
						b.When(
							"a word of the second summand: the identity block keeps one term",
							func(c *Argument, secondUniform Fact) {
								secondTag := c.Have(
									"the word carries the second tag at s",
									"«tag»(x(s)) = number_label(1)",
									By(secondUniform.At(s), active))
								notFirstTag := c.Have(
									"the second tag is not the first",
									"«tag»(x(s)) ≠ number_label(0)",
									By(secondTag, SummandTagsDistinct))
								xIsPair := c.Have(
									"the label at s is the pair of its tag and payload",
									"label_pair(«tag»(x(s)), «payload»(x(s))) = x(s)",
									By(
										active,
										wordLabels.At(s),
										At(
											ctx.AtTypeVars(sumLabelIsTaggedPair, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											mapped,
											V,
											s,
											xs)))
								xsLabelled := c.Have(
									"the label at s is a label of the sum",
									"x(s) ∈ «sum».labels(s)",
									By(
										active,
										At(SecondSummandPayloads.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops, J, mapped, V, x, s),
										onV,
										isWord,
										secondUniform,
										xIsPair,
										secondTag,
										At(labelCases, ops, J, T, V, s, xs)))
								offDiagonal := c.Have(
									"every other term vanishes",
									"∀w:(num → num). w ∈ «sum».labels(s) ∧ w ≠ x(s) ⇒ «term»(w) = R.zero",
									By(
										R,
										sumOn,
										notFirstTag,
										xIsPair,
										active,
										At(
											ctx.AtTypeVars(offDiagonalSecondBlock, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											V,
											s,
											M,
											x)))
								oneTerm := c.Have(
									"the row sum is its term at x(s)",
									"module_sum(R.add, R.zero, «sum».labels(s), «term») = «term»(x(s))",
									By(
										finiteLabels,
										xsLabelled,
										termsIn,
										offDiagonal,
										At(finite_sum.ModuleSumAtOneIndex.Read(sumMonoid), sumLabels, xs, term)))
								diagonal := c.Have(
									"the diagonal term is the coefficient of the second summand",
									"«term»(x(s)) = V.coeff(«payloads»(x))",
									By(
										R,
										notFirst,
										secondUniform,
										sumCoefficient,
										notFirstTag,
										xsLabelled,
										onV,
										At(
											ctx.AtTypeVars(secondBlockDiagonalTerm, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											V,
											s,
											M,
											x)))
								c.Show(
									"both sides are the coefficient of the second summand",
									By(Normalized, liftedCoefficient, mappedSumCoefficient, notFirst, secondUniform, oneTerm, diagonal))
							})
						b.Otherwise(
							"a word of mixed tags: both sides vanish",
							func(c *Argument, notSecond Fact) {
								mixed := c.Have(
									"every term vanishes",
									"∀w:(num → num). w ∈ «sum».labels(s) ⇒ «term»(w) = R.zero",
									By(
										R,
										notFirst,
										notSecond,
										entriesIn,
										acrossBlocks,
										sumCoefficient,
										At(
											ctx.AtTypeVars(mixedTagTermsVanish, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											V,
											s,
											M,
											x)))
								zeroSum := c.Have(
									"the row sum vanishes",
									"module_sum(R.add, R.zero, «sum».labels(s), «term») = R.zero",
									By(finiteLabels, mixed, At(finite_sum.ModuleSumIdentity.Read(sumMonoid), sumLabels, term)))
								c.Show(
									"both sides vanish",
									By(Normalized, liftedCoefficient, mappedSumCoefficient, notFirst, notSecond, zeroSum))
							})
					})
			})
			blockLiftIsMappedSum := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, V)",
					"s ∈ J",
					"finite(L)",
					"∀a b:(num → num). M(a, b) ∈ R.carrier",
				},
				Conclusion: "«lifted» = «mappedSum»",
				Abbrev: Abbrev{
					{Name: "sum", Text: "site_direct_sum(R, J, T, V)"},
					{Name: "mappedSum", Text: "site_direct_sum(R, J, site_map(R, s, L, M, T), V)"},
					{Name: "lifted", Text: "site_map(R, s, «mappedSum».labels(s), «blockMatrix»(R, M), «sum»)"},
				},
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				onT, onV, active, finiteL, entriesM Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				sum := a.TermAs[SiteTensor[A, B]]("«sum»")
				mappedOn := a.Have(
					"the local map keeps the first summand on the sites",
					"site_tensor_on(R, J, site_map(R, s, L, M, T))",
					By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
				sumOn := a.Have(
					"the direct sum lies on the sites",
					"site_tensor_on(R, J, «sum»)",
					By(onT, onV, At(site_tensor.DirectSumOn.Read(R), J, T, V)))
				mappedSumOn := a.Have(
					"the direct sum with the mapped summand lies on the sites",
					"site_tensor_on(R, J, «mappedSum»)",
					By(
						mappedOn,
						onV,
						At(site_tensor.DirectSumOn.Read(R), J, a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)"), V)))
				entriesIn := a.Have(
					"the block matrix takes values in the ring",
					"∀a b:(num → num). «blockMatrix»(R, M, a, b) ∈ R.carrier",
					By(R, entriesM, At(ctx.AtTypeVars(blockEntriesIn, TypeBinder.BindA[A]()), ops, M)))
				liftedOn := a.Have(
					"the lifted map lies on the sites",
					"site_tensor_on(R, J, «lifted»)",
					By(
						sumOn,
						active,
						At(site_tensor.OnLabelsFinite.Read(mappedSumOn), s),
						entriesIn,
						At(site_tensor.MapOn.Read(R), J, s,
							a.TermAs[Set[Fun[Nat, Nat]]]("«mappedSum».labels(s)"),
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«blockMatrix»(R, M)"),
							sum)))
				sameLabels := a.Have(
					"the two tensors have the same labels",
					"«lifted».labels = «mappedSum».labels",
					By(
						active,
						At(
							ctx.AtTypeVars(liftedLabels, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J, T, V, s, L, M)))
				sameCoefficients := a.Have(
					"the two tensors have the same coefficients",
					"«lifted».coeff = «mappedSum».coeff",
					Funext(),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun2[B, Nat, Nat]]("x")
						b.Cases(b.TermAs[Bool]("x ∈ indexed_functions(J, λt:B. λk:num. 0, «mappedSum».labels)"))
						b.When(
							"at a word of the mapped sum",
							func(c *Argument, isWord Fact) {
								c.Show(
									"compare the coefficients at the word",
									By(
										R,
										onT,
										onV,
										active,
										finiteL,
										entriesM,
										isWord,
										At(
											ctx.AtTypeVars(liftedCoefficientAtWord, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											V,
											s,
											L,
											M,
											x)))
							})
						b.Otherwise(
							"off the words both coefficients vanish",
							func(c *Argument, notWord Fact) {
								c.Show(
									"a tensor on the sites has no coefficient off its words",
									By(
										notWord,
										sameLabels,
										At(site_tensor.OnOffChoiceZero.Read(mappedSumOn), x),
										At(site_tensor.OnOffChoiceZero.Read(liftedOn), x)))
							})
					}))
				a.Show(
					"tensors with the same labels and coefficients are equal",
					By(
						sameLabels,
						sameCoefficients,
						At(
							ctx.AtTypes(ctx.Dep(site_tensor.SiteTensorData.Ext), MakeVarType("A"), MakeVarType("B")),
							a.TermAs[SiteTensor[A, B]]("«lifted»"),
							a.TermAs[SiteTensor[A, B]]("«mappedSum»"))))
			})
			localMapOnFirstSummand := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J:set(B). " +
					"∀T V:site_tensor(A, B). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, V)",
					"s ∈ J",
					"finite(L)",
					"∀a b:(num → num). M(a, b) ∈ R.carrier",
				},
				Conclusion: "site_restriction(R, " +
					"    J, " +
					"    site_direct_sum(R, J, site_map(R, s, L, M, T), V), " +
					"    site_direct_sum(R, J, T, V))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, V *Expr[SiteTensor[A, B]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				onT, onV, active, finiteL, entriesM Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)")
				outputLabels := a.TermAs[Set[Fun[Nat, Nat]]](
					"site_direct_sum(R, J, site_map(R, s, L, M, T), V).labels(s)")
				mappedOn := a.Have(
					"the local map keeps the first summand on the sites",
					"site_tensor_on(R, J, site_map(R, s, L, M, T))",
					By(onT, active, finiteL, entriesM, At(site_tensor.MapOn.Read(R), J, s, L, M, T)))
				sumOn := a.Have(
					"the direct sum lies on the sites",
					"site_tensor_on(R, J, site_direct_sum(R, J, T, V))",
					By(onT, onV, At(site_tensor.DirectSumOn.Read(R), J, T, V)))
				mappedSumOn := a.Have(
					"the direct sum with the mapped summand lies on the sites",
					"site_tensor_on(R, J, site_direct_sum(R, J, site_map(R, s, L, M, T), V))",
					By(
						mappedOn,
						onV,
						At(site_tensor.DirectSumOn.Read(R), J, a.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)"), V)))
				entriesIn := a.Have(
					"the block matrix takes values in the ring",
					"∀a b:(num → num). «blockMatrix»(R, M, a, b) ∈ R.carrier",
					By(R, entriesM, At(ctx.AtTypeVars(blockEntriesIn, TypeBinder.BindA[A]()), ops, M)))
				lifted := a.Have(
					"the block matrix acting at s is a restriction of the sum",
					"site_restriction(R, "+
						"    J, "+
						"    site_map(R, "+
						"        s, "+
						"        site_direct_sum(R, J, site_map(R, s, L, M, T), V).labels(s), "+
						"        «blockMatrix»(R, M), "+
						"        site_direct_sum(R, J, T, V)), "+
						"    site_direct_sum(R, J, T, V))",
					By(
						sumOn,
						active,
						At(site_tensor.OnLabelsFinite.Read(mappedSumOn), s),
						entriesIn,
						site_tensor.RestrictionRefl.At(ops, J, sum),
						site_tensor.RestrictionMap.At(
							ops,
							J,
							s,
							outputLabels,
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«blockMatrix»(R, M)"),
							sum,
							sum)))
				a.Show(
					"the block matrix acting at s gives the sum with the mapped summand",
					By(
						lifted,
						R,
						onT,
						onV,
						active,
						finiteL,
						entriesM,
						At(
							ctx.AtTypeVars(blockLiftIsMappedSum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops,
							J,
							T,
							V,
							s,
							L,
							M)))
			})
			restrictFirstSummand := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V:site_tensor(A, B).",
				Hypotheses: []string{
					"site_restriction(R, J, T, U)",
					"site_tensor_on(R, J, V)",
				},
				Conclusion: "site_restriction(R, J, site_direct_sum(R, J, T, V), site_direct_sum(R, J, U, V))",
				Abbrev: Abbrev{
					{Name: "localStep", Text: "λX Y:site_tensor(A, B). " +
						"∃s:B. " +
						"∃L:set(num → num). " +
						"∃M:((num → num) → (num → num) → A). " +
						"    s ∈ J ∧ finite(L) ∧ (∀a b:(num → num). M(a, b) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"},
					{Name: "liftsToSum", Text: "λX:site_tensor(A, B). " +
						"    site_tensor_on(R, J, X) ∧ " +
						"    site_restriction(R, J, site_direct_sum(R, J, X, V), site_direct_sum(R, J, U, V))"},
				},
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U, V *Expr[SiteTensor[A, B]],
				restricts, onV Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				chain := a.Have(
					"a restriction is a chain of local maps ending at the target",
					"site_tensor_on(R, J, U) ∧ reflexive_transitive_closure(«localStep», T, U)",
					By(restricts, site_tensor.SiteRestrictionDef.At(ops, J, T, U)))
				eachStep := a.Have(
					"each local map of the chain lifts to the sum",
					"∀X Y:site_tensor(A, B). «localStep»(X, Y) ∧ «liftsToSum»(Y) ⇒ «liftsToSum»(X)",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, B]]("X")
						Y := b.FixAs[SiteTensor[A, B]]("Y")
						stepAndPrior := b.Assume()
						s, L, M, local := b.Obtain3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
							"choose the site, the output labels and the matrix of the step",
							"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
								"    s ∈ J ∧ finite(L) ∧ (∀a b:(num → num). M(a, b) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)",
							By(stepAndPrior))
						mappedOn := b.Have(
							"the step stays on the sites",
							"site_tensor_on(R, J, X)",
							By(Normalized, stepAndPrior, local, At(site_tensor.MapOn.Read(R), J, s, L, M, Y)))
						stepLifts := b.Have(
							"the step acts on the first summand of the sum",
							"site_restriction(R, J, site_direct_sum(R, J, X, V), site_direct_sum(R, J, Y, V))",
							By(
								Normalized,
								R,
								stepAndPrior,
								local,
								onV,
								At(
									ctx.AtTypeVars(localMapOnFirstSummand, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									Y,
									V,
									s,
									L,
									M)))
						b.Show(
							"compose with the restriction already lifted",
							By(
								stepAndPrior,
								mappedOn,
								stepLifts,
								site_tensor.RestrictionTrans.At(
									ops,
									J,
									b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, X, V)"),
									b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, Y, V)"),
									b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)"))))
					}))
				atTarget := a.Have(
					"at the target the sum restricts to itself",
					"«liftsToSum»(U)",
					By(
						chain,
						onV,
						At(site_tensor.DirectSumOn.Read(R), J, U, V),
						site_tensor.RestrictionRefl.At(ops, J, a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)"))))
				lifted := a.Have(
					"the lifting passes back along the chain to the source",
					"«liftsToSum»(T)",
					By(
						eachStep,
						chain,
						atTarget,
						ReflexiveTransitiveClosureReflects.At(
							a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«localStep»"),
							a.TermAs[Set[SiteTensor[A, B]]]("«liftsToSum»"),
							T,
							U)))
				a.Show(
					"read the restriction of the sums",
					By(lifted))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U, V, K *Expr[SiteTensor[A, B]],
				nonempty, first, second Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				restrictFirst := ctx.AtTypeVars(restrictFirstSummand, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				firstOn := a.Have(
					"the first restriction lies on the sites",
					"site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U)",
					By(
						first,
						At(site_tensor.RestrictionOn.Read(R), J, T, U),
						site_tensor.SiteRestrictionDef.At(ops, J, T, U)))
				secondOn := a.Have(
					"the second restriction lies on the sites",
					"site_tensor_on(R, J, V) ∧ site_tensor_on(R, J, K)",
					By(
						second,
						At(site_tensor.RestrictionOn.Read(R), J, V, K),
						site_tensor.SiteRestrictionDef.At(ops, J, V, K)))
				firstSummand := a.Have(
					"restrict the first summand",
					"site_restriction(R, J, site_direct_sum(R, J, T, V), site_direct_sum(R, J, U, V))",
					By(R, first, secondOn, At(restrictFirst, ops, J, T, U, V)))
				exchange := a.Have(
					"exchange the summands",
					"site_restriction(R, J, site_direct_sum(R, J, U, V), site_direct_sum(R, J, V, U))",
					By(R, nonempty, firstOn, secondOn, DirectSumCommutativeUpToRestriction.At(ops, J, U, V)))
				secondSummand := a.Have(
					"restrict the summand now in front",
					"site_restriction(R, J, site_direct_sum(R, J, V, U), site_direct_sum(R, J, K, U))",
					By(R, second, firstOn, At(restrictFirst, ops, J, V, K, U)))
				exchangeBack := a.Have(
					"exchange the summands back",
					"site_restriction(R, J, site_direct_sum(R, J, K, U), site_direct_sum(R, J, U, K))",
					By(R, nonempty, firstOn, secondOn, DirectSumCommutativeUpToRestriction.At(ops, J, K, U)))
				afterExchange := a.Have(
					"from the exchanged sum the second restriction reaches the target",
					"site_restriction(R, J, site_direct_sum(R, J, V, U), site_direct_sum(R, J, U, K))",
					By(
						secondSummand,
						exchangeBack,
						site_tensor.RestrictionTrans.At(
							ops,
							J,
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, U)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, K, U)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, K)"))))
				fromMiddle := a.Have(
					"the sum with the first summand restricted reaches the target",
					"site_restriction(R, J, site_direct_sum(R, J, U, V), site_direct_sum(R, J, U, K))",
					By(
						exchange,
						afterExchange,
						site_tensor.RestrictionTrans.At(
							ops,
							J,
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, U)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, K)"))))
				a.Show(
					"compose with the restriction of the first summand",
					By(
						firstSummand,
						fromMiddle,
						site_tensor.RestrictionTrans.At(
							ops,
							J,
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)"),
							a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, K)"))))
			})
		}),
})}
