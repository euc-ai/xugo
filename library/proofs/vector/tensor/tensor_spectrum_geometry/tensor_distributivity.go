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

// TensorDistributivityUpToRestriction — over a commutative ring the product of a tensor with a direct
// sum and the direct sum of the two products, on a set of sites, restrict to each other: moving the
// summand tag of every label from the front of its second half to the front of the label is a
// bijection of the labels, its own inverse, and a word keeps its coefficient, the product of the
// first factor's coefficient with that of the summand its tags select.
var TensorDistributivityUpToRestriction = tensorDistributivityUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name:    "TensorDistributivityUpToRestriction",
	Key:     "prop_5ccec2e99a762783",
	Reading: "Products distribute over direct sums in both directions of tensor restriction.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"site_tensor_on(R, J, V)",
		},
		Conclusion: "site_restriction(R, " +
			"    J, " +
			"    site_product(R, T, site_direct_sum(R, J, U, V)), " +
			"    site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V))) ∧ " +
			"site_restriction(R, " +
			"    J, " +
			"    site_direct_sum(R, J, site_product(R, T, U), site_product(R, T, V)), " +
			"    site_product(R, T, site_direct_sum(R, J, U, V)))",
		// A label of a product pairs a label of each factor, at its even and its odd places; a label of a
		// direct sum pairs a summand tag with a label of that summand, the tag at the even places and the
		// payload at the odd ones. The shuffle takes the tag inside the second half of a label to the front
		// and pairs the two labels behind it; on a label tagged at the front it moves the tag back inside.
		Abbrev: Abbrev{
			{Name: "even", Text: "λw:(num → num). λk:num. w(2 * k)"},
			{Name: "odd", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
			{Name: "evens", Text: "λx:(B → num → num). λt:B. «even»(x(t))"},
			{Name: "odds", Text: "λx:(B → num → num). λt:B. «odd»(x(t))"},
			{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
			{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
				"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
			{Name: "shuffle", Text: "λw:(num → num). " +
				"    label_pair(«tag»(«odd»(w)), label_pair(«even»(w), «payload»(«odd»(w))))"},
			{Name: "shuffledWord", Text: "λJ:set(B). λy:(B → num → num). λs:B. " +
				"    COND(s ∈ J, «shuffle»(y(s)), λk:num. 0)"},
			{Name: "productOfSum", Text: "site_product(R, T, site_direct_sum(R, J, U, V))"},
			{Name: "sumOfProducts", Text: "site_direct_sum(R, " +
				"    J, " +
				"    site_product(R, T, U), " +
				"    site_product(R, T, V))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		firstTagged := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U V:site_tensor(A, B). ∀s:B. ∀t u:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"t ∈ T.labels(s)",
				"u ∈ U.labels(s)",
			},
			Conclusion: "label_pair(t, label_pair(number_label(0), u)) ∈ «productOfSum».labels(s) ∧ " +
				"label_pair(number_label(0), label_pair(t, u)) ∈ «sumOfProducts».labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			t, u *Arrow[Nat, Nat],
			_, _, _ Fact,
		) {
			a.Show(
				"a label of T paired with a label of U tagged first lies in both, the tag in either place",
				Simp(
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteDirectSumDef),
					Fwd(site_tensor.SiteLabelsDef)),
				SetTacMembership())
		})

		secondTagged := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U V:site_tensor(A, B). ∀s:B. ∀t v:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"t ∈ T.labels(s)",
				"v ∈ V.labels(s)",
			},
			Conclusion: "label_pair(t, label_pair(number_label(1), v)) ∈ «productOfSum».labels(s) ∧ " +
				"label_pair(number_label(1), label_pair(t, v)) ∈ «sumOfProducts».labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			t, v *Arrow[Nat, Nat],
			_, _, _ Fact,
		) {
			a.Show(
				"a label of T paired with a label of V tagged second lies in both, the tag in either place",
				Simp(
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteDirectSumDef),
					Fwd(site_tensor.SiteLabelsDef)),
				SetTacMembership())
		})

		shuffleForward := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"w ∈ «productOfSum».labels(s)",
			},
			Conclusion: "«shuffle»(w) ∈ «sumOfProducts».labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			active, labelled Fact,
		) {
			halves := a.Have(
				"the label pairs a label of T with a label of the sum",
				"«even»(w) ∈ T.labels(s) ∧ "+
					"«odd»(w) ∈ site_direct_sum(R, J, U, V).labels(s) ∧ "+
					"label_pair(«even»(w), «odd»(w)) = w",
				By(
					labelled,
					ProductLabelHalves.At(R, T, a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)"), s, w)))
			summands := a.Have(
				"the label of the sum tags a label of U or of V",
				"«payload»(«odd»(w)) ∈ U.labels(s) ∧ "+
					"«odd»(w) = label_pair(number_label(0), «payload»(«odd»(w))) ∨ "+
					"(«payload»(«odd»(w)) ∈ V.labels(s) ∧ «odd»(w) = label_pair(number_label(1), «payload»(«odd»(w))))",
				By(active, halves, DirectSumLabels.At(R, J, U, V, s, a.TermAs[Fun[Nat, Nat]]("«odd»(w)"))))
			// A label written as an explicit pair: shuffle it and read where its tag went.
			shuffleBlock := func(b *Argument, t, u Term, pairing Fact, tagged *GoalStackNode) {
				parts := b.Conjuncts(
					pairing,
					"the first label is a label of T",
					"the payload is a label of its summand",
					"the label pairs them with the tag between")
				b.Show(
					"the shuffle moves the tag to the front",
					parts[2].Rw(),
					Simp(Fwd(site_tensor.LabelPairEval)),
					By(
						active,
						parts[0],
						parts[1],
						At(ctx.AtTypeVars(tagged, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, J, T, U, V, s, t, u)))
			}
			a.Do(summands.SplitDisj(
				LeftHolds(
					"the second half is a label of U tagged first",
					Given(func(b *Argument, first Fact) {
						t, u, pairing := b.Obtain2(
							"write the label as a label of T paired with the first tag over a label of U",
							"∃t u:(num → num). "+
								"    t ∈ T.labels(s) ∧ u ∈ U.labels(s) ∧ w = label_pair(t, label_pair(number_label(0), u))",
							By(halves, first))
						shuffleBlock(b, t, u, pairing, firstTagged)
					})),
				RightHolds(
					"the second half is a label of V tagged second",
					Given(func(b *Argument, second Fact) {
						t, v, pairing := b.Obtain2(
							"write the label as a label of T paired with the second tag over a label of V",
							"∃t v:(num → num). "+
								"    t ∈ T.labels(s) ∧ v ∈ V.labels(s) ∧ w = label_pair(t, label_pair(number_label(1), v))",
							By(halves, second))
						shuffleBlock(b, t, v, pairing, secondTagged)
					}))))
		})

		shuffleBack := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{
				"s ∈ J",
				"w ∈ «sumOfProducts».labels(s)",
			},
			Conclusion: "«shuffle»(w) ∈ «productOfSum».labels(s) ∧ «shuffle»(«shuffle»(w)) = w",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			active, labelled Fact,
		) {
			payload := a.TermAs[Fun[Nat, Nat]]("«payload»(w)")
			summands := a.Have(
				"the label tags a label of the first product or of the second",
				"«payload»(w) ∈ site_product(R, T, U).labels(s) ∧ "+
					"w = label_pair(number_label(0), «payload»(w)) ∨ "+
					"(«payload»(w) ∈ site_product(R, T, V).labels(s) ∧ w = label_pair(number_label(1), «payload»(w)))",
				By(
					active,
					labelled,
					DirectSumLabels.At(
						R,
						J,
						a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"),
						a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)"),
						s,
						w)))
			// A label written as an explicit tagged pair: shuffle it back, and shuffle again.
			shuffleBlock := func(b *Argument, t, u Term, pairing Fact, tagged *GoalStackNode) {
				parts := b.Conjuncts(
					pairing,
					"the first label is a label of T",
					"the payload is a label of its summand",
					"the label tags their pair")
				b.Show(
					"the shuffle moves the tag back between the two labels, and moving it again restores the label",
					parts[2].Rw(),
					Simp(Fwd(site_tensor.LabelPairEval)),
					By(
						active,
						parts[0],
						parts[1],
						At(ctx.AtTypeVars(tagged, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, J, T, U, V, s, t, u)))
			}
			a.Do(summands.SplitDisj(
				LeftHolds(
					"a label of the first product tagged first",
					Given(func(b *Argument, first Fact) {
						halves := b.Have(
							"its payload pairs a label of T with a label of U",
							"«even»(«payload»(w)) ∈ T.labels(s) ∧ "+
								"«odd»(«payload»(w)) ∈ U.labels(s) ∧ "+
								"label_pair(«even»(«payload»(w)), «odd»(«payload»(w))) = «payload»(w)",
							By(first, ProductLabelHalves.At(R, T, U, s, payload)))
						t, u, pairing := b.Obtain2(
							"write the label as the first tag over a pair of a label of T and a label of U",
							"∃t u:(num → num). "+
								"    t ∈ T.labels(s) ∧ u ∈ U.labels(s) ∧ w = label_pair(number_label(0), label_pair(t, u))",
							By(first, halves))
						shuffleBlock(b, t, u, pairing, firstTagged)
					})),
				RightHolds(
					"a label of the second product tagged second",
					Given(func(b *Argument, second Fact) {
						halves := b.Have(
							"its payload pairs a label of T with a label of V",
							"«even»(«payload»(w)) ∈ T.labels(s) ∧ "+
								"«odd»(«payload»(w)) ∈ V.labels(s) ∧ "+
								"label_pair(«even»(«payload»(w)), «odd»(«payload»(w))) = «payload»(w)",
							By(second, ProductLabelHalves.At(R, T, V, s, payload)))
						t, v, pairing := b.Obtain2(
							"write the label as the second tag over a pair of a label of T and a label of V",
							"∃t v:(num → num). "+
								"    t ∈ T.labels(s) ∧ v ∈ V.labels(s) ∧ w = label_pair(number_label(1), label_pair(t, v))",
							By(second, halves))
						shuffleBlock(b, t, v, pairing, secondTagged)
					}))))
		})

		shuffleHalves := ctx.Lemma(
			"∀w:(num → num). "+
				"    «tag»(«shuffle»(w)) = «tag»(«odd»(w)) ∧ "+
				"    «payload»(«shuffle»(w)) = label_pair(«even»(w), «payload»(«odd»(w)))",
			func(a *Argument, w *Arrow[Nat, Nat]) {
				a.Show(
					"read the halves of the shuffled label",
					Simp(Fwd(site_tensor.LabelPairEval)),
					Basic())
			})

		coefficientsAgree := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U V:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"site_tensor_on(R, J, U)",
				"site_tensor_on(R, J, V)",
				"y ∈ indexed_functions(J, λs:B. λk:num. 0, «productOfSum».labels)",
			},
			Conclusion: "«productOfSum».coeff(y) = «sumOfProducts».coeff(«shuffledWord»(J, y))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
			onT, onU, onV, word Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)")
			productOfSum := a.TermAs[SiteTensor[A, B]]("«productOfSum»")
			zero := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")
			evens := a.TermAs[Fun2[B, Nat, Nat]]("«evens»(y)")
			odds := a.TermAs[Fun2[B, Nat, Nat]]("«odds»(y)")
			oddPayloads := a.TermAs[Fun2[B, Nat, Nat]]("«payloads»(«odds»(y))")
			shuffled := a.TermAs[Fun2[B, Nat, Nat]]("«shuffledWord»(J, y)")
			sumOn := a.Have(
				"the sum lies on the sites",
				"site_tensor_on(R, J, site_direct_sum(R, J, U, V))",
				By(onU, onV, At(site_tensor.DirectSumOn.Read(R), J, U, V)))
			productOfSumOn := a.Have(
				"the product with the sum lies on the sites",
				"site_tensor_on(R, J, «productOfSum»)",
				By(onT, sumOn, At(site_tensor.ProductOn.Read(R), J, T, sum)))
			labelled := a.Have(
				"the word reads a label of the product at every site",
				"∀s:B. y(s) ∈ «productOfSum».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					b.Show(
						"a word reads a label at every site",
						By(productOfSumOn, word, WordLabelAtSite.At(ops, J, productOfSum, y, s)))
				}))
			halves := a.Conjuncts(
				GroupPremises(labelled, ProductWordComponents.At(ops, T, sum, y)),
				"the even halves are labels of T",
				"the odd halves are labels of the sum",
				"the halves pair back to the word",
				"the coefficient is the product of the coefficients of the halves")
			oddWord := a.Have(
				"the odd halves form a word of the sum",
				"«odds»(y) ∈ indexed_functions(J, λs:B. λk:num. 0, site_direct_sum(R, J, U, V).labels)",
				By(sumOn, halves[1], LabelledWordOnSites.At(ops, J, sum, odds)))
			productOfSumCoefficient := a.Have(
				"the coefficient is T's at the even halves times the summand's its tags select at the odd ones",
				"«productOfSum».coeff(y) = "+
					"T.coeff(«evens»(y)) * "+
					"COND(«uniformTag»(J, «odds»(y), 0), "+
					"    U.coeff(«payloads»(«odds»(y))), "+
					"    COND(«uniformTag»(J, «odds»(y), 1), V.coeff(«payloads»(«odds»(y))), R.zero))",
				By(halves[3], oddWord, DirectSumCoefficientByTags.At(ops, J, U, V, odds)))
			shuffleForwardAt := ctx.AtTypeVars(shuffleForward, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			shuffledLabels := a.Have(
				"at each active site the shuffled label is a label of the sum of products",
				"∀s:B. s ∈ J ⇒ «shuffle»(y(s)) ∈ «sumOfProducts».labels(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					active := b.Assume()
					b.Show(
						"shuffle the label at the site",
						By(
							active,
							labelled.At(s),
							At(shuffleForwardAt, ops, J, T, U, V, s, b.TermAs[Fun[Nat, Nat]]("y(s)"))))
				}))
			shuffledWord := a.Have(
				"the shuffled word is a word of the sum of products",
				"«shuffledWord»(J, y) ∈ indexed_functions(J, λs:B. λk:num. 0, «sumOfProducts».labels)",
				Derive(func(b *Argument) {
					shuffleEverywhere := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. «shuffle»(y(s))")
					overridden := b.Have(
						"overriding the shuffled labels off the sites by zero gives a word",
						"override_on(J, λs:B. «shuffle»(y(s)), λs:B. λk:num. 0) ∈ "+
							"indexed_functions(J, λs:B. λk:num. 0, «sumOfProducts».labels)",
						By(
							shuffledLabels,
							indexed_functions.OverrideIndexedFunctions.At(
								J,
								shuffleEverywhere,
								zero,
								b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("«sumOfProducts».labels"))))
					b.Show(
						"the override is the shuffled word",
						By(overridden, functions.OverrideOnDef.At(J, shuffleEverywhere, zero)))
				}))
			productsCoefficient := a.Have(
				"the sum of products reads the coefficient of the shuffled word off its tags",
				"«sumOfProducts».coeff(«shuffledWord»(J, y)) = "+
					"COND(«uniformTag»(J, «shuffledWord»(J, y), 0), "+
					"    site_product(R, T, U).coeff(«payloads»(«shuffledWord»(J, y))), "+
					"    COND(«uniformTag»(J, «shuffledWord»(J, y), 1), "+
					"        site_product(R, T, V).coeff(«payloads»(«shuffledWord»(J, y))), "+
					"        R.zero))",
				By(
					shuffledWord,
					DirectSumCoefficientByTags.At(
						ops,
						J,
						a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)"),
						a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)"),
						shuffled)))
			// At an active site the shuffled word reads the shuffle of the word's label, whose tag is the tag
			// of the label's odd half.
			readTag := func(c *Argument, uniform Fact) {
				t := c.FixAs[B]("t")
				active := c.Assume()
				c.Show(
					"read the tag at the site",
					By(active, uniform.At(t), At(shuffleHalves, c.TermAs[Fun[Nat, Nat]]("y(t)"))))
			}
			sameTests := a.Have(
				"at each active site the shuffled word carries the tag of the odd half of the word",
				"∀i:num. «uniformTag»(J, «shuffledWord»(J, y), i) ⇔ «uniformTag»(J, «odds»(y), i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Iff()
					b.Forward(
						"a uniform tag of the shuffled word is one of the odd halves",
						readTag)
					b.Backward(
						"a uniform tag of the odd halves is one of the shuffled word",
						readTag)
				}))
			payloadsOfShuffle := a.Have(
				"the payloads of the shuffled word pair the even halves with the payloads of the odd halves",
				"«payloads»(«shuffledWord»(J, y)) = (λt:B. label_pair(«even»(y(t)), «payload»(«odd»(y(t)))))",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					b.Cases(b.TermAs[Bool]("t ∈ J"))
					b.When(
						"at an active site read the shuffled label",
						func(c *Argument, active Fact) {
							c.Show(
								"the payload of the shuffled label pairs the two labels",
								By(active, At(shuffleHalves, c.TermAs[Fun[Nat, Nat]]("y(t)"))))
						})
					b.Otherwise(
						"off the sites both read the zero label",
						func(c *Argument, outside Fact) {
							c.Show(
								"the pair of two zero labels is the zero label",
								By(
									outside,
									word,
									indexed_functions.IndexedFunctionsInactive.At(
										J,
										zero,
										c.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("«productOfSum».labels"),
										t,
										y),
									site_tensor.LabelPairZero))
						})
				}))
			// Both sides are read off the same two tag tests of the odd halves.
			a.Do(
				productOfSumCoefficient.Rw(),
				productsCoefficient.Rw(),
				sameTests.At(a.TermAs[Nat]("0")).Rw(),
				sameTests.At(a.TermAs[Nat]("1")).Rw())
			a.Cases(a.TermAs[Bool]("«uniformTag»(J, «odds»(y), 0)"))
			a.When(
				"the odd halves carry the first tag: both sides are T's coefficient times U's",
				func(b *Argument, firstTags Fact) {
					payloadsInU := b.Have(
						"the payloads of the odd halves are labels of U",
						"∀t:B. «payload»(«odd»(y(t))) ∈ U.labels(t)",
						Derive(func(c *Argument) {
							t := c.FixAs[B]("t")
							c.Show(
								"a word of the sum with the first tag reads labels of U in its payloads",
								By(onU, oddWord, firstTags, FirstSummandPayloads.At(ops, J, U, V, odds, t)))
						}))
					productCoefficient := b.Have(
						"the first product reads the shuffled payloads as T's coefficient times U's",
						"site_product(R, T, U).coeff(«payloads»(«shuffledWord»(J, y))) = "+
							"T.coeff(«evens»(y)) * U.coeff(«payloads»(«odds»(y)))",
						payloadsOfShuffle.Rw(),
						By(halves[0], payloadsInU, site_tensor.ProductCoeffPairing.At(ops, T, U, evens, oddPayloads)))
					b.Show(
						"both tests select the first summand",
						By(firstTags, productCoefficient))
				})
			a.Otherwise(
				"the odd halves do not carry the first tag",
				func(b *Argument, notFirst Fact) {
					b.Cases(b.TermAs[Bool]("«uniformTag»(J, «odds»(y), 1)"))
					b.When(
						"they carry the second tag: both sides are T's coefficient times V's",
						func(c *Argument, secondTags Fact) {
							payloadsInV := c.Have(
								"the payloads of the odd halves are labels of V",
								"∀t:B. «payload»(«odd»(y(t))) ∈ V.labels(t)",
								Derive(func(d *Argument) {
									t := d.FixAs[B]("t")
									d.Show(
										"a word of the sum with the second tag reads labels of V in its payloads",
										By(onV, oddWord, secondTags, SecondSummandPayloads.At(ops, J, U, V, odds, t)))
								}))
							productCoefficient := c.Have(
								"the second product reads the shuffled payloads as T's coefficient times V's",
								"site_product(R, T, V).coeff(«payloads»(«shuffledWord»(J, y))) = "+
									"T.coeff(«evens»(y)) * V.coeff(«payloads»(«odds»(y)))",
								payloadsOfShuffle.Rw(),
								By(halves[0], payloadsInV, site_tensor.ProductCoeffPairing.At(ops, T, V, evens, oddPayloads)))
							c.Show(
								"both tests select the second summand",
								By(notFirst, secondTags, productCoefficient))
						})
					b.Otherwise(
						"they carry neither tag: both sides vanish",
						func(c *Argument, notSecond Fact) {
							c.Show(
								"T's coefficient times zero is zero",
								By(
									notFirst,
									notSecond,
									onT,
									At(site_tensor.OnCoeffIn.Read(R), J, T, evens),
									At(comm_ring.MulRightZeroOn.Read(R), c.TermAs[A]("T.coeff(«evens»(y))"))))
						})
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U, V *Expr[SiteTensor[A, B]],
			onT, onU, onV Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, U, V)")
			firstProduct := a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")
			secondProduct := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			shuffleForwardAt := ctx.AtTypeVars(shuffleForward, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			shuffleBackAt := ctx.AtTypeVars(shuffleBack, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
			productOfSumOn := a.Have(
				"the product with the sum lies on the sites",
				"site_tensor_on(R, J, «productOfSum»)",
				By(
					onT,
					onU,
					onV,
					At(site_tensor.DirectSumOn.Read(R), J, U, V),
					At(site_tensor.ProductOn.Read(R), J, T, sum)))
			sumOfProductsOn := a.Have(
				"the sum of the products lies on the sites",
				"site_tensor_on(R, J, «sumOfProducts»)",
				By(
					onT,
					onU,
					onV,
					At(site_tensor.ProductOn.Read(R), J, T, U),
					At(site_tensor.ProductOn.Read(R), J, T, V),
					At(site_tensor.DirectSumOn.Read(R), J, firstProduct, secondProduct)))
			forward := a.Have(
				"shuffling sends labels of the product with the sum to labels of the sum of products",
				Statement{
					Binders:    "∀s:B. ∀w:(num → num).",
					Hypotheses: []string{"s ∈ J", "w ∈ «productOfSum».labels(s)"},
					Conclusion: "«shuffle»(w) ∈ «sumOfProducts».labels(s)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					w := b.FixAs[Fun[Nat, Nat]]("w")
					labelled := b.Assume()
					b.Show(
						"shuffle the label",
						By(labelled, At(shuffleForwardAt, ops, J, T, U, V, s, w)))
				}))
			backward := a.Have(
				"shuffling is its own inverse on labels of the sum of products",
				Statement{
					Binders:    "∀s:B. ∀w:(num → num).",
					Hypotheses: []string{"s ∈ J", "w ∈ «sumOfProducts».labels(s)"},
					Conclusion: "«shuffle»(w) ∈ «productOfSum».labels(s) ∧ «shuffle»(«shuffle»(w)) = w",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					w := b.FixAs[Fun[Nat, Nat]]("w")
					labelled := b.Assume()
					b.Show(
						"shuffle the label back",
						By(labelled, At(shuffleBackAt, ops, J, T, U, V, s, w)))
				}))
			coefficients := a.Have(
				"shuffling keeps every coefficient",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, «productOfSum».labels)"},
					Conclusion: "«productOfSum».coeff(y) = «sumOfProducts».coeff(«shuffledWord»(J, y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					word := b.Assume()
					b.Show(
						"compare the coefficients at the word",
						By(
							R,
							onT,
							onU,
							onV,
							word,
							At(
								ctx.AtTypeVars(coefficientsAgree, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								ops,
								J,
								T,
								U,
								V,
								y)))
				}))
			a.Show(
				"shuffle the labels in both directions",
				By(
					forward,
					backward,
					coefficients,
					productOfSumOn,
					sumOfProductsOn,
					site_tensor.RestrictionBothWays.Read(R).At(
						J,
						a.TermAs[SiteTensor[A, B]]("«productOfSum»"),
						a.TermAs[SiteTensor[A, B]]("«sumOfProducts»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «shuffle»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «shuffle»"))))
		})
	}),
})}
