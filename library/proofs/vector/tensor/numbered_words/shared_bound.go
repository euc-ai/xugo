// shared_bound.go — a tensor of numbered words with labels at sites, against the words on legs
// placed at those sites: the first is worth at most the second.
//
// A tensor of numbered words whose labels at the sites of a finite set are read off values shown at
// subsets of the sites: what it is worth, value by value.
//
// The tensor sharing the letters of a set of words: what it is worth against all words.

package numbered_words

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// WordValuesIndicatorBound — let N > 0 words show the label V(n, d) at the sites d of a finite
// nonempty set J of the plane and λi. 0 elsewhere, and let them stand on k legs placed by z in J,
// the leg j showing the value f(j, n) below q(j). If two words showing one label at the site of a
// leg have the same value on that leg, and two words with the same values on all the legs at a
// site of J show one label there, then the functional at the tensor of the labels V is at most the
// functional at the words on the legs grouped at their sites. A label at a site is sent to the pack
// of the leg labels, at that site, of a word showing it: the pack does not depend on the word, and
// the tensor of the labels V is the grouped tensor read through this map of labels, a word going
// to its own packs and a choice that is no word to a choice where the grouped tensor vanishes. So
// the first restricts to the second (SimultaneousRestrictionLabelMap), and the functional falls.
var WordValuesIndicatorBound = wordValuesIndicatorBoundThm{family.Add(registry.ProofEntry{
	Name: "WordValuesIndicatorBound",
	Key:  "prop_40310953f20aa0e6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N k:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real). " +
			"∀J:set(num → real). " +
			"∀V:(num → (num → real) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(J)",
			"J ⊆ vec_plane",
			"J ≠ ∅",
			"0 < N",
			"∀j n:num. j < k ∧ n < N ⇒ f(j, n) < q(j)",
			"∀j:num. j < k ⇒ z(j) ∈ J",
			"∀n:num. ∀d:(num → real). n < N ∧ d ∉ J ⇒ V(n, d) = λi:num. 0",
			"∀j n m:num. j < k ∧ n < N ∧ m < N ∧ V(n, z(j)) = V(m, z(j)) ⇒ f(j, n) = f(j, m)",
			"∀d:(num → real). ∀n m:num. " +
				"    d ∈ J ∧ n < N ∧ m < N ∧ (∀j:num. j < k ∧ z(j) = d ⇒ f(j, n) = f(j, m)) ⇒ V(n, d) = V(m, d)",
		},
		Conclusion: "p(«indicator») ≤ p(«grouped»)",
		Abbrev: Abbrev{
			// The N words on k legs: the leg j carries the q(j) number labels, and the word n shows
			// the label of f(j, n) there and the empty label past the legs.
			{Name: "words", Text: "λk:num. " +
				"    site_tensor_of(λj:num. COND(j < k, number_labels(q(j)), {λl:num. 0}), " +
				"        λy:(num → num → num). " +
				"            COND( " +
				"                ∃n:num. n < N ∧ (∀j:num. y(j) = COND(j < k, number_label(f(j, n)), λl:num. 0)), " +
				"                K.one, " +
				"                K.zero))"},
			// The tensor of the labels V of the N words.
			{Name: "indicator", Text: "site_indicator(field_ring(K), {n:num | n < N}, V)"},
			// The words on the k legs, grouped at the sites of the legs.
			{Name: "grouped", Text: "site_group(field_ring(K), «words»(k), z)"},
			// The labels of the word n on the legs standing at the site d, and the empty label on the others.
			{Name: "packed", Text: "λn:num. λd:(num → real). λj:num. " +
				"    COND(z(j) = d ∧ j < k, number_label(f(j, n)), λl:num. 0)"},
			// A word showing the label w at the site d.
			{Name: "shown", Text: "λd:(num → real). λw:(num → num). εn:num. n < N ∧ V(n, d) = w"},
			// The map of labels: w at d goes to the pack of the leg labels at d of a word showing it.
			{Name: "relabel", Text: "λd:(num → real). λw:(num → num). label_pack(«packed»(«shown»(d, w), d))"},
			// The choices of labels of the tensor of the labels V.
			{Name: "format", Text: "indexed_functions(J, λs:(num → real). λi:num. 0, «indicator».labels)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		N, k *Expr[Nat],
		f *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		z *Arrow2[Nat, Nat, Real],
		J *Expr[Set[Fun[Nat, Real]]],
		V *Expr[Fun2[Nat, Fun[Nat, Real], Fun[Nat, Nat]]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		finite, inPlane, nonempty, positive, below, legsInJ, trivial, separates, readsApart Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		zero := a.TermAs[Nat]("0")
		legs := a.TermAs[Set[Nat]]("{j:num | j < k}")
		numbers := a.TermAs[Set[Nat]]("{n:num | n < N}")
		wordsOnLegs := a.TermAs[SiteTensor[A, Nat]]("«words»(k)")
		indicator := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«indicator»")
		grouped := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«grouped»")

		fieldFacts := a.Have(
			"K is a field, and the functional's valuation is at most zero at one",
			"field_on(K) ∧ ν(K.one) ≤ &0",
			ByArith(isField, ultrametric_log_abs.LogAbsOne.Read(valuation)))
		onWords := a.Have(
			"the words on the legs are a nonzero tensor on the legs below k",
			"site_tensor_on(field_ring(K), {j:num | j < k}, «words»(k)) ∧ "+
				"site_nonzero(field_ring(K), «words»(k))",
			By(isField, positive, below, At(WordValuesOn, K, N, k, f, q)))
		firstNumber := a.Have(
			"0 is one of the N numbers",
			"0 ∈ {n:num | n < N}",
			ByArith(positive))
		numbered := a.Have(
			"the numbers below N are a finite nonempty set",
			"finite({n:num | n < N}) ∧ {n:num | n < N} ≠ ∅",
			SplitConj(
				Case(
					"finitely many",
					By(num_segment.FiniteBelowStrict)),
				Case(
					"0 among them",
					BySets(firstNumber))))
		onIndicator := a.Have(
			"the tensor of the labels V is a tensor on J",
			"site_tensor_on(field_ring(K), J, «indicator»)",
			By(finite, numbered, trivial, At(site_tensor.IndicatorOn.Read(ring), J, numbers, V)))
		nonzeroIndicator := a.Have(
			"and it is not zero, one being not zero in a field",
			"site_nonzero(field_ring(K), «indicator»)",
			By(
				numbered,
				field.OneNotZeroOn.Read(isField),
				At(site_tensor.IndicatorNonzero, fieldRing, numbers, V)))
		sitesInJ := a.Have(
			"the sites of the legs lie in J",
			"image(z, {j:num | j < k}) ⊆ J",
			BySets(legsInJ))
		onGrouped := a.Have(
			"the grouped words are a tensor on J",
			"site_tensor_on(field_ring(K), J, «grouped»)",
			By(
				onWords,
				sitesInJ,
				finite,
				At(index_placement.GroupOn.Read(ring), legs, wordsOnLegs, z),
				site_tensor.OnMono))
		nonzeroGrouped := a.Have(
			"and they are not zero",
			"site_nonzero(field_ring(K), «grouped»)",
			By(onWords, At(index_placement.GroupSiteNonzero, fieldRing, legs, wordsOnLegs, z)))
		atZero := a.Have(
			"a number label shows its number at the place 0",
			"∀a:num. number_label(a, 0) = a",
			By(site_tensor.NumberLabelDef))

		inFormat := a.Have(
			"the leg labels of a word at a site are a choice of labels of the legs standing there",
			Statement{
				Binders: "∀n:num. ∀d:(num → real).",
				Hypotheses: []string{
					"n < N",
				},
				Conclusion: "«packed»(n, d) ∈ " +
					"indexed_functions({i:num | z(i) = d}, λi:num. λl:num. 0, «words»(k).labels)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[Fun[Nat, Real]]("d")
				isWord := b.Assume()
				legwise := b.Have(
					"a leg at the site carries a label of the leg, and a leg elsewhere the empty label",
					"∀i:num. "+
						"    (z(i) = d ⇒ «packed»(n, d, i) ∈ «words»(k).labels(i)) ∧ "+
						"    (z(i) ≠ d ⇒ «packed»(n, d, i) = (λl:num. 0))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < k"))
						c.When(
							"a leg below k shows a value below its bound",
							func(e *Argument, isLeg Fact) {
								letter := e.Have(
									"whose label is one of the number labels of the leg",
									"number_label(f(i, n)) ∈ number_labels(q(i))",
									By(below.At(i, n), isLeg, isWord, site_tensor.NumberLabelsDef))
								e.Show(
									"a label of the leg at the site, the empty label elsewhere",
									ByArith(isLeg, letter))
							})
						c.Otherwise(
							"from k on the label is the empty label, the one label there",
							func(e *Argument, notLeg Fact) {
								e.Show(
									"at the site or elsewhere",
									BySets(notLeg))
							})
					}))
				b.Show(
					"so they are a choice of the labels",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(legwise))
			}))
		chosen := a.Have(
			"where some word shows a label at a site, the chosen word is one of the N and shows it",
			Statement{
				Binders: "∀d:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"∃x:num. x < N ∧ V(x, d) = w",
				},
				Conclusion: "«shown»(d, w) < N ∧ V(«shown»(d, w), d) = w",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("d")
				b.FixAs[Fun[Nat, Nat]]("w")
				someWord := b.Assume()
				b.Show(
					"the choice among the words showing it",
					By(someWord))
			}))
		labelShown := a.Have(
			"a label of the tensor at a site is shown there by some word",
			"∀d:(num → real). ∀w:(num → num). w ∈ «indicator».labels(d) ⇒ ∃x:num. x < N ∧ V(x, d) = w",
			BySets())
		mapsLabels := a.Have(
			"the map of labels sends the labels of the tensor "+
				"at a site of J to labels of the grouped words there",
			Statement{
				Binders: "∀e:num. ∀s:(num → real). ∀u:(num → num).",
				Hypotheses: []string{
					"e ∈ {0}",
					"s ∈ J",
					"u ∈ «indicator».labels(s)",
				},
				Conclusion: "«relabel»(s, u) ∈ «grouped».labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("e")
				s := b.FixAs[Fun[Nat, Real]]("s")
				u := b.FixAs[Fun[Nat, Nat]]("u")
				given := b.Conjuncts(
					b.Assume(),
					"e is the one index",
					"s is a site of J",
					"u is a label of the tensor at s")
				isWord := b.Have(
					"the word chosen for u at s is one of the N",
					"«shown»(s, u) < N",
					By(given[2], labelShown.At(s, u), chosen.At(s, u)))
				b.Show(
					"and the pack of its leg labels at s is a label of the grouped words",
					By(
						isWord,
						inFormat.At(b.TermAs[Nat]("«shown»(s, u)"), s),
						At(
							index_placement.SiteGroupLabelPack,
							fieldRing,
							wordsOnLegs,
							z,
							s,
							b.TermAs[Fun2[Nat, Nat, Nat]]("«packed»(«shown»(s, u), s)"))))
			}))
		packedSame := a.Have(
			"two words showing one label at a site have the same leg labels at that site",
			Statement{
				Binders: "∀s:(num → real). ∀n m:num.",
				Hypotheses: []string{
					"n < N",
					"m < N",
					"V(n, s) = V(m, s)",
				},
				Conclusion: "∀j:num. «packed»(n, s, j) = «packed»(m, s, j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("s")
				n := b.FixAs[Nat]("n")
				m := b.FixAs[Nat]("m")
				same := b.Assume()
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("z(j) = s ∧ j < k"))
				b.When(
					"on a leg at the site the two words have one value",
					func(c *Argument, atSite Fact) {
						value := c.Have(
							"showing one label at the site of the leg",
							"f(j, n) = f(j, m)",
							By(Normalized, atSite, same, separates.At(j, n, m)))
						c.Show(
							"so the leg carries one label",
							By(value))
					})
				b.Otherwise(
					"elsewhere both are the empty label",
					func(c *Argument, notAtSite Fact) {
						c.Show(
							"the label of no leg at the site",
							By(notAtSite))
					})
			}))
		offSites := a.Have(
			"off J no leg stands, and the pack of the leg labels of a word is λi. 0",
			"∀s:(num → real). ∀n:num. s ∉ J ⇒ label_pack(«packed»(n, s)) = λi:num. 0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Nat]("n")
				off := b.Assume()
				legwise := b.Have(
					"every leg carries the empty label there",
					"∀j:num. «packed»(n, s, j) = (λl:num. 0)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < k"))
						c.When(
							"a leg below k stands in J",
							func(e *Argument, isLeg Fact) {
								elsewhere := e.Have(
									"so not at s",
									"z(j) ≠ s",
									By(Normalized, isLeg, legsInJ.At(j), off))
								e.Show(
									"and its label there is the empty label",
									By(Normalized, elsewhere))
							})
						c.Otherwise(
							"from k on the label is the empty label",
							func(e *Argument, notLeg Fact) {
								e.Show(
									"whatever the site",
									By(notLeg))
							})
					}))
				none := b.Have(
					"so the leg labels are the choice of the empty label",
					"«packed»(n, s) = (λj:num. λl:num. 0)",
					By(legwise))
				b.Show(
					"whose pack is λi. 0",
					By(none, index_placement.LabelPackZero))
			}))
		wordCoefficient := a.Have(
			"the grouped words have the coefficient one at the packs of a word",
			"∀n:num. n < N ⇒ «grouped».coeff(λs:(num → real). label_pack(«packed»(n, s))) = K.one",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				isWord := b.Assume()
				choices := b.Have(
					"site by site its leg labels are a choice of labels of the legs standing there",
					"∀b:(num → real). "+
						"    «packed»(n, b) ∈ indexed_functions({i:num | z(i) = b}, λi:num. λl:num. 0, «words»(k).labels)",
					By(isWord, inFormat))
				unpacked := b.Have(
					"the coefficient at the packs is the coefficient of the words at the labels leg by leg",
					"«grouped».coeff(λs:(num → real). label_pack(«packed»(n, s))) = "+
						"«words»(k).coeff(λi:num. «packed»(n, z(i), i))",
					By(
						choices,
						At(
							index_placement.GroupCoeffPacking,
							fieldRing,
							wordsOnLegs,
							z,
							b.TermAs[Fun[Fun[Nat, Real], Fun2[Nat, Nat, Nat]]]("λs:(num → real). «packed»(n, s)"))))
				one := b.Have(
					"which is the word n, of coefficient one",
					"«words»(k).coeff(λi:num. «packed»(n, z(i), i)) = K.one",
					By(isWord))
				b.Show(
					"so the coefficient is one",
					By(unpacked, one))
			}))
		shownAt := a.Have(
			"at a site of J the word chosen for the label of a choice is one of the N and shows that label",
			Statement{
				Binders: "∀y:((num → real) → num → num). ∀s:(num → real).",
				Hypotheses: []string{
					"y ∈ «format»",
					"s ∈ J",
				},
				Conclusion: "«shown»(s, y(s)) < N ∧ V(«shown»(s, y(s)), s) = y(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				s := b.FixAs[Fun[Nat, Real]]("s")
				given := b.Conjuncts(
					b.Assume(),
					"y is a choice of labels of the tensor",
					"s is a site of J")
				label := b.Have(
					"y carries a label of the tensor at s",
					"y(s) ∈ «indicator».labels(s)",
					ByIndex(given[0], given[1]))
				ys := b.TermAs[Fun[Nat, Nat]]("y(s)")
				b.Show(
					"which some word shows",
					By(label, labelShown.At(s, ys), chosen.At(s, ys)))
			}))
		legsAgree := a.Have(
			"if the relabeled choice, unpacked leg by leg, is the word n, "+
				"then on each leg the word chosen at its site has the value of n",
			Statement{
				Binders: "∀y:((num → real) → num → num). ∀n:num.",
				Hypotheses: []string{
					"∀i:num. " +
						"    (λj:num. COND(z(i) ∈ J, «relabel»(z(i), y(z(i))), λa:num. 0)(num_pair(i, j))) = " +
						"    COND(i < k, number_label(f(i, n)), λl:num. 0)",
				},
				Conclusion: "∀i:num. i < k ⇒ f(i, «shown»(z(i), y(z(i)))) = f(i, n)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				b.FixAs[Nat]("n")
				isWord := b.Assume()
				i := b.FixAs[Nat]("i")
				isLeg := b.Assume()
				applied := b.Have(
					"the two labels of the leg i agree at the place 0",
					"COND(z(i) ∈ J, «relabel»(z(i), y(z(i))), λa:num. 0)(num_pair(i, 0)) = "+
						"COND(i < k, number_label(f(i, n)), λl:num. 0)(0)",
					By(isWord.At(i)))
				read := b.Have(
					"the pack at the site of the leg, read at the leg and the place 0, is the value of the chosen word",
					"«relabel»(z(i), y(z(i)))(num_pair(i, 0)) = f(i, «shown»(z(i), y(z(i))))",
					By(
						isLeg,
						atZero.At(b.TermAs[Nat]("f(i, «shown»(z(i), y(z(i))))")),
						At(
							index_placement.LabelPackEval,
							b.TermAs[Fun2[Nat, Nat, Nat]]("«packed»(«shown»(z(i), y(z(i))), z(i))"),
							i,
							zero)))
				b.Show(
					"and the label of the word n shows the value of n there, the leg standing in J",
					ByArith(applied, read, isLeg, legsInJ.At(i), atZero.At(b.TermAs[Nat]("f(i, n)"))))
			}))
		wordFromLegs := a.Have(
			"a choice of labels whose chosen words have the values of n on every leg is the word n",
			Statement{
				Binders: "∀y:((num → real) → num → num). ∀n:num.",
				Hypotheses: []string{
					"y ∈ «format»",
					"n < N",
					"∀i:num. i < k ⇒ f(i, «shown»(z(i), y(z(i)))) = f(i, n)",
				},
				Conclusion: "y = V(n)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"y is a choice of labels of the tensor",
					"n is one of the N words",
					"on every leg the word chosen at its site has the value of n")
				sitewise := b.Have(
					"site by site y carries the label of the word n",
					"∀d:(num → real). y(d) = V(n, d)",
					Derive(func(c *Argument) {
						d := c.FixAs[Fun[Nat, Real]]("d")
						c.Cases(c.TermAs[Bool]("d ∈ J"))
						c.When(
							"at a site of J the chosen word and n have the same values on the legs standing there",
							func(e *Argument, inJ Fact) {
								agree := e.Have(
									"leg by leg",
									"∀j:num. j < k ∧ z(j) = d ⇒ f(j, «shown»(d, y(d))) = f(j, n)",
									Derive(func(g *Argument) {
										j := g.FixAs[Nat]("j")
										leg := g.Conjuncts(
											g.Assume(),
											"j is a leg below k",
											"standing at d")
										g.Do(leg[1].RwRev())
										g.Show(
											"the word chosen at the site of the leg j",
											By(leg[0], given[2].At(j)))
									}))
								e.Show(
									"so they show one label at d, which is the label y carries",
									By(
										inJ,
										given[1],
										GroupPremises(given[0], inJ, shownAt.At(y, d)),
										agree,
										readsApart.At(d, e.TermAs[Nat]("«shown»(d, y(d))"), n)))
							})
						c.Otherwise(
							"off J both are λi. 0",
							func(e *Argument, off Fact) {
								none := e.Have(
									"y carries λi. 0 off J",
									"y(d) = (λi:num. 0)",
									ByIndex(given[0], off))
								e.Show(
									"and so does the word n",
									By(Normalized, off, given[1], none, trivial.At(n, d)))
							})
					}))
				b.Show(
					"so y is the word n",
					By(sitewise))
			}))

		coefficients := a.Have(
			"the tensor of the labels V is the grouped words read through the map of labels",
			Statement{
				Binders: "∀e:num. ∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"e ∈ {0}",
					"y ∈ «format»",
				},
				Conclusion: "«indicator».coeff(y) = " +
					"«grouped».coeff(λs:(num → real). COND(s ∈ J, «relabel»(s, y(s)), λi:num. 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("e")
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"e is the one index",
					"y is a choice of labels of the tensor")
				b.Cases(b.TermAs[Bool]("∃n:num. n < N ∧ y = V(n)"))
				b.When(
					"y is a word: its relabeling is the packs of that word, where the grouped words are one",
					func(c *Argument, isWord Fact) {
						n, shows := c.UnpackAs[Nat](isWord, "n")
						word := c.Conjuncts(
							shows,
							"n is one of the N words",
							"y carries its labels")
						one := c.Have(
							"the tensor of the labels has the coefficient one at y",
							"«indicator».coeff(y) = K.one",
							BySets(shows, site_tensor.SiteIndicatorDef))
						sitewise := c.Have(
							"site by site the relabeled choice is the pack of the leg labels of n",
							"∀s:(num → real). COND(s ∈ J, «relabel»(s, y(s)), λi:num. 0) = label_pack(«packed»(n, s))",
							Derive(func(d *Argument) {
								s := d.FixAs[Fun[Nat, Real]]("s")
								d.Cases(d.TermAs[Bool]("s ∈ J"))
								d.When(
									"at a site of J the chosen word shows the label of n, so has its leg labels",
									func(e *Argument, inJ Fact) {
										same := e.Have(
											"the same leg labels at s",
											"«packed»(«shown»(s, y(s)), s) = «packed»(n, s)",
											By(
												word[0],
												word[1],
												GroupPremises(given[1], inJ, shownAt.At(y, s)),
												packedSame.At(s, e.TermAs[Nat]("«shown»(s, y(s))"), n)))
										e.Show(
											"hence the same pack",
											By(inJ, same))
									})
								d.Otherwise(
									"off J both are λi. 0",
									func(e *Argument, off Fact) {
										e.Show(
											"no leg standing there",
											By(off, offSites.At(s, n)))
									})
							}))
						moved := c.Have(
							"so the relabeled choice is the packs of the word n",
							"(λs:(num → real). COND(s ∈ J, «relabel»(s, y(s)), λi:num. 0)) = "+
								"(λs:(num → real). label_pack(«packed»(n, s)))",
							By(sitewise))
						c.Do(moved.Rw())
						c.Show(
							"where the grouped words have the coefficient one",
							By(one, word[0], wordCoefficient.At(n)))
					})
				b.Otherwise(
					"y is no word: the grouped words vanish at its relabeling",
					func(c *Argument, noWord Fact) {
						none := c.Have(
							"the tensor of the labels has the coefficient zero at y",
							"«indicator».coeff(y) = K.zero",
							BySets(noWord, site_tensor.SiteIndicatorDef))
						vanishes := c.Have(
							"and so have the grouped words at the relabeled choice",
							"«grouped».coeff(λs:(num → real). COND(s ∈ J, «relabel»(s, y(s)), λi:num. 0)) = K.zero",
							Derive(func(d *Argument) {
								nonzero := d.SupposeNot()
								legNonzero := d.Have(
									"otherwise the words on the legs are not zero at the relabeled choice unpacked leg by leg",
									"«words»(k).coeff( "+
										"    λi:num. λj:num. COND(z(i) ∈ J, «relabel»(z(i), y(z(i))), λa:num. 0)(num_pair(i, j))) ≠ "+
										"K.zero",
									By(
										nonzero,
										At(
											index_placement.GroupNonzeroConverse,
											fieldRing,
											wordsOnLegs,
											z,
											d.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]](
												"λs:(num → real). COND(s ∈ J, «relabel»(s, y(s)), λi:num. 0)"))))
								n, legWord := d.ObtainAs[Nat](
									"which is then a word n on the legs",
									"∃n:num. "+
										"    n < N ∧ "+
										"    (∀i:num. "+
										"        (λj:num. COND(z(i) ∈ J, «relabel»(z(i), y(z(i))), λa:num. 0)(num_pair(i, j))) = "+
										"        COND(i < k, number_label(f(i, n)), λl:num. 0))",
									By(legNonzero))
								word := d.Conjuncts(
									legWord,
									"n is one of the N words",
									"leg by leg the unpacked choice shows the values of n")
								agree := d.Have(
									"so on every leg the word chosen at its site has the value of n",
									"∀i:num. i < k ⇒ f(i, «shown»(z(i), y(z(i)))) = f(i, n)",
									By(word[1], legsAgree.At(y, n)))
								isWord := d.Have(
									"and y is the word n",
									"y = V(n)",
									By(given[1], word[0], agree, wordFromLegs.At(y, n)))
								d.Show(
									"which y is not",
									By(noWord, word[0], isWord))
							}))
						c.Show(
							"both coefficients are zero",
							By(none, vanishes))
					})
			}))

		restricts := a.Have(
			"so the tensor of the labels V restricts to the grouped words",
			"simultaneous_restriction(K, ν, J, {0}, λe:num. «indicator», λe:num. «grouped»)",
			By(
				fieldFacts,
				onIndicator,
				onGrouped,
				mapsLabels,
				coefficients,
				At(
					simultaneous_restriction.SimultaneousRestrictionLabelMap,
					K,
					ν,
					J,
					a.TermAs[Set[Nat]]("{0}"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λe:num. «indicator»"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λe:num. «grouped»"),
					a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]]]("«relabel»"))))
		a.Show(
			"and the functional does not rise along a restriction of nonzero tensors on J",
			By(
				inPlane,
				nonempty,
				onIndicator,
				nonzeroIndicator,
				onGrouped,
				nonzeroGrouped,
				restricts,
				At(tensor_functional.TensorFunctionalRestriction.Read(functional), J, indicator, grouped)))
	}),
})}

// WordValuesSharedBound — let N > 0 words carry the label V(n, d) at the sites d of a finite set J
// of the plane and λi. 0 elsewhere, the labels at u and the labels at v each telling the words
// apart, and let the word n have M values Λ(i, n) < Q(i), the value i shown exactly at the sites
// of S(i) ⊆ J, which holds u: the label at a site of S(i) determines Λ(i, ·), and the values shown
// at a site determine the label there. Then the functional at the tensor of the labels is at most
// the distance of u and v times log N plus, summed over the values, the width of S(i) less that of
// u with v — or of u alone where v is not in S(i) — times log Q(i). The words are laid out on legs:
// the legs 0 and 1 show the number of the word at u and at v, and the value i has a block of
// card(J) + 2 legs showing it, at u, at v or u, and at each listed site of J that lies in S(i) (at
// u for the others). The tensor of the labels is worth at most the words on these legs
// (WordValuesIndicatorBound), the blocks cost the growth of the width from their first two sites
// to S(i) (WordValuesBlocks), and the legs 0 and 1 the distance of u and v (WordValuesStart).
var WordValuesSharedBound = wordValuesSharedBoundThm{family.Add(registry.ProofEntry{
	Name: "WordValuesSharedBound",
	Key:  "prop_c730fb824ed17b97",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N M:num. " +
			"∀Λ:(num → num → num). " +
			"∀Q:(num → num). " +
			"∀S:(num → set(num → real)). " +
			"∀J:set(num → real). " +
			"∀V:(num → (num → real) → num → num). " +
			"∀u v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(J)",
			"J ⊆ vec_plane",
			"u ∈ J",
			"v ∈ J",
			"0 < N",
			"∀n:num. ∀d:(num → real). n < N ∧ d ∉ J ⇒ V(n, d) = λi:num. 0",
			"∀n m:num. n < N ∧ m < N ∧ (V(n, u) = V(m, u) ∨ V(n, v) = V(m, v)) ⇒ n = m",
			"∀i:num. i < M ⇒ S(i) ⊆ J ∧ u ∈ S(i)",
			"∀i n:num. i < M ∧ n < N ⇒ Λ(i, n) < Q(i)",
			"∀i:num. ∀d:(num → real). ∀n m:num. " +
				"    i < M ∧ d ∈ S(i) ∧ n < N ∧ m < N ∧ V(n, d) = V(m, d) ⇒ Λ(i, n) = Λ(i, m)",
			"∀d:(num → real). ∀n m:num. " +
				"    d ∈ J ∧ n < N ∧ m < N ∧ (∀i:num. i < M ∧ d ∈ S(i) ⇒ Λ(i, n) = Λ(i, m)) ⇒ V(n, d) = V(m, d)",
		},
		Conclusion: "p(site_indicator(field_ring(K), {n:num | n < N}, V)) ≤ " +
			"plane_width({u, v}) * log(&N) + " +
			"Σ_{i<M} (plane_width(S(i)) - plane_width({u, COND(v ∈ S(i), v, u)})) * log(&Q(i))",
		Abbrev: Abbrev{
			// The N words on k legs: the leg j carries the q(j) number labels, and the word n shows
			// the label of f(j, n) there and the empty label past the legs.
			{Name: "words", Text: "λk:num. " +
				"    site_tensor_of(λj:num. COND(j < k, number_labels(q(j)), {λl:num. 0}), " +
				"        λy:(num → num → num). " +
				"            COND( " +
				"                ∃n:num. n < N ∧ (∀j:num. y(j) = COND(j < k, number_label(f(j, n)), λl:num. 0)), " +
				"                K.one, " +
				"                K.zero))"},
			// The first leg of the block i, and the count of legs with i blocks.
			{Name: "start", Text: "λi:num. 2 + i * (card(J) + 2)"},
			// The sites of the first two legs of the block i.
			{Name: "seeds", Text: "λi:num. {z(«start»(i)), z(«start»(i) + 1)}"},
			// The sites of its remaining card(J) legs.
			{Name: "run", Text: "λi:num. {z(«start»(i) + 2 + t) | t:num | t < card(J)}"},
			// What the block i costs: the growth of the width over its remaining legs, times log Q(i).
			{Name: "cost", Text: "λi:num. " +
				"    (plane_width(«seeds»(i) ∪ «run»(i)) - plane_width(«seeds»(i))) * log(&Q(i))"},
			// Where the leg at the offset r of the block i stands: at u, at v where v lies in S(i),
			// and from the offset 2 on at the listed site s(r - 2) where it lies in S(i); at u otherwise.
			{Name: "site", Text: "λi:num. λr:num. " +
				"    COND(r = 0, u, COND(r = 1, COND(v ∈ S(i), v, u), COND(s(r - 2) ∈ S(i), s(r - 2), u)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		N, M *Expr[Nat],
		Λ *Arrow2[Nat, Nat, Nat],
		Q *Arrow[Nat, Nat],
		S *Arrow[Nat, Set[Fun[Nat, Real]]],
		J *Expr[Set[Fun[Nat, Real]]],
		V *Expr[Fun3[Nat, Fun[Nat, Real], Nat, Nat]],
		u, v *Expr[Fun[Nat, Real]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		finite, inPlane, uIn, vIn, positive, trivial, apart, sitesIn, below, shown, readsApart Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		length := a.TermAs[Nat]("card(J) + 2")
		_, listed := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"list the sites of J by the numbers below card(J)",
			"∃s:(num → num → real). "+
				"    (∀t:num. t < card(J) ⇒ s(t) ∈ J) ∧ (∀d:(num → real). d ∈ J ⇒ ∃t:num. t < card(J) ∧ s(t) = d)",
			By(finite, num_segment.FiniteEnumeration.At(J)))
		listing := a.Conjuncts(
			listed,
			"the listed sites lie in J",
			"every site of J is listed")

		// The legs. The legs 0 and 1 show the number of the word, among N, at u and at v. From the
		// leg 2 on come the blocks of card(J) + 2 legs: a leg of the block i shows Λ(i, ·), among
		// Q(i), at the site of its offset.
		f, fDef := a.LetAs[Fun2[Nat, Nat, Nat]](
			"f",
			"λj:num. λn:num. COND(j < 2, n, Λ(div(j - 2, card(J) + 2), n))")
		q, qDef := a.LetAs[Fun[Nat, Nat]](
			"q",
			"λj:num. COND(j < 2, N, Q(div(j - 2, card(J) + 2)))")
		z, zDef := a.LetAs[Fun2[Nat, Nat, Real]](
			"z",
			"λj:num. COND(j = 0, u, COND(j = 1, v, «site»(div(j - 2, card(J) + 2), rem(j - 2, card(J) + 2))))")
		decoded := a.Have(
			"division by the length of a block reads the block and the offset off a leg",
			Statement{
				Binders: "∀i r:num.",
				Hypotheses: []string{
					"r < card(J) + 2",
				},
				Conclusion: "div(«start»(i) + r - 2, card(J) + 2) = i ∧ rem(«start»(i) + r - 2, card(J) + 2) = r",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				r := b.FixAs[Nat]("r")
				inBlock := b.Assume()
				b.Show(
					"the leg, less the first two, is i blocks and r more",
					ByArith(inBlock, nat_div_mod.DivModUniq.At(b.TermAs[Nat]("«start»(i) + r - 2"), length, i, r)))
			}))
		numbers := a.Have(
			"the legs 0 and 1 show the number of the word",
			"∀n:num. f(0, n) = n ∧ f(1, n) = n",
			ByArith(fDef))
		firstBounds := a.Have(
			"among N numbers",
			"q(0) = N ∧ q(1) = N",
			ByArith(qDef))
		blockLegs := a.Have(
			"a leg of the block i shows Λ(i, ·), among Q(i) values",
			"∀i r:num. r < card(J) + 2 ⇒ q(«start»(i) + r) = Q(i) ∧ (∀n:num. f(«start»(i) + r, n) = Λ(i, n))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				r := b.FixAs[Nat]("r")
				inBlock := b.Assume()
				b.Show(
					"the block of the leg is i",
					ByArith(inBlock, fDef, qDef, decoded.At(i, r)))
			}))
		firstSites := a.Have(
			"the legs 0 and 1 stand at u and at v",
			"z(0) = u ∧ z(1) = v",
			ByArith(zDef))
		blockSites := a.Have(
			"a leg of the block i stands at the site of its offset",
			"∀i r:num. r < card(J) + 2 ⇒ z(«start»(i) + r) = «site»(i, r)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				r := b.FixAs[Nat]("r")
				inBlock := b.Assume()
				b.Show(
					"the block of the leg is i and its offset r",
					ByArith(inBlock, zDef, decoded.At(i, r)))
			}))
		covering := a.Have(
			"every leg from 2 on is a leg of a block",
			"∀j:num. 2 ≤ j ∧ j < «start»(M) ⇒ (∃i r:num. i < M ∧ r < card(J) + 2 ∧ j = «start»(i) + r)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				inRange := b.Assume()
				i, r, divided := b.Obtain2As[Nat, Nat](
					"divide j - 2 by the length of a block",
					"∃i r:num. j - 2 = i * (card(J) + 2) + r ∧ r < card(J) + 2",
					ByArith(nat_div_mod.DivModExist.At(b.TermAs[Nat]("j - 2"), length)))
				b.Take(i)
				b.Take(r)
				b.Show(
					"the quotient is below M, the leg lying below the legs of M blocks",
					ByArith(inRange, divided))
			}))
		siteIn := a.Have(
			"the site of an offset of the block i lies in S(i)",
			"∀i r:num. i < M ⇒ «site»(i, r) ∈ S(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("r")
				isBlock := b.Assume()
				b.Show(
					"it is u, or v where v lies in S(i), or a listed site that lies in S(i)",
					By(isBlock, sitesIn.At(i)))
			}))
		seedSites := a.Have(
			"the first two legs of the block i stand at u, and at v where v lies in S(i)",
			"∀i:num. z(«start»(i)) = u ∧ z(«start»(i) + 1) = COND(v ∈ S(i), v, u)",
			a.ForEach(func(i *Expr[Nat]) Action {
				return ByArith(blockSites.At(i, zero), blockSites.At(i, one))
			}))
		runSites := a.Have(
			"its leg at the offset 2 + t stands at the listed site s(t) where that lies in S(i)",
			"∀i t:num. t < card(J) ⇒ z(«start»(i) + 2 + t) = COND(s(t) ∈ S(i), s(t), u)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("t")
				isListed := b.Assume()
				b.Show(
					"the offset 2 + t lies in the block",
					ByArith(isListed, blockSites.At(i, b.TermAs[Nat]("2 + t"))))
			}))

		// What the three laws of the words on legs ask of this layout.
		belowBounds := a.Have(
			"the value of a word on a leg lies below the bound of the leg",
			"∀j n:num. j < «start»(M) ∧ n < N ⇒ f(j, n) < q(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"j is one of the legs",
					"n is one of the words")
				b.Cases(b.TermAs[Bool]("2 ≤ j"))
				b.When(
					"a leg of the block i shows Λ(i, n), below Q(i)",
					func(c *Argument, high Fact) {
						i, r, placed := c.Unpack2As[Nat, Nat](GroupPremises(high, given[0], covering.At(j)), "i", "r")
						leg := c.Conjuncts(
							placed,
							"i is one of the blocks",
							"r is an offset in a block",
							"j is the leg at the offset r of the block i")
						c.Show(
							"the value of the block lies below its bound",
							ByArith(leg[0], leg[1], leg[2], given[1], blockLegs.At(i, r), below.At(i, n)))
					})
				b.Otherwise(
					"the legs 0 and 1 show the number of the word, below N",
					func(c *Argument, low Fact) {
						c.Show(
							"n lies below N",
							ByArith(low, given[1], fDef, qDef))
					})
			}))
		legsIn := a.Have(
			"every leg stands at a site of J",
			"∀j:num. j < «start»(M) ⇒ z(j) ∈ J",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inRange := b.Assume()
				b.Cases(b.TermAs[Bool]("2 ≤ j"))
				b.When(
					"a leg of the block i stands at a site of S(i), a subset of J",
					func(c *Argument, high Fact) {
						i, r, placed := c.Unpack2As[Nat, Nat](GroupPremises(high, inRange, covering.At(j)), "i", "r")
						leg := c.Conjuncts(
							placed,
							"i is one of the blocks",
							"r is an offset in a block",
							"j is the leg at the offset r of the block i")
						c.Show(
							"the site of the offset lies in S(i)",
							By(
								leg[0],
								leg[1],
								leg[2],
								blockSites.At(i, r),
								siteIn.At(i, r),
								sitesIn.At(i),
								set_basic.SubsetDef.At(c.TermAs[Set[Fun[Nat, Real]]]("S(i)"), J)))
					})
				b.Otherwise(
					"the legs 0 and 1 stand at u and at v",
					func(c *Argument, low Fact) {
						first := c.Have(
							"the leg is 0 or 1",
							"j = 0 ∨ j = 1",
							ByArith(low))
						c.Show(
							"both sites lie in J",
							By(first, firstSites, uIn, vIn))
					})
			}))
		separates := a.Have(
			"two words with one label at the site of a leg show one value on the leg",
			"∀j n m:num. j < «start»(M) ∧ n < N ∧ m < N ∧ V(n, z(j)) = V(m, z(j)) ⇒ f(j, n) = f(j, m)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				n := b.FixAs[Nat]("n")
				m := b.FixAs[Nat]("m")
				given := b.Conjuncts(
					b.Assume(),
					"j is one of the legs",
					"n is one of the words",
					"m is one of the words",
					"n and m carry one label at the site of the leg")
				b.Cases(b.TermAs[Bool]("2 ≤ j"))
				b.When(
					"a leg of the block i stands in S(i), where the label determines Λ(i, ·)",
					func(c *Argument, high Fact) {
						i, r, placed := c.Unpack2As[Nat, Nat](GroupPremises(high, given[0], covering.At(j)), "i", "r")
						leg := c.Conjuncts(
							placed,
							"i is one of the blocks",
							"r is an offset in a block",
							"j is the leg at the offset r of the block i")
						sameValue := c.Have(
							"the value of the block agrees on n and m",
							"Λ(i, n) = Λ(i, m)",
							By(
								leg[0],
								leg[1],
								leg[2],
								given[1],
								given[2],
								given[3],
								blockSites.At(i, r),
								siteIn.At(i, r),
								shown.At(i, c.TermAs[Fun[Nat, Real]]("«site»(i, r)"), n, m)))
						c.Show(
							"and the leg shows it",
							ByArith(leg[1], leg[2], sameValue, blockLegs.At(i, r)))
					})
				b.Otherwise(
					"the legs 0 and 1 stand at u and at v, where the labels tell the words apart",
					func(c *Argument, low Fact) {
						first := c.Have(
							"the leg is 0 or 1",
							"j = 0 ∨ j = 1",
							ByArith(low))
						c.Show(
							"so n is m",
							By(first, firstSites, given[1], given[2], given[3], apart.At(n, m)))
					})
			}))
		readsOnLegs := a.Have(
			"two words with the same values on the legs at a site of J carry one label there",
			Statement{
				Binders: "∀d:(num → real). ∀n m:num.",
				Hypotheses: []string{
					"d ∈ J",
					"n < N",
					"m < N",
					"∀j:num. j < «start»(M) ∧ z(j) = d ⇒ f(j, n) = f(j, m)",
				},
				Conclusion: "V(n, d) = V(m, d)",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Real]]("d")
				n := b.FixAs[Nat]("n")
				m := b.FixAs[Nat]("m")
				given := b.Conjuncts(
					b.Assume(),
					"d is a site of J",
					"n is one of the words",
					"m is one of the words",
					"n and m show the same values on the legs at d")
				sameValues := b.Have(
					"each value shown at d agrees on n and m",
					"∀i:num. i < M ∧ d ∈ S(i) ⇒ Λ(i, n) = Λ(i, m)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						block := c.Conjuncts(
							c.Assume(),
							"i is one of the blocks",
							"d lies in S(i)")
						t, numbered := c.UnpackAs[Nat](GroupPremises(given[0], listing[1].At(d)), "t")
						number := c.Conjuncts(
							numbered,
							"t lies below card(J)",
							"d is the listed site s(t)")
						leg := c.TermAs[Nat]("«start»(i) + 2 + t")
						nextBlock := c.Have(
							"the block i + 1 starts no later than the legs of M blocks end",
							"(i + 1) * (card(J) + 2) ≤ M * (card(J) + 2)",
							ByArith(block[0]))
						isLeg := c.Have(
							"so the leg at the offset 2 + t of the block i is one of the legs",
							"«start»(i) + 2 + t < «start»(M)",
							ByArith(number[0], nextBlock))
						atSite := c.Have(
							"it stands at d",
							"z(«start»(i) + 2 + t) = d",
							By(number[0], number[1], block[1], runSites.At(i, t)))
						sameOnLeg := c.Have(
							"so n and m show one value on it",
							"f(«start»(i) + 2 + t, n) = f(«start»(i) + 2 + t, m)",
							By(isLeg, atSite, given[3].At(leg)))
						c.Show(
							"which is the value of the block i",
							ByArith(number[0], sameOnLeg, blockLegs.At(i, c.TermAs[Nat]("2 + t"))))
					}))
				b.Show(
					"and the values shown at d determine the label there",
					By(given[0], given[1], given[2], sameValues, readsApart.At(d, n, m)))
			}))

		// The three laws.
		nonempty := a.Have(
			"J holds u",
			"J ≠ ∅",
			BySets(uIn))
		indicatorBound := a.Have(
			"the tensor of the labels is worth at most the words on all the legs, grouped at their sites",
			"p(site_indicator(field_ring(K), {n:num | n < N}, V)) ≤ "+
				"p(site_group(field_ring(K), «words»(«start»(M)), z))",
			By(
				functional,
				finite,
				inPlane,
				nonempty,
				positive,
				belowBounds,
				legsIn,
				trivial,
				separates,
				readsOnLegs,
				At(WordValuesIndicatorBound, K, ν, p, N, a.TermAs[Nat]("«start»(M)"), f, q, z, J, V)))
		legsInPlane := a.Have(
			"every leg stands in the plane",
			"∀j:num. j < «start»(M) ⇒ z(j) ∈ vec_plane",
			BySets(legsIn, inPlane))
		seedsAtStart := a.Have(
			"the first two legs of a block stand at the sites of the legs 0 and 1",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < M",
				},
				Conclusion: "(z(«start»(i)) = z(0) ∨ z(«start»(i)) = z(1)) ∧ " +
					"(z(«start»(i) + 1) = z(0) ∨ z(«start»(i) + 1) = z(1))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				b.Show(
					"at u, and at v or at u",
					By(firstSites, seedSites.At(i)))
			}))
		blocksBound := a.Have(
			"the words on all the legs are worth at most the "+
				"words on the legs 0 and 1 plus the costs of the blocks",
			"p(site_group(field_ring(K), «words»(«start»(M)), z)) ≤ "+
				"p(site_group(field_ring(K), «words»(2), z)) + (Σ_{i<M} «cost»(i))",
			By(
				functional,
				positive,
				numbers,
				belowBounds,
				legsInPlane,
				blockLegs,
				seedsAtStart,
				At(WordValuesBlocks, K, ν, p, N, a.TermAs[Nat]("card(J)"), f, q, z, Λ, Q, M)))
		firstInPlane := a.Have(
			"the legs 0 and 1 stand in the plane",
			"z(0) ∈ vec_plane ∧ z(1) ∈ vec_plane",
			ByArith(legsInPlane.At(zero), legsInPlane.At(one)))
		startValue := a.Have(
			"the words on the legs 0 and 1 are worth the width of their two sites times log N",
			"p(site_group(field_ring(K), «words»(2), z)) = plane_width({z(0), z(1)}) * log(&N)",
			By(
				functional,
				positive,
				numbers,
				firstBounds,
				firstInPlane,
				At(WordValuesStart, K, ν, p, N, f, q, z)))
		startWidth := a.Have(
			"and those two sites are u and v",
			"plane_width({z(0), z(1)}) = plane_width({u, v})",
			By(Normalized, firstSites))

		// The cost of a block: its legs stand exactly at the sites of S(i).
		blockCost := a.Have(
			"the block i costs the width of S(i) less that of its first two sites, times log Q(i)",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < M",
				},
				Conclusion: "«cost»(i) = (plane_width(S(i)) - plane_width({u, COND(v ∈ S(i), v, u)})) * log(&Q(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				isBlock := b.Assume()
				set := b.TermAs[Set[Fun[Nat, Real]]]("S(i)")
				seeds := b.TermAs[Set[Fun[Nat, Real]]]("«seeds»(i)")
				run := b.TermAs[Set[Fun[Nat, Real]]]("«run»(i)")
				second := b.TermAs[Fun[Nat, Real]]("COND(v ∈ S(i), v, u)")
				seedsAre := b.Have(
					"the sites of its first two legs are u and v, or u alone where v is not in S(i)",
					"«seeds»(i) = {u, COND(v ∈ S(i), v, u)}",
					By(seedSites.At(i)))
				seedsInSet := b.Have(
					"both lie in S(i)",
					"u ∈ S(i) ∧ COND(v ∈ S(i), v, u) ∈ S(i)",
					By(isBlock, sitesIn.At(i)))
				seedsInside := b.Have(
					"so the first two sites lie in S(i)",
					"«seeds»(i) ⊆ S(i)",
					By(
						seedsAre,
						seedsInSet,
						set_order.SingSubset.At(set, second),
						set_order.InsertSubset.At(b.TermAs[Set[Fun[Nat, Real]]]("{COND(v ∈ S(i), v, u)}"), set, u)))
				runInSet := b.Have(
					"each of the remaining legs stands at a site of S(i)",
					"∀t:num. t < card(J) ⇒ z(«start»(i) + 2 + t) ∈ S(i)",
					Derive(func(c *Argument) {
						t := c.FixAs[Nat]("t")
						isListed := c.Assume()
						c.Show(
							"at the listed site s(t) where that lies in S(i), and at u otherwise",
							By(isListed, seedsInSet, runSites.At(i, t)))
					}))
				runInside := b.Have(
					"so the remaining sites lie in S(i)",
					"«run»(i) ⊆ S(i)",
					BySets(runInSet))
				covered := b.Have(
					"and every site of S(i) is the site of one of the remaining legs",
					"S(i) ⊆ «run»(i)",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						xIn := c.Assume()
						t, numbered := c.ObtainAs[Nat](
							"the number of x in the list of J",
							"∃t:num. t < card(J) ∧ s(t) = x",
							BySets(isBlock, xIn, sitesIn.At(i), listing[1].At(x)))
						number := c.Conjuncts(
							numbered,
							"t lies below card(J)",
							"x is the listed site s(t)")
						atSite := c.Have(
							"the leg at the offset 2 + t stands at x",
							"z(«start»(i) + 2 + t) = x",
							By(number[0], number[1], xIn, runSites.At(i, t)))
						c.Show(
							"so x is one of the remaining sites",
							BySets(number[0], atSite))
					}))
				union := b.Have(
					"the legs of the block stand exactly at the sites of S(i)",
					"«seeds»(i) ∪ «run»(i) = S(i)",
					By(
						seedsInside,
						runInside,
						covered,
						set_order.UnionSubset.At(seeds, run, set),
						set_order.SubsetUnion.At(run, seeds),
						set_order.SubsetTrans.At(set, run, b.TermAs[Set[Fun[Nat, Real]]]("«seeds»(i) ∪ «run»(i)")),
						set_order.SubsetAntisym.At(b.TermAs[Set[Fun[Nat, Real]]]("«seeds»(i) ∪ «run»(i)"), set)))
				b.Show(
					"the cost of the block, with its two sets of sites read off",
					By(seedsAre, union))
			}))
		costs := a.BigOpAs[Nat, Real]("Σ_{i<M} «cost»(i)")
		growths := a.BigOpAs[Nat, Real](
			"Σ_{i<M} (plane_width(S(i)) - plane_width({u, COND(v ∈ S(i), v, u)})) * log(&Q(i))")
		total := a.Have(
			"the costs of the blocks add up to the sum of the bound",
			"(Σ_{i<M} «cost»(i)) = "+
				"Σ_{i<M} (plane_width(S(i)) - plane_width({u, COND(v ∈ S(i), v, u)})) * log(&Q(i))",
			By(blockCost, real_sum.Congruence.At(costs.Range(), costs.Summand(), growths.Summand())))
		a.Show(
			"the labels against the words on all the legs, the blocks, and the legs 0 and 1 on u and v",
			ByArith(indicatorBound, blocksBound, startValue, startWidth, total))
	}),
})}

// SharedLettersPartBound — the tensor sharing the letters of a nonempty set P of words, the letter
// of the variable i at the sites Z(i) and a value g at the sites Y, all in a finite set J of the
// plane, is worth at most the sum of the widths of the Z(i) times log card(X(i)), plus the width
// of Y times log card(P), less the distance of two points u, v of every Z(i), u also in Y, times
// log(1/σ), σ the share of P among all words. Number the words of P, the letters of each alphabet
// and the values of g on P. The tensor is then the tensor of the numbered words (IndicatorImage),
// and the label of a numbered word at a site is read off m + 1 values: the number of its letter at
// the variable i, shown at Z(i), and the number of its value of g, shown at Y; the labels at u, and
// those at v, give every letter and so the word. WordValuesSharedBound prices this tensor at the
// distance of u and v times log card(P) plus, for the variable i, the width of Z(i) less that
// distance times log card(X(i)), and for g the width of Y less a width that is not negative, times
// log card(P).
var SharedLettersPartBound = sharedLettersPartBoundThm{family.Add(registry.ProofEntry{
	Name: "SharedLettersPartBound",
	Key:  "prop_a7a281314200b6e5",
	Reading: "The tensor sharing the letters of a set P of words, the letter of the variable i " +
		"at the sites Z(i) and a value g at the sites Y, is worth at most the sum of the widths of " +
		"the Z(i) times log card(X(i)), plus the width of Y times log card(P), less the distance " +
		"of two points u, v common to every Z(i) times log(1/σ), σ the share of P among all words.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀X:(num → set(num)). " +
			"∀Z:(num → set(num → real)). " +
			"∀Y:set(num → real). " +
			"∀g:((num → num) → num). " +
			"∀P:set(num → num). " +
			"∀W:((num → num) → (num → real) → num → num). " +
			"∀J:set(num → real). " +
			"∀u v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(J)",
			"J ⊆ vec_plane",
			"u ∈ J",
			"v ∈ J",
			"∀i:num. i < m ⇒ finite(X(i)) ∧ Z(i) ⊆ J ∧ u ∈ Z(i) ∧ v ∈ Z(i)",
			"Y ⊆ J",
			"u ∈ Y",
			"P ⊆ indexed_functions({i:num | i < m}, λi:num. 0, X)",
			"P ≠ ∅",
			"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ J ⇒ W(x, d) = λk:num. 0",
			"∀x y:(num → num). ∀d:(num → real). " +
				"    x ∈ P ∧ y ∈ P ∧ d ∈ J ⇒ " +
				"    (W(x, d) = W(y, d) ⇔ (∀i:num. i < m ∧ d ∈ Z(i) ⇒ x(i) = y(i)) ∧ (d ∈ Y ⇒ g(x) = g(y)))",
		},
		Conclusion: "p(site_indicator(field_ring(K), P, W)) ≤ " +
			"(Σ_{i<m} plane_width(Z(i)) * log(&card(X(i)))) + " +
			"plane_width(Y) * log(&card(P)) - " +
			"plane_width({u, v}) * ((Σ_{i<m} log(&card(X(i)))) - log(&card(P)))",
		Abbrev: Abbrev{
			// The labels of the word of number n.
			{Name: "numbered", Text: "λn:num. W(e(n))"},
			// Where the value i is shown: the letter of the variable i at Z(i), the value of g at Y.
			{Name: "sites", Text: "λi:num. COND(i < m, Z(i), Y)"},
			// How many values it takes at most.
			{Name: "bounds", Text: "λi:num. COND(i < m, card(X(i)), card(P))"},
			// The value i of the word of number n: the number of its letter at the variable i, and
			// the number of its value of g.
			{Name: "values", Text: "λi:num. λn:num. COND(i < m, H(i, e(n)(i)), γ(g(e(n))))"},
			// What the value i costs: the width of its sites less that of u with v, or of u alone
			// where v is not among them, times the log of its bound.
			{Name: "growth", Text: "λi:num. " +
				"    (plane_width(«sites»(i)) - plane_width({u, COND(v ∈ «sites»(i), v, u)})) * log(&«bounds»(i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m *Expr[Nat],
		X *Arrow[Nat, Set[Nat]],
		Z *Arrow[Nat, Set[Fun[Nat, Real]]],
		Y *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Nat], Nat],
		P *Expr[Set[Fun[Nat, Nat]]],
		W *Expr[Fun3[Fun[Nat, Nat], Fun[Nat, Real], Nat, Nat]],
		J *Expr[Set[Fun[Nat, Real]]],
		u, v *Expr[Fun[Nat, Real]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		finite, inPlane, uIn, vIn, variables, yIn, uInY, words, nonempty, trivial, labels Fact,
	) {
		zero := a.TermAs[Nat]("0")
		numbers := a.TermAs[Set[Nat]]("{n:num | n < card(P)}")
		indices := a.TermAs[Set[Nat]]("{i:num | i < m}")
		noLetters := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")

		// Number the words of P, the letters of each alphabet and the values of g on P.
		finiteP := a.Have(
			"P is finite, a set of choices of letters from finite alphabets",
			"finite(P)",
			By(
				variables,
				words,
				num_segment.FiniteBelowStrict.At(m),
				indexed_functions.IndexedFunctionsFinite.At(indices, noLetters, X),
				finite_set.FiniteSubset.At(
					P,
					a.TermAs[Set[Fun[Nat, Nat]]]("indexed_functions({i:num | i < m}, λi:num. 0, X)"))))
		e, listed := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"number the words of P below card(P)",
			"∃e:(num → num → num). "+
				"    (∀n:num. n < card(P) ⇒ e(n) ∈ P) ∧ "+
				"    (∀x:(num → num). x ∈ P ⇒ ∃n:num. n < card(P) ∧ e(n) = x) ∧ "+
				"    injective_on({n:num | n < card(P)}, e)",
			By(finiteP, num_segment.FiniteEnumeration.At(P)))
		listing := a.Conjuncts(
			listed,
			"the numbered words lie in P",
			"every word of P has a number",
			"and only one")
		positive := a.Have(
			"P has a word",
			"0 < card(P)",
			ByArith(finiteP, nonempty, cardinality.CardEqZero.At(P)))
		isImage := a.Have(
			"P is the set of the numbered words",
			"P = image(e, {n:num | n < card(P)})",
			BySets(listing[1], listing[0]))
		reindexed := a.Have(
			"so its tensor is the tensor of the numbered words",
			"site_indicator(field_ring(K), P, W) = "+
				"site_indicator(field_ring(K), {n:num | n < card(P)}, «numbered»)",
			By(isImage, At(site_tensor.IndicatorImage, a.TermAs[RingOps[A]]("field_ring(K)"), numbers, e, W)))
		numberings := a.Have(
			"each alphabet is numbered below its size",
			"∀i:num. i < m ⇒ (∃h:(num → num). injective_on(X(i), h) ∧ (∀x:num. x ∈ X(i) ⇒ h(x) < card(X(i))))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				isVariable := b.Assume()
				b.Show(
					"a finite set is numbered from 0",
					ByArith(
						isVariable,
						variables.At(i),
						num_segment.FiniteNumberingFrom.At(b.TermAs[Set[Nat]]("X(i)"), zero)))
			}))
		_, letterNumbers := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"choose a numbering H(i) of the alphabet of each variable",
			"∃H:(num → num → num). ∀i:num. "+
				"    i < m ⇒ injective_on(X(i), H(i)) ∧ (∀x:num. x ∈ X(i) ⇒ H(i, x) < card(X(i)))",
			By(numberings))
		γ, gNumbered := a.ObtainAs[Fun[Nat, Nat]](
			"number the values of g on P below their count",
			"∃γ:(num → num). "+
				"    injective_on(image(g, P), γ) ∧ (∀y:num. y ∈ image(g, P) ⇒ γ(y) < card(image(g, P)))",
			ByArith(
				finiteP,
				finite_set.FiniteImage.At(g, P),
				num_segment.FiniteNumberingFrom.At(a.TermAs[Set[Nat]]("image(g, P)"), zero)))
		valueNumbers := a.Conjuncts(
			gNumbered,
			"γ tells the values of g on P apart",
			"the number of a value lies below their count")
		fewValues := a.Have(
			"g takes at most card(P) values on P",
			"card(image(g, P)) ≤ card(P)",
			By(finiteP, cardinality.CardImageLe.At(g, P)))
		letters := a.Have(
			"the letters of a numbered word lie in the alphabets",
			"∀n i:num. n < card(P) ∧ i < m ⇒ e(n)(i) ∈ X(i)",
			BySets(listing[0], words, indexed_functions.IndexedFunctionsCoordinate))
		gValues := a.Have(
			"the value of g at a numbered word is one of its values on P",
			"∀n:num. n < card(P) ⇒ g(e(n)) ∈ image(g, P)",
			BySets(listing[0]))
		wordsIn := a.Have(
			"a numbered word is a choice of letters",
			"∀n:num. n < card(P) ⇒ e(n) ∈ indexed_functions({i:num | i < m}, λi:num. 0, X)",
			BySets(listing[0], words))

		// The numbered words meet the conditions of the shared values bound.
		trivialOff := a.Have(
			"off J a numbered word carries λi. 0",
			"∀n:num. ∀d:(num → real). n < card(P) ∧ d ∉ J ⇒ «numbered»(n, d) = λi:num. 0",
			By(listing[0], trivial))
		siteSets := a.Have(
			"each value is shown at sites of J, among them u",
			"∀i:num. i < m + 1 ⇒ «sites»(i) ⊆ J ∧ u ∈ «sites»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"the letter of a variable, at Z(i)",
					func(c *Argument, isVariable Fact) {
						c.Show(
							"Z(i) lies in J and holds u",
							ByArith(isVariable, variables.At(i)))
					})
				b.Otherwise(
					"the value of g, at Y",
					func(c *Argument, isLast Fact) {
						c.Show(
							"Y lies in J and holds u",
							ByArith(isLast, yIn, uInY))
					})
			}))
		valueBounds := a.Have(
			"each value of a numbered word lies below its bound",
			"∀i n:num. i < m + 1 ∧ n < card(P) ⇒ «values»(i, n) < «bounds»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				n := b.FixAs[Nat]("n")
				given := b.Conjuncts(
					b.Assume(),
					"i is a variable, or m for the value of g",
					"n is the number of a word")
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"the number of a letter of X(i) lies below card(X(i))",
					func(c *Argument, isVariable Fact) {
						c.Show(
							"and the letter of the word at i is a letter of X(i)",
							ByArith(isVariable, given[1], letters.At(n, i), letterNumbers.At(i)))
					})
				b.Otherwise(
					"the number of a value of g lies below their count, at most card(P)",
					func(c *Argument, isLast Fact) {
						c.Show(
							"and the value of g at the word is one of its values on P",
							ByArith(isLast, given[1], gValues.At(n), valueNumbers[1].At(c.TermAs[Nat]("g(e(n))")), fewValues))
					})
			}))
		labelToValue := a.Have(
			"two numbered words with one label at a site where a value is shown have that value in common",
			Statement{
				Binders: "∀i:num. ∀d:(num → real). ∀n k:num.",
				Hypotheses: []string{
					"i < m + 1",
					"d ∈ «sites»(i)",
					"n < card(P)",
					"k < card(P)",
					"«numbered»(n, d) = «numbered»(k, d)",
				},
				Conclusion: "«values»(i, n) = «values»(i, k)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				d := b.FixAs[Fun[Nat, Real]]("d")
				n := b.FixAs[Nat]("n")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Assume(),
					"i is a variable, or m for the value of g",
					"the value i is shown at d",
					"n is the number of a word",
					"k is the number of a word",
					"the two words carry one label at d")
				dIn := b.Have(
					"d is a site of J",
					"d ∈ J",
					BySets(given[0], given[1], siteSets.At(i)))
				agree := b.Have(
					"so the two words have the same letters at the "+
						"variables shown at d, and one value of g if d lies in Y",
					"(∀i:num. i < m ∧ d ∈ Z(i) ⇒ e(n)(i) = e(k)(i)) ∧ (d ∈ Y ⇒ g(e(n)) = g(e(k)))",
					By(
						given[2],
						given[3],
						dIn,
						given[4],
						listing[0].At(n),
						listing[0].At(k),
						labels.At(b.TermAs[Fun[Nat, Nat]]("e(n)"), b.TermAs[Fun[Nat, Nat]]("e(k)"), d)))
				shared := b.Conjuncts(
					agree,
					"the same letters at the variables shown at d",
					"one value of g if d lies in Y")
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"a variable whose letter is shown at d: the two words have one letter there",
					func(c *Argument, isVariable Fact) {
						c.Show(
							"so the two numbers of that letter agree",
							ByArith(isVariable, given[1], shared[0].At(i)))
					})
				b.Otherwise(
					"the value of g, shown at d: the two words have one value of g",
					func(c *Argument, isLast Fact) {
						c.Show(
							"so the two numbers of that value agree",
							ByArith(isLast, given[1], shared[1]))
					})
			}))
		toldApart := a.Have(
			"the labels at u, and the labels at v, tell the numbered words apart",
			Statement{
				Binders: "∀n k:num.",
				Hypotheses: []string{
					"n < card(P)",
					"k < card(P)",
					"«numbered»(n, u) = «numbered»(k, u) ∨ «numbered»(n, v) = «numbered»(k, v)",
				},
				Conclusion: "n = k",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Assume(),
					"n is the number of a word",
					"k is the number of a word",
					"the two words carry one label at u, or one label at v")
				wordN := b.TermAs[Fun[Nat, Nat]]("e(n)")
				wordK := b.TermAs[Fun[Nat, Nat]]("e(k)")
				sameLetters := b.Have(
					"the two words have the same letter at every variable",
					"∀i:num. i < m ⇒ e(n)(i) = e(k)(i)",
					given[2].SplitDisj(
						LeftHolds(
							"one label at u, a site of every Z(i)",
							Given(func(c *Argument, atU Fact) {
								c.Show(
									"the letters shown at u are those of all the variables",
									By(
										given[0],
										given[1],
										uIn,
										atU,
										variables,
										listing[0].At(n),
										listing[0].At(k),
										labels.At(wordN, wordK, u)))
							})),
						RightHolds(
							"one label at v, a site of every Z(i)",
							Given(func(c *Argument, atV Fact) {
								c.Show(
									"the letters shown at v are those of all the variables",
									By(
										given[0],
										given[1],
										vIn,
										atV,
										variables,
										listing[0].At(n),
										listing[0].At(k),
										labels.At(wordN, wordK, v)))
							}))))
				sameWord := b.Have(
					"so they are one word",
					"e(n) = e(k)",
					By(
						given[0],
						given[1],
						sameLetters,
						wordsIn.At(n),
						wordsIn.At(k),
						indexed_functions.IndexedFunctionsExtensional.At(indices, noLetters, X, wordN, wordK)))
				b.Show(
					"and no word has two numbers",
					By(given[0], given[1], sameWord, listing[2], functions.InjectiveOnDef.At(numbers, e)))
			}))
		valuesToLabel := a.Have(
			"two numbered words with the same values shown at a site of J carry one label there",
			Statement{
				Binders: "∀d:(num → real). ∀n k:num.",
				Hypotheses: []string{
					"d ∈ J",
					"n < card(P)",
					"k < card(P)",
					"∀i:num. i < m + 1 ∧ d ∈ «sites»(i) ⇒ «values»(i, n) = «values»(i, k)",
				},
				Conclusion: "«numbered»(n, d) = «numbered»(k, d)",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Real]]("d")
				n := b.FixAs[Nat]("n")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Assume(),
					"d is a site of J",
					"n is the number of a word",
					"k is the number of a word",
					"the two words have the same values shown at d")
				sameLetters := b.Have(
					"they have the same letter at each variable shown at d",
					"∀i:num. i < m ∧ d ∈ Z(i) ⇒ e(n)(i) = e(k)(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						shownAt := c.Conjuncts(
							c.Assume(),
							"i is a variable",
							"its letter is shown at d")
						sameNumber := c.Have(
							"the two letters have one number",
							"H(i, e(n)(i)) = H(i, e(k)(i))",
							ByArith(shownAt[0], shownAt[1], given[3].At(i)))
						c.Show(
							"and the numbering of X(i) tells its letters apart",
							By(
								shownAt[0],
								given[1],
								given[2],
								sameNumber,
								letters.At(n, i),
								letters.At(k, i),
								letterNumbers.At(i),
								functions.InjectiveOnDef.At(c.TermAs[Set[Nat]]("X(i)"), c.TermAs[Fun[Nat, Nat]]("H(i)"))))
					}))
				sameValue := b.Have(
					"and one value of g if d lies in Y",
					"d ∈ Y ⇒ g(e(n)) = g(e(k))",
					Derive(func(c *Argument) {
						dInY := c.Assume()
						sameNumber := c.Have(
							"the two values of g have one number",
							"γ(g(e(n))) = γ(g(e(k)))",
							ByArith(dInY, given[3].At(m)))
						c.Show(
							"and γ tells the values of g apart",
							By(
								given[1],
								given[2],
								sameNumber,
								gValues.At(n),
								gValues.At(k),
								valueNumbers[0],
								functions.InjectiveOnDef.At(c.TermAs[Set[Nat]]("image(g, P)"), γ)))
					}))
				b.Show(
					"which is when two words of P carry one label at d",
					By(
						given[1],
						given[2],
						given[0],
						sameLetters,
						sameValue,
						listing[0].At(n),
						listing[0].At(k),
						labels.At(b.TermAs[Fun[Nat, Nat]]("e(n)"), b.TermAs[Fun[Nat, Nat]]("e(k)"), d)))
			}))
		bound := a.Have(
			"the tensor of the numbered words is worth at most the distance "+
				"of u and v times log card(P) plus the costs of the values",
			"p(site_indicator(field_ring(K), {n:num | n < card(P)}, «numbered»)) ≤ "+
				"plane_width({u, v}) * log(&card(P)) + (Σ_{i<m + 1} «growth»(i))",
			By(
				functional,
				finite,
				inPlane,
				uIn,
				vIn,
				positive,
				trivialOff,
				toldApart,
				siteSets,
				valueBounds,
				labelToValue,
				valuesToLabel,
				At(
					WordValuesSharedBound,
					K,
					ν,
					p,
					a.TermAs[Nat]("card(P)"),
					a.TermAs[Nat]("m + 1"),
					a.TermAs[Fun2[Nat, Nat, Nat]]("«values»"),
					a.TermAs[Fun[Nat, Nat]]("«bounds»"),
					a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("«sites»"),
					J,
					a.TermAs[Fun3[Nat, Fun[Nat, Real], Nat, Nat]]("«numbered»"),
					u,
					v)))

		// The costs: a variable's letter, shown at Z(i) with u and v, and the value of g, shown at Y.
		variableCost := a.Have(
			"the letter of the variable i costs the width of Z(i) "+
				"less the distance of u and v, times log card(X(i))",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < m",
				},
				Conclusion: "«growth»(i) = " +
					"plane_width(Z(i)) * log(&card(X(i))) - plane_width({u, v}) * log(&card(X(i)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				isVariable := b.Assume()
				b.Show(
					"its sites are Z(i), which holds v, and its bound is card(X(i))",
					ByArith(isVariable, variables.At(i)))
			}))
		costs := a.BigOpAs[Nat, Real]("Σ_{i<m} «growth»(i)")
		weights := a.BigOpAs[Nat, Real]("Σ_{i<m} plane_width(Z(i)) * log(&card(X(i)))")
		logs := a.BigOpAs[Nat, Real]("Σ_{i<m} log(&card(X(i)))")
		variableCosts := a.Have(
			"summed over the variables: the widths of the Z(i) less the distance of u and v, times the logs",
			"(Σ_{i<m} «growth»(i)) = "+
				"(Σ_{i<m} plane_width(Z(i)) * log(&card(X(i)))) - plane_width({u, v}) * (Σ_{i<m} log(&card(X(i))))",
			ByArith(
				variableCost,
				num_segment.FiniteBelowStrict.At(m),
				real_sum.Congruence.At(
					costs.Range(),
					costs.Summand(),
					a.TermAs[Fun[Nat, Real]](
						"λi:num. plane_width(Z(i)) * log(&card(X(i))) - plane_width({u, v}) * log(&card(X(i)))")),
				real_sum.Sub.At(
					costs.Range(),
					weights.Summand(),
					a.TermAs[Fun[Nat, Real]]("λi:num. plane_width({u, v}) * log(&card(X(i)))")),
				real_sum.ScalarLeft.At(a.TermAs[Real]("plane_width({u, v})"), logs.Summand(), logs.Range())))
		lastCost := a.Have(
			"and the value of g costs the width of Y less that of u with v, or of u alone, times log card(P)",
			"(Σ_{i<m + 1} «growth»(i)) = "+
				"(Σ_{i<m} «growth»(i)) + (plane_width(Y) - plane_width({u, COND(v ∈ Y, v, u)})) * log(&card(P))",
			ByArith(real_sum.BelowClauses.At(costs.Summand())))
		other := a.TermAs[Fun[Nat, Real]]("COND(v ∈ Y, v, u)")
		single := a.TermAs[Set[Fun[Nat, Real]]]("{COND(v ∈ Y, v, u)}")
		pair := a.TermAs[Set[Fun[Nat, Real]]]("{u, COND(v ∈ Y, v, u)}")
		otherIn := a.Have(
			"the site beside u there, v or u again, lies in J",
			"COND(v ∈ Y, v, u) ∈ J",
			By(uIn, vIn))
		pairIn := a.Have(
			"so the two sites lie in J",
			"{u, COND(v ∈ Y, v, u)} ⊆ J",
			By(uIn, otherIn, set_order.SingSubset.At(J, other), set_order.InsertSubset.At(single, J, u)))
		pairWidth := a.Have(
			"and their width is not negative",
			"&0 ≤ plane_width({u, COND(v ∈ Y, v, u)})",
			By(
				functional,
				finite,
				inPlane,
				pairIn,
				finite_set.FiniteSubset.At(pair, J),
				set_order.SubsetTrans.At(pair, J, a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")),
				set_algebra.InsertNotEmpty.At(single, u),
				tensor_functional.PlaneWidthNonneg.At(K, ν, p, pair)))
		logNonneg := a.Have(
			"nor is log card(P), P having a word",
			"&0 ≤ log(&card(P))",
			ByArith(positive, real_exp_log.LogNonneg.At(a.TermAs[Real]("&card(P)"))))
		a.Do(reindexed.Rw())
		a.Show(
			"the bound of the numbered words, the two sums of costs, and the two signs",
			ByArith(bound, variableCosts, lastCost, pairWidth, logNonneg))
	}),
})}
