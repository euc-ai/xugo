// word_values.go — the tensor of N numbered words on numbered legs, each leg showing one value of
// the word: its format, and the words on one more leg.
//
// The tensor of numbered words on two legs that show the number of the word: the diagonal, priced
// at the width of the two sites.
//
// The tensor of numbered words with one more leg at a site where a leg shows the number of the
// word: the new leg costs nothing.
//
// The tensor of numbered words with one more leg showing a value already read at some sites: the
// step of the tap bound.
//
// The tensor of numbered words with a run of legs showing one value already read at some sites: the
// tap bounds of the run telescope.
//
// The tensor of numbered words grown block by block, each block of legs showing one value of the
// word: what the blocks cost.

package numbered_words

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tap"
	"github.com/euc-ai/xugo/library/registry"
)

// WordValuesOn — the tensor of N > 0 numbered words on k legs, the leg j showing the label of the
// value f(j, n) of the word n among the q(j) number labels, with coefficient one at the words and
// zero elsewhere, is a nonzero tensor on the legs below k over a field, the values being below
// their bounds. A word is a choice of labels, leg by leg, so the coefficient vanishes off the
// choices; and the first word carries the coefficient one, which is not zero.
var WordValuesOn = wordValuesOnThm{family.Add(registry.ProofEntry{
	Name: "WordValuesOn",
	Key:  "prop_f3ca9651a872c96a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀N k:num. ∀f:(num → num → num). ∀q:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"0 < N",
			"∀j n:num. j < k ∧ n < N ⇒ f(j, n) < q(j)",
		},
		Conclusion: "site_tensor_on(field_ring(K), {j:num | j < k}, «words»(k)) ∧ " +
			"site_nonzero(field_ring(K), «words»(k))",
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
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		N, k *Expr[Nat],
		f *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		positive, below Fact,
	) {
		ring := field.RingOn.Read(isField)
		choice := a.Have(
			"a word is a choice of labels on the k legs",
			Statement{
				Binders: "∀y:(num → num → num). ∀n:num.",
				Hypotheses: []string{
					"n < N",
					"∀j:num. y(j) = COND(j < k, number_label(f(j, n)), λl:num. 0)",
				},
				Conclusion: "y ∈ indexed_functions({j:num | j < k}, λj:num. λl:num. 0, «words»(k).labels)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				n := b.FixAs[Nat]("n")
				word := b.Conjuncts(
					b.Assume(),
					"n is one of the N words",
					"y shows the values of the word n")
				pointwise := b.Have(
					"leg by leg y carries a label of the leg, and the empty label from k on",
					"∀j:num. (j < k ⇒ y(j) ∈ «words»(k).labels(j)) ∧ (¬(j < k) ⇒ y(j) = (λl:num. 0))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < k"))
						c.When(
							"on a leg y carries the label of a value below the bound of the leg",
							func(d *Argument, leg Fact) {
								letter := d.Have(
									"the label of a value below q(j) is one of the q(j) number labels",
									"number_label(f(j, n)) ∈ number_labels(q(j))",
									By(below.At(j, n), leg, word[0], site_tensor.NumberLabelsDef))
								d.Show(
									"a label of the leg",
									ByArith(word[1].At(j), leg, letter))
							})
						c.Otherwise(
							"past the legs y carries the empty label",
							func(d *Argument, past Fact) {
								d.Show(
									"the one label there",
									ByArith(past, word[1].At(j)))
							})
					}))
				b.Show(
					"so y is a choice of the labels",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(pointwise))
			}))
		a.Show(
			"a tensor on the legs below k, and not zero",
			SplitConj(
				Case(
					"the five clauses of a tensor on the legs below k",
					Simp(Fwd(site_tensor.SiteTensorOnDef)),
					SplitConjAll(
						Case(
							"finitely many legs",
							By(num_segment.FiniteBelowStrict)),
						Case(
							"finitely many labels on each leg: the number labels below its bound, or the empty label",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("s")
								b.Show(
									"each of the two is finite",
									By(site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("q(s)")), finite_set.FiniteSing))
							})),
						Case(
							"from k on a leg carries the empty label alone",
							ByArith()),
						Case(
							"a coefficient is one or zero, both in K",
							By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring), field.FieldRingDef)),
						Case(
							"off the choices of labels there is no word, and the coefficient is zero",
							By(choice)))),
				Case(
					"the first word carries the coefficient one, which is not zero",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(site_tensor.SiteNonzeroDef)))
						b.Take(b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < k, number_label(f(j, 0)), λl:num. 0)"))
						b.Show(
							"it is the word 0, and one is not zero in a field",
							By(positive, field.OneNotZeroOn.Read(isField)))
					}))))
	}),
})}

// WordValuesStep — the words on k + 1 legs are the words on k legs with the leg k carrying the label
// of its value, read off a leg r below k that shows the number of the word: the coefficient of the
// words on k + 1 legs at a choice u of labels is the coefficient of the words on k legs at u with
// the leg k dropped, where the leg k of u shows the value of the number the leg r shows, and zero
// elsewhere. A word on k + 1 legs shows its number at the leg r and its value at the leg k, and with
// the leg k dropped it is the word on k legs; a choice that is the word n with the leg k dropped is
// the word n on k + 1 legs once its leg k shows the value of n.
var WordValuesStep = wordValuesStepThm{family.Add(registry.ProofEntry{
	Name: "WordValuesStep",
	Key:  "prop_28052a0f1b7c728",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀N k r:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀u:(num → num → num).",
		Hypotheses: []string{
			"r < k",
			"∀n:num. n < N ⇒ f(r, n) = n",
		},
		Conclusion: "«words»(k + 1).coeff(u) = " +
			"COND(u(k) = number_label(f(k, u(r, 0))), «words»(k).coeff(«dropped»(u)), K.zero)",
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
			// A choice of labels with the label of the leg k dropped to the empty label.
			{Name: "dropped", Text: "λw:(num → num → num). λj:num. COND(j = k, λl:num. 0, w(j))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		N, k, r *Expr[Nat],
		f *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		u *Arrow2[Nat, Nat, Nat],
		isBelow, shows Fact,
	) {
		atZero := a.Have(
			"a number label shows its number at the place 0",
			"∀n:num. number_label(n, 0) = n",
			By(site_tensor.NumberLabelDef))

		extended := a.Have(
			"a word on k + 1 legs shows its number at the leg r and its value "+
				"at the leg k, and with the leg k dropped it is the word on k legs",
			Statement{
				Binders: "∀w:(num → num → num). ∀n:num.",
				Hypotheses: []string{
					"n < N",
					"∀j:num. w(j) = COND(j < k + 1, number_label(f(j, n)), λl:num. 0)",
				},
				Conclusion: "w(r, 0) = n ∧ " +
					"w(k) = number_label(f(k, n)) ∧ " +
					"(∀j:num. «dropped»(w, j) = COND(j < k, number_label(f(j, n)), λl:num. 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("w")
				n := b.FixAs[Nat]("n")
				word := b.Conjuncts(
					b.Assume(),
					"n is one of the N words",
					"w shows its values on the k + 1 legs")
				b.Show(
					"the three readings of the word",
					SplitConjAll(
						Case(
							"the leg r shows the label of the number n, which shows n at the place 0",
							ByArith(word[1].At(r), atZero.At(n), shows.At(n), word[0], isBelow)),
						Case(
							"the leg k shows the value of n",
							ByArith(word[1].At(k))),
						Case(
							"with the leg k dropped, w shows the values of n below k and the empty label from k on",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								c.Cases(c.TermAs[Bool]("j < k"))
								c.When(
									"a leg below k keeps the label of w",
									func(d *Argument, isBelow Fact) {
										d.Show(
											"which is the label of the value of n",
											ByArith(word[1].At(j), isBelow))
									})
								c.Otherwise(
									"from k on",
									func(d *Argument, notBelow Fact) {
										d.Cases(d.TermAs[Bool]("j = k"))
										d.When(
											"the leg k is dropped",
											func(e *Argument, atTap Fact) {
												e.Show(
													"both sides are the empty label",
													ByArith(atTap))
											})
										d.Otherwise(
											"past the leg k",
											func(e *Argument, notTap Fact) {
												e.Show(
													"w carries the empty label",
													ByArith(word[1].At(j), notBelow, notTap))
											})
									})
							}))))
			}))

		restored := a.Have(
			"a choice that is the word n with the leg k dropped shows n at "+
				"the leg r, and is the word n once the leg k shows the value of n",
			Statement{
				Binders: "∀w:(num → num → num). ∀n:num.",
				Hypotheses: []string{
					"n < N",
					"∀j:num. «dropped»(w, j) = COND(j < k, number_label(f(j, n)), λl:num. 0)",
				},
				Conclusion: "w(r, 0) = n ∧ " +
					"(w(k) = number_label(f(k, n)) ⇒ " +
					"    (∀j:num. w(j) = COND(j < k + 1, number_label(f(j, n)), λl:num. 0)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("w")
				n := b.FixAs[Nat]("n")
				rest := b.Conjuncts(
					b.Assume(),
					"n is one of the N words",
					"w with the leg k dropped shows its values on the k legs")
				b.Show(
					"the number at the leg r, and the word leg by leg",
					SplitConj(
						Case(
							"the leg r is below k, where w keeps the label of the number n",
							ByArith(rest[1].At(r), atZero.At(n), shows.At(n), rest[0], isBelow)),
						Case(
							"with the value of n at the leg k, w is the word n on k + 1 legs",
							Derive(func(c *Argument) {
								tap := c.Assume()
								j := c.FixAs[Nat]("j")
								c.Cases(c.TermAs[Bool]("j = k"))
								c.When(
									"at the leg k",
									func(d *Argument, atTap Fact) {
										d.Show(
											"w shows the value of n",
											ByArith(atTap, tap))
									})
								c.Otherwise(
									"off the leg k",
									func(d *Argument, notTap Fact) {
										d.Show(
											"w keeps the label of the word n on k legs",
											ByArith(rest[1].At(j), notTap))
									})
							}))))
			}))

		a.Show(
			"the words on k + 1 legs are the words on k legs with the "+
				"leg k carrying the label of the value read off the leg r",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool](
					"∃n:num. n < N ∧ (∀j:num. u(j) = COND(j < k + 1, number_label(f(j, n)), λl:num. 0))"))
				b.When(
					"u is a word on k + 1 legs",
					func(c *Argument, isWord Fact) {
						n, word := c.UnpackAs[Nat](isWord, "n")
						readings := c.Conjuncts(
							GroupPremises(word, extended.At(u, n)),
							"the leg r shows the number n",
							"the leg k shows the value of n",
							"with the leg k dropped, u is the word n on k legs")
						one := c.Have(
							"u carries the coefficient one",
							"«words»(k + 1).coeff(u) = K.one",
							By(word))
						restOne := c.Have(
							"and so does u with the leg k dropped, the word n on k legs",
							"«words»(k).coeff(«dropped»(u)) = K.one",
							By(readings[2], word))
						c.Show(
							"both sides are one, the leg k showing the value read off the leg r",
							By(readings[0], readings[1], one, restOne))
					})
				b.Otherwise(
					"u is no word on k + 1 legs",
					func(c *Argument, noWord Fact) {
						none := c.Have(
							"u carries the coefficient zero",
							"«words»(k + 1).coeff(u) = K.zero",
							By(noWord))
						restNone := c.Have(
							"where the leg k shows the value read off the leg r, u with the leg k dropped is no word on k legs",
							"u(k) = number_label(f(k, u(r, 0))) ⇒ «words»(k).coeff(«dropped»(u)) = K.zero",
							Derive(func(d *Argument) {
								tap := d.Assume()
								d.Cases(d.TermAs[Bool](
									"∃n:num. n < N ∧ (∀j:num. «dropped»(u, j) = COND(j < k, number_label(f(j, n)), λl:num. 0))"))
								d.When(
									"were it the word n on k legs, u would be the word n on k + 1 legs",
									func(e *Argument, restWord Fact) {
										n, rest := e.UnpackAs[Nat](restWord, "n")
										back := e.Conjuncts(
											GroupPremises(rest, restored.At(u, n)),
											"the leg r shows the number n",
											"with the value of n at the leg k, u is the word n")
										tapOfWord := e.Have(
											"the value read off the leg r is the value of n",
											"u(k) = number_label(f(k, n))",
											ByArith(tap, back[0]))
										whole := e.Have(
											"so u is the word n on k + 1 legs",
											"∀j:num. u(j) = COND(j < k + 1, number_label(f(j, n)), λl:num. 0)",
											By(tapOfWord, back[1]))
										e.Show(
											"which u is not",
											By(noWord, rest, whole))
									})
								d.Otherwise(
									"it is no word on k legs",
									func(e *Argument, noRest Fact) {
										e.Show(
											"and carries the coefficient zero",
											By(noRest))
									})
							}))
						c.Show(
							"both sides are zero",
							By(none, restNone))
					})
			}))
	}),
})}

// WordValuesStart — the N > 0 words on the legs 0 and 1, both showing the number of the word among
// N number labels and placed by z in the plane, are priced by a tensor functional at the width of
// the two sites times log N. The tensor is the diagonal with N labels on the two legs: a choice
// shows a word exactly when it carries one number label on both legs and the empty label elsewhere; and the
// diagonal placed on its legs is priced by tensor_functional.GroupedDiagonalValue.
var WordValuesStart = wordValuesStartThm{family.Add(registry.ProofEntry{
	Name: "WordValuesStart",
	Key:  "prop_5e8a58fabae87b56",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < N",
			"∀n:num. n < N ⇒ f(0, n) = n ∧ f(1, n) = n",
			"q(0) = N",
			"q(1) = N",
			"z(0) ∈ vec_plane",
			"z(1) ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), «words»(2), z)) = plane_width({z(0), z(1)}) * log(&N)",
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
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		N *Expr[Nat],
		f *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		z *Arrow2[Nat, Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		positive, numbers, firstBound, secondBound, firstInPlane, secondInPlane Fact,
	) {
		twoLegs := a.Have(
			"a leg below 2 is the leg 0 or the leg 1",
			"∀j:num. j < 2 ⇔ j = 0 ∨ j = 1",
			ByArith())
		shows := a.Have(
			"each of the two legs shows the number of every word",
			"∀j n:num. j < 2 ∧ n < N ⇒ f(j, n) = n",
			By(Normalized, twoLegs, numbers))
		bounds := a.Have(
			"and carries N number labels",
			"∀j:num. j < 2 ⇒ q(j) = N",
			By(Normalized, twoLegs, firstBound, secondBound))
		sameWords := a.Have(
			"a choice shows a word on the two legs exactly when it carries "+
				"one of the N number labels on both and the empty label elsewhere",
			"∀y:(num → num → num). "+
				"    (∃n:num. n < N ∧ (∀j:num. y(j) = COND(j < 2, number_label(f(j, n)), λl:num. 0))) ⇔ "+
				"    (∃v:(num → num). "+
				"        v ∈ number_labels(N) ∧ y = (λs:num. COND(s ∈ {j:num | j < 2}, v, λk:num. 0)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.Iff()
				b.Forward(
					"the word n carries the label of n on both legs",
					func(c *Argument, isWord Fact) {
						n, shown := c.UnpackAs[Nat](isWord, "n")
						word := c.Conjuncts(
							shown,
							"n is one of the N words",
							"y shows its values on the two legs")
						c.Take(c.TermAs[Fun[Nat, Nat]]("number_label(n)"))
						c.Show(
							"the label of n, on both legs",
							SplitConj(
								Case(
									"the label of n is one of the N number labels",
									By(word[0], site_tensor.NumberLabelsDef)),
								Case(
									"place by place y carries it on the legs 0 and 1 and the empty label elsewhere",
									Funext(),
									Derive(func(d *Argument) {
										s := d.FixAs[Nat]("s")
										d.Fix()
										d.Cases(d.TermAs[Bool]("s < 2"))
										d.When(
											"one of the two legs shows the number n",
											func(e *Argument, isLeg Fact) {
												e.Show(
													"so y carries the label of n there",
													ByArith(isLeg, word[1].At(s), shows.At(s, n), word[0]))
											})
										d.Otherwise(
											"a leg from 2 on",
											func(e *Argument, notLeg Fact) {
												e.Show(
													"where y carries the empty label",
													ByArith(notLeg, word[1].At(s)))
											})
									}))))
					})
				b.Backward(
					"a number label on both legs is the word of its number",
					func(c *Argument, isLabel Fact) {
						_, labelled := c.UnpackAs[Fun[Nat, Nat]](isLabel, "v")
						label := c.Conjuncts(
							labelled,
							"v is one of the N number labels",
							"y carries v on the legs 0 and 1 and the empty label elsewhere")
						n, numbered := c.ObtainAs[Nat](
							"the number v is the label of",
							"∃n:num. n < N ∧ v = number_label(n)",
							By(label[0], site_tensor.NumberLabelsDef))
						number := c.Conjuncts(
							numbered,
							"n is below N",
							"v is the label of n")
						c.Take(n)
						c.Show(
							"the word n, leg by leg",
							SplitConj(
								Case(
									"n is one of the N words",
									By(number[0])),
								Case(
									"y shows the number n on the legs 0 and 1, which is the value of the word n there",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										d.Do(label[1].Rw())
										d.Cases(d.TermAs[Bool]("j < 2"))
										d.When(
											"one of the two legs shows the number",
											func(e *Argument, isLeg Fact) {
												e.Show(
													"which is n",
													ByArith(isLeg, number[1], shows.At(j, n), number[0]))
											})
										d.Otherwise(
											"a leg from 2 on",
											func(e *Argument, notLeg Fact) {
												e.Show(
													"where both carry the empty label",
													ByArith(notLeg))
											})
									}))))
					})
			}))
		diagonal := a.Have(
			"the words on the legs 0 and 1 are the diagonal with N labels on those legs",
			"«words»(2) = site_diagonal(field_ring(K), {j:num | j < 2}, number_labels(N))",
			Simp(Fwd(site_tensor.SiteDiagonalDef)),
			Expect(
				Congr(),
				Case(
					"the two legs carry the N number labels, and every other leg the empty label",
					Funext(),
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						b.Fix()
						b.Cases(b.TermAs[Bool]("s < 2"))
						b.When(
							"one of the two legs",
							func(c *Argument, isLeg Fact) {
								c.Show(
									"carries the N number labels",
									ByArith(isLeg, bounds.At(s)))
							})
						b.Otherwise(
							"another leg",
							func(c *Argument, notLeg Fact) {
								c.Show(
									"carries the empty label alone",
									ByArith(notLeg))
							})
					})),
				Case(
					"a choice shows a word exactly when it carries one number label on both legs",
					By(sameWords))))

		legsNonempty := a.Have(
			"there are legs",
			"{j:num | j < 2} ≠ ∅",
			BySets(twoLegs))
		legsInPlane := a.Have(
			"the two legs stand in the plane",
			"∀i:num. i ∈ {j:num | j < 2} ⇒ z(i) ∈ vec_plane",
			BySets(twoLegs, firstInPlane, secondInPlane))
		sites := a.Have(
			"their sites are z(0) and z(1)",
			"image(z, {j:num | j < 2}) = {z(0), z(1)}",
			BySets(twoLegs))
		priced := a.Have(
			"the diagonal placed by z is priced at the width of the sites of its legs times log N",
			"p(site_group(field_ring(K), "+
				"        site_diagonal(field_ring(K), {j:num | j < 2}, number_labels(N)), "+
				"        z)) = "+
				"plane_width(image(z, {j:num | j < 2})) * log(&N)",
			By(
				functional,
				legsNonempty,
				legsInPlane,
				positive,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2")),
				At(tensor_functional.GroupedDiagonalValue, K, ν, p, a.TermAs[Set[Nat]]("{j:num | j < 2}"), N, z)))
		a.Show(
			"the words are that diagonal, on those two sites",
			By(diagonal, priced, sites))
	}),
})}

// WordValuesFreeLeg — let the N words stand on k legs placed by z in the plane, and let a leg below
// k stand at the site of the leg k and show the number of the word. Then the functional at the
// words on k + 1 legs is at most the functional at the words on k legs: whatever value the leg k
// shows, it is read off the number at its own site. The words on k + 1 legs are the words on k legs
// with the leg k carrying the label of that value, read off the leg showing the number
// (WordValuesStep); such a leg, its label a function of the other labels at its site, does not raise
// the functional (tensor_functional.ReadIndexAtSiteBound).
var WordValuesFreeLeg = wordValuesFreeLegThm{family.Add(registry.ProofEntry{
	Name: "WordValuesFreeLeg",
	Key:  "prop_54242e63c647756",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N k:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < N",
			"∀j n:num. j < k + 1 ∧ n < N ⇒ f(j, n) < q(j)",
			"∀j:num. j < k + 1 ⇒ z(j) ∈ vec_plane",
			"∃j:num. j < k ∧ z(j) = z(k) ∧ (∀n:num. n < N ⇒ f(j, n) = n)",
		},
		Conclusion: "p(site_group(field_ring(K), «words»(k + 1), z)) ≤ " +
			"p(site_group(field_ring(K), «words»(k), z))",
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
			// A choice of labels with the label of the leg k dropped to the empty label.
			{Name: "dropped", Text: "λw:(num → num → num). λj:num. COND(j = k, λl:num. 0, w(j))"},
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
		functional tensor_functional.TensorFunctionalFact[on.K],
		positive, below, inPlane, numbered Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		small := a.TermAs[SiteTensor[A, Nat]]("«words»(k)")
		grown := a.TermAs[SiteTensor[A, Nat]]("«words»(k + 1)")
		r, numberLeg := a.UnpackAs[Nat](numbered, "r")
		leg := a.Conjuncts(
			numberLeg,
			"the leg r is below k",
			"it stands at the site of the leg k",
			"and shows the number of the word")
		isBelow, sameSite, showsNumber := leg[0], leg[1], leg[2]
		coefficients := a.Have(
			"the words on k + 1 legs are the words on k legs with the "+
				"leg k carrying the label of the value read off the leg r",
			"∀w:(num → num → num). "+
				"    «words»(k + 1).coeff(w) = "+
				"    COND(w(k) = number_label(f(k, w(r, 0))), «words»(k).coeff(«dropped»(w)), K.zero)",
			By(isBelow, showsNumber, At(WordValuesStep, K, N, k, r, f, q)))
		sameRead := a.Have(
			"the label read off the leg r is the same on choices "+
				"that agree on the other legs at the site of the leg k",
			Statement{
				Binders: "∀w v:(num → num → num).",
				Hypotheses: []string{
					"∀i:num. i ≠ k ∧ z(i) = z(k) ⇒ w(i) = v(i)",
				},
				Conclusion: "number_label(f(k, w(r, 0))) = number_label(f(k, v(r, 0)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("w")
				b.FixAs[Fun2[Nat, Nat, Nat]]("v")
				agree := b.Assume()
				b.Show(
					"r is another leg at that site",
					ByArith(agree.At(r), isBelow, sameSite))
			}))

		belowK := a.Have(
			"the values on the legs below k are below their bounds",
			"∀j n:num. j < k ∧ n < N ⇒ f(j, n) < q(j)",
			ByArith(below))
		onSmall := a.Have(
			"the words on k legs are a nonzero tensor on the legs below k",
			"site_tensor_on(field_ring(K), {j:num | j < k}, «words»(k)) ∧ "+
				"site_nonzero(field_ring(K), «words»(k))",
			By(isField, positive, belowK, At(WordValuesOn, K, N, k, f, q)))
		onGrown := a.Have(
			"the words on k + 1 legs are a tensor on the legs below k + 1",
			"site_tensor_on(field_ring(K), {j:num | j < k + 1}, «words»(k + 1)) ∧ "+
				"site_nonzero(field_ring(K), «words»(k + 1))",
			By(isField, positive, below, At(WordValuesOn, K, N, a.TermAs[Nat]("k + 1"), f, q)))
		inside := a.Have(
			"the k legs are among the k + 1 legs",
			"{j:num | j < k} ⊆ {j:num | j < k + 1}",
			BySets(nat_order.LessThanLessEqTrans, nat_order.LessEqAdd.At(k, a.TermAs[Nat]("1"))))
		widerSmall := a.Have(
			"so the words on k legs are a tensor on the k + 1 legs as well",
			"site_tensor_on(field_ring(K), {j:num | j < k + 1}, «words»(k))",
			By(onSmall, inside, site_tensor.OnMono, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("k + 1"))))
		isLeg := a.Have(
			"k is one of the k + 1 legs",
			"k ∈ {j:num | j < k + 1}",
			ByArith())
		bare := a.Have(
			"on k legs the leg k carries the empty label alone",
			"«words»(k).labels(k) = {λl:num. 0}",
			ByArith())
		offTap := a.Have(
			"off the leg k the two tensors carry the same labels",
			"∀j:num. j ≠ k ⇒ «words»(k + 1).labels(j) = «words»(k).labels(j)",
			ByArith())
		placed := a.Have(
			"the k + 1 legs stand in the plane",
			"∀i:num. i ∈ {j:num | j < k + 1} ⇒ z(i) ∈ vec_plane",
			By(inPlane))
		a.Show(
			"the leg k reads its label off the leg r at its own site, which does not raise the functional",
			By(
				functional,
				widerSmall,
				onGrown,
				onSmall,
				isLeg,
				bare,
				offTap,
				coefficients,
				sameRead,
				placed,
				At(
					tensor_functional.ReadIndexAtSiteBound,
					K,
					ν,
					p,
					a.TermAs[Set[Nat]]("{j:num | j < k + 1}"),
					small,
					grown,
					k,
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]]](
						"λw:(num → num → num). number_label(f(k, w(r, 0)))"),
					z)))
	}),
})}

// WordValuesTap — let the N words stand on k ≥ 1 legs placed by z in the plane, the leg 0 showing
// the number of the word, and let the leg k show a value that some leg below k shows at every site
// of a nonempty set Z. Then the functional at the words on k + 1 legs is at most the functional at
// the words on k legs plus the growth of the width from Z to Z with the site of the leg k, times
// the log of the bound of the value. The words on k + 1 legs are the words on k legs with one more
// leg carrying the label of the value, which is read off the number the leg 0 shows
// (WordValuesStep): where the empty label stands past the leg k, dropping that leg is cutting the
// choice at k, and a choice with another label past the leg k is no word, dropped or not. So they
// are the words on k legs with one tap of that value (tensor_family.SiteTappedOnceExt), the words
// on k legs have explicit taps of it at the sites of Z, and the step is an instance of
// tensor_tap.OrdinaryTapBound, whose placement of the new leg agrees with z on the legs.
var WordValuesTap = wordValuesTapThm{family.Add(registry.ProofEntry{
	Name: "WordValuesTap",
	Key:  "prop_240e728cc6623f36",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N k:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < N",
			"0 < k",
			"∀n:num. n < N ⇒ f(0, n) = n",
			"∀j n:num. j < k + 1 ∧ n < N ⇒ f(j, n) < q(j)",
			"∀j:num. j < k + 1 ⇒ z(j) ∈ vec_plane",
			"Z ≠ ∅",
			"∀a:(num → real). a ∈ Z ⇒ ∃j:num. j < k ∧ z(j) = a ∧ (∀n:num. n < N ⇒ f(j, n) = f(k, n))",
		},
		Conclusion: "p(site_group(field_ring(K), «words»(k + 1), z)) ≤ " +
			"p(site_group(field_ring(K), «words»(k), z)) + " +
			"(plane_width(Z ∪ {z(k)}) - plane_width(Z)) * log(&q(k))",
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
			// A choice of labels with the label of the leg k dropped to the empty label.
			{Name: "dropped", Text: "λw:(num → num → num). λj:num. COND(j = k, λl:num. 0, w(j))"},
			// The value of the leg k, read off the number the leg 0 shows.
			{Name: "tapValue", Text: "λw:(num → num → num). f(k, w(0, 0))"},
			// The placement of the k + 1 legs with the leg k at its site and every later leg there too.
			{Name: "tapSites", Text: "λj:num. COND(j < k, z(j), z(k))"},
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
		Z *Expr[Set[Fun[Nat, Real]]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		positive, legs, first, below, inPlane, nonempty, reads Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		zero := a.TermAs[Nat]("0")
		small := a.TermAs[SiteTensor[A, Nat]]("«words»(k)")
		grown := a.TermAs[SiteTensor[A, Nat]]("«words»(k + 1)")
		atZero := a.Have(
			"a number label shows its number at the place 0",
			"∀n:num. number_label(n, 0) = n",
			By(site_tensor.NumberLabelDef))
		step := a.Have(
			"the words on k + 1 legs are the words on k legs, the leg k "+
				"dropped, where the leg k shows the value read off the leg 0",
			"∀y:(num → num → num). "+
				"    «words»(k + 1).coeff(y) = "+
				"    COND(y(k) = number_label(f(k, y(0, 0))), «words»(k).coeff(«dropped»(y)), K.zero)",
			By(legs, first, At(WordValuesStep, K, N, k, zero, f, q)))
		coefficients := a.Have(
			"so they are the words on k legs at the cut, where the leg k shows "+
				"the value read off the leg 0 and the empty label stands past it",
			"∀y:(num → num → num). "+
				"    «words»(k + 1).coeff(y) = "+
				"    COND(y(k) = number_label(«tapValue»(label_cut(k, y))) ∧ (∀j:num. k < j ⇒ y(j) = λl:num. 0), "+
				"        «words»(k).coeff(label_cut(k, y)), "+
				"        K.zero)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				read := b.Have(
					"the cut keeps the leg 0, which is below k",
					"«tapValue»(label_cut(k, y)) = f(k, y(0, 0))",
					Simp(Fwd(tensor_family.LabelCutDef)),
					ByArith(legs))
				b.Cases(b.TermAs[Bool]("∀j:num. k < j ⇒ y(j) = λl:num. 0"))
				b.When(
					"where the empty label stands past the leg k, dropping the leg k is cutting at k",
					func(c *Argument, past Fact) {
						same := c.Have(
							"the choice with the leg k dropped is its cut",
							"«dropped»(y) = label_cut(k, y)",
							Simp(Fwd(tensor_family.LabelCutDef)),
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Cases(d.TermAs[Bool]("j < k"))
								d.When(
									"below k both keep the label of y",
									func(e *Argument, leg Fact) {
										e.Show(
											"the leg is not k",
											ByArith(leg))
									})
								d.Otherwise(
									"from k on the cut is the empty label",
									func(e *Argument, notBelow Fact) {
										e.Cases(e.TermAs[Bool]("j = k"))
										e.When(
											"the leg k is dropped",
											func(g *Argument, atTap Fact) {
												g.Show(
													"both sides are the empty label",
													ByArith(atTap))
											})
										e.Otherwise(
											"past the leg k",
											func(g *Argument, notTap Fact) {
												g.Show(
													"y carries the empty label",
													ByArith(notBelow, notTap, past.At(j)))
											})
									})
							}))
						c.Show(
							"so the two readings agree",
							By(step.At(y), same, past, read))
					})
				b.Otherwise(
					"where a label past the leg k is not the empty label, neither side is a word",
					func(c *Argument, notPast Fact) {
						noWord := c.Have(
							"the choice with the leg k dropped keeps that label, so it is no word on k legs",
							"«words»(k).coeff(«dropped»(y)) = K.zero",
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool](
									"∃n:num. n < N ∧ (∀j:num. «dropped»(y, j) = COND(j < k, number_label(f(j, n)), λl:num. 0))"))
								d.When(
									"were it a word on k legs, the empty label would stand past the leg k",
									func(e *Argument, isWord Fact) {
										_, word := e.UnpackAs[Nat](isWord, "n")
										shown := e.Conjuncts(
											word,
											"n is one of the N words",
											"y with the leg k dropped shows its values on the k legs")
										pastZero := e.Have(
											"past the leg k the drop keeps the labels of y, those of a word on k legs",
											"∀j:num. k < j ⇒ y(j) = λl:num. 0",
											Derive(func(g *Argument) {
												j := g.FixAs[Nat]("j")
												beyond := g.Assume()
												g.Show(
													"the leg j is neither k nor below k",
													ByArith(shown[1].At(j), beyond))
											}))
										e.Show(
											"which is not so",
											By(notPast, pastZero))
									})
								d.Otherwise(
									"it is no word on k legs",
									func(e *Argument, noRest Fact) {
										e.Show(
											"and carries the coefficient zero",
											By(noRest))
									})
							}))
						c.Show(
							"both sides are zero",
							By(step.At(y), noWord, notPast))
					})
			}))

		support := a.Have(
			"where the words on k legs are not zero the choice is a word: "+
				"it shows its number at the leg 0 and its values on the legs",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"«words»(k).coeff(y) ≠ K.zero",
				},
				Conclusion: "∃n:num. n < N ∧ y(0, 0) = n ∧ (∀j:num. j < k ⇒ y(j) = number_label(f(j, n)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := b.Assume()
				n, isWord := b.ObtainAs[Nat](
					"the word y is",
					"∃n:num. n < N ∧ (∀j:num. y(j) = COND(j < k, number_label(f(j, n)), λl:num. 0))",
					By(nonzero))
				word := b.Conjuncts(
					isWord,
					"n is one of the N words",
					"y shows its values on the k legs")
				b.Take(n)
				b.Show(
					"the word, its number and its values",
					SplitConjAll(
						Case(
							"n is one of the N words",
							By(word[0])),
						Case(
							"the leg 0 is below k and shows the label of the number n",
							ByArith(word[1].At(zero), atZero.At(n), first.At(n), word[0], legs)),
						Case(
							"the legs below k show the values of n",
							ByArith(word[1]))))
			}))
		bounded := a.Have(
			"where the words on k legs are not zero, the value "+
				"read off the leg 0 is below the bound of the leg k",
			"∀y:(num → num → num). «words»(k).coeff(y) ≠ K.zero ⇒ «tapValue»(y) < q(k)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := b.Assume()
				n, word := b.UnpackAs[Nat](GroupPremises(nonzero, support.At(y)), "n")
				b.Show(
					"it is the value of the word n at the leg k",
					ByArith(word, below.At(k, n)))
			}))
		readable := a.Have(
			"the words on k legs have explicit taps of the value of the leg k at the sites of Z",
			"site_explicit_taps(field_ring(K), k, «words»(k), z, «tapValue», Z)",
			Simp(Fwd(site_tensor.SiteExplicitTapsDef)),
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				inZ := b.Assume()
				j, showing := b.UnpackAs[Nat](GroupPremises(inZ, reads.At(s)), "j")
				leg := b.Conjuncts(
					showing,
					"the leg j is below k",
					"it stands at the site s",
					"and shows the value of the leg k of every word")
				b.Take(j)
				b.Show(
					"the leg j reads the value at s",
					SplitConjAll(
						Case(
							"a leg below k",
							By(leg[0])),
						Case(
							"standing at s",
							By(leg[1])),
						Case(
							"at a word n it shows the value of n at the leg k, n being the number at the leg 0",
							Derive(func(c *Argument) {
								y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
								nonzero := c.Assume()
								n, word := c.UnpackAs[Nat](GroupPremises(nonzero, support.At(y)), "n")
								c.Show(
									"the leg j shows the value of n",
									ByArith(word, leg[2].At(n), leg[0]))
							}))))
			}))

		belowK := a.Have(
			"the values on the legs below k are below their bounds",
			"∀j n:num. j < k ∧ n < N ⇒ f(j, n) < q(j)",
			ByArith(below))
		onSmall := a.Have(
			"the words on k legs are a nonzero tensor on the legs below k",
			"site_tensor_on(field_ring(K), {j:num | j < k}, «words»(k)) ∧ "+
				"site_nonzero(field_ring(K), «words»(k))",
			By(isField, positive, belowK, At(WordValuesOn, K, N, k, f, q)))
		onGrown := a.Have(
			"the words on k + 1 legs are a tensor on the legs below k + 1",
			"site_tensor_on(field_ring(K), {j:num | j < k + 1}, «words»(k + 1)) ∧ "+
				"site_nonzero(field_ring(K), «words»(k + 1))",
			By(isField, positive, below, At(WordValuesOn, K, N, a.TermAs[Nat]("k + 1"), f, q)))
		legsInPlane := a.Have(
			"the legs below k stand in the plane",
			"∀j:num. j < k ⇒ z(j) ∈ vec_plane",
			ByArith(inPlane))
		tapInPlane := a.Have(
			"and so does the leg k",
			"z(k) ∈ vec_plane",
			ByArith(inPlane.At(k)))
		labelsBelow := a.Have(
			"below k the words on k + 1 legs carry the labels of the words on k legs",
			"∀j:num. j < k ⇒ «words»(k + 1).labels(j) = «words»(k).labels(j)",
			ByArith())
		labelsTap := a.Have(
			"the leg k carries the number labels below its bound",
			"«words»(k + 1).labels(k) = number_labels(q(k))",
			ByArith())
		oneTap := a.Have(
			"so the words on k + 1 legs are the words on k legs with one tap of the value of the leg k",
			"«words»(k + 1) = site_tapped(field_ring(K), k, q(k), 1, «words»(k), «tapValue»)",
			By(
				onGrown,
				labelsBelow,
				labelsTap,
				coefficients,
				At(
					tensor_family.SiteTappedOnceExt,
					fieldRing,
					k,
					a.TermAs[Nat]("q(k)"),
					small,
					grown,
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], Nat]]("«tapValue»"))))
		tapped := a.Have(
			"the tap bound, the leg k placed at its site and the sites of Z reading its value",
			"p(site_group(field_ring(K), «words»(k + 1), «tapSites»)) ≤ "+
				"p(site_group(field_ring(K), «words»(k), z)) + "+
				"(plane_width(Z ∪ {z(k)}) - plane_width(Z)) * log(&q(k))",
			oneTap.Rw(),
			By(
				functional,
				onSmall,
				legsInPlane,
				tapInPlane,
				nonempty,
				readable,
				bounded,
				At(
					tensor_tap.OrdinaryTapBound,
					K,
					ν,
					p,
					k,
					small,
					z,
					a.TermAs[Fun[Nat, Real]]("z(k)"),
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], Nat]]("«tapValue»"),
					Z,
					a.TermAs[Nat]("q(k)"))))

		offLegs := a.Have(
			"off its k + 1 legs the tensor has the empty label alone",
			"∀i:num. i ∉ {j:num | j < k + 1} ⇒ «words»(k + 1).labels(i) = {λl:num. 0}",
			ByArith())
		agree := a.Have(
			"on the k + 1 legs the two placements agree",
			"∀i:num. i ∈ {j:num | j < k + 1} ⇒ «tapSites»(i) = z(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				isLeg := b.Assume()
				b.Cases(b.TermAs[Bool]("i < k"))
				b.When(
					"a leg below k stands at its site",
					func(c *Argument, leg Fact) {
						c.Show(
							"in both placements",
							ByArith(leg))
					})
				b.Otherwise(
					"the remaining leg is k",
					func(c *Argument, notBelow Fact) {
						last := c.Have(
							"i is the leg k",
							"i = k",
							ByArith(notBelow, isLeg))
						c.Show(
							"which stands at z(k) in both placements",
							ByArith(last))
					})
			}))
		samePlacement := a.Have(
			"so the words on k + 1 legs placed with the leg k at its site are those placed by z",
			"site_group(field_ring(K), «words»(k + 1), «tapSites») = "+
				"site_group(field_ring(K), «words»(k + 1), z)",
			By(
				offLegs,
				agree,
				index_placement.GroupCongruence.At(
					fieldRing,
					a.TermAs[Set[Nat]]("{j:num | j < k + 1}"),
					grown,
					a.TermAs[Fun2[Nat, Nat, Real]]("«tapSites»"),
					z)))
		a.Show(
			"the tap bound at the placement z",
			ByArith(tapped, samePlacement))
	}),
})}

// WordValuesTaps — let the N words stand on k ≥ 1 legs placed by z in the plane, the leg 0 showing
// the number of the word, let a value φ of the word, below Q, be shown by a leg below k at every
// site of a nonempty set Z, and let the c legs from k on show φ too. Then the functional at
// the words on k + c legs is at most the functional at the words on k legs plus the growth of the
// width from Z to Z with the sites of the c legs, times log Q. By induction on c: with c legs
// added, φ is read at Z and at their sites, so the next leg costs the growth of the width from
// those sites to those with its own (WordValuesTap), and the growths add up.
var WordValuesTaps = wordValuesTapsThm{family.Add(registry.ProofEntry{
	Name: "WordValuesTaps",
	Key:  "prop_6467b4e2312cb7d0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N k:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real). " +
			"∀Z:set(num → real). " +
			"∀φ:(num → num). " +
			"∀Q c:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < N",
			"0 < k",
			"∀n:num. n < N ⇒ f(0, n) = n",
			"Z ≠ ∅",
			"∀a:(num → real). a ∈ Z ⇒ ∃j:num. j < k ∧ z(j) = a ∧ (∀n:num. n < N ⇒ f(j, n) = φ(n))",
			"∀j n:num. j < k + c ∧ n < N ⇒ f(j, n) < q(j)",
			"∀j:num. j < k + c ⇒ z(j) ∈ vec_plane",
			"∀t:num. t < c ⇒ q(k + t) = Q ∧ (∀n:num. n < N ⇒ f(k + t, n) = φ(n))",
		},
		Conclusion: "p(site_group(field_ring(K), «words»(k + c), z)) ≤ " +
			"p(site_group(field_ring(K), «words»(k), z)) + " +
			"(plane_width(Z ∪ «listed»(c)) - plane_width(Z)) * log(&Q)",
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
			// The sites of the first c legs from k on.
			{Name: "listed", Text: "λc:num. {z(k + t) | t:num | t < c}"},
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
		Z *Expr[Set[Fun[Nat, Real]]],
		φ *Arrow[Nat, Nat],
		Q *Expr[Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		positive, legs, first, nonempty, reads Fact,
	) {
		a.Induct("c")
		a.Base(
			"with no leg added the sites are those of Z and the tensor is the one on k legs",
			func(b *Argument) {
				b.Assume()
				none := b.Have(
					"no leg is listed, nothing being below 0",
					"Z ∪ «listed»(0) = Z",
					BySets(nat_order.LessThanZeroClause))
				b.Show(
					"the growth of the width is zero",
					ByArith(none))
			})
		a.Step(
			"one more leg costs the growth of the width from the sites reading φ so far to those with its own",
			func(b *Argument, ih Fact) {
				c := b.TermAs[Nat]("c")
				given := b.Conjuncts(
					b.Assume(),
					"the values on the k + c + 1 legs are below their bounds",
					"the legs stand in the plane",
					"the c + 1 legs from k on show φ, below Q")
				fewerBelow := b.Have(
					"the values on the first k + c legs are below their bounds",
					"∀j n:num. j < k + c ∧ n < N ⇒ f(j, n) < q(j)",
					ByArith(given[0]))
				fewerInPlane := b.Have(
					"those legs stand in the plane",
					"∀j:num. j < k + c ⇒ z(j) ∈ vec_plane",
					ByArith(given[1]))
				fewerShow := b.Have(
					"the first c legs from k on show φ, below Q",
					"∀t:num. t < c ⇒ q(k + t) = Q ∧ (∀n:num. n < N ⇒ f(k + t, n) = φ(n))",
					ByArith(given[2]))
				before := b.Have(
					"the bound for the c legs",
					"p(site_group(field_ring(K), «words»(k + c), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(k), z)) + "+
						"(plane_width(Z ∪ «listed»(c)) - plane_width(Z)) * log(&Q)",
					By(ih, fewerBelow, fewerInPlane, fewerShow))

				someLeg := b.Have(
					"there are legs before the new one",
					"0 < k + c",
					ByArith(legs))
				oneMoreBelow := b.Have(
					"the values on the k + c + 1 legs are below their bounds",
					"∀j n:num. j < k + c + 1 ∧ n < N ⇒ f(j, n) < q(j)",
					ByArith(given[0]))
				oneMoreInPlane := b.Have(
					"and the legs stand in the plane",
					"∀j:num. j < k + c + 1 ⇒ z(j) ∈ vec_plane",
					ByArith(given[1]))
				sitesNonempty := b.Have(
					"and they are not empty, Z being not empty",
					"Z ∪ «listed»(c) ≠ ∅",
					BySets(nonempty))
				newShows := b.Have(
					"the new leg shows φ",
					"∀n:num. n < N ⇒ f(k + c, n) = φ(n)",
					ByArith(given[2].At(c)))
				sitesRead := b.Have(
					"at each of those sites a leg before the new one shows the value of the new leg",
					Statement{
						Binders: "∀s:(num → real).",
						Hypotheses: []string{
							"s ∈ Z ∪ «listed»(c)",
						},
						Conclusion: "∃j:num. j < k + c ∧ z(j) = s ∧ (∀n:num. n < N ⇒ f(j, n) = f(k + c, n))",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Fun[Nat, Real]]("s")
						isSite := d.Assume()
						d.Cases(d.TermAs[Bool]("s ∈ Z"))
						d.When(
							"at a site of Z a leg below k shows φ",
							func(e *Argument, inZ Fact) {
								j, showing := e.UnpackAs[Nat](GroupPremises(inZ, reads.At(s)), "j")
								e.Take(j)
								e.Show(
									"it is a leg before the new one, showing the value of the new leg",
									ByArith(showing, newShows))
							})
						d.Otherwise(
							"another site is the site of one of the c legs, which show φ",
							func(e *Argument, notInZ Fact) {
								t, listed := e.ObtainAs[Nat](
									"the leg k + t standing there",
									"∃t:num. t < c ∧ s = z(k + t)",
									BySets(notInZ, isSite))
								e.Take(e.TermAs[Nat]("k + t"))
								e.Show(
									"it is a leg before the new one, showing the value of the new leg",
									ByArith(listed, fewerShow.At(t), newShows))
							})
					}))
				tapped := b.Have(
					"the new leg costs the growth of the width from those sites to those with its own",
					"p(site_group(field_ring(K), «words»(k + c + 1), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(k + c), z)) + "+
						"(plane_width(Z ∪ «listed»(c) ∪ {z(k + c)}) - plane_width(Z ∪ «listed»(c))) * log(&q(k + c))",
					By(
						functional,
						positive,
						someLeg,
						first,
						oneMoreBelow,
						oneMoreInPlane,
						sitesNonempty,
						sitesRead,
						At(
							WordValuesTap,
							K,
							ν,
							p,
							N,
							b.TermAs[Nat]("k + c"),
							f,
							q,
							z,
							b.TermAs[Set[Fun[Nat, Real]]]("Z ∪ «listed»(c)"))))
				grownSites := b.Have(
					"the sites with the new one are those of Z and of the c + 1 legs",
					"Z ∪ «listed»(c) ∪ {z(k + c)} = Z ∪ «listed»(suc(c))",
					BySets(nat_order.LessThanSucClause))
				bound := b.Have(
					"the new leg has the bound Q",
					"q(k + c) = Q",
					ByArith(given[2].At(c)))
				b.Show(
					"the two growths add up",
					ByArith(before, tapped, grownSites, bound))
			})
	}),
})}

// WordValuesBlocks — let the N words stand on legs placed by z in the plane: the legs 0 and 1
// showing the number of the word, then M blocks of c + 2 legs, the block i showing one value
// Λ(i, n) of the word n, below Q(i), on all its legs, its first two legs standing at the sites of
// the legs 0 and 1. Then the functional at the words on all the legs is at most the functional at
// the words on the legs 0 and 1 plus, summed over the blocks, the growth of the width from the
// sites of the first two legs of the block to the sites of all its legs, times log Q(i). By
// induction on M: the first two legs of a block stand where a leg shows the number, and cost
// nothing (WordValuesFreeLeg); they read the value of the block at their sites, so the remaining c
// legs cost the growth of the width from those two sites (WordValuesTaps).
var WordValuesBlocks = wordValuesBlocksThm{family.Add(registry.ProofEntry{
	Name: "WordValuesBlocks",
	Key:  "prop_4e53d0709449ab63",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀N c:num. " +
			"∀f:(num → num → num). " +
			"∀q:(num → num). " +
			"∀z:(num → num → real). " +
			"∀Λ:(num → num → num). " +
			"∀Q:(num → num). " +
			"∀M:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < N",
			"∀n:num. n < N ⇒ f(0, n) = n ∧ f(1, n) = n",
			"∀j n:num. j < «start»(M) ∧ n < N ⇒ f(j, n) < q(j)",
			"∀j:num. j < «start»(M) ⇒ z(j) ∈ vec_plane",
			"∀i r:num. " +
				"    i < M ∧ r < c + 2 ⇒ " +
				"    q(«start»(i) + r) = Q(i) ∧ (∀n:num. n < N ⇒ f(«start»(i) + r, n) = Λ(i, n))",
			"∀i:num. " +
				"    i < M ⇒ " +
				"    (z(«start»(i)) = z(0) ∨ z(«start»(i)) = z(1)) ∧ " +
				"    (z(«start»(i) + 1) = z(0) ∨ z(«start»(i) + 1) = z(1))",
		},
		Conclusion: "p(site_group(field_ring(K), «words»(«start»(M)), z)) ≤ " +
			"p(site_group(field_ring(K), «words»(2), z)) + (Σ_{i<M} «cost»(i))",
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
			{Name: "start", Text: "λi:num. 2 + i * (c + 2)"},
			// The sites of the first two legs of the block i.
			{Name: "seeds", Text: "λi:num. {z(«start»(i)), z(«start»(i) + 1)}"},
			// The sites of its remaining c legs.
			{Name: "run", Text: "λi:num. {z(«start»(i) + 2 + t) | t:num | t < c}"},
			// What the block i costs: the growth of the width over its remaining legs, times log Q(i).
			{Name: "cost", Text: "λi:num. " +
				"    (plane_width(«seeds»(i) ∪ «run»(i)) - plane_width(«seeds»(i))) * log(&Q(i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		N, c *Expr[Nat],
		f *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		z *Arrow2[Nat, Nat, Real],
		Λ *Arrow2[Nat, Nat, Nat],
		Q *Arrow[Nat, Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		positive, numbers Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		firstNumber := a.Have(
			"the leg 0 shows the number of the word",
			"∀n:num. n < N ⇒ f(0, n) = n",
			By(numbers))
		secondNumber := a.Have(
			"and so does the leg 1",
			"∀n:num. n < N ⇒ f(1, n) = n",
			By(numbers))
		a.Induct("M")
		a.Base(
			"with no block the legs are the legs 0 and 1 and the sum is empty",
			func(b *Argument) {
				b.Assume()
				b.Show(
					"the two sides are one value",
					ByArith(real_sum.BelowClauses))
			})
		a.Step(
			"one more block costs the growth of the width over its legs past the first two",
			func(b *Argument, ih Fact) {
				M := b.TermAs[Nat]("M")
				blockStart := b.TermAs[Nat]("«start»(M)")
				given := b.Conjuncts(
					b.Assume(),
					"the values on the legs of the M + 1 blocks are below their bounds",
					"the legs stand in the plane",
					"each of the M + 1 blocks shows its value, below its bound, on all its legs",
					"the first two legs of each block stand at the sites of the legs 0 and 1")
				fewerBelow := b.Have(
					"the values on the legs of the first M blocks are below their bounds",
					"∀j n:num. j < «start»(M) ∧ n < N ⇒ f(j, n) < q(j)",
					ByArith(given[0]))
				fewerInPlane := b.Have(
					"those legs stand in the plane",
					"∀j:num. j < «start»(M) ⇒ z(j) ∈ vec_plane",
					ByArith(given[1]))
				fewerShow := b.Have(
					"each of the first M blocks shows its value on all its legs",
					Statement{
						Binders: "∀i r:num.",
						Hypotheses: []string{
							"i < M",
							"r < c + 2",
						},
						Conclusion: "q(«start»(i) + r) = Q(i) ∧ (∀n:num. n < N ⇒ f(«start»(i) + r, n) = Λ(i, n))",
					},
					ByArith(given[2]))
				fewerSeeds := b.Have(
					"and its first two legs stand at the sites of the legs 0 and 1",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < M",
						},
						Conclusion: "(z(«start»(i)) = z(0) ∨ z(«start»(i)) = z(1)) ∧ " +
							"(z(«start»(i) + 1) = z(0) ∨ z(«start»(i) + 1) = z(1))",
					},
					ByArith(given[3]))
				before := b.Have(
					"the bound for the first M blocks",
					"p(site_group(field_ring(K), «words»(«start»(M)), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(2), z)) + (Σ_{i<M} «cost»(i))",
					By(ih, fewerBelow, fewerInPlane, fewerShow, fewerSeeds))

				seedSites := b.Have(
					"the first two legs of the new block stand at the sites of the legs 0 and 1",
					"(z(«start»(M)) = z(0) ∨ z(«start»(M)) = z(1)) ∧ "+
						"(z(«start»(M) + 1) = z(0) ∨ z(«start»(M) + 1) = z(1))",
					ByArith(given[3].At(M)))
				seedFree := b.Have(
					"one of the first two legs of the new block, at the "+
						"site of the leg 0 or of the leg 1, costs nothing",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"«start»(M) ≤ k",
							"k < «start»(M) + 2",
							"z(k) = z(0) ∨ z(k) = z(1)",
						},
						Conclusion: "p(site_group(field_ring(K), «words»(k + 1), z)) ≤ " +
							"p(site_group(field_ring(K), «words»(k), z))",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						leg := d.Conjuncts(
							d.Assume(),
							"k is a leg of the new block",
							"one of its first two",
							"at the site of the leg 0 or of the leg 1")
						inBlock, early, atSeed := leg[0], leg[1], leg[2]
						numberAt := d.Have(
							"a leg showing the number stands at the site of the leg k",
							"∃j:num. j < k ∧ z(j) = z(k) ∧ (∀n:num. n < N ⇒ f(j, n) = n)",
							Derive(func(e *Argument) {
								e.Cases(e.TermAs[Bool]("z(k) = z(0)"))
								e.When(
									"the leg 0 stands there",
									func(g *Argument, atFirst Fact) {
										g.Take(zero)
										g.Show(
											"and shows the number",
											ByArith(atFirst, firstNumber, inBlock))
									})
								e.Otherwise(
									"otherwise the leg 1 stands there",
									func(g *Argument, notAtFirst Fact) {
										g.Take(one)
										g.Show(
											"and shows the number",
											ByArith(notAtFirst, atSeed, secondNumber, inBlock))
									})
							}))
						below := d.Have(
							"the values up to the leg k are below their bounds",
							"∀j n:num. j < k + 1 ∧ n < N ⇒ f(j, n) < q(j)",
							ByArith(given[0], early))
						inPlane := d.Have(
							"and the legs up to it stand in the plane",
							"∀j:num. j < k + 1 ⇒ z(j) ∈ vec_plane",
							ByArith(given[1], early))
						d.Show(
							"the leg k reads the number at its own site",
							By(functional, positive, below, inPlane, numberAt, At(WordValuesFreeLeg, K, ν, p, N, k, f, q, z)))
					}))
				firstFree := b.Have(
					"the first leg of the block costs nothing",
					"p(site_group(field_ring(K), «words»(«start»(M) + 1), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(«start»(M)), z))",
					ByArith(seedSites, seedFree.At(blockStart)))
				secondFree := b.Have(
					"nor does the second",
					"p(site_group(field_ring(K), «words»(«start»(M) + 2), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(«start»(M) + 1), z))",
					ByArith(seedSites, seedFree.At(b.TermAs[Nat]("«start»(M) + 1"))))

				someLegs := b.Have(
					"there are legs before the rest of the block",
					"0 < «start»(M) + 2",
					ByArith())
				seedsNonempty := b.Have(
					"the two sites are a nonempty set, the first of them being one",
					"«seeds»(M) ≠ ∅",
					BySets())
				seedsRead := b.Have(
					"at each of the two sites one of the first two legs shows the value of the block",
					Statement{
						Binders: "∀s:(num → real).",
						Hypotheses: []string{
							"s ∈ «seeds»(M)",
						},
						Conclusion: "∃j:num. j < «start»(M) + 2 ∧ z(j) = s ∧ (∀n:num. n < N ⇒ f(j, n) = Λ(M, n))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Real]]("s")
						isSeed := d.Assume()
						d.Cases(d.TermAs[Bool]("s = z(«start»(M))"))
						d.When(
							"the site of the first leg",
							func(e *Argument, atFirst Fact) {
								e.Take(blockStart)
								e.Show(
									"the first leg of the block shows its value",
									ByArith(atFirst, given[2].At(M, zero)))
							})
						d.Otherwise(
							"the other site is that of the second leg",
							func(e *Argument, notAtFirst Fact) {
								atSecond := e.Have(
									"the site of the second leg",
									"s = z(«start»(M) + 1)",
									BySets(notAtFirst, isSeed))
								e.Take(e.TermAs[Nat]("«start»(M) + 1"))
								e.Show(
									"the second leg of the block shows its value",
									ByArith(atSecond, given[2].At(M, one)))
							})
					}))
				runBelow := b.Have(
					"the values on all the legs of the block are below their bounds",
					"∀j n:num. j < «start»(M) + 2 + c ∧ n < N ⇒ f(j, n) < q(j)",
					ByArith(given[0]))
				runInPlane := b.Have(
					"and the legs stand in the plane",
					"∀j:num. j < «start»(M) + 2 + c ⇒ z(j) ∈ vec_plane",
					ByArith(given[1]))
				runShows := b.Have(
					"the remaining c legs of the block show its value, below its bound",
					Statement{
						Binders: "∀t:num.",
						Hypotheses: []string{
							"t < c",
						},
						Conclusion: "q(«start»(M) + 2 + t) = Q(M) ∧ (∀n:num. n < N ⇒ f(«start»(M) + 2 + t, n) = Λ(M, n))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("t")
						inRun := d.Assume()
						d.Show(
							"the leg 2 + t of the block",
							ByArith(inRun, given[2].At(M, d.TermAs[Nat]("2 + t"))))
					}))
				tapped := b.Have(
					"the remaining legs cost the growth of the width from the two sites to the sites of the block",
					"p(site_group(field_ring(K), «words»(«start»(M) + 2 + c), z)) ≤ "+
						"p(site_group(field_ring(K), «words»(«start»(M) + 2), z)) + «cost»(M)",
					By(
						functional,
						positive,
						someLegs,
						firstNumber,
						seedsNonempty,
						seedsRead,
						runBelow,
						runInPlane,
						runShows,
						At(
							WordValuesTaps,
							K,
							ν,
							p,
							N,
							b.TermAs[Nat]("«start»(M) + 2"),
							f,
							q,
							z,
							b.TermAs[Set[Fun[Nat, Real]]]("«seeds»(M)"),
							b.TermAs[Fun[Nat, Nat]]("Λ(M)"),
							b.TermAs[Nat]("Q(M)"),
							c)))
				sumStep := b.Have(
					"the sum over M + 1 blocks is the sum over M blocks plus the cost of the new block",
					"(Σ_{i<suc(M)} «cost»(i)) = (Σ_{i<M} «cost»(i)) + «cost»(M)",
					By(At(real_sum.BelowClauses, b.TermAs[Fun[Nat, Real]]("«cost»"))))
				b.Show(
					"the cost of the new block joins the sum",
					ByArith(before, firstFree, secondFree, tapped, sumStep))
			})
	}),
})}
