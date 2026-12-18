// copy_transport.go — the copy transport and its powers: the signal code numbers the signal values,
// the copied labels project back to the original labels with readers of the old and the appended
// signal, and the transport passes to products and to tensor powers.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// SignalAlphabet — encoding a signal on finitely many rows gives a finite
// alphabet with one label per signal value.
var SignalAlphabet = signalAlphabetThm{family.Add(registry.ProofEntry{
	Name: "SignalAlphabet",
	Key:  "prop_292d7c94300b9b7e",
	Build: family.Theorem(Statement{
		Binders: "∀E:set(num). ∀z:(num → B).",
		Hypotheses: []string{
			"finite(E)",
			"E ≠ ∅",
		},
		Conclusion: "finite(«alphabet») ∧ «alphabet» ≠ ∅ ∧ card(«alphabet») = card(image(z, E))",
		Abbrev: Abbrev{
			{Name: "encoded", Text: "λe:num. number_label(signal_code(E, z, e))"},
			{Name: "alphabet", Text: "image(λe:num. number_label(signal_code(E, z, e)), E)"},
		},
	}, func(a *Argument, E *Expr[Set[Nat]], z *Arrow[Nat, B], finiteRows, rowsExist Fact) {
		encoded := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«encoded»")
		a.Show(
			"the encoded alphabet is finite, nonempty and counts the signal values",
			SplitConj(
				Case(
					"the alphabet is the image of the nonempty finite row set",
					BySets(finiteRows, rowsExist, finite_set.FiniteImage.At(encoded, E))),
				Case(
					"the alphabet has as many labels as the signal has values",
					Derive(func(b *Argument) {
						finiteValues := b.Have(
							"the signal values form a finite image",
							"finite(image(z, E))",
							By(finiteRows, finite_set.FiniteImage.At(z, E)))
						fibres := b.Have(
							"two rows receive the same numeric label exactly when their signals agree",
							"∀e f:num. e ∈ E ∧ f ∈ E ⇒ («encoded»(e) = «encoded»(f) ⇔ z(e) = z(f))",
							Derive(func(c *Argument) {
								e := c.FixAs[Nat]()
								f := c.FixAs[Nat]()
								rows := c.Assume()
								c.Show(
									"equal numbered labels carry equal codes, and equal codes carry equal signals",
									By(
										rows,
										finiteRows,
										labelNumberInjective.At(c.TermAs[Nat]("signal_code(E, z, e)"),
											c.TermAs[Nat]("signal_code(E, z, f)")),
										signalCodeFibres.At(E, z, e, f)))
							}))
						b.Show(
							"the common fibres give the same image cardinality",
							By(finiteValues, fibres, cardinality.CardImageSameFibres.At(encoded, z, E)))
					})),
			))
	}),
})}

// labelNumberInjective — two numbered labels agree exactly when their numbers
// do: a numbered label holds its number at coordinate zero.
var labelNumberInjective = labelNumberInjectiveThm{family.Add(registry.ProofEntry{
	Name: "labelNumberInjective",
	Key:  "prop_e71115e35fcec0cc",
	Build: family.Theorem("∀m n:num. number_label(m) = number_label(n) ⇔ m = n",
		func(a *Argument, m, n *Expr[Nat]) {
			zero := a.TermAs[Nat]("0")
			a.Iff()
			a.Forward(
				"read the index at coordinate zero",
				func(b *Argument, same Fact) {
					b.Show(
						"the two equal labels carry equal zeroth entries",
						By(same, site_tensor.NumberLabelDef.At(m, zero), site_tensor.NumberLabelDef.At(n, zero)))
				})
			a.Backward(
				"equal indices give equal numbered labels",
				func(b *Argument, same Fact) {
					b.Show(
						"apply the number-label function to the index equality",
						By(Normalized, same))
				})
		}),
})}

// signalCodeFibres — on finitely many rows, two rows receive the same signal
// code exactly when they carry the same signal value: the code numbers the
// finite set of signal values one to one.
var signalCodeFibres = signalCodeFibresThm{family.Add(registry.ProofEntry{
	Name: "signalCodeFibres",
	Key:  "prop_1b51bbf484e4719b",
	Build: family.Theorem(Statement{
		Binders:    "∀E:set(num). ∀z:(num → B). ∀e f:num.",
		Hypotheses: []string{"finite(E)", "e ∈ E", "f ∈ E"},
		Conclusion: "signal_code(E, z, e) = signal_code(E, z, f) ⇔ z(e) = z(f)",
		Abbrev:     Abbrev{{Name: "chosenSignalCode", Text: "εc:(B → num). injective_on(image(z, E), c)"}},
	}, func(
		a *Argument,
		E *Expr[Set[Nat]],
		z *Arrow[Nat, B],
		e, f *Expr[Nat],
		finiteRows, rowE, rowF Fact,
	) {
		alphabet := a.TermAs[Set[B]]("image(z, E)")
		number := a.TermAs[Fun[B, Nat]]("«chosenSignalCode»")
		finiteAlphabet := a.Have(
			"the signals form a finite image of the rows",
			"finite(image(z, E))",
			By(finiteRows, finite_set.FiniteImage.At(z, E)))
		injective := a.Have(
			"the choice-defined signal code is injective on the signal alphabet",
			"injective_on(image(z, E), «chosenSignalCode»)",
			By(
				HilbertDenoted,
				finiteAlphabet,
				num_segment.FiniteNumberingFrom.At(alphabet, a.TermAs[Nat]("0"))))
		a.Show(
			"apply injectivity to the two signal values",
			By(
				injective,
				rowE,
				rowF,
				SignalCodeDef.At(E, z, e),
				SignalCodeDef.At(E, z, f),
				functions.InjectiveOnDef.At(alphabet, number),
				set_image.FunInImage.At(z, E, e),
				set_image.FunInImage.At(z, E, f)))
	}),
})}

// copiedLabelFibres characterizes equality of two local copied labels.
func copiedLabelFibres(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀T:set(num → real). " +
			"∀x:(num → real). " +
			"∀a b:num.",
		Hypotheses: []string{"finite(E)", "a ∈ E", "b ∈ E"},
		Conclusion: "signal_copy(E, V, z, T, x, a) = signal_copy(E, V, z, T, x, b) ⇔ " +
			"V(x, a) = V(x, b) ∧ (x ∈ T ⇒ z(a) = z(b))",
	}, func(
		c *Argument,
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		T *Expr[Set[Fun[Nat, Real]]],
		x *Arrow[Nat, Real],
		a, b *Expr[Nat],
		finiteRows, rowA, rowB Fact,
	) {
		copyA := SignalCopyDef.At(E, V, z, T, x, a)
		copyB := SignalCopyDef.At(E, V, z, T, x, b)
		c.Cases(c.TermAs[Bool]("x ∈ T"))
		c.When(
			"copy sites record the original label and the signal code",
			func(d *Argument, copied Fact) {
				codeA := d.TermAs[Nat]("signal_code(E, z, a)")
				codeB := d.TermAs[Nat]("signal_code(E, z, b)")
				labelA := d.TermAs[Fun[Nat, Nat]]("number_label(signal_code(E, z, a))")
				labelB := d.TermAs[Fun[Nat, Nat]]("number_label(signal_code(E, z, b))")
				d.Show(
					"pairing and numbering preserve equality of both components",
					By(
						copied,
						finiteRows,
						rowA,
						rowB,
						copyA,
						copyB,
						labelNumberInjective.At(codeA, codeB),
						signalCodeFibres.At(E, z, a, b),
						site_tensor.LabelPairInjective.At(
							d.TermAs[Fun[Nat, Nat]]("V(x, a)"), labelA, d.TermAs[Fun[Nat, Nat]]("V(x, b)"), labelB)))
			})
		c.Otherwise(
			"outside T the original label is unchanged",
			func(d *Argument, uncopied Fact) {
				d.Show(
					"the condition reduces to equality of original labels",
					By(Normalized, uncopied, copyA, copyB))
			})
	})
}

// copiedLabelReading reads a copied label back: a projection removes the appended signal label and
// returns the original label, and on T a reader returns the number c(z(e)) of the row's signal.
func copiedLabelReading(ctx *Script, fibres *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀T:set(num → real). " +
			"∀c:(B → num).",
		Hypotheses: []string{"finite(E)", "injective_on(image(z, E), c)"},
		Conclusion: "∃p:((num → real) → (num → num) → num → num). ∃g:((num → real) → (num → num) → num). " +
			"    (∀x:(num → real). ∀e:num. " +
			"        e ∈ E ⇒ " +
			"        p(x, «copiedLabels»(x, e)) = V(x, e) ∧ " +
			"        (x ∈ T ⇒ g(x, «copiedLabels»(x, e)) = c(z(e)))) ∧ " +
			"    (∀x:(num → real). ∀l:(num → num). " +
			"        l ∈ image(«copiedLabels»(x), E) ⇒ " +
			"        p(x, l) ∈ image(V(x), E) ∧ " +
			"        (∀e:num. " +
			"            e ∈ E ⇒ " +
			"            (l = «copiedLabels»(x, e) ⇔ p(x, l) = V(x, e) ∧ (x ∈ T ⇒ g(x, l) = c(z(e)))))) ∧ " +
			"    (∀x:(num → real). x ∉ T ⇒ ∀l:(num → num). p(x, l) = l)",
		Abbrev: Abbrev{
			{Name: "copyLocalProjection", Text: "λx:(num → real). λl:(num → num). " +
				"    COND(x ∈ T, λi:num. l(2 * i), l)"},
			{Name: "copyLocalRow", Text: "λx:(num → real). λl:(num → num). εe:num. " +
				"    e ∈ E ∧ «copiedLabels»(x, e) = l"},
			{Name: "copyLocalSignal", Text: "λx:(num → real). λl:(num → num). c(z(«copyLocalRow»(x, l)))"},
		},
	}, func(
		a *Argument,
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		T *Expr[Set[Fun[Nat, Real]]],
		c *Arrow[B, Nat],
		finiteRows, injectiveNumber Fact,
	) {
		projection := a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«copyLocalProjection»")
		reader := a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Nat]]("«copyLocalSignal»")
		alphabet := a.TermAs[Set[B]]("image(z, E)")
		original := a.Have(
			"projecting a copied row label returns its original label",
			"∀x:(num → real). ∀e:num. e ∈ E ⇒ «copyLocalProjection»(x, «copiedLabels»(x, e)) = V(x, e)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				e := b.FixAs[Nat]("e")
				b.Assume()
				expansion := SignalCopyDef.At(E, V, z, T, x, e)
				b.Cases(b.TermAs[Bool]("x ∈ T"))
				b.When(
					"at a copy site the original label occupies the even coordinates",
					func(d *Argument, copied Fact) {
						label := d.TermAs[Fun[Nat, Nat]]("V(x, e)")
						appended := d.TermAs[Fun[Nat, Nat]]("number_label(signal_code(E, z, e))")
						d.Show(
							"extract the original label at each even coordinate",
							Funext(),
							Derive(func(f *Argument) {
								k := f.FixAs[Nat]("k")
								f.Show(
									"at place twice k the pair carries the original entry at k",
									By(copied, expansion, site_tensor.LabelPairEval.At(label, appended, k)))
							}))
					})
				b.Otherwise(
					"away from T the label is already original",
					func(d *Argument, uncopied Fact) {
						d.Show(
							"the projection is the identity at this site",
							By(Normalized, uncopied, expansion))
					})
			}))
		readRows := a.Have(
			"the projection and reader recover the data of every copied row",
			Statement{
				Binders: "∀x:(num → real). ∀e:num.", Hypotheses: []string{"e ∈ E"},
				Conclusion: "«copyLocalProjection»(x, «copiedLabels»(x, e)) = V(x, e) ∧ " +
					"(x ∈ T ⇒ «copyLocalSignal»(x, «copiedLabels»(x, e)) = c(z(e)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				e := b.FixAs[Nat]("e")
				row := b.Assume()
				chosen := b.TermAs[Nat]("«copyLocalRow»(x, «copiedLabels»(x, e))")
				chosenRow := b.Have(
					"the chosen representative is a row of the same copied label",
					"«copyLocalRow»(x, «copiedLabels»(x, e)) ∈ E ∧ "+
						"«copiedLabels»(x, «copyLocalRow»(x, «copiedLabels»(x, e))) = «copiedLabels»(x, e)",
					By(HilbertDenoted, row))
				b.Show(
					"the original label and the signal number are independent of the representative",
					By(original.At(x, e), row, chosenRow, finiteRows, At(fibres, E, V, z, T, x, chosen, e)))
			}))
		a.Show(
			"the local readings characterize the copied label of each row",
			Witness(projection),
			Witness(reader),
			SplitConjAll(
				Case(
					"read the original label and number on each row",
					By(readRows)),
				Case(
					"every copied label is a row label and its two readings test equality",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Fun[Nat, Nat]]("l")
						inCopiedLabels := b.Assume()
						e, representative := b.ObtainAs[Nat](
							"choose a row with this copied label",
							"∃e:num. e ∈ E ∧ l = «copiedLabels»(x, e)",
							BySets(inCopiedLabels))
						projected := b.Have(
							"the projected label is a label of the representative",
							"«copyLocalProjection»(x, l) = V(x, e)",
							By(Normalized, representative, original.At(x, e)))
						b.Show(
							"use the original label and, on T, equality of the numbered signal",
							SplitConj(
								Case(
									"the original label belongs to the original format",
									BySets(projected, representative)),
								Case(
									"the two readings distinguish the copied label of each possible row",
									Derive(func(d *Argument) {
										f := d.FixAs[Nat]("f")
										row := d.Assume()
										numberEquality := d.Have(
											"the two numbered signals agree exactly when the signals agree",
											"c(z(e)) = c(z(f)) ⇔ z(e) = z(f)",
											By(
												Normalized,
												injectiveNumber,
												representative,
												row,
												functions.InjectiveOnDef.At(alphabet, c),
												set_image.FunInImage.At(z, E, e),
												set_image.FunInImage.At(z, E, f)))
										d.Show(
											"apply the copied-label fibre criterion",
											By(
												representative,
												row,
												finiteRows,
												numberEquality,
												readRows.At(x, e),
												At(fibres, E, V, z, T, x, e, f)))
									})),
							))
					})),
				Case(
					"the projection is the identity outside T",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						outside := b.Assume()
						b.FixAs[Fun[Nat, Nat]]("l")
						b.Show(
							"the projection keeps the entire label outside T",
							By(outside))
					})),
			))
	})
}

// copiedRowTest — a word y whose projection is the row e of V is a copied row exactly when its
// appended readings agree at every site of T with the reading r at the pivot x₀: a copied row j
// reads its own signal there, which the pivot reading identifies, and conversely the projected row
// with the agreeing appended signal is a copied row.
func copiedRowTest(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀T:set(num → real). " +
			"∀x₀:(num → real). " +
			"∀p:((num → real) → (num → num) → num → num). " +
			"∀read:((num → real) → (num → num) → num). " +
			"∀c:(B → num). " +
			"∀r:(num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀e:num.",
		Hypotheses: []string{
			"e ∈ E",
			"∀s:(num → real). p(s, y(s)) = V(s, e)",
			"∀s:(num → real). ∀j:num. " +
				"    j ∈ E ⇒ " +
				"    (y(s) = «copiedLabels»(s, j) ⇔ p(s, y(s)) = V(s, j) ∧ (s ∈ T ⇒ read(s, y(s)) = c(z(j))))",
			"∀j:num. j ∈ E ∧ p(x₀, y(x₀)) = V(x₀, j) ⇒ r = number_label(c(z(j)))",
		},
		Conclusion: "(∃j:num. j ∈ E ∧ (∀s:(num → real). y(s) = «copiedLabels»(s, j))) ⇔ " +
			"(∀s:(num → real). s ∈ T ⇒ number_label(read(s, y(s))) = r)",
	}, func(
		a *Argument,
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		T *Expr[Set[Fun[Nat, Real]]],
		x0 *Arrow[Nat, Real],
		p *Expr[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]],
		read *Expr[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Nat]],
		c *Arrow[B, Nat],
		r *Arrow[Nat, Nat],
		y *Expr[Fun2[Fun[Nat, Real], Nat, Nat]],
		e *Expr[Nat],
		rowIn, projectedRow, rowTest, pivotReading Fact,
	) {
		a.Iff()
		a.Forward(
			"the labels of any matching copied row append its own signal at every site",
			func(b *Argument, copiedRow Fact) {
				j, match := b.UnpackAs[Nat](copiedRow, "j")
				pivot := b.Have(
					"the pivot reading is the signal of that matching copied row",
					"r = number_label(c(z(j)))",
					By(match, rowTest.At(x0, j), pivotReading.At(j)))
				s := b.FixAs[Fun[Nat, Real]]("s")
				inT := b.Assume()
				b.Show(
					"the copied row gives the same appended number at this site",
					By(pivot, match, inT, rowTest.At(s, j)))
			})
		a.Backward(
			"the projected row and correct appended signal give a matching copied row",
			func(b *Argument, agree Fact) {
				b.Show(
					"use the row supplied by the projection",
					Witness(e),
					SplitConj(
						Case(
							"the selected row belongs to the row set",
							By(rowIn)),
						Case(
							"the copied labels agree at all sites",
							Derive(func(d *Argument) {
								s := d.FixAs[Fun[Nat, Real]]("s")
								d.Show(
									"match the original label and the appended number where required",
									By(
										rowIn,
										projectedRow,
										agree.At(s),
										pivotReading.At(e),
										rowTest.At(s, e),
										labelNumberInjective.At(d.TermAs[Nat]("read(s, y(s))"), d.TermAs[Nat]("c(z(e))"))))
							})),
					))
			})
	})
}

// copiedTensorTransport gives the copied label tensor, before any power is taken, the readings
// PoweredCopyTransport raises to tensor powers: a projection to original labels, a reader of the
// decoded signal on the old sites and a reader of the appended signal on T. The coefficient of a
// copied word is that of its projected word, kept where the appended labels agree with the signal
// decoded at the pivot.
func copiedTensorTransport(ctx *Script) *GoalStackNode {
	fibres := copiedLabelFibres(ctx)
	labelReading := copiedLabelReading(ctx, fibres)
	rowTest := copiedRowTest(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S T:set(num → real). " +
			"∀x₀:(num → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B).",
		Hypotheses: []string{
			"finite(E)",
			"x₀ ∈ S",
			"T ⊆ J",
			"decodes_signal(E, V, z, S)",
			"site_tensor_on(R, J, «copiedTensor»)",
		},
		Conclusion: "∃p h g:((num → real) → (num → num) → num → num). " +
			"    (∀s:(num → real). ∀l:(num → num). " +
			"        l ∈ «copiedTensor».labels(s) ⇒ " +
			"        p(s, l) ∈ label_tensor(R, E, V).labels(s) ∧ " +
			"        (s ∈ S ⇒ h(s, l) ∈ «signalLabels») ∧ " +
			"        (s ∈ T ⇒ g(s, l) ∈ «signalLabels»)) ∧ " +
			"    (∀s:(num → real). s ∉ J ⇒ p(s, λi:num. 0) = λi:num. 0) ∧ " +
			"    (∀y:((num → real) → num → num). " +
			"        y ∈ «words»(«copiedTensor») ⇒ " +
			"        (label_tensor(R, E, V).coeff(λs:(num → real). p(s, y(s))) ≠ R.zero ⇒ " +
			"            ∀s:(num → real). s ∈ S ⇒ h(s, y(s)) = h(x₀, y(x₀))) ∧ " +
			"        «copiedTensor».coeff(y) = " +
			"        COND(∀s:(num → real). s ∈ T ⇒ g(s, y(s)) = h(x₀, y(x₀)), " +
			"            label_tensor(R, E, V).coeff(λs:(num → real). p(s, y(s))), " +
			"            R.zero))",
		Abbrev: Abbrev{
			{Name: "signalLabels", Text: "number_labels(card(image(z, E)))"},
			{Name: "chosenOriginalRow", Text: "λs:(num → real). λl:(num → num). εe:num. " +
				"    e ∈ E ∧ V(s, e) = p(s, l)"},
			{Name: "originalReading", Text: "λs:(num → real). λl:(num → num). " +
				"    number_label(c(z(«chosenOriginalRow»(s, l))))"},
			{Name: "copiedReading", Text: "λs:(num → real). λl:(num → num). number_label(read(s, l))"},
			{Name: "projectedRowMatch", Text: "λy:((num → real) → num → num). ∃e:num. " +
				"    e ∈ E ∧ (∀s:(num → real). p(s, y(s)) = V(s, e))"},
			{Name: "copiedRowMatch", Text: "λy:((num → real) → num → num). ∃e:num. " +
				"    e ∈ E ∧ (∀s:(num → real). y(s) = «copiedLabels»(s, e))"},
			{Name: "signalAgreement", Text: "λy:((num → real) → num → num). ∀s:(num → real). " +
				"    s ∈ T ⇒ «copiedReading»(s, y(s)) = «originalReading»(x₀, y(x₀))"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J, S, T *Expr[Set[Fun[Nat, Real]]], x0 *Arrow[Nat, Real], E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]], z *Arrow[Nat, B], finiteRows, pivotOld, copiesIn,
		decodes, targetFormat Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		alphabet := a.TermAs[Set[B]]("image(z, E)")
		alphabetSize := a.TermAs[Nat]("card(image(z, E))")
		W := a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Nat]]("«copiedLabels»")
		Y := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«copiedTensor»")
		finiteAlphabet := a.Have(
			"the set of signal values is finite",
			"finite(image(z, E))",
			By(finiteRows, finite_set.FiniteImage.At(z, E)))
		c, numbered := a.UnpackAs[Fun[B, Nat]](
			a.Simplified(
				GroupPremises(finiteAlphabet, num_segment.FiniteNumberingFrom.At(alphabet, a.TermAs[Nat]("0"))),
				Fwd(nat_arith.AddLeftZeroClause)),
			"c")
		p, read, reads := a.Unpack2As[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat], Fun2[Fun[Nat, Real], Fun[Nat, Nat], Nat]](
			GroupPremises(finiteRows, numbered, At(labelReading, E, V, z, T, c)), "p", "read")
		h := a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«originalReading»")
		g := a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«copiedReading»")
		localReadings := a.Conjuncts(
			reads,
			"the original label and signal number read from each row",
			"the readings characterize each label in the copied image",
			"the projection is unchanged outside the copied sites")
		rowReadings, imageReadings, outsideReadings := localReadings[0], localReadings[1], localReadings[2]
		decodedRows := a.Unfolded(decodes, DecodesSignalDef)
		oldRead := a.Have(
			"on S any row with the projected label gives the same decoded signal",
			Statement{
				Binders:    "∀s:(num → real). ∀l:(num → num). ∀e:num.",
				Hypotheses: []string{"s ∈ S", "e ∈ E", "p(s, l) = V(s, e)"},
				Conclusion: "«originalReading»(s, l) = number_label(c(z(e)))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("l")
				e := b.FixAs[Nat]("e")
				row := b.Assume()
				selected := b.TermAs[Nat]("«chosenOriginalRow»(s, l)")
				selectedRow := b.Have(
					"select a row realizing the projected original label",
					"«chosenOriginalRow»(s, l) ∈ E ∧ V(s, «chosenOriginalRow»(s, l)) = p(s, l)",
					By(HilbertDenoted, row))
				sameSignal := b.Have(
					"the chosen row and the given row share the decoded signal",
					"z(«chosenOriginalRow»(s, l)) = z(e)",
					By(row, selectedRow, decodedRows.At(s, selected, e)))
				b.Show(
					"apply the number-label function to the common signal",
					By(sameSignal))
			}))
		validNumber := a.Have(
			"every row's signal number gives a label of the finite signal alphabet",
			"∀e:num. e ∈ E ⇒ number_label(c(z(e))) ∈ «signalLabels»",
			Derive(func(b *Argument) {
				e := b.FixAs[Nat]("e")
				row := b.Assume()
				b.Show(
					"the row's signal lies in the numbered image",
					BySets(
						Normalized,
						numbered,
						row,
						set_image.FunInImage.At(z, E, e),
						site_tensor.NumberLabelsDef.At(alphabetSize)))
			}))
		labelLaw := a.Have(
			"the projected and read labels have the required local formats",
			Statement{
				Binders:    "∀s:(num → real). ∀l:(num → num).",
				Hypotheses: []string{"l ∈ «copiedTensor».labels(s)"},
				Conclusion: "p(s, l) ∈ label_tensor(R, E, V).labels(s) ∧ " +
					"(s ∈ S ⇒ «originalReading»(s, l) ∈ «signalLabels») ∧ " +
					"(s ∈ T ⇒ «copiedReading»(s, l) ∈ «signalLabels»)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				l := b.FixAs[Fun[Nat, Nat]]("l")
				inCopiedFormat := b.Assume()
				e, row := b.ObtainAs[Nat](
					"choose a row supplying this label",
					"∃e:num. e ∈ E ∧ l = «copiedLabels»(s, e)",
					BySets(Normalized, inCopiedFormat))
				projected := b.Have(
					"the copied row gives the projected original label",
					"p(s, l) = V(s, e)",
					By(Normalized, row, rowReadings.At(s, e)))
				originalLabels := b.TermAs[Fun2[Nat, Nat, Nat]]("V(s)")
				inOriginalImage := b.Have(
					"the projected label lies in the image of the original rows",
					"p(s, l) ∈ image(V(s), E)",
					By(Normalized, row, projected, set_image.FunInImage.At(originalLabels, E, e)))
				b.Show(
					"the row supplies the label in each of the three formats",
					SplitConjAll(
						Case(
							"the projection returns an original label",
							Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteLabelsDef)),
							By(inOriginalImage)),
						Case(
							"the old reading is the numbered signal of the row",
							Derive(func(d *Argument) {
								oldSite := d.Assume()
								d.Show(
									"read the row signal from its projected label",
									By(row, projected, oldSite, oldRead.At(s, l, e), validNumber.At(e)))
							})),
						Case(
							"the appended reading is also a numbered signal",
							Derive(func(d *Argument) {
								copiedSite := d.Assume()
								d.Show(
									"read the row signal from its copied label",
									By(Normalized, row, copiedSite, rowReadings.At(s, e), validNumber.At(e)))
							}))))
			}))
		a.Show(
			"choose the projection, old-site reader, and copied-site reader",
			Witness(p),
			Witness(h),
			Witness(g),
			SplitConjAll(
				Case(
					"the three maps take values in their specified local formats",
					By(labelLaw)),
				Case(
					"the projection preserves padding outside J",
					BySets(Normalized, outsideReadings, copiesIn)),
				Case(
					"the readers detect exactly when a copied word has a row coefficient",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
						inFormat := b.Assume()
						localLabels := b.Have(
							"the word picks a copied label at each site",
							"∀s:(num → real). y(s) ∈ image(«copiedLabels»(s), E)",
							By(
								targetFormat,
								inFormat,
								site_tensor.WordsOfFormat.At(ops, J, Y),
								LabelTensorDef.At(ops, E, W),
								site_tensor.SiteLabelsDef))
						rowEquivalence := b.Have(
							"a local copied label tests the projected label and the signal number",
							Statement{
								Binders: "∀s:(num → real). ∀e:num.", Hypotheses: []string{"e ∈ E"},
								Conclusion: "y(s) = «copiedLabels»(s, e) ⇔ " +
									"p(s, y(s)) = V(s, e) ∧ (s ∈ T ⇒ read(s, y(s)) = c(z(e)))",
							},
							Derive(func(d *Argument) {
								s := d.FixAs[Fun[Nat, Real]]("s")
								d.FixAs[Nat]("e")
								row := d.Assume()
								d.Show(
									"apply the label-image reading to this word at the site",
									By(row, localLabels.At(s), imageReadings.At(s, d.TermAs[Fun[Nat, Nat]]("y(s)"))))
							}))
						originalCoefficient := b.Have(
							"a projected word has coefficient one exactly when it is a row",
							"label_tensor(R, E, V).coeff(λs:(num → real). p(s, y(s))) = "+
								"COND(«projectedRowMatch»(y), R.one, R.zero)",
							Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteCoeffDef)),
							Basic())
						copiedCoefficient := b.Have(
							"a copied word has coefficient one exactly when it is a copied row",
							"«copiedTensor».coeff(y) = COND(«copiedRowMatch»(y), R.one, R.zero)",
							Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteCoeffDef)),
							Basic())
						b.Cases(b.TermAs[Bool]("«projectedRowMatch»(y)"))
						b.When(
							"the projected word is a row, so the old sites all decode that row's signal",
							func(d *Argument, matches Fact) {
								e, row := d.UnpackAs[Nat](matches, "e")
								oldAgreement := d.Have(
									"each old site reads the signal number of the projected row",
									"∀s:(num → real). s ∈ S ⇒ «originalReading»(s, y(s)) = number_label(c(z(e)))",
									Derive(func(f *Argument) {
										s := f.FixAs[Fun[Nat, Real]]("s")
										oldSite := f.Assume()
										f.Show(
											"use the row and the projected label at this old site",
											By(row, oldSite, oldRead.At(s, f.TermAs[Fun[Nat, Nat]]("y(s)"), e)))
									}))
								pivotReading := d.TermAs[Fun[Nat, Nat]]("«originalReading»(x₀, y(x₀))")
								matchesExactly := d.Have(
									"a copied row matches exactly when all appended labels agree",
									"«copiedRowMatch»(y) ⇔ «signalAgreement»(y)",
									By(
										row,
										rowEquivalence,
										pivotOld,
										oldRead,
										At(rowTest, E, V, z, T, x0, p, read, c, pivotReading, y, e)))
								d.Show(
									"use the common readout and the copied-row test",
									By(oldAgreement, pivotOld, matches, matchesExactly, originalCoefficient, copiedCoefficient))
							})
						b.Otherwise(
							"a word whose projection is absent cannot have a copied row",
							func(d *Argument, noOriginal Fact) {
								noCopied := d.Have(
									"a copied row would supply a projected row",
									"¬«copiedRowMatch»(y)",
									Derive(func(f *Argument) {
										negated := f.SupposeNot()
										copiedRow := f.Have(
											"take a copied row for the contradiction",
											"«copiedRowMatch»(y)",
											By(negated))
										e, row := f.UnpackAs[Nat](copiedRow, "e")
										originalRow := f.Have(
											"the same row would realize the projection",
											"«projectedRowMatch»(y)",
											Witness(e),
											By(row, rowEquivalence))
										f.Show(
											"the projected row was assumed absent",
											By(noOriginal, originalRow))
									}))
								d.Show(
									"both coefficients are zero regardless of the readouts",
									By(noOriginal, noCopied, originalCoefficient, copiedCoefficient))
							})
					})),
			))
	})
}

// maskedProduct — in a commutative ring, a kept where P holds and zero
// elsewhere, times b kept where Q holds and zero elsewhere, is a·b kept where
// both hold and zero elsewhere.
var maskedProduct = maskedProductThm{family.Add(registry.ProofEntry{
	Name: "maskedProduct",
	Key:  "prop_e2908116c80080e0",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀a b:A. ∀P Q:bool.",
		Hypotheses: []string{"a ∈ R.carrier", "b ∈ R.carrier"},
		Conclusion: "COND(P, a, R.zero) * COND(Q, b, R.zero) = COND(P ∧ Q, a * b, R.zero)",
	}, func(
		c *Argument,
		R comm_ring.CommRingFact[on.R],
		a, b *Expr[A],
		P, Q *Expr[Bool],
		leftIn, rightIn Fact,
	) {
		c.Cases(P)
		c.When(
			"where P holds, the product is a times the second factor",
			func(d *Argument, first Fact) {
				d.Cases(Q)
				d.When(
					"P and Q both hold",
					func(e *Argument, second Fact) {
						e.Show(
							"take their product",
							By(first, second))
					})
				d.Otherwise(
					"Q fails, so the second factor is zero",
					func(e *Argument, second Fact) {
						e.Show(
							"the product vanishes",
							By(first, second, leftIn, At(comm_ring.MulRightZeroOn.Read(R), a)))
					})
			})
		c.Otherwise(
			"P fails, so the first factor is zero",
			func(d *Argument, first Fact) {
				right := d.TermAs[A]("COND(Q, b, R.zero)")
				secondFactorIn := d.Have(
					"the second factor lies in the ring whether Q holds or not",
					"COND(Q, b, R.zero) ∈ R.carrier",
					By(rightIn, comm_ring.ZeroIn.Read(R)))
				d.Show(
					"multiply by zero",
					By(Normalized, first, secondFactorIn, At(comm_ring.MulLeftZeroOn.Read(R), right)))
			})
	}),
})}

// productLabelPair — a label of each factor at a site pairs to a label of
// the product tensor there.
var productLabelPair = productLabelPairThm{family.Add(registry.ProofEntry{
	Name: "productLabelPair",
	Key:  "prop_5176aa86d76ddb04",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀u v:(num → num).",
		Hypotheses: []string{"u ∈ T.labels(s)", "v ∈ U.labels(s)"},
		Conclusion: "label_pair(u, v) ∈ site_product(R, T, U).labels(s)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u, v *Arrow[Nat, Nat],
		inLeft, inRight Fact,
	) {
		a.Show(
			"the two factor labels witness the pair's membership",
			Simp(
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(set_basic.SetMemberDef),
				Fwd(set_basic.SetComprehensionDef),
				Fwd(set_basic.ComprehensionSpecDef)),
			Witness(u),
			Witness(v),
			BySets(inLeft, inRight))
	}),
})}

// productWordHalves — a word of a product of two tensors on J splits into its
// even and odd halves, a word of each factor, and its coefficient is the
// product of the factors' coefficients at the halves.
var productWordHalves = productWordHalvesThm{family.Add(registry.ProofEntry{
	Name: "productWordHalves",
	Key:  "prop_463629e9046b759d",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀z:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)",
			"z ∈ indexed_functions(J, λs:B. λi:num. 0, site_product(R, T, U).labels)",
		},
		Conclusion: "«evenProductWord» ∈ indexed_functions(J, λs:B. λi:num. 0, T.labels) ∧ " +
			"«oddProductWord» ∈ indexed_functions(J, λs:B. λi:num. 0, U.labels) ∧ " +
			"(∀s:B. z(s) = label_pair(«evenProductWord»(s), «oddProductWord»(s))) ∧ " +
			"site_product(R, T, U).coeff(z) = T.coeff(«evenProductWord») * U.coeff(«oddProductWord»)",
		Abbrev: Abbrev{
			{Name: "evenProductWord", Text: "λs:B. λi:num. z(s, 2 * i)"},
			{Name: "oddProductWord", Text: "λs:B. λi:num. z(s, 2 * i + 1)"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], T, U *Expr[SiteTensor[A, B]],
		z *Arrow2[B, Nat, Nat], leftFormat, rightFormat, productWord Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")
		even := a.TermAs[Fun2[B, Nat, Nat]]("«evenProductWord»")
		odd := a.TermAs[Fun2[B, Nat, Nat]]("«oddProductWord»")
		productFormat := a.Have(
			"the product is on J",
			"site_tensor_on(R, J, site_product(R, T, U))",
			By(R, leftFormat, rightFormat, site_tensor.ProductOn.At(ops, J, T, U)))
		labels := a.Have(
			"the word reads a label of the product at every site",
			"∀s:B. z(s) ∈ site_product(R, T, U).labels(s)",
			By(productFormat, productWord, site_tensor.WordsOfFormat.At(ops, J, product)))
		parts := a.Conjuncts(
			GroupPremises(labels, tensor_spectrum_geometry.ProductWordComponents.At(ops, T, U, z)),
			"the even halves are labels of T",
			"the odd halves are labels of U",
			"the halves pair back to the word",
			"the coefficient is the product of the halves' coefficients")
		a.Show(
			"both halves are indexed words and determine the coefficient",
			SplitConjAll(
				Case(
					"the even half has the left format",
					By(leftFormat, parts[0], tensor_spectrum_geometry.LabelledWordOnSites.At(ops, J, T, even))),
				Case(
					"the odd half has the right format",
					By(rightFormat, parts[1], tensor_spectrum_geometry.LabelledWordOnSites.At(ops, J, U, odd))),
				Case(
					"pairing the halves recovers the product labels",
					By(parts[2])),
				Case(
					"the two halves supply the factor coefficients",
					By(parts[3])),
			))
	}),
})}

// productCopyTransport pairs the local projection and signal readings when two tensors are multiplied.
func productCopyTransport(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S T:set(B). " +
			"∀s₀:B. " +
			"∀X₁ Y₁ Q₁ X₂ Y₂ Q₂:site_tensor(A, B). " +
			"∀p₁ h₁ g₁ p₂ h₂ g₂:(B → (num → num) → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, X₁)",
			"site_tensor_on(R, J, Y₁)",
			"site_tensor_on(R, J, X₂)",
			"site_tensor_on(R, J, Y₂)",
			"«copyTransport»(X₁, Y₁, Q₁, p₁, h₁, g₁)",
			"«copyTransport»(X₂, Y₂, Q₂, p₂, h₂, g₂)",
		},
		Conclusion: "«copyTransport»(site_product(R, X₁, X₂), " +
			"    site_product(R, Y₁, Y₂), " +
			"    site_product(R, Q₁, Q₂), " +
			"    «pairReadings»(p₁, p₂), " +
			"    «pairReadings»(h₁, h₂), " +
			"    «pairReadings»(g₁, g₂))",
		Abbrev: Abbrev{
			{Name: "evenCopyWord", Text: "λy:(B → num → num). λs:B. λi:num. y(s, 2 * i)"},
			{Name: "oddCopyWord", Text: "λy:(B → num → num). λs:B. λi:num. y(s, 2 * i + 1)"},
			{Name: "leftProjectedCopyWord", Text: "λy:(B → num → num). λs:B. p₁(s, «evenCopyWord»(y, s))"},
			{Name: "rightProjectedCopyWord", Text: "λy:(B → num → num). λs:B. p₂(s, «oddCopyWord»(y, s))"},
			{Name: "leftSignalTest", Text: "λy:(B → num → num). ∀s:B. " +
				"    s ∈ T ⇒ g₁(s, «evenCopyWord»(y, s)) = h₁(s₀, «evenCopyWord»(y, s₀))"},
			{Name: "rightSignalTest", Text: "λy:(B → num → num). ∀s:B. " +
				"    s ∈ T ⇒ g₂(s, «oddCopyWord»(y, s)) = h₂(s₀, «oddCopyWord»(y, s₀))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S, T *Expr[Set[B]],
		s0 *Expr[B],
		X1, Y1, Q1, X2, Y2, Q2 *Expr[SiteTensor[A, B]],
		p1, h1, g1, p2, h2, g2 *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		leftOriginal, leftCopied, rightOriginal, rightCopied, leftReads, rightReads Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		parts := a.Conjuncts(
			leftReads,
			"left local formats",
			"left padding rule",
			"left coefficient rule")
		leftLocal, leftPadding, leftWord := parts[0], parts[1], parts[2]
		parts = a.Conjuncts(
			rightReads,
			"right local formats",
			"right padding rule",
			"right coefficient rule")
		rightLocal, rightPadding, rightWord := parts[0], parts[1], parts[2]
		a.Show(
			"the paired maps give the product formats, padding, and coefficient rule",
			SplitConjAll(
				Case(
					"each pair of labels maps to a pair of the appropriate labels",
					Derive(func(b *Argument) {
						s := b.FixAs[B]("s")
						l := b.FixAs[Fun[Nat, Nat]]("l")
						pairIn := b.Assume()
						even := b.TermAs[Fun[Nat, Nat]]("λi:num. l(2 * i)")
						odd := b.TermAs[Fun[Nat, Nat]]("λi:num. l(2 * i + 1)")
						halves := b.Have(
							"the even and odd halves belong to the copied factors",
							"(λi:num. l(2 * i)) ∈ Y₁.labels(s) ∧ (λi:num. l(2 * i + 1)) ∈ Y₂.labels(s)",
							By(pairIn, tensor_spectrum_geometry.ProductLabelHalves.At(ops, Y1, Y2, s, l)))
						b.Show(
							"pair the factorwise outputs for each map",
							SplitConjAll(
								Case(
									"pair the projected original labels",
									By(
										halves,
										leftLocal.At(s, even),
										rightLocal.At(s, odd),
										At(
											productLabelPair,
											ops,
											X1,
											X2,
											s,
											b.TermAs[Fun[Nat, Nat]]("p₁(s, λi:num. l(2 * i))"),
											b.TermAs[Fun[Nat, Nat]]("p₂(s, λi:num. l(2 * i + 1))")))),
								Case(
									"pair the decoded labels at each old site",
									Derive(func(c *Argument) {
										oldSite := c.Assume()
										c.Show(
											"both decoded labels belong to the respective signal alphabets",
											By(
												oldSite,
												halves,
												leftLocal.At(s, even),
												rightLocal.At(s, odd),
												At(
													productLabelPair,
													ops,
													Q1,
													Q2,
													s0,
													c.TermAs[Fun[Nat, Nat]]("h₁(s, λi:num. l(2 * i))"),
													c.TermAs[Fun[Nat, Nat]]("h₂(s, λi:num. l(2 * i + 1))"))))
									})),
								Case(
									"pair the appended labels at each copied site",
									Derive(func(c *Argument) {
										copiedSite := c.Assume()
										c.Show(
											"both appended labels belong to the respective signal alphabets",
											By(
												copiedSite,
												halves,
												leftLocal.At(s, even),
												rightLocal.At(s, odd),
												At(
													productLabelPair,
													ops,
													Q1,
													Q2,
													s0,
													c.TermAs[Fun[Nat, Nat]]("g₁(s, λi:num. l(2 * i))"),
													c.TermAs[Fun[Nat, Nat]]("g₂(s, λi:num. l(2 * i + 1))"))))
									})),
							))
					})),
				Case(
					"pairing the two padding labels gives the padding label",
					By(Normalized, leftPadding, rightPadding, site_tensor.LabelPairZero)),
				Case(
					"a product word splits into two independent, coefficientwise tests",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun2[B, Nat, Nat]]("y")
						inCopiedFormat := b.Assume()
						even := b.TermAs[Fun2[B, Nat, Nat]]("«evenCopyWord»(y)")
						odd := b.TermAs[Fun2[B, Nat, Nat]]("«oddCopyWord»(y)")
						leftProjection := b.TermAs[Fun2[B, Nat, Nat]]("«leftProjectedCopyWord»(y)")
						rightProjection := b.TermAs[Fun2[B, Nat, Nat]]("«rightProjectedCopyWord»(y)")
						copied := b.Have(
							"the two halves are copied words and their coefficients multiply",
							"«evenCopyWord»(y) ∈ «words»(Y₁) ∧ "+
								"«oddCopyWord»(y) ∈ «words»(Y₂) ∧ "+
								"site_product(R, Y₁, Y₂).coeff(y) = Y₁.coeff(«evenCopyWord»(y)) * Y₂.coeff(«oddCopyWord»(y))",
							By(R, leftCopied, rightCopied, inCopiedFormat, productWordHalves.At(ops, J, Y1, Y2, y)))
						leftLabels := b.Have(
							"the even projection chooses labels of the left original factor",
							"∀s:B. «leftProjectedCopyWord»(y, s) ∈ X₁.labels(s)",
							By(leftCopied, copied, site_tensor.WordsOfFormat.At(ops, J, Y1), leftLocal))
						rightLabels := b.Have(
							"the odd projection chooses labels of the right original factor",
							"∀s:B. «rightProjectedCopyWord»(y, s) ∈ X₂.labels(s)",
							By(rightCopied, copied, site_tensor.WordsOfFormat.At(ops, J, Y2), rightLocal))
						originalCoefficient := b.Have(
							"the projected coefficient is the product of the projected factor coefficients",
							"site_product(R, X₁, X₂).coeff(λs:B. «pairReadings»(p₁, p₂, s, y(s))) = "+
								"X₁.coeff(«leftProjectedCopyWord»(y)) * X₂.coeff(«rightProjectedCopyWord»(y))",
							By(
								leftLabels,
								rightLabels,
								site_tensor.ProductCoeffPairing.At(ops, X1, X2, leftProjection, rightProjection)))
						leftCoefficient := b.TermAs[A]("X₁.coeff(«leftProjectedCopyWord»(y))")
						rightCoefficient := b.TermAs[A]("X₂.coeff(«rightProjectedCopyWord»(y))")
						coefficientsIn := b.Have(
							"the projected factor coefficients are ring elements",
							"X₁.coeff(«leftProjectedCopyWord»(y)) ∈ R.carrier ∧ "+
								"X₂.coeff(«rightProjectedCopyWord»(y)) ∈ R.carrier",
							By(
								R,
								leftOriginal,
								rightOriginal,
								site_tensor.OnCoeffIn.At(ops, J, X1, leftProjection),
								site_tensor.OnCoeffIn.At(ops, J, X2, rightProjection)))
						b.Show(
							"combine the two tests and transport both old readings",
							SplitConj(
								Case(
									"a nonzero projected coefficient has coherent old-site labels",
									Derive(func(c *Argument) {
										nonzero := c.Assume()
										factorNonzero := c.Have(
											"both projected factor coefficients are nonzero",
											"X₁.coeff(«leftProjectedCopyWord»(y)) ≠ R.zero ∧ X₂.coeff(«rightProjectedCopyWord»(y)) ≠ R.zero",
											By(
												coefficientsIn,
												originalCoefficient,
												nonzero,
												At(comm_ring.MulLeftZeroOn.Read(R), rightCoefficient),
												At(comm_ring.MulRightZeroOn.Read(R), leftCoefficient)))
										c.Show(
											"pair the two coherent old-site readings",
											By(factorNonzero, copied, leftWord.At(even), rightWord.At(odd)))
									})),
								Case(
									"the copied coefficient is selected by both factor tests",
									Derive(func(c *Argument) {
										left := c.TermAs[Bool]("«leftSignalTest»(y)")
										right := c.TermAs[Bool]("«rightSignalTest»(y)")
										mask := c.Have(
											"paired labels agree exactly when both factor labels agree",
											"(∀s:B. s ∈ T ⇒ «pairReadings»(g₁, g₂, s, y(s)) = «pairReadings»(h₁, h₂, s₀, y(s₀))) ⇔ "+
												"«leftSignalTest»(y) ∧ «rightSignalTest»(y)",
											Derive(func(d *Argument) {
												readAtSite := d.Have(
													"at each site the paired signal agrees exactly when both components agree",
													"∀s:B. "+
														"    («pairReadings»(g₁, g₂, s, y(s)) = «pairReadings»(h₁, h₂, s₀, y(s₀)) ⇔ "+
														"        g₁(s, «evenCopyWord»(y, s)) = h₁(s₀, «evenCopyWord»(y, s₀)) ∧ "+
														"        g₂(s, «oddCopyWord»(y, s)) = h₂(s₀, «oddCopyWord»(y, s₀)))",
													Derive(func(e *Argument) {
														e.FixAs[B]("s")
														e.Show(
															"apply injectivity to the two explicit pairs",
															By(site_tensor.LabelPairInjective.At(
																e.TermAs[Fun[Nat, Nat]]("g₁(s, «evenCopyWord»(y, s))"),
																e.TermAs[Fun[Nat, Nat]]("g₂(s, «oddCopyWord»(y, s))"),
																e.TermAs[Fun[Nat, Nat]]("h₁(s₀, «evenCopyWord»(y, s₀))"),
																e.TermAs[Fun[Nat, Nat]]("h₂(s₀, «oddCopyWord»(y, s₀))"))))
													}))
												d.Show(
													"having both agreements at every copied site is the conjunction of the two tests",
													By(readAtSite))
											}))
										c.Show(
											"combine the factor masks with the product formula",
											By(
												R,
												originalCoefficient,
												copied,
												coefficientsIn,
												leftWord.At(even),
												rightWord.At(odd),
												mask,
												maskedProduct.At(ops, leftCoefficient, rightCoefficient, left, right)))
									})),
							))
					})),
			))
	})
}

// PoweredCopyTransport — a copy transport of X, Y and Q gives one of their n-th tensor powers. A
// copy transport is a projection from the labels of Y to those of X with readers of the old and the
// appended signal into the labels of Q at s₀, under which each coefficient of Y is the projected
// coefficient of X, kept where the appended signal agrees with the old one. The proof is an
// induction on n that pairs the readings of X, Y and Q with those of their n-th powers.
var PoweredCopyTransport = poweredCopyTransportThm{family.Add(registry.ProofEntry{
	Name: "PoweredCopyTransport",
	Key:  "prop_183b1db2ad07dd72",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S T:set(B). ∀s₀:B. ∀X Y Q:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(R, J, X)",
			"site_tensor_on(R, J, Y)",
			"∃p h g:(B → (num → num) → num → num). «copyTransport»(X, Y, Q, p, h, g)",
		},
		Conclusion: "∃p h g:(B → (num → num) → num → num). " +
			"    «copyTransport»(site_power(R, X, n), site_power(R, Y, n), site_power(R, Q, n), p, h, g)",
		Abbrev: Abbrev{
			{Name: "copyTransport", Text: "λX Y Q:site_tensor(A, B). λp h g:(B → (num → num) → num → num). " +
				"    (∀s:B. ∀l:(num → num). " +
				"        l ∈ Y.labels(s) ⇒ " +
				"        p(s, l) ∈ X.labels(s) ∧ " +
				"        (s ∈ S ⇒ h(s, l) ∈ Q.labels(s₀)) ∧ " +
				"        (s ∈ T ⇒ g(s, l) ∈ Q.labels(s₀))) ∧ " +
				"    (∀s:B. s ∉ J ⇒ p(s, λi:num. 0) = λi:num. 0) ∧ " +
				"    (∀y:(B → num → num). " +
				"        y ∈ «words»(Y) ⇒ " +
				"        (X.coeff(λs:B. p(s, y(s))) ≠ R.zero ⇒ ∀s:B. s ∈ S ⇒ h(s, y(s)) = h(s₀, y(s₀))) ∧ " +
				"        Y.coeff(y) = " +
				"        COND(∀s:B. s ∈ T ⇒ g(s, y(s)) = h(s₀, y(s₀)), X.coeff(λs:B. p(s, y(s))), R.zero))"},
			{Name: "pairReadings", Text: "λf g:(B → (num → num) → num → num). λs:B. λl:(num → num). " +
				"    label_pair(f(s, λi:num. l(2 * i)), g(s, λi:num. l(2 * i + 1)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		productTransport := productCopyTransport(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S, T *Expr[Set[B]],
			s0 *Expr[B],
			X, Y, Q *Expr[SiteTensor[A, B]],
			n *Expr[Nat],
			originalFormat, copiedFormat, unpoweredTransport Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			p1, h1, g1, factorRead := a.Unpack3As[Fun3[B, Fun[Nat, Nat], Nat, Nat], Fun3[B, Fun[Nat, Nat], Nat, Nat], Fun3[B, Fun[Nat, Nat], Nat, Nat]](
				unpoweredTransport, "p₁", "h₁", "g₁")
			padding := a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λl:(num → num). λi:num. 0")
			a.Induct(n)
			a.Base(
				"the three zeroth powers carry only the padding label",
				Witness(padding),
				Witness(padding),
				Witness(padding),
				SplitConjAll(
					Case(
						"each local format is the singleton padding label",
						Simp(
							Fwd(tensor_spectrum_geometry.SitePowerDef),
							Fwd(comm_monoid.MonoidPowDef),
							Fwd(site_tensor.SiteUnitDef),
							Fwd(site_tensor.SiteLabelsDef)),
						BySets()),
					Case(
						"the zeroth projection preserves padding",
						BySets()),
					Case(
						"the coefficient rule is the unit coefficient rule",
						Simp(
							Fwd(tensor_spectrum_geometry.SitePowerDef),
							Fwd(comm_monoid.MonoidPowDef),
							Fwd(site_tensor.SiteUnitDef),
							Fwd(site_tensor.SiteLabelsDef),
							Fwd(site_tensor.SiteCoeffDef)),
						Derive(func(b *Argument) {
							b.FixAs[Fun2[B, Nat, Nat]]("y")
							inUnit := b.Assume()
							b.Show(
								"the only word of the unit is everywhere padding",
								BySets(
									Normalized,
									inUnit,
									indexed_functions.IndexedFunctionsDef.At(J, b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. 0"),
										b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("λs:B. {λi:num. 0}"))))
						})),
				))
			a.Step(
				"the successor powers pair X, Y and Q with their n-th powers",
				func(b *Argument, previous Fact) {
					p2, h2, g2, powerRead := b.Unpack3As[Fun3[B, Fun[Nat, Nat], Nat, Nat], Fun3[B, Fun[Nat, Nat], Nat, Nat], Fun3[B, Fun[Nat, Nat], Nat, Nat]](
						previous, "p₂", "h₂", "g₂")
					powerX := b.TermAs[SiteTensor[A, B]]("site_power(R, X, n)")
					powerY := b.TermAs[SiteTensor[A, B]]("site_power(R, Y, n)")
					powerQ := b.TermAs[SiteTensor[A, B]]("site_power(R, Q, n)")
					poweredOriginal := b.Have(
						"the preceding original power is on J",
						"site_tensor_on(R, J, site_power(R, X, n))",
						By(
							Normalized,
							R,
							originalFormat,
							tensor_spectrum_geometry.SitePowerDef.At(ops, X, n),
							site_tensor.PowerOn.At(ops, J, X, n)))
					poweredCopied := b.Have(
						"the preceding copied power is on J",
						"site_tensor_on(R, J, site_power(R, Y, n))",
						By(
							Normalized,
							R,
							copiedFormat,
							tensor_spectrum_geometry.SitePowerDef.At(ops, Y, n),
							site_tensor.PowerOn.At(ops, J, Y, n)))
					productRead := b.Have(
						"the paired maps transport the coefficient test to the products",
						"«copyTransport»(site_product(R, X, site_power(R, X, n)), "+
							"    site_product(R, Y, site_power(R, Y, n)), "+
							"    site_product(R, Q, site_power(R, Q, n)), "+
							"    «pairReadings»(p₁, p₂), "+
							"    «pairReadings»(h₁, h₂), "+
							"    «pairReadings»(g₁, g₂))",
						By(
							R,
							originalFormat,
							copiedFormat,
							poweredOriginal,
							poweredCopied,
							factorRead,
							powerRead,
							At(productTransport, ops, J, S, T, s0, X, Y, Q, powerX, powerY, powerQ, p1, h1, g1, p2, h2, g2)))
					b.Show(
						"the successor powers are precisely these products",
						Witness(b.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«pairReadings»(p₁, p₂)")),
						Witness(b.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«pairReadings»(h₁, h₂)")),
						Witness(b.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«pairReadings»(g₁, g₂)")),
						By(
							Normalized,
							productRead,
							tensor_spectrum_geometry.SitePowerClauses.At(ops, X, n),
							tensor_spectrum_geometry.SitePowerClauses.At(ops, Y, n),
							tensor_spectrum_geometry.SitePowerClauses.At(ops, Q, n)))
				})
		})
	}),
})}
