// padded_tensor.go — the padded tensor, T beside a one-time pad of q letters, is a tensor on its
// 2m + 1 legs, and it is not zero when T is not: T extended by legs whose labels the padded
// condition ties to T's.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedTensorOn — T beside a one-time pad of q letters, with g below q wherever T does not vanish,
// is a tensor on the legs below 2m + 1: T extended past its legs by the tap m and the pads, which
// carry the q letters, and the empty label elsewhere (site_tensor.ConditionedLegsOn). Where the
// padded condition holds and T does not vanish at the choice cut at m, g of that choice is below q,
// so the condition puts a letter on every leg from m on: g plus the pad letter modulo q at m, the
// pad letter on the pads, and the empty label on the other legs.
var PaddedTensorOn = paddedTensorOnThm{family.Add(registry.ProofEntry{
	Name: "PaddedTensorOn",
	Key:  "prop_d5b4dd2d11a733d8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
		},
		Conclusion: "site_tensor_on(field_ring(K), {j:num | j < m + 1 + m}, «padded»)",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The labels of the padded tensor past T's legs: the q letters on the tap and the pads, the
			// empty label elsewhere.
			{Name: "padLabels", Text: "λj:num. " +
				"    COND(j = m ∨ (m < j ∧ j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z), number_labels(q), {λk:num. 0})"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		onT, below Fact,
	) {
		ring := field.RingOn.Read(isField)
		finiteLabels := a.Have(
			"each leg past T's carries finitely many labels, the q letters or the empty label alone",
			"∀j:num. finite(«padLabels»(j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"both are finite",
					By(site_tensor.NumberLabelsCard.At(q), finite_set.FiniteSing))
			}))
		emptyPast := a.Have(
			"from 2m + 1 on a leg carries the empty label alone",
			"∀j:num. m + 1 + m ≤ j ⇒ «padLabels»(j) = {λk:num. 0}",
			ByArith())
		lettered := a.Have(
			"where the padded condition holds and T does not vanish at "+
				"the cut choice, each leg from m on carries one of its labels",
			Statement{
				Binders:    "∀y:(num → num → num).",
				Hypotheses: []string{"«padCondition»(y)", "T.coeff(«cut»(y)) ≠ K.zero"},
				Conclusion: "∀i:num. m ≤ i ⇒ y(i) ∈ «padLabels»(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				condition := b.Conjuncts(
					b.Assume(),
					"a pad letter c with g plus c at m and c on the pads",
					"the empty label on the other legs past m",
					"and T does not vanish at the cut choice")
				gBelow := b.Have(
					"g at the cut choice is below q",
					"g(«cut»(y)) < q",
					By(condition[2], below.At(b.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(y)"))))
				_, letter := b.UnpackAs[Nat](condition[0], "c")
				padParts := b.Conjuncts(
					letter,
					"c is below q",
					"the letter at m is g plus c",
					"and the pads carry c")
				i := b.FixAs[Nat]("i")
				fromM := b.Assume()
				b.Cases(Equal(i, m))
				b.When(
					"at m y carries g plus c, a letter below q",
					func(e *Argument, atM Fact) {
						bound := e.Have(
							"g plus c modulo q is below q",
							"«cycle»(g(«cut»(y)), c) < q",
							ByArith(padParts[0], gBelow))
						letters := e.Have(
							"the labels at m are the q letters",
							"«padLabels»(i) = number_labels(q)",
							By(atM))
						e.Show(
							"y carries g plus c there, one of them",
							Simp(Fwd(letters), Fwd(atM), Fwd(padParts[1]), Fwd(site_tensor.NumberLabelsDef)),
							BySets(bound))
					})
				b.Otherwise(
					"past m",
					func(e *Argument, notM Fact) {
						e.Cases(e.TermAs[Bool]("m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z"))
						e.When(
							"on a pad y carries c",
							func(f *Argument, pad Fact) {
								index := f.Have(
									"i is the pad m + 1 + j of j = i - (m + 1)",
									"i - (m + 1) < m ∧ m + 1 + (i - (m + 1)) = i",
									ByArith(pad))
								carried := f.Have(
									"y carries c there",
									"y(i) = number_label(c)",
									By(Normalized, pad, index, padParts[2].At(f.TermAs[Nat]("i - (m + 1)"))))
								letters := f.Have(
									"the labels there are the q letters",
									"«padLabels»(i) = number_labels(q)",
									By(pad))
								f.Show(
									"y carries c there, one of them",
									Simp(Fwd(letters), Fwd(carried), Fwd(site_tensor.NumberLabelsDef)),
									BySets(padParts[0]))
							})
						e.Otherwise(
							"elsewhere y carries the empty label, the one label of the leg",
							func(f *Argument, notPad Fact) {
								other := f.Have(
									"i is past m and no letter leg",
									"m < i ∧ ¬(m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z)",
									ByArith(fromM, notM, notPad))
								ground := f.Have(
									"the labels there are the empty label alone, which y carries",
									"«padLabels»(i) = {λk:num. 0} ∧ y(i) = (λk:num. 0)",
									By(notM, other, condition[1].At(i)))
								f.Show(
									"the label of the leg",
									BySets(ground))
							})
					})
			}))
		a.Show(
			"T extended past its legs by the tap and the pads, "+
				"its coefficient kept where the padded condition holds",
			By(
				ring,
				onT,
				finiteLabels,
				emptyPast,
				lettered,
				a.Have(
					"T's legs are among the 2m + 1",
					"m ≤ m + 1 + m",
					ByArith()),
				At(
					site_tensor.ConditionedLegsOn,
					a.TermAs[RingOps[A]]("field_ring(K)"),
					m,
					a.TermAs[Nat]("m + 1 + m"),
					T,
					a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«padLabels»"),
					a.TermAs[Fun[Op[Nat], Bool]]("«padCondition»")),
				field.FieldRingDef))
	}),
})}

// PaddedNonzero — T beside a one-time pad of q letters is not zero when T is not, g lying below q
// wherever T does not vanish (site_tensor.ConditionedLegsNonzero): a choice y where T does not
// vanish carries the empty label past T's legs, the one label there, so y with the tap's letter g(y)
// put at m is cut back to y itself, and with the pad letter 0 it meets the padded condition — g(y)
// plus 0 at the tap, and the empty label, which is the label of the letter 0, on every pad and past
// them.
var PaddedNonzero = paddedNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PaddedNonzero",
	Key:  "prop_b6b915e06ebe8c9b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
		},
		Conclusion: "site_nonzero(field_ring(K), «padded»)",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		onT, nonzero, below Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		extends := a.Have(
			"each choice where T does not vanish agrees on T's legs with a choice meeting the padded condition",
			Statement{
				Binders:    "∀x:(num → num → num).",
				Hypotheses: []string{"T.coeff(x) ≠ K.zero"},
				Conclusion: "∃y:(num → num → num). «padCondition»(y) ∧ (∀j:num. j < m ⇒ y(j) = x(j))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun2[Nat, Nat, Nat]]("x")
				nonzeroAt := b.Assume()
				empty := b.Have(
					"past T's legs x carries the empty label, the one label there",
					"∀j:num. ¬(j < m) ⇒ x(j) = (λk:num. 0)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						past := c.Assume()
						c.Show(
							"T does not vanish at x, so x(j) is a label of the leg j outside T's legs",
							BySets(
								past,
								nonzeroAt,
								site_tensor.NonzeroAtLabels.At(fieldRing, legs, T, x, j),
								site_tensor.OnOutside.Read(onT).At(j)))
					}))
				cutBack := b.Have(
					"x with the tap's letter g(x) put at m, cut back to T's legs, is x",
					"«cut»(λj:num. COND(j = m, number_label(g(x)), x(j))) = x",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.FixAs[Nat]("k")
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"on T's legs nothing moved",
							func(d *Argument, before Fact) {
								d.Show(
									"the leg keeps x's label",
									ByArith(before))
							})
						c.Otherwise(
							"past T's legs x carries the empty label",
							func(d *Argument, past Fact) {
								d.Show(
									"the cut puts the empty label there too",
									ByArith(past, empty.At(j)))
							})
					}))
				zero := b.TermAs[Nat]("0")
				b.Take(b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, number_label(g(x)), x(j))"))
				b.Show(
					"with the pad letter 0 that choice meets the padded condition, and below m it is x",
					SplitConj(
						Case(
							"the padded condition, cut back to x",
							cutBack.Rw(),
							SplitConj(
								Case(
									"the tap carries g(x) plus 0 and every pad the letter 0",
									Witness(zero),
									SplitConj(
										Case(
											"0 is a letter, g(x) lying below q, and g(x) plus 0 is g(x)",
											ByArith(nonzeroAt, below.At(x))),
										Case(
											"a pad carries the empty label, which is the label of the letter 0",
											Derive(func(d *Argument) {
												d.FixAs[Nat]("j")
												d.Assume()
												d.Do(Funext())
												k := d.FixAs[Nat]("k")
												d.Show(
													"x carries the empty label past T's legs",
													ByArith(empty.At(d.TermAs[Nat]("m + 1 + j")), site_tensor.NumberLabelDef.At(zero, k)))
											})))),
								Case(
									"past the tap and the pads x carries the empty label",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										past := d.Assume()
										d.Show(
											"past T's legs x carries the empty label",
											ByArith(past, empty.At(j)))
									})))),
						Case(
							"below m nothing moved",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								before := c.Assume()
								c.Show(
									"a leg below m is not the tap",
									ByArith(before))
							}))))
			}))
		a.Show(
			"T extended past its legs, its coefficient kept where the padded condition holds",
			By(
				onT,
				nonzero,
				extends,
				At(
					site_tensor.ConditionedLegsNonzero,
					fieldRing,
					m,
					T,
					a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«padded».labels"),
					a.TermAs[Fun[Op[Nat], Bool]]("«padCondition»")),
				site_tensor.SiteLabelsDef))
	}),
})}
