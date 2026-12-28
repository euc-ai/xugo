// tapped_tensor.go — T with k taps of g, site_tapped(R, m, q, k, T, g): with no tap it is T; it
// is a tensor on its m + k legs where g is below q; it is not zero where T is not; its
// coefficients with k + 1 taps are those with k taps and one more tap after them, and so T with
// k + 1 taps is T with k taps and one more tap. T with one tap is read off its labels and
// coefficients, and a tensor with those labels and coefficients is T with one tap. A choice cut
// at n and then at m ≤ n is cut at m.

package tensor_family

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// LabelCutTwice — a choice of labels cut at n and then at m, m ≤ n, is the choice cut at m: below m
// both keep its labels, and from m on both carry the empty label.
var LabelCutTwice = labelCutTwiceThm{family.Add(registry.ProofEntry{
	Name: "LabelCutTwice",
	Key:  "prop_59a3679cda840c6d",
	Build: family.Theorem(Statement{
		Binders:    "∀m n:num. ∀y:(num → num → num).",
		Hypotheses: []string{"m ≤ n"},
		Conclusion: "label_cut(m, label_cut(n, y)) = label_cut(m, y)",
	}, func(a *Argument, m, n *Expr[Nat], y *Arrow2[Nat, Nat, Nat], lower Fact) {
		a.Show(
			"index by index the two cuts agree",
			Simp(Fwd(LabelCutDef)),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both keep y, j lying below n too",
					func(c *Argument, below Fact) {
						c.Show(
							"the label of y at j",
							ByArith(below, lower))
					})
				b.Otherwise(
					"from m on both carry the empty label",
					func(c *Argument, past Fact) {
						c.Show(
							"the empty label",
							By(past))
					})
			}))
	}),
})}

// TappedTensorNone — T with no tap is T, for T a tensor on the legs below m: below m the tapped
// tensor has T's labels and past them the empty label alone, which is T's label there; a choice
// carrying the empty label past m is its own cut, where the tapped tensor has T's coefficient, and
// at any other choice both are zero, T having the empty label alone past m.
var TappedTensorNone = tappedTensorNoneThm{family.Add(registry.ProofEntry{
	Name: "TappedTensorNone",
	Key:  "prop_1e2d6f686f081964",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀m q:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Hypotheses: []string{"site_tensor_on(field_ring(K), {j:num | j < m}, T)"},
		Conclusion: "site_tapped(field_ring(K), m, q, 0, T, g) = T",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		onT Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		outside := a.Have(
			"past m, T has the empty label alone",
			"∀j:num. ¬(j < m) ⇒ T.labels(j) = {λl:num. 0}",
			By(onT, site_tensor.OnOutside))
		labels := a.Have(
			"with no tap the labels are T's",
			"site_tapped(field_ring(K), m, q, 0, T, g).labels = T.labels",
			Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteLabelsDef)),
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"on a leg of T",
					func(c *Argument, leg Fact) {
						c.Show(
							"T's labels",
							By(leg))
					})
				b.Otherwise(
					"past the legs",
					func(c *Argument, past Fact) {
						c.Show(
							"T's only label there, the empty label",
							ByArith(past, outside.At(j)))
					})
			}))
		coefficients := a.Have(
			"and the coefficients are T's",
			"site_tapped(field_ring(K), m, q, 0, T, g).coeff = T.coeff",
			Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteCoeffDef), Fwd(nat_arith.AddZero)),
			Derive(func(b *Argument) {
				y := b.FixAs[Op[Nat]]("y")
				b.Cases(b.TermAs[Bool]("∀j:num. m ≤ j ⇒ y(j) = λl:num. 0"))
				b.When(
					"a choice carrying the empty label past the legs is its own cut",
					func(c *Argument, emptyPast Fact) {
						own := c.Have(
							"y is its own cut",
							"label_cut(m, y) = y",
							Simp(Fwd(LabelCutDef)),
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Cases(d.TermAs[Bool]("j < m"))
								d.When(
									"below m the cut keeps y",
									func(e *Argument, leg Fact) {
										e.Show(
											"y's label",
											By(leg))
									})
								d.Otherwise(
									"past m y carries the empty label already",
									func(e *Argument, past Fact) {
										atLeast := e.Have(
											"j is at least m",
											"m ≤ j",
											ByArith(past))
										e.Show(
											"the empty label",
											By(Normalized, past, atLeast, emptyPast.At(j)))
									})
							}))
						vacuous := c.Have(
							"no tap index lies below 0",
							"∀i:num. i < 0 ⇒ y(m + i) = number_label(g(label_cut(m, y)))",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								none := d.Assume()
								d.Show(
									"no such index",
									ByArith(none))
							}))
						c.Show(
							"T's coefficient at y",
							By(vacuous, emptyPast, own))
					})
				b.Otherwise(
					"a choice with another label past the legs",
					func(c *Argument, other Fact) {
						j, witness := c.ObtainAs[Nat](
							"an index j past m where y carries another label",
							"∃j:num. m ≤ j ∧ y(j) ≠ (λl:num. 0)",
							By(other))
						parts := c.Conjuncts(
							witness,
							"j is past m",
							"y carries another label there")
						jPast, otherLabel := parts[0], parts[1]
						notBelow := c.Have(
							"j is no leg of T",
							"¬(j < m)",
							ByArith(jPast))
						zero := c.Have(
							"T vanishes at y, which carries a label off T's at j",
							"T.coeff(y) = field_ring(K).zero",
							BySets(
								otherLabel,
								notBelow,
								onT,
								site_tensor.NonzeroAtLabels.At(fieldRing, legs, T, y, j),
								site_tensor.OnOutside.At(fieldRing, legs, T, j)))
						c.Show(
							"where both are zero",
							By(other, zero))
					})
			}))
		a.Show(
			"two tensors with the same labels and coefficients are one",
			By(labels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}

// TappedTensorOn — T with k taps of g, g below q wherever T does not vanish, is a tensor on its
// m + k legs: it extends T past its legs by the taps, each with the q letters as its labels, and the
// empty label alone from m + k on (site_tensor.ConditionedLegsOn). Where the taps carry the label of
// g at the cut choice and T does not vanish there, g of that choice is below q, so each tap carries
// one of the q letters, and the legs past them carry the empty label.
var TappedTensorOn = tappedTensorOnThm{family.Add(registry.ProofEntry{
	Name: "TappedTensorOn",
	Key:  "prop_ea76c1e14f24f3ed",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀m q k:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
		},
		Conclusion: "site_tensor_on(field_ring(K), " +
			"    {j:num | j < m + k}, " +
			"    site_tapped(field_ring(K), m, q, k, T, g))",
		Abbrev: Abbrev{
			// The labels of the legs past T's: the q letters on the k taps, the empty label past them.
			{Name: "letters", Text: "λj:num. COND(j < m + k, number_labels(q), {λl:num. 0})"},
			// The k taps carry the label of g at the choice cut at m, the empty label past them.
			{Name: "taps", Text: "λy:(num → num → num). " +
				"    (∀r:num. r < k ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ " +
				"    (∀j:num. m + k ≤ j ⇒ y(j) = λl:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		m, q, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		onT, below Fact,
	) {
		ring := field.RingOn.Read(isField)
		letters := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«letters»")
		taps := a.TermAs[Fun[Fun2[Nat, Nat, Nat], Bool]]("«taps»")
		after := a.Have(
			"the taps come after T's legs",
			"m ≤ m + k",
			ByArith())
		finiteLetters := a.Have(
			"the legs past T's carry finitely many labels, the q letters or the empty label",
			"∀j:num. finite(COND(j < m + k, number_labels(q), {λl:num. 0}))",
			By(site_tensor.NumberLabelsCard.At(q), finite_set.FiniteSing))
		emptyPast := a.Have(
			"from m + k on they carry the empty label alone",
			"∀j:num. m + k ≤ j ⇒ COND(j < m + k, number_labels(q), {λl:num. 0}) = {λk:num. 0}",
			ByArith())
		carried := a.Have(
			"where the taps carry the label of g and T does not vanish at "+
				"the cut choice, each leg from m on carries one of its labels",
			Statement{
				Binders:    "∀y:(num → num → num).",
				Hypotheses: []string{"«taps»(y)", "T.coeff(label_cut(m, y)) ≠ K.zero"},
				Conclusion: "∀j:num. m ≤ j ⇒ y(j) ∈ COND(j < m + k, number_labels(q), {λl:num. 0})",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"the taps carry the label of g at the cut choice",
					"past them y carries the empty label",
					"T does not vanish at the cut choice")
				carries, pastTaps, nonzero := given[0], given[1], given[2]
				cut := b.TermAs[Fun2[Nat, Nat, Nat]]("label_cut(m, y)")
				letter := b.Have(
					"g at the cut choice is below q, so its label is one of the q letters",
					"number_label(g(label_cut(m, y))) ∈ number_labels(q)",
					By(nonzero, below.At(cut), site_tensor.NumberLabelsDef))
				j := b.FixAs[Nat]("j")
				fromM := b.Assume()
				b.Cases(b.TermAs[Bool]("j < m + k"))
				b.When(
					"on a tap y carries the label of g, one of the q letters",
					func(c *Argument, tap Fact) {
						reads := c.Have(
							"the tap j is m + (j - m), which carries the label of g",
							"y(j) = number_label(g(label_cut(m, y)))",
							ByArith(fromM, tap, carries.At(c.TermAs[Nat]("j - m"))))
						c.Show(
							"a letter of the leg",
							ByArith(tap, reads, letter))
					})
				b.Otherwise(
					"past the taps y carries the empty label, the leg's only label",
					func(c *Argument, past Fact) {
						empty := c.Have(
							"the empty label lies past the taps",
							"y(j) = λl:num. 0",
							ByArith(past, pastTaps.At(j)))
						c.Show(
							"which is the leg's label",
							BySets(past, empty))
					})
			}))
		extended := a.Simplified(
			site_tensor.ConditionedLegsOn.Read(ring).At(m, a.TermAs[Nat]("m + k"), T, letters, taps),
			Fwd(LabelCutDef))
		a.Show(
			"T extended past its legs by the taps is a tensor on the legs below m + k",
			Simp(Fwd(SiteTappedDef), Fwd(LabelCutDef)),
			By(extended, onT, after, finiteLetters, emptyPast, a.Simplified(carried, Fwd(LabelCutDef))))
	}),
})}

// TappedTensorNonzero — T with k taps of g is not zero where T is not: a choice where T does not
// vanish agrees below m with the choice that carries, on each tap, the label of g at its cut, and
// the empty label past the taps (site_tensor.ConditionedLegsNonzero).
var TappedTensorNonzero = tappedTensorNonzeroThm{family.Add(registry.ProofEntry{
	Name: "TappedTensorNonzero",
	Key:  "prop_cea4cca04e5a804c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀m q k:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
		},
		Conclusion: "site_nonzero(field_ring(K), site_tapped(field_ring(K), m, q, k, T, g))",
		Abbrev: Abbrev{
			// The k taps carry the label of g at the choice cut at m, the empty label past them.
			{Name: "taps", Text: "λy:(num → num → num). " +
				"    (∀r:num. r < k ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ " +
				"    (∀j:num. m + k ≤ j ⇒ y(j) = λl:num. 0)"},
			// x below m, the label of g at x cut at m on each of the k taps, the empty label past them.
			{Name: "tapChoice", Text: "λx:(num → num → num). λj:num. " +
				"    COND(j < m, x(j), COND(j < m + k, number_label(g(label_cut(m, x))), λl:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		m, q, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		onT, nonzeroT Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		labels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]](
			"λj:num. COND(j < m, T.labels(j), COND(j < m + k, number_labels(q), {λl:num. 0}))")
		taps := a.TermAs[Fun[Fun2[Nat, Nat, Nat], Bool]]("«taps»")
		extends := a.Have(
			"a choice where T does not vanish agrees below m with "+
				"one where the taps carry the label of g at its cut",
			Statement{
				Binders:    "∀x:(num → num → num).",
				Hypotheses: []string{"T.coeff(x) ≠ K.zero"},
				Conclusion: "∃y:(num → num → num). «taps»(y) ∧ (∀j:num. j < m ⇒ y(j) = x(j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("x")
				b.Assume()
				sameCut := b.Have(
					"x with its taps, cut at m, is x cut at m",
					"label_cut(m, «tapChoice»(x)) = label_cut(m, x)",
					Simp(Fwd(LabelCutDef)),
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"below m the choice is x",
							func(d *Argument, below Fact) {
								d.Show(
									"both cuts keep the label of x",
									By(below))
							})
						c.Otherwise(
							"from m on both cuts carry the empty label",
							func(d *Argument, past Fact) {
								d.Show(
									"the empty label",
									By(past))
							})
					}))
				b.Take(b.TermAs[Fun2[Nat, Nat, Nat]]("«tapChoice»(x)"))
				b.Show(
					"its taps carry the label of g at its cut, and below m it is x",
					ByArith(sameCut))
			}))
		extended := a.Simplified(
			GroupPremises(
				onT, nonzeroT, extends, site_tensor.ConditionedLegsNonzero.At(fieldRing, m, T, labels, taps)),
			Fwd(LabelCutDef))
		a.Show(
			"T extended past its legs by the taps is not zero",
			Simp(Fwd(SiteTappedDef), Fwd(LabelCutDef)),
			By(extended))
	}),
})}

// TappedTensorStep — the coefficients of T with k + 1 taps are those of T with k taps and one more
// tap at the index m + k carrying the label of g: cutting a choice at m + k and then at m cuts it at
// m, and k + 1 taps carry g exactly when the last one does, the empty label lies past it, and the
// first k do.
var TappedTensorStep = tappedTensorStepThm{family.Add(registry.ProofEntry{
	Name: "TappedTensorStep",
	Key:  "prop_e2bcc0fc62c2cb92",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m q k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀y:(num → num → num).",
		Conclusion: "site_tapped(field_ring(K), m, q, k + 1, T, g).coeff(y) = " +
			"COND(«lastTap», site_tapped(field_ring(K), m, q, k, T, g).coeff(label_cut(m + k, y)), K.zero)",
		Abbrev: Abbrev{
			// The k taps carry the label of g at the choice cut at m, the empty label past them.
			{Name: "taps", Text: "λk:num. λy:(num → num → num). " +
				"    (∀r:num. r < k ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ " +
				"    (∀j:num. m + k ≤ j ⇒ y(j) = λl:num. 0)"},
			// The tap at m + k carries the label of g at the choice cut at m + k and then at m, the
			// empty label lying past it.
			{Name: "lastTap", Text: "y(m + k) = number_label(g(label_cut(m, label_cut(m + k, y)))) ∧ " +
				"(∀j:num. m + k < j ⇒ y(j) = λl:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		splitChoice := ctx.Lemma(Statement{
			Binders:    "∀P Q R:bool. ∀x z:A.",
			Hypotheses: []string{"P ⇔ Q ∧ R"},
			Conclusion: "COND(P, x, z) = COND(Q, COND(R, x, z), z)",
		}, func(c *Argument, P, Q, R *Expr[Bool], x, z *Expr[A], both Fact) {
			c.Show(
				"P holds exactly where Q and R both do",
				By(Normalized, both))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			m, q, k *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			g *Arrow[Op[Nat], Nat],
			y *Arrow2[Nat, Nat, Nat],
		) {
			cutTwice := a.Have(
				"cutting y at m + k and then at m cuts it at m",
				"label_cut(m, label_cut(m + k, y)) = label_cut(m, y)",
				ByArith(LabelCutTwice.At(m, a.TermAs[Nat]("m + k"), y)))
			equivalent := a.Have(
				"k + 1 taps carry g exactly when the last one does, "+
					"the empty label lies past it, and the first k do",
				"«taps»(k + 1, y) ⇔ «lastTap» ∧ «taps»(k, label_cut(m + k, y))",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(cutTwice)), Simp(Fwd(LabelCutDef)))
					b.Iff()
					b.Forward(
						"the tap m + k is among the k + 1, and the first k are below m + k",
						func(c *Argument, carries Fact) {
							c.Show(
								"each conjunct is one of the k + 1 taps or a leg past them",
								ByArith(carries))
						})
					b.Backward(
						"a tap below k + 1 is one of the first k or the last",
						func(c *Argument, carries Fact) {
							parts := c.Conjuncts(
								carries,
								"the last tap carries g",
								"the empty label lies past it",
								"the first k taps carry g",
								"the cut choice carries the empty label from m + k on")
							last, pastLast, firstTaps := parts[0], parts[1], parts[2]
							c.Show(
								"the taps and the legs past them",
								SplitConj(
									Case(
										"each tap below k + 1",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											within := d.Assume()
											d.Cases(d.TermAs[Bool]("i < k"))
											d.When(
												"one of the first k",
												func(e *Argument, early Fact) {
													e.Show(
														"the cut choice keeps it",
														ByArith(early, firstTaps.At(i)))
												})
											d.Otherwise(
												"the last",
												func(e *Argument, lastTap Fact) {
													e.Show(
														"i is k",
														ByArith(within, lastTap, last))
												})
										})),
									Case(
										"each leg from m + k + 1 on",
										ByArith(pastLast))))
						})
				}))
			a.Do(Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteCoeffDef)))
			a.Show(
				"the condition of k + 1 taps splits into the last tap and the first k",
				By(
					equivalent,
					cutTwice,
					At(
						splitChoice,
						a.TermAs[Bool]("«taps»(k + 1, y)"),
						a.TermAs[Bool]("«lastTap»"),
						a.TermAs[Bool]("«taps»(k, label_cut(m + k, y))"),
						a.TermAs[A]("T.coeff(label_cut(m, y))"),
						a.TermAs[A]("K.zero"))))
		})
	}),
})}

// SiteTappedOnce — T with one tap of g has T's labels on the legs below m and the labels of the
// numbers below q on the tap m, and its coefficient at a choice is T's at the choice cut at m where
// the tap carries the label of g there and the empty label lies past it, zero elsewhere. One tap
// carries g exactly when the leg m does, the legs from m + 1 on carrying the empty label.
var SiteTappedOnce = siteTappedOnceThm{family.Add(registry.ProofEntry{
	Name: "SiteTappedOnce",
	Key:  "prop_24d211c4dcbae528",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀m q:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Conclusion: "(∀j:num. j < m ⇒ «once».labels(j) = T.labels(j)) ∧ " +
			"«once».labels(m) = number_labels(q) ∧ " +
			"(∀y:(num → num → num). " +
			"    «once».coeff(y) = " +
			"    COND(y(m) = number_label(g(label_cut(m, y))) ∧ (∀j:num. m < j ⇒ y(j) = λk:num. 0), " +
			"        T.coeff(label_cut(m, y)), " +
			"        R.zero))",
		Abbrev: Abbrev{
			// T with one tap of g, on the leg m.
			{Name: "once", Text: "site_tapped(R, m, q, 1, T, g)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
	) {
		a.Do(Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)))
		a.Show(
			"the labels below m and at m, and the coefficient, one tap carrying g where the leg m does",
			SplitConjAll(
				Case(
					"below m the labels are T's",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						below := b.Assume()
						b.Show(
							"j is below m",
							By(below))
					})),
				Case(
					"the tap m carries the labels of the numbers below q",
					ByArith()),
				Case(
					"the coefficient, one tap carrying g exactly where the leg m does",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[Nat, Nat, Nat]]("y")
						oneTap := b.Have(
							"one tap carries g with the empty label past it exactly "+
								"when the leg m carries g with the empty label past it",
							"((∀r:num. r < 1 ⇒ y(m + r) = number_label(g(label_cut(m, y)))) ∧ "+
								"    (∀j:num. m + 1 ≤ j ⇒ y(j) = λl:num. 0)) ⇔ "+
								"y(m) = number_label(g(label_cut(m, y))) ∧ (∀j:num. m < j ⇒ y(j) = λk:num. 0)",
							Derive(func(c *Argument) {
								c.Iff()
								c.Forward(
									"the one tap is the tap at m",
									func(d *Argument, tap Fact) {
										parts := d.Conjuncts(
											tap,
											"the one tap carries g",
											"the empty label lies past it")
										d.Show(
											"so the tap at m carries g",
											ByArith(parts[0].At(d.TermAs[Nat]("0")), parts[1]))
									})
								c.Backward(
									"the tap at m is the one tap",
									func(d *Argument, tap Fact) {
										parts := d.Conjuncts(
											tap,
											"the tap at m carries g",
											"the empty label lies past it")
										d.Show(
											"so the one tap carries g",
											ByArith(parts[1], parts[0]))
									})
							}))
						b.Show(
							"both are T's coefficient at the cut choice where the tap carries g, and zero elsewhere",
							By(oneTap))
					}))))
	}),
})}

// SiteTappedOnceExt — a tensor U on the legs below m + 1 with T's labels below m, the labels of the
// numbers below q at m, and at each choice T's coefficient at the choice cut at m where the leg m
// carries the label of g there and the empty label lies past it, zero elsewhere, is T with one tap
// of g: past m both carry the empty label alone, and below and at m they have the same labels and
// coefficients (SiteTappedOnce).
var SiteTappedOnceExt = siteTappedOnceExtThm{family.Add(registry.ProofEntry{
	Name: "SiteTappedOnceExt",
	Key:  "prop_5852a61129330652",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀m q:num. ∀T U:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m + 1}, U)",
			"∀j:num. j < m ⇒ U.labels(j) = T.labels(j)",
			"U.labels(m) = number_labels(q)",
			"∀y:(num → num → num). " +
				"    U.coeff(y) = " +
				"    COND(y(m) = number_label(g(label_cut(m, y))) ∧ (∀j:num. m < j ⇒ y(j) = λk:num. 0), " +
				"        T.coeff(label_cut(m, y)), " +
				"        R.zero)",
		},
		Conclusion: "U = site_tapped(R, m, q, 1, T, g)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m, q *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		onU, labelsBelow, labelsTap, coefficients Fact,
	) {
		tapLegs := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
		once := a.Conjuncts(
			At(SiteTappedOnce, R, m, q, T, g),
			"T with one tap has T's labels below m",
			"the q letters at the tap",
			"and T's coefficient at the cut where the tap carries g, zero elsewhere")
		labels := a.Have(
			"leg by leg U and T with one tap carry the same labels",
			"∀j:num. U.labels(j) = site_tapped(R, m, q, 1, T, g).labels(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"on T's legs both carry T's labels",
					func(c *Argument, before Fact) {
						c.Show(
							"the labels of T",
							By(before, labelsBelow.At(j), once[0].At(j)))
					})
				b.Otherwise(
					"from m on",
					func(c *Argument, after Fact) {
						c.Cases(Equal(j, m))
						c.When(
							"the tap carries the q letters",
							func(d *Argument, tap Fact) {
								d.Show(
									"the q letters",
									By(tap, labelsTap, once[1]))
							})
						c.Otherwise(
							"past the tap both carry the empty label alone",
							func(d *Argument, past Fact) {
								d.Show(
									"the empty label alone",
									Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteLabelsDef)),
									ByArith(after, past, onU, site_tensor.OnOutside.At(R, tapLegs, U, j)))
							})
					})
			}))
		a.Show(
			"so U is T with one tap of g, labels and coefficients alike",
			By(labels, coefficients, once[2], site_tensor.SiteTensorData.Ext))
	}),
})}

// SiteTappedStep — T with k + 1 taps of g is T with k taps and one more tap after them, of the value
// g reads off the choice cut at m: below m + k both carry the labels of T with k taps, the q letters
// at m + k and the empty label past it, and their coefficients agree (TappedTensorStep,
// SiteTappedOnce).
var SiteTappedStep = siteTappedStepThm{family.Add(registry.ProofEntry{
	Name: "SiteTappedStep",
	Key:  "prop_32356f0bf8b6e0d9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀m q k:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
		Conclusion: "«tapped»(k + 1) = " +
			"site_tapped(field_ring(K), m + k, q, 1, «tapped»(k), λy:(num → num → num). g(label_cut(m, y)))",
		Abbrev: Abbrev{
			// T with k taps of g, on the legs m to m + k - 1.
			{Name: "tapped", Text: "λk:num. site_tapped(field_ring(K), m, q, k, T, g)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		m, q, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		once := a.Conjuncts(
			At(
				SiteTappedOnce,
				fieldRing,
				a.TermAs[Nat]("m + k"),
				q,
				a.TermAs[SiteTensor[A, Nat]]("«tapped»(k)"),
				a.TermAs[Fun[Op[Nat], Nat]]("λy:(num → num → num). g(label_cut(m, y))")),
			"one tap of T with k taps keeps its labels below m + k",
			"carries the q letters at m + k",
			"and reads it at the cut at m + k where the new tap carries g, zero elsewhere")
		labels := a.Have(
			"leg by leg the labels agree: T's below m, the q "+
				"letters on the k + 1 taps, the empty label past them",
			"∀j:num. "+
				"    «tapped»(k + 1).labels(j) = "+
				"    site_tapped(field_ring(K), "+
				"        m + k, "+
				"        q, "+
				"        1, "+
				"        «tapped»(k), "+
				"        λy:(num → num → num). g(label_cut(m, y))).labels(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Do(Simp(Fwd(SiteTappedDef), Fwd(site_tensor.SiteLabelsDef)))
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both carry T's labels",
					func(c *Argument, before Fact) {
						c.Show(
							"j lies below m + k",
							ByArith(before))
					})
				b.Otherwise(
					"from m on",
					func(c *Argument, after Fact) {
						c.Cases(c.TermAs[Bool]("j < m + k"))
						c.When(
							"one of the first k taps carries the q letters in both",
							func(d *Argument, tap Fact) {
								d.Show(
									"a tap of T with k taps",
									ByArith(after, tap))
							})
						c.Otherwise(
							"the new tap carries the q letters and the legs past it the empty label alone",
							func(d *Argument, past Fact) {
								d.Show(
									"at m + k and past it",
									ByArith(after, past))
							})
					})
			}))
		coefficients := a.Have(
			"choice by choice the coefficients agree: T with k taps "+
				"read at the cut at m + k where the new tap carries g",
			"∀y:(num → num → num). "+
				"    «tapped»(k + 1).coeff(y) = "+
				"    site_tapped(field_ring(K), "+
				"        m + k, "+
				"        q, "+
				"        1, "+
				"        «tapped»(k), "+
				"        λy:(num → num → num). g(label_cut(m, y))).coeff(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Op[Nat]]("y")
				b.Show(
					"one more tap after the k carries g at the cut",
					By(once[2].At(y), At(TappedTensorStep, K, m, q, k, T, g, y)))
			}))
		a.Show(
			"so the two tensors are one, labels and coefficients alike",
			By(labels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}
