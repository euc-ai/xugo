// padded_tap_coefficient.go — T with one tap of g at the leg m, beside the diagonal of q letters on
// the pads, read at a choice of its labels: the padded tensor's coefficient at the choice whose
// letter at m is shifted by the letter of a pad.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedTapCoefficient — T with one tap of g at the leg m, beside the diagonal of q letters on the
// pads m + 1 + j at the points z(j) of Z, has at a choice y of its labels reading h at m and c at a
// pad l the padded tensor's coefficient at y with h + c modulo q at m. The joined coefficient is
// the tapped tensor's at the part of y on the legs up to m (tensor_family.SiteTappedOnce), T's at y
// cut at m where h is the tap g there, times the diagonal's at the rest, one where every pad reads
// one letter, which the pad l makes c. The padded coefficient asks for a pad letter d with g + d
// modulo q at m and d on every pad: d is then c, and h + c and g + c modulo q agree only where h is
// g, g being below q where T does not vanish.
var PaddedTapCoefficient = paddedTapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "PaddedTapCoefficient",
	Key:  "prop_6637f5044fd50b3c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m l q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀y:(num → num → num). " +
			"∀h c:num.",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"∀w:(num → num → num). T.coeff(w) ≠ K.zero ⇒ g(w) < q",
			"m < l",
			"l < m + 1 + m",
			"z(l - (m + 1)) ∈ Z",
			"∀i:num. y(i) ∈ «joined».labels(i)",
			"y(m) = number_label(h)",
			"y(l) = number_label(c)",
		},
		Conclusion: "«joined».coeff(y) = " +
			"«padded».coeff(λi:num. COND(i = m, number_label(«cycle»(h, c)), y(i)))",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The diagonal of q letters on the legs j whose point z(j) is in Z.
			{Name: "pads", Text: "site_diagonal(field_ring(K), {j:num | j < m ∧ z(j) ∈ Z}, number_labels(q))"},
			// T with one tap on the legs up to m, the diagonal on the pads m + 1 + j.
			{Name: "joined", Text: "site_juxtapose(field_ring(K), m + 1, «tapped»(1), «pads»)"},
			// y with h + c modulo q at m.
			{Name: "relabeled", Text: "λi:num. COND(i = m, number_label(«cycle»(h, c)), y(i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		m, l, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		y *Arrow2[Nat, Nat, Nat],
		h, c *Expr[Nat],
		onT, below, mBeforeL, lBelow, atPad, labelled, readsH, readsC Fact,
	) {
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		cut := a.TermAs[Op[Nat]]("«cut»(y)")
		lPad := a.TermAs[Nat]("l - (m + 1)")
		once := a.Conjuncts(
			At(tensor_family.SiteTappedOnce, fieldRing, m, q, T, g),
			"T with one tap has T's labels below m",
			"the q letters at the tap",
			"and T's coefficient at the cut where the tap carries g, zero elsewhere")
		lettersM, uCoeff := once[1], once[2]
		labelM := a.Have(
			"the pair carries the tap's labels at m, the q number labels",
			"«joined».labels(m) = number_labels(q)",
			ByArith(lettersM, tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		padLabels := a.Have(
			"and at a pad m + 1 + j, z(j) a point of Z, the diagonal's labels at j, the q number labels",
			"∀j:num. j < m ∧ z(j) ∈ Z ⇒ «joined».labels(m + 1 + j) = number_labels(q)",
			ByArith(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef, site_tensor.SiteDiagonalDef))
		otherLabels := a.Have(
			"at any other leg past m it carries the diagonal's "+
				"labels off its letter legs, the empty label alone",
			"∀j:num. m < j ∧ ¬(j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z) ⇒ «joined».labels(j) = {λk:num. 0}",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				past := b.Assume()
				notLetter := b.Have(
					"j - (m + 1) is no letter leg of the diagonal",
					"¬(j - (m + 1) < m ∧ z(j - (m + 1)) ∈ Z)",
					ByArith(past))
				b.Show(
					"so the diagonal carries the empty label there",
					Simp(
						Fwd(tensor_family.SiteJuxtaposeDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteDiagonalDef)),
					ByArith(Normalized, notLetter, past))
			}))
		padIndex := a.Have(
			"l is the pad m + 1 + (l - (m + 1)) of the point z(l - (m + 1)) of Z",
			"l - (m + 1) < m ∧ m + 1 + (l - (m + 1)) = l",
			ByArith(mBeforeL, lBelow))
		labelL := a.Have(
			"so the pair carries the q number labels at l",
			"«joined».labels(l) = number_labels(q)",
			By(Normalized, padLabels.At(lPad), atPad, padIndex))
		read := a.Have(
			"y reads number labels below q at m and at l",
			"y(m) ∈ number_labels(q) ∧ y(l) ∈ number_labels(q)",
			BySets(labelled.At(m), labelled.At(l), labelM, labelL))
		letters := a.Have(
			"so h and c are below q",
			"h < q ∧ c < q",
			BySets(read, readsH, readsC, site_tensor.NumberLabelInjective))
		offPads := a.Have(
			"past m, off the pads, y reads the empty label",
			"∀j:num. m < j ∧ ¬(j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z) ⇒ y(j) = λk:num. 0",
			BySets(labelled, otherLabels))
		padLetter := a.Have(
			"a letter that every pad reads is c, the letter of the pad l",
			"∀d:num. (∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(d)) ⇒ d = c",
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				pads := b.Assume()
				b.Show(
					"the pad l reads d and c",
					By(pads.At(lPad), readsC, atPad, padIndex, At(site_tensor.NumberLabelInjective, d, c)))
			}))
		product := a.Have(
			"the pair's coefficient at y is the tapped one's at the "+
				"part of y on its legs times the diagonal's at the rest",
			"«joined».coeff(y) = "+
				"«tapped»(1).coeff(λj:num. COND(j < m + 1, y(j), λk:num. 0)) * «pads».coeff(λj:num. y(m + 1 + j))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteCoeffDef))
		frontCut := a.Have(
			"cut at m, the part of y on the tapped legs is y cut at m",
			"label_cut(m, λj:num. COND(j < m + 1, y(j), λk:num. 0)) = «cut»(y)",
			Simp(Fwd(tensor_family.LabelCutDef)),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both read y",
					func(e *Argument, before Fact) {
						e.Show(
							"j is below m + 1 too",
							ByArith(before))
					})
				b.Otherwise(
					"from m on both read the empty label",
					func(e *Argument, past Fact) {
						e.Show(
							"as the cut does",
							By(past))
					})
			}))
		frontPast := a.Have(
			"past m the part of y on the tapped legs reads the empty label",
			"∀j:num. m < j ⇒ COND(j < m + 1, y(j), λk:num. 0) = λk:num. 0",
			ByArith())
		frontAtM := a.Have(
			"at m the part of y on the tapped legs reads y",
			"(λj:num. COND(j < m + 1, y(j), λk:num. 0))(m) = y(m)",
			ByArith())
		uFactor := a.Have(
			"the tapped coefficient there is T's at y cut at m where h is the tap g there, zero elsewhere",
			"«tapped»(1).coeff(λj:num. COND(j < m + 1, y(j), λk:num. 0)) = "+
				"COND(h = g(«cut»(y)), T.coeff(«cut»(y)), K.zero)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(uCoeff), Fwd(frontCut)))
				b.Cases(b.TermAs[Bool]("h = g(«cut»(y))"))
				b.When(
					"y reads the tap at m and the empty label past m: the tap's condition holds",
					func(e *Argument, tap Fact) {
						holds := e.Have(
							"the part of y on the tapped legs carries the label of the tap at m and the empty label past it",
							"(λj:num. COND(j < m + 1, y(j), λk:num. 0))(m) = number_label(g(«cut»(y))) ∧ "+
								"(∀j:num. m < j ⇒ (λj:num. COND(j < m + 1, y(j), λk:num. 0))(j) = λk:num. 0)",
							ByArith(tap, readsH, frontPast))
						e.Show(
							"the tapped coefficient is T's at y cut at m",
							By(tap, holds))
					})
				b.Otherwise(
					"y reads another letter at m: the tap's condition fails",
					func(e *Argument, other Fact) {
						offTap := e.Have(
							"y does not read the label of the tap at m",
							"y(m) ≠ number_label(g(«cut»(y)))",
							By(other, readsH, site_tensor.NumberLabelInjective))
						e.Show(
							"the tapped coefficient is zero",
							By(offTap, other, frontAtM))
					})
			}))
		restOff := a.Have(
			"off the pads the rest of y reads the empty label",
			"∀s:num. ¬(s < m ∧ z(s) ∈ Z) ⇒ y(m + 1 + s) = λk:num. 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				off := b.Assume()
				b.Show(
					"m + 1 + s is past m and no pad",
					ByArith(Normalized, off, offPads.At(b.TermAs[Nat]("m + 1 + s"))))
			}))
		padLeg := a.Have(
			"the pad l is the leg l - (m + 1) of the diagonal, where the rest of y reads a letter below q",
			"l - (m + 1) ∈ {j:num | j < m ∧ z(j) ∈ Z} ∧ y(m + 1 + (l - (m + 1))) ∈ number_labels(q)",
			BySets(padIndex, atPad, read))
		restOffLegs := a.Have(
			"and off the diagonal's legs the rest of y reads the empty label",
			"∀s:num. s ∉ {j:num | j < m ∧ z(j) ∈ Z} ⇒ y(m + 1 + s) = λk:num. 0",
			BySets(restOff))
		padsAtL := a.Have(
			"so the diagonal's coefficient at the rest of y is one where every pad reads what the pad l reads",
			"«pads».coeff(λj:num. y(m + 1 + j)) = "+
				"COND(∀j:num. j ∈ {j:num | j < m ∧ z(j) ∈ Z} ⇒ y(m + 1 + j) = y(m + 1 + (l - (m + 1))), "+
				"    K.one, "+
				"    K.zero)",
			By(
				padLeg,
				restOffLegs,
				At(
					site_tensor.DiagonalCoefficientAtChoice,
					fieldRing,
					a.TermAs[Set[Nat]]("{j:num | j < m ∧ z(j) ∈ Z}"),
					a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)"),
					a.TermAs[Op[Nat]]("λj:num. y(m + 1 + j)"),
					lPad)))
		atL := a.Have(
			"the pad l reads c",
			"y(m + 1 + (l - (m + 1))) = number_label(c)",
			By(Normalized, padIndex, readsC))
		padsFactor := a.Have(
			"that is, one where every pad reads c, and zero elsewhere",
			"«pads».coeff(λj:num. y(m + 1 + j)) = "+
				"COND(∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(c), K.one, K.zero)",
			padsAtL.Rw(),
			atL.Rw(),
			BySets())
		relabeledCut := a.Have(
			"cut at m, the relabeled choice is y cut at m",
			"«cut»(«relabeled») = «cut»(y)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both read y, j not being m",
					func(e *Argument, before Fact) {
						e.Show(
							"j is not m",
							ByArith(before))
					})
				b.Otherwise(
					"from m on both read the empty label",
					func(e *Argument, past Fact) {
						e.Show(
							"as the cut does",
							By(past))
					})
			}))
		forces := a.Have(
			"below q, a pad letter meeting the padded condition at the "+
				"relabeled choice is c, and then h is the tap and every pad reads c",
			Statement{
				Hypotheses: []string{"g(«cut»(y)) < q", "«padCondition»(«relabeled»)"},
				Conclusion: "h = g(«cut»(y)) ∧ (∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(c))",
			},
			Derive(func(b *Argument) {
				given := b.Conjuncts(
					b.Assume(),
					"the tap is below q",
					"some pad letter meets the condition",
					"and the relabeled choice reads the empty label past m off the pads")
				d, letter := b.UnpackAs[Nat](given[1], "d")
				parts := b.Conjuncts(
					letter,
					"d is below q",
					"the relabeled choice reads the tap plus d modulo q at m",
					"and d on every pad")
				padsD := b.Have(
					"every pad of y reads d",
					"∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(d)",
					ByArith(parts[2]))
				dIsC := b.Have(
					"so d is c",
					"d = c",
					By(padLetter.At(d), padsD))
				cycles := b.Have(
					"so h plus c and the tap plus c agree modulo q",
					"«cycle»(h, c) = «cycle»(g(«cut»(y)), c)",
					By(
						Normalized,
						parts[1],
						dIsC,
						relabeledCut,
						At(
							site_tensor.NumberLabelInjective,
							b.TermAs[Nat]("«cycle»(h, c)"),
							b.TermAs[Nat]("«cycle»(g(«cut»(y)), c)"))))
				b.Show(
					"h is the tap, h, c and the tap being below q, and every pad reads c",
					SplitConj(
						Case(
							"h is the tap",
							ByArith(given[0], letters, cycles)),
						Case(
							"every pad reads c",
							By(Normalized, padsD, dIsC))))
			}))
		paddedValue := a.Have(
			"the padded coefficient at the relabeled choice is T's at y cut "+
				"at m where h is the tap and every pad reads c, zero elsewhere",
			"«padded».coeff(«relabeled») = "+
				"COND(h = g(«cut»(y)) ∧ (∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(c)), "+
				"    T.coeff(«cut»(y)), "+
				"    K.zero)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(relabeledCut)))
				b.Cases(b.TermAs[Bool]("T.coeff(«cut»(y)) = K.zero"))
				b.When(
					"where T vanishes at y cut at m both sides vanish",
					func(e *Argument, vanishes Fact) {
						e.Show(
							"both are zero",
							Simp(Fwd(vanishes)),
							Basic())
					})
				b.Otherwise(
					"where T does not vanish there the tap is below q, and the two conditions agree",
					func(e *Argument, nonzero Fact) {
						tapBelow := e.Have(
							"the tap g at y cut at m is below q",
							"g(«cut»(y)) < q",
							By(nonzero, below.At(cut)))
						e.Cases(e.TermAs[Bool](
							"h = g(«cut»(y)) ∧ (∀j:num. j < m ∧ z(j) ∈ Z ⇒ y(m + 1 + j) = number_label(c))"))
						e.When(
							"h is the tap and every pad reads c: the pad letter c meets the padded condition",
							func(f *Argument, both Fact) {
								holds := f.Have(
									"the padded condition holds at the relabeled choice, with the pad letter c",
									"«padCondition»(«relabeled»)",
									SplitConj(
										Case(
											"the pad letter c, with the tap plus c at m and c on every pad",
											Derive(func(r *Argument) {
												r.Take(c)
												r.Show(
													"c is below q and h is the tap",
													ByArith(Normalized, letters, both, relabeledCut))
											})),
										Case(
											"the empty label on the other legs past m",
											ByArith(offPads))))
								heldAtCut := f.Simplified(holds, Fwd(relabeledCut))
								f.Show(
									"both are T's coefficient at y cut at m",
									By(heldAtCut, both))
							})
						e.Otherwise(
							"otherwise no pad letter meets the padded condition, and both sides vanish",
							func(f *Argument, notBoth Fact) {
								fails := f.Have(
									"the padded condition fails at the relabeled choice",
									"¬«padCondition»(«relabeled»)",
									By(notBoth, tapBelow, forces))
								failsAtCut := f.Simplified(fails, Fwd(relabeledCut))
								f.Show(
									"both are zero",
									Simp(Fwd(failsAtCut), Fwd(notBoth)),
									Refl())
							})
					})
			}))
		identities := a.Have(
			"T's coefficient at y cut at m is an element of K, "+
				"kept by one and sent to zero by zero, as zero is",
			"T.coeff(«cut»(y)) * K.one = T.coeff(«cut»(y)) ∧ "+
				"T.coeff(«cut»(y)) * K.zero = K.zero ∧ "+
				"K.zero * K.one = K.zero ∧ "+
				"K.zero * K.zero = K.zero",
			ByArith(isField, onT, site_tensor.OnCoeffIn.Read(ring).At(legs, T, cut)))
		a.Do(Simp(Fwd(product), Fwd(uFactor), Fwd(padsFactor), Fwd(paddedValue)))
		a.Cases(a.TermAs[Bool]("h = g(«cut»(y))"))
		a.When(
			"h is the tap: both sides are T's coefficient where every pad reads c, zero elsewhere",
			func(b *Argument, tap Fact) {
				b.Show(
					"T's coefficient times one or zero",
					By(tap, identities))
			})
		a.Otherwise(
			"h is not the tap: both sides are zero",
			func(b *Argument, other Fact) {
				b.Show(
					"zero times one or zero",
					By(other, identities))
			})
	}),
})}
