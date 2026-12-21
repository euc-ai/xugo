// powered_comparison.go — the powered comparison: lifted to the algebraic closure of the
// coefficients, the selected curve orders the padded copied power below the padded original power
// at every spectral point.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_scalar_extension"
)

// liftedDiagonalProduct lifts the coefficients of a product with the diagonal on S over any label
// set L along a ring homomorphism: the lifted product is the product of the lift with the diagonal
// over the target ring.
func liftedDiagonalProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:ring_ops(C). " +
			"∀J S:set(B). " +
			"∀X:site_tensor(A, B). " +
			"∀L:set(num → num). " +
			"∀i:(A → C).",
		Hypotheses: []string{
			"ring_homomorphism(R, Q, i)",
			"site_tensor_on(R, J, X)",
			"site_tensor_on(R, J, site_diagonal(R, S, L))",
		},
		Conclusion: "«coefficientLift»(i, site_product(R, X, site_diagonal(R, S, L))) = " +
			"site_product(Q, «coefficientLift»(i, X), site_diagonal(Q, S, L))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[RingOps[C]],
		J, S *Expr[Set[B]],
		X *Expr[SiteTensor[A, B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		i *Arrow[A, C],
		homomorphism, originalFormat, diagonalFormat Fact,
	) {
		diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, L)")
		a.Show(
			"extension commutes with products and preserves the diagonal's zeros and ones",
			By(
				homomorphism,
				originalFormat,
				diagonalFormat,
				site_tensor.ScalarLiftProductSum.At(R, Q, J, i, X, diagonal),
				site_tensor.ScalarLiftUnitDiagonal.At(R, Q, S, i, L)))
	})
}

// revealSelectedCurve constructs the curve in the extension field from the powered label tensors.
func revealSelectedCurve(ctx *Script, arithmetic *GoalStackNode) *GoalStackNode {
	copiedTransport := copiedTensorTransport(ctx)
	diagonalProduct := liftedDiagonalProduct(ctx)
	numeric := revealNumericCurve(ctx, arithmetic)
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J S T:set(num → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀n:num. " +
			"∀F:algebraically_closed_field_on(C). " +
			"∀i:(A → C).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(J) ∧ " +
				"S ≠ ∅ ∧ " +
				"S ⊆ T ∧ " +
				"T ⊆ J ∧ " +
				"finite(E) ∧ " +
				"decodes_signal(E, V, z, S) ∧ " +
				"1 ≤ n ∧ " +
				"1 < card(image(z, E)) ∧ " +
				"site_tensor_on(R, J, label_tensor(R, E, V)) ∧ " +
				"site_tensor_on(R, J, «copiedTensor»)",
			"ring_homomorphism(R, field_ring(F), i)",
		},
		Conclusion: "∃P:(((num → real) → num → num) → num → C). " +
			"    (∀w:((num → real) → num → num). " +
			"        polynomial_over(F.carrier, P(w)) ∧ " +
			"        polynomial_eval(P(w), F.zero) = «coefficientLift»(i, «paddedCopiedPower»).coeff(w)) ∧ " +
			"    (∀t:C. " +
			"        t ∈ F.carrier ∧ t ≠ F.zero ⇒ " +
			"        site_restriction(field_ring(F), " +
			"            J, " +
			"            site_tensor_of(«coefficientLift»(i, «paddedCopiedPower»).labels, " +
			"                λw:((num → real) → num → num). polynomial_eval(P(w), t)), " +
			"            «coefficientLift»(i, «paddedOriginalPower»)))",
		Abbrev: Abbrev{
			{Name: "originalPower", Text: "site_power(R, label_tensor(R, E, V), n)"},
			{Name: "copiedPower", Text: "site_power(R, «copiedTensor», n)"},
			{Name: "borrowedLabels", Text: "number_labels(«poweredAlphabetSize» * (2 * card(T) + 1))"},
			{Name: "returnedLabels", Text: "number_labels(«poweredAlphabetSize»)"},
			// The one-site diagonal on {x} carries the signal alphabet: the labels of its n-th
			// power at x enumerate the dⁿ tuples of signal values that PoweredCopyTransport reads
			// the old and appended signals into.
			{Name: "alphabetDiagonal", Text: "site_diagonal(R, {x}, number_labels(card(image(z, E))))"},
			{Name: "poweredAlphabet", Text: "site_power(R, «alphabetDiagonal», n).labels(x)"},
			{Name: "projection", Text: "λy:((num → real) → num → num). λs:(num → real). p(s, y(s))"},
			{Name: "oldNumber", Text: "λs:(num → real). λl:(num → num). c(h(s, l))"},
			{Name: "copiedNumber", Text: "λs:(num → real). λl:(num → num). c(g(s, l))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, S, T *Expr[Set[Fun[Nat, Real]]],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		n *Expr[Nat],
		F algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
		i *Arrow[A, C],
		commutative, setup, extension Fact,
	) {
		setupParts := a.Conjuncts(
			setup,
			"J is finite",
			"S is nonempty",
			"the old sites are copied sites",
			"the copied sites lie in J",
			"E is finite",
			"the signal is decoded on S",
			"the power n is at least one",
			"the signal takes at least two values",
			"the original label tensor is on J",
			"the copied label tensor is on J")
		finiteSites, oldNonempty, oldCopied, copiesIn :=
			setupParts[0], setupParts[1], setupParts[2], setupParts[3]
		finiteRows, decoded, positivePower, nontrivialSignal :=
			setupParts[4], setupParts[5], setupParts[6], setupParts[7]
		originalFormat, copiedFormat := setupParts[8], setupParts[9]
		x, pivot := a.ObtainAs[Fun[Nat, Real]](
			"choose a site where the signal can already be read",
			"∃x:(num → real). x ∈ S",
			BySets(oldNonempty))
		X := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, V)")
		Y := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«copiedTensor»")
		Q := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«alphabetDiagonal»")
		Xn := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«originalPower»")
		Yn := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«copiedPower»")
		q := a.TermAs[Nat]("«poweredAlphabetSize»")
		d := a.TermAs[Nat]("card(image(z, E))")
		pivotInSingleton := a.Have(
			"the singleton contains its pivot",
			"x ∈ {x}",
			BySets())
		pivotAlphabet := a.Have(
			"the alphabet diagonal carries the signal alphabet at the pivot",
			"«alphabetDiagonal».labels(x) = number_labels(card(image(z, E)))",
			Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
			By(pivotInSingleton))
		unpoweredTransport := a.Have(
			"the copied label tensor carries the projection, decoding, and appended signal readings",
			"∃p h g:((num → real) → (num → num) → num → num). "+
				"    (∀s:(num → real). ∀l:(num → num). "+
				"        l ∈ «copiedTensor».labels(s) ⇒ "+
				"        p(s, l) ∈ label_tensor(R, E, V).labels(s) ∧ "+
				"        (s ∈ S ⇒ h(s, l) ∈ «alphabetDiagonal».labels(x)) ∧ "+
				"        (s ∈ T ⇒ g(s, l) ∈ «alphabetDiagonal».labels(x))) ∧ "+
				"    (∀s:(num → real). s ∉ J ⇒ p(s, λk:num. 0) = λk:num. 0) ∧ "+
				"    (∀y:((num → real) → num → num). "+
				"        y ∈ «words»(«copiedTensor») ⇒ "+
				"        (label_tensor(R, E, V).coeff(λs:(num → real). p(s, y(s))) ≠ R.zero ⇒ "+
				"            ∀s:(num → real). s ∈ S ⇒ h(s, y(s)) = h(x, y(x))) ∧ "+
				"        «copiedTensor».coeff(y) = "+
				"        COND(∀s:(num → real). s ∈ T ⇒ g(s, y(s)) = h(x, y(x)), "+
				"            label_tensor(R, E, V).coeff(λs:(num → real). p(s, y(s))), "+
				"            R.zero))",
			Simp(Fwd(pivotAlphabet)),
			By(
				commutative,
				finiteRows,
				pivot,
				copiesIn,
				decoded,
				copiedFormat,
				At(copiedTransport, R, J, S, T, x, E, V, z)))
		p, _, _, powered := a.Unpack3As[
			Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat],
			Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat],
			Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]](
			GroupPremises(commutative, originalFormat, copiedFormat,
				unpoweredTransport, PoweredCopyTransport.At(R, J, S, T, x, X, Y, Q, n)), "p", "h", "g")
		poweredParts := a.Conjuncts(
			powered,
			"powered local readings",
			"the projection preserves padding",
			"powered coefficients")
		localReads, coefficientRead := poweredParts[0], poweredParts[2]
		poweredAlphabet := a.Have(
			"the powered pivot alphabet has d to the n labels",
			"finite(«poweredAlphabet») ∧ card(«poweredAlphabet») = «poweredAlphabetSize»",
			By(
				pivotAlphabet,
				site_tensor.NumberLabelsCard.At(d),
				tensor_restriction.SitePowerDef.At(R, Q, n),
				site_tensor.PowerLabelsCard.At(R, Q, n, x)))
		alphabet := a.TermAs[Set[Fun[Nat, Nat]]]("«poweredAlphabet»")
		c, numbered := a.UnpackAs[Fun[Fun[Nat, Nat], Nat]](
			a.Simplified(
				GroupPremises(poweredAlphabet, num_segment.FiniteNumberingFrom.At(alphabet, a.TermAs[Nat]("0"))),
				Fwd(nat_arith.AddLeftZeroClause)),
			"c")
		powersOn := a.Have(
			"the two powered tensors retain their formats",
			"site_tensor_on(R, J, «originalPower») ∧ site_tensor_on(R, J, «copiedPower»)",
			By(
				commutative,
				finiteSites,
				originalFormat,
				copiedFormat,
				tensor_restriction.SitePowerDef.At(R, X, n),
				tensor_restriction.SitePowerDef.At(R, Y, n),
				site_tensor.PowerOn.At(R, J, X, n),
				site_tensor.PowerOn.At(R, J, Y, n)))
		fieldOps := a.TermAs[field.FieldOps[C]]("F")
		fieldRing := a.TermAs[RingOps[C]]("field_ring(F)")
		liftX := a.TermAs[SiteTensor[C, Fun[Nat, Real]]]("«coefficientLift»(i, «originalPower»)")
		liftY := a.TermAs[SiteTensor[C, Fun[Nat, Real]]]("«coefficientLift»(i, «copiedPower»)")
		liftedFormats := a.Have(
			"lifting the coefficients leaves each tensor on the common sites J",
			"site_tensor_on(field_ring(F), J, «coefficientLift»(i, «originalPower»)) ∧ "+
				"site_tensor_on(field_ring(F), J, «coefficientLift»(i, «copiedPower»))",
			By(
				powersOn,
				extension,
				site_tensor.ScalarLiftOn.At(R, fieldRing, J, i, Xn),
				site_tensor.ScalarLiftOn.At(R, fieldRing, J, i, Yn)))
		zeroImage := a.Have(
			"the embedding sends zero to the zero of the extension",
			"i(R.zero) = F.zero",
			By(extension, ring_homomorphism.MapZero.At(R, fieldRing, i)))
		liftedReads := a.Have(
			"numbering bounds the old and appended signal readings on the lifted format",
			Statement{
				Binders: "∀s:(num → real). ∀l:(num → num).",
				Hypotheses: []string{
					"l ∈ «coefficientLift»(i, «copiedPower»).labels(s)",
				},
				Conclusion: "(s ∈ S ⇒ «oldNumber»(s, l) < «poweredAlphabetSize») ∧ " +
					"(s ∈ T ⇒ «copiedNumber»(s, l) < «poweredAlphabetSize»)",
			},
			Simp(Fwd(site_tensor.SiteLabelsDef)),
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				l := b.FixAs[Fun[Nat, Nat]]("l")
				valid := b.Assume()
				b.Show(
					"apply the enumeration bounds at the appropriate sites",
					By(valid, localReads.At(s, l), numbered, poweredAlphabet))
			}))
		liftedData := a.Have(
			"the lifted copied word is supported according to its numbered signal readings",
			Statement{
				Binders:    "∀y:((num → real) → num → num).",
				Hypotheses: []string{"y ∈ «words»(«coefficientLift»(i, «copiedPower»))"},
				Conclusion: "«projection»(y) ∈ «words»(«coefficientLift»(i, «originalPower»)) ∧ " +
					"(«coefficientLift»(i, «originalPower»).coeff(«projection»(y)) ≠ F.zero ⇒ " +
					"    ∀s:(num → real). s ∈ S ⇒ «oldNumber»(s, y(s)) = «oldNumber»(x, y(x))) ∧ " +
					"«coefficientLift»(i, «copiedPower»).coeff(y) = " +
					"COND(∀s:(num → real). s ∈ T ⇒ «copiedNumber»(s, y(s)) = «oldNumber»(x, y(x)), " +
					"    «coefficientLift»(i, «originalPower»).coeff(«projection»(y)), " +
					"    F.zero)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				liftedWord := b.Assume()
				originalWord := b.Have(
					"the copied labels are unchanged by coefficient lift",
					"y ∈ «words»(«copiedPower»)",
					By(liftedWord, site_tensor.SiteLabelsDef))
				choices := b.Have(
					"the copied word has valid labels at every site",
					"∀s:(num → real). y(s) ∈ «copiedPower».labels(s)",
					By(powersOn, originalWord, site_tensor.WordsOfFormat.At(R, J, Yn)))
				projected := b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("«projection»(y)")
				projectedLabels := b.Have(
					"the projection chooses an original label at every site",
					"∀s:(num → real). p(s, y(s)) ∈ «originalPower».labels(s)",
					Derive(func(c *Argument) {
						s := c.FixAs[Fun[Nat, Real]]("s")
						local := c.TermAs[Fun[Nat, Nat]]("y(s)")
						c.Show(
							"the powered projection preserves the local format",
							By(choices.At(s), localReads.At(s, local)))
					}))
				projectedWord := b.Have(
					"the projected labels give an indexed word on J",
					"«projection»(y) ∈ «words»(«originalPower»)",
					By(powersOn, projectedLabels, tensor_restriction.LabelledWordOnSites.At(R, J, Xn, projected)))
				zeroOrCommon := b.Have(
					"a nonzero projected coefficient forces a common numbered old signal",
					"i(«originalPower».coeff(«projection»(y))) ≠ F.zero ⇒ "+
						"∀s:(num → real). s ∈ S ⇒ «oldNumber»(s, y(s)) = «oldNumber»(x, y(x))",
					By(originalWord, coefficientRead.At(y), zeroImage))
				agreement := b.Have(
					"injective numbering preserves and reflects agreement with the pivot signal",
					"(∀s:(num → real). s ∈ T ⇒ «copiedNumber»(s, y(s)) = «oldNumber»(x, y(x))) ⇔ "+
						"(∀s:(num → real). s ∈ T ⇒ g(s, y(s)) = h(x, y(x)))",
					Derive(func(d *Argument) {
						d.Iff()
						d.Forward(
							"recover equality of powered signal labels",
							func(e *Argument, equalNumbers Fact) {
								s := e.FixAs[Fun[Nat, Real]]("s")
								copiedSite := e.Assume()
								pivotLabel := e.TermAs[Fun[Nat, Nat]]("y(x)")
								siteLabel := e.TermAs[Fun[Nat, Nat]]("y(s)")
								e.Show(
									"both readings lie in the numbered alphabet",
									By(
										equalNumbers.At(s),
										choices,
										copiedSite,
										pivot,
										localReads.At(x, pivotLabel),
										localReads.At(s, siteLabel),
										numbered,
										functions.InjectiveOnDef.At(alphabet, c)))
							})
						d.Backward(
							"equal powered labels have equal numbers",
							func(e *Argument, equalLabels Fact) {
								s := e.FixAs[Fun[Nat, Real]]("s")
								copiedSite := e.Assume()
								e.Show(
									"apply the numbering to the two labels",
									By(Normalized, copiedSite, equalLabels.At(s)))
							})
					}))
				b.Show(
					"lift the projected coefficient and its support mask",
					SplitConjAll(
						Case(
							"the original powered word is unchanged by coefficient lift",
							By(projectedWord, site_tensor.SiteLabelsDef)),
						Case(
							"read a common numbered old signal from a nonzero coefficient",
							By(zeroOrCommon, site_tensor.SiteCoeffDef)),
						Case(
							"map the copied coefficient case by case",
							Simp(Fwd(site_tensor.SiteCoeffDef)),
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool]("∀s:(num → real). s ∈ T ⇒ g(s, y(s)) = h(x, y(x))"))
								d.When(
									"agreement retains the coefficient",
									func(e *Argument, same Fact) {
										e.Show(
											"lift the retained coefficient",
											By(agreement, originalWord, same, coefficientRead.At(y)))
									})
								d.Otherwise(
									"disagreement makes the coefficient zero",
									func(e *Argument, different Fact) {
										e.Show(
											"lift the zero coefficient",
											By(zeroImage, agreement, originalWord, different, coefficientRead.At(y)))
									})
							}))))
			}))
		enoughDigits := a.Have(
			"a positive power of a nontrivial alphabet has at least two labels",
			"2 ≤ «poweredAlphabetSize»",
			ByArith(nontrivialSignal, positivePower, nat_order.LessEqSelfPow.At(d, n)))
		borrowedLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«borrowedLabels»")
		returnedLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«returnedLabels»")
		borrowedRank := a.TermAs[Nat]("«poweredAlphabetSize» * (2 * card(T) + 1)")
		oldIn := a.Have(
			"all old sites lie in J",
			"S ⊆ J",
			BySets(oldCopied, copiesIn))
		diagonalsOn := a.Have(
			"both numbered diagonals are tensors on J",
			"site_tensor_on(R, J, site_diagonal(R, S, «returnedLabels»)) ∧ "+
				"site_tensor_on(R, J, site_diagonal(R, T, «borrowedLabels»))",
			By(
				finiteSites,
				copiesIn,
				oldIn,
				commutative,
				site_tensor.NumberLabelsCard.At(q),
				site_tensor.NumberLabelsCard.At(borrowedRank),
				site_tensor.DiagonalOn.At(R, J, S, returnedLabels),
				site_tensor.DiagonalOn.At(R, J, T, borrowedLabels)))
		liftProducts := a.Have(
			"the lifted padded powers are the products with the extension-field diagonals",
			"«coefficientLift»(i, «paddedOriginalPower») = "+
				"site_product(field_ring(F), "+
				"    «coefficientLift»(i, «originalPower»), "+
				"    site_diagonal(field_ring(F), T, «borrowedLabels»)) ∧ "+
				"«coefficientLift»(i, «paddedCopiedPower») = "+
				"site_product(field_ring(F), "+
				"    «coefficientLift»(i, «copiedPower»), "+
				"    site_diagonal(field_ring(F), S, «returnedLabels»))",
			By(
				extension,
				powersOn,
				diagonalsOn,
				At(diagonalProduct, R, fieldRing, J, S, Yn, returnedLabels, i),
				At(diagonalProduct, R, fieldRing, J, T, Xn, borrowedLabels, i)))
		liftEqualities := a.Conjuncts(
			liftProducts,
			"the lifted source product",
			"the lifted target product")
		oldNumber := a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Nat]]("«oldNumber»")
		copiedNumber := a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Nat]]("«copiedNumber»")
		numericCurve := ctx.AtTypeVars(numeric, TypeBinder.BindA[C](), TypeBinder.BindB[Fun[Nat, Real]]())
		a.Show(
			"apply the numeric curve to the powered label readings and identify both padded tensors",
			Simp(Fwd(liftEqualities[0]), Fwd(liftEqualities[1])),
			By(
				F,
				finiteSites,
				pivot,
				oldCopied,
				copiesIn,
				enoughDigits,
				liftedFormats,
				liftedReads,
				liftedData,
				At(numericCurve, fieldOps, J, S, T, x, liftX, liftY, q, p, oldNumber, copiedNumber)))
	})
}

// revealPoweredComparison transfers the extended-field polynomial order back to the original spectrum.
func revealPoweredComparison(ctx *Script, selectedCurve *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J S T:set(num → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀f:(site_tensor(A, num → real) → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J) ∧ " +
				"S ≠ ∅ ∧ " +
				"S ⊆ T ∧ " +
				"T ⊆ J ∧ " +
				"finite(E) ∧ " +
				"decodes_signal(E, V, z, S) ∧ " +
				"1 ≤ n ∧ " +
				"1 < card(image(z, E)) ∧ " +
				"site_tensor_on(R, J, label_tensor(R, E, V)) ∧ " +
				"site_tensor_on(R, J, «copiedTensor»)",
			"∃x y:(num → real). x ∈ J ∧ y ∈ J ∧ x ≠ y",
			"site_tensor_on(R, J, «paddedCopiedPower») ∧ site_tensor_on(R, J, «paddedOriginalPower»)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "f(«paddedCopiedPower») ≤ f(«paddedOriginalPower»)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, S, T *Expr[Set[Fun[Nat, Real]]],
		E *Expr[Set[Nat]],
		V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
		z *Arrow[Nat, B],
		f *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		n *Expr[Nat],
		baseField, setup, distinctSites, paddedFormats, spectrum Fact,
	) {
		K, fieldData := a.UnpackAs[field.FieldOps[A]](baseField, "K")
		fieldParts := a.Conjuncts(
			fieldData,
			"K is a field",
			"R is its ring")
		fieldLaw, baseRing := fieldParts[0], fieldParts[1]
		commutative := a.Have(
			"the base field operations form a commutative ring",
			"comm_ring_on(R)",
			By(Normalized, baseRing, field.RingOn.Read(fieldLaw)))
		target := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paddedCopiedPower»")
		source := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paddedOriginalPower»")
		// The closure embedding carries a coefficient a to the point {(0, λn. a)} of
		// algebraic_closure.ClosurePoint[A], the type the closure's carrier lies in.
		ι := a.TermAs[Fun[A, algebraic_closure.ClosurePoint[A]]]("«closureEmbedding»")
		F, extension := a.ObtainAs[field.FieldOps[algebraic_closure.ClosurePoint[A]]](
			"embed the base field in its algebraic closure",
			"∃F:field_ops(set(prod(num, num → A))). "+
				"    algebraically_closed_field_on(F) ∧ ring_homomorphism(R, field_ring(F), «closureEmbedding»)",
			By(Normalized, fieldLaw, baseRing, algebraic_closure.ClosedFieldEmbedding.At(K)))
		extensionRing := a.TermAs[RingOps[algebraic_closure.ClosurePoint[A]]]("field_ring(F)")
		injective := a.Have(
			"the closure embedding is injective on the coefficient carrier",
			"injective_on(R.carrier, «closureEmbedding»)",
			By(algebraic_closure.ClosureEmbeddingInjective.At(a.TermAs[Set[A]]("R.carrier"))))
		noSingleton := a.Have(
			"the two distinct sites prevent containment in a singleton",
			"¬(∃x:(num → real). J ⊆ {x})",
			BySets(distinctSites))
		notSmall := a.Have(
			"the finite site set cannot have cardinality at most one",
			"¬(card(J) ≤ 1)",
			By(Normalized, setup, noSingleton, cardinality.AtMostOneIffInSingleton.At(J)))
		enoughSites := a.Have(
			"J contains at least two sites",
			"2 ≤ card(J)",
			ByArith(notSmall))
		nonemptyCommonSites := a.Have(
			"one of the two sites witnesses that J is nonempty",
			"J ≠ ∅",
			BySets(distinctSites))
		curveField := a.Have(
			"the algebraically closed extension field has infinite carrier",
			"field_on(F) ∧ infinite(F.carrier)",
			By(
				extension,
				algebraic_closure.FieldOn.At(F),
				algebraic_closure.AlgebraicallyClosedFieldOnIff.At(F),
				finite_field.ClosedFieldInfinite.At(F)))
		g, extendedSpectrum := a.ObtainAs[Fun[SiteTensor[algebraic_closure.ClosurePoint[A], Fun[Nat, Real]], Real]](
			"extend the spectral point to the closure",
			"∃g:(site_tensor(set(prod(num, num → A)), num → real) → real). "+
				"    asymptotic_spectrum(field_ring(F), J, g) ∧ "+
				"    (∀P:site_tensor(A, num → real). "+
				"        site_tensor_on(R, J, P) ⇒ g(«coefficientLift»(«closureEmbedding», P)) = f(P))",
			By(
				baseField,
				setup,
				enoughSites,
				extension,
				injective,
				spectrum,
				tensor_scalar_extension.ScalarExtension.At(R, J, F, ι, f)))
		liftTarget := a.TermAs[SiteTensor[algebraic_closure.ClosurePoint[A], Fun[Nat, Real]]](
			"«coefficientLift»(«closureEmbedding», «paddedCopiedPower»)")
		liftSource := a.TermAs[SiteTensor[algebraic_closure.ClosurePoint[A], Fun[Nat, Real]]](
			"«coefficientLift»(«closureEmbedding», «paddedOriginalPower»)")
		formats := a.Have(
			"coefficientwise scalar extension preserves both formats",
			"site_tensor_on(field_ring(F), J, «coefficientLift»(«closureEmbedding», «paddedCopiedPower»)) ∧ "+
				"site_tensor_on(field_ring(F), J, «coefficientLift»(«closureEmbedding», «paddedOriginalPower»))",
			By(
				extension,
				paddedFormats,
				site_tensor.ScalarLiftOn.At(R, extensionRing, J, ι, target),
				site_tensor.ScalarLiftOn.At(R, extensionRing, J, ι, source)))
		P, curve := a.ObtainAs[Fun2[Fun2[Fun[Nat, Real], Nat, Nat], Nat, algebraic_closure.ClosurePoint[A]]](
			"choose the polynomial family built from the borrowed diagonal",
			"∃P:(((num → real) → num → num) → num → set(prod(num, num → A))). "+
				"    (∀w:((num → real) → num → num). "+
				"        polynomial_over(F.carrier, P(w)) ∧ "+
				"        polynomial_eval(P(w), F.zero) = "+
				"        «coefficientLift»(«closureEmbedding», «paddedCopiedPower»).coeff(w)) ∧ "+
				"    (∀t:set(prod(num, num → A)). "+
				"        t ∈ F.carrier ∧ t ≠ F.zero ⇒ "+
				"        site_restriction(field_ring(F), "+
				"            J, "+
				"            site_tensor_of(«coefficientLift»(«closureEmbedding», «paddedCopiedPower»).labels, "+
				"                λw:((num → real) → num → num). polynomial_eval(P(w), t)), "+
				"            «coefficientLift»(«closureEmbedding», «paddedOriginalPower»)))",
			By(commutative, setup, extension, At(selectedCurve, R, J, S, T, E, V, z, n, F, ι)))
		comparison := a.Have(
			"the polynomial family bounds the target by the source in the extended spectrum",
			"g(«coefficientLift»(«closureEmbedding», «paddedCopiedPower»)) ≤ "+
				"g(«coefficientLift»(«closureEmbedding», «paddedOriginalPower»))",
			By(
				curveField,
				nonemptyCommonSites,
				formats,
				extendedSpectrum,
				curve,
				tensor_scalar_extension.PolynomialCurve.At(F, J, g, liftTarget, liftSource, P)))
		a.Show(
			"the extended point agrees with the original one on the two lifted tensors",
			By(paddedFormats, extendedSpectrum, comparison))
	})
}
