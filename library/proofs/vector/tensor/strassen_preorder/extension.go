// extension.go — the extension of a Strassen preorder by a reversed
// comparison: for p and q in the carrier, x is below y in the extension when
// x + p·t ≤ y + q·t for some t in the carrier.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtensionContainsOrder — the extension by a reversed comparison contains
// the order: a comparison x ≤ y extends with the translate t = 0.
var ExtensionContainsOrder = extensionContainsOrderThm{family.Add(registry.ProofEntry{
	Name: "ExtensionContainsOrder",
	Key:  "prop_c3a866c459a110e",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀p q x y:A.",
		Hypotheses: []string{
			"p ∈ S.carrier",
			"q ∈ S.carrier",
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"x ≤ y",
		},
		Conclusion: "«extended»(x, y)",
		Abbrev: Abbrev{
			{Name: "extended", Text: "λv w:A. ∃t:A. t ∈ S.carrier ∧ v + p * t ≤ w + q * t"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		p, q, x, y *Expr[A],
		pIn, qIn, xIn, yIn, compared Fact,
	) {
		zero := arg.TermAs[A]("S.zero")
		laws := readStrassenOrder(arg, order)
		translatesVanish := arg.Have(
			"p·0 and q·0 are zero",
			"p * S.zero = S.zero ∧ q * S.zero = S.zero",
			By(pIn, qIn, laws.elements.At(p), laws.elements.At(q)))
		addingZero := arg.Have(
			"adding zero leaves x and y",
			"x + S.zero = x ∧ y + S.zero = y",
			By(
				xIn,
				yIn,
				At(comm_monoid.RightIdentityOn.Read(laws.addition), x),
				At(comm_monoid.RightIdentityOn.Read(laws.addition), y)))
		arg.Take(zero)
		arg.Show(
			"the translate zero carries x ≤ y over",
			SplitConj(
				Case(
					"zero lies in the carrier",
					By(comm_monoid.IdentityIn.Read(laws.addition))),
				Case(
					"x + p·0 ≤ y + q·0 is x ≤ y",
					By(Normalized, compared, translatesVanish, addingZero))))
	}),
})}

// ExtensionReversesComparison — in the extension q·t lies below p·t for
// every t in the carrier: with the translate t itself both sides are
// q·t + p·t.
var ExtensionReversesComparison = extensionReversesComparisonThm{family.Add(registry.ProofEntry{
	Name: "ExtensionReversesComparison",
	Key:  "prop_562b0bfa38bd0c84",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀p q t:A.",
		Hypotheses: []string{"p ∈ S.carrier", "q ∈ S.carrier", "t ∈ S.carrier"},
		Conclusion: "«extended»(q * t, p * t)",
		Abbrev: Abbrev{
			{Name: "extended", Text: "λv w:A. ∃t:A. t ∈ S.carrier ∧ v + p * t ≤ w + q * t"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		p, q, t *Expr[A],
		pIn, qIn, tIn Fact,
	) {
		laws := readStrassenOrder(arg, order)
		pt := arg.TermAs[A]("p * t")
		qt := arg.TermAs[A]("q * t")
		translatesIn := arg.Have(
			"p·t and q·t lie in the carrier",
			"p * t ∈ S.carrier ∧ q * t ∈ S.carrier",
			By(
				pIn,
				qIn,
				tIn,
				At(comm_monoid.OpIn.Read(laws.multiplication), p, t),
				At(comm_monoid.OpIn.Read(laws.multiplication), q, t)))
		sumIn := arg.Have(
			"q·t + p·t lies in the carrier",
			"q * t + p * t ∈ S.carrier",
			By(translatesIn, At(comm_monoid.OpIn.Read(laws.addition), qt, pt)))
		reflexive := arg.Have(
			"q·t + p·t is below itself",
			"q * t + p * t ≤ q * t + p * t",
			By(sumIn, laws.elements.At(arg.TermAs[A]("q * t + p * t"))))
		arg.Take(t)
		arg.Show(
			"the translate t makes both sides q·t + p·t",
			SplitConj(
				Case(
					"t lies in the carrier",
					By(tIn)),
				Case(
					"q·t + p·t ≤ p·t + q·t",
					By(reflexive, translatesIn, At(comm_monoid.CommOn.Read(laws.addition), pt, qt)))))
	}),
})}

// ExtensionAddComparisons — comparisons in the extension add: translates t
// and s for x ≤ y and v ≤ w give the translate t + s for x + v ≤ y + w, by
// distributivity and the addition of comparisons.
var ExtensionAddComparisons = extensionAddComparisonsThm{family.Add(registry.ProofEntry{
	Name: "ExtensionAddComparisons",
	Key:  "prop_663a9805919e9f38",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀p q x y v w:A.",
		Hypotheses: []string{
			"p ∈ S.carrier",
			"q ∈ S.carrier",
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"v ∈ S.carrier",
			"w ∈ S.carrier",
			"«extended»(x, y)",
			"«extended»(v, w)",
		},
		Conclusion: "«extended»(x + v, y + w)",
		Abbrev: Abbrev{
			{Name: "extended", Text: "λv w:A. ∃t:A. t ∈ S.carrier ∧ v + p * t ≤ w + q * t"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		p, q, x, y, v, w *Expr[A],
		pIn, qIn, xIn, yIn, vIn, wIn, first, second Fact,
	) {
		laws := readStrassenOrder(arg, order)
		t, firstTranslate := arg.UnpackAs[A](first, "t")
		s, secondTranslate := arg.UnpackAs[A](second, "s")
		firstParts := arg.Conjuncts(
			firstTranslate,
			"t lies in the carrier",
			"x + p·t ≤ y + q·t")
		secondParts := arg.Conjuncts(
			secondTranslate,
			"s lies in the carrier",
			"v + p·s ≤ w + q·s")
		tIn, sIn := firstParts[0], secondParts[0]
		pt := arg.TermAs[A]("p * t")
		ps := arg.TermAs[A]("p * s")
		qt := arg.TermAs[A]("q * t")
		qs := arg.TermAs[A]("q * s")
		translatesIn := arg.Have(
			"the four translates lie in the carrier",
			"p * t ∈ S.carrier ∧ p * s ∈ S.carrier ∧ q * t ∈ S.carrier ∧ q * s ∈ S.carrier",
			By(
				pIn,
				qIn,
				tIn,
				sIn,
				At(comm_monoid.OpIn.Read(laws.multiplication), p, t),
				At(comm_monoid.OpIn.Read(laws.multiplication), p, s),
				At(comm_monoid.OpIn.Read(laws.multiplication), q, t),
				At(comm_monoid.OpIn.Read(laws.multiplication), q, s)))
		sidesIn := arg.Have(
			"the four translated sides lie in the carrier",
			"x + p * t ∈ S.carrier ∧ v + p * s ∈ S.carrier ∧ y + q * t ∈ S.carrier ∧ w + q * s ∈ S.carrier",
			By(
				xIn,
				vIn,
				yIn,
				wIn,
				translatesIn,
				At(comm_monoid.OpIn.Read(laws.addition), x, pt),
				At(comm_monoid.OpIn.Read(laws.addition), v, ps),
				At(comm_monoid.OpIn.Read(laws.addition), y, qt),
				At(comm_monoid.OpIn.Read(laws.addition), w, qs)))
		added := arg.Have(
			"add the two comparisons",
			"x + p * t + (v + p * s) ≤ y + q * t + (w + q * s)",
			By(
				order,
				sidesIn,
				firstParts[1],
				secondParts[1],
				AddComparisons.At(
					S,
					arg.TermAs[A]("x + p * t"),
					arg.TermAs[A]("y + q * t"),
					arg.TermAs[A]("v + p * s"),
					arg.TermAs[A]("w + q * s"))))
		regroupLeft := arg.Have(
			"(x + v) + p·(t + s) = (x + p·t) + (v + p·s)",
			"x + v + p * (t + s) = x + p * t + (v + p * s)",
			By(
				pIn,
				tIn,
				sIn,
				xIn,
				vIn,
				translatesIn,
				At(laws.operations, p, t, s),
				At(comm_monoid.InterchangeOn.Read(laws.addition), x, v, pt, ps)))
		regroupRight := arg.Have(
			"(y + w) + q·(t + s) = (y + q·t) + (w + q·s)",
			"y + w + q * (t + s) = y + q * t + (w + q * s)",
			By(
				qIn,
				tIn,
				sIn,
				yIn,
				wIn,
				translatesIn,
				At(laws.operations, q, t, s),
				At(comm_monoid.InterchangeOn.Read(laws.addition), y, w, qt, qs)))
		arg.Take(arg.TermAs[A]("t + s"))
		arg.Show(
			"the translate t + s",
			SplitConj(
				Case(
					"t + s lies in the carrier",
					By(tIn, sIn, At(comm_monoid.OpIn.Read(laws.addition), t, s))),
				Case(
					"(x + v) + p·(t + s) ≤ (y + w) + q·(t + s)",
					By(added, regroupLeft, regroupRight))))
	}),
})}

// ExtensionMulMonotone — multiplication by an element w of the carrier keeps
// a comparison of the extension: w times the translate t serves for
// w·x ≤ w·y.
var ExtensionMulMonotone = extensionMulMonotoneThm{family.Add(registry.ProofEntry{
	Name: "ExtensionMulMonotone",
	Key:  "prop_9a0930adac41c6bd",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀p q x y w:A.",
		Hypotheses: []string{
			"p ∈ S.carrier",
			"q ∈ S.carrier",
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"w ∈ S.carrier",
			"«extended»(x, y)",
		},
		Conclusion: "«extended»(w * x, w * y)",
		Abbrev: Abbrev{
			{Name: "extended", Text: "λv w:A. ∃t:A. t ∈ S.carrier ∧ v + p * t ≤ w + q * t"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		p, q, x, y, w *Expr[A],
		pIn, qIn, xIn, yIn, wIn, extended Fact,
	) {
		laws := readStrassenOrder(arg, order)
		t, translate := arg.UnpackAs[A](extended, "t")
		parts := arg.Conjuncts(
			translate,
			"t lies in the carrier",
			"x + p·t ≤ y + q·t")
		tIn := parts[0]
		pt := arg.TermAs[A]("p * t")
		qt := arg.TermAs[A]("q * t")
		leftSide := arg.TermAs[A]("x + p * t")
		rightSide := arg.TermAs[A]("y + q * t")
		translatesIn := arg.Have(
			"p·t and q·t lie in the carrier",
			"p * t ∈ S.carrier ∧ q * t ∈ S.carrier",
			By(
				pIn,
				qIn,
				tIn,
				At(comm_monoid.OpIn.Read(laws.multiplication), p, t),
				At(comm_monoid.OpIn.Read(laws.multiplication), q, t)))
		sidesIn := arg.Have(
			"both translated sides lie in the carrier",
			"x + p * t ∈ S.carrier ∧ y + q * t ∈ S.carrier",
			By(
				xIn,
				yIn,
				translatesIn,
				At(comm_monoid.OpIn.Read(laws.addition), x, pt),
				At(comm_monoid.OpIn.Read(laws.addition), y, qt)))
		scaled := arg.Have(
			"multiply the comparison by w",
			"(x + p * t) * w ≤ (y + q * t) * w",
			By(sidesIn, wIn, parts[1], At(laws.operations, leftSide, rightSide, w)))
		expandLeft := arg.Have(
			"(x + p·t)·w = w·x + p·(w·t)",
			"(x + p * t) * w = w * x + p * (w * t)",
			By(
				xIn,
				wIn,
				pIn,
				tIn,
				translatesIn,
				sidesIn,
				At(comm_monoid.CommOn.Read(laws.multiplication), leftSide, w),
				At(laws.operations, w, x, pt),
				At(comm_monoid.LeftCommOn.Read(laws.multiplication), w, p, t)))
		expandRight := arg.Have(
			"(y + q·t)·w = w·y + q·(w·t)",
			"(y + q * t) * w = w * y + q * (w * t)",
			By(
				yIn,
				wIn,
				qIn,
				tIn,
				translatesIn,
				sidesIn,
				At(comm_monoid.CommOn.Read(laws.multiplication), rightSide, w),
				At(laws.operations, w, y, qt),
				At(comm_monoid.LeftCommOn.Read(laws.multiplication), w, q, t)))
		arg.Take(arg.TermAs[A]("w * t"))
		arg.Show(
			"the translate w·t",
			SplitConj(
				Case(
					"w·t lies in the carrier",
					By(wIn, tIn, At(comm_monoid.OpIn.Read(laws.multiplication), w, t))),
				Case(
					"w·x + p·(w·t) ≤ w·y + q·(w·t)",
					By(scaled, expandLeft, expandRight))))
	}),
})}

// ExtensionExcludesExcess — when p ≰ q in an order that cancels common
// summands and nonzero common factors, no positive number k of copies of the
// unit is absorbed in the extension: k + h ≤ h fails. A translate t would
// give k + p·t ≤ q·t after cancelling h; at t = 0 this is k ≤ 0, and
// otherwise p·t ≤ k + p·t ≤ q·t cancels to p ≤ q.
var ExtensionExcludesExcess = extensionExcludesExcessThm{family.Add(registry.ProofEntry{
	Name: "ExtensionExcludesExcess",
	Key:  "prop_7f465443dfffbe37",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀p q h:A. ∀k:num.",
		Hypotheses: []string{
			"p ∈ S.carrier",
			"q ∈ S.carrier",
			"h ∈ S.carrier",
			"0 < k",
			"¬(p ≤ q)",
			"∀v w j:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ j ∈ S.carrier ∧ v + j ≤ w + j ⇒ v ≤ w",
			"∀v w j:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ j ∈ S.carrier ∧ j ≠ S.zero ∧ v * j ≤ w * j ⇒ v ≤ w",
		},
		Conclusion: "¬«extended»(«copies»(k) + h, h)",
		Abbrev: Abbrev{
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
			{Name: "extended", Text: "λv w:A. ∃t:A. t ∈ S.carrier ∧ v + p * t ≤ w + q * t"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		p, q, h *Expr[A],
		k *Expr[Nat],
		pIn, qIn, hIn, kPositive, notBelow, cancelSummand, cancelFactor Fact,
	) {
		laws := readStrassenOrder(arg, order)
		absorbed := arg.SupposeNot()
		t, translate := arg.UnpackAs[A](arg.Have(
			"suppose a translate absorbs the copies",
			"∃t:A. t ∈ S.carrier ∧ «copies»(k) + h + p * t ≤ h + q * t",
			By(absorbed)), "t")
		parts := arg.Conjuncts(
			translate,
			"t lies in the carrier",
			"(k + h) + p·t ≤ h + q·t")
		tIn := parts[0]
		copies := arg.TermAs[A]("«copies»(k)")
		pt := arg.TermAs[A]("p * t")
		qt := arg.TermAs[A]("q * t")
		excess := arg.TermAs[A]("«copies»(k) + p * t")
		copiesIn := arg.Have(
			"the k copies lie in the carrier",
			"«copies»(k) ∈ S.carrier",
			By(CopiesIn.At(S, k), order))
		translatesIn := arg.Have(
			"p·t and q·t lie in the carrier",
			"p * t ∈ S.carrier ∧ q * t ∈ S.carrier",
			By(
				pIn,
				qIn,
				tIn,
				At(comm_monoid.OpIn.Read(laws.multiplication), p, t),
				At(comm_monoid.OpIn.Read(laws.multiplication), q, t)))
		excessIn := arg.Have(
			"k + p·t lies in the carrier",
			"«copies»(k) + p * t ∈ S.carrier",
			By(copiesIn, translatesIn, At(comm_monoid.OpIn.Read(laws.addition), copies, pt)))
		moveH := arg.Have(
			"move h to the right on both sides",
			"«copies»(k) + p * t + h ≤ q * t + h",
			By(
				parts[1],
				copiesIn,
				hIn,
				translatesIn,
				At(comm_monoid.AssocOn.Read(laws.addition), copies, h, pt),
				At(comm_monoid.AssocOn.Read(laws.addition), copies, pt, h),
				At(comm_monoid.CommOn.Read(laws.addition), h, pt),
				At(comm_monoid.CommOn.Read(laws.addition), h, qt)))
		cancelled := arg.Have(
			"cancel the summand h",
			"«copies»(k) + p * t ≤ q * t",
			By(excessIn, translatesIn, hIn, moveH, cancelSummand.At(excess, qt, h)))
		arg.Cases(arg.TermAs[Bool]("t = S.zero"))
		arg.When(
			"at t = 0 the comparison is k ≤ 0",
			func(b *Argument, tZero Fact) {
				translatesVanish := b.Have(
					"p·0 and q·0 are zero",
					"p * t = S.zero ∧ q * t = S.zero",
					By(tZero, pIn, qIn, laws.elements.At(p), laws.elements.At(q)))
				noCopies := b.Have(
					"zero copies are zero",
					"«copies»(0) = S.zero",
					By(comm_monoid.MonoidPowDef))
				b.Show(
					"k ≤ 0 contradicts k > 0",
					ByArith(
						cancelled,
						translatesVanish,
						noCopies,
						kPositive,
						At(comm_monoid.RightIdentityOn.Read(laws.addition), copies),
						copiesIn,
						laws.naturals.At(k, b.TermAs[Nat]("0"))))
			})
		arg.Otherwise(
			"for t ≠ 0 the comparison cancels to p ≤ q",
			func(b *Argument, tNonzero Fact) {
				grows := b.Have(
					"p·t ≤ k + p·t",
					"p * t ≤ «copies»(k) + p * t",
					By(
						translatesIn,
						copiesIn,
						laws.operations.At(pt, copies, pt),
						At(comm_monoid.CommOn.Read(laws.addition), pt, copies)))
				belowQt := b.Have(
					"so p·t ≤ q·t",
					"p * t ≤ q * t",
					By(translatesIn, excessIn, grows, cancelled, laws.operations.At(pt, excess, qt)))
				b.Show(
					"cancelling the nonzero factor t gives p ≤ q",
					By(belowQt, notBelow, pIn, qIn, tIn, tNonzero, cancelFactor.At(p, q, t)))
			})
	}),
})}
