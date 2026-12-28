// readable_free.go — a tap at a site where a leg already carries the label of g explicitly is free:
// the tapped tensor is the old one with that leg's index copied, at that leg's site.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ReadableTapFree — let T be a nonzero tensor on m legs placed at sites of the plane, g a value
// below q read off its labels, and let T have an explicit tap of g at b: a leg l of T stands at b
// and carries the label of g wherever T is not zero. Then one more tap of g at b leaves the
// functional of the grouped tensor as it is. The tap does not lower it (TapMonotoneTensor), b lying
// in the plane as the site of l. And the tapped tensor is T with the index m copying the index l:
// where T is not zero the label of g on the tap is the label l carries, so the tapped tensor reads
// T, with the tap's label dropped, where the labels at m and l agree, and is zero elsewhere
// (tensor_family.SiteTappedOnce). A copy placed at the site of the index it copies does not raise
// the functional (tensor_functional.CopiedIndexAtSiteBound), whatever labels the tap carries beside
// the copies; there T is read on the legs of the tapped tensor and placed with the tap's sites,
// which is T placed at its own (UntappedTensorOnTapLegs).
var ReadableTapFree = readableTapFreeThm{family.Add(registry.ProofEntry{
	Name: "ReadableTapFree",
	Key:  "prop_4e2006b6c94364c2",
	Reading: "One more tap of g at a site of the plane where a leg of T already " +
		"carries g explicitly leaves the value of the grouped tensor unchanged.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"site_explicit_taps(field_ring(K), m, T, z, g, {b})",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(1), «tapSites»)) = " +
			"p(site_group(field_ring(K), T, z))",
		Abbrev: Abbrev{
			// The sites of the legs of T with one tap: those of T where they stand, and the tap at b.
			{Name: "tapSites", Text: "λj:num. COND(j < m, z(j), b)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Fun2[Nat, Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, legsInPlane, gBelow, taps Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		tapLegs := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
		tapSites := a.TermAs[Fun2[Nat, Nat, Real]]("«tapSites»")
		atB := a.Have(
			"b is the one point of {b}",
			"b ∈ {b}",
			BySets())
		l, tap := a.UnpackAs[Nat](
			GroupPremises(atB, a.Unfolded(taps, site_tensor.SiteExplicitTapsDef).At(b)),
			"l")
		given := a.Conjuncts(
			tap,
			"l is a leg of T",
			"standing at b",
			"and carrying the label of g wherever T is not zero")
		leg, atSite, readsG := given[0], given[1], given[2]
		tapInPlane := a.Have(
			"b is the site of the leg l of T, so it lies in the plane",
			"b ∈ vec_plane",
			By(Normalized, leg, atSite, legsInPlane.At(l)))
		U, oneTap := a.LetAs[SiteTensor[A, Nat]]("U", "«tapped»(1)")
		onU, labelsBelow, _, coefficients := oneTapFacts(a, oneTap, isField, onT, gBelow)
		raised := a.Have(
			"one more tap does not lower the functional",
			"p(site_group(field_ring(K), T, z)) ≤ p(site_group(field_ring(K), U, «tapSites»))",
			By(
				oneTap,
				functional,
				onT,
				nonzeroT,
				legsInPlane,
				tapInPlane,
				gBelow,
				At(TapMonotoneTensor, K, ν, p, m, q, T, z, g, b)))

		copied := a.Have(
			"U is T with the tap copying the leg l: where their labels agree "+
				"U reads T with the tap's label dropped, and elsewhere it is zero",
			"∀w:(num → num → num). "+
				"    U.coeff(w) = COND(w(m) = w(l), T.coeff(λj:num. COND(j = m, λk:num. 0, w(j))), K.zero)",
			Derive(func(c *Argument) {
				w := c.FixAs[Fun2[Nat, Nat, Nat]]("w")
				c.Cases(c.TermAs[Bool]("∀j:num. m < j ⇒ w(j) = λk:num. 0"))
				c.When(
					"w carries the empty label past the tap",
					func(d *Argument, zeroPast Fact) {
						dropped := d.Have(
							"so dropping the tap's label from w keeps w on the legs of T",
							"(λj:num. COND(j = m, λk:num. 0, w(j))) = label_cut(m, w)",
							Simp(Fwd(tensor_family.LabelCutDef)),
							Funext(),
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								from := e.Unless(
									e.TermAs[Bool]("j < m"),
									"a leg of T keeps its label, not being the tap",
									Given(func(f *Argument, below Fact) {
										f.Do(ByArith(below))
									}))
								past := e.Unless(
									e.TermAs[Bool]("j = m"),
									"at the tap the label is dropped to the empty label",
									Given(func(f *Argument, atTap Fact) {
										f.Do(By(atTap, from))
									}))
								e.Show(
									"past the tap w carries the empty label, as the right side does",
									ByArith(from, past, zeroPast.At(j)))
							}))
						kept := d.TermAs[Fun2[Nat, Nat, Nat]]("label_cut(m, w)")
						keptAtL := d.Have(
							"the cut keeps the leg l of T",
							"label_cut(m, w)(l) = w(l)",
							Simp(Fwd(tensor_family.LabelCutDef)),
							ByArith(leg))
						reads := d.Have(
							"where T is not zero there, the leg l of T carries the label of g",
							"T.coeff(label_cut(m, w)) ≠ K.zero ⇒ w(l) = number_label(g(label_cut(m, w)))",
							By(keptAtL, readsG.At(kept)))
						d.Show(
							"so the test that the tap carries the label of g is the test that it copies l",
							By(zeroPast, dropped, reads, coefficients.At(w)))
					})
				c.Otherwise(
					"w carries another label past the tap",
					func(d *Argument, notZero Fact) {
						i, beyond := d.ObtainAs[Nat](
							"an index i past the tap where w carries another label",
							"∃i:num. m < i ∧ w(i) ≠ (λk:num. 0)",
							By(notZero))
						past := d.Conjuncts(
							beyond,
							"i is past the tap",
							"w does not carry the empty label at i")
						pastTap, nonzeroLabel := past[0], past[1]
						off := d.Have(
							"so i is neither a leg of T nor the tap",
							"i ∉ {j:num | j < m} ∧ i ≠ m",
							ByArith(pastTap))
						vanish := d.Have(
							"T is zero at w with the tap's label dropped, which carries another label off its legs",
							"T.coeff(λj:num. COND(j = m, λk:num. 0, w(j))) = K.zero",
							BySets(
								nonzeroLabel,
								off,
								onT,
								site_tensor.NonzeroAtLabels.At(
									fieldRing,
									legs,
									T,
									d.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, λk:num. 0, w(j))"),
									i),
								site_tensor.OnOutside.At(fieldRing, legs, T, i)))
						d.Show(
							"and so is U, at a choice not zero past the tap",
							By(nonzeroLabel, pastTap, vanish, coefficients.At(w)))
					})
			}))

		untapped := untappedTensorClauses(
			a,
			GroupPremises(
				onT,
				onU,
				labelsBelow,
				legsInPlane,
				tapInPlane,
				At(UntappedTensorOnTapLegs, fieldRing, m, T, U, z, b)))
		lowered := a.Have(
			"placed at the site b of l, the copy does not raise the functional",
			"p(site_group(field_ring(K), U, «tapSites»)) ≤ p(site_group(field_ring(K), T, «tapSites»))",
			ByArith(
				functional,
				untapped.wider,
				onU,
				nonzeroT,
				leg,
				untapped.blank,
				untapped.offTap,
				copied,
				untapped.placed,
				atSite,
				At(tensor_functional.CopiedIndexAtSiteBound, K, ν, p, tapLegs, T, U, m, l, tapSites)))
		a.Show(
			"the two bounds meet, T's two placements being one",
			ByArith(raised, lowered, untapped.sameT))
	}),
})}
