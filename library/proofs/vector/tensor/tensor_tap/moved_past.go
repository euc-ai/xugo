// moved_past.go — a tap read off the first indices of a tensor, standing before its last ones, may
// be moved after them and given the labels of all numbers below a bound without lowering the value.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TapMovedPastValue — let T be a nonzero tensor on m + L indices and g a value below q read off the
// first m labels, and let U be T with a tap of g on the index m, the later indices one further on,
// placed at w: the first m and the last L at the sites z gives them, the tap at b. Then U is valued
// at most as T with one tap of g after its indices, at b. Give the tap the labels of all numbers
// below q, an integral restriction the other way (site_tensor.LabelsWidenedOn,
// index_placement.GroupCut, SimultaneousRestrictionSublabels), and move it past the last L indices
// (tensor_functional.PermutedLegsValue): the tapped T reads T where the tap carries g, as U does.
var TapMovedPastValue = tapMovedPastValueThm{family.Add(registry.ProofEntry{
	Name: "TapMovedPastValue",
	Key:  "prop_f256cada2b3fe5f5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m L q:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀z w:(num → num → real). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m + L}, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), {j:num | j < m + 1 + L}, U)",
			"site_nonzero(field_ring(K), U)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀y:(num → num → num). g(y) = g(label_cut(m, y))",
			"∀j:num. j < m ⇒ U.labels(j) = T.labels(j)",
			"U.labels(m) ⊆ number_labels(q)",
			"∀j:num. m < j ⇒ U.labels(j) = T.labels(j - 1)",
			"∀y:(num → num → num). " +
				"    U.coeff(y) = " +
				"    COND(y(m) = number_label(g(y)), T.coeff(λj:num. COND(j < m, y(j), y(j + 1))), K.zero)",
			"∀j:num. j < m + L ⇒ z(j) ∈ vec_plane",
			"b ∈ vec_plane",
			"∀j:num. j < m + 1 + L ⇒ w(j) = COND(j < m, z(j), COND(j = m, b, z(j - 1)))",
		},
		Conclusion: "p(site_group(field_ring(K), U, w)) ≤ " +
			"p(site_group(field_ring(K), «after», λj:num. COND(j < m + L, z(j), b)))",
		Abbrev: Abbrev{
			// T with one tap of g after its indices.
			{Name: "after", Text: "site_tapped(field_ring(K), m + L, q, 1, T, g)"},
			// U with the labels of all numbers below q on the tap.
			{Name: "widened", Text: "site_tensor_of(λj:num. COND(j = m, number_labels(q), U.labels(j)), " +
				"    U.coeff)"},
			// The tap's index m moved past the last L indices, and back.
			{Name: "toTapped", Text: "λj:num. COND(j < m, j, COND(j = m, m + L, j - 1))"},
			{Name: "fromTapped", Text: "λi:num. COND(i < m, i, COND(i = m + L, m, i + 1))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, L, q *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		z, w *Arrow2[Nat, Nat, Real],
		b *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, onU, nonzeroU, below, readsFirst, firstLabels, tapLabels, laterLabels, uCoefficients, onZ, onB, placed Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		indices := a.TermAs[Set[Nat]]("{j:num | j < m + 1 + L}")
		widened := a.TermAs[SiteTensor[A, Nat]]("«widened»")
		widenedParts := a.Have(
			"the widened U has U's coefficients and the labels of the numbers below q on the tap",
			"«widened».labels = (λj:num. COND(j = m, number_labels(q), U.labels(j))) ∧ "+
				"«widened».coeff = U.coeff",
			By(site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef))

		wider := a.Have(
			"the widened labels contain U's",
			"∀j:num. U.labels(j) ⊆ COND(j = m, number_labels(q), U.labels(j))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Cases(c.TermAs[Bool]("j = m"))
				c.When(
					"on the tap U's labels lie among the numbers below q",
					func(d *Argument, atTap Fact) {
						d.Show(
							"the numbers below q",
							By(Normalized, atTap, tapLabels))
					})
				c.Otherwise(
					"elsewhere the labels are U's",
					func(d *Argument, other Fact) {
						d.Show(
							"the same labels",
							By(other, set_order.SubsetRefl))
					})
			}))
		onWidened := a.Have(
			"the widened U is a tensor on the indices",
			"site_tensor_on(field_ring(K), {j:num | j < m + 1 + L}, «widened»)",
			Derive(func(stage *Argument) {
				widenedFinite := stage.Have(
					"the widened labels are finitely many",
					"∀j:num. finite(COND(j = m, number_labels(q), U.labels(j)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j = m"))
						c.When(
							"on the tap, the numbers below q",
							func(d *Argument, atTap Fact) {
								d.Show(
									"finitely many",
									By(atTap, site_tensor.NumberLabelsCard.At(q)))
							})
						c.Otherwise(
							"elsewhere U's labels",
							func(d *Argument, other Fact) {
								d.Show(
									"finitely many",
									By(other, onU, At(site_tensor.OnLabelsFinite, fieldRing, indices, U, j)))
							})
					}))
				widenedOutside := stage.Have(
					"off the indices the widened labels are the empty label",
					"∀j:num. j ∉ {j:num | j < m + 1 + L} ⇒ COND(j = m, number_labels(q), U.labels(j)) = {λk:num. 0}",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						off := c.Assume()
						notTap := c.Have(
							"which is not the tap",
							"j ≠ m",
							ByArith(c.Have(
								"j is past the indices",
								"¬(j < m + 1 + L)",
								BySets(off))))
						c.Show(
							"U carries the empty label there",
							By(notTap, off, onU, At(site_tensor.OnOutside, fieldRing, indices, U, j)))
					}))
				stage.Show(
					"a tensor stays one on its indices when the labels of an index are widened to a finite set",
					By(
						ring,
						onU,
						wider,
						widenedFinite,
						widenedOutside,
						At(site_tensor.LabelsWidenedOn,
							fieldRing,
							indices,
							U,
							stage.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("λj:num. COND(j = m, number_labels(q), U.labels(j))"))))
			}))
		worse := a.Have(
			"widening the tap's labels does not lower the value: p does not decrease from U to the widened U",
			"p(site_group(field_ring(K), U, w)) ≤ p(site_group(field_ring(K), «widened», w))",
			Derive(func(stage *Argument) {
				nonzeroWidened := stage.Have(
					"not zero, its coefficients being U's",
					"site_nonzero(field_ring(K), «widened»)",
					By(nonzeroU, widenedParts, site_tensor.SiteNonzeroDef))
				sites := stage.TermAs[Set[Fun[Nat, Real]]]("image(w, {j:num | j < m + 1 + L})")
				grouped := stage.Have(
					"grouped at w, both are tensors on the sites",
					"site_tensor_on(field_ring(K), "+
						"    image(w, {j:num | j < m + 1 + L}), "+
						"    site_group(field_ring(K), U, w)) ∧ "+
						"site_tensor_on(field_ring(K), "+
						"    image(w, {j:num | j < m + 1 + L}), "+
						"    site_group(field_ring(K), «widened», w))",
					By(
						onU,
						onWidened,
						index_placement.GroupOn.Read(ring).At(indices, U, w),
						index_placement.GroupOn.Read(ring).At(indices, widened, w)))
				groupedNonzero := stage.Have(
					"and not zero",
					"site_nonzero(field_ring(K), site_group(field_ring(K), U, w)) ∧ "+
						"site_nonzero(field_ring(K), site_group(field_ring(K), «widened», w))",
					By(
						onU,
						onWidened,
						nonzeroU,
						nonzeroWidened,
						At(index_placement.GroupSiteNonzero, fieldRing, indices, U, w),
						At(index_placement.GroupSiteNonzero, fieldRing, indices, widened, w)))
				cutUp := stage.Have(
					"U is the widened U cut down to its labels",
					"site_cut(U, «widened»)",
					By(wider, widenedParts, site_tensor.SiteCutDef))
				cutDown := stage.Have(
					"and so it stays grouped at w",
					"site_cut(site_group(field_ring(K), U, w), site_group(field_ring(K), «widened», w))",
					By(cutUp, At(index_placement.GroupCut, fieldRing, U, widened, w)))
				groupedU := stage.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), U, w)")
				groupedWidened := stage.TermAs[SiteTensor[A, Fun[Nat, Real]]](
					"site_group(field_ring(K), «widened», w)")
				restriction := stage.Have(
					"an integral restriction",
					"simultaneous_restriction(K, "+
						"    ν, "+
						"    image(w, {j:num | j < m + 1 + L}), "+
						"    {0}, "+
						"    λe:num. site_group(field_ring(K), U, w), "+
						"    λe:num. site_group(field_ring(K), «widened», w))",
					By(
						isField,
						stage.Have(
							"one is integral",
							"ν(K.one) ≤ &0",
							ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation))),
						grouped,
						cutDown,
						At(
							simultaneous_restriction.SimultaneousRestrictionSublabels, K, ν, sites, groupedU, groupedWidened)))
				sitesInPlane := stage.Have(
					"U's indices stand in the plane",
					"∀j:num. j < m + 1 + L ⇒ w(j) ∈ vec_plane",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						index := c.Assume()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a first index stands at z",
							func(d *Argument, first Fact) {
								d.Show(
									"in the plane",
									By(
										first,
										index,
										placed,
										onZ,
										d.Have(
											"j is one of T's",
											"j < m + L",
											ByArith(first))))
							})
						c.Otherwise(
							"the tap or a last index",
							func(d *Argument, notFirst Fact) {
								d.Cases(d.TermAs[Bool]("j = m"))
								d.When(
									"the tap stands at b",
									func(e *Argument, atTap Fact) {
										e.Show(
											"in the plane",
											By(atTap, notFirst, index, placed, onB))
									})
								d.Otherwise(
									"a last index stands at z one index earlier",
									func(e *Argument, later Fact) {
										e.Show(
											"in the plane",
											By(
												notFirst,
												later,
												index,
												placed,
												onZ,
												e.Have(
													"j - 1 is one of T's",
													"j - 1 < m + L",
													ByArith(index, notFirst, later))))
									})
							})
					}))
				mIndex := stage.Have(
					"m is an index",
					"m < m + 1 + L",
					ByArith())
				someSite := stage.Have(
					"the indices stand at one site at least, the tap's",
					"image(w, {j:num | j < m + 1 + L}) ≠ ∅",
					BySets(mIndex))
				sitesPlane := stage.Have(
					"the sites lie in the plane",
					"image(w, {j:num | j < m + 1 + L}) ⊆ vec_plane",
					BySets(sitesInPlane))
				stage.Show(
					"the functional does not increase under an integral restriction",
					By(
						tensor_functional.TensorFunctionalRestriction.Read(functional).At(sites, groupedU, groupedWidened),
						sitesPlane,
						someSite,
						grouped,
						groupedNonzero,
						restriction))
			}))

		same := a.Have(
			"moving the tap past the last indices keeps the value: "+
				"the widened U at w and T with one tap at b have one value",
			"p(site_group(field_ring(K), «widened», w)) = "+
				"p(site_group(field_ring(K), «after», λj:num. COND(j < m + L, z(j), b)))",
			Derive(func(stage *Argument) {
				count := stage.TermAs[Nat]("m + L")
				onTapped := stage.Have(
					"T with one tap after its indices is a nonzero tensor on m + L + 1 indices",
					"site_tensor_on(field_ring(K), {j:num | j < m + L + 1}, «after») ∧ "+
						"site_nonzero(field_ring(K), «after»)",
					By(
						isField,
						onT,
						nonzeroT,
						below,
						At(tensor_family.TappedTensorOn, K, count, q, stage.TermAs[Nat]("1"), T, g),
						At(tensor_family.TappedTensorNonzero, K, count, q, stage.TermAs[Nat]("1"), T, g)))
				onWidenedMoved := stage.Have(
					"the widened U is on the same m + L + 1 indices",
					"site_tensor_on(field_ring(K), {j:num | j < m + L + 1}, «widened»)",
					stage.Have(
						"m + 1 + L is m + L + 1",
						"m + 1 + L = m + L + 1",
						ByArith()).Rw(),
					By(onWidened))
				bijection := stage.Have(
					"moving the tap is a bijection of the indices",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < m + L + 1",
						},
						Conclusion: "«toTapped»(j) < m + L + 1 ∧ " +
							"«fromTapped»(j) < m + L + 1 ∧ " +
							"«fromTapped»(«toTapped»(j)) = j ∧ " +
							"«toTapped»(«fromTapped»(j)) = j",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						index := c.Assume()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a first index stays",
							func(d *Argument, first Fact) {
								d.Show(
									"both ways it stays",
									ByArith(first))
							})
						c.Otherwise(
							"the tap and the last indices trade places",
							func(d *Argument, notFirst Fact) {
								d.Show(
									"and back",
									ByArith(notFirst, index))
							})
					}))
				tappedLabels := stage.Have(
					"T with one tap carries T's labels and those of the numbers below q on the tap",
					"«after».labels = "+
						"(λj:num. COND(j < m + L, T.labels(j), COND(j < m + L + 1, number_labels(q), {λl:num. 0})))",
					Simp(Fwd(tensor_family.SiteTappedDef), Fwd(site_tensor.SiteLabelsDef)),
					Refl())
				movedLabels := stage.Have(
					"each index of the widened U carries the labels of its image",
					"∀j:num. j < m + L + 1 ⇒ «widened».labels(j) = «after».labels(«toTapped»(j))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						index := c.Assume()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a first index keeps its place and T's labels",
							func(d *Argument, first Fact) {
								position := d.Have(
									"j is no tap and one of T's",
									"j ≠ m ∧ j < m + L",
									ByArith(first))
								d.Show(
									"T's labels",
									d.Have(
										"j stays",
										"«toTapped»(j) = j",
										ByArith(first)).Rw(),
									By(first, position, widenedParts, firstLabels, tappedLabels))
							})
						c.Otherwise(
							"past the first indices",
							func(d *Argument, notFirst Fact) {
								d.Cases(d.TermAs[Bool]("j = m"))
								d.When(
									"the tap moves to m + L, with the numbers below q",
									func(e *Argument, atTap Fact) {
										e.Show(
											"the labels of the numbers below q",
											e.Have(
												"the tap moves to m + L",
												"«toTapped»(j) = m + L",
												ByArith(atTap)).Rw(),
											By(
												atTap,
												widenedParts,
												tappedLabels,
												e.Have(
													"m + L is the last index",
													"¬(m + L < m + L) ∧ m + L < m + L + 1",
													ByArith())))
									})
								d.Otherwise(
									"a last index moves back by one with T's labels",
									func(e *Argument, later Fact) {
										position := e.Have(
											"j is a later index, j - 1 one of T's",
											"j ≠ m ∧ m < j ∧ j - 1 < m + L",
											ByArith(notFirst, later, index))
										e.Show(
											"T's labels one index earlier",
											e.Have(
												"j moves back to j - 1",
												"«toTapped»(j) = j - 1",
												ByArith(notFirst, later)).Rw(),
											By(position, widenedParts, laterLabels, tappedLabels))
									})
							})
					}))
				outsideWidened := stage.Have(
					"past the indices the widened U carries the empty label",
					"∀j:num. m + L + 1 ≤ j ⇒ «widened».labels(j) = {λk:num. 0}",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						past := c.Assume()
						c.Show(
							"off the indices",
							By(
								onWidened,
								At(site_tensor.OnOutside, fieldRing, indices, widened, j),
								c.Have(
									"j is no index",
									"j ∉ {j:num | j < m + 1 + L}",
									BySets(c.Have(
										"j is past them",
										"¬(j < m + 1 + L)",
										ByArith(past))))))
					}))
				movedCoefficients := stage.Have(
					"the widened U reads T with one tap at the moved choice",
					Statement{
						Binders: "∀y:(num → num → num).",
						Hypotheses: []string{
							"∀j:num. y(j) ∈ «widened».labels(j)",
						},
						Conclusion: "«widened».coeff(y) = " +
							"«after».coeff(λi:num. COND(i < m + L + 1, y(«fromTapped»(i)), λk:num. 0))",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
						onLabels := c.Assume()
						past := c.Have(
							"past the indices y carries the empty label",
							"∀j:num. m + L + 1 ≤ j ⇒ y(j) = λk:num. 0",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								beyond := d.Assume()
								d.Show(
									"the one label there",
									BySets(beyond, onLabels.At(j), outsideWidened.At(j)))
							}))
						movedTap := c.Have(
							"the moved choice carries y's tap label on its one tap, the last index",
							"∀i:num. i < 1 ⇒ COND(m + L + i < m + L + 1, y(«fromTapped»(m + L + i)), λk:num. 0) = y(m)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								one := d.Assume()
								d.Show(
									"the last index is the tap's image",
									By(d.Have(
										"m + L + i is the last index, past the first ones",
										"m + L + i < m + L + 1 ∧ ¬(m + L + i < m) ∧ m + L + i = m + L",
										ByArith(one))))
							}))
						cutMoved := c.Have(
							"cut to T's indices, the moved choice is y without its tap",
							"label_cut(m + L, λi:num. COND(i < m + L + 1, y(«fromTapped»(i)), λk:num. 0)) = "+
								"(λj:num. COND(j < m, y(j), y(j + 1)))",
							Simp(Fwd(tensor_family.LabelCutDef)),
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.FixAs[Nat]("l")
								d.Cases(d.TermAs[Bool]("j < m + L"))
								d.When(
									"on T's indices both read y, the later ones one index on",
									func(e *Argument, inside Fact) {
										e.Cases(e.TermAs[Bool]("j < m"))
										e.When(
											"a first index reads y's label",
											func(f *Argument, first Fact) {
												f.Show(
													"y's label",
													By(
														first,
														inside,
														f.Have(
															"j is an index",
															"j < m + L + 1",
															ByArith(inside))))
											})
										e.Otherwise(
											"a later index reads the label one index on",
											func(f *Argument, later Fact) {
												f.Show(
													"y's label one index on",
													By(
														later,
														inside,
														f.Have(
															"j is no tap and an index",
															"j ≠ m + L ∧ j < m + L + 1",
															ByArith(inside))))
											})
									})
								d.Otherwise(
									"past them both carry the empty label",
									func(e *Argument, outside Fact) {
										e.Show(
											"the empty label",
											By(
												outside,
												past.At(d.TermAs[Nat]("j + 1")),
												e.Have(
													"j + 1 is past the indices",
													"m + L + 1 ≤ j + 1 ∧ ¬(j < m)",
													ByArith(outside))))
									})
							}))
						firstMoved := c.Have(
							"on the first indices the cut moved choice is y",
							"label_cut(m, label_cut(m + L, λi:num. COND(i < m + L + 1, y(«fromTapped»(i)), λk:num. 0))) = "+
								"label_cut(m, y)",
							Simp(Fwd(tensor_family.LabelCutDef)),
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.FixAs[Nat]("l")
								d.Cases(d.TermAs[Bool]("j < m"))
								d.When(
									"a first index keeps y's label",
									func(e *Argument, first Fact) {
										e.Show(
											"y's label",
											By(
												first,
												e.Have(
													"j is an index of T's",
													"j < m + L ∧ j < m + L + 1",
													ByArith(first))))
									})
								d.Otherwise(
									"elsewhere both carry the empty label",
									func(e *Argument, other Fact) {
										e.Show(
											"the empty label",
											By(other))
									})
							}))
						cutMovedTerm := c.TermAs[Fun2[Nat, Nat, Nat]](
							"label_cut(m + L, λi:num. COND(i < m + L + 1, y(«fromTapped»(i)), λk:num. 0))")
						sameValue := c.Have(
							"g reads the same first labels",
							"g(label_cut(m + L, λi:num. COND(i < m + L + 1, y(«fromTapped»(i)), λk:num. 0))) = g(y)",
							readsFirst.At(cutMovedTerm).Rw(),
							firstMoved.Rw(),
							By(readsFirst.At(y)))
						nothingPast := c.Have(
							"nothing past the last index",
							"∀j:num. m + L + 1 ≤ j ⇒ COND(j < m + L + 1, y(«fromTapped»(j)), λk:num. 0) = λl:num. 0",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								beyond := d.Assume()
								d.Show(
									"past the indices",
									By(d.Have(
										"j is no index",
										"¬(j < m + L + 1)",
										ByArith(beyond))))
							}))
						c.Cases(c.TermAs[Bool]("y(m) = number_label(g(y))"))
						c.When(
							"where y's tap carries g, both read T at y without its tap",
							func(d *Argument, carries Fact) {
								condition := d.Have(
									"the moved choice carries g on its tap and nothing past it",
									"(∀i:num. "+
										"    i < 1 ⇒ "+
										"    COND(m + L + i < m + L + 1, y(«fromTapped»(m + L + i)), λk:num. 0) = "+
										"    number_label( "+
										"        g(label_cut(m + L, λu:num. COND(u < m + L + 1, y(«fromTapped»(u)), λk:num. 0))))) ∧ "+
										"(∀j:num. m + L + 1 ≤ j ⇒ COND(j < m + L + 1, y(«fromTapped»(j)), λk:num. 0) = λl:num. 0)",
									By(movedTap, carries, sameValue, nothingPast))
								d.Show(
									"T at y without its tap",
									By(widenedParts, uCoefficients.At(y), site_tensor.SiteCoeffDef, carries, condition, cutMoved))
							})
						c.Otherwise(
							"elsewhere both vanish",
							func(d *Argument, misses Fact) {
								condition := d.Have(
									"the moved choice does not carry g on its tap",
									"¬(∀i:num. "+
										"        i < 1 ⇒ "+
										"        COND(m + L + i < m + L + 1, y(«fromTapped»(m + L + i)), λk:num. 0) = "+
										"        number_label( "+
										"            g(label_cut(m + L, λu:num. COND(u < m + L + 1, y(«fromTapped»(u)), λk:num. 0)))))",
									By(
										movedTap.At(d.TermAs[Nat]("0")),
										d.Have(
											"the one tap is i = 0",
											"0 < 1",
											ByArith()),
										misses,
										sameValue))
								d.Show(
									"zero",
									By(widenedParts, uCoefficients.At(y), site_tensor.SiteCoeffDef, misses, condition))
							})
					}))
				placedInPlane := stage.Have(
					"T's indices with the tap at b stand in the plane",
					"∀j:num. j < m + L + 1 ⇒ COND(j < m + L, z(j), b) ∈ vec_plane",
					By(onZ, onB))
				movedSites := stage.Have(
					"each index of the widened U stands where its image does",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < m + L + 1",
						},
						Conclusion: "COND(j < m + L, z(j), b) ∈ vec_plane ∧ " +
							"w(j) = COND(«toTapped»(j) < m + L, z(«toTapped»(j)), b)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						index := c.Assume()
						onIndices := c.Have(
							"j is one of U's indices",
							"j < m + 1 + L",
							ByArith(index))
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a first index keeps its place",
							func(d *Argument, first Fact) {
								d.Show(
									"at z",
									By(
										Normalized,
										first,
										index,
										onIndices,
										placedInPlane,
										placed,
										d.Have(
											"j stays, one of T's",
											"«toTapped»(j) = j ∧ j < m + L",
											ByArith(first))))
							})
						c.Otherwise(
							"the tap or a later index",
							func(d *Argument, notFirst Fact) {
								d.Cases(d.TermAs[Bool]("j = m"))
								d.When(
									"the tap moves to m + L, at b",
									func(e *Argument, atTap Fact) {
										e.Show(
											"at b",
											By(
												atTap,
												notFirst,
												index,
												onIndices,
												placedInPlane,
												placed,
												e.Have(
													"the tap moves past T's indices",
													"«toTapped»(j) = m + L ∧ ¬(m + L < m + L)",
													ByArith(atTap))))
									})
								d.Otherwise(
									"a later index moves back by one",
									func(e *Argument, later Fact) {
										e.Show(
											"at z one index earlier",
											By(
												notFirst,
												later,
												index,
												onIndices,
												placedInPlane,
												placed,
												e.Have(
													"j moves back to j - 1, one of T's",
													"«toTapped»(j) = j - 1 ∧ j - 1 < m + L",
													ByArith(index, notFirst, later))))
									})
							})
					}))
				someIndex := stage.Have(
					"there is an index",
					"0 < m + L + 1",
					ByArith())
				stage.Show(
					"tensors that differ by a renumbering of their indices, "+
						"each index standing where its image does, have one value",
					By(
						functional,
						someIndex,
						onTapped,
						onWidenedMoved,
						bijection,
						movedLabels,
						movedCoefficients,
						movedSites,
						At(tensor_functional.PermutedLegsValue,
							K,
							ν,
							p,
							stage.TermAs[Nat]("m + L + 1"),
							stage.TermAs[SiteTensor[A, Nat]]("«after»"),
							widened,
							stage.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m + L, z(j), b)"),
							w,
							stage.TermAs[Fun[Nat, Nat]]("«toTapped»"),
							stage.TermAs[Fun[Nat, Nat]]("«fromTapped»"))))
			}))
		a.Show(
			"widening, then moving the tap",
			ByArith(worse, same))
	}),
})}
