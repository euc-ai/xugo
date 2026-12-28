// tap_monotone.go — one more tap does not lower the functional of a grouped tensor: summing over
// the new leg is one integral map at the tap, so the old tensor is an integral restriction of the
// tapped one.
//
// More taps of g do not lower the value of the grouped tensor.
//
// The first of several taps of g, a copy of the last, moved onto the site of the last does not
// raise the value of the grouped tensor.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TapMonotoneTensor — let T be a nonzero tensor on m legs placed at sites of the plane, and g a
// value below q read off its labels. Then one more tap of g at a site b of the plane does not lower
// the functional of T grouped at the sites of its legs. Read on the m + 1 legs of U, T with one
// tap, and placed with the tap's sites, T is T placed at its own (UntappedTensorOnTapLegs). Summing
// over the labels of the tap gives T back, U being T at the one label of g at the tap
// (tensor_family.SiteTappedOnce): one integral map at the index m (site_tensor.RestrictionAtSite),
// which placing the legs at their sites keeps (index_placement.GroupRestriction), and under which
// the functional does not increase (tensor_functional.CommonMultipleRestrictionBound): a scalar c
// that makes T integral (tensor_functional.IntegralScaling) makes U integral, the nonzero
// coefficients of U being T's.
var TapMonotoneTensor = tapMonotoneTensorThm{family.Add(registry.ProofEntry{
	Name: "TapMonotoneTensor",
	Key:  "prop_8851bdcad29041c9",
	Reading: "One more tap of g, a value below q, at a site b " +
		"of the plane does not lower the value of the grouped tensor.",
	Build: family.Sections(Statement{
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
			"b ∈ vec_plane",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
		},
		Conclusion: "p(site_group(field_ring(K), T, z)) ≤ " +
			"p(site_group(field_ring(K), «tapped»(1), «tapSites»))",
		Abbrev: Abbrev{
			// The sites of the legs of T with one tap: those of T where they stand, and the tap at b.
			{Name: "tapSites", Text: "λj:num. COND(j < m, z(j), b)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At a choice x of T's labels with a label u laid at the tap, U, T with one tap, reads T at x
		// where u is the label of g(x), and zero elsewhere.
		tapRow := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀m:num. " +
				"∀T U:site_tensor(A, num). " +
				"∀g:((num → num → num) → num). " +
				"∀x:(num → num → num). " +
				"∀u:(num → num).",
			Hypotheses: []string{
				"∀y:(num → num → num). " +
					"    U.coeff(y) = " +
					"    COND(y(m) = number_label(g(label_cut(m, y))) ∧ (∀j:num. m < j ⇒ y(j) = λk:num. 0), " +
					"        T.coeff(label_cut(m, y)), " +
					"        K.zero)",
				"∀j:num. ¬(j < m) ⇒ x(j) = λk:num. 0",
			},
			Conclusion: "U.coeff(λs:num. COND(s = m, u, x(s))) = " +
				"COND(u = number_label(g(x)), T.coeff(x), K.zero)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			m *Expr[Nat],
			T, U *Expr[SiteTensor[A, Nat]],
			g *Arrow[Fun2[Nat, Nat, Nat], Nat],
			x *Arrow2[Nat, Nat, Nat],
			u *Arrow[Nat, Nat],
			coefficients, zeroFrom Fact,
		) {
			cutBack := a.Have(
				"dropping the tap from x with u laid there gives x back: "+
					"below m it reads x, and from m on both carry the empty label",
				"label_cut(m, λs:num. COND(s = m, u, x(s))) = x",
				Simp(Fwd(tensor_family.LabelCutDef)),
				Funext(),
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < m"))
					b.When(
						"a leg of T, which is not the tap",
						func(c *Argument, leg Fact) {
							c.Show(
								"keeps the label of x",
								ByArith(leg))
						})
					b.Otherwise(
						"from the tap on",
						func(c *Argument, past Fact) {
							c.Show(
								"x carries the empty label",
								By(Normalized, past, zeroFrom.At(j)))
						})
				}))
			past := a.Have(
				"past the tap x with u laid there carries the empty label",
				"∀j:num. m < j ⇒ COND(j = m, u, x(j)) = λk:num. 0",
				ByArith(zeroFrom))
			a.Show(
				"so U reads T at x where u is the label of g(x), and zero elsewhere",
				By(cutBack, past, coefficients.At(a.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, u, x(s))"))))
		})

		return ctx.Theorem(headline, func(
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
			onT, nonzeroT, legsInPlane, tapInPlane, gBelow Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			U, oneTap := a.LetAs[SiteTensor[A, Nat]]("U", "«tapped»(1)")
			onU, labelsBelow, labelsTap, coefficients := oneTapFacts(a, oneTap, isField, onT, gBelow)
			integersRing := a.TermAs[RingOps[A]]("«integers»")
			legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
			tapLegs := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
			tapSites := a.TermAs[Fun2[Nat, Nat, Real]]("«tapSites»")
			integers := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))

			untapped := untappedTensorClauses(
				a,
				GroupPremises(
					onT,
					onU,
					labelsBelow,
					legsInPlane,
					tapInPlane,
					At(UntappedTensorOnTapLegs, fieldRing, m, T, U, z, b)))

			nonzeroU := a.Have(
				"U is not zero: where T is not zero, it reads T with the label of g laid at the tap",
				"site_nonzero(field_ring(K), U)",
				Derive(func(stage *Argument) {
					t, atT := stage.ObtainAs[Fun2[Nat, Nat, Nat]](
						"a choice t where T is not zero",
						"∃t:(num → num → num). T.coeff(t) ≠ K.zero",
						By(Normalized, nonzeroT, site_tensor.SiteNonzeroDef, field.FieldRingDef, module_record.RingZeroDef))
					tZero := stage.Have(
						"T's legs being the first m, from m on t carries the empty label",
						"∀j:num. ¬(j < m) ⇒ t(j) = λk:num. 0",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							past := c.Assume()
							c.Show(
								"off its legs T has the empty label alone",
								BySets(
									past,
									atT,
									onT,
									site_tensor.NonzeroAtLabels.At(fieldRing, legs, T, t, j),
									site_tensor.OnOutside.At(fieldRing, legs, T, j)))
						}))
					stage.Show(
						"at t with the label of g(t) laid at the tap, U reads T at t",
						Unfold(site_tensor.SiteNonzeroDef),
						Witness(stage.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, number_label(g(t)), t(s))")),
						By(
							atT,
							tZero,
							coefficients,
							At(tapRow, K, m, T, U, g, t, stage.TermAs[Fun[Nat, Nat]]("number_label(g(t))"))))
				}))

			c, scaling := a.UnpackAs[A](
				GroupPremises(
					functional, untapped.wider, nonzeroT, tensor_functional.IntegralScaling.At(K, ν, p, tapLegs, T)),
				"c")
			given := a.Conjuncts(
				scaling,
				"c lies in K",
				"c is not zero",
				"c·T is an integral tensor on the m + 1 legs",
				"and c moves the functional at each placement of T by ν(c)")
			cIn, cNonzero, integralT := given[0], given[1], given[2]
			scaledT := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, T)")
			scaledU := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, U)")

			integralU := a.Have(
				"c·U is an integral tensor on the m + 1 legs as well",
				"site_tensor_on(«integers», {j:num | j < m + 1}, site_scale(field_ring(K), c, U))",
				Derive(func(stage *Argument) {
					integralCoefficients := stage.Have(
						"c times a nonzero coefficient of U is integral, being c times one of T's",
						"∀y:(num → num → num). U.coeff(y) ≠ K.zero ⇒ c * U.coeff(y) ∈ «integral»",
						Derive(func(d *Argument) {
							y := d.FixAs[Fun2[Nat, Nat, Nat]]("y")
							nonzero := d.Assume()
							dropped := d.Have(
								"where U is not zero it reads T at y with the tap dropped",
								"U.coeff(y) = T.coeff(label_cut(m, y))",
								By(nonzero, coefficients.At(y)))
							d.Show(
								"where c·T is integral",
								By(
									dropped,
									integralT,
									site_tensor.OnCoeffIn.Read(integers).At(
										tapLegs,
										scaledT,
										d.TermAs[Fun2[Nat, Nat, Nat]]("label_cut(m, y)")),
									site_tensor.SiteScaleCoeff))
						}))
					stage.Show(
						"a tensor over K whose multiples by c are integral where it is not zero",
						By(
							isField,
							integralCoefficients,
							cIn,
							onU,
							tensor_functional.ScaledIntegralOn.At(K, ν, tapLegs, U, c)))
				}))

			marginal := a.Have(
				"at a choice y of T's labels on the m + 1 legs, c·T is c·U summed over the labels of the tap",
				Statement{
					Binders: "∀y:(num → num → num).",
					Hypotheses: []string{
						"y ∈ " +
							"indexed_functions({j:num | j < m + 1}, λi:num. λk:num. 0, site_scale(field_ring(K), c, T).labels)",
					},
					Conclusion: "site_scale(field_ring(K), c, T).coeff(y) = " +
						"module_sum(K.add, " +
						"    K.zero, " +
						"    site_scale(field_ring(K), c, U).labels(m), " +
						"    λu:(num → num). K.one * site_scale(field_ring(K), c, U).coeff(λs:num. COND(s = m, u, y(s))))",
				},
				Derive(func(d *Argument) {
					y := d.FixAs[Fun2[Nat, Nat, Nat]]("y")
					choice := d.Simplified(d.Assume(), Fwd(site_tensor.SiteScaleLabels))
					d.Do(Simp(Fwd(site_tensor.SiteScaleCoeff), Fwd(site_tensor.SiteScaleLabels)))
					zeroFrom := d.Have(
						"from the tap on y carries the empty label",
						"∀j:num. ¬(j < m) ⇒ y(j) = λk:num. 0",
						Derive(func(e *Argument) {
							j := e.FixAs[Nat]("j")
							past := e.Assume()
							zero := e.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
							labels := e.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("T.labels")
							e.Show(
								"a leg past T's has the empty label alone, and y carries it off the legs",
								BySets(
									past,
									choice,
									onT,
									site_tensor.OnOutside.At(fieldRing, legs, T, j),
									indexed_functions.IndexedFunctionsCoordinate.At(tapLegs, zero, labels, j, y),
									indexed_functions.IndexedFunctionsInactive.At(tapLegs, zero, labels, j, y)))
						}))
					row := d.Have(
						"U reads T at y where the tap carries the label of g(y), and zero elsewhere",
						"∀u:(num → num). "+
							"    U.coeff(λs:num. COND(s = m, u, y(s))) = COND(u = number_label(g(y)), T.coeff(y), K.zero)",
						Derive(func(e *Argument) {
							u := e.FixAs[Fun[Nat, Nat]]("u")
							e.Show(
								"the row of the tap at y",
								By(coefficients, zeroFrom, At(tapRow, K, m, T, U, g, y, u)))
						}))
					d.Cases(d.TermAs[Bool]("T.coeff(y) = K.zero"))
					d.When(
						"T vanishes at y, and with it every term of the sum",
						func(e *Argument, zero Fact) {
							vanish := e.Have(
								"every term is zero",
								"∀u:(num → num). K.one * (c * U.coeff(λs:num. COND(s = m, u, y(s)))) = K.zero",
								Derive(func(f *Argument) {
									u := f.FixAs[Fun[Nat, Nat]]("u")
									f.Show(
										"one times c times zero",
										ByArith(isField, zero, cIn, row.At(u)))
								}))
							e.Show(
								"so is the sum, over finitely many labels, and so is c times zero",
								ByArith(
									isField,
									zero,
									cIn,
									vanish,
									onU,
									site_tensor.OnLabelsFinite.At(fieldRing, tapLegs, U, m),
									finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)),
									field.FieldRingDef,
									module_record.RingZeroDef,
									module_record.RingAddDef))
						})
					d.Otherwise(
						"T does not vanish at y: the sum is its one term at the label of g(y)",
						func(e *Argument, nonzero Fact) {
							labelHere := e.Have(
								"g(y) is below q, so its label is one of the finitely many of the tap",
								"number_label(g(y)) ∈ U.labels(m) ∧ finite(U.labels(m))",
								BySets(
									nonzero,
									gBelow.At(y),
									labelsTap,
									onU,
									site_tensor.OnLabelsFinite.At(fieldRing, tapLegs, U, m)))
							vanish := e.Have(
								"every other term is zero",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ≠ number_label(g(y))"},
									Conclusion: "K.one * (c * U.coeff(λs:num. COND(s = m, u, y(s)))) = K.zero",
								},
								Derive(func(f *Argument) {
									u := f.FixAs[Fun[Nat, Nat]]("u")
									other := f.Assume()
									f.Show(
										"U vanishes there",
										ByArith(isField, other, cIn, row.At(u)))
								}))
							terms := e.Have(
								"every term lies in K",
								"∀u:(num → num). K.one * (c * U.coeff(λs:num. COND(s = m, u, y(s)))) ∈ K.carrier",
								Derive(func(f *Argument) {
									f.FixAs[Fun[Nat, Nat]]("u")
									f.Show(
										"products of elements of K",
										By(
											cIn,
											onU,
											site_tensor.OnCoeffIn.Read(ring).At(
												tapLegs,
												U,
												f.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, u, y(s))")),
											comm_ring.MulIn.Read(ring),
											comm_ring.OneIn.Read(ring)))
								}))
							collapse := e.Have(
								"so the sum is its term at the label of g(y)",
								"module_sum(K.add, "+
									"    K.zero, "+
									"    U.labels(m), "+
									"    λu:(num → num). K.one * (c * U.coeff(λs:num. COND(s = m, u, y(s))))) = "+
									"K.one * (c * U.coeff(λs:num. COND(s = m, number_label(g(y)), y(s))))",
								ByModuleSum(ring, labelHere, vanish, terms))
							e.Show(
								"where U reads T at y",
								ByArith(
									isField,
									collapse,
									cIn,
									row.At(e.TermAs[Fun[Nat, Nat]]("number_label(g(y))")),
									untapped.wider,
									site_tensor.OnCoeffIn.Read(ring).At(tapLegs, T, y)))
						})
				}))

			tapIn := a.Have(
				"the tap is one of the m + 1 legs",
				"m ∈ {j:num | j < m + 1}",
				ByArith())
			forgetTap := a.Have(
				"c·T comes from c·U by one integral map at the tap, which sums its labels",
				"site_restriction(«integers», "+
					"    {j:num | j < m + 1}, "+
					"    site_scale(field_ring(K), c, T), "+
					"    site_scale(field_ring(K), c, U))",
				Derive(func(stage *Argument) {
					oneIntegral := stage.Have(
						"one is integral",
						"K.one ∈ «integral»",
						ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation), comm_ring.OneIn.Read(ring)))
					stage.Show(
						"summing the labels of the tap is the map with every entry one",
						By(
							integralT,
							integralU,
							tapIn,
							untapped.offTap,
							oneIntegral,
							marginal,
							site_tensor.SiteScaleLabels,
							site_tensor.RestrictionAtSite.Read(integers).At(
								tapLegs,
								m,
								scaledT,
								scaledU,
								stage.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("λv u:(num → num). K.one"))))
				}))
			placedForget := a.Have(
				"placing the legs at their sites keeps the restriction",
				"site_restriction(«integers», "+
					"    image(«tapSites», {j:num | j < m + 1}), "+
					"    site_group(field_ring(K), site_scale(field_ring(K), c, T), «tapSites»), "+
					"    site_group(field_ring(K), site_scale(field_ring(K), c, U), «tapSites»))",
				By(
					forgetTap,
					index_placement.GroupRestriction.Read(integers).At(tapLegs, scaledT, scaledU, tapSites),
					At(index_placement.SameZeroGroupNonzero, integersRing, fieldRing),
					module_record.RestrictRingDef))

			someLeg := a.Have(
				"there is a leg, the tap",
				"{j:num | j < m + 1} ≠ ∅",
				BySets(tapIn))
			tappedBound := a.Have(
				"the placed c·T is an integral restriction of the placed c·U, "+
					"so the functional at the placed T is at most at the placed U",
				"p(site_group(field_ring(K), T, «tapSites»)) ≤ p(site_group(field_ring(K), U, «tapSites»))",
				By(
					functional,
					untapped.wider,
					nonzeroT,
					onU,
					nonzeroU,
					someLeg,
					untapped.placed,
					cIn,
					cNonzero,
					integralT,
					integralU,
					placedForget,
					At(tensor_functional.CommonMultipleRestrictionBound, K, ν, p, tapLegs, T, U, tapSites, c)))
			a.Show(
				"the bound read at T placed at its own sites",
				ByArith(tappedBound, untapped.sameT))
		})
	}),
})}

// TapsMonotone — let T be a nonzero tensor on m legs and g a value below q read off its labels.
// With the legs grouped at sites s of the plane, T with k taps of g is valued at least as T with
// j ≤ k of them. By induction on k: at k = j the two are one, and T with k + 1 taps is T with k taps
// and one more tap after them, of the value g reads off the choice cut at m
// (tensor_family.SiteTappedStep), which does not lower the value (TapMonotoneTensor) wherever it
// stands; it stands at its own site s(m + k).
var TapsMonotone = tapsMonotoneThm{family.Add(registry.ProofEntry{
	Name: "TapsMonotone",
	Key:  "prop_98a2fb8b69665576",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q j k:num. " +
			"∀T:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀s:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {i:num | i < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀i:num. i < m + k ⇒ s(i) ∈ vec_plane",
			"j ≤ k",
		},
		Conclusion: "p(site_group(field_ring(K), «tapped»(j), s)) ≤ " +
			"p(site_group(field_ring(K), «tapped»(k), s))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q, j, k *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		g *Arrow[Op[Nat], Nat],
		s *Arrow2[Nat, Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, below, inPlane, upTo Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		grows := a.Have(
			"from j taps on, each count of taps is valued at least as j of them",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"j ≤ n",
					"∀i:num. i < m + n ⇒ s(i) ∈ vec_plane",
				},
				Conclusion: "p(site_group(field_ring(K), «tapped»(j), s)) ≤ " +
					"p(site_group(field_ring(K), «tapped»(n), s))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"no tap: j is 0 as well",
					func(c *Argument) {
						given := c.Conjuncts(
							c.Assume(),
							"j is at most 0",
							"the legs of T stand in the plane")
						none := c.Have(
							"so j is 0",
							"j = 0",
							ByArith(given[0]))
						c.Show(
							"the two counts are one",
							none.Rw(),
							ByArith())
					})
				b.Step(
					"one tap more, on the leg m + n after the others",
					func(c *Argument, fewer Fact) {
						// The successor of n is written n + 1 from here on.
						c.Do(Simp(Fwd(nat_arith.Add1)))
						more := c.Conjuncts(
							c.Assume(),
							"j is at most n + 1",
							"the legs of T and of the n + 1 taps stand in the plane")
						c.Cases(c.TermAs[Bool]("j = n + 1"))
						c.When(
							"j is n + 1: the two counts are one",
							func(d *Argument, same Fact) {
								d.Show(
									"T with j taps is T with n + 1 taps",
									same.Rw(),
									ByArith())
							})
						c.Otherwise(
							"j ≤ n taps and one more after them",
							func(d *Argument, fewerTaps Fact) {
								legsAfter := d.TermAs[Set[Nat]]("{i:num | i < m + (n + 1)}")
								after := d.TermAs[SiteTensor[A, Nat]]("«tapped»(n + 1)")
								newSite := d.TermAs[Fun2[Nat, Nat, Real]]("λi:num. COND(i < m + n, s(i), s(m + n))")
								onTaps := d.Have(
									"T with n and with n + 1 taps are tensors on their legs, not zero with n",
									"site_tensor_on(field_ring(K), {i:num | i < m + n}, «tapped»(n)) ∧ "+
										"site_tensor_on(field_ring(K), {i:num | i < m + (n + 1)}, «tapped»(n + 1)) ∧ "+
										"site_nonzero(field_ring(K), «tapped»(n))",
									By(
										isField,
										below,
										nonzeroT,
										onT,
										At(tensor_family.TappedTensorOn, K, m, q, n, T, g),
										At(tensor_family.TappedTensorOn, K, m, q, d.TermAs[Nat]("n + 1"), T, g),
										At(tensor_family.TappedTensorNonzero, K, m, q, n, T, g)))
								readBelow := d.Have(
									"where T with n taps does not vanish, g at the cut choice lies below q",
									"∀y:(num → num → num). «tapped»(n).coeff(y) ≠ K.zero ⇒ g(label_cut(m, y)) < q",
									By(below))
								step := d.Have(
									"T with n + 1 taps is T with n taps and one more tap at m + n, of g at the cut choice",
									"«tapped»(n + 1) = "+
										"site_tapped(field_ring(K), m + n, q, 1, «tapped»(n), λy:(num → num → num). g(label_cut(m, y)))",
									By(At(tensor_family.SiteTappedStep, K, m, q, n, T, g)))
								legsPlane := d.Have(
									"the legs of T with n taps and the new tap stand in the plane",
									"(∀i:num. i < m + n ⇒ s(i) ∈ vec_plane) ∧ s(m + n) ∈ vec_plane",
									ByArith(more[1]))
								oneMore := d.Have(
									"so the last tap does not lower the value, standing at s(m + n)",
									"p(site_group(field_ring(K), «tapped»(n), s)) ≤ "+
										"p(site_group(field_ring(K), «tapped»(n + 1), λi:num. COND(i < m + n, s(i), s(m + n))))",
									step.Rw(),
									By(
										readBelow,
										legsPlane,
										onTaps,
										functional,
										At(
											TapMonotoneTensor,
											K,
											ν,
											p,
											d.TermAs[Nat]("m + n"),
											q,
											d.TermAs[SiteTensor[A, Nat]]("«tapped»(n)"),
											s,
											d.TermAs[Fun[Op[Nat], Nat]]("λy:(num → num → num). g(label_cut(m, y))"),
											d.TermAs[Fun[Nat, Real]]("s(m + n)"))))
								agree := d.Have(
									"on the n + 1 legs those sites are s",
									"∀i:num. i ∈ {i:num | i < m + (n + 1)} ⇒ COND(i < m + n, s(i), s(m + n)) = s(i)",
									Derive(func(e *Argument) {
										e.FixAs[Nat]("i")
										leg := e.Assume()
										e.Cases(e.TermAs[Bool]("i < m + n"))
										e.When(
											"before the new leg the site is s(i)",
											func(f *Argument, before Fact) {
												f.Show(
													"the leg i keeps its site s(i)",
													By(before))
											})
										e.Otherwise(
											"the new leg is m + n itself",
											func(f *Argument, last Fact) {
												f.Show(
													"i is m + n",
													ByArith(last, leg))
											})
									}))
								regroup := d.Have(
									"so grouping at those sites is grouping at s",
									"site_group(field_ring(K), «tapped»(n + 1), λi:num. COND(i < m + n, s(i), s(m + n))) = "+
										"site_group(field_ring(K), «tapped»(n + 1), s)",
									By(
										agree,
										onTaps,
										At(index_placement.GroupCongruence, fieldRing, legsAfter, after, newSite, s),
										At(site_tensor.OnOutside, fieldRing, legsAfter, after)))
								earlier := d.Have(
									"by induction n taps are valued at least as j of them",
									"p(site_group(field_ring(K), «tapped»(j), s)) ≤ p(site_group(field_ring(K), «tapped»(n), s))",
									ByArith(fewerTaps, fewer, more[0], more[1]))
								d.Show(
									"the n + 1 taps are valued at least as j of them",
									ByArith(regroup, oneMore, earlier))
							})
					})
			}))
		a.Show(
			"at k taps",
			By(inPlane, upTo, At(grows, k)))
	}),
})}

// TapMovedOntoLast — let T be a nonzero tensor on m legs, g a value below q read off its labels,
// and n ≥ 2. T with n taps of g, its legs grouped at sites x of the plane, is valued at least as
// with its first tap, the leg m, moved onto the site x(m + n - 1) of its last. Leaving the leg m
// empty gives T on m + 1 legs with n - 1 taps of g, and the first tap is a copy of the last, both
// carrying the label of g. A copy standing at the site of the leg it copies leaves the value as it
// is (tensor_functional.CopiedIndexAtSite), an empty leg may stand anywhere
// (index_placement.GroupCongruence), and a copy standing anywhere does not lower the value
// (tensor_functional.CopiedIndexForget).
var TapMovedOntoLast = tapMovedOntoLastThm{family.Add(registry.ProofEntry{
	Name: "TapMovedOntoLast",
	Key:  "prop_a61695cf122ef081",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q n:num. " +
			"∀T:site_tensor(A, num). " +
			"∀g:((num → num → num) → num). " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀j:num. j < m + n ⇒ x(j) ∈ vec_plane",
			"2 ≤ n",
		},
		Conclusion: "p( " +
			"    site_group(field_ring(K), «tapped»(n), λj:num. COND(j = m, x(m + n - 1), x(j)))) ≤ " +
			"p(site_group(field_ring(K), «tapped»(n), x))",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// T on m + 1 legs, the leg m empty, with k taps of g at the indices m + 1 to m + k.
			{Name: "laterTaps", Text: "λk:num. site_tapped(field_ring(K), m + 1, q, k, T, g)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// With at least two taps, the first tap copies the last: T with n taps reads the tensor with
		// the leg m emptied and n - 1 taps after it where the two legs agree, and is zero elsewhere.
		firstCopiesLast := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(A). ∀m q n:num. ∀T:site_tensor(A, num). ∀g:((num → num → num) → num).",
			Hypotheses: []string{"2 ≤ n"},
			Conclusion: "∀w:(num → num → num). " +
				"    «tapped»(n).coeff(w) = " +
				"    COND(w(m) = w(m + n - 1), " +
				"        «laterTaps»(n - 1).coeff(λj:num. COND(j = m, λl:num. 0, w(j))), " +
				"        K.zero)",
		}, func(
			b *Argument,
			K *Expr[FieldOps[A]],
			m, q, n *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			g *Arrow[Op[Nat], Nat],
			twoTaps Fact,
		) {
			b.FixAs[Fun2[Nat, Nat, Nat]]("w")
			b.Do(Simp(
				Fwd(tensor_family.SiteTappedDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(tensor_family.LabelCutDef)))
			cutAgain := b.Have(
				"emptying the leg m of w and cutting at m + 1 cuts w at m",
				"(λj:num. COND(j < m + 1, COND(j = m, λl:num. 0, w(j)), λk:num. 0)) = «cut»(w)",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					c.Cases(c.TermAs[Bool]("j < m"))
					c.When(
						"below m both keep w",
						func(d *Argument, before Fact) {
							d.Show(
								"w(j) on both sides",
								ByArith(before))
						})
					c.Otherwise(
						"from m on both carry the empty label",
						func(d *Argument, after Fact) {
							d.Cases(d.TermAs[Bool]("j = m"))
							d.When(
								"the leg m is emptied",
								func(e *Argument, at Fact) {
									e.Show(
										"the empty label on both sides",
										ByArith(after, at))
								})
							d.Otherwise(
								"past m the cut empties the leg",
								func(e *Argument, past Fact) {
									e.Show(
										"the empty label on both sides",
										ByArith(after, past))
								})
						})
				}))
			b.Do(cutAgain.Rw())
			carries := b.Have(
				"the n taps carry g exactly when the first equals the last and the taps from m + 1 on carry g",
				"((∀i:num. i < n ⇒ w(m + i) = number_label(g(«cut»(w)))) ∧ "+
					"    (∀j:num. m + n ≤ j ⇒ w(j) = λl:num. 0)) ⇔ "+
					"w(m) = w(m + n - 1) ∧ "+
					"(∀i:num. "+
					"    i < n - 1 ⇒ COND(m + 1 + i = m, λl:num. 0, w(m + 1 + i)) = number_label(g(«cut»(w)))) ∧ "+
					"(∀j:num. m + 1 + (n - 1) ≤ j ⇒ COND(j = m, λl:num. 0, w(j)) = λl:num. 0)",
				Derive(func(c *Argument) {
					c.Iff()
					c.Forward(
						"the first and the last tap carry one label, and the others carry g",
						func(d *Argument, all Fact) {
							parts := d.Conjuncts(
								all,
								"the n taps carry g",
								"the empty label lies past them")
							d.Show(
								"the first tap equals the last, the later taps carry g and the empty label lies past them",
								SplitConjAll(
									Case(
										"the first tap and the last carry the label of g",
										ByArith(parts[0].At(d.TermAs[Nat]("0")), parts[0].At(d.TermAs[Nat]("n - 1")), twoTaps)),
									Case(
										"the tap m + 1 + i is the tap 1 + i",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("i")
											early := e.Assume()
											e.Show(
												"it carries g",
												ByArith(parts[0].At(e.TermAs[Nat]("1 + i")), early))
										})),
									Case(
										"past the taps the legs carry the empty label",
										Derive(func(e *Argument) {
											j := e.FixAs[Nat]("j")
											past := e.Assume()
											e.Show(
												"the empty label there",
												ByArith(parts[1].At(j), twoTaps, past))
										}))))
						})
					c.Backward(
						"the taps from m + 1 on carry g and the first is the last",
						func(d *Argument, copied Fact) {
							parts := d.Conjuncts(
								copied,
								"the first tap equals the last",
								"the taps from m + 1 on carry g",
								"the empty label lies past them")
							d.Show(
								"the n taps carry g and the empty label lies past them",
								SplitConj(
									Case(
										"each of the n taps carries g",
										Derive(func(e *Argument) {
											e.FixAs[Nat]("i")
											tap := e.Assume()
											e.Cases(e.TermAs[Bool]("i = 0"))
											e.When(
												"the first tap carries what the last carries",
												func(f *Argument, first Fact) {
													shift := f.Have(
														"the last tap is the tap m + 1 + (n - 2) of the later ones",
														"m + 1 + (n - 2) = m + n - 1 ∧ n - 2 < n - 1 ∧ m + 1 + (n - 2) ≠ m ∧ m + i = m",
														ByArith(twoTaps, first))
													f.Show(
														"so it carries g",
														By(parts[1].At(f.TermAs[Nat]("n - 2")), parts[0], shift))
												})
											e.Otherwise(
												"a later tap is the tap m + 1 + (i - 1)",
												func(f *Argument, later Fact) {
													shift := f.Have(
														"it is one of the later taps",
														"m + 1 + (i - 1) = m + i ∧ i - 1 < n - 1 ∧ m + 1 + (i - 1) ≠ m",
														ByArith(later, tap))
													f.Show(
														"so it carries g",
														By(parts[1].At(f.TermAs[Nat]("i - 1")), shift))
												})
										})),
									Case(
										"past the taps the legs carry the empty label",
										Derive(func(e *Argument) {
											j := e.FixAs[Nat]("j")
											past := e.Assume()
											e.Show(
												"the empty label there",
												ByArith(parts[2].At(j), twoTaps, past))
										}))))
						})
				}))
			b.Cases(b.TermAs[Bool](
				"(∀i:num. i < n ⇒ w(m + i) = number_label(g(«cut»(w)))) ∧ (∀j:num. m + n ≤ j ⇒ w(j) = λl:num. 0)"))
			b.When(
				"where the n taps carry g, both sides are T at the cut",
				func(c *Argument, all Fact) {
					c.Show(
						"the first tap is the last and the later taps carry g",
						By(carries, all))
				})
			b.Otherwise(
				"elsewhere both sides are zero",
				func(c *Argument, notAll Fact) {
					c.Cases(c.TermAs[Bool]("w(m) = w(m + n - 1)"))
					c.When(
						"the first tap is the last, so a later tap does not carry g",
						func(d *Argument, same Fact) {
							d.Show(
								"the later taps do not all carry g, so both sides are zero",
								By(carries, notAll, same))
						})
					c.Otherwise(
						"the first tap differs from the last",
						func(d *Argument, differ Fact) {
							d.Show(
								"the n taps do not all carry g and the first is no copy of the last, so both sides are zero",
								By(differ, notAll))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			m, q, n *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			g *Arrow[Op[Nat], Nat],
			x *Arrow2[Nat, Nat, Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			onT, nonzeroT, below, inPlane, twoTaps Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			legsOfT := a.TermAs[Set[Nat]]("{j:num | j < m}")
			legsWithEmpty := a.TermAs[Set[Nat]]("{j:num | j < m + 1}")
			legs := a.TermAs[Set[Nat]]("{j:num | j < m + n}")
			emptied := a.TermAs[SiteTensor[A, Nat]]("«laterTaps»(n - 1)")
			tapped := a.TermAs[SiteTensor[A, Nat]]("«tapped»(n)")
			moved := a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j = m, x(m + n - 1), x(j))")
			last := a.TermAs[Nat]("m + n - 1")

			segment := a.Have(
				"the legs below m lie among those below m + 1, and m is not one of them",
				"{j:num | j < m} ⊆ {j:num | j < m + 1} ∧ m ∉ {j:num | j < m}",
				BySets(
					nat_order.LessThanLessEqTrans,
					nat_order.LessEqAdd.At(m, a.TermAs[Nat]("1")),
					nat_order.LessThanIrrefl))
			finiteLegs := a.Have(
				"finitely many legs lie below m + 1",
				"finite({j:num | j < m + 1})",
				By(num_segment.FiniteBelowStrict))
			widerT := a.Have(
				"so T is a tensor on m + 1 legs, the leg m carrying the empty label alone",
				"site_tensor_on(field_ring(K), {j:num | j < m + 1}, T) ∧ T.labels(m) = {λl:num. 0}",
				By(
					segment,
					finiteLegs,
					onT,
					At(site_tensor.OnMono, fieldRing, legsOfT, legsWithEmpty, T),
					At(site_tensor.OnOutside, fieldRing, legsOfT, T, m)))
			taps := a.Have(
				"T with n taps, and T with the leg m empty and n - 1 taps "+
					"after it, are tensors on their legs, the second not zero",
				"site_tensor_on(field_ring(K), {j:num | j < m + 1 + (n - 1)}, «laterTaps»(n - 1)) ∧ "+
					"site_nonzero(field_ring(K), «laterTaps»(n - 1)) ∧ "+
					"site_tensor_on(field_ring(K), {j:num | j < m + n}, «tapped»(n))",
				By(
					isField,
					below,
					nonzeroT,
					widerT,
					onT,
					At(tensor_family.TappedTensorOn, K, a.TermAs[Nat]("m + 1"), q, a.TermAs[Nat]("n - 1"), T, g),
					At(tensor_family.TappedTensorNonzero, K, a.TermAs[Nat]("m + 1"), q, a.TermAs[Nat]("n - 1"), T, g),
					At(tensor_family.TappedTensorOn, K, m, q, n, T, g)))
			count := a.Have(
				"the legs below m + 1 + (n - 1) are those below m + n",
				"m + 1 + (n - 1) = m + n",
				ByArith(twoTaps))
			emptiedOn := a.Have(
				"so the tensor with the leg m empty lies on the legs below m + n",
				"site_tensor_on(field_ring(K), {j:num | j < m + n}, «laterTaps»(n - 1))",
				BySets(count, taps, num_segment.FiniteBelowStrict))
			labels := a.Have(
				"the leg m is empty, the first tap carries the q letters "+
					"as the last does, and every other leg keeps its labels",
				"«laterTaps»(n - 1).labels(m) = {λl:num. 0} ∧ "+
					"«tapped»(n).labels(m) = «laterTaps»(n - 1).labels(m + n - 1) ∧ "+
					"(∀j:num. j ≠ m ⇒ «tapped»(n).labels(j) = «laterTaps»(n - 1).labels(j))",
				ByArith(twoTaps, widerT, site_tensor.SiteLabelsDef))
			copies := a.Have(
				"the first tap copies the last: T with n taps reads the tensor "+
					"with the leg m emptied where the two agree, and is zero elsewhere",
				"∀w:(num → num → num). "+
					"    «tapped»(n).coeff(w) = "+
					"    COND(w(m) = w(m + n - 1), "+
					"        «laterTaps»(n - 1).coeff(λj:num. COND(j = m, λl:num. 0, w(j))), "+
					"        K.zero)",
				By(twoTaps, At(firstCopiesLast, K, m, q, n, T, g)))
			guards := a.Have(
				"the first tap m and the last m + n - 1 are two legs below m + n",
				"m ∈ {j:num | j < m + n} ∧ m + n - 1 ∈ {j:num | j < m + n} ∧ m + n - 1 ≠ m",
				ByArith(twoTaps))
			movedInPlane := a.Have(
				"every leg stands in the plane, before and after the move to the site of the last tap",
				"∀i:num. i ∈ {j:num | j < m + n} ⇒ COND(i = m, x(m + n - 1), x(i)) ∈ vec_plane ∧ x(i) ∈ vec_plane",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					leg := b.Assume()
					bounds := b.Have(
						"the leg i and the last tap lie below m + n",
						"i < m + n ∧ m + n - 1 < m + n",
						ByArith(twoTaps, leg))
					b.Cases(b.TermAs[Bool]("i = m"))
					b.When(
						"the first tap now stands at the site of the last",
						func(d *Argument, first Fact) {
							d.Show(
								"the site of the last tap is in the plane",
								By(inPlane, first, bounds))
						})
					b.Otherwise(
						"every other leg stands where it stood",
						func(d *Argument, other Fact) {
							d.Show(
								"x(i) is in the plane",
								By(other, inPlane, bounds))
						})
				}))
			sameSite := a.Have(
				"after the move the first tap and the last stand at one site",
				"COND(m = m, x(m + n - 1), x(m)) = COND(m + n - 1 = m, x(m + n - 1), x(m + n - 1))",
				By(guards))
			copyFact := a.Have(
				"the first tap m copies the last, m + n - 1, the leg m of the emptied tensor being empty",
				"index_copy(field_ring(K), {j:num | j < m + n}, «laterTaps»(n - 1), «tapped»(n), m, m + n - 1)",
				By(site_tensor.IndexCopyDef, guards, labels, copies))
			atItsSite := a.Have(
				"a copy at the site of the tap it copies leaves the value as it is",
				"p(site_group(field_ring(K), «tapped»(n), λj:num. COND(j = m, x(m + n - 1), x(j)))) = "+
					"p(site_group(field_ring(K), «laterTaps»(n - 1), λj:num. COND(j = m, x(m + n - 1), x(j))))",
				By(
					copyFact,
					sameSite,
					movedInPlane,
					taps,
					emptiedOn,
					functional,
					At(tensor_functional.CopiedIndexAtSite, K, ν, p, legs, emptied, tapped, m, last, moved)))
			emptyAnywhere := a.Have(
				"the leg m is empty, and off it the two placements agree",
				"(∀i:num. i ∉ {j:num | j ≠ m} ⇒ «laterTaps»(n - 1).labels(i) = {λl:num. 0}) ∧ "+
					"(∀i:num. i ∈ {j:num | j ≠ m} ⇒ COND(i = m, x(m + n - 1), x(i)) = x(i))",
				By(labels))
			regroup := a.Have(
				"so the tensor with the leg m empty groups alike at both placements",
				"site_group(field_ring(K), «laterTaps»(n - 1), λj:num. COND(j = m, x(m + n - 1), x(j))) = "+
					"site_group(field_ring(K), «laterTaps»(n - 1), x)",
				By(
					emptyAnywhere,
					At(
						index_placement.GroupCongruence,
						fieldRing,
						a.TermAs[Set[Nat]]("{j:num | j ≠ m}"),
						emptied,
						moved,
						x)))
			forgotten := a.Have(
				"and a copy standing anywhere does not lower the value",
				"p(site_group(field_ring(K), «laterTaps»(n - 1), x)) ≤ "+
					"p(site_group(field_ring(K), «tapped»(n), x))",
				By(
					copyFact,
					movedInPlane,
					taps,
					emptiedOn,
					functional,
					At(tensor_functional.CopiedIndexForget, K, ν, p, legs, emptied, tapped, m, last, x)))
			a.Show(
				"moving the first tap onto the last does not raise the value",
				ByArith(atItsSite, regroup, forgotten))
		})
	}),
})}
