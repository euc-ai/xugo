// site_truncate.go — the truncation of a tensor at a level: it commutes with
// setting two tensors side by side; it is the tensor itself where every leg
// is finite; the truncation at a lower level is the one at a higher level cut
// down to its labels, and is a tensor on J where the higher one is; a nonzero
// coefficient of a truncation is the tensor's; and every leg of a truncation
// has finitely many labels.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteTruncateJuxtapose — cutting the infinite legs at a positive level and
// setting two tensors side by side may be done in either order: the labels
// agree leg by leg, a leg below m being T's leg and one from m on U's. A
// choice of labels is kept by the truncation of the pair exactly when its part
// on T's legs is kept by T's truncation and its part on U's legs by U's, since
// T's legs from m on are read at the label of zero, which lies below every
// positive level. So both coefficients are the product of the two kept
// coefficients or zero, zero times a member of the field being zero.
var SiteTruncateJuxtapose = siteTruncateJuxtaposeThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateJuxtapose",
	Key:  "prop_6d9dd157319b2bdd",
	Reading: "From the level one on, truncation commutes with setting two tensors " +
		"side by side, for tensors on numbered legs whose coefficients lie in the field.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀m n:num. ∀T U:site_tensor(A, num).",
		Hypotheses: []string{
			"field_on(K)",
			"0 < n",
			"∀y:(num → num → num). T.coeff(y) ∈ K.carrier ∧ U.coeff(y) ∈ K.carrier",
		},
		Conclusion: "site_truncate(field_ring(K), n, site_juxtapose(field_ring(K), m, T, U)) = " +
			"site_juxtapose(field_ring(K), " +
			"    m, " +
			"    site_truncate(field_ring(K), n, T), " +
			"    site_truncate(field_ring(K), n, U))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		m, n *Expr[Nat],
		positive Fact,
		T, U *Expr[SiteTensor[A, Nat]],
		inK Fact,
	) {
		ring := field.RingOn.Read(isField)
		labels := a.Have(
			"the truncation of the pair and the pair of the truncations have the same labels on every leg",
			"∀j:num. "+
				"    site_truncate(field_ring(K), n, site_juxtapose(field_ring(K), m, T, U)).labels(j) = "+
				"    site_juxtapose(field_ring(K), "+
				"        m, "+
				"        site_truncate(field_ring(K), n, T), "+
				"        site_truncate(field_ring(K), n, U)).labels(j)",
			Derive(func(b *Argument) {
				b.Fix()
				b.Cases(b.Term("j < m"))
				b.When(
					"a leg below m is T's leg j, cut alike on both sides",
					Simp(Fwd(SiteTruncateDef), Fwd(SiteJuxtaposeDef), Fwd(site_tensor.SiteLabelsDef)),
					Refl())
				b.Otherwise(
					"a leg from m on is U's leg j - m, cut alike on both sides",
					Simp(Fwd(SiteTruncateDef), Fwd(SiteJuxtaposeDef), Fwd(site_tensor.SiteLabelsDef)),
					Refl())
			}))
		zeroLabel := a.Have(
			"the label of the number zero lies below the positive level n",
			"(λk:num. 0) ∈ number_labels(n)",
			By(positive, site_tensor.NumberLabelDef))
		zeroOrProduct := a.Have(
			"a product kept under two conditions is the product of the factors each kept under its own",
			Statement{
				Binders:    "∀p q:bool. ∀u v:A.",
				Hypotheses: []string{"u ∈ K.carrier", "v ∈ K.carrier"},
				Conclusion: "COND(p ∧ q, u * v, K.zero) = COND(p, u, K.zero) * COND(q, v, K.zero)",
			},
			By(
				comm_ring.MulLeftZeroOn.Read(ring),
				comm_ring.MulRightZeroOn.Read(ring),
				comm_ring.ZeroIn.Read(ring)))
		coefficients := a.Have(
			"the truncation of the pair and the pair of the truncations have the same coefficients",
			"∀y:(num → num → num). "+
				"    site_truncate(field_ring(K), n, site_juxtapose(field_ring(K), m, T, U)).coeff(y) = "+
				"    site_juxtapose(field_ring(K), "+
				"        m, "+
				"        site_truncate(field_ring(K), n, T), "+
				"        site_truncate(field_ring(K), n, U)).coeff(y)",
			Derive(func(b *Argument) {
				b.Fix()
				kept := b.Have(
					"y is kept by the truncation of the pair exactly when its part on "+
						"T's legs is kept by T's truncation and its part on U's legs by U's",
					"(∀j:num. finite(COND(j < m, T.labels(j), U.labels(j - m))) ∨ y(j) ∈ number_labels(n)) ⇔ "+
						"(∀j:num. finite(T.labels(j)) ∨ COND(j < m, y(j), λk:num. 0) ∈ number_labels(n)) ∧ "+
						"(∀j:num. finite(U.labels(j)) ∨ y(m + j) ∈ number_labels(n))",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"kept for the pair, each part is kept",
							func(d *Argument, keptPair Fact) {
								first := d.Have(
									"T's part is y's label on a leg below m and the label of zero from m on",
									"∀j:num. finite(T.labels(j)) ∨ COND(j < m, y(j), λk:num. 0) ∈ number_labels(n)",
									Derive(func(e *Argument) {
										j := e.FixAs[Nat]()
										e.Cases(e.Term("j < m"))
										e.When(
											"below m, T's leg j is the pair's leg j",
											func(f *Argument, below Fact) {
												f.Show(
													"the pair keeps y there",
													By(keptPair.At(j), below))
											})
										e.Otherwise(
											"from m on, the label of zero lies below n",
											func(f *Argument, notBelow Fact) {
												f.Show(
													"the label of zero is kept",
													By(notBelow, zeroLabel))
											})
									}))
								second := d.Have(
									"U's leg j is the pair's leg m + j",
									"∀j:num. finite(U.labels(j)) ∨ y(m + j) ∈ number_labels(n)",
									Derive(func(e *Argument) {
										e.Fix()
										shift := e.Have(
											"the leg m + j lies past m, and m + j - m = j",
											"¬(m + j < m) ∧ m + j - m = j",
											ByArith())
										e.Show(
											"the pair keeps y at its leg m + j",
											By(shift, keptPair.At(e.TermAs[Nat]("m + j"))))
									}))
								d.Show(
									"both parts are kept",
									By(first, second))
							})
						c.Backward(
							"each part kept, the pair keeps y",
							func(d *Argument, keptParts Fact) {
								parts := d.Conjuncts(
									keptParts,
									"T's part is kept",
									"U's part is kept")
								j := d.FixAs[Nat]()
								d.Cases(d.Term("j < m"))
								d.When(
									"below m, the pair's leg j is T's leg j",
									func(e *Argument, below Fact) {
										e.Show(
											"T keeps y there",
											By(parts[0].At(j), below))
									})
								d.Otherwise(
									"from m on, the pair's leg j is U's leg j - m",
									func(e *Argument, notBelow Fact) {
										back := e.Have(
											"adding m back to j - m gives j",
											"m + (j - m) = j",
											ByArith(notBelow))
										e.Show(
											"U keeps y at its leg j - m",
											By(Normalized, notBelow, back, parts[1].At(e.TermAs[Nat]("j - m"))))
									})
							})
					}))
				b.Show(
					"both coefficients are the product of the two kept coefficients, or zero",
					Simp(
						Fwd(SiteTruncateDef),
						Fwd(SiteJuxtaposeDef),
						Fwd(kept),
						Fwd(zeroOrProduct),
						Fwd(inK),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					Refl())
			}))
		a.Show(
			"tensors with the same labels and coefficients are equal",
			By(labels, coefficients, site_tensor.SiteTensorData.Ext))
	}),
})}

// SiteTruncateFinite — a tensor with finitely many labels on every leg is
// its own truncation at every level: the truncation cuts only the infinite
// legs and keeps a coefficient unless some infinite leg reads a label past
// the level, so with no infinite leg it keeps every label and every
// coefficient.
var SiteTruncateFinite = siteTruncateFiniteThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateFinite",
	Key:  "prop_c8d1f9f5726d9b68",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀n:num. ∀T:site_tensor(A, num).",
		Hypotheses: []string{"∀j:num. finite(T.labels(j))"},
		Conclusion: "site_truncate(R, n, T) = T",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		n *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		finiteLegs Fact,
	) {
		a.Show(
			"with no infinite leg the truncation keeps every label and every coefficient",
			By(finiteLegs, SiteTruncateDef, site_tensor.SiteTensorData.Ext))
	}),
})}

// SiteTruncateCut — the truncation at a lower level is the truncation at a
// higher level cut down to its own labels: an infinite leg keeps the labels
// of the numbers below each level, fewer below the lower one, and on a choice
// of the lower labels each infinite leg reads a number below both levels, so
// both truncations keep T's coefficient there.
var SiteTruncateCut = siteTruncateCutThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateCut",
	Key:  "prop_cd5e3ab1dfa3b996",
	Reading: "Truncating at a lower level keeps fewer labels on each infinite leg " +
		"and, on the labels it keeps, the coefficients of the truncation at a higher level.",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀n m:num. ∀T:site_tensor(A, num).",
		Hypotheses: []string{"n ≤ m"},
		Conclusion: "(∀j:num. site_truncate(R, n, T).labels(j) ⊆ site_truncate(R, m, T).labels(j)) ∧ " +
			"(∀y:(num → num → num). " +
			"    (∀j:num. y(j) ∈ site_truncate(R, n, T).labels(j)) ⇒ " +
			"    site_truncate(R, n, T).coeff(y) = site_truncate(R, m, T).coeff(y))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		n, m *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		lower Fact,
	) {
		below := a.Have(
			"a number below n is below m",
			"∀i:num. i < n ⇒ i < m",
			ByArith(lower))
		fewer := a.Have(
			"so the labels of the numbers below n are among those below m",
			"number_labels(n) ⊆ number_labels(m)",
			BySets(below, site_tensor.NumberLabelsDef))
		labels := a.Have(
			"each leg of the truncation at n keeps among the labels of the truncation at m",
			"∀j:num. site_truncate(R, n, T).labels(j) ⊆ site_truncate(R, m, T).labels(j)",
			Simp(Fwd(SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
			Derive(func(b *Argument) {
				b.Fix()
				b.Cases(b.Term("finite(T.labels(j))"))
				b.When(
					"a leg with finitely many labels is kept whole at both levels",
					func(c *Argument, finiteLeg Fact) {
						c.Show(
							"the same labels",
							By(finiteLeg, set_order.SubsetRefl))
					})
				b.Otherwise(
					"an infinite leg keeps the labels of the numbers below each level",
					func(c *Argument, infinite Fact) {
						cut := c.Have(
							"fewer numbers, fewer labels",
							"T.labels(j) ∩ number_labels(n) ⊆ T.labels(j) ∩ number_labels(m)",
							BySets(fewer))
						c.Show(
							"so the labels at n are among those at m",
							By(infinite, cut))
					})
			}))
		coefficients := a.Have(
			"on a choice of the labels at n both truncations keep T's coefficient",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"∀j:num. y(j) ∈ site_truncate(R, n, T).labels(j)",
				},
				Conclusion: "site_truncate(R, n, T).coeff(y) = site_truncate(R, m, T).coeff(y)",
			},
			Simp(Fwd(SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)),
			Derive(func(b *Argument) {
				b.Fix()
				within := b.Assume()
				low := b.Have(
					"on an infinite leg y reads a label of T of a number below n",
					"∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ T.labels(j) ∩ number_labels(n)",
					By(within))
				both := b.Have(
					"so the label of a number below n and below m",
					"∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ number_labels(n) ∧ y(j) ∈ number_labels(m)",
					BySets(low, fewer))
				b.Show(
					"both truncations keep T's coefficient at y",
					By(both))
			}))
		a.Show(
			"both halves",
			By(labels, coefficients))
	}),
})}

// SiteTruncateOnBelow — below a level at which the truncation of T is a
// tensor on J, every truncation of T is one, when the infinite legs of T lie
// in J: off J the legs are finite and kept whole, a leg keeps fewer labels
// at the lower level, on a choice of these the coefficient is the one at the
// higher level, and a nonzero coefficient at the lower level is one at the
// higher level, which sits on its labels.
var SiteTruncateOnBelow = siteTruncateOnBelowThm{family.Add(registry.ProofEntry{
	Name:    "SiteTruncateOnBelow",
	Key:     "prop_43192ba183a96942",
	Reading: "Lowering the level keeps the truncation a tensor on J, once the infinite legs lie in J.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(num). ∀k N:num. ∀T:site_tensor(A, num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, site_truncate(R, N, T))",
			"∀j:num. ¬finite(T.labels(j)) ⇒ j ∈ J",
			"k ≤ N",
		},
		Conclusion: "site_tensor_on(R, J, site_truncate(R, k, T))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[Nat]],
		k, N *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		onN, infiniteIn, lower Fact,
	) {
		atK := a.TermAs[SiteTensor[A, Nat]]("site_truncate(R, k, T)")
		atN := a.TermAs[SiteTensor[A, Nat]]("site_truncate(R, N, T)")
		fewerLabels := a.Have(
			"each leg of the truncation at k keeps among the labels of the truncation at N",
			"∀j:num. site_truncate(R, k, T).labels(j) ⊆ site_truncate(R, N, T).labels(j)",
			By(lower, At(SiteTruncateCut, R, k, N, T)))
		sameCoeffs := a.Have(
			"and on a choice of them its coefficient is the one at N",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"∀j:num. y(j) ∈ site_truncate(R, k, T).labels(j)",
				},
				Conclusion: "site_truncate(R, k, T).coeff(y) = site_truncate(R, N, T).coeff(y)",
			},
			By(lower, At(SiteTruncateCut, R, k, N, T)))
		outsideN := a.Have(
			"off J the truncation at N has the one label",
			"∀j:num. j ∉ J ⇒ site_truncate(R, N, T).labels(j) = {λl:num. 0}",
			By(onN, site_tensor.OnOutside))
		outside := a.Have(
			"off J a leg has finitely many labels and is kept "+
				"whole, so the truncation at k has the one label too",
			"∀j:num. j ∉ J ⇒ site_truncate(R, k, T).labels(j) = {λl:num. 0}",
			By(onN, infiniteIn, site_tensor.OnOutside, SiteTruncateDef))
		choices := a.Have(
			"where a tensor has the one label off J, its choices on J are the families of its labels",
			Statement{
				Binders:    "∀V:site_tensor(A, num).",
				Hypotheses: []string{"∀j:num. j ∉ J ⇒ V.labels(j) = {λl:num. 0}"},
				Conclusion: "∀y:(num → num → num). " +
					"    y ∈ indexed_functions(J, λi:num. λl:num. 0, V.labels) ⇔ (∀j:num. y(j) ∈ V.labels(j))",
			},
			Derive(func(b *Argument) {
				b.Fix()
				one := b.Assume()
				b.Fix()
				b.Iff()
				b.Forward(
					"a choice reads V's labels on J and λl. 0, the one label, off J",
					func(c *Argument, choice Fact) {
						c.Fix()
						c.Cases(c.Term("j ∈ J"))
						c.When(
							"on J by the choice",
							func(d *Argument, in Fact) {
								d.Show(
									"y reads a label of V there",
									By(choice, in, indexed_functions.IndexedFunctionsCoordinate))
							})
						c.Otherwise(
							"off J the choice reads λk. 0",
							func(d *Argument, out Fact) {
								zero := d.Have(
									"y reads λk. 0 there, and the one label of V there is λk. 0",
									"y(j) = (λl:num. 0) ∧ V.labels(j) = {λl:num. 0}",
									By(out, one, choice, indexed_functions.IndexedFunctionsInactive))
								d.Show(
									"so y reads that label",
									By(zero, set_basic.InSing))
							})
					})
				b.Backward(
					"a family of V's labels reads the one label λk. 0 off J, so it is a choice",
					func(c *Argument, labelled Fact) {
						c.Show(
							"by the definition of the choices",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(labelled, one))
					})
			}))
		below := a.Have(
			"a number below k is below N",
			"∀i:num. i < k ⇒ i < N",
			ByArith(lower))
		fewerNumbers := a.Have(
			"so the labels of the numbers below k are among those below N",
			"number_labels(k) ⊆ number_labels(N)",
			BySets(below, site_tensor.NumberLabelsDef))
		support := a.Have(
			"a nonzero coefficient of the truncation at k sits on its labels",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"site_truncate(R, k, T).coeff(y) ≠ R.zero",
				},
				Conclusion: "∀j:num. y(j) ∈ site_truncate(R, k, T).labels(j)",
			},
			Derive(func(b *Argument) {
				b.Fix()
				nonzero := b.Assume()
				kept := b.Have(
					"y reads numbers below k on the infinite legs, and T's coefficient at y is not zero",
					"(∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ number_labels(k)) ∧ T.coeff(y) ≠ R.zero",
					By(nonzero, SiteTruncateDef, site_tensor.SiteCoeffDef))
				belowN := b.Have(
					"so it reads numbers below N there",
					"∀j:num. ¬finite(T.labels(j)) ⇒ y(j) ∈ number_labels(N)",
					BySets(kept, fewerNumbers))
				keptAtN := b.Have(
					"and the truncation at N keeps T's coefficient at y",
					"site_truncate(R, N, T).coeff(y) = T.coeff(y)",
					By(belowN, SiteTruncateDef, site_tensor.SiteCoeffDef))
				onLabelsN := b.Have(
					"a nonzero coefficient of the tensor on J at N sits on its labels",
					"∀j:num. y(j) ∈ site_truncate(R, N, T).labels(j)",
					By(keptAtN, kept, onN, site_tensor.NonzeroAtLabels))
				j := b.FixAs[Nat]()
				b.Cases(b.Term("finite(T.labels(j))"))
				b.When(
					"a finite leg has the same labels at k and at N",
					func(c *Argument, finiteLeg Fact) {
						c.Show(
							"y reads one of them",
							By(finiteLeg, onLabelsN.At(j), SiteTruncateDef, site_tensor.SiteLabelsDef))
					})
				b.Otherwise(
					"on an infinite leg y reads a label of T of a number below N, and below k",
					func(c *Argument, infinite Fact) {
						both := c.Have(
							"a label of T of a number below N, which is below k",
							"y(j) ∈ T.labels(j) ∩ number_labels(N) ∧ y(j) ∈ number_labels(k)",
							By(infinite, onLabelsN.At(j), kept, SiteTruncateDef, site_tensor.SiteLabelsDef))
						low := c.Have(
							"so a label of T of a number below k",
							"y(j) ∈ T.labels(j) ∩ number_labels(k)",
							BySets(both))
						c.Show(
							"which the truncation at k keeps",
							By(infinite, low, SiteTruncateDef, site_tensor.SiteLabelsDef))
					})
			}))
		inCarrier := a.Have(
			"on a choice of its labels the coefficient is the one at N, which lies in the carrier",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(J, λi:num. λl:num. 0, site_truncate(R, k, T).labels)",
				},
				Conclusion: "site_truncate(R, k, T).coeff(y) ∈ R.carrier",
			},
			Derive(func(b *Argument) {
				b.Fix()
				choice := b.Assume()
				within := b.Have(
					"y reads the labels at k",
					"∀j:num. y(j) ∈ site_truncate(R, k, T).labels(j)",
					By(choice, outside, choices.At(atK)))
				withinN := b.Have(
					"so those at N",
					"∀j:num. y(j) ∈ site_truncate(R, N, T).labels(j)",
					By(within, fewerLabels, set_basic.SubsetDef))
				choiceN := b.Have(
					"so y is a choice of the labels at N",
					"y ∈ indexed_functions(J, λi:num. λl:num. 0, site_truncate(R, N, T).labels)",
					By(withinN, outsideN, choices.At(atN)))
				b.Show(
					"where the tensor on J has its coefficient in the carrier",
					By(choiceN, within, sameCoeffs, onN, site_tensor.OnChoiceCoeff))
			}))
		zeroOff := a.Have(
			"off the choices of its labels the coefficient is zero",
			Statement{
				Binders: "∀y:(num → num → num).",
				Hypotheses: []string{
					"y ∉ indexed_functions(J, λi:num. λl:num. 0, site_truncate(R, k, T).labels)",
				},
				Conclusion: "site_truncate(R, k, T).coeff(y) = R.zero",
			},
			Derive(func(b *Argument) {
				b.Fix()
				off := b.Assume()
				leaves := b.Have(
					"y leaves the labels at k",
					"¬(∀j:num. y(j) ∈ site_truncate(R, k, T).labels(j))",
					By(off, outside, choices.At(atK)))
				b.Show(
					"where the coefficient does not sit",
					By(leaves, support))
			}))
		a.Show(
			"so the truncation at k is a tensor on J",
			Simp(Fwd(site_tensor.SiteTensorOnDef)),
			By(
				site_tensor.OnFinite.Read(onN),
				At(SiteTruncateLabelsFinite, R, k, T),
				outside,
				inCarrier,
				zeroOff))
	}),
})}

// SiteTruncateCoeff — where a truncation of T is not zero it keeps T's coefficient: it keeps T's
// coefficient at a choice of labels or puts zero there.
var SiteTruncateCoeff = siteTruncateCoeffThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateCoeff",
	Key:  "prop_6133c12a774a83ea",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀n:num. ∀T:site_tensor(A, num). ∀y:(num → num → num).",
		Hypotheses: []string{"site_truncate(R, n, T).coeff(y) ≠ R.zero"},
		Conclusion: "site_truncate(R, n, T).coeff(y) = T.coeff(y) ∧ T.coeff(y) ≠ R.zero",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		n *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		y *Arrow2[Nat, Nat, Nat],
		nonzero Fact,
	) {
		a.Show(
			"the truncation keeps T's coefficient at y or puts zero there",
			By(nonzero, SiteTruncateDef, site_tensor.SiteCoeffDef))
	}),
})}

// SiteTruncateLabelsFinite — every leg of a truncation has finitely many labels: a finite leg
// is kept whole, and an infinite one keeps its labels among the labels of the numbers below the
// level, which are finitely many.
var SiteTruncateLabelsFinite = siteTruncateLabelsFiniteThm{family.Add(registry.ProofEntry{
	Name: "SiteTruncateLabelsFinite",
	Key:  "prop_62316e0e62ce042f",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀n:num. ∀T:site_tensor(A, num).",
		Conclusion: "∀j:num. finite(site_truncate(R, n, T).labels(j))",
	}, func(a *Argument, R *Expr[RingOps[A]], n *Expr[Nat], T *Expr[SiteTensor[A, Nat]]) {
		a.Show(
			"leg by leg",
			Simp(Fwd(SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
			Derive(func(b *Argument) {
				b.Fix()
				b.Cases(b.Term("finite(T.labels(j))"))
				b.When(
					"a finite leg keeps its labels",
					func(c *Argument, finiteLeg Fact) {
						c.Show(
							"which are finitely many",
							By(finiteLeg))
					})
				b.Otherwise(
					"an infinite leg keeps those of the numbers below n",
					func(c *Argument, infinite Fact) {
						few := c.Have(
							"which are finitely many, the labels of the numbers below n being so",
							"finite(T.labels(j) ∩ number_labels(n))",
							BySets(
								site_tensor.NumberLabelsCard.At(n),
								At(
									finite_set.FiniteSubset,
									c.TermAs[Set[Fun[Nat, Nat]]]("T.labels(j) ∩ number_labels(n)"),
									c.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)"))))
						c.Show(
							"so the cut leg has finitely many labels",
							By(few, infinite))
					})
			}))
	}),
})}
