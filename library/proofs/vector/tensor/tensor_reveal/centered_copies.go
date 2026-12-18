// centered_copies.go — copying an already decoded signal leaves the price unchanged: the original
// and the copied labels relabel each other at every site, so their label tensors restrict to each
// other.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CenteredCopies — appending an already decoded signal preserves price. The
// original and copied labels determine each other at each site, so the two
// local relabelings preserve coefficients on admissible index tuples.
var CenteredCopies = centeredCopiesThm{family.Add(registry.ProofEntry{
	Name: "CenteredCopies",
	Key:  "prop_687c80fe37c2c465",
	Reading: "Adding copies of a signal at finitely many sites " +
		"where the centered labels already decode it preserves the price.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀H:(site_tensor(A, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀z:(num → B). " +
			"∀T:set(num → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, vec_plane, H)",
			"centered_labels(E, V)",
			"finite(T)",
			"T ⊆ vec_plane",
			"decodes_signal(E, V, z, T)",
		},
		Conclusion: "signal_price(R, H, E, signal_copy(E, V, z, T)) = signal_price(R, H, E, V)",
		Abbrev: Abbrev{
			{Name: "padded", Text: "λs:(num → real). λk:num. 0"},
			{Name: "tupleMap", Text: "λy:((num → real) → num → num). λx:(num → real). " +
				"    COND(x ∈ J, φ(x, y(x)), λk:num. 0)"},
			{Name: "realized", Text: "λy:((num → real) → num → num). " +
				"λL:((num → real) → num → num → num). " +
				"∃e:num. " +
				"    e ∈ E ∧ (∀x:(num → real). y(x) = L(x, e))"},
			{Name: "originalChoices", Text: "indexed_functions(J, «padded», λx:(num → real). image(L(x), E))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		mapFromRows := ctx.Lemma(Statement{
			Binders: "∀E:set(num). ∀L K:((num → real) → num → num → num).",
			Hypotheses: []string{
				"∀x:(num → real). ∀e f:num. e ∈ E ∧ f ∈ E ∧ L(x, e) = L(x, f) ⇒ K(x, e) = K(x, f)",
			},
			Conclusion: "∃φ:((num → real) → (num → num) → num → num). ∀x:(num → real). ∀e:num. " +
				"    e ∈ E ⇒ φ(x, L(x, e)) = K(x, e)",
		}, func(
			a *Argument,
			E *Expr[Set[Nat]],
			L, K *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
			respects Fact,
		) {
			a.Take(a.Term("λx:(num → real). λu:(num → num). K(x, inverse_on(E, L(x), u))"))
			x := a.FixAs[Fun[Nat, Real]]()
			e := a.FixAs[Nat]()
			inE := a.Assume()
			column := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("L(x)")
			label := a.TermAs[Fun[Nat, Nat]]("L(x, e)")
			representative := a.TermAs[Nat]("inverse_on(E, L(x), L(x, e))")
			inImage := a.Have(
				"the original row supplies the label",
				"L(x, e) ∈ image(L(x), E)",
				BySets(inE))
			a.Show(
				"the chosen row supplies the same label and hence the same relabeling",
				By(
					inImage,
					inE,
					respects.At(x, representative, e),
					functions.InverseOnIn.At(E, column, label),
					functions.InverseOnRight.At(E, column, label)))
		})

		localTransport := ctx.Lemma(Statement{
			Binders: "∀E:set(num). " +
				"∀L K:((num → real) → num → num → num). " +
				"∀φ ψ:((num → real) → (num → num) → num → num).",
			Hypotheses: []string{
				"∀x:(num → real). ∀e:num. e ∈ E ⇒ φ(x, L(x, e)) = K(x, e)",
				"∀x:(num → real). ∀e:num. e ∈ E ⇒ ψ(x, K(x, e)) = L(x, e)",
			},
			Conclusion: "∀x:(num → real). ∀u:(num → num). " +
				"    u ∈ image(L(x), E) ⇒ " +
				"    φ(x, u) ∈ image(K(x), E) ∧ (∀e:num. e ∈ E ⇒ (φ(x, u) = K(x, e) ⇔ u = L(x, e)))",
		}, func(
			a *Argument,
			E *Expr[Set[Nat]],
			L, K *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
			φ, ψ *Expr[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]],
			forwardRows, reverseRows Fact,
		) {
			x := a.FixAs[Fun[Nat, Real]]()
			a.FixAs[Fun[Nat, Nat]]()
			label := a.Assume()
			d, row := a.ObtainAs[Nat](
				"choose a row realizing the label",
				"∃d:num. d ∈ E ∧ u = L(x, d)",
				BySets(label))
			parts := a.Conjuncts(
				row,
				"the representative belongs to E",
				"the representative carries the original label")
			inE, matches := parts[0], parts[1]
			image := a.Have(
				"the map sends the label to the same row of K",
				"φ(x, u) = K(x, d)",
				By(Normalized, inE, matches, forwardRows.At(x, d)))
			a.Show(
				"the image is a label of K and the rowwise label tests are equivalent",
				SplitConj(
					Case(
						"the representative also witnesses membership on the image side",
						BySets(inE, image)),
					Case(
						"the forward and reverse maps transfer equality with each row",
						Derive(func(b *Argument) {
							e := b.FixAs[Nat]()
							rowIn := b.Assume()
							b.Iff()
							b.Forward(
								"apply the reverse map to the equal image labels",
								func(c *Argument, same Fact) {
									c.Show(
										"the original labels coincide",
										By(matches, image, same, rowIn, inE, reverseRows.At(x, d), reverseRows.At(x, e)))
								})
							b.Backward(
								"apply the forward map to the equal original labels",
								func(c *Argument, same Fact) {
									c.Show(
										"the image labels coincide",
										By(Normalized, same, rowIn, forwardRows.At(x, e)))
								})
						})),
				))
		})

		relabelRestriction := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(num → real). " +
				"∀E:set(num). " +
				"∀L K:((num → real) → num → num → num). " +
				"∀φ ψ:((num → real) → (num → num) → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, label_tensor(R, E, L))",
				"site_tensor_on(R, J, label_tensor(R, E, K))",
				"∀x:(num → real). ∀e:num. e ∈ E ⇒ φ(x, L(x, e)) = K(x, e)",
				"∀x:(num → real). ∀e:num. e ∈ E ⇒ ψ(x, K(x, e)) = L(x, e)",
				"∀x:(num → real). ∀e:num. x ∉ J ∧ e ∈ E ⇒ L(x, e) = (λk:num. 0) ∧ K(x, e) = λk:num. 0",
			},
			Conclusion: "site_restriction(R, J, label_tensor(R, E, L), label_tensor(R, E, K))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[Fun[Nat, Real]]],
			E *Expr[Set[Nat]],
			L, K *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
			φ, ψ *Expr[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]],
			onL, onK, forwardRows, reverseRows, pads Fact,
		) {
			transport := a.Have(
				"on the image of each column the map preserves rowwise label tests",
				Statement{
					Binders:    "∀x:(num → real). ∀u:(num → num).",
					Hypotheses: []string{"u ∈ image(L(x), E)"},
					Conclusion: "φ(x, u) ∈ image(K(x), E) ∧ (∀e:num. e ∈ E ⇒ (φ(x, u) = K(x, e) ⇔ u = L(x, e)))",
				},
				By(forwardRows, reverseRows, At(localTransport, E, L, K, φ, ψ)))
			labels := a.Have(
				"the forward map sends source labels to target labels",
				Statement{
					Binders:    "∀x:(num → real). ∀u:(num → num).",
					Hypotheses: []string{"x ∈ J", "u ∈ label_tensor(R, E, L).labels(x)"},
					Conclusion: "φ(x, u) ∈ label_tensor(R, E, K).labels(x)",
				},
				Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteLabelsDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					u := b.FixAs[Fun[Nat, Nat]]()
					source := b.Assume()
					b.Show(
						"read the label membership in the target image",
						By(source, transport.At(x, u)))
				}))
			coefficients := a.Have(
				"the indicator coefficients agree after transporting the tuple",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(J, «padded», label_tensor(R, E, L).labels)"},
					Conclusion: "label_tensor(R, E, L).coeff(y) = label_tensor(R, E, K).coeff(«tupleMap»(y))",
				},
				Simp(Fwd(LabelTensorDef), Fwd(site_tensor.SiteLabelsDef), Fwd(site_tensor.SiteCoeffDef)),
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]()
					choice := b.Assume()
					zero := b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("«padded»")
					local := b.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("λx:(num → real). image(L(x), E)")
					sameRows := b.Have(
						"each row matches the source tuple exactly where it matches the transported tuple",
						"∀e:num. e ∈ E ⇒ ∀x:(num → real). y(x) = L(x, e) ⇔ «tupleMap»(y, x) = K(x, e)",
						Derive(func(c *Argument) {
							e := c.FixAs[Nat]()
							inE := c.Assume()
							x := c.FixAs[Fun[Nat, Real]]()
							c.Cases(c.Term("x ∈ J"))
							c.When(
								"at a site of J the local map preserves the test",
								func(d *Argument, active Fact) {
									label := d.Have(
										"the tuple selects a label from this column",
										"y(x) ∈ image(L(x), E)",
										By(active, choice, indexed_functions.IndexedFunctionsCoordinate.At(J, zero, local, x, y)))
									match := d.Have(
										"the original and image labels match the same row",
										"φ(x, y(x)) = K(x, e) ⇔ y(x) = L(x, e)",
										By(inE, label, transport.At(x, d.TermAs[Fun[Nat, Nat]]("y(x)"))))
									d.Show(
										"the tuple map uses the corresponding label at this site",
										By(Normalized, active, match))
								})
							c.Otherwise(
								"off J both rows and both tuples are padded with zero",
								func(d *Argument, inactive Fact) {
									padding := d.Have(
										"the source choice is zero at this site",
										"y(x) = λk:num. 0",
										By(inactive, choice, indexed_functions.IndexedFunctionsInactive.At(J, zero, local, x, y)))
									d.Show(
										"both tests hold at this site",
										By(Normalized, inactive, padding, inE, pads.At(x, e)))
								})
						}))
					realized := b.Have(
						"a row exists realizing the source tuple exactly when one realizes the image",
						"«realized»(y, L) ⇔ «realized»(«tupleMap»(y), K)",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"reuse the row realizing the source tuple",
								func(d *Argument, exists Fact) {
									e, row := d.UnpackAs[Nat](exists)
									parts := d.Conjuncts(
										row,
										"the row lies in E",
										"the row matches the source")
									inE, matches := parts[0], parts[1]
									d.Take(e)
									d.Show(
										"the same row realizes the transported tuple",
										SplitConj(
											Case(
												"this row belongs to E",
												By(inE)),
											Case(
												"the source matches transfer at each site",
												d.ForEach(func(x *Expr[Fun[Nat, Real]]) Action {
													return By(inE, matches.At(x), sameRows.At(e, x))
												})),
										))
								})
							c.Backward(
								"reuse the row realizing the transported tuple",
								func(d *Argument, exists Fact) {
									e, row := d.UnpackAs[Nat](exists)
									parts := d.Conjuncts(
										row,
										"the row lies in E",
										"the row matches the image")
									inE, matches := parts[0], parts[1]
									d.Take(e)
									d.Show(
										"the same row realizes the source tuple",
										SplitConj(
											Case(
												"this row belongs to E",
												By(inE)),
											Case(
												"the image matches transfer at each site",
												d.ForEach(func(x *Expr[Fun[Nat, Real]]) Action {
													return By(inE, matches.At(x), sameRows.At(e, x))
												})),
										))
								})
						}))
					b.Show(
						"both coefficients test whether a realizing row exists",
						By(realized))
				}))
			a.Show(
				"the coefficient-preserving local map gives a site restriction",
				By(
					onL,
					onK,
					labels,
					coefficients,
					site_tensor.RestrictionByLabelMap.Read(R).At(
						J, a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, L)"),
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, K)"), φ)))
		})

		planePoints := ctx.Lemma("∃a b:(num → real). a ∈ vec_plane ∧ b ∈ vec_plane ∧ a ≠ b",
			func(a *Argument) {
				a.Take(a.Term("digit_axis(&0)"))
				a.Take(a.Term("digit_axis(&1)"))
				a.Show(
					"the origin and the first axis point differ at coordinate zero",
					SplitConjAll(
						Case(
							"the origin is padded with zero",
							Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef), Fwd(DigitAxisDef)),
							BySets()),
						Case(
							"the first axis point is zero from index two onward",
							Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef), Fwd(DigitAxisDef)),
							Derive(func(b *Argument) {
								padded := b.Have(
									"every index from two onward misses the first entry",
									"∀i:num. 2 ≤ i ⇒ COND(i = 0, &1, &0) = &0",
									Derive(func(c *Argument) {
										c.FixAs[Nat]()
										late := c.Assume()
										notFirst := c.Have(
											"this index is nonzero",
											"i ≠ 0",
											ByArith(late))
										c.Show(
											"the axis point has entry zero here",
											By(notFirst))
									}))
								b.Show(
									"the first axis point has the required padding",
									BySets(padded))
							})),
						Case(
							"the two first entries are distinct",
							Derive(func(b *Argument) {
								equal := b.SupposeNot()
								atZero := b.Have(
									"equal points agree at index zero",
									"digit_axis(&0, 0) = digit_axis(&1, 0)",
									By(Normalized, equal))
								zero := b.TermAs[Real]("&0")
								one := b.TermAs[Real]("&1")
								impossible := b.Have(
									"the first entries would equate zero and one",
									"&0 = &1",
									By(Normalized, atZero, DigitAxisDef.At(zero), DigitAxisDef.At(one)))
								b.Show(
									"zero and one are distinct reals",
									ByArith(impossible))
							})),
					))
			})

		sameFibers := ctx.Lemma(Statement{
			Binders:    "∀E:set(num). ∀V:((num → real) → num → num → num). ∀z:(num → B). ∀T:set(num → real).",
			Hypotheses: []string{"decodes_signal(E, V, z, T)"},
			Conclusion: "∀x:(num → real). ∀e f:num. " +
				"    e ∈ E ∧ f ∈ E ⇒ (V(x, e) = V(x, f) ⇔ «copiedLabels»(x, e) = «copiedLabels»(x, f))",
		}, func(
			a *Argument,
			E *Expr[Set[Nat]],
			V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
			z *Arrow[Nat, B],
			T *Expr[Set[Fun[Nat, Real]]],
			decodes Fact,
		) {
			x := a.FixAs[Fun[Nat, Real]]()
			e := a.FixAs[Nat]()
			f := a.FixAs[Nat]()
			rows := a.Assume()
			copyE := SignalCopyDef.At(E, V, z, T, x, e)
			copyF := SignalCopyDef.At(E, V, z, T, x, f)
			inside := a.Assuming(
				a.Term("x ∈ T"),
				"outside T both copied labels are the original labels",
				Given(func(b *Argument, outside Fact) {
					b.Show(
						"the two label tests agree there",
						By(Normalized, outside, copyE, copyF))
				}))
			a.Iff()
			a.Forward(
				"the original label at a copy site determines the appended code",
				func(b *Argument, same Fact) {
					decoder := b.Unfolded(decodes, DecodesSignalDef)
					signal := b.Have(
						"equal original labels decode the same signal",
						"z(e) = z(f)",
						By(inside, rows, same, decoder.At(x, e, f)))
					code := b.Have(
						"the same signal receives the same code",
						"signal_code(E, z, e) = signal_code(E, z, f)",
						By(signal, SignalCodeDef.At(E, z, e), SignalCodeDef.At(E, z, f)))
					b.Show(
						"both components of the copied labels agree",
						By(inside, same, code, copyE, copyF))
				})
			a.Backward(
				"the first component of a copied label recovers the original label",
				func(b *Argument, same Fact) {
					b.Show(
						"equal pairs have equal first components",
						By(
							same,
							inside,
							copyE,
							copyF,
							site_tensor.LabelPairInjective.At(
								b.TermAs[Fun[Nat, Nat]]("V(x, e)"),
								b.TermAs[Fun[Nat, Nat]]("number_label(signal_code(E, z, e))"),
								b.TermAs[Fun[Nat, Nat]]("V(x, f)"),
								b.TermAs[Fun[Nat, Nat]]("number_label(signal_code(E, z, f))"))))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			H *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			E *Expr[Set[Nat]],
			V *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Nat]],
			z *Arrow[Nat, B],
			T *Expr[Set[Fun[Nat, Real]]],
			fieldRing, prices, centered, finiteT, insideT, decodes Fact,
		) {
			F, fieldData := a.UnpackAs[field.FieldOps[A]](fieldRing)
			fieldParts := a.Conjuncts(
				fieldData,
				"F is a field",
				"R is its ring")
			fieldOn, ringEq := fieldParts[0], fieldParts[1]
			ringLaw := a.Have(
				"R is a commutative ring",
				"comm_ring_on(R)",
				By(Normalized, fieldOn, ringEq, field.RingOn.At(F)))
			oneNotZero := a.Have(
				"the field has distinct one and zero",
				"R.one ≠ R.zero",
				By(Normalized, fieldOn, ringEq, field.OneNotZeroOn.At(F), field.FieldRingDef.At(F)))

			centeredData := a.Unfolded(centered, CenteredLabelsDef)
			P, support := a.LetAs[Set[Fun[Nat, Real]]]("P", "«originalSupport»")
			J, sites := a.LetAs[Set[Fun[Nat, Real]]]("J", "P ∪ T")
			K, copy := a.LetAs[Fun3[Fun[Nat, Real], Nat, Nat, Nat]]("K", "«copiedLabels»")
			centeredParts := a.Conjuncts(
				centeredData,
				"the set of rows is finite",
				"the set of rows has a member",
				"the original support is finite",
				"original labels outside the plane are zero",
				"the center label distinguishes rows")
			finiteE, nonemptyE, finiteP, outsidePlane :=
				centeredParts[0], centeredParts[1], centeredParts[2], centeredParts[3]
			finiteJ := a.Have(
				"the original support and the copy sites have finite union",
				"finite(J)",
				By(Normalized, finiteP, finiteT, sites, finite_set.FiniteUnion.At(P, T)))
			insideP := a.Have(
				"a nonzero original label can occur only in the plane",
				"P ⊆ vec_plane",
				BySets(support, outsidePlane))
			insideJ := a.Have(
				"the union of the support and copy sites lies in the plane",
				"J ⊆ vec_plane",
				BySets(sites, insideP, insideT))
			pads := a.Have(
				"both labelings are zero outside that union",
				"∀x:(num → real). ∀e:num. x ∉ J ∧ e ∈ E ⇒ V(x, e) = (λk:num. 0) ∧ K(x, e) = λk:num. 0",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					e := b.FixAs[Nat]()
					excluded := b.Assume()
					off := b.Have(
						"a site outside the union has a zero original label and receives no copy",
						"x ∉ T ∧ V(x, e) = λk:num. 0",
						BySets(excluded, sites, support))
					copiedZero := b.Have(
						"off the copy sites the copied label is still zero",
						"K(x, e) = λk:num. 0",
						By(Normalized, off, copy, SignalCopyDef.At(E, V, z, T, x, e)))
					b.Show(
						"the original and copied labels both vanish here",
						By(off, copiedZero))
				}))

			fibers := a.Have(
				"the original and copied columns distinguish the same rows",
				"∀x:(num → real). ∀e f:num. e ∈ E ∧ f ∈ E ⇒ (V(x, e) = V(x, f) ⇔ K(x, e) = K(x, f))",
				By(Normalized, decodes, copy, At(ctx.AtTypeVars(sameFibers, TypeBinder.BindB[B]()), E, V, z, T)))
			respectsCopy := a.Have(
				"an original label determines the copied label",
				"∀x:(num → real). ∀e f:num. e ∈ E ∧ f ∈ E ∧ V(x, e) = V(x, f) ⇒ K(x, e) = K(x, f)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					e, f := b.FixAs[Nat](), b.FixAs[Nat]()
					same := b.Assume()
					b.Show(
						"apply the forward implication at these two rows",
						By(same, fibers.At(x, e, f)))
				}))
			φ, appendRows := a.ObtainAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]](
				"choose the map from original labels to copied labels",
				"∃φ:((num → real) → (num → num) → num → num). ∀x:(num → real). ∀e:num. "+
					"    e ∈ E ⇒ φ(x, V(x, e)) = K(x, e)",
				By(respectsCopy, At(mapFromRows, E, V, K)))
			respectsOriginal := a.Have(
				"a copied label determines the original label",
				"∀x:(num → real). ∀e f:num. e ∈ E ∧ f ∈ E ∧ K(x, e) = K(x, f) ⇒ V(x, e) = V(x, f)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					e, f := b.FixAs[Nat](), b.FixAs[Nat]()
					same := b.Assume()
					b.Show(
						"apply the reverse implication at these two rows",
						By(same, fibers.At(x, e, f)))
				}))
			ψ, deleteRows := a.ObtainAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]](
				"choose the map from copied labels to original labels",
				"∃ψ:((num → real) → (num → num) → num → num). ∀x:(num → real). ∀e:num. "+
					"    e ∈ E ⇒ ψ(x, K(x, e)) = V(x, e)",
				By(respectsOriginal, At(mapFromRows, E, K, V)))

			originalPadding := a.Have(
				"the original labels have zero padding off J",
				"∀x:(num → real). ∀e:num. x ∉ J ∧ e ∈ E ⇒ V(x, e) = λk:num. 0",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					e := b.FixAs[Nat]()
					outside := b.Assume()
					b.Show(
						"read the original label",
						By(outside, pads.At(x, e)))
				}))
			copiedPadding := a.Have(
				"the copied labels have zero padding off J",
				"∀x:(num → real). ∀e:num. x ∉ J ∧ e ∈ E ⇒ K(x, e) = λk:num. 0",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]()
					e := b.FixAs[Nat]()
					outside := b.Assume()
					b.Show(
						"read the copied label",
						By(outside, pads.At(x, e)))
				}))
			onOriginal := a.Have(
				"the original labels give a tensor on J",
				"site_tensor_on(R, J, label_tensor(R, E, V))",
				By(ringLaw, finiteJ, finiteE, nonemptyE, originalPadding, LabelTensorOn.At(R, J, E, V)))
			onCopied := a.Have(
				"the copied labels give a tensor on J",
				"site_tensor_on(R, J, label_tensor(R, E, K))",
				By(ringLaw, finiteJ, finiteE, nonemptyE, copiedPadding, LabelTensorOn.At(R, J, E, K)))
			fromOriginal := a.Have(
				"appending the signal gives a restriction",
				"site_restriction(R, J, label_tensor(R, E, V), label_tensor(R, E, K))",
				By(
					ringLaw,
					onOriginal,
					onCopied,
					appendRows,
					deleteRows,
					pads,
					At(ctx.AtTypeVars(relabelRestriction, TypeBinder.BindA[A]()), R, J, E, V, K, φ, ψ)))
			fromCopied := a.Have(
				"recovering the original labels gives the reverse restriction",
				"site_restriction(R, J, label_tensor(R, E, K), label_tensor(R, E, V))",
				By(
					ringLaw,
					onOriginal,
					onCopied,
					appendRows,
					deleteRows,
					pads,
					At(ctx.AtTypeVars(relabelRestriction, TypeBinder.BindA[A]()), R, J, E, K, V, ψ, φ)))
			nonzeroOriginal := a.Have(
				"the original tensor has a nonzero coefficient",
				"site_nonzero(R, label_tensor(R, E, V))",
				By(oneNotZero, nonemptyE, LabelTensorNonzero.At(R, E, V)))
			nonzeroCopied := a.Have(
				"the copied tensor has a nonzero coefficient",
				"site_nonzero(R, label_tensor(R, E, K))",
				By(oneNotZero, nonemptyE, LabelTensorNonzero.At(R, E, K)))
			twoSites := a.Have(
				"the price plane has two distinct points",
				"∃p q:(num → real). p ∈ vec_plane ∧ q ∈ vec_plane ∧ p ≠ q",
				Cite(planePoints))
			M := a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
			copied := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, K)")
			original := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("label_tensor(R, E, V)")
			a.Show(
				"the two mutual restrictions therefore have the same price",
				Simp(Fwd(SignalPriceDef)),
				By(
					ringLaw,
					prices,
					insideJ,
					twoSites,
					fromCopied,
					fromOriginal,
					nonzeroCopied,
					nonzeroOriginal,
					spectral_prices.PriceMutualRestriction.At(R, M, H, J, copied, original)))
		})
	}),
})}
