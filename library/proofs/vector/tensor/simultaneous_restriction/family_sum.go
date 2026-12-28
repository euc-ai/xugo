// family_sum.go — a part of the sum of a family, told from the rest by the labels at one site, is
// an integral restriction of the whole sum.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionSum — a simultaneous restriction of two families carries to the sums of
// their members times fixed factors of one format: one integral site map at every member is, on
// each product, the site map of the product by the Kronecker matrix of the map with the identity,
// one matrix for all members, and so, the map commuting with a sum of one format, one integral
// site map of the sum. Along the chain from Y to X the members keep one format and stay tensors on
// J, and the sum stays an integral restriction of the sum at Y.
var SimultaneousRestrictionSum = simultaneousRestrictionSumThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSum",
	Key:  "prop_1fba7761dc155dda",
	Reading: "If the X(e) are a simultaneous integral restriction of the Y(e), which " +
		"have one format for all e, then the sum of the X(e) ⊗ W(e) is an integral " +
		"restriction of the sum of the Y(e) ⊗ W(e), for factors W(e) of one format.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S J:set(B). " +
			"∀E:set(D). " +
			"∀X Y W:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"S ⊆ J",
			"finite(J)",
			"finite(E)",
			"E ≠ ∅",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, W(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels ∧ W(d).labels = W(e).labels",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
		},
		Conclusion: "simultaneous_restriction(K, ν, J, {0}, λi:num. «sum»(X), λi:num. «sum»(Y))",
		Abbrev: Abbrev{
			// The sum over the family of the members times the fixed factors.
			{Name: "sum", Text: "λV:(D → site_tensor(A, B)). " +
				"    site_family_sum(field_ring(K), E, λe:D. site_product(field_ring(K), V(e), W(e)))"},
			// What the chain keeps from Y on: members on J of one format, and a sum that is an integral
			// restriction of the sum at Y.
			{Name: "invariant", Text: "λV:(D → site_tensor(A, B)). " +
				"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, V(e))) ∧ " +
				"    (∀d e:D. d ∈ E ∧ e ∈ E ⇒ V(d).labels = V(e).labels) ∧ " +
				"    simultaneous_restriction(K, ν, J, {0}, λi:num. «sum»(V), λi:num. «sum»(Y))"},
			// The Kronecker product of the matrix M with the identity: M between the even halves of two
			// labels whose odd halves agree, nothing between two whose odd halves differ.
			{Name: "kronecker", Text: "λM:((num → num) → (num → num) → A). λa b:(num → num). " +
				"    COND((λk:num. a(2 * k + 1)) = (λk:num. b(2 * k + 1)), " +
				"        M(λk:num. a(2 * k), λk:num. b(2 * k)), " +
				"        field_ring(K).zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		mapStep := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀J:set(B). " +
				"∀E:set(D). " +
				"∀V W:(D → site_tensor(A, B)). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A).",
			Hypotheses: []string{
				"field_on(K)",
				"finite(E)",
				"E ≠ ∅",
				"s ∈ J",
				"finite(L)",
				"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, V(e))",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, W(e))",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ V(d).labels = V(e).labels",
				"∀d e:D. d ∈ E ∧ e ∈ E ⇒ W(d).labels = W(e).labels",
			},
			Conclusion: "simultaneous_restriction(K, " +
				"    ν, " +
				"    J, " +
				"    {0}, " +
				"    λi:num. «sum»(λe:D. site_map(field_ring(K), s, L, M, V(e))), " +
				"    λi:num. «sum»(V))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			J *Expr[Set[B]],
			E *Expr[Set[D]],
			V, W *Arrow[D, SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			isField field.FieldFact[on.K],
			finiteE, nonempty, active, finiteL, integral, vOnJ, wOnJ, vFormat, wFormat Fact,
		) {
			ring := field.RingOn.Read(isField)
			e0, inE := a.ObtainAs[D](
				"a member e₀ of the family",
				"∃e:D. e ∈ E",
				BySets(nonempty),
				Named("e₀"))
			inCarrier := a.Have(
				"the entries of M lie in the ring of K",
				"∀u v:(num → num). M(u, v) ∈ field_ring(K).carrier",
				By(integral, field.FieldRingDef, module_record.RingCarrierDef))
			pairs := a.TermAs[Set[Fun[Nat, Nat]]](
				"site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels(s)")
			matrix := a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«kronecker»(M)")
			samePairs := a.Have(
				"at s the products of the mapped members with the factors have the labels of e₀",
				Statement{
					Binders:    "∀e:D.",
					Hypotheses: []string{"e ∈ E"},
					Conclusion: "site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), W(e)).labels( " +
						"    s) = " +
						"site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels(s)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inEe := b.Assume()
					b.Show(
						"they pair L with the labels of the factor at s, one set for all members",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
						By(Normalized, wFormat.At(e, e0), inEe, inE))
				}))
			lifted := a.Have(
				"the map at each member times its factor is the Kronecker matrix acting on the product",
				Statement{
					Binders:    "∀e:D.",
					Hypotheses: []string{"e ∈ E"},
					Conclusion: "site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), W(e)) = " +
						"site_map(field_ring(K), " +
						"    s, " +
						"    site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels(s), " +
						"    «kronecker»(M), " +
						"    site_product(field_ring(K), V(e), W(e)))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inEe := b.Assume()
					b.Show(
						"the product with a fixed factor carries the map to its Kronecker matrix",
						By(
							samePairs.At(e),
							inEe,
							vOnJ.At(e),
							wOnJ.At(e),
							active,
							finiteL,
							inCarrier,
							Read(tensor_restriction.ProductMapKronecker, ring).At(
								J,
								b.TermAs[SiteTensor[A, B]]("V(e)"),
								b.TermAs[SiteTensor[A, B]]("W(e)"),
								s,
								L,
								M)))
				}))
			productsOn := a.Have(
				"the products of the members with the factors are tensors on J",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, site_product(field_ring(K), V(e), W(e)))",
				By(vOnJ, wOnJ, site_tensor.ProductOn.Read(ring)))
			productsFormat := a.Have(
				"and have one format",
				Statement{
					Binders: "∀d e:D.",
					Hypotheses: []string{
						"d ∈ E",
						"e ∈ E",
					},
					Conclusion: "site_product(field_ring(K), V(d), W(d)).labels = " +
						"site_product(field_ring(K), V(e), W(e)).labels",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[D]("d")
					e := b.FixAs[D]("e")
					both := b.Assume()
					sameV := b.Have(
						"the members at d and e have the same labels",
						"V(d).labels = V(e).labels",
						By(vFormat.At(d, e), both))
					sameW := b.Have(
						"and so have the factors",
						"W(d).labels = W(e).labels",
						By(wFormat.At(d, e), both))
					b.Show(
						"the labels of a product read the labels of its factors only",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
						sameV.Rw(),
						sameW.Rw(),
						Basic())
				}))
			matrixIn := a.Have(
				"the entries of the Kronecker matrix lie in the ring of K",
				"∀a b:(num → num). «kronecker»(M, a, b) ∈ field_ring(K).carrier",
				By(inCarrier, comm_ring.ZeroIn.Read(ring)))
			matrixIntegral := a.Have(
				"and are integral, being entries of M or zero",
				"∀a b:(num → num). «kronecker»(M, a, b) ∈ «integral»",
				By(
					integral,
					comm_ring.ZeroIn.Read(ring),
					field.FieldRingDef,
					module_record.RingZeroDef,
					module_record.RingCarrierDef))
			mappedSum := a.Have(
				"so the sum of the maps of the members times the factors is the Kronecker matrix acting on the sum",
				"«sum»(λe:D. site_map(field_ring(K), s, L, M, V(e))) = "+
					"site_map(field_ring(K), "+
					"    s, "+
					"    site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels(s), "+
					"    «kronecker»(M), "+
					"    «sum»(V))",
				CalcEq(
					Leg(
						a.TermAs[SiteTensor[A, B]]("site_family_sum(field_ring(K), "+
							"    E, "+
							"    λe:D. "+
							"        site_map(field_ring(K), "+
							"            s, "+
							"            site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels( "+
							"                s), "+
							"            «kronecker»(M), "+
							"            site_product(field_ring(K), V(e), W(e))))"),
						"at each member the product is the Kronecker matrix acting on the product",
						By(
							lifted,
							Where(
								tensor_family.SiteFamilySumCongruence,
								"T",
								a.TermAs[Fun[D, SiteTensor[A, B]]](
									"λe:D. site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), W(e))")).
								Where(
									"U",
									a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. "+
										"    site_map(field_ring(K), "+
										"        s, "+
										"        site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)).labels(s), "+
										"        «kronecker»(M), "+
										"        site_product(field_ring(K), V(e), W(e)))")))),
					FinalLeg(
						"one site map commutes with a sum of one format",
						By(
							finiteE,
							nonempty,
							productsOn,
							productsFormat,
							matrixIn,
							Read(tensor_family.SiteFamilySumMap, ring)))))
			mappedOn := a.Have(
				"the map at e₀ times its factor is a tensor on J",
				"site_tensor_on(field_ring(K), "+
					"    J, "+
					"    site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e₀)), W(e₀)))",
				By(
					vOnJ.At(e0),
					wOnJ.At(e0),
					inE,
					active,
					finiteL,
					inCarrier,
					site_tensor.MapOn.Read(ring),
					site_tensor.ProductOn.Read(ring)))
			sumOn := a.Have(
				"the sum of the members times the factors is a tensor on J",
				"site_tensor_on(field_ring(K), J, «sum»(V))",
				By(finiteE, nonempty, productsOn, Read(tensor_family.SiteFamilySumOn, ring)))
			oneMap := a.Have(
				"so the sum of the maps is one integral site map of the sum",
				"∃t:B. ∃P:set(num → num). ∃N:((num → num) → (num → num) → A). "+
					"    t ∈ J ∧ "+
					"    finite(P) ∧ "+
					"    (∀u v:(num → num). N(u, v) ∈ «integral») ∧ "+
					"    «sum»(λe:D. site_map(field_ring(K), s, L, M, V(e))) = "+
					"    site_map(field_ring(K), t, P, N, «sum»(V))",
				Derive(func(b *Argument) {
					b.Take(s)
					b.Take(pairs)
					b.Take(matrix)
					b.Show(
						"at s, with the labels of the products there and the Kronecker matrix",
						By(active, At(site_tensor.OnLabelsFinite.Read(mappedOn), s), matrixIntegral, mappedSum))
				}))
			a.Show(
				"one step of a chain of integral site maps, from the sum of the maps to the sum",
				By(oneMap, sumOn, SimultaneousRestrictionOneIndex, closure.ReflexiveTransitiveClosureStep))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S, J *Expr[Set[B]],
			E *Expr[Set[D]],
			X, Y, W *Arrow[D, SiteTensor[A, B]],
			isField field.FieldFact[on.K],
			within, finiteJ, finiteE, nonempty, wOnJ, formats, restricted Fact,
		) {
			ring := field.RingOn.Read(isField)
			parts := a.Conjuncts(
				a.Unfolded(restricted, SimultaneousRestrictionDef),
				"the members of Y are tensors on S",
				"steps of the families carry Y to X")
			yOnS, chain := parts[0], parts[1]
			yOnJ := a.Have(
				"so they are tensors on J, which holds S",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, Y(e))",
				By(finiteJ, within, yOnS, site_tensor.OnMono))
			sumOn := a.Have(
				"the sum of the members of Y times the factors is a tensor on J",
				"site_tensor_on(field_ring(K), J, «sum»(Y))",
				By(
					finiteE,
					nonempty,
					wOnJ,
					yOnJ,
					Read(tensor_family.SiteFamilySumOn, ring),
					site_tensor.ProductOn.Read(ring)))
			atY := a.Have(
				"Y keeps the invariant, its sum restricting to itself",
				"«invariant»(Y)",
				By(formats, yOnJ, sumOn, SimultaneousRestrictionOneIndex, closure.ReflexiveTransitiveClosureDef))
			kept := a.Have(
				"a step of the families keeps the invariant",
				"∀U V:(D → site_tensor(A, B)). «familyStep»(U, V) ∧ «invariant»(V) ⇒ «invariant»(U)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
					V := b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
					given := b.Conjuncts(
						b.Assume(),
						"a step from V to U",
						"the members of V are tensors on J",
						"of one format",
						"and the sum at V is an integral restriction of the sum at Y")
					step, vOnJ, vFormat, vRestricts := given[0], given[1], given[2], given[3]
					b.Show(
						"the step is no change or one integral site map at every member",
						step.SplitDisj(
							LeftHolds(
								"no change: U is V on the family",
								Given(func(c *Argument, same Fact) {
									sameSum := c.Have(
										"so the sums at U and V agree",
										"«sum»(U) = «sum»(V)",
										By(same, tensor_family.SiteFamilySumCongruence))
									c.Show(
										"U keeps the invariant as V does",
										By(vOnJ, vFormat, vRestricts, same, sameSum))
								})),
							RightHolds(
								"one integral site map at every member",
								Given(func(c *Argument, mapped Fact) {
									s, L, M, oneMap := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
										mapped, "s", "L", "M")
									facts := c.Conjuncts(
										oneMap,
										"s is a site of S",
										"L is finite",
										"the entries of M are integral",
										"U is the map at every member of V")
									inS, finiteL, integral, isMap := facts[0], facts[1], facts[2], facts[3]
									active := c.Have(
										"s is a site of J",
										"s ∈ J",
										BySets(inS, within))
									uOnJ := c.Have(
										"the members of U are tensors on J",
										"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), J, U(e))",
										By(
											isMap,
											vOnJ,
											active,
											finiteL,
											integral,
											field.FieldRingDef,
											module_record.RingCarrierDef,
											site_tensor.MapOn.Read(ring)))
									mappedFormat := c.Have(
										"the maps of members of one format have one format",
										Statement{
											Binders: "∀d e:D.",
											Hypotheses: []string{
												"d ∈ E",
												"e ∈ E",
											},
											Conclusion: "site_map(field_ring(K), s, L, M, V(d)).labels = " +
												"site_map(field_ring(K), s, L, M, V(e)).labels",
										},
										By(vFormat, site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
									uFormat := c.Have(
										"so the members of U have one format",
										"∀d e:D. d ∈ E ∧ e ∈ E ⇒ U(d).labels = U(e).labels",
										By(isMap, mappedFormat))
									sameSum := c.Have(
										"the sum at U is the sum of the maps of the members of V",
										"«sum»(U) = «sum»(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
										By(isMap, tensor_family.SiteFamilySumCongruence))
									oneStep := c.Have(
										"which is an integral restriction of the sum at V",
										"simultaneous_restriction(K, ν, J, {0}, λi:num. «sum»(U), λi:num. «sum»(V))",
										By(
											sameSum,
											isField,
											finiteE,
											nonempty,
											active,
											finiteL,
											integral,
											vOnJ,
											wOnJ,
											vFormat,
											formats,
											At(mapStep, K, ν, J, E, V, W, s, L, M)))
									c.Show(
										"U keeps the invariant, the step composed with the restriction at V",
										By(uOnJ, uFormat, oneStep, vRestricts, SimultaneousRestrictionCompose))
								}))))
				}))
			a.Show(
				"the chain of steps carries the invariant back from Y to X",
				By(
					kept,
					chain,
					atY,
					Where(
						closure.ReflexiveTransitiveClosureReflects,
						"R",
						a.TermAs[Fun2[Fun[D, SiteTensor[A, B]], Fun[D, SiteTensor[A, B]], Bool]]("«familyStep»")).
						Where("P", a.TermAs[Fun[Fun[D, SiteTensor[A, B]], Bool]]("«invariant»")).
						Where("u", X).
						Where("v", Y)))
		})
	}),
})}

// SimultaneousRestrictionSumPart — the sum of a finite family of tensors on S with common labels over a
// nonempty part P of its index set E is an integral restriction of the sum over E, when a set V of
// labels at one site s tells the part from the rest: a nonzero coefficient of a member of P sits at
// a label of V there, and one of a member outside P at a label outside V. Both sums have the format
// of the members. At a choice whose label at s lies in V the members outside P vanish, so the two
// sums agree; at any other choice the members of P vanish, so the sum over P is zero. So the sum
// over P is the sum over E under the map at s by the diagonal matrix of ones at the labels of V
// (site_tensor.SiteMapKeepsLabels), whose entries, zero and one, are integral.
var SimultaneousRestrictionSumPart = simultaneousRestrictionSumPartThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSumPart",
	Key:  "prop_efd37794e871ccc1",
	Reading: "The part P is nonempty, so its sum has the format of the members, as the whole " +
		"sum has; V need not consist of labels of the members, and the members outside P may be none.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E P:set(D). " +
			"∀T:(D → site_tensor(A, B)). " +
			"∀s:B. " +
			"∀V:set(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(E)",
			"P ⊆ E",
			"P ≠ ∅",
			"s ∈ S",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, T(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels",
			"∀e:D. ∀y:(B → num → num). e ∈ P ∧ T(e).coeff(y) ≠ K.zero ⇒ y(s) ∈ V",
			"∀e:D. ∀y:(B → num → num). e ∈ E ∧ e ∉ P ∧ T(e).coeff(y) ≠ K.zero ⇒ y(s) ∉ V",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λi:num. «part», λi:num. «whole»)",
		Abbrev: Abbrev{
			{Name: "whole", Text: "site_family_sum(field_ring(K), E, T)"},
			{Name: "part", Text: "site_family_sum(field_ring(K), P, T)"},
			// The diagonal matrix that keeps the labels of V.
			{Name: "keep", Text: "λu v:(num → num). " +
				"    COND(u = v ∧ v ∈ V, field_ring(K).one, field_ring(K).zero)"},
			// The sum of the members' coefficients at a choice y, over an index set.
			{Name: "added", Text: "λI:set(D). λy:(B → num → num). " +
				"    module_sum(field_ring(K).add, field_ring(K).zero, I, λe:D. T(e).coeff(y))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E, P *Expr[Set[D]],
		T *Arrow[D, SiteTensor[A, B]],
		s *Expr[B],
		V *Expr[Set[Fun[Nat, Nat]]],
		isField, integralOne, finiteE, within, nonempty, active, onS, format, marked, unmarked Fact,
	) {
		ring := field.RingOn.Read(isField)
		F := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		whole := a.TermAs[SiteTensor[A, B]]("«whole»")
		part := a.TermAs[SiteTensor[A, B]]("«part»")

		// The two sums are tensors on S with the format of the members.
		a0, inP := a.ObtainAs[D](
			"a member a of the part",
			"∃a:D. a ∈ P",
			BySets(nonempty),
			Named("a"))
		inE := a.Have(
			"it is a member of E, which is thus not empty",
			"a ∈ E ∧ E ≠ ∅",
			BySets(inP, within))
		finiteP := a.Have(
			"the part is finite",
			"finite(P)",
			By(within, finiteE, finite_set.FiniteSubset.At(P, E)))
		partOn := a.Have(
			"the members of the part are tensors on S",
			"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), S, T(e))",
			BySets(within, onS))
		wholeOn := a.Have(
			"so the whole sum is a tensor on S",
			"site_tensor_on(field_ring(K), S, «whole»)",
			By(finiteE, inE, onS, At(tensor_family.SiteFamilySumOn.Read(ring), S, E, T)))
		partSumOn := a.Have(
			"and so is the sum over the part",
			"site_tensor_on(field_ring(K), S, «part»)",
			By(finiteP, nonempty, partOn, At(tensor_family.SiteFamilySumOn.Read(ring), S, P, T)))
		formats := a.Have(
			"every member has the labels of a",
			"(∀d:D. d ∈ E ⇒ T(d).labels = T(a).labels) ∧ (∀d:D. d ∈ P ⇒ T(d).labels = T(a).labels)",
			BySets(format, inE, within))
		labels := a.Have(
			"so both sums have the labels of a",
			"«whole».labels = T(a).labels ∧ «part».labels = T(a).labels",
			By(
				inE,
				inP,
				formats,
				At(tensor_family.SiteFamilySumLabels, F, E, T, a0),
				At(tensor_family.SiteFamilySumLabels, F, P, T, a0)))
		sameLabels := a.Have(
			"the same labels",
			"«part».labels = «whole».labels",
			By(labels))

		// The coefficients of the two sums.
		coefficients := a.Have(
			"a sum reads at a choice the sum of its members' coefficients there",
			"(∀y:(B → num → num). «whole».coeff(y) = «added»(E, y)) ∧ "+
				"(∀y:(B → num → num). «part».coeff(y) = «added»(P, y))",
			By(At(tensor_family.SiteFamilySumCoeff, F, E, T), At(tensor_family.SiteFamilySumCoeff, F, P, T)))
		inField := a.Have(
			"the members' coefficients lie in the field",
			"∀e:D. ∀y:(B → num → num). e ∈ E ⇒ T(e).coeff(y) ∈ field_ring(K).carrier",
			By(onS, site_tensor.OnCoeffIn.Read(ring)))
		units := a.Have(
			"the zero and the one of the field's ring are the field's",
			"field_ring(K).zero = K.zero ∧ field_ring(K).one = K.one",
			By(field.FieldRingDef, module_record.RingZeroDef, module_record.RingOneDef))
		kept := a.Have(
			"at a choice whose label at s lies in V the part reads what the whole sum reads",
			"∀y:(B → num → num). y(s) ∈ V ⇒ «part».coeff(y) = «whole».coeff(y)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				inV := b.Assume()
				outside := b.Have(
					"a member outside the part vanishes there",
					"∀e:D. e ∈ E ∧ e ∉ P ⇒ T(e).coeff(y) = field_ring(K).zero",
					By(unmarked, inV, units))
				support := b.Have(
					"so the sum over E is the sum over the part",
					"«added»(E, y) = «added»(P, y)",
					ByModuleSum(ring, finiteE, within, inField, outside))
				b.Show(
					"which the two tensors read",
					By(coefficients, support))
			}))
		dropped := a.Have(
			"at a choice whose label at s lies outside V the part reads zero",
			"∀y:(B → num → num). y(s) ∉ V ⇒ «part».coeff(y) = field_ring(K).zero",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				outV := b.Assume()
				each := b.Have(
					"every member of the part vanishes there",
					"∀e:D. e ∈ P ⇒ T(e).coeff(y) = field_ring(K).zero",
					By(marked, outV, units))
				vanishes := b.Have(
					"so their sum is zero",
					"«added»(P, y) = field_ring(K).zero",
					ByModuleSum(ring, finiteP, each))
				b.Show(
					"which the part reads",
					By(coefficients, vanishes))
			}))

		// One integral site map carries the whole sum to the part.
		mapped := a.Have(
			"so the part is the whole sum under the map at s that keeps the labels of V",
			"site_map(field_ring(K), s, «whole».labels(s), «keep», «whole») = «part»",
			By(
				ring,
				wholeOn,
				partSumOn,
				sameLabels,
				kept,
				dropped,
				At(site_tensor.SiteMapKeepsLabels, F, S, whole, part, s, V)))
		finiteLabels := a.Have(
			"the whole sum has finitely many labels at s",
			"finite(«whole».labels(s))",
			By(wholeOn, site_tensor.SiteTensorOnDef))
		integral := a.Have(
			"the entries of the diagonal, zero and one, are integral",
			"∀u v:(num → num). «keep»(u, v) ∈ K.carrier ∧ («keep»(u, v) = K.zero ∨ ν(«keep»(u, v)) ≤ &0)",
			By(
				integralOne,
				units,
				comm_ring.ZeroIn.Read(ring),
				comm_ring.OneIn.Read(ring),
				field.FieldRingDef,
				module_record.RingCarrierDef))
		one := a.TermAs[Set[Nat]]("{0}")
		wholeFamily := a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «whole»")
		wholeItself := a.Have(
			"the whole sum restricts from itself",
			"simultaneous_restriction(K, ν, S, {0}, λi:num. «whole», λi:num. «whole»)",
			By(wholeOn, At(SimultaneousRestrictionRefl, K, ν, S, one, wholeFamily, wholeFamily)))
		a.Show(
			"and the one integral map at s, onto the labels there, carries it to the part",
			By(
				wholeItself,
				active,
				finiteLabels,
				integral,
				mapped,
				At(
					SimultaneousRestrictionMap,
					K,
					ν,
					S,
					one,
					s,
					a.TermAs[Set[Fun[Nat, Nat]]]("«whole».labels(s)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«keep»"),
					a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λi:num. «part»"),
					wholeFamily,
					wholeFamily)))
	}),
})}
