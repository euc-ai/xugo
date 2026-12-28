package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionProduct — simultaneous integral restrictions of two families on the same
// sites and index set give one of their products, member by member, when the members of each source
// carry the same labels: restrict the first factor with the second fixed at its target
// (SimultaneousRestrictionProductFactor), exchange the factors (SimultaneousRestrictionProductSwap),
// restrict the factor now in front, and exchange them back. The targets are families with common labels
// on S (SimultaneousRestrictionTargetFormat), as the exchanges and the fixed factors want.
var SimultaneousRestrictionProduct = simultaneousRestrictionProductThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionProduct",
	Key:  "prop_49a0390b9b0d02cd",
	Reading: "The products of two simultaneous integral restrictions, " +
		"member by member, are a simultaneous integral restriction.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y U V:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"simultaneous_restriction(K, ν, S, E, U, V)",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels ∧ V(d).labels = V(e).labels",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_product(field_ring(K), X(e), U(e)), " +
			"    λe:D. site_product(field_ring(K), Y(e), V(e)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		first Fact,
		U, V *Arrow[D, SiteTensor[A, B]],
		second, sameLabels Fact,
	) {
		sources := a.Have(
			"the members of each source lie on S and carry the same labels",
			"(∀e:D. "+
				"    e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e)) ∧ site_tensor_on(field_ring(K), S, V(e))) ∧ "+
				"(∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels) ∧ "+
				"(∀d e:D. d ∈ E ∧ e ∈ E ⇒ V(d).labels = V(e).labels)",
			By(first, second, sameLabels, SimultaneousRestrictionSourceOn))
		targets := a.Have(
			"and so do the members of each target",
			"(∀e:D. "+
				"    e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e)) ∧ site_tensor_on(field_ring(K), S, U(e))) ∧ "+
				"(∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels) ∧ "+
				"(∀d e:D. d ∈ E ∧ e ∈ E ⇒ U(d).labels = U(e).labels)",
			By(
				first,
				second,
				sources,
				isField,
				At(SimultaneousRestrictionTargetFormat, K, ν, S, E, X, Y),
				At(SimultaneousRestrictionTargetFormat, K, ν, S, E, U, V)))
		swapTargets := a.Have(
			"the products of the targets exchange their factors",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    E, "+
				"    λe:D. site_product(field_ring(K), X(e), U(e)), "+
				"    λe:D. site_product(field_ring(K), U(e), X(e)))",
			By(isField, oneIntegral, targets, At(SimultaneousRestrictionProductSwap, K, ν, S, E, X, U)))
		restrictSecond := a.Have(
			"restrict the factor now in front, the target X fixed beside it",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    E, "+
				"    λe:D. site_product(field_ring(K), U(e), X(e)), "+
				"    λe:D. site_product(field_ring(K), V(e), X(e)))",
			By(isField, second, targets, At(SimultaneousRestrictionProductFactor, K, ν, S, E, U, V, X)))
		swapBack := a.Have(
			"exchange the factors back",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    E, "+
				"    λe:D. site_product(field_ring(K), V(e), X(e)), "+
				"    λe:D. site_product(field_ring(K), X(e), V(e)))",
			By(
				isField,
				oneIntegral,
				sources,
				targets,
				At(SimultaneousRestrictionProductSwap, K, ν, S, E, V, X)))
		restrictFirst := a.Have(
			"restrict the first factor, the source V fixed beside it",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    E, "+
				"    λe:D. site_product(field_ring(K), X(e), V(e)), "+
				"    λe:D. site_product(field_ring(K), Y(e), V(e)))",
			By(isField, first, sources, At(SimultaneousRestrictionProductFactor, K, ν, S, E, X, Y, V)))
		a.Show(
			"the four restrictions compose",
			By(swapTargets, restrictSecond, swapBack, restrictFirst, SimultaneousRestrictionCompose))
	}),
})}

// SimultaneousRestrictionProductFactor — a simultaneous integral restriction of one family carries
// to the products of its members with the members of a fixed family on S whose members all carry
// the same labels. With no index there is nothing to restrict. Otherwise fix a member d of E: a site
// map at s of the first factor is, on the product, the site map at s by its Kronecker product with
// the identity on the second factor's labels (ProductMapKronecker), whose labels at s are the
// product's at d for every index, the second factor's labels being the same for all; its entries
// are the map's or zero, so integral. A step of the families back from a family on S therefore
// stays on S and lifts to a stretch of the products, and these pass back along the chain from Y.
var SimultaneousRestrictionProductFactor = simultaneousRestrictionProductFactorThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionProductFactor",
	Key:  "prop_84c7dd1babea6f15",
	Reading: "Multiplying both families by one family of a fixed format " +
		"keeps a simultaneous integral restriction: a site map of the first " +
		"factor acts on the product by its Kronecker product with the identity.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y W:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, W(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ W(d).labels = W(e).labels",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_product(field_ring(K), X(e), W(e)), " +
			"    λe:D. site_product(field_ring(K), Y(e), W(e)))",
		Abbrev: Abbrev{
			// A label of a product pairs a label of each factor, at its even and its odd places. A local
			// matrix M of the first factor acts on the product as its Kronecker product with the
			// identity: M between the even halves of two labels whose odd halves agree, nothing between
			// two whose odd halves differ.
			{Name: "kronecker", Text: "λR:ring_ops(A). λM:((num → num) → (num → num) → A). λa b:(num → num). " +
				"    COND(«odd»(a) = «odd»(b), M(«even»(a), «even»(b)), R.zero)"},
			// The members of a family multiplied by those of W.
			{Name: "withW", Text: "λU:(D → site_tensor(A, B)). λe:D. site_product(field_ring(K), U(e), W(e))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		restricted Fact,
		W *Arrow[D, SiteTensor[A, B]],
		onW, sameLabels Fact,
	) {
		ring := field.RingOn.Read(isField)
		nonempty := a.Unless(
			a.TermAs[Bool]("E = ∅"),
			"with no index there is nothing to restrict",
			Given(func(b *Argument, empty Fact) {
				b.Show(
					"no member to place on S, and no member for a step to change",
					Unfold(SimultaneousRestrictionDef),
					By(empty, closure.ReflexiveTransitiveClosureStep, set_basic.NotInEmpty))
			}))
		d, member := a.ObtainAs[D](
			"E has a member d",
			"∃d:D. d ∈ E",
			BySets(nonempty))
		parts := a.Conjuncts(
			a.Unfolded(restricted, SimultaneousRestrictionDef),
			"the members of Y are tensors on S",
			"a chain of family steps runs from Y to X")
		sourceOn, chain := parts[0], parts[1]
		labelsAt := a.Have(
			"the product of a map at s of a member with W has at s the labels it has at d",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), W(e)).labels( " +
					"    s) = " +
					"site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(d)), W(d)).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]()
				b.FixAs[B]()
				b.FixAs[Set[Fun[Nat, Nat]]]()
				b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]()
				e := b.FixAs[D]()
				inE := b.Assume()
				b.Show(
					"the map's labels at s are L at every index, and W's are the same at e and at d",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(sameLabels.At(e, d), inE, member))
			}))
		kronecker := a.Have(
			"on the products, a map at s of the first factor is the Kronecker map, with the labels it has at d",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A). " +
					"∀e:D.",
				Hypotheses: []string{
					"∀c:D. c ∈ E ⇒ site_tensor_on(field_ring(K), S, V(c))",
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier",
					"e ∈ E",
				},
				Conclusion: "site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(e)), W(e)) = " +
					"site_map(field_ring(K), " +
					"    s, " +
					"    site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(d)), W(d)).labels(s), " +
					"    «kronecker»(field_ring(K), M), " +
					"    site_product(field_ring(K), V(e), W(e)))",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Fun[D, SiteTensor[A, B]]]()
				s := b.FixAs[B]()
				L := b.FixAs[Set[Fun[Nat, Nat]]]()
				M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]()
				e := b.FixAs[D]()
				given := b.Conjuncts(
					b.Assume(),
					"the members of V are tensors on S",
					"s is a site of S",
					"L is finite",
					"M has its entries in K",
					"e is an index")
				onV, siteS, finiteL, entriesM, inE := given[0], given[1], given[2], given[3], given[4]
				b.Show(
					"ProductMapKronecker at the e-th members, whose labels at s are those at d",
					By(
						onV.At(e),
						inE,
						onW.At(e),
						siteS,
						finiteL,
						entriesM,
						labelsAt.At(V, s, L, M, e),
						At(
							Read(tensor_restriction.ProductMapKronecker, ring),
							S,
							b.TermAs[SiteTensor[A, B]]("V(e)"),
							b.TermAs[SiteTensor[A, B]]("W(e)"),
							s,
							L,
							M)))
			}))
		stepBack := a.Have(
			"a family step back from a family on S lies on S, and lifts to a stretch of the products",
			Statement{
				Binders: "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{
					"«familyStep»(U, V)",
					"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, V(e))",
				},
				Conclusion: "(∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, U(e))) ∧ " +
					"reflexive_transitive_closure(«familyStep», «withW»(U), «withW»(V))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]()
				V := b.FixAs[Fun[D, SiteTensor[A, B]]]()
				given := b.Conjuncts(
					b.Assume(),
					"U is one family step from V",
					"the members of V are tensors on S")
				stepUV := given[0]
				onV := given[1]
				b.Show(
					"the step is no change or one site map",
					stepUV.SplitDisj(
						LeftHolds(
							"no change on E: U lies on S, and so do the products, which agree on E",
							Given(func(c *Argument, same Fact) {
								c.Show(
									"U agrees with V on E",
									By(Normalized, same, onV, closure.ReflexiveTransitiveClosureStep))
							})),
						RightHolds(
							"one integral site map at s: it keeps U on S and is the Kronecker map on the products",
							Given(func(c *Argument, mapped Fact) {
								s, L, M, local := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
									mapped, "s", "L", "M")
								data := c.Conjuncts(
									local,
									"s is a site of S",
									"L is finite",
									"M has integral entries in K",
									"U is the map of V at s on E")
								siteS, finiteL, integralM, mapUV := data[0], data[1], data[2], data[3]
								onU := c.Have(
									"a site map keeps each member a tensor on S",
									"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, U(e))",
									By(mapUV, onV, siteS, finiteL, integralM, site_tensor.MapOn.Read(ring)))
								productLabels := c.Have(
									"the product at d has finitely many labels at s",
									"finite(site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(d)), W(d)).labels(s))",
									By(
										siteS,
										finiteL,
										integralM,
										onV.At(d),
										onW.At(d),
										member,
										site_tensor.MapOn.Read(ring),
										site_tensor.ProductOn.Read(ring),
										site_tensor.OnLabelsFinite))
								entries := c.Have(
									"the Kronecker matrix has the map's entries or zero, so integral ones",
									"∀u v:(num → num). "+
										"    «kronecker»(field_ring(K), M, u, v) ∈ K.carrier ∧ "+
										"    («kronecker»(field_ring(K), M, u, v) = K.zero ∨ ν(«kronecker»(field_ring(K), M, u, v)) ≤ &0)",
									By(integralM, comm_ring.ZeroIn.Read(ring)))
								lifted := c.Have(
									"so the products take one family step, the Kronecker matrix at s",
									"«familyStep»(«withW»(U), «withW»(V))",
									Derive(func(e *Argument) {
										e.Do(Right())
										e.Take(s)
										e.Take(e.TermAs[Set[Fun[Nat, Nat]]](
											"site_product(field_ring(K), site_map(field_ring(K), s, L, M, V(d)), W(d)).labels(s)"))
										e.Take(e.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«kronecker»(field_ring(K), M)"))
										e.Show(
											"each member's product is the Kronecker map of the product before the step",
											By(siteS, productLabels, entries, mapUV, onV, finiteL, integralM, kronecker.At(V, s, L, M)))
									}))
								c.Show(
									"U lies on S, and the products take that one step",
									By(onU, lifted, closure.ReflexiveTransitiveClosureStep))
							}))))
			}))
		passes := a.Have(
			"lying on S and reaching the products of Y pass back "+
				"along a family step, the stretch it lifts to first",
			Statement{
				Binders: "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{
					"«familyStep»(U, V)",
					"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, V(e))",
					"reflexive_transitive_closure(«familyStep», «withW»(V), «withW»(Y))",
				},
				Conclusion: "(∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, U(e))) ∧ " +
					"reflexive_transitive_closure(«familyStep», «withW»(U), «withW»(Y))",
			},
			By(stepBack, closure.ReflexiveTransitiveClosureTransitive))
		atY := a.Have(
			"Y lies on S, and its products reach themselves in no step",
			"(∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))) ∧ "+
				"reflexive_transitive_closure(«familyStep», «withW»(Y), «withW»(Y))",
			By(sourceOn, closure.ReflexiveTransitiveClosureDef))
		atX := a.Have(
			"lying on S and reaching the products of Y pass back along the chain from Y to X",
			"(∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e))) ∧ "+
				"reflexive_transitive_closure(«familyStep», «withW»(X), «withW»(Y))",
			By(
				passes,
				chain,
				atY,
				Where(
					closure.ReflexiveTransitiveClosureReflects,
					"P",
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]](
						"λV:(D → site_tensor(A, B)). "+
							"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, V(e))) ∧ "+
							"    reflexive_transitive_closure(«familyStep», «withW»(V), «withW»(Y))")).
					Where("u", X).
					Where("v", Y)))
		a.Show(
			"the products of Y lie on S, and the chain of the products runs from them to those of X",
			By(atX, sourceOn, onW, SimultaneousRestrictionDef, site_tensor.ProductOn.Read(ring)))
	}),
})}

// SimultaneousRestrictionProductSwap — the products of the members of two families on S, each
// family's members carrying one set of labels, restrict simultaneously to the products in the other
// order: exchanging the two halves of every label carries a label of the product to one of the
// product in the other order, and a choice of the first product's labels to one of the second's
// with the same coefficient, the ring's multiplication being commutative; the products in either
// order have the same labels at every index, so the renaming is one for all
// (SimultaneousRestrictionLabelMap).
var SimultaneousRestrictionProductSwap = simultaneousRestrictionProductSwapThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionProductSwap",
	Key:  "prop_589a72ed1f3de618",
	Reading: "Exchanging the factors of the products of two families is a " +
		"simultaneous integral restriction, the halves of every label exchanged.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e)) ∧ site_tensor_on(field_ring(K), S, Y(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels ∧ Y(d).labels = Y(e).labels",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_product(field_ring(K), X(e), Y(e)), " +
			"    λe:D. site_product(field_ring(K), Y(e), X(e)))",
		Abbrev: Abbrev{
			{Name: "swapped", Text: "λw:(num → num). label_pair(λk:num. w(2 * k + 1), λk:num. w(2 * k))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		onBoth, sameLabels Fact,
	) {
		ring := field.RingOn.Read(isField)
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		onProducts := a.Have(
			"the products in either order are tensors on S",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_tensor_on(field_ring(K), S, site_product(field_ring(K), X(e), Y(e))) ∧ " +
					"site_tensor_on(field_ring(K), S, site_product(field_ring(K), Y(e), X(e)))",
			},
			By(onBoth, site_tensor.ProductOn.Read(ring)))
		productLabels := a.Have(
			"the products of members with the same labels have the same labels",
			Statement{
				Binders:    "∀d e:D.",
				Hypotheses: []string{"d ∈ E", "e ∈ E"},
				Conclusion: "site_product(field_ring(K), X(d), Y(d)).labels = " +
					"site_product(field_ring(K), X(e), Y(e)).labels ∧ " +
					"site_product(field_ring(K), Y(d), X(d)).labels = site_product(field_ring(K), Y(e), X(e)).labels",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[D]("d")
				e := b.FixAs[D]("e")
				indices := b.Assume()
				same := b.Conjuncts(
					GroupPremises(indices, sameLabels.At(d, e)),
					"X(d) has the labels of X(e)",
					"and Y(d) those of Y(e)")
				sameX, sameY := same[0], same[1]
				ops := b.Term("field_ring(K)")
				b.Show(
					"a product reads only the labels of its factors",
					By(
						sameX,
						sameY,
						At(
							site_tensor.ProductSameLabels, ops, b.Term("X(d)"), b.Term("X(e)"), b.Term("Y(d)"), b.Term("Y(e)")),
						At(
							site_tensor.ProductSameLabels,
							ops,
							b.Term("Y(d)"),
							b.Term("Y(e)"),
							b.Term("X(d)"),
							b.Term("X(e)"))))
			}))
		swapLabel := a.Have(
			"the halves of a label of the product are labels of the two factors, read in the other order",
			Statement{
				Binders:    "∀e:D. ∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"e ∈ E", "s ∈ S", "w ∈ site_product(field_ring(K), X(e), Y(e)).labels(s)"},
				Conclusion: "«swapped»(w) ∈ site_product(field_ring(K), Y(e), X(e)).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]()
				s := b.FixAs[B]()
				w := b.FixAs[Fun[Nat, Nat]]()
				given := b.Conjuncts(
					b.Assume(),
					"e is an index",
					"s is a site of S",
					"w is a label of the product at s")
				labelW := given[2]
				b.Show(
					"exchange the halves",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(
						labelW,
						site_tensor.ProductLabelHalves.At(
							ops,
							b.TermAs[SiteTensor[A, B]]("X(e)"),
							b.TermAs[SiteTensor[A, B]]("Y(e)"),
							s,
							w)))
			}))
		coefficients := a.Have(
			"swapping the halves keeps every coefficient",
			Statement{
				Binders: "∀e:D. ∀y:(B → num → num).",
				Hypotheses: []string{
					"e ∈ E",
					"y ∈ indexed_functions(S, λs:B. λk:num. 0, site_product(field_ring(K), X(e), Y(e)).labels)",
				},
				Conclusion: "site_product(field_ring(K), X(e), Y(e)).coeff(y) = " +
					"site_product(field_ring(K), Y(e), X(e)).coeff(λs:B. COND(s ∈ S, «swapped»(y(s)), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[D]()
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				given := b.Conjuncts(
					b.Assume(),
					"e is an index",
					"y is a choice of the product's labels on S")
				inE, choiceY := given[0], given[1]
				onE := b.Conjuncts(
					GroupPremises(inE, onBoth.At(e)),
					"X(e) is a tensor on S",
					"and so is Y(e)")
				onX, onY := onE[0], onE[1]
				Xe := b.TermAs[SiteTensor[A, B]]("X(e)")
				Ye := b.TermAs[SiteTensor[A, B]]("Y(e)")
				product := b.TermAs[SiteTensor[A, B]]("site_product(field_ring(K), X(e), Y(e))")
				inactive := b.Have(
					"off S the choice already carries the zero label, whose halves are zero",
					"(λs:B. COND(s ∈ S, «swapped»(y(s)), λk:num. 0)) = λs:B. «swapped»(y(s))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[B]("s")
						c.Cases(c.TermAs[Bool]("s ∈ S"))
						c.When(
							"on S the swapped label is kept",
							func(d *Argument, active Fact) {
								d.Show(
									"the condition holds",
									By(active))
							})
						c.Otherwise(
							"off S the label is zero, and so is its swap",
							func(d *Argument, outside Fact) {
								d.Show(
									"the swapped zero label is zero",
									ByIndex(Normalized, outside, choiceY, site_tensor.LabelPairZero))
							})
					}))
				even := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k)")
				odd := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k + 1)")
				b.Show(
					"both coefficients are the product of the factors' coefficients at the halves",
					inactive.Rw(),
					By(
						choiceY,
						onX,
						onY,
						At(site_tensor.ProductOn.Read(ring), S, Xe, Ye),
						At(site_tensor.WordLabelAtSite, ops, S, product, y),
						site_tensor.ProductWordComponents.At(ops, Xe, Ye, y),
						site_tensor.ProductCoeffPairing.At(ops, Ye, Xe, odd, even),
						At(
							comm_ring.MulCommOn.Read(ring),
							b.TermAs[A]("X(e).coeff(λs:B. λk:num. y(s, 2 * k))"),
							b.TermAs[A]("Y(e).coeff(λs:B. λk:num. y(s, 2 * k + 1))")),
						At(site_tensor.OnCoeffIn.Read(ring), S, Xe, even),
						At(site_tensor.OnCoeffIn.Read(ring), S, Ye, odd)))
			}))
		a.Show(
			"rename the labels of the products by exchanging their halves, the same renaming for every index",
			By(
				isField,
				oneIntegral,
				onProducts,
				productLabels,
				swapLabel,
				coefficients,
				At(
					SimultaneousRestrictionLabelMap,
					K,
					ν,
					S,
					E,
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_product(field_ring(K), X(e), Y(e))"),
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_product(field_ring(K), Y(e), X(e))"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «swapped»"))))
	}),
})}
