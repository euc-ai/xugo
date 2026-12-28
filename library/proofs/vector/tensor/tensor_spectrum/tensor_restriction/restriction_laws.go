package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// MutualRestrictionEquivalence — restricting in both directions is an equivalence on the tensors
// on a set of sites: restriction is reflexive and transitive there, and the pair of directions is
// symmetric by its form.
var MutualRestrictionEquivalence = mutualRestrictionEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "MutualRestrictionEquivalence",
	Key:  "prop_e569c5fd5ebf9791",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀J:set(B). equivalence_on(«tensorDomain»(R, J), «mutualRestriction»(R, J))",
		func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]]) {
			a.Show(
				"restriction is reflexive and transitive on the tensors on the sites",
				Unfold(equivalence.EquivalenceOn),
				SplitConjAll(
					Case(
						"each tensor restricts to itself",
						Derive(func(b *Argument) {
							b.FixAs[SiteTensor[A, B]]("T")
							onSites := b.Assume()
							b.Show(
								"restriction is reflexive",
								ByStructure(onSites))
						})),
					Case(
						"the two directions exchange",
						Derive(func(b *Argument) {
							b.FixAs[SiteTensor[A, B]]("T")
							b.FixAs[SiteTensor[A, B]]("U")
							b.Assume()
							both := b.Assume()
							b.Show(
								"read the pair in the other order",
								By(both))
						})),
					Case(
						"restrictions compose in both directions",
						Derive(func(b *Argument) {
							b.FixAs[SiteTensor[A, B]]("T")
							b.FixAs[SiteTensor[A, B]]("U")
							b.FixAs[SiteTensor[A, B]]("V")
							b.Assume()
							both := b.Assume()
							b.Show(
								"restriction is transitive",
								ByStructure(both))
						}))))
		}),
})}

// ProductCommutativeUpToRestriction — over a commutative ring the tensor product of two tensors on a
// set of sites restricts to the product in the other order: exchanging the two halves of every
// label carries each word to a word of the swapped product with the same coefficient.
var ProductCommutativeUpToRestriction = productCommutativeUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProductCommutativeUpToRestriction",
	Key:  "prop_b92956b73b58912",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "site_restriction(R, J, site_product(R, T, U), site_product(R, U, T))",
		Abbrev: Abbrev{
			{Name: "swapped", Text: "λw:(num → num). label_pair(λk:num. w(2 * k + 1), λk:num. w(2 * k))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		swapLabel := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{"w ∈ site_product(R, T, U).labels(s)"},
			Conclusion: "«swapped»(w) ∈ site_product(R, U, T).labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			T, U *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			labelled Fact,
		) {
			a.Show(
				"the halves of the label are labels of the two factors, read in the other order",
				Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
				BySets(labelled, site_tensor.ProductLabelHalves.At(R, T, U, s, w)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			onT, onU Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")
			coefficients := a.Have(
				"swapping the halves keeps every coefficient",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «Words»(J, site_product(R, T, U).labels)"},
					Conclusion: "site_product(R, T, U).coeff(y) = " +
						"site_product(R, U, T).coeff(λs:B. COND(s ∈ J, «swapped»(y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					word := b.Assume()
					inactive := b.Have(
						"inactive sites already carry the empty label",
						"(λs:B. COND(s ∈ J, «swapped»(y(s)), λk:num. 0)) = λs:B. «swapped»(y(s))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[B]("s")
							c.Cases(c.TermAs[Bool]("s ∈ J"))
							c.When(
								"an active site keeps the swapped label",
								func(d *Argument, active Fact) {
									d.Show(
										"the condition holds",
										By(active))
								})
							c.Otherwise(
								"an inactive site has the empty label, whose halves are empty",
								func(d *Argument, outside Fact) {
									d.Show(
										"the empty label swapped is the empty label",
										ByIndex(Normalized, outside, word, site_tensor.LabelPairZero))
								})
						}))
					even := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k)")
					odd := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. y(s, 2 * k + 1)")
					b.Show(
						"both coefficients are the product of the factors' coefficients at the halves",
						inactive.Rw(),
						By(
							word,
							onT,
							onU,
							At(site_tensor.ProductOn.Read(R), J, T, U),
							At(site_tensor.WordLabelAtSite, ops, J, product, y),
							site_tensor.ProductWordComponents.At(ops, T, U, y),
							site_tensor.ProductCoeffPairing.At(ops, U, T, odd, even),
							At(
								comm_ring.MulCommOn.Read(R),
								b.TermAs[A]("T.coeff(λs:B. λk:num. y(s, 2 * k))"),
								b.TermAs[A]("U.coeff(λs:B. λk:num. y(s, 2 * k + 1))")),
							At(site_tensor.OnCoeffIn.Read(R), J, T, even),
							At(site_tensor.OnCoeffIn.Read(R), J, U, odd)))
				}))
			a.Show(
				"relabel the product by swapping the halves of every label",
				By(
					At(swapLabel, ops, T, U),
					coefficients,
					onT,
					onU,
					At(site_tensor.ProductOn.Read(R), J, T, U),
					At(site_tensor.ProductOn.Read(R), J, U, T),
					At(
						site_tensor.RestrictionByLabelMap.Read(R),
						J,
						product,
						a.TermAs[SiteTensor[A, B]]("site_product(R, U, T)"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «swapped»"))))
		})
	}),
})}

// ProductAssociativeUpToRestriction — over a commutative ring the two bracketings of a triple tensor
// product of tensors on a set of sites restrict to each other: regrouping the halves of every label
// is a bijection of the labels, inverted by the opposite regrouping, and keeps the coefficients by
// associativity of the ring's multiplication.
var ProductAssociativeUpToRestriction = productAssociativeUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProductAssociativeUpToRestriction",
	Key:  "prop_38ab213fcd4cea63",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V H:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, V)",
			"site_tensor_on(R, J, H)",
		},
		Conclusion: "site_restriction(R, " +
			"    J, " +
			"    site_product(R, site_product(R, T, V), H), " +
			"    site_product(R, T, site_product(R, V, H))) ∧ " +
			"site_restriction(R, " +
			"    J, " +
			"    site_product(R, T, site_product(R, V, H)), " +
			"    site_product(R, site_product(R, T, V), H))",
		Abbrev: Abbrev{
			{Name: "toRight", Text: "λw:(num → num). " +
				"    label_pair(«tag»(«tag»(w)), label_pair(«payload»(«tag»(w)), «payload»(w)))"},
			{Name: "toLeft", Text: "λw:(num → num). " +
				"    label_pair(label_pair(«tag»(w), «tag»(«payload»(w))), «payload»(«payload»(w)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		associateRight := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀T V H:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{"w ∈ site_product(R, site_product(R, T, V), H).labels(s)"},
			Conclusion: "«toRight»(w) ∈ site_product(R, T, site_product(R, V, H)).labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			T, V, H *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			labelled Fact,
		) {
			paired := site_tensor.LabelPairEval
			first := a.TermAs[Fun[Nat, Nat]]("«tag»(w)")
			middle := a.TermAs[Fun[Nat, Nat]]("«payload»(«tag»(w))")
			last := a.TermAs[Fun[Nat, Nat]]("«payload»(w)")
			outer := a.Have(
				"the label splits into a label of the inner product and one of the last factor",
				"«tag»(w) ∈ site_product(R, T, V).labels(s) ∧ "+
					"«payload»(w) ∈ H.labels(s) ∧ "+
					"label_pair(«tag»(w), «payload»(w)) = w",
				By(
					labelled,
					site_tensor.ProductLabelHalves.At(R, a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)"), H, s, w)))
			inner := a.Have(
				"the inner label splits into labels of the first two factors",
				"«tag»(«tag»(w)) ∈ T.labels(s) ∧ "+
					"«payload»(«tag»(w)) ∈ V.labels(s) ∧ "+
					"label_pair(«tag»(«tag»(w)), «payload»(«tag»(w))) = «tag»(w)",
				By(outer, site_tensor.ProductLabelHalves.At(R, T, V, s, first)))
			rightPair := a.Have(
				"the last two labels pair to a label of the right product",
				"label_pair(«payload»(«tag»(w)), «payload»(w)) ∈ site_product(R, V, H).labels(s)",
				By(
					outer,
					inner,
					site_tensor.ProductLabelHalves.At(
						R, V, H, s, a.TermAs[Fun[Nat, Nat]]("label_pair(«payload»(«tag»(w)), «payload»(w))")),
					At(paired, middle, last)))
			a.Show(
				"pair the first label with the right pair",
				By(
					rightPair,
					outer,
					inner,
					site_tensor.ProductLabelHalves.At(
						R,
						T,
						a.TermAs[SiteTensor[A, B]]("site_product(R, V, H)"),
						s,
						a.TermAs[Fun[Nat, Nat]]("«toRight»(w)")),
					At(paired, a.TermAs[Fun[Nat, Nat]]("«tag»(«tag»(w))"),
						a.TermAs[Fun[Nat, Nat]]("label_pair(«payload»(«tag»(w)), «payload»(w))"))))
		})

		associateLeft := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀T V H:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{"w ∈ site_product(R, T, site_product(R, V, H)).labels(s)"},
			Conclusion: "«toLeft»(w) ∈ site_product(R, site_product(R, T, V), H).labels(s) ∧ " +
				"«toRight»(«toLeft»(w)) = w",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			T, V, H *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
			labelled Fact,
		) {
			paired := site_tensor.LabelPairEval
			first := a.TermAs[Fun[Nat, Nat]]("«tag»(w)")
			middle := a.TermAs[Fun[Nat, Nat]]("«tag»(«payload»(w))")
			last := a.TermAs[Fun[Nat, Nat]]("«payload»(«payload»(w))")
			leftPair := a.TermAs[Fun[Nat, Nat]]("label_pair(«tag»(w), «tag»(«payload»(w)))")
			outer := a.Have(
				"the label splits into a label of the first factor and one of the inner product",
				"«tag»(w) ∈ T.labels(s) ∧ "+
					"«payload»(w) ∈ site_product(R, V, H).labels(s) ∧ "+
					"label_pair(«tag»(w), «payload»(w)) = w",
				By(
					labelled,
					site_tensor.ProductLabelHalves.At(R, T, a.TermAs[SiteTensor[A, B]]("site_product(R, V, H)"), s, w)))
			inner := a.Have(
				"the inner label splits into labels of the last two factors",
				"«tag»(«payload»(w)) ∈ V.labels(s) ∧ "+
					"«payload»(«payload»(w)) ∈ H.labels(s) ∧ "+
					"label_pair(«tag»(«payload»(w)), «payload»(«payload»(w))) = «payload»(w)",
				By(outer, site_tensor.ProductLabelHalves.At(R, V, H, s, a.TermAs[Fun[Nat, Nat]]("«payload»(w)"))))
			leftLabel := a.Have(
				"the first two labels pair to a label of the left product",
				"label_pair(«tag»(w), «tag»(«payload»(w))) ∈ site_product(R, T, V).labels(s)",
				By(
					outer,
					inner,
					site_tensor.ProductLabelHalves.At(R, T, V, s, leftPair),
					At(paired, first, middle)))
			a.Show(
				"the regrouped label lies in the left product and regroups back",
				SplitConj(
					Case(
						"pair the left pair with the last label",
						By(
							leftLabel,
							outer,
							inner,
							site_tensor.ProductLabelHalves.At(
								R,
								a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)"),
								H,
								s,
								a.TermAs[Fun[Nat, Nat]]("«toLeft»(w)")),
							At(paired, leftPair, last))),
					Case(
						"regrouping to the right undoes the regrouping to the left",
						Derive(func(b *Argument) {
							halves := b.Have(
								"the halves of the regrouped label are the left pair and the last label",
								"«toRight»(«toLeft»(w)) = "+
									"label_pair(«tag»(w), label_pair(«tag»(«payload»(w)), «payload»(«payload»(w))))",
								By(At(paired, leftPair, last), At(paired, first, middle)))
							b.Show(
								"the inner and outer pairs rebuild the label",
								By(halves, leftLabel, outer, inner))
						}))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V, H *Expr[SiteTensor[A, B]],
			onT, onV, onH Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			leftInner := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
			rightInner := a.TermAs[SiteTensor[A, B]]("site_product(R, V, H)")
			leftProduct := a.TermAs[SiteTensor[A, B]]("site_product(R, site_product(R, T, V), H)")
			rightProduct := a.TermAs[SiteTensor[A, B]]("site_product(R, T, site_product(R, V, H))")
			onLeft := a.Have(
				"the left bracketing lies on the sites",
				"site_tensor_on(R, J, site_product(R, site_product(R, T, V), H))",
				ByStructure(R, onT, onV, onH))
			onRight := a.Have(
				"the right bracketing lies on the sites",
				"site_tensor_on(R, J, site_product(R, T, site_product(R, V, H)))",
				ByStructure(R, onT, onV, onH))
			coefficients := a.Have(
				"regrouping keeps every coefficient",
				Statement{
					Binders: "∀y:(B → num → num).",
					Hypotheses: []string{
						"y ∈ «Words»(J, site_product(R, site_product(R, T, V), H).labels)",
					},
					Conclusion: "site_product(R, site_product(R, T, V), H).coeff(y) = " +
						"site_product(R, T, site_product(R, V, H)).coeff(λs:B. COND(s ∈ J, «toRight»(y(s)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					word := b.Assume()
					firstWord := b.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. y(t, 2 * k)")
					outer := b.Have(
						"the word splits into a word of the inner product and one of the last factor",
						"(∀s:B. «tag»(y(s)) ∈ site_product(R, T, V).labels(s)) ∧ "+
							"(∀s:B. «payload»(y(s)) ∈ H.labels(s)) ∧ "+
							"(λt:B. label_pair(«tag»(y(t)), «payload»(y(t)))) = y ∧ "+
							"site_product(R, site_product(R, T, V), H).coeff(y) = "+
							"site_product(R, T, V).coeff(λt:B. «tag»(y(t))) * H.coeff(λt:B. «payload»(y(t)))",
						By(
							word,
							onLeft,
							At(site_tensor.WordLabelAtSite, ops, J, leftProduct, y),
							site_tensor.ProductWordComponents.At(ops, leftInner, H, y)))
					inner := b.Have(
						"the inner word splits into words of the first two factors",
						"(∀s:B. «tag»(«tag»(y(s))) ∈ T.labels(s)) ∧ "+
							"(∀s:B. «payload»(«tag»(y(s))) ∈ V.labels(s)) ∧ "+
							"(λt:B. label_pair(«tag»(«tag»(y(t))), «payload»(«tag»(y(t))))) = (λt:B. «tag»(y(t))) ∧ "+
							"site_product(R, T, V).coeff(λt:B. «tag»(y(t))) = "+
							"T.coeff(λt:B. «tag»(«tag»(y(t)))) * V.coeff(λt:B. «payload»(«tag»(y(t))))",
						By(outer, site_tensor.ProductWordComponents.At(ops, T, V, firstWord)))
					inactive := b.Have(
						"inactive sites already carry the empty label",
						"(λs:B. COND(s ∈ J, «toRight»(y(s)), λk:num. 0)) = λs:B. «toRight»(y(s))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[B]("s")
							c.Cases(c.TermAs[Bool]("s ∈ J"))
							c.When(
								"an active site keeps the regrouped label",
								func(d *Argument, active Fact) {
									d.Show(
										"the condition holds",
										By(active))
								})
							c.Otherwise(
								"an inactive site has the empty label, whose regrouping is empty",
								func(d *Argument, outside Fact) {
									d.Show(
										"the empty label regrouped is the empty label",
										ByIndex(outside, word, site_tensor.LabelPairZero))
								})
						}))
					middleWord := b.TermAs[Fun2[B, Nat, Nat]]("λt:B. «payload»(«tag»(y(t)))")
					lastWord := b.TermAs[Fun2[B, Nat, Nat]]("λt:B. «payload»(y(t))")
					rightWord := b.TermAs[Fun2[B, Nat, Nat]](
						"λt:B. label_pair(«payload»(«tag»(y(t))), «payload»(y(t)))")
					rightLabelled := b.Have(
						"the last two labels pair to a label of the right inner product at every site",
						"∀s:B. label_pair(«payload»(«tag»(y(s))), «payload»(y(s))) ∈ site_product(R, V, H).labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Show(
								"pair the two labels at the site",
								By(
									outer,
									inner,
									site_tensor.ProductLabelHalves.At(
										ops, V, H, s, c.TermAs[Fun[Nat, Nat]]("label_pair(«payload»(«tag»(y(s))), «payload»(y(s)))")),
									At(site_tensor.LabelPairEval, c.TermAs[Fun[Nat, Nat]]("«payload»(«tag»(y(s)))"),
										c.TermAs[Fun[Nat, Nat]]("«payload»(y(s))"))))
						}))
					rightInnerCoefficient := b.Have(
						"the right inner product's coefficient is the product of the last two",
						"site_product(R, V, H).coeff(λt:B. label_pair(«payload»(«tag»(y(t))), «payload»(y(t)))) = "+
							"V.coeff(λt:B. «payload»(«tag»(y(t)))) * H.coeff(λt:B. «payload»(y(t)))",
						By(outer, inner, site_tensor.ProductCoeffPairing.At(ops, V, H, middleWord, lastWord)))
					rightCoefficient := b.Have(
						"the right bracketing's coefficient is the first factor's times the right inner one's",
						"site_product(R, T, site_product(R, V, H)).coeff(λs:B. «toRight»(y(s))) = "+
							"T.coeff(λt:B. «tag»(«tag»(y(t)))) * "+
							"site_product(R, V, H).coeff(λt:B. label_pair(«payload»(«tag»(y(t))), «payload»(y(t))))",
						By(
							outer,
							inner,
							rightLabelled,
							site_tensor.ProductCoeffPairing.At(
								ops, T, rightInner, b.TermAs[Fun2[B, Nat, Nat]]("λt:B. «tag»(«tag»(y(t)))"), rightWord)))
					regroup := b.Have(
						"multiplication in the ring is associative",
						"T.coeff(λt:B. «tag»(«tag»(y(t)))) * "+
							"V.coeff(λt:B. «payload»(«tag»(y(t)))) * "+
							"H.coeff(λt:B. «payload»(y(t))) = "+
							"T.coeff(λt:B. «tag»(«tag»(y(t)))) * "+
							"(V.coeff(λt:B. «payload»(«tag»(y(t)))) * H.coeff(λt:B. «payload»(y(t))))",
						By(
							onT,
							onV,
							onH,
							At(site_tensor.OnCoeffIn.Read(R), J, T, b.TermAs[Fun2[B, Nat, Nat]]("λt:B. «tag»(«tag»(y(t)))")),
							At(site_tensor.OnCoeffIn.Read(R), J, V, middleWord),
							At(site_tensor.OnCoeffIn.Read(R), J, H, lastWord),
							At(
								ring.MulAssocOn.Read(comm_ring.RingOn.Read(R)),
								b.TermAs[A]("T.coeff(λt:B. «tag»(«tag»(y(t))))"),
								b.TermAs[A]("V.coeff(λt:B. «payload»(«tag»(y(t))))"),
								b.TermAs[A]("H.coeff(λt:B. «payload»(y(t)))"))))
					b.Show(
						"both bracketings give the same product of the three coefficients",
						By(rightCoefficient, rightInnerCoefficient, outer, inner, regroup, inactive))
				}))
			a.Show(
				"regroup the labels in both directions",
				By(
					At(associateLeft, ops, T, V, H),
					At(associateRight, ops, T, V, H),
					coefficients,
					onRight,
					onLeft,
					At(
						site_tensor.RestrictionBothWays.Read(R),
						J,
						leftProduct,
						rightProduct,
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «toRight»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «toLeft»"))))
		})
	}),
})}

// DirectSumCommutativeUpToRestriction — over a commutative ring the direct sums of two tensors on a
// nonempty set of sites in the two orders restrict to each other: exchanging the summand tag of
// every label is an involution of the labels, and a word keeps its payload and its coefficient.
var DirectSumCommutativeUpToRestriction = directSumCommutativeUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name: "DirectSumCommutativeUpToRestriction",
	Key:  "prop_335222a7efba66fa",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, V)",
		},
		Conclusion: "site_restriction(R, J, site_direct_sum(R, J, T, V), site_direct_sum(R, J, V, T)) ∧ " +
			"site_restriction(R, J, site_direct_sum(R, J, V, T), site_direct_sum(R, J, T, V))",
		Abbrev: Abbrev{
			{Name: "flip", Text: "λw:(num → num). " +
				"    label_pair(COND(«tag»(w) = number_label(0), number_label(1), number_label(0)), «payload»(w))"},
			{Name: "flippedWord", Text: "λJ:set(B). λy:(B → num → num). λs:B. " +
				"    COND(s ∈ J, «flip»(y(s)), λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		flipTaggedLabel := ctx.Lemma(
			"∀u:(num → num). "+
				"    «flip»(label_pair(number_label(0), u)) = label_pair(number_label(1), u) ∧ "+
				"    «flip»(label_pair(number_label(1), u)) = label_pair(number_label(0), u)",
			func(a *Argument, u *Arrow[Nat, Nat]) {
				a.Show(
					"the tag and payload of a tagged label are read off its halves",
					SplitConj(
						Case(
							"the first tag becomes the second",
							By(site_tensor.LabelPairEval)),
						Case(
							"the second tag becomes the first",
							By(SummandTagsDistinct, site_tensor.LabelPairEval))))
			})

		flipLabel := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T V:site_tensor(A, B). ∀s:B. ∀w:(num → num).",
			Hypotheses: []string{"s ∈ J", "w ∈ site_direct_sum(R, J, T, V).labels(s)"},
			Conclusion: "«flip»(w) ∈ site_direct_sum(R, J, V, T).labels(s) ∧ " +
				"«flip»(«flip»(w)) = w ∧ " +
				"«payload»(«flip»(w)) = «payload»(w) ∧ " +
				"(«tag»(«flip»(w)) = number_label(0) ⇔ «tag»(w) = number_label(1)) ∧ " +
				"(«tag»(«flip»(w)) = number_label(1) ⇔ «tag»(w) = number_label(0))",
		}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T, V *Expr[SiteTensor[A, B]], s *Expr[B],
			w *Arrow[Nat, Nat], active, labelled Fact) {
			payload := a.TermAs[Fun[Nat, Nat]]("«payload»(w)")
			zero := a.TermAs[Fun[Nat, Nat]]("number_label(0)")
			one := a.TermAs[Fun[Nat, Nat]]("number_label(1)")
			summand := a.Have(
				"the label carries one of the two tags over a label of its summand",
				"«payload»(w) ∈ T.labels(s) ∧ w = label_pair(number_label(0), «payload»(w)) ∨ "+
					"(«payload»(w) ∈ V.labels(s) ∧ w = label_pair(number_label(1), «payload»(w)))",
				By(active, labelled, DirectSumLabels.At(R, J, T, V, s, w)))
			flipped := At(flipTaggedLabel, payload)
			readTags := []any{
				At(site_tensor.LabelPairEval, zero, payload),
				At(site_tensor.LabelPairEval, one, payload),
				SummandTagsDistinct,
			}
			a.Do(summand.SplitDisj(
				LeftHolds(
					"a label of the first summand moves to the second",
					Given(func(b *Argument, first Fact) {
						moved := b.Have(
							"the flipped label carries the second tag",
							"«flip»(w) = label_pair(number_label(1), «payload»(w))",
							By(first, flipped))
						inSum := b.Have(
							"the flipped label is a label of the swapped sum",
							"«flip»(w) ∈ site_direct_sum(R, J, V, T).labels(s)",
							Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
							SetTacMembership())
						b.Show(
							"flipping twice restores the label and keeps the payload",
							By(append([]any{first, moved, inSum, flipped}, readTags...)...))
					})),
				RightHolds(
					"a label of the second summand moves to the first",
					Given(func(b *Argument, second Fact) {
						moved := b.Have(
							"the flipped label carries the first tag",
							"«flip»(w) = label_pair(number_label(0), «payload»(w))",
							By(second, flipped))
						inSum := b.Have(
							"the flipped label is a label of the swapped sum",
							"«flip»(w) ∈ site_direct_sum(R, J, V, T).labels(s)",
							Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
							SetTacMembership())
						b.Show(
							"flipping twice restores the label and keeps the payload",
							By(append([]any{second, moved, inSum, flipped}, readTags...)...))
					}))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			T, V *Expr[SiteTensor[A, B]],
			nonempty, onT, onV Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			coefficients := a.Have(
				"flipping keeps every coefficient",
				Statement{
					Binders: "∀y:(B → num → num).",
					Hypotheses: []string{
						"y ∈ «Words»(J, site_direct_sum(R, J, T, V).labels)",
					},
					Conclusion: "site_direct_sum(R, J, T, V).coeff(y) = " +
						"site_direct_sum(R, J, V, T).coeff(«flippedWord»(J, y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					word := b.Assume()
					zero := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")
					flippedWord := b.TermAs[Fun2[B, Nat, Nat]]("«flippedWord»(J, y)")
					sites := b.Have(
						"at each active site the word's label flips",
						Statement{
							Binders:    "∀s:B.",
							Hypotheses: []string{"s ∈ J"},
							Conclusion: "«flip»(y(s)) ∈ site_direct_sum(R, J, V, T).labels(s) ∧ " +
								"«flip»(«flip»(y(s))) = y(s) ∧ " +
								"«payload»(«flip»(y(s))) = «payload»(y(s)) ∧ " +
								"(«tag»(«flip»(y(s))) = number_label(0) ⇔ «tag»(y(s)) = number_label(1)) ∧ " +
								"(«tag»(«flip»(y(s))) = number_label(1) ⇔ «tag»(y(s)) = number_label(0))",
						},
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							active := c.Assume()
							c.Show(
								"read the word's label at the site and flip it",
								ByIndex(
									active,
									word,
									At(flipLabel, ops, J, T, V, s, c.TermAs[Fun[Nat, Nat]]("y(s)")),
									site_tensor.LabelPairEval))
						}))
					flipEverywhere := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. «flip»(y(s))")
					admissible := b.Have(
						"the flipped word, the flipped labels overridden off "+
							"the sites by zero, takes labels of the swapped sum",
						"«flippedWord»(J, y) ∈ «Words»(J, site_direct_sum(R, J, V, T).labels)",
						By(
							sites,
							indexed_functions.OverrideIndexedFunctions.At(
								J,
								flipEverywhere,
								zero,
								b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("site_direct_sum(R, J, V, T).labels")),
							functions.OverrideOnDef.At(J, flipEverywhere, zero)))
					payloads := b.Have(
						"the flipped word carries the same payloads",
						"(λt:B. «payload»(«flippedWord»(J, y, t))) = λt:B. «payload»(y(t))",
						Funext(),
						Derive(func(c *Argument) {
							t := c.FixAs[B]("t")
							c.Cases(c.TermAs[Bool]("t ∈ J"))
							c.When(
								"an active site keeps its payload",
								func(d *Argument, active Fact) {
									d.Show(
										"flipping keeps the payload",
										By(sites.At(t), active))
								})
							c.Otherwise(
								"an inactive site has the empty label",
								func(d *Argument, outside Fact) {
									d.Show(
										"both payloads are zero",
										ByIndex(outside, word))
								})
						}))
					firstTags := b.Have(
						"the word lies in the first summand exactly when the flipped word lies in the second",
						"(∀s:B. s ∈ J ⇒ «tag»(y(s)) = number_label(0)) ⇔ "+
							"(∀s:B. s ∈ J ⇒ «tag»(«flippedWord»(J, y, s)) = number_label(1))",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"a first tag flips to a second tag",
								func(d *Argument, first Fact) {
									s := d.FixAs[B]("s")
									active := d.Assume()
									d.Show(
										"flip the tag at the site",
										By(active, sites.At(s), first.At(s)))
								})
							c.Backward(
								"a second tag flips back to a first tag",
								func(d *Argument, second Fact) {
									s := d.FixAs[B]("s")
									active := d.Assume()
									d.Show(
										"flip the tag at the site",
										By(active, sites.At(s), second.At(s)))
								})
						}))
					secondTags := b.Have(
						"the word lies in the second summand exactly when the flipped word lies in the first",
						"(∀s:B. s ∈ J ⇒ «tag»(y(s)) = number_label(1)) ⇔ "+
							"(∀s:B. s ∈ J ⇒ «tag»(«flippedWord»(J, y, s)) = number_label(0))",
						Derive(func(c *Argument) {
							c.Iff()
							c.Forward(
								"a second tag flips to a first tag",
								func(d *Argument, second Fact) {
									s := d.FixAs[B]("s")
									active := d.Assume()
									d.Show(
										"flip the tag at the site",
										By(active, sites.At(s), second.At(s)))
								})
							c.Backward(
								"a first tag flips back to a second tag",
								func(d *Argument, first Fact) {
									s := d.FixAs[B]("s")
									active := d.Assume()
									d.Show(
										"flip the tag at the site",
										By(active, sites.At(s), first.At(s)))
								})
						}))
					original := b.Have(
						"the sum's coefficient is read off the tags of the word",
						"site_direct_sum(R, J, T, V).coeff(y) = "+
							"COND(∀s:B. s ∈ J ⇒ «tag»(y(s)) = number_label(0), "+
							"    T.coeff(λt:B. «payload»(y(t))), "+
							"    COND(∀s:B. s ∈ J ⇒ «tag»(y(s)) = number_label(1), V.coeff(λt:B. «payload»(y(t))), R.zero))",
						By(word, DirectSumCoefficientByTags.At(ops, J, T, V, y)))
					swapped := b.Have(
						"the swapped sum's coefficient is read off the tags of the flipped word",
						"site_direct_sum(R, J, V, T).coeff(«flippedWord»(J, y)) = "+
							"COND(∀s:B. s ∈ J ⇒ «tag»(«flippedWord»(J, y, s)) = number_label(0), "+
							"    V.coeff(λt:B. «payload»(«flippedWord»(J, y, t))), "+
							"    COND(∀s:B. s ∈ J ⇒ «tag»(«flippedWord»(J, y, s)) = number_label(1), "+
							"        T.coeff(λt:B. «payload»(«flippedWord»(J, y, t))), "+
							"        R.zero))",
						By(admissible, DirectSumCoefficientByTags.At(ops, J, V, T, flippedWord)))
					b.Show(
						"the two tag tests select the same summand coefficient",
						original.Rw(),
						swapped.Rw(),
						payloads.Rw(),
						firstTags.RwRev(),
						secondTags.RwRev(),
						By(nonempty, UniformTagsExclusive.At(J, y)))
				}))
			a.Show(
				"flip the summand tag in both directions",
				By(
					At(flipLabel, ops, J, T, V),
					At(flipLabel, ops, J, V, T),
					coefficients,
					onT,
					onV,
					At(site_tensor.DirectSumOn.Read(R), J, T, V),
					At(site_tensor.DirectSumOn.Read(R), J, V, T),
					At(
						site_tensor.RestrictionBothWays.Read(R),
						J,
						a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)"),
						a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, V, T)"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «flip»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. «flip»"))))
		})
	}),
})}

// LeftSummandRestricts — a tensor on a set of sites is a restriction of its direct sum with another:
// tagging every label as the first summand carries its words into the sum with their coefficients.
var LeftSummandRestricts = leftSummandRestrictsThm{family.Add(registry.ProofEntry{
	Name: "LeftSummandRestricts",
	Key:  "prop_8960f3bbaa656cb2",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T V:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, V)",
		},
		Conclusion: "site_restriction(R, J, T, site_direct_sum(R, J, T, V))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		onT, onV Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		labels := a.Have(
			"tagging a label of the tensor gives a label of the sum",
			Statement{
				Binders:    "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"s ∈ J", "w ∈ T.labels(s)"},
				Conclusion: "label_pair(number_label(0), w) ∈ site_direct_sum(R, J, T, V).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				b.Assume()
				b.Show(
					"the tagged label lies in the first block",
					Simp(Fwd(site_tensor.SiteDirectSumDef), Fwd(site_tensor.SiteLabelsDef)),
					SetTacLegacy())
			}))
		a.Show(
			"restrict to the sum by tagging every label",
			By(
				labels,
				At(site_tensor.DirectSumFirstBlock, ops, J, T, V),
				onT,
				onV,
				At(site_tensor.DirectSumOn.Read(R), J, T, V),
				At(
					site_tensor.RestrictionByLabelMap.Read(R),
					J,
					T,
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, V)"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]](
						"λs:B. λw:(num → num). label_pair(number_label(0), w)"))))
	}),
})}
