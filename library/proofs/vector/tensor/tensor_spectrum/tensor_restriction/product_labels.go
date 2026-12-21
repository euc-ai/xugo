package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// A label of a tensor product at a site pairs a label of each factor: its even places are the first
// factor's label and its odd places the second's. The laws below read a label of a product by its
// halves, a word of a tensor by its labels and a choice of labels as a word, and the product with
// the unit tensor as the tensor itself.

// ProductLabelHalves — a label of a tensor product at a site is exactly a pairing of a label of the
// first factor, read at its even places, with a label of the second, read at its odd places.
var ProductLabelHalves = productLabelHalvesThm{family.Add(registry.ProofEntry{
	Name: "ProductLabelHalves",
	Key:  "prop_26399ba8b0371083",
	Build: family.Theorem("∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀w:(num → num). "+
		"    w ∈ site_product(R, T, U).labels(s) ⇔ "+
		"    (λk:num. w(2 * k)) ∈ T.labels(s) ∧ "+
		"    (λk:num. w(2 * k + 1)) ∈ U.labels(s) ∧ "+
		"    label_pair(λk:num. w(2 * k), λk:num. w(2 * k + 1)) = w",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T, U *Expr[SiteTensor[A, B]],
			s *Expr[B],
			w *Arrow[Nat, Nat],
		) {
			a.Do(Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)))
			a.Iff()
			a.Forward(
				"the halves of label_pair(u, v) are u and v",
				func(b *Argument, paired Fact) {
					u, v, pairing := b.Unpack2As[Fun[Nat, Nat], Fun[Nat, Nat]](paired, "u", "v")
					b.Show(
						"read label_pair(u, v) at its even and odd places",
						By(Normalized, pairing, At(site_tensor.LabelPairEval, u, v)))
				})
			a.Backward(
				"a label whose halves are labels of the factors pairs them",
				func(b *Argument, halves Fact) {
					b.Show(
						"w is the pairing of its halves",
						BySets(halves))
				})
		}),
})}

// WordLabelAtSite — a word of a tensor on a set of sites reads a label of the tensor at every site: at
// an active site by the choice it makes, and off the sites the word and the tensor's only label are
// both the default.
var WordLabelAtSite = wordLabelAtSiteThm{family.Add(registry.ProofEntry{
	Name: "WordLabelAtSite",
	Key:  "prop_af10c16570c1ae53",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"y ∈ «Words»(J, T.labels)",
		},
		Conclusion: "y(s) ∈ T.labels(s)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		s *Expr[B],
		onT, word Fact,
	) {
		zero := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		labels := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
		a.Show(
			"at an active site the word chooses a label; off the sites both are the default",
			BySets(
				word,
				onT,
				site_tensor.OnOutside.At(R, J, T, s),
				indexed_functions.IndexedFunctionsCoordinate.At(J, zero, labels, s, y),
				indexed_functions.IndexedFunctionsInactive.At(J, zero, labels, s, y)))
	}),
})}

// LabelledWordOnSites — a choice of a label of a tensor on a set of sites at every site is a word of
// the tensor: off the sites the tensor's only label is the zero label.
var LabelledWordOnSites = labelledWordOnSitesThm{family.Add(registry.ProofEntry{
	Name: "LabelledWordOnSites",
	Key:  "prop_e86155fed9a372cd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀t:B. y(t) ∈ T.labels(t)",
		},
		Conclusion: "y ∈ «Words»(J, T.labels)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onT, labelled Fact,
	) {
		a.Show(
			"the word reads a label at each active site and the zero label elsewhere",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(labelled, onT, At(site_tensor.OnOutside, R, J, T)))
	}),
})}

// ProductUnitUpToRestriction — over a commutative ring a tensor on a set of sites and its product with
// the unit tensor restrict to each other: pairing each label with the unit's one label, the default,
// and reading back the even half are inverse relabelings that keep every coefficient.
var ProductUnitUpToRestriction = productUnitUpToRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProductUnitUpToRestriction",
	Key:  "prop_86f2c1e8d28661f4",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "site_restriction(R, J, T, «withUnit») ∧ site_restriction(R, J, «withUnit», T)",
		Abbrev: Abbrev{
			{Name: "withUnit", Text: "site_product(R, T, site_unit(R))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		onT Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		product := a.TermAs[SiteTensor[A, B]]("«withUnit»")
		pairWithZero := a.Have(
			"pairing a label of T with the default gives a label of the product",
			"∀s:B. ∀w:(num → num). s ∈ J ∧ w ∈ T.labels(s) ⇒ label_pair(w, λk:num. 0) ∈ «withUnit».labels(s)",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				label := b.Assume()
				b.Show(
					"the unit's one label is the default",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(label))
			}))
		evenHalf := a.Have(
			"a label of the product is a label of T paired with the default",
			Statement{
				Binders:    "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{"s ∈ J", "w ∈ «withUnit».labels(s)"},
				Conclusion: "(λk:num. w(2 * k)) ∈ T.labels(s) ∧ label_pair(λk:num. w(2 * k), λk:num. 0) = w",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				w := b.FixAs[Fun[Nat, Nat]]("w")
				label := b.Assume()
				halves := b.Have(
					"split the label into its halves",
					"(λk:num. w(2 * k)) ∈ T.labels(s) ∧ "+
						"(λk:num. w(2 * k + 1)) ∈ site_unit(R).labels(s) ∧ "+
						"label_pair(λk:num. w(2 * k), λk:num. w(2 * k + 1)) = w",
					By(label, ProductLabelHalves.At(ops, T, unit, s, w)))
				oddHalf := b.Have(
					"the odd half is a label of the unit, so it is the default",
					"(λk:num. w(2 * k + 1)) = λk:num. 0",
					halves.Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(halves))
				b.Show(
					"replace the odd half by the default",
					By(oddHalf, halves))
			}))
		coefficients := a.Have(
			"pairing every label of a word with the default keeps its coefficient",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ «Words»(J, T.labels)"},
				Conclusion: "T.coeff(y) = " +
					"«withUnit».coeff(λs:B. COND(s ∈ J, label_pair(y(s), λk:num. 0), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				word := b.Assume()
				zero := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")
				padded := b.Have(
					"off J the word is the default, which pairs to the default",
					"(λs:B. COND(s ∈ J, label_pair(y(s), λk:num. 0), λk:num. 0)) = λs:B. label_pair(y(s), λk:num. 0)",
					Funext(),
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.Cases(c.TermAs[Bool]("s ∈ J"))
						c.When(
							"on J the two words agree",
							func(d *Argument, active Fact) {
								d.Show(
									"the condition holds",
									By(active))
							})
						c.Otherwise(
							"off J the word reads the default",
							func(d *Argument, inactive Fact) {
								d.Show(
									"the default paired with itself is the default",
									By(
										Normalized,
										inactive,
										word,
										site_tensor.LabelPairZero,
										indexed_functions.IndexedFunctionsInactive.At(
											J,
											zero,
											d.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"),
											s,
											y)))
							})
					}))
				labelled := b.Have(
					"the word reads a label of T at every site",
					"∀s:B. y(s) ∈ T.labels(s)",
					b.ForEach(func(s *Expr[B]) Action {
						return By(word, onT, WordLabelAtSite.At(ops, J, T, y, s))
					}))
				defaultLabelled := b.Have(
					"the default word reads the unit's label at every site",
					"∀s:B. (λk:num. 0) ∈ site_unit(R).labels(s)",
					Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets())
				unitCoefficient := b.Have(
					"the unit's coefficient at the default word is one",
					"site_unit(R).coeff(λs:B. λk:num. 0) = R.one",
					Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteCoeffDef)),
					TrivialNormalized())
				paired := b.Have(
					"the product's coefficient at the paired word is the product of the two coefficients",
					"«withUnit».coeff(λs:B. label_pair(y(s), λk:num. 0)) = "+
						"T.coeff(y) * site_unit(R).coeff(λs:B. λk:num. 0)",
					By(labelled, defaultLabelled, site_tensor.ProductCoeffPairing.At(ops, T, unit, y, zero)))
				b.Show(
					"drop the padding, and multiplying by one leaves the coefficient",
					padded.Rw(),
					By(
						unitCoefficient,
						paired,
						onT,
						At(site_tensor.OnCoeffIn.Read(R), J, T, y),
						At(ring.MulOneOn.Read(comm_ring.RingOn.Read(R)), b.TermAs[A]("T.coeff(y)"))))
			}))
		a.Show(
			"pairing with the default and reading back the even half relabel T and the product into each other",
			By(
				pairWithZero,
				evenHalf,
				coefficients,
				onT,
				site_tensor.UnitOn.Read(R).At(J),
				site_tensor.ProductOn.Read(R).At(J, T, unit),
				site_tensor.OnFinite.At(ops, J, T),
				At(
					site_tensor.RestrictionBothWays.Read(R),
					J,
					T,
					product,
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λw:(num → num). label_pair(w, λk:num. 0)"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λs:B. λw:(num → num). λk:num. w(2 * k)"))))
	}),
})}
