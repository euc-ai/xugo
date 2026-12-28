package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductUnitUpToRestriction — over a commutative ring a tensor on a set of sites and its product with
// the unit tensor restrict to each other: pairing each label with the unit's one label, the empty label,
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
			"pairing a label of T with the empty label gives a label of the product",
			"∀s:B. ∀w:(num → num). s ∈ J ∧ w ∈ T.labels(s) ⇒ label_pair(w, λk:num. 0) ∈ «withUnit».labels(s)",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				label := b.Assume()
				b.Show(
					"the unit's one label is the empty label",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(label))
			}))
		evenHalf := a.Have(
			"a label of the product is a label of T paired with the empty label",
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
					By(label, site_tensor.ProductLabelHalves.At(ops, T, unit, s, w)))
				oddHalf := b.Have(
					"the odd half is a label of the unit, so it is the empty label",
					"(λk:num. w(2 * k + 1)) = λk:num. 0",
					halves.Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(halves))
				b.Show(
					"replace the odd half by the empty label",
					By(oddHalf, halves))
			}))
		coefficients := a.Have(
			"pairing every label of a word with the empty label keeps its coefficient",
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
					"off J the word is the empty label, which pairs to the empty label",
					"(λs:B. COND(s ∈ J, label_pair(y(s), λk:num. 0), λk:num. 0)) = λs:B. label_pair(y(s), λk:num. 0)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[B]("s")
						c.Cases(c.TermAs[Bool]("s ∈ J"))
						c.When(
							"on J the two words agree",
							func(d *Argument, active Fact) {
								d.Show(
									"the condition holds",
									By(active))
							})
						c.Otherwise(
							"off J the word reads the empty label",
							func(d *Argument, inactive Fact) {
								d.Show(
									"the empty label paired with itself is the empty label",
									ByIndex(Normalized, inactive, word, site_tensor.LabelPairZero))
							})
					}))
				labelled := b.Have(
					"the word reads a label of T at every site",
					"∀s:B. y(s) ∈ T.labels(s)",
					b.ForEach(func(s *Expr[B]) Action {
						return By(word, onT, site_tensor.WordLabelAtSite.At(ops, J, T, y, s))
					}))
				defaultLabelled := b.Have(
					"the word of empty labels reads the unit's label at every site",
					"∀s:B. (λk:num. 0) ∈ site_unit(R).labels(s)",
					Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets())
				unitCoefficient := b.Have(
					"the unit's coefficient at the word of empty labels is one",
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
			"pairing with the empty label and reading back the "+
				"even half relabel T and the product into each other",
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
