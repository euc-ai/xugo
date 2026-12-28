// factor_form_grouping.go — a tensor W on numbered legs that reads a tensor U on its legs ρ(j),
// j < m, and a tensor O on the others, grouped at its sites, against the product of the groupings of
// U and of O: the merge of a label of the product is a label of W's grouping, with the product's
// coefficient there, and where W carries exactly the labels of U and O its grouping is the product
// relabelled.

package index_placement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupFactorMerge — a tensor W on numbered legs whose coefficient is U's on the legs ρ(j), j < m,
// times O's on the other legs, grouped at the sites t, against the product of U grouped at the
// sites v = t ∘ ρ and O grouped at t: merging a label of the product at a site, the label of the
// leg ρ(j) read off the first half at j and that of any other leg off the second half, gives a
// label of W grouped there, and the product's coefficient at a choice of its labels is W's at the
// merged choice. A label of the product is a pair of packed choices of U's and O's labels; its
// merge packs the choice that reads U's on the legs ρ(j) and O's elsewhere, which holds W's labels
// where U's and O's lie among them. At a choice z of the product's labels the coefficient is U's
// at the first halves unpacked leg by leg times O's at the second halves, and W's at the merged
// choice is the same product, the merged choice reading back the first halves at the legs ρ(j)
// and the second halves elsewhere: U carries only the label λk. 0 from the leg m on, and O only
// λk. 0 at the legs ρ(j).
var GroupFactorMerge = groupFactorMergeThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorMerge",
	Key:  "prop_a7efe5a81fe433",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀W U O:site_tensor(A, num). ∀v t:(num → B). ∀ρ:(num → num). ∀m:num.",
		Hypotheses: []string{
			"injective_on({j:num | j < m}, ρ)",
			"∀j:num. j < m ⇒ t(ρ(j)) = v(j)",
			"∀j:num. m ≤ j ⇒ U.labels(j) = {λk:num. 0}",
			"∀j:num. j < m ⇒ U.labels(j) ⊆ W.labels(ρ(j))",
			"∀j:num. j < m ⇒ O.labels(ρ(j)) = {λk:num. 0}",
			"∀i:num. i ∉ «factorLegs» ⇒ O.labels(i) ⊆ W.labels(i)",
			"∀y:(num → num → num). " +
				"    (∀i:num. y(i) ∈ W.labels(i)) ∧ " +
				"    (∀j:num. «first»(y, j) ∈ U.labels(j)) ∧ " +
				"    (∀i:num. «rest»(y, i) ∈ O.labels(i)) ⇒ " +
				"    W.coeff(y) = U.coeff(«first»(y)) * O.coeff(«rest»(y))",
		},
		Conclusion: "(∀s:B. ∀x:(num → num). " +
			"    x ∈ «paired».labels(s) ⇒ label_pack(«merged»(x)) ∈ site_group(R, W, t).labels(s)) ∧ " +
			"(∀z:(B → num → num). " +
			"    (∀s:B. z(s) ∈ «paired».labels(s)) ⇒ " +
			"    «paired».coeff(z) = site_group(R, W, t).coeff(λs:B. label_pack(«merged»(z(s)))))",
		Abbrev: Abbrev{
			// The product of U grouped at v and O grouped at t.
			{Name: "paired", Text: "site_product(R, site_group(R, U, v), site_group(R, O, t))"},
			// The legs ρ(j), j < m; a choice of W's labels cut into the first factor's, read at the legs
			// ρ(j), and the other factor's, the rest.
			{Name: "factorLegs", Text: "image(ρ, {j:num | j < m})"},
			{Name: "first", Text: "λy:(num → num → num). λj:num. COND(j < m, y(ρ(j)), λk:num. 0)"},
			{Name: "rest", Text: "λy:(num → num → num). λi:num. COND(i ∈ «factorLegs», λk:num. 0, y(i))"},
			// A label of the product merged into a choice of W's labels: the leg ρ(j) reads the first
			// half at j and every other leg the second half.
			{Name: "merged", Text: "λx:(num → num). λi:num. " +
				"    COND(i ∈ «factorLegs», " +
				"        «unpack»(λk:num. x(2 * k), inverse_on({j:num | j < m}, ρ, i)), " +
				"        «unpack»(λk:num. x(2 * k + 1), i))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		W, U, O *Expr[SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		ρ *Arrow[Nat, Nat],
		m *Expr[Nat],
		injective, sameSite, stableU, belowW, zeroOnLegs, otherBelowW, factored Fact,
	) {
		below := a.TermAs[Set[Nat]]("{j:num | j < m}")
		groupedU := a.TermAs[SiteTensor[A, B]]("site_group(R, U, v)")
		groupedO := a.TermAs[SiteTensor[A, B]]("site_group(R, O, t)")
		zeroChoice := a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λj:num. λk:num. 0")
		labelsU := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("U.labels")
		labelsO := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("O.labels")
		labelsW := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("W.labels")
		halfChoices := a.Have(
			"the halves of a label of the product unpack to choices of U's and O's labels whose packs they are",
			Statement{
				Binders:    "∀s:B. ∀x:(num → num).",
				Hypotheses: []string{"x ∈ «paired».labels(s)"},
				Conclusion: "«unpack»(λk:num. x(2 * k)) ∈ «fibreChoices»(v, U.labels, s) ∧ " +
					"(λk:num. x(2 * k)) = label_pack(«unpack»(λk:num. x(2 * k))) ∧ " +
					"«unpack»(λk:num. x(2 * k + 1)) ∈ «fibreChoices»(t, O.labels, s) ∧ " +
					"(λk:num. x(2 * k + 1)) = label_pack(«unpack»(λk:num. x(2 * k + 1)))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[B]()
				x := b.FixAs[Fun[Nat, Nat]]()
				inPaired := b.Assume()
				halves := b.Have(
					"the two halves of x are labels of the two groupings at s",
					"(λk:num. x(2 * k)) ∈ site_group(R, U, v).labels(s) ∧ "+
						"(λk:num. x(2 * k + 1)) ∈ site_group(R, O, t).labels(s)",
					By(inPaired, site_tensor.ProductLabelHalves.At(R, groupedU, groupedO, s, x)))
				_, firstHalf := b.ObtainAs[Op[Nat]](
					"the first half packs a choice of U's labels on the legs at s",
					"∃c:(num → num → num). c ∈ «fibreChoices»(v, U.labels, s) ∧ (λk:num. x(2 * k)) = label_pack(c)",
					By(halves, SiteGroupLabel))
				_, secondHalf := b.ObtainAs[Op[Nat]](
					"the second half packs a choice of O's labels on the legs at s",
					"∃d:(num → num → num). d ∈ «fibreChoices»(t, O.labels, s) ∧ (λk:num. x(2 * k + 1)) = label_pack(d)",
					By(halves, SiteGroupLabel))
				firstRead := b.Have(
					"the first half read at the place num_pair(j, k) is c(j, k)",
					"∀j k:num. x(2 * num_pair(j, k)) = c(j, k)",
					By(firstHalf, LabelPackEval))
				secondRead := b.Have(
					"the second half read at the place num_pair(i, k) is d(i, k)",
					"∀i k:num. x(2 * num_pair(i, k) + 1) = d(i, k)",
					By(secondHalf, LabelPackEval))
				b.Show(
					"so the halves unpack to c and d",
					Simp(Fwd(firstRead), Fwd(secondRead)),
					By(firstHalf, secondHalf))
			}))
		mergedChoice := a.Have(
			"a label of the product merges into a choice of W's labels on the legs at its site",
			"∀s:B. ∀x:(num → num). x ∈ «paired».labels(s) ⇒ «merged»(x) ∈ «fibreChoices»(t, W.labels, s)",
			Derive(func(b *Argument) {
				s := b.FixAs[B]()
				x := b.FixAs[Fun[Nat, Nat]]()
				inPaired := b.Assume()
				choices := b.Have(
					"the halves of x unpack to choices of U's and O's labels on the legs at s",
					"«unpack»(λk:num. x(2 * k)) ∈ «fibreChoices»(v, U.labels, s) ∧ "+
						"«unpack»(λk:num. x(2 * k + 1)) ∈ «fibreChoices»(t, O.labels, s)",
					By(halfChoices.At(s, x), inPaired))
				legByLeg := b.Simplified(choices, Fwd(indexed_functions.IndexedFunctionsDef))
				atLegs := b.Have(
					"leg by leg the merged choice reads W's labels at the legs placed at s and λk. 0 elsewhere",
					"∀i:num. (t(i) = s ⇒ «merged»(x, i) ∈ W.labels(i)) ∧ (t(i) ≠ s ⇒ «merged»(x, i) = λk:num. 0)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("i ∈ «factorLegs»"))
						c.When(
							"at a leg ρ(j) the merged choice reads U's label at "+
								"j, which is one of W's or λk. 0 as U's leg j sits",
							func(d *Argument, leg Fact) {
								j := d.TermAs[Nat]("inverse_on({j:num | j < m}, ρ, i)")
								preimage := d.Have(
									"the leg i is ρ(j) for j = inverse_on({j | j < m}, ρ, i) below m",
									"inverse_on({j:num | j < m}, ρ, i) < m ∧ ρ(inverse_on({j:num | j < m}, ρ, i)) = i",
									By(leg, functions.InverseOnIn.At(below, ρ, i), functions.InverseOnRight.At(below, ρ, i)))
								d.Show(
									"U's leg j sits at t(i), and its labels lie among W's at ρ(j) = i",
									BySets(leg, preimage, legByLeg, sameSite.At(j), belowW.At(j)))
							})
						c.Otherwise(
							"at another leg the merged choice reads O's label, which is one of W's or λk. 0 as the leg sits",
							func(d *Argument, other Fact) {
								d.Show(
									"O's labels at the leg i lie among W's",
									BySets(other, legByLeg, otherBelowW.At(i)))
							})
					}))
				b.Show(
					"so the merged choice is a choice of W's labels on the legs at s",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(atLegs))
			}))
		labels := a.Have(
			"merging a label of the product at s packs a label of W grouped at s",
			Statement{
				Binders: "∀s:B. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ «paired».labels(s)",
				},
				Conclusion: "label_pack(«merged»(x)) ∈ site_group(R, W, t).labels(s)",
			},
			By(mergedChoice, SiteGroupLabelPack))
		coefficients := a.Have(
			"at a choice of the product's labels its coefficient is W's at the merged choice",
			Statement{
				Binders: "∀z:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. z(s) ∈ «paired».labels(s)",
				},
				Conclusion: "«paired».coeff(z) = site_group(R, W, t).coeff(λs:B. label_pack(«merged»(z(s))))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[B, Nat, Nat]]()
				labelled := b.Assume()
				product := b.Conjuncts(
					GroupPremises(labelled, site_tensor.ProductWordComponents.At(R, groupedU, groupedO, z)),
					"the first halves are labels of U grouped at v",
					"the second halves are labels of O grouped at t",
					"z pairs its halves",
					"the coefficient of the product is the product of the two groupings' coefficients at the halves")
				productCoefficient := product[3]
				halves := b.Have(
					"at every site the halves of z unpack to choices of U's and O's labels whose packs they are",
					"∀s:B. "+
						"    «unpack»(λk:num. z(s, 2 * k)) ∈ «fibreChoices»(v, U.labels, s) ∧ "+
						"    (λk:num. z(s, 2 * k)) = label_pack(«unpack»(λk:num. z(s, 2 * k))) ∧ "+
						"    «unpack»(λk:num. z(s, 2 * k + 1)) ∈ «fibreChoices»(t, O.labels, s) ∧ "+
						"    (λk:num. z(s, 2 * k + 1)) = label_pack(«unpack»(λk:num. z(s, 2 * k + 1)))",
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.Show(
							"z(s) is a label of the product at s",
							By(halfChoices.At(s, c.TermAs[Fun[Nat, Nat]]("z(s)")), labelled.At(s)))
					}))
				firstCoefficient := b.Have(
					"U grouped at v has at the first halves U's coefficient at the first halves unpacked leg by leg",
					"site_group(R, U, v).coeff(λs:B. λk:num. z(s, 2 * k)) = "+
						"U.coeff(λj:num. «unpack»(λk:num. z(v(j), 2 * k), j))",
					By(
						halves,
						GroupCoeffPacking.At(
							R, U, v, b.TermAs[Fun3[B, Nat, Nat, Nat]]("λs:B. «unpack»(λk:num. z(s, 2 * k))"))))
				secondCoefficient := b.Have(
					"O grouped at t has at the second halves O's coefficient at the second halves unpacked leg by leg",
					"site_group(R, O, t).coeff(λs:B. λk:num. z(s, 2 * k + 1)) = "+
						"O.coeff(λi:num. «unpack»(λk:num. z(t(i), 2 * k + 1), i))",
					By(
						halves,
						GroupCoeffPacking.At(
							R, O, t, b.TermAs[Fun3[B, Nat, Nat, Nat]]("λs:B. «unpack»(λk:num. z(s, 2 * k + 1))"))))
				mergedIn := b.Have(
					"at every site the merged label of z is the pack of a choice of W's labels",
					"∀s:B. «merged»(z(s)) ∈ «fibreChoices»(t, W.labels, s)",
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.Show(
							"z(s) is a label of the product at s",
							By(mergedChoice.At(s, c.TermAs[Fun[Nat, Nat]]("z(s)")), labelled.At(s)))
					}))
				mergedCoefficient := b.Have(
					"W grouped at t has at the merged labels W's coefficient at the merged choice",
					"site_group(R, W, t).coeff(λs:B. label_pack(«merged»(z(s)))) = "+
						"W.coeff(λi:num. «merged»(z(t(i)), i))",
					By(
						mergedIn,
						GroupCoeffPacking.At(
							R, W, t, b.TermAs[Fun3[B, Nat, Nat, Nat]]("λs:B. «merged»(z(s))"))))
				firstLabels := b.Have(
					"the first half at v(j) carries at the leg j a label of U's",
					"∀j:num. «unpack»(λk:num. z(v(j), 2 * k), j) ∈ U.labels(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"the leg j sits at v(j)",
							By(
								halves.At(v.Apply(j)),
								indexed_functions.IndexedFunctionsCoordinate.At(
									c.TermAs[Set[Nat]]("{i:num | v(i) = v(j)}"),
									zeroChoice,
									labelsU,
									j,
									c.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«unpack»(λk:num. z(v(j), 2 * k))"))))
					}))
				secondLabels := b.Have(
					"the second half at t(i) carries at the leg i a label of O's",
					"∀i:num. «unpack»(λk:num. z(t(i), 2 * k + 1), i) ∈ O.labels(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"the leg i sits at t(i)",
							By(
								halves.At(t.Apply(i)),
								indexed_functions.IndexedFunctionsCoordinate.At(
									c.TermAs[Set[Nat]]("{j:num | t(j) = t(i)}"),
									zeroChoice,
									labelsO,
									i,
									c.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«unpack»(λk:num. z(t(i), 2 * k + 1))"))))
					}))
				firstPart := b.Have(
					"cut back to the legs ρ(j), the merged choice reads the first halves",
					"∀j:num. «first»(λi:num. «merged»(z(t(i)), i), j) = «unpack»(λk:num. z(v(j), 2 * k), j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"below m the leg ρ(j) sits at v(j) and is ρ of j alone",
							func(d *Argument, isBelow Fact) {
								d.Show(
									"the merged choice at ρ(j) is the first half at v(j) read at j",
									By(isBelow, sameSite.At(j), injective, functions.InverseOnLeft.At(below, ρ, j), set_basic.InImage))
							})
						c.Otherwise(
							"from m on, U's leg j carries only λk. 0",
							func(d *Argument, notBelow Fact) {
								d.Show(
									"both sides are λk. 0",
									By(notBelow, firstLabels.At(j), stableU.At(j), nat_order.NotLessThan.At(j, m), set_basic.InSing))
							})
					}))
				restPart := b.Have(
					"off the legs ρ(j), the merged choice reads the second halves",
					"∀i:num. «rest»(λi:num. «merged»(z(t(i)), i), i) = «unpack»(λk:num. z(t(i), 2 * k + 1), i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("i ∈ «factorLegs»"))
						c.When(
							"at a leg ρ(j), O carries only λk. 0",
							func(d *Argument, leg Fact) {
								j := d.TermAs[Nat]("inverse_on({j:num | j < m}, ρ, i)")
								d.Show(
									"both sides are λk. 0",
									By(
										leg,
										secondLabels.At(i),
										zeroOnLegs.At(j),
										functions.InverseOnIn.At(below, ρ, i),
										functions.InverseOnRight.At(below, ρ, i),
										set_basic.InSing))
							})
						c.Otherwise(
							"at another leg the merged choice reads the second half",
							func(d *Argument, other Fact) {
								d.Show(
									"the merged choice at i is the second half at t(i) read at i",
									By(other))
							})
					}))
				mergedLabels := b.Have(
					"the merged choice reads at every leg i one of W's labels there",
					"∀i:num. «merged»(z(t(i)), i) ∈ W.labels(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"the leg i sits at t(i)",
							By(
								mergedIn.At(t.Apply(i)),
								indexed_functions.IndexedFunctionsCoordinate.At(
									c.TermAs[Set[Nat]]("{j:num | t(j) = t(i)}"),
									zeroChoice,
									labelsW,
									i,
									c.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«merged»(z(t(i)))"))))
					}))
				mergedFactored := b.Have(
					"W's coefficient at the merged choice is U's at the first halves times O's at the second",
					"W.coeff(λi:num. «merged»(z(t(i)), i)) = "+
						"U.coeff(λj:num. «unpack»(λk:num. z(v(j), 2 * k), j)) * "+
						"O.coeff(λi:num. «unpack»(λk:num. z(t(i), 2 * k + 1), i))",
					By(
						factored.At(b.TermAs[Op[Nat]]("λi:num. «merged»(z(t(i)), i)")),
						mergedLabels,
						firstPart,
						restPart,
						secondLabels,
						firstLabels))
				b.Show(
					"both coefficients are U's at the first halves times O's at the second",
					By(secondCoefficient, firstCoefficient, mergedCoefficient, productCoefficient, mergedFactored))
			}))
		a.Show(
			"the merge carries the product's labels and coefficients to W grouped at t",
			By(labels, coefficients))
	}),
})}

// GroupFactorRelabel — where W carries U's labels on the legs ρ(j), j < m, and O's on the others,
// with coefficient U's on the legs ρ(j) times O's on the others, W grouped at the sites t is the
// product of U grouped at v = t ∘ ρ and O grouped at t up to a renaming of labels at each site, one
// renaming for every such W: the labels of W grouped at s are the merges of the product's labels
// there (GroupFactorMerge), and W's coefficient at a choice of its labels is the product's at the
// split choice. A label of W grouped at s packs a choice c of W's labels; its split pairs the packs
// of c read at the legs ρ(j) and of c on the other legs, which are choices of U's and O's labels,
// and merging the split reads back c at every leg. So every label of W is a merge, the split of a
// label is one of the product's, and W's coefficient at a choice is W's at the merge of its split,
// which GroupFactorMerge gives as the product's at the split.
var GroupFactorRelabel = groupFactorRelabelThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorRelabel",
	Key:  "prop_1eba71e714a962cc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀W U O:site_tensor(A, num). ∀v t:(num → B). ∀ρ:(num → num). ∀m:num.",
		Hypotheses: []string{
			"injective_on({j:num | j < m}, ρ)",
			"∀j:num. j < m ⇒ t(ρ(j)) = v(j)",
			"∀j:num. m ≤ j ⇒ U.labels(j) = {λk:num. 0}",
			"∀j:num. j < m ⇒ W.labels(ρ(j)) = U.labels(j)",
			"∀j:num. j < m ⇒ O.labels(ρ(j)) = {λk:num. 0}",
			"∀i:num. i ∉ «factorLegs» ⇒ W.labels(i) = O.labels(i)",
			"∀y:(num → num → num). " +
				"    (∀i:num. y(i) ∈ W.labels(i)) ∧ " +
				"    (∀j:num. «first»(y, j) ∈ U.labels(j)) ∧ " +
				"    (∀i:num. «rest»(y, i) ∈ O.labels(i)) ⇒ " +
				"    W.coeff(y) = U.coeff(«first»(y)) * O.coeff(«rest»(y))",
		},
		Conclusion: "(∀s:B. " +
			"    site_group(R, W, t).labels(s) = " +
			"    image(λx:(num → num). label_pack(«merged»(x)), «paired».labels(s))) ∧ " +
			"(∀s:B. ∀x:(num → num). x ∈ site_group(R, W, t).labels(s) ⇒ «split»(x) ∈ «paired».labels(s)) ∧ " +
			"(∀y:(B → num → num). " +
			"    (∀s:B. y(s) ∈ site_group(R, W, t).labels(s)) ⇒ " +
			"    site_group(R, W, t).coeff(y) = «paired».coeff(λs:B. «split»(y(s))))",
		Abbrev: Abbrev{
			// The product of U grouped at v and O grouped at t.
			{Name: "paired", Text: "site_product(R, site_group(R, U, v), site_group(R, O, t))"},
			// The legs ρ(j), j < m; a choice of W's labels cut into the first factor's, read at the legs
			// ρ(j), and the other factor's, the rest.
			{Name: "factorLegs", Text: "image(ρ, {j:num | j < m})"},
			{Name: "first", Text: "λy:(num → num → num). λj:num. COND(j < m, y(ρ(j)), λk:num. 0)"},
			{Name: "rest", Text: "λy:(num → num → num). λi:num. COND(i ∈ «factorLegs», λk:num. 0, y(i))"},
			// A label of the product merged into a choice of W's labels: the leg ρ(j) reads the first
			// half at j and every other leg the second half.
			{Name: "merged", Text: "λx:(num → num). λi:num. " +
				"    COND(i ∈ «factorLegs», " +
				"        «unpack»(λk:num. x(2 * k), inverse_on({j:num | j < m}, ρ, i)), " +
				"        «unpack»(λk:num. x(2 * k + 1), i))"},
			// A label of W grouped at a site split into a label of the product.
			{Name: "split", Text: "λx:(num → num). " +
				"    label_pair(label_pack(«first»(«unpack»(x))), label_pack(«rest»(«unpack»(x))))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		W, U, O *Expr[SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		ρ *Arrow[Nat, Nat],
		m *Expr[Nat],
		injective, sameSite, stableU, onLegs, zeroOnLegs, offLegs, factored Fact,
	) {
		below := a.TermAs[Set[Nat]]("{j:num | j < m}")
		mergeLabel := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λx:(num → num). label_pack(«merged»(x))")
		uInW := a.Have(
			"U's labels at j are W's at ρ(j)",
			"∀j:num. j < m ⇒ U.labels(j) ⊆ W.labels(ρ(j))",
			BySets(onLegs))
		oInW := a.Have(
			"off the legs ρ(j) O's labels are W's",
			"∀i:num. i ∉ «factorLegs» ⇒ O.labels(i) ⊆ W.labels(i)",
			BySets(offLegs))
		merge := a.Conjuncts(
			GroupPremises(
				injective,
				sameSite,
				stableU,
				uInW,
				zeroOnLegs,
				oInW,
				factored,
				At(GroupFactorMerge, R, W, U, O, v, t, ρ, m)),
			"a merge of a label of the product is a label of W grouped at its site",
			"the product's coefficient at a choice of its labels is W's at the merged choice")
		mergeLabels, mergeCoefficients := merge[0], merge[1]
		unpackPack := a.Have(
			"unpacking a packed choice gives the choice back",
			"∀y:(num → num → num). «unpack»(label_pack(y)) = y",
			By(LabelPackEval))
		splitting := a.Have(
			"a label of W grouped at s splits into a label of the product that merges back to it",
			Statement{
				Binders:    "∀s:B. ∀x:(num → num).",
				Hypotheses: []string{"x ∈ site_group(R, W, t).labels(s)"},
				Conclusion: "«split»(x) ∈ «paired».labels(s) ∧ label_pack(«merged»(«split»(x))) = x",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]()
				b.FixAs[Fun[Nat, Nat]]()
				inGrouped := b.Assume()
				_, choice := b.ObtainAs[Op[Nat]](
					"x packs a choice c of W's labels on the legs at s",
					"∃c:(num → num → num). c ∈ «fibreChoices»(t, W.labels, s) ∧ x = label_pack(c)",
					By(inGrouped, SiteGroupLabel))
				parts := b.Conjuncts(
					choice,
					"c is a choice of W's labels on the legs at s",
					"x is the pack of c")
				choiceC, packOfC := parts[0], parts[1]
				unpacked := b.Have(
					"x unpacks to c",
					"«unpack»(x) = c",
					By(packOfC, LabelPackEval))
				legByLeg := b.Simplified(choiceC, Fwd(indexed_functions.IndexedFunctionsDef))
				firstAtLegs := b.Have(
					"read at the legs ρ(j), c takes U's labels at the legs j placed at s and λk. 0 elsewhere",
					"∀j:num. (v(j) = s ⇒ «first»(c, j) ∈ U.labels(j)) ∧ (v(j) ≠ s ⇒ «first»(c, j) = λk:num. 0)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]()
						d.Cases(d.TermAs[Bool]("j < m"))
						d.When(
							"below m the leg ρ(j) sits at v(j) and carries U's labels at j",
							func(e *Argument, isBelow Fact) {
								e.Show(
									"c reads at ρ(j) one of W's labels there, which are U's at j",
									BySets(isBelow, legByLeg, sameSite.At(j), onLegs.At(j)))
							})
						d.Otherwise(
							"from m on U's leg j carries only λk. 0, which first(c) reads",
							func(e *Argument, notBelow Fact) {
								e.Show(
									"first(c) reads λk. 0 at j",
									By(notBelow, stableU.At(j), nat_order.NotLessThan.At(j, m), set_basic.InSing))
							})
					}))
				firstIn := b.Have(
					"so c read at the legs ρ(j) is a choice of U's labels on the legs at s",
					"«first»(c) ∈ «fibreChoices»(v, U.labels, s)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(firstAtLegs))
				restAtLegs := b.Have(
					"off the legs ρ(j), c takes O's labels at the legs placed at s and λk. 0 elsewhere",
					"∀i:num. (t(i) = s ⇒ «rest»(c, i) ∈ O.labels(i)) ∧ (t(i) ≠ s ⇒ «rest»(c, i) = λk:num. 0)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						d.Cases(d.TermAs[Bool]("i ∈ «factorLegs»"))
						d.When(
							"at a leg ρ(j) rest(c) reads λk. 0, O's one label there",
							func(e *Argument, leg Fact) {
								j := e.TermAs[Nat]("inverse_on({j:num | j < m}, ρ, i)")
								e.Show(
									"the leg i is ρ(j) for j below m",
									By(
										leg,
										zeroOnLegs.At(j),
										functions.InverseOnIn.At(below, ρ, i),
										functions.InverseOnRight.At(below, ρ, i),
										set_basic.InSing))
							})
						d.Otherwise(
							"at another leg rest(c) reads c, whose labels there are O's",
							func(e *Argument, other Fact) {
								e.Show(
									"W's labels at i are O's",
									BySets(other, legByLeg, offLegs.At(i)))
							})
					}))
				restIn := b.Have(
					"so c off the legs ρ(j) is a choice of O's labels on the legs at s",
					"«rest»(c) ∈ «fibreChoices»(t, O.labels, s)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(restAtLegs))
				inPaired := b.Have(
					"split(x) pairs the packs of the two choices, a label of the product at s",
					"«split»(x) ∈ «paired».labels(s)",
					Simp(Fwd(unpacked)),
					By(firstIn, restIn))
				halves := b.Have(
					"the halves of split(x) are the packs of the two choices",
					"(λk:num. «split»(x, 2 * k)) = label_pack(«first»(c)) ∧ "+
						"(λk:num. «split»(x, 2 * k + 1)) = label_pack(«rest»(c))",
					By(unpacked, site_tensor.LabelPairEval))
				halfParts := b.Conjuncts(
					halves,
					"the first half",
					"the second half")
				firstHalf, secondHalf := halfParts[0], halfParts[1]
				mergedBack := b.Have(
					"merging split(x) reads back c at every leg",
					"∀i:num. «merged»(«split»(x), i) = c(i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						d.Cases(d.TermAs[Bool]("i ∈ «factorLegs»"))
						d.When(
							"at a leg ρ(j) the merge reads c at ρ(j), which is i",
							func(e *Argument, leg Fact) {
								e.Show(
									"inverse_on({j | j < m}, ρ, i) lies below m and ρ takes it to i",
									Simp(Fwd(firstHalf), Fwd(secondHalf), Fwd(unpackPack)),
									By(leg, functions.InverseOnIn.At(below, ρ, i), functions.InverseOnRight.At(below, ρ, i)))
							})
						d.Otherwise(
							"at another leg the merge reads c at i",
							func(e *Argument, other Fact) {
								e.Show(
									"rest(c) is c off the legs ρ(j)",
									Simp(Fwd(firstHalf), Fwd(secondHalf), Fwd(unpackPack)),
									By(other))
							})
					}))
				b.Show(
					"split(x) is a label of the product, and its merge is the pack of c, which is x",
					By(mergedBack, inPaired, packOfC))
			}))
		correspond := a.Have(
			"the labels of W grouped at s are the merges of the product's labels there",
			"∀s:B. "+
				"    site_group(R, W, t).labels(s) = "+
				"    image(λx:(num → num). label_pack(«merged»(x)), «paired».labels(s))",
			Derive(func(b *Argument) {
				s := b.FixAs[B]()
				pairedLabels := b.TermAs[Set[Fun[Nat, Nat]]]("«paired».labels(s)")
				isMerge := b.Have(
					"a label of W grouped at s is the merge of its split",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ site_group(R, W, t).labels(s)",
						},
						Conclusion: "x ∈ image(λy:(num → num). label_pack(«merged»(y)), «paired».labels(s))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]()
						inGrouped := c.Assume()
						c.Show(
							"split(x) is a label of the product whose merge is x",
							By(
								splitting.At(s, x),
								inGrouped,
								set_image.FunInImage.At(mergeLabel, pairedLabels, c.TermAs[Fun[Nat, Nat]]("«split»(x)"))))
					}))
				isLabel := b.Have(
					"a merge of a label of the product at s is a label of W grouped at s",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ image(λy:(num → num). label_pack(«merged»(y)), «paired».labels(s))",
						},
						Conclusion: "x ∈ site_group(R, W, t).labels(s)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]()
						inImage := c.Assume()
						_, preimage := c.ObtainAs[Fun[Nat, Nat]](
							"x is the merge of a label y of the product",
							"∃y:(num → num). x = label_pack(«merged»(y)) ∧ y ∈ «paired».labels(s)",
							By(inImage, set_basic.InImage))
						c.Show(
							"merges of the product's labels are W's",
							By(preimage, mergeLabels))
					}))
				b.Show(
					"each set lies in the other",
					By(isMerge, isLabel, set_order.SubsetAntisym, set_basic.SubsetDef))
			}))
		splitLabels := a.Have(
			"the split of a label of W grouped at s is a label of the product there",
			"∀s:B. ∀x:(num → num). x ∈ site_group(R, W, t).labels(s) ⇒ «split»(x) ∈ «paired».labels(s)",
			By(splitting))
		coefficients := a.Have(
			"W grouped at t has at a choice of its labels the product's coefficient at the split choice",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. y(s) ∈ site_group(R, W, t).labels(s)",
				},
				Conclusion: "site_group(R, W, t).coeff(y) = «paired».coeff(λs:B. «split»(y(s)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]()
				labelled := b.Assume()
				splitAt := b.Have(
					"at every site y splits into a label of the product that merges back to y",
					"∀s:B. «split»(y(s)) ∈ «paired».labels(s) ∧ label_pack(«merged»(«split»(y(s)))) = y(s)",
					By(splitting, labelled))
				mergedBack := b.Have(
					"merging the split choice gives y back",
					"(λs:B. label_pack(«merged»(«split»(y(s))))) = y",
					By(splitAt))
				atSplit := b.Have(
					"the product's coefficient at the split choice is W's at its merge",
					"«paired».coeff(λs:B. «split»(y(s))) = "+
						"site_group(R, W, t).coeff(λs:B. label_pack(«merged»(«split»(y(s)))))",
					By(mergeCoefficients.At(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. «split»(y(s))")), splitAt))
				b.Show(
					"which merge is y",
					mergedBack.Rw(),
					By(atSplit))
			}))
		a.Show(
			"W grouped at t is the product relabelled by the merge and the split",
			By(correspond, splitLabels, coefficients))
	}),
})}
