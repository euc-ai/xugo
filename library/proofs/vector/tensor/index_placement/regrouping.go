// regrouping.go — placed tensors that are equal up to restriction both
// ways: the same labels spelled two ways, each turned into the other by a
// map of labels that keeps the coefficients.

package index_placement

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_parity"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupProduct — placing the indices of a tensor product at sites gives,
// up to restriction both ways, the product of the two placed tensors. At a
// site b a label of the placed product packs a family of pairs, the pairing
// of a choice u of T's labels and a choice v of U's over the indices placed
// at b; a label of the product of the placed tensors is a pair of packs, the
// pair of the packs of such u and v. Reading the even and the odd halves of
// each packed pair turns the first spelling into the second, and packing the
// pairs of the halves of a pair of packs turns it back, the first reading
// undoing the second. At the choices of labels that pack, site by site, the
// pairings of families Y(b) and Z(b), the placed product's coefficient is T's
// at the family Y reads at each index i in the fibre of x(i), times U's at Z
// read the same way, and so is the other product's at the pairs of packs the
// choice reads as; so the two restrict to each other (RestrictionBothWays).
var GroupProduct = groupProductThm{family.Add(registry.ProofEntry{
	Name: "GroupProduct",
	Key:  "prop_3c77b6e48b1e4f9e",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀T U:site_tensor(A, num). ∀x:(num → B).",
		Hypotheses: []string{
			"site_tensor_on(R, I, T)",
			"site_tensor_on(R, I, U)",
		},
		Conclusion: "site_restriction(R, image(x, I), «placedProduct», «productOfPlaced») ∧ " +
			"site_restriction(R, image(x, I), «productOfPlaced», «placedProduct»)",
		Abbrev: Abbrev{
			{Name: "placedProduct", Text: "site_group(R, site_product(R, T, U), x)"},
			{Name: "productOfPlaced", Text: "site_product(R, site_group(R, T, x), site_group(R, U, x))"},
			// The choices of V's labels over the indices placed at b, and the two
			// readings of a label: a pack of pairs as a pair of packs, and back.
			{Name: "choices", Text: "λV:site_tensor(A, num). λb:B. " +
				"    indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, V.labels)"},
			{Name: "pairOfPacks", Text: "λw:(num → num). " +
				"    label_pair(label_pack(λi:num. λk:num. w(num_pair(i, 2 * k))), " +
				"        label_pack(λi:num. λk:num. w(num_pair(i, 2 * k + 1))))"},
			{Name: "packOfPairs", Text: "λw:(num → num). " +
				"    label_pack( " +
				"        λi:num. label_pair(λk:num. w(2 * num_pair(i, k)), λk:num. w(2 * num_pair(i, k) + 1)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		pairHalves := ctx.Lemma("∀w:(num → num). label_pair(λk:num. w(2 * k), λk:num. w(2 * k + 1)) = w",
			func(a *Argument, w *Arrow[Nat, Nat]) {
				a.Show(
					"place by place: an even place is twice its half, an odd place twice its half and one",
					Funext(),
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Do(Unfold(site_tensor.LabelPairDef))
						b.Cases(b.Term("nat_even(n)"))
						b.When(
							"n is even, so twice its half is n",
							func(c *Argument, even Fact) {
								c.Show(
									"n leaves no remainder on division by 2",
									ByArith(even, nat_parity.EvenIffModTwoZero.At(n)))
							})
						b.Otherwise(
							"n is odd, so twice its half and one is n",
							func(c *Argument, odd Fact) {
								c.Show(
									"n leaves the remainder 1 on division by 2",
									ByArith(odd, nat_parity.EvenIffModTwoZero.At(n)))
							})
					}))
			})
		pairChoices := ctx.Lemma("∀X Y:(B → set(num → num)). ∀S:set(B). "+
			"    indexed_functions(S, "+
			"        λs:B. λk:num. 0, "+
			"        λs:B. {label_pair(u, v) | u, v | u ∈ X(s) ∧ v ∈ Y(s)}) = "+
			"    {(λs:B. label_pair(u(s), v(s))) | "+
			"        u, "+
			"        v | "+
			"        u ∈ indexed_functions(S, λs:B. λk:num. 0, X) ∧ "+
			"        v ∈ indexed_functions(S, λs:B. λk:num. 0, Y)}",
			func(a *Argument, X, Y *Expr[Fun[B, Set[Fun[Nat, Nat]]]], S *Expr[Set[B]]) {
				a.Do(Simp(Fwd(set_basic.Extension)))
				a.FixAs[Fun2[B, Nat, Nat]]("z")
				a.Iff()
				a.Forward(
					"a choice of pairs is the pairing of its even halves and its odd halves",
					func(b *Argument, pairs Fact) {
						sites := b.Unfolded(pairs, indexed_functions.IndexedFunctionsDef)
						halvesAt := b.Have(
							"on S each z(s) pairs a label of X with one of Y, and its halves are those labels",
							"∀s:B. s ∈ S ⇒ (λk:num. z(s, 2 * k)) ∈ X(s) ∧ (λk:num. z(s, 2 * k + 1)) ∈ Y(s)",
							Derive(func(c *Argument) {
								c.FixAs[B]("s")
								inS := c.Assume()
								_, _, pair := c.Obtain2As[Fun[Nat, Nat], Fun[Nat, Nat]](
									"z(s) pairs a label u of X with a label v of Y",
									"∃u v:(num → num). u ∈ X(s) ∧ v ∈ Y(s) ∧ z(s) = label_pair(u, v)",
									By(inS, sites))
								parts := c.Conjuncts(
									pair,
									"u is a label of X at s",
									"v is a label of Y at s",
									"z(s) pairs u with v")
								c.Show(
									"the even places of the pair read u and the odd places v",
									parts[2].Rw(),
									Simp(Fwd(site_tensor.LabelPairEval)),
									By(parts[0], parts[1]))
							}))
						halves := b.Have(
							"so the halves of z are a choice from X and one from Y over S, λk. 0 off S",
							"(λs:B. λk:num. z(s, 2 * k)) ∈ indexed_functions(S, λs:B. λk:num. 0, X) ∧ "+
								"(λs:B. λk:num. z(s, 2 * k + 1)) ∈ indexed_functions(S, λs:B. λk:num. 0, Y)",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(halvesAt, sites))
						rejoined := b.Have(
							"each label z(s) is the pair of its halves",
							"z = (λs:B. label_pair(λk:num. z(s, 2 * k), λk:num. z(s, 2 * k + 1)))",
							Simp(Fwd(pairHalves)),
							Basic())
						b.Show(
							"z is the pairing of its halves",
							By(rejoined, halves))
					})
				a.Backward(
					"the pairing of a choice from X and one from Y chooses a pair of labels on S and λk. 0 off S",
					func(b *Argument, pairing Fact) {
						_, _, chosen := b.Unpack2(pairing, "u", "v")
						parts := b.Conjuncts(
							chosen,
							"u is a choice from X over S",
							"v is a choice from Y over S",
							"z pairs u with v")
						uSites := b.Unfolded(parts[0], indexed_functions.IndexedFunctionsDef)
						vSites := b.Unfolded(parts[1], indexed_functions.IndexedFunctionsDef)
						offS := b.Have(
							"off S both are λk. 0, and so is their pair",
							"∀s:B. s ∉ S ⇒ label_pair(u(s), v(s)) = (λk:num. 0)",
							By(uSites, vSites, site_tensor.LabelPairZero))
						b.Show(
							"on S the pairing takes the pair of a label of X and one of Y",
							parts[2].Rw(),
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							By(offS, uSites, vSites))
					})
			})
		choiceLabels := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num). ∀s:B.",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"y ∈ indexed_functions(J, λt:B. λk:num. 0, T.labels)",
			},
			Conclusion: "y(s) ∈ T.labels(s)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat],
			s *Expr[B],
			onJ, choice Fact,
		) {
			a.Show(
				"on J y takes T's labels, and off J the label λk. 0, T's one label there",
				BySets(a.Unfolded(choice, indexed_functions.IndexedFunctionsDef), site_tensor.OnOutside.Read(onJ)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			T, U *Expr[SiteTensor[A, Nat]],
			x *Arrow[Nat, B],
			onT, onU Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(x, I)")
			product := a.TermAs[SiteTensor[A, Nat]]("site_product(R, T, U)")
			placedT := a.TermAs[SiteTensor[A, B]]("site_group(R, T, x)")
			placedU := a.TermAs[SiteTensor[A, B]]("site_group(R, U, x)")
			placed := a.TermAs[SiteTensor[A, B]]("«placedProduct»")
			paired := a.TermAs[SiteTensor[A, B]]("«productOfPlaced»")
			onPlaced := a.Have(
				"the product of T and U is a tensor on I, so placing its indices gives a tensor on the image of I",
				"site_tensor_on(R, image(x, I), «placedProduct»)",
				By(onT, onU, Read(site_tensor.ProductOn, R).At(I, T, U), Read(GroupOn, R).At(I, product, x)))
			onPaired := a.Have(
				"placing the indices of T and of U gives tensors on the image of I, and so is their product",
				"site_tensor_on(R, image(x, I), «productOfPlaced»)",
				By(
					onT,
					onU,
					Read(GroupOn, R).At(I, T, x),
					Read(GroupOn, R).At(I, U, x),
					Read(site_tensor.ProductOn, R).At(J, placedT, placedU)))
			placedLabels := a.Have(
				"a label of the placed product packs the pairing of a choice "+
					"of T's labels and one of U's over the indices placed at b",
				"∀b:B. "+
					"    «placedProduct».labels(b) = "+
					"    {label_pack(λi:num. label_pair(u(i), v(i))) | "+
					"        u, "+
					"        v | "+
					"        u ∈ «choices»(T, b) ∧ v ∈ «choices»(U, b)}",
				Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteLabelsDef), Fwd(pairChoices)),
				BySets())
			pairedLabels := a.Have(
				"a label of the product of the placed tensors pairs "+
					"the packs of a choice of T's labels and one of U's",
				"∀b:B. "+
					"    «productOfPlaced».labels(b) = "+
					"    {label_pair(label_pack(u), label_pack(v)) | u, v | u ∈ «choices»(T, b) ∧ v ∈ «choices»(U, b)}",
				Derive(func(b *Argument) {
					b.FixAs[B]("b")
					b.Do(Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(SiteGroupDef),
						Fwd(set_basic.Extension)))
					b.FixAs[Fun[Nat, Nat]]("w")
					b.Iff()
					b.Forward(
						"a pair of packed choices is the pair of the packs of two choices",
						func(c *Argument, pairOfPacked Fact) {
							_, _, pq := c.Unpack2(pairOfPacked, "p", "q")
							parts := c.Conjuncts(
								pq,
								"p packs a choice of T's labels",
								"q packs a choice of U's labels",
								"w pairs p with q")
							_, packedT := c.Unpack(parts[0], "u")
							_, packedU := c.Unpack(parts[1], "v")
							c.Show(
								"w pairs the pack of u with the pack of v",
								By(parts[2], packedT, packedU))
						})
					b.Backward(
						"the pair of the packs of two choices pairs two packed choices",
						func(c *Argument, packs Fact) {
							_, _, uv := c.Unpack2(packs, "u", "v")
							parts := c.Conjuncts(
								uv,
								"u is a choice of T's labels",
								"v is a choice of U's labels",
								"w pairs the pack of u with the pack of v")
							c.Show(
								"the packs of u and v are labels of the placed tensors",
								parts[2].Rw(),
								By(parts[0], parts[1]))
						})
				}))
			packsToPair := a.Have(
				"the pair of packs read off a pack of pairs is the pair of the packs of the two families",
				"∀u v:(num → num → num). "+
					"    «pairOfPacks»(label_pack(λi:num. label_pair(u(i), v(i)))) = "+
					"    label_pair(label_pack(u), label_pack(v))",
				Simp(Fwd(LabelPackEval), Fwd(site_tensor.LabelPairEval)),
				Basic())
			pairToPacks := a.Have(
				"and the pack of pairs read off a pair of packs is the pack of the pairs of the two families",
				"∀u v:(num → num → num). "+
					"    «packOfPairs»(label_pair(label_pack(u), label_pack(v))) = "+
					"    label_pack(λi:num. label_pair(u(i), v(i)))",
				Simp(Fwd(LabelPackEval), Fwd(site_tensor.LabelPairEval)),
				Basic())
			zeros := a.Have(
				"read as a pair of packs, λk. 0 is itself: the pair of the packs of zero labels",
				"«pairOfPacks»(λk:num. 0) = (λk:num. 0)",
				Simp(Fwd(LabelPackZero), Fwd(site_tensor.LabelPairZero)),
				Basic())
			placedCoefficient := a.Have(
				"at the packs of the pairings of Y(b) and Z(b) the placed product's "+
					"coefficient is T's at Y times U's at Z, read in the fibres",
				Statement{
					Binders:    "∀Y Z:(B → num → num → num).",
					Hypotheses: []string{"∀b:B. Y(b) ∈ «choices»(T, b) ∧ Z(b) ∈ «choices»(U, b)"},
					Conclusion: "«placedProduct».coeff(λb:B. label_pack(λi:num. label_pair(Y(b, i), Z(b, i)))) = " +
						"T.coeff(λi:num. Y(x(i), i)) * U.coeff(λi:num. Z(x(i), i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun3[B, Nat, Nat, Nat]]("Y")
					b.FixAs[Fun3[B, Nat, Nat, Nat]]("Z")
					fibres := b.Assume()
					pairings := b.Have(
						"the pairing of Y(b) and Z(b) is a choice of the product's labels over the indices placed at b",
						"∀b:B. (λi:num. label_pair(Y(b, i), Z(b, i))) ∈ «choices»(site_product(R, T, U), b)",
						Simp(Fwd(pairChoices)),
						By(fibres))
					indices := b.Have(
						"each index i lies in the fibre of x(i), where Y and Z choose labels of T and of U",
						"∀i:num. Y(x(i), i) ∈ T.labels(i) ∧ Z(x(i), i) ∈ U.labels(i)",
						By(fibres, indexed_functions.IndexedFunctionsCoordinate))
					b.Show(
						"the placed coefficient is the product's at the pairing read in the fibres, T's times U's",
						By(
							pairings,
							indices,
							GroupCoeffPacking.At(
								ring,
								product,
								x,
								b.TermAs[Fun3[B, Nat, Nat, Nat]]("λb:B. λi:num. label_pair(Y(b, i), Z(b, i))")),
							site_tensor.ProductCoeffPairing.At(
								ring,
								T,
								U,
								b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. Y(x(i), i)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. Z(x(i), i)"))))
				}))
			pairedCoefficient := a.Have(
				"and at the pairs of the packs of Y(b) and Z(b) the "+
					"coefficient of the product of the placed tensors is the same",
				Statement{
					Binders:    "∀Y Z:(B → num → num → num).",
					Hypotheses: []string{"∀b:B. Y(b) ∈ «choices»(T, b) ∧ Z(b) ∈ «choices»(U, b)"},
					Conclusion: "«productOfPlaced».coeff(λb:B. label_pair(label_pack(Y(b)), label_pack(Z(b)))) = " +
						"T.coeff(λi:num. Y(x(i), i)) * U.coeff(λi:num. Z(x(i), i))",
				},
				Derive(func(b *Argument) {
					Y := b.FixAs[Fun3[B, Nat, Nat, Nat]]("Y")
					Z := b.FixAs[Fun3[B, Nat, Nat, Nat]]("Z")
					fibres := b.Assume()
					packs := b.Have(
						"the pack of Y(b) is a label of the placed T at b, and the pack of Z(b) one of the placed U",
						"∀b:B. "+
							"    label_pack(Y(b)) ∈ site_group(R, T, x).labels(b) ∧ "+
							"    label_pack(Z(b)) ∈ site_group(R, U, x).labels(b)",
						Simp(Fwd(SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
						By(fibres))
					b.Show(
						"the product's coefficient splits into the placed tensors', which are T's at Y and U's at Z",
						By(
							fibres,
							packs,
							site_tensor.ProductCoeffPairing.At(
								ring,
								placedT,
								placedU,
								b.TermAs[Fun2[B, Nat, Nat]]("λb:B. label_pack(Y(b))"),
								b.TermAs[Fun2[B, Nat, Nat]]("λb:B. label_pack(Z(b))")),
							GroupCoeffPacking.At(ring, T, x, Y),
							GroupCoeffPacking.At(ring, U, x, Z)))
				}))
			labelsForth := a.Have(
				"a label of the placed product reads as a label of the product "+
					"of the placed tensors: each pack of pairs as a pair of packs",
				Statement{
					Binders:    "∀b:B. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ «placedProduct».labels(b)"},
					Conclusion: "«pairOfPacks»(w) ∈ «productOfPlaced».labels(b)",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("b")
					b.FixAs[Fun[Nat, Nat]]("w")
					_, _, packed := b.Unpack2(b.Simplified(b.Assume(), Fwd(placedLabels)), "u", "v")
					parts := b.Conjuncts(
						packed,
						"u is a choice of T's labels at b",
						"v is a choice of U's labels at b",
						"w packs the pairing of u and v")
					b.Show(
						"w goes to the pair of the packs of u and v",
						parts[2].Rw(),
						Simp(Fwd(packsToPair), Fwd(pairedLabels)),
						By(parts[0], parts[1]))
				}))
			labelsBack := a.Have(
				"and back: each pair of packs reads as a pack of pairs, a label "+
					"of the placed product, which reads as the same pair of packs again",
				Statement{
					Binders:    "∀b:B. ∀w:(num → num).",
					Hypotheses: []string{"w ∈ «productOfPlaced».labels(b)"},
					Conclusion: "«packOfPairs»(w) ∈ «placedProduct».labels(b) ∧ «pairOfPacks»(«packOfPairs»(w)) = w",
				},
				Derive(func(b *Argument) {
					b.FixAs[B]("b")
					b.FixAs[Fun[Nat, Nat]]("w")
					_, _, packs := b.Unpack2(b.Simplified(b.Assume(), Fwd(pairedLabels)), "u", "v")
					parts := b.Conjuncts(
						packs,
						"u is a choice of T's labels at b",
						"v is a choice of U's labels at b",
						"w pairs the packs of u and v")
					b.Show(
						"w goes to the pack of the pairing of u and v, which reads as the pair of their packs",
						parts[2].Rw(),
						Simp(Fwd(pairToPacks), Fwd(packsToPair), Fwd(placedLabels)),
						By(parts[0], parts[1]))
				}))
			coefficients := a.Have(
				"at a choice y of the placed product's labels its coefficient "+
					"is the other product's at the pairs of packs y reads as",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(image(x, I), λb:B. λk:num. 0, «placedProduct».labels)"},
					Conclusion: "«placedProduct».coeff(y) = " +
						"«productOfPlaced».coeff(λb:B. COND(b ∈ image(x, I), «pairOfPacks»(y(b)), λk:num. 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					choice := b.Assume()
					everywhere := b.Have(
						"y takes a label of the placed product at every site",
						"∀b:B. y(b) ∈ «placedProduct».labels(b)",
						By(choice, onPlaced, At(choiceLabels, ring, J, placed, y)))
					off := b.Have(
						"and off the image of I the label λk. 0",
						"∀b:B. b ∉ image(x, I) ⇒ y(b) = (λk:num. 0)",
						By(choice, indexed_functions.IndexedFunctionsInactive))
					atSites := b.Have(
						"at each site y packs the pairing of a choice of T's labels and one of U's",
						"∀b:B. ∃u v:(num → num → num). "+
							"    u ∈ «choices»(T, b) ∧ v ∈ «choices»(U, b) ∧ y(b) = label_pack(λi:num. label_pair(u(i), v(i)))",
						By(b.Simplified(everywhere, Fwd(placedLabels))))
					Y, Z, chosen := b.Obtain2As[Fun3[B, Nat, Nat, Nat], Fun3[B, Nat, Nat, Nat]](
						"choose the two choices at every site b, Y(b) and Z(b)",
						"∃Y Z:(B → num → num → num). ∀b:B. "+
							"    Y(b) ∈ «choices»(T, b) ∧ "+
							"    Z(b) ∈ «choices»(U, b) ∧ "+
							"    y(b) = label_pack(λi:num. label_pair(Y(b, i), Z(b, i)))",
						By(atSites))
					read := b.Have(
						"so at a site of the image of I y reads as the pair of the "+
							"packs of Y(b) and Z(b), and off it λk. 0 reads as itself",
						"∀b:B. "+
							"    COND(b ∈ image(x, I), «pairOfPacks»(y(b)), λk:num. 0) = "+
							"    label_pair(label_pack(Y(b)), label_pack(Z(b)))",
						Derive(func(c *Argument) {
							site := c.FixAs[B]("b")
							c.Show(
								"at b, y(b) packs the pairing of Y(b) and Z(b), and λk. 0 when b is off the image",
								By(
									off.At(site),
									chosen.At(site),
									packsToPair.At(c.TermAs[Fun2[Nat, Nat, Nat]]("Y(b)"), c.TermAs[Fun2[Nat, Nat, Nat]]("Z(b)")),
									zeros))
						}))
					readAll := b.Have(
						"so y reads as the pairs of the packs of Y and Z",
						"(λb:B. COND(b ∈ image(x, I), «pairOfPacks»(y(b)), λk:num. 0)) = "+
							"(λb:B. label_pair(label_pack(Y(b)), label_pack(Z(b))))",
						By(read))
					packed := b.Have(
						"and y is the packs of the pairings of Y and Z",
						"y = (λb:B. label_pack(λi:num. label_pair(Y(b, i), Z(b, i))))",
						By(chosen))
					b.Show(
						"both coefficients are T's at Y times U's at Z",
						readAll.Rw(),
						packed.Rw(),
						By(chosen, placedCoefficient.At(Y, Z), pairedCoefficient.At(Y, Z)))
				}))
			a.Show(
				"reading each pack of pairs as a pair of packs and back "+
					"keeps the coefficients, so each is a restriction of the other",
				By(
					onPlaced,
					onPaired,
					labelsForth,
					labelsBack,
					coefficients,
					site_tensor.RestrictionBothWays.Read(R).At(
						J,
						placed,
						paired,
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λb:B. «pairOfPacks»"),
						a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λb:B. «packOfPairs»"))))
		})
	}),
})}

// GroupDiagonal — placing the indices of a diagonal at sites gives, up to
// restriction both ways, the diagonal on the sites they occupy, whether or not
// two indices share a site. The placed diagonal is one exactly at the packs of
// the diagonal choices, l at every index of I, and zero at its other choices:
// packing is onto its choices and keeps the coefficient (GroupChoices). The
// diagonal on the image is one exactly at its own diagonal choices, and at a
// site s of the image the pack of the diagonal choice of l determines l, some
// index of I sitting at s. A label l of L at a site s of the image goes to the
// pack at s of the diagonal choice of l, and the copy of a choice of the image
// diagonal is such a pack exactly when the choice is diagonal, so that map of
// labels takes the one tensor to the other (RestrictionByLabelMap). Back, the
// matrix at each site of the image with entry one where a placed label is the
// pack of the diagonal choice of a label of L takes the diagonal on the image
// to the placed one (RestrictionByMatricesEverySite): at the pack of the
// diagonal choice of l the sum keeps its one term, at the diagonal choice of l
// on the image, and at a choice that packs no diagonal choice every term has a
// zero factor or a zero coefficient. The packs of families that are not
// constant — two indices at one site with different labels — have zero rows,
// which is all the second direction trims.
var GroupDiagonal = groupDiagonalThm{family.Add(registry.ProofEntry{
	Name: "GroupDiagonal",
	Key:  "prop_23bc6b8b14b9788a",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀L:set(num → num). ∀x:(num → B).",
		Hypotheses: []string{
			"finite(I)",
			"finite(L)",
		},
		Conclusion: "site_restriction(R, image(x, I), «placedDiagonal», «imageDiagonal») ∧ " +
			"site_restriction(R, image(x, I), «imageDiagonal», «placedDiagonal»)",
		Abbrev: Abbrev{
			{Name: "placedDiagonal", Text: "site_group(R, site_diagonal(R, I, L), x)"},
			{Name: "imageDiagonal", Text: "site_diagonal(R, image(x, I), L)"},
			// The diagonal choice of l on I and on the image of I, and the copy of a
			// choice y, the pack of the diagonal choice of y(s) at each site s of
			// the image.
			{Name: "diagonalChoice", Text: "λl:(num → num). λi:num. COND(i ∈ I, l, λk:num. 0)"},
			{Name: "imageDiagonalChoice", Text: "λl:(num → num). λb:B. COND(b ∈ image(x, I), l, λk:num. 0)"},
			{Name: "copy", Text: "λy:(B → num → num). λs:B. " +
				"    COND(s ∈ image(x, I), «pack»(x, «diagonalChoice»(y(s)), s), λk:num. 0)"},
			// The product over the image of the indicators of the matrix entries Y
			// and Z meet, and the term of the matrix formula at Z.
			{Name: "indicatorProduct", Text: "λY:(B → num → num). λZ:(B → num → num). " +
				"    module_sum(R.mul, " +
				"        R.one, " +
				"        image(x, I), " +
				"        λs:B. COND(Y(s) = «pack»(x, «diagonalChoice»(Z(s)), s), R.one, R.zero))"},
			{Name: "term", Text: "λY:(B → num → num). λZ:(B → num → num). " +
				"    «indicatorProduct»(Y, Z) * «imageDiagonal».coeff(Z)"},
			{Name: "indexChoices", Text: "indexed_functions(I, " +
				"    λi:num. λk:num. 0, " +
				"    site_diagonal(R, I, L).labels)"},
			{Name: "placedChoices", Text: "indexed_functions(image(x, I), " +
				"    λb:B. λk:num. 0, " +
				"    «placedDiagonal».labels)"},
			{Name: "imageChoices", Text: "indexed_functions(image(x, I), " +
				"    λb:B. λk:num. 0, " +
				"    «imageDiagonal».labels)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		copyChoice := ctx.Lemma(Statement{
			Binders: "∀J:set(B). " +
				"∀X W:(B → set(num → num)). " +
				"∀φ:(B → (num → num) → num → num). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"y ∈ indexed_functions(J, λs:B. λk:num. 0, X)",
				"∀s:B. ∀u:(num → num). s ∈ J ∧ u ∈ X(s) ⇒ φ(s, u) ∈ W(s)",
			},
			Conclusion: "(λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0)) ∈ indexed_functions(J, λs:B. λk:num. 0, W)",
		}, func(
			a *Argument,
			J *Expr[Set[B]],
			X, W *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
			φ *Arrow2[B, Fun[Nat, Nat], Fun[Nat, Nat]],
			y *Arrow2[B, Nat, Nat],
			choice, labels Fact,
		) {
			a.Show(
				"on J the copy takes the labels φ sends y's to, labels of W, and off J the label λk. 0",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(choice, labels, indexed_functions.IndexedFunctionsCoordinate))
		})
		// At a site s of the image of I some index i of I sits, and the pack at s
		// of the diagonal choice of l holds l(j) at the place num_pair(i, j).
		separated := ctx.Lemma(Statement{
			Binders: "∀I:set(num). ∀x:(num → B). ∀s:B. ∀l m:(num → num).",
			Hypotheses: []string{
				"s ∈ image(x, I)",
				"«pack»(x, «diagonalChoice»(l), s) = «pack»(x, «diagonalChoice»(m), s)",
			},
			Conclusion: "l = m",
		}, func(
			a *Argument,
			I *Expr[Set[Nat]],
			x *Arrow[Nat, B],
			s *Expr[B],
			l, m *Arrow[Nat, Nat],
			inImage, samePack Fact,
		) {
			i, placedAt := a.ObtainAs[Nat](
				"an index i of I is placed at s",
				"∃i:num. s = x(i) ∧ i ∈ I",
				By(inImage, set_basic.InImage))
			familyL := a.TermAs[Fun2[Nat, Nat, Nat]]("«at»(x, «diagonalChoice»(l), s)")
			familyM := a.TermAs[Fun2[Nat, Nat, Nat]]("«at»(x, «diagonalChoice»(m), s)")
			a.Show(
				"place by place: l(j) and m(j) are what the two packs hold at num_pair(i, j)",
				Funext(),
				a.ForEach(func(j *Expr[Nat]) Action {
					return By(samePack, placedAt, At(LabelPackEval, familyL, i, j), At(LabelPackEval, familyM, i, j))
				}))
		})
		// Packing is onto the placed diagonal's choices and keeps the coefficient
		// (GroupChoices), and the diagonal on I is one exactly at its diagonal
		// choices.
		placedIndicator := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀I:set(num). ∀L:set(num → num). ∀x:(num → B).",
			Conclusion: "(∀l:(num → num). l ∈ L ⇒ «pack»(x, «diagonalChoice»(l)) ∈ «placedChoices») ∧ " +
				"(∀l:(num → num). l ∈ L ⇒ «placedDiagonal».coeff(«pack»(x, «diagonalChoice»(l))) = R.one) ∧ " +
				"(∀Y:(B → num → num). " +
				"    Y ∈ «placedChoices» ∧ ¬(∃l:(num → num). l ∈ L ∧ Y = «pack»(x, «diagonalChoice»(l))) ⇒ " +
				"    «placedDiagonal».coeff(Y) = R.zero)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			x *Arrow[Nat, B],
		) {
			J := a.TermAs[Set[B]]("image(x, I)")
			index := a.TermAs[SiteTensor[A, Nat]]("site_diagonal(R, I, L)")
			outside := a.Have(
				"off I the diagonal carries the one label λk. 0",
				"∀i:num. i ∉ I ⇒ site_diagonal(R, I, L).labels(i) = {λk:num. 0}",
				By(site_tensor.SiteDiagonalDef, site_tensor.SiteLabelsDef))
			grouping := At(GroupChoices, R, I, J, index, x)
			onto := a.Have(
				"packing maps the choices of the diagonal's labels "+
					"on I onto the choices of the placed diagonal's labels",
				"image(«pack»(x), «indexChoices») = «placedChoices»",
				By(outside, set_order.SubsetRefl.At(J), grouping))
			keeps := a.Have(
				"and keeps the coefficient",
				Statement{
					Binders:    "∀t:(num → num → num).",
					Hypotheses: []string{"t ∈ «indexChoices»"},
					Conclusion: "«placedDiagonal».coeff(«pack»(x, t)) = site_diagonal(R, I, L).coeff(t)",
				},
				By(outside, set_order.SubsetRefl.At(J), grouping))
			constantChoice := a.Have(
				"the diagonal choice of a label l of L, l at every "+
					"index of I, is a choice of the diagonal's labels",
				"∀l:(num → num). l ∈ L ⇒ «diagonalChoice»(l) ∈ «indexChoices»",
				Simp(
					Fwd(indexed_functions.IndexedFunctionsDef),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteLabelsDef)),
				BySets())
			packedChoice := a.Have(
				"so its pack is a choice of the placed diagonal's labels",
				"∀l:(num → num). l ∈ L ⇒ «pack»(x, «diagonalChoice»(l)) ∈ «placedChoices»",
				Derive(func(b *Argument) {
					l := b.FixAs[Fun[Nat, Nat]]("l")
					inL := b.Assume()
					b.Show(
						"the placed choices are the packs of the diagonal's choices",
						onto.RwRev(),
						By(
							inL,
							constantChoice.At(l),
							set_image.FunInImage.At(
								b.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun2[B, Nat, Nat]]]("«pack»(x)"),
								b.TermAs[Set[Fun2[Nat, Nat, Nat]]]("«indexChoices»"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("«diagonalChoice»(l)"))))
				}))
			placedOne := a.Have(
				"at the pack of the diagonal choice of l the placed diagonal's coefficient is one",
				"∀l:(num → num). l ∈ L ⇒ «placedDiagonal».coeff(«pack»(x, «diagonalChoice»(l))) = R.one",
				Derive(func(b *Argument) {
					l := b.FixAs[Fun[Nat, Nat]]("l")
					inL := b.Assume()
					b.Show(
						"packing keeps the coefficient, and the diagonal is one at its diagonal choices",
						CalcEq(
							Leg(
								b.TermAs[A]("site_diagonal(R, I, L).coeff(«diagonalChoice»(l))"),
								"packing keeps the coefficient",
								By(inL, constantChoice.At(l), keeps.At(b.TermAs[Fun2[Nat, Nat, Nat]]("«diagonalChoice»(l)")))),
							FinalLeg(
								"the diagonal choice of l is a diagonal choice",
								Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
								By(inL))))
				}))
			placedZero := a.Have(
				"and at a choice of its labels that packs no diagonal choice it is zero",
				Statement{
					Binders: "∀Y:(B → num → num).",
					Hypotheses: []string{
						"Y ∈ «placedChoices»",
						"¬(∃l:(num → num). l ∈ L ∧ Y = «pack»(x, «diagonalChoice»(l)))",
					},
					Conclusion: "«placedDiagonal».coeff(Y) = R.zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("Y")
					given := b.Conjuncts(
						b.Assume(),
						"Y is a choice of the placed diagonal's labels",
						"Y packs no diagonal choice")
					t, unpacked := b.ObtainAs[Fun2[Nat, Nat, Nat]](
						"Y is the pack of a choice t of the diagonal's labels on I",
						"∃t:(num → num → num). Y = «pack»(x, t) ∧ t ∈ «indexChoices»",
						By(given[0], onto, set_basic.InImage))
					parts := b.Conjuncts(
						unpacked,
						"Y is the pack of t",
						"t is a choice of the diagonal's labels on I")
					notDiagonal := b.Have(
						"so t is no diagonal choice",
						"¬(∃l:(num → num). l ∈ L ∧ t = «diagonalChoice»(l))",
						By(parts[0], given[1]))
					b.Show(
						"packing keeps the coefficient, and the diagonal vanishes off its diagonal choices",
						parts[0].Rw(),
						CalcEq(
							Leg(
								b.TermAs[A]("site_diagonal(R, I, L).coeff(t)"),
								"packing keeps the coefficient",
								By(parts[1], keeps.At(t))),
							FinalLeg(
								"t is no diagonal choice",
								Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
								By(notDiagonal))))
				}))
			a.Show(
				"the placed diagonal is one at the packs of the diagonal "+
					"choices, among its choices, and zero at its other choices",
				By(packedChoice, placedOne, placedZero))
		})
		imageIndicator := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀I:set(num). ∀L:set(num → num). ∀x:(num → B).",
			Conclusion: "(∀l:(num → num). l ∈ L ⇒ «imageDiagonalChoice»(l) ∈ «imageChoices») ∧ " +
				"(∀y:(B → num → num). " +
				"    «imageDiagonal».coeff(y) = " +
				"    COND(∃l:(num → num). l ∈ L ∧ y = «imageDiagonalChoice»(l), R.one, R.zero))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			x *Arrow[Nat, B],
		) {
			a.Show(
				"the image diagonal is one exactly at its diagonal choices, "+
					"which take a label of L on the image of I and λk. 0 off it",
				SplitConj(
					Case(
						"the diagonal choice of l on the image of I is a choice of the image diagonal's labels",
						Simp(
							Fwd(indexed_functions.IndexedFunctionsDef),
							Fwd(site_tensor.SiteDiagonalDef),
							Fwd(site_tensor.SiteLabelsDef)),
						BySets()),
					Case(
						"the image diagonal's coefficient is one at its diagonal choices and zero elsewhere",
						By(site_tensor.SiteDiagonalDef, site_tensor.SiteCoeffDef)),
				))
		})
		// At the pack of the diagonal choice of l the sum keeps its one term, at
		// the diagonal choice of l on the image; at a choice that packs no
		// diagonal choice every term has a zero factor or a zero coefficient.
		formula := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀I:set(num). ∀L:set(num → num). ∀x:(num → B). ∀Y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, image(x, I), «imageDiagonal»)",
				"Y ∈ «placedChoices»",
			},
			Conclusion: "«placedDiagonal».coeff(Y) = module_sum(R.add, R.zero, «imageChoices», «term»(Y))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			x *Arrow[Nat, B],
			Y *Expr[Fun2[B, Nat, Nat]],
			onDiagonal, choice Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(x, I)")
			zero := a.TermAs[Fun2[B, Nat, Nat]]("λb:B. λk:num. 0")
			placedLabels := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«placedDiagonal».labels")
			diagonalLabels := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«imageDiagonal».labels")
			imageChoices := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«imageChoices»")
			terms := a.TermAs[Fun[Fun2[B, Nat, Nat], A]]("«term»(Y)")
			finiteJ := site_tensor.OnFinite.Read(onDiagonal)
			placed := a.Conjuncts(
				At(placedIndicator, ring, I, L, x),
				"the packs of the diagonal choices are choices of the placed diagonal's labels",
				"where it is one",
				"and at its other choices it is zero")
			image := a.Conjuncts(
				At(imageIndicator, ring, I, L, x),
				"the diagonal choices on the image are choices of the image diagonal's labels",
				"where the image diagonal is one, and zero elsewhere")
			productOne := a.Have(
				"a product of indicators whose every factor is one is one",
				Statement{
					Binders:    "∀Z:(B → num → num).",
					Hypotheses: []string{"∀s:B. s ∈ image(x, I) ⇒ Y(s) = «pack»(x, «diagonalChoice»(Z(s)), s)"},
					Conclusion: "«indicatorProduct»(Y, Z) = R.one",
				},
				By(finiteJ, finite_sum.ModuleSumIdentity.Read(comm_ring.MulMonoidOn.Read(R))))
			productZero := a.Have(
				"a product of indicators with a factor zero at a site of the image is zero",
				Statement{
					Binders: "∀Z:(B → num → num). ∀s:B.",
					Hypotheses: []string{
						"s ∈ image(x, I)",
						"Y(s) ≠ «pack»(x, «diagonalChoice»(Z(s)), s)",
					},
					Conclusion: "«indicatorProduct»(Y, Z) = R.zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("Z")
					s := b.FixAs[B]("s")
					given := b.Conjuncts(
						b.Assume(),
						"s is a site of the image of I",
						"Y(s) is not the pack of the diagonal choice of Z(s) at s")
					b.Show(
						"the factor at s is zero, and zero absorbs the product of the factors, each one or zero",
						By(
							finiteJ,
							given[0],
							given[1],
							comm_ring.MulLeftZeroOn.Read(R),
							comm_ring.OneIn.Read(R),
							comm_ring.ZeroIn.Read(R),
							finite_sum.ModuleSumAbsorbing.Read(comm_ring.MulMonoidOn.Read(R)).At(
								J,
								s,
								b.TermAs[A]("R.zero"),
								b.TermAs[Fun[B, A]]("λt:B. COND(Y(t) = «pack»(x, «diagonalChoice»(Z(t)), t), R.one, R.zero)"))))
				}))
			productIn := a.Have(
				"every product of indicators lies in the carrier, a finite product of ones and zeros",
				"∀Z:(B → num → num). «indicatorProduct»(Y, Z) ∈ R.carrier",
				By(
					finiteJ,
					comm_ring.OneIn.Read(R),
					comm_ring.ZeroIn.Read(R),
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R))))
			coefficientIn := a.Have(
				"and so does every coefficient of the image diagonal",
				"∀w:(B → num → num). «imageDiagonal».coeff(w) ∈ R.carrier",
				By(onDiagonal, site_tensor.OnCoeffIn.Read(R)))
			termIn := a.Have(
				"so every term of the matrix formula lies in the carrier",
				"∀Z:(B → num → num). «term»(Y, Z) ∈ R.carrier",
				By(productIn, coefficientIn, comm_ring.MulIn.Read(R)))
			finiteChoices := a.Have(
				"the image diagonal has finitely many choices of labels on the image of I",
				"finite(«imageChoices»)",
				By(finiteJ, site_tensor.OnLabelsFinite.Read(onDiagonal), indexed_functions.IndexedFunctionsFinite))
			a.Cases(a.Term("∃l:(num → num). l ∈ L ∧ Y = «pack»(x, «diagonalChoice»(l))"))
			a.When(
				"Y packs the diagonal choice of a label l: the sum keeps its one term, at the diagonal choice of l",
				func(b *Argument, packed Fact) {
					l, chosen := b.UnpackAs[Fun[Nat, Nat]](packed, "l")
					parts := b.Conjuncts(
						chosen,
						"l is a label of L",
						"Y is the pack of the diagonal choice of l")
					inL, isPacked := parts[0], parts[1]
					diagonalL := b.TermAs[Fun2[B, Nat, Nat]]("«imageDiagonalChoice»(l)")
					aligned := b.Have(
						"at a site s of the image Y(s) is the pack of the diagonal "+
							"choice of the label the diagonal choice of l takes at s",
						"∀s:B. s ∈ image(x, I) ⇒ Y(s) = «pack»(x, «diagonalChoice»(«imageDiagonalChoice»(l, s)), s)",
						Derive(func(c *Argument) {
							c.FixAs[B]("s")
							inJ := c.Assume()
							c.Show(
								"the diagonal choice of l takes l on the image",
								isPacked.Rw(),
								By(Normalized, inJ))
						}))
					elsewhere := b.Have(
						"and every other term is zero",
						"∀Z:(B → num → num). Z ∈ «imageChoices» ∧ Z ≠ «imageDiagonalChoice»(l) ⇒ «term»(Y, Z) = R.zero",
						Derive(func(c *Argument) {
							Z := c.FixAs[Fun2[B, Nat, Nat]]("Z")
							given := c.Conjuncts(
								c.Assume(),
								"Z is a choice of the image diagonal's labels",
								"other than the diagonal choice of l")
							s, differ := c.ObtainAs[B](
								"a site s of the image where Z does not take l",
								"∃s:B. s ∈ image(x, I) ∧ Z(s) ≠ «imageDiagonalChoice»(l, s)",
								By(
									given[0],
									given[1],
									inL,
									image[0].At(l),
									indexed_functions.IndexedFunctionsExtensional.At(J, zero, diagonalLabels, Z, diagonalL)))
							at := c.Conjuncts(
								differ,
								"s is a site of the image",
								"Z(s) is not l")
							zeroProduct := c.Have(
								"Y(s) packs the diagonal choice of l, not of Z(s), so the product of indicators at Z is zero",
								"«indicatorProduct»(Y, Z) = R.zero",
								By(
									at[0],
									at[1],
									aligned.At(s),
									At(
										separated,
										I,
										x,
										s,
										c.TermAs[Fun[Nat, Nat]]("«imageDiagonalChoice»(l, s)"),
										c.TermAs[Fun[Nat, Nat]]("Z(s)")),
									productZero.At(Z, s)))
							c.Show(
								"zero times a coefficient in the carrier",
								By(zeroProduct, coefficientIn.At(Z), comm_ring.MulLeftZeroOn.Read(R)))
						}))
					b.Show(
						"the coefficient at Y is one, the one term of the sum",
						CalcEq(
							Leg(
								b.TermAs[A]("R.one"),
								"Y packs the diagonal choice of l",
								isPacked.Rw(),
								By(inL, placed[1].At(l))),
							Leg(
								b.TermAs[A]("«term»(Y, «imageDiagonalChoice»(l))"),
								"the term at the diagonal choice of l is one: every factor of its "+
									"product of indicators is one, and so is the image diagonal's coefficient",
								By(
									aligned,
									inL,
									productOne.At(diagonalL),
									image[1].At(diagonalL),
									comm_ring.OneIn.Read(R),
									comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)))),
							FinalLeg(
								"a finite sum whose one nonzero term is at the diagonal choice of l",
								By(
									finiteChoices,
									inL,
									image[0].At(l),
									termIn,
									elsewhere,
									finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
										imageChoices, diagonalL, terms)))))
				})
			a.Otherwise(
				"Y packs no diagonal choice: its coefficient and every term are zero",
				func(b *Argument, notPacked Fact) {
					vanish := b.Have(
						"every term vanishes",
						"∀Z:(B → num → num). Z ∈ «imageChoices» ⇒ «term»(Y, Z) = R.zero",
						Derive(func(c *Argument) {
							Z := c.FixAs[Fun2[B, Nat, Nat]]("Z")
							c.Assume()
							c.Cases(c.Term("∃l:(num → num). l ∈ L ∧ Z = «imageDiagonalChoice»(l)"))
							c.When(
								"Z is the diagonal choice of a label l: Y differs from the "+
									"pack of the diagonal choice of l at a site of the image",
								func(d *Argument, diagonalZ Fact) {
									l, chosen := d.UnpackAs[Fun[Nat, Nat]](diagonalZ, "l")
									parts := d.Conjuncts(
										chosen,
										"l is a label of L",
										"Z is the diagonal choice of l")
									s, differ := d.ObtainAs[B](
										"a site s of the image where Y is not the pack of the diagonal choice of l",
										"∃s:B. s ∈ image(x, I) ∧ Y(s) ≠ «pack»(x, «diagonalChoice»(l), s)",
										By(
											choice,
											parts[0],
											notPacked,
											placed[0].At(l),
											indexed_functions.IndexedFunctionsExtensional.At(
												J,
												zero,
												placedLabels,
												Y,
												d.TermAs[Fun2[B, Nat, Nat]]("«pack»(x, «diagonalChoice»(l))"))))
									at := d.Conjuncts(
										differ,
										"s is a site of the image",
										"Y(s) is not that pack")
									zeroProduct := d.Have(
										"Z takes l at s, so the factor of its product of indicators at s is zero",
										"«indicatorProduct»(Y, Z) = R.zero",
										By(at[0], at[1], parts[1], productZero.At(Z, s)))
									d.Show(
										"zero times a coefficient in the carrier",
										By(zeroProduct, coefficientIn.At(Z), comm_ring.MulLeftZeroOn.Read(R)))
								})
							c.Otherwise(
								"Z is no diagonal choice: the image diagonal's coefficient there is zero",
								func(d *Argument, notDiagonal Fact) {
									d.Show(
										"the image diagonal vanishes at Z, and a product in the carrier times zero is zero",
										By(notDiagonal, image[1].At(Z), productIn.At(Z), comm_ring.MulRightZeroOn.Read(R)))
								})
						}))
					b.Show(
						"so the sum is zero, the placed diagonal's coefficient at Y",
						By(
							choice,
							notPacked,
							vanish,
							finiteChoices,
							placed[2].At(Y),
							finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(imageChoices, terms)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			I *Expr[Set[Nat]],
			L *Expr[Set[Fun[Nat, Nat]]],
			x *Arrow[Nat, B],
			finiteI, finiteL Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			J := a.TermAs[Set[B]]("image(x, I)")
			placed := a.TermAs[SiteTensor[A, B]]("«placedDiagonal»")
			diagonal := a.TermAs[SiteTensor[A, B]]("«imageDiagonal»")
			zero := a.TermAs[Fun2[B, Nat, Nat]]("λb:B. λk:num. 0")
			placedLabels := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«placedDiagonal».labels")
			diagonalLabels := a.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«imageDiagonal».labels")
			relabel := a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]](
				"λs:B. λu:(num → num). «pack»(x, «diagonalChoice»(u), s)")
			onIndex := a.Have(
				"the diagonal on I is a tensor on I",
				"site_tensor_on(R, I, site_diagonal(R, I, L))",
				By(finiteI, finiteL, set_order.SubsetRefl, Read(site_tensor.DiagonalOn, R)))
			finiteJ := a.Have(
				"the image of I is finite",
				"finite(image(x, I))",
				By(finiteI, finite_set.FiniteImage))
			onPlaced := a.Have(
				"placing its indices at sites gives a tensor on the image of I",
				"site_tensor_on(R, image(x, I), «placedDiagonal»)",
				By(onIndex, Read(GroupOn, R)))
			onDiagonal := a.Have(
				"and the diagonal on the image of I is a tensor on it",
				"site_tensor_on(R, image(x, I), «imageDiagonal»)",
				By(finiteJ, finiteL, set_order.SubsetRefl, Read(site_tensor.DiagonalOn, R)))
			placedSide := a.Conjuncts(
				At(placedIndicator, ring, I, L, x),
				"the packs of the diagonal choices are choices of the placed diagonal's labels",
				"where it is one",
				"and at its other choices it is zero")
			imageSide := a.Conjuncts(
				At(imageIndicator, ring, I, L, x),
				"the diagonal choices on the image are choices of the image diagonal's labels",
				"where the image diagonal is one, and zero elsewhere")
			labels := a.Have(
				"a label u of the image diagonal at a site s of the image goes to the "+
					"pack of the diagonal choice of u at s, a label of the placed diagonal",
				Statement{
					Binders: "∀s:B. ∀u:(num → num).",
					Hypotheses: []string{
						"s ∈ image(x, I)",
						"u ∈ «imageDiagonal».labels(s)",
					},
					Conclusion: "«pack»(x, «diagonalChoice»(u), s) ∈ «placedDiagonal».labels(s)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					u := b.FixAs[Fun[Nat, Nat]]("u")
					given := b.Conjuncts(
						b.Assume(),
						"s is a site of the image of I",
						"u is a label of the image diagonal at s")
					inL := b.Have(
						"at a site of the image the image diagonal's labels are L",
						"u ∈ L",
						By(given[0], given[1], site_tensor.SiteDiagonalDef, site_tensor.SiteLabelsDef))
					b.Show(
						"the pack of the diagonal choice of u is a choice of the placed diagonal's labels",
						By(
							given[0],
							inL,
							placedSide[0].At(u),
							indexed_functions.IndexedFunctionsCoordinate.At(
								J,
								zero,
								placedLabels,
								s,
								b.TermAs[Fun2[B, Nat, Nat]]("«pack»(x, «diagonalChoice»(u))"))))
				}))
			copied := a.Have(
				"so the copy of a choice of the image diagonal's "+
					"labels is a choice of the placed diagonal's labels",
				"∀y:(B → num → num). y ∈ «imageChoices» ⇒ «copy»(y) ∈ «placedChoices»",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					choice := b.Assume()
					b.Show(
						"the copy of a choice along a map of labels into the placed diagonal's",
						By(choice, labels, At(copyChoice, J, diagonalLabels, placedLabels, relabel, y)))
				}))
			copyDiagonal := a.Have(
				"the copy of a choice y is the pack of the diagonal "+
					"choice of l exactly when y is the diagonal choice of l",
				Statement{
					Binders: "∀y:(B → num → num). ∀l:(num → num).",
					Hypotheses: []string{
						"y ∈ «imageChoices»",
						"l ∈ L",
					},
					Conclusion: "«copy»(y) = «pack»(x, «diagonalChoice»(l)) ⇔ y = «imageDiagonalChoice»(l)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					l := b.FixAs[Fun[Nat, Nat]]("l")
					given := b.Conjuncts(
						b.Assume(),
						"y is a choice of the image diagonal's labels",
						"l is a label of L")
					choice, inL := given[0], given[1]
					b.Iff()
					b.Forward(
						"where the copy packs the diagonal choice of l, y takes l at every site of the image",
						func(c *Argument, same Fact) {
							agree := c.Have(
								"at a site s of the image the diagonal choices of y(s) and of l pack alike, so y(s) is l",
								"∀s:B. s ∈ image(x, I) ⇒ y(s) = «imageDiagonalChoice»(l, s)",
								Derive(func(d *Argument) {
									s := d.FixAs[B]("s")
									inJ := d.Assume()
									d.Show(
										"the pack at s determines the label",
										By(inJ, same, At(separated, I, x, s, d.TermAs[Fun[Nat, Nat]]("y(s)"), l)))
								}))
							c.Show(
								"two choices of the image diagonal's labels that agree on the image are equal",
								By(
									choice,
									inL,
									agree,
									imageSide[0].At(l),
									indexed_functions.IndexedFunctionsExtensional.At(
										J,
										zero,
										diagonalLabels,
										y,
										c.TermAs[Fun2[B, Nat, Nat]]("«imageDiagonalChoice»(l)"))))
						})
					b.Backward(
						"the copy of the diagonal choice of l packs the diagonal choice of l at every site of the image",
						func(c *Argument, isDiagonal Fact) {
							agree := c.Have(
								"at a site of the image y takes l",
								"∀s:B. s ∈ image(x, I) ⇒ «copy»(y, s) = «pack»(x, «diagonalChoice»(l), s)",
								Derive(func(d *Argument) {
									d.FixAs[B]("s")
									inJ := d.Assume()
									d.Show(
										"y is the diagonal choice of l, which takes l on the image",
										isDiagonal.Rw(),
										By(Normalized, inJ))
								}))
							c.Show(
								"two choices of the placed diagonal's labels that agree on the image are equal",
								By(
									choice,
									inL,
									agree,
									copied.At(y),
									placedSide[0].At(l),
									indexed_functions.IndexedFunctionsExtensional.At(
										J,
										zero,
										placedLabels,
										c.TermAs[Fun2[B, Nat, Nat]]("«copy»(y)"),
										c.TermAs[Fun2[B, Nat, Nat]]("«pack»(x, «diagonalChoice»(l))"))))
						})
				}))
			coefficients := a.Have(
				"at a choice y of the image diagonal's labels its "+
					"coefficient is the placed diagonal's at the copy of y",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ «imageChoices»"},
					Conclusion: "«imageDiagonal».coeff(y) = «placedDiagonal».coeff(«copy»(y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					choice := b.Assume()
					b.Cases(b.Term("∃l:(num → num). l ∈ L ∧ y = «imageDiagonalChoice»(l)"))
					b.When(
						"y is the diagonal choice of a label l: both coefficients are one",
						func(c *Argument, diagonalChoice Fact) {
							one := c.Have(
								"the image diagonal is one at its diagonal choices",
								"«imageDiagonal».coeff(y) = R.one",
								By(diagonalChoice, imageSide[1].At(y)))
							l, chosen := c.UnpackAs[Fun[Nat, Nat]](diagonalChoice, "l")
							parts := c.Conjuncts(
								chosen,
								"l is a label of L",
								"y is the diagonal choice of l")
							isPacked := c.Have(
								"so the copy of y is the pack of the diagonal choice of l",
								"«copy»(y) = «pack»(x, «diagonalChoice»(l))",
								By(choice, parts[0], parts[1], copyDiagonal.At(y, l)))
							c.Show(
								"where the placed diagonal is one",
								isPacked.Rw(),
								By(one, parts[0], placedSide[1].At(l)))
						})
					b.Otherwise(
						"y is no diagonal choice: both coefficients are zero",
						func(c *Argument, notDiagonal Fact) {
							notPacked := c.Have(
								"the copy of y is the pack of no diagonal choice: that would make y a diagonal choice",
								"∀l:(num → num). l ∈ L ⇒ «copy»(y) ≠ «pack»(x, «diagonalChoice»(l))",
								Derive(func(d *Argument) {
									l := d.FixAs[Fun[Nat, Nat]]("l")
									inL := d.Assume()
									d.Show(
										"the copy is the pack of the diagonal choice of l only where y is the diagonal choice of l",
										By(choice, inL, notDiagonal, copyDiagonal.At(y, l)))
								}))
							zeroImage := c.Have(
								"the image diagonal vanishes off its diagonal choices",
								"«imageDiagonal».coeff(y) = R.zero",
								By(notDiagonal, imageSide[1].At(y)))
							zeroPlaced := c.Have(
								"and the placed diagonal at the copy of y, a choice that packs no diagonal choice",
								"«placedDiagonal».coeff(«copy»(y)) = R.zero",
								By(choice, notPacked, copied.At(y), placedSide[2].At(c.TermAs[Fun2[B, Nat, Nat]]("«copy»(y)"))))
							c.Show(
								"both are zero",
								By(zeroImage, zeroPlaced))
						})
				}))
			imageBelowPlaced := a.Have(
				"the image diagonal is a restriction of the placed diagonal: a label "+
					"l at a site of the image goes to the pack of its diagonal choice there",
				"site_restriction(R, image(x, I), «imageDiagonal», «placedDiagonal»)",
				By(
					onDiagonal,
					onPlaced,
					labels,
					coefficients,
					Read(site_tensor.RestrictionByLabelMap, R).At(J, diagonal, placed, relabel)))
			entries := a.Have(
				"the entries of the matrices, one and zero, lie in the carrier",
				"∀s:B. ∀v u:(num → num). COND(v = «pack»(x, «diagonalChoice»(u), s), R.one, R.zero) ∈ R.carrier",
				By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
			placedBelowImage := a.Have(
				"and the placed diagonal is a restriction of the image diagonal: "+
					"the matrix at each site is one where a label packs a diagonal choice",
				"site_restriction(R, image(x, I), «placedDiagonal», «imageDiagonal»)",
				By(
					onPlaced,
					onDiagonal,
					entries,
					Read(formula, R).At(I, L, x),
					site_tensor.RestrictionByMatricesEverySite.Read(R).At(
						J,
						placed,
						diagonal,
						a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
							"λs:B. λv:(num → num). λu:(num → num). "+
								"    COND(v = «pack»(x, «diagonalChoice»(u), s), R.one, R.zero)"))))
			a.Show(
				"each is a restriction of the other",
				By(placedBelowImage, imageBelowPlaced))
		})
	}),
})}
