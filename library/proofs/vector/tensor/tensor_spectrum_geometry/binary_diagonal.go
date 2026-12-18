package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// BinaryDiagonalFromCrossingPairs — if across every cut of a finite set J of at least two sites some
// pair of sites, one on each side, has its binary diagonal restricting to U, then the binary diagonal
// on all of J restricts to a positive power of U. The site sets whose binary diagonal restricts to a
// positive power of U include a crossing pair; each one short of J grows by the crossing pair of the
// cut it makes, joined to it in the next power; so J is one of them.
var BinaryDiagonalFromCrossingPairs = binaryDiagonalFromCrossingPairsThm{family.Add(registry.ProofEntry{
	Name: "BinaryDiagonalFromCrossingPairs",
	Key:  "prop_cd39ad4a22e7af7a",
	Reading: "Binary diagonals crossing every nontrivial cut give " +
		"a full binary diagonal restriction in a positive tensor power.",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀U:site_tensor(A, B).",
		Hypotheses: []string{
			"finite(J)",
			"2 ≤ card(J)",
			"site_tensor_on(R, J, U)",
			"∀S:set(B). " +
				"    S ⊆ J ∧ S ≠ ∅ ∧ J ∖ S ≠ ∅ ⇒ " +
				"    ∃s t:B. " +
				"        s ∈ S ∧ t ∈ J ∖ S ∧ site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), U)",
		},
		Conclusion: "∃n:num. " +
			"    0 < n ∧ site_restriction(R, J, site_diagonal(R, J, number_labels(2)), site_power(R, U, n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		U *Expr[SiteTensor[A, B]],
		finiteJ, twoSites, onU, crossing Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		binary := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		extractable, extractableDef := a.LetAs[Set[Set[B]]](
			"X",
			"{S:set(B) | "+
				"    S ⊆ J ∧ "+
				"    S ≠ ∅ ∧ "+
				"    (∃n:num. "+
				"        0 < n ∧ "+
				"        site_restriction(R, J, site_diagonal(R, S, number_labels(2)), site_power(R, U, n)))}")
		inX := a.Have(
			"X holds the nonempty parts of J whose binary diagonal restricts to a positive power of U",
			"∀S:set(B). "+
				"    S ∈ X ⇔ "+
				"    S ⊆ J ∧ "+
				"    S ≠ ∅ ∧ "+
				"    (∃n:num. "+
				"        0 < n ∧ "+
				"        site_restriction(R, J, site_diagonal(R, S, number_labels(2)), site_power(R, U, n)))",
			BySets(extractableDef))
		one := a.Have(
			"one is the successor of zero",
			"1 = suc(0)",
			ByArith())
		firstPower := a.Have(
			"U restricts to its first power, its product with the unit",
			"site_restriction(R, J, U, site_power(R, U, 1))",
			By(
				Normalized,
				R,
				onU,
				one,
				SitePowerClauses.At(ops, U, a.TermAs[Nat]("0")),
				ProductUnitUpToRestriction.At(ops, J, U)))
		nonempty := a.Have(
			"J is not empty",
			"J ≠ ∅",
			ByArith(Normalized, finiteJ, twoSites, cardinality.CardEqZero.At(J)))
		noSingleton := a.Have(
			"J lies in no singleton",
			"¬∃s:B. J ⊆ {s}",
			ByArith(Normalized, finiteJ, twoSites, cardinality.AtMostOneIffInSingleton.At(J)))
		_, inJ := a.ObtainAs[B](
			"choose a site a of J",
			"∃a:B. a ∈ J",
			BySets(nonempty))
		singleCut := a.Have(
			"{a} is a cut of J with sites on both sides",
			"{a} ⊆ J ∧ {a} ≠ ∅ ∧ J ∖ {a} ≠ ∅",
			BySets(inJ, noSingleton))
		_, _, basePair := a.Obtain2As[B, B](
			"the cut {a} has a crossing pair s, t whose binary diagonal restricts to U",
			"∃s t:B. "+
				"    s ∈ {a} ∧ t ∈ J ∖ {a} ∧ site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), U)",
			By(crossing.At(a.TermAs[Set[B]]("{a}")), singleCut))
		pairDiagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, {s, t}, number_labels(2))")
		pairFromPower := a.Have(
			"so that diagonal restricts to the first power of U",
			"site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), site_power(R, U, 1))",
			By(
				basePair,
				firstPower,
				site_tensor.RestrictionTrans.At(
					ops, J, pairDiagonal, U, a.TermAs[SiteTensor[A, B]]("site_power(R, U, 1)"))))
		pairInJ := a.Have(
			"{s, t} is a nonempty part of J",
			"{s, t} ⊆ J ∧ {s, t} ≠ ∅",
			BySets(basePair, inJ))
		onePositive := a.Have(
			"one is positive",
			"0 < 1",
			ByArith())
		pairExtractable := a.Have(
			"so {s, t} lies in X",
			"{s, t} ∈ X",
			By(inX.At(a.TermAs[Set[B]]("{s, t}")), pairInJ, pairFromPower, onePositive))
		familyNonempty := a.Have(
			"so X is not empty",
			"X ≠ ∅",
			BySets(pairExtractable))
		parts := a.Have(
			"every member of X is a part of J",
			"∀S:set(B). S ∈ X ⇒ S ⊆ J",
			a.ForEach(func(S *Expr[Set[B]]) Action {
				return By(inX.At(S))
			}))
		extends := a.Have(
			"a member of X short of J grows by the crossing pair of the cut it makes",
			"∀S:set(B). S ∈ X ∧ S ≠ J ⇒ ∃P:set(B). P ∈ X ∧ S ⊆ P ∧ P ≠ S",
			Derive(func(b *Argument) {
				S := b.FixAs[Set[B]]("S")
				short := b.Assume()
				member := b.Have(
					"S is a nonempty part of J whose binary diagonal restricts to a positive power of U",
					"S ⊆ J ∧ "+
						"S ≠ ∅ ∧ "+
						"(∃n:num. "+
						"    0 < n ∧ site_restriction(R, J, site_diagonal(R, S, number_labels(2)), site_power(R, U, n)))",
					By(inX.At(S), short))
				conditions := b.Conjuncts(
					member,
					"S is a part of J",
					"S is not empty",
					"the binary diagonal on S restricts to a positive power of U")
				rest := b.Have(
					"J ∖ S is not empty",
					"J ∖ S ≠ ∅",
					BySets(short, conditions[0]))
				_, _, pair := b.Obtain2As[B, B](
					"the cut S has a crossing pair p, q whose binary diagonal restricts to U",
					"∃p q:B. p ∈ S ∧ q ∈ J ∖ S ∧ site_restriction(R, J, site_diagonal(R, {p, q}, number_labels(2)), U)",
					By(crossing.At(S), conditions[0], conditions[1], rest))
				n, power := b.UnpackAs[Nat](conditions[2], "n")
				geometry := b.Have(
					"{p, q} ∪ S is a part of J strictly larger than S, and {p, q} meets S in p",
					"{p, q} ⊆ J ∧ {p, q} ∩ S ≠ ∅ ∧ {p, q} ∪ S ⊆ J ∧ {p, q} ∪ S ≠ ∅ ∧ S ⊆ {p, q} ∪ S ∧ {p, q} ∪ S ≠ S",
					BySets(conditions[0], pair))
				pairDiagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {p, q}, number_labels(2))")
				sDiagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(2))")
				joinedDiagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {p, q} ∪ S, number_labels(2))")
				nthPower := b.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
				product := b.TermAs[SiteTensor[A, B]](
					"site_product(R, " +
						"    site_diagonal(R, {p, q}, number_labels(2)), " +
						"    site_diagonal(R, S, number_labels(2)))")
				joined := b.Have(
					"the binary diagonal on {p, q} ∪ S restricts to the product of those on {p, q} and on S",
					"site_restriction(R, "+
						"    J, "+
						"    site_diagonal(R, {p, q} ∪ S, number_labels(2)), "+
						"    site_product(R, "+
						"        site_diagonal(R, {p, q}, number_labels(2)), "+
						"        site_diagonal(R, S, number_labels(2))))",
					By(
						R,
						finiteJ,
						geometry,
						conditions[0],
						site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("2")),
						OverlappingDiagonalsJoin.At(ops, J, b.TermAs[Set[B]]("{p, q}"), S, binary)))
				fromProduct := b.Have(
					"which restricts to U times its n-th power",
					"site_restriction(R, "+
						"    J, "+
						"    site_product(R, "+
						"        site_diagonal(R, {p, q}, number_labels(2)), "+
						"        site_diagonal(R, S, number_labels(2))), "+
						"    site_product(R, U, site_power(R, U, n)))",
					By(
						R,
						pair,
						power,
						ProductPreservesBothRestrictions.At(ops, J, pairDiagonal, U, sDiagonal, nthPower)))
				nextPower := b.Have(
					"so the binary diagonal on {p, q} ∪ S restricts to the next power",
					"site_restriction(R, J, site_diagonal(R, {p, q} ∪ S, number_labels(2)), site_power(R, U, suc(n)))",
					By(
						SitePowerClauses.At(ops, U, n),
						joined,
						fromProduct,
						site_tensor.RestrictionTrans.At(
							ops,
							J,
							joinedDiagonal,
							product,
							b.TermAs[SiteTensor[A, B]]("site_product(R, U, site_power(R, U, n))"))))
				positive := b.Have(
					"its exponent is positive",
					"0 < suc(n)",
					ByArith())
				larger := b.TermAs[Set[B]]("{p, q} ∪ S")
				b.Take(larger)
				b.Show(
					"{p, q} ∪ S lies in X and strictly contains S",
					By(inX.At(larger), geometry, nextPower, positive))
			}))
		whole := a.Have(
			"so J lies in X",
			"J ∈ X",
			By(finiteJ, familyNonempty, parts, extends, ExtensibleFamilyContainsWhole.At(J, extractable)))
		a.Show(
			"read the membership of J in X",
			By(inX.At(J), whole))
	}),
})}

// OverlappingDiagonalsJoin — the diagonal on the union of two overlapping sets S and P of sites
// restricts to the product of the diagonals on S and on P with the same labels: a label w at a site
// is sent to the pair of w where the site lies in S, resp. P, and the default elsewhere, and a word
// of the union diagonal is constant exactly when its parts on S and on P are, both with the label at
// a common site.
var OverlappingDiagonalsJoin = overlappingDiagonalsJoinThm{family.Add(registry.ProofEntry{
	Name: "OverlappingDiagonalsJoin",
	Key:  "prop_750283f89045e283",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S P:set(B). ∀L:set(num → num).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"P ⊆ J",
			"S ∩ P ≠ ∅",
			"finite(L)",
		},
		Conclusion: "site_restriction(R, " +
			"    J, " +
			"    site_diagonal(R, S ∪ P, L), " +
			"    site_product(R, site_diagonal(R, S, L), site_diagonal(R, P, L)))",
		Abbrev: Abbrev{
			{Name: "constant", Text: "λS:set(B). λu:(num → num). λt:B. COND(t ∈ S, u, λk:num. 0)"},
			{Name: "split", Text: "λt:B. λw:(num → num). " +
				"    label_pair(COND(t ∈ S, w, λk:num. 0), COND(t ∈ P, w, λk:num. 0))"},
		},
	}, proveOverlappingDiagonalsJoin),
})}

func proveOverlappingDiagonalsJoin(ctx *Script, headline string) *GoalStackNode {
	// A word that is the default off S ∪ P is constant on S ∪ P exactly when it is constant on S and
	// on P: a site of S ∩ P makes the two labels one.
	constantOnBoth := ctx.Lemma(Statement{
		Binders: "∀S P:set(B). ∀L:set(num → num). ∀y:(B → num → num).",
		Hypotheses: []string{
			"S ∩ P ≠ ∅",
			"∀t:B. t ∉ S ∪ P ⇒ y(t) = λk:num. 0",
		},
		Conclusion: "(∃u:(num → num). u ∈ L ∧ y = «constant»(S ∪ P, u)) ⇔ " +
			"(∃u:(num → num). u ∈ L ∧ normalize_on(S, λk:num. 0, y) = «constant»(S, u)) ∧ " +
			"(∃u:(num → num). u ∈ L ∧ normalize_on(P, λk:num. 0, y) = «constant»(P, u))",
	}, func(
		a *Argument,
		S, P *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		y *Arrow2[B, Nat, Nat],
		overlap, padded Fact,
	) {
		zero := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
		a.Iff()
		a.Forward(
			"the constant word u on S ∪ P is u on S and on P",
			func(b *Argument, constant Fact) {
				u, labelled := b.UnpackAs[Fun[Nat, Nat]](constant, "u")
				word := b.Conjuncts(
					labelled,
					"u is a label of L",
					"y is the constant word u on S ∪ P")
				b.Show(
					"u serves on both sides",
					SplitConj(
						Case(
							"on S",
							Derive(func(c *Argument) {
								c.Take(u)
								c.Show(
									"u is a label, and on S the word reads u",
									SplitConj(
										Case(
											"u is a label of L",
											By(word[0])),
										Case(
											"the part on S is u on S and the default off it",
											word[1].Rw(),
											Simp(Fwd(functions.NormalizeOnDef)),
											Funext(),
											BySets())))
							})),
						Case(
							"on P",
							Derive(func(c *Argument) {
								c.Take(u)
								c.Show(
									"u is a label, and on P the word reads u",
									SplitConj(
										Case(
											"u is a label of L",
											By(word[0])),
										Case(
											"the part on P is u on P and the default off it",
											word[1].Rw(),
											Simp(Fwd(functions.NormalizeOnDef)),
											Funext(),
											BySets())))
							}))))
			})
		a.Backward(
			"constant parts on S and on P share their label at a common site, so y is constant on S ∪ P",
			func(b *Argument, both Fact) {
				sides := b.Conjuncts(
					both,
					"y is constant on S",
					"y is constant on P")
				u, onS := b.UnpackAs[Fun[Nat, Nat]](sides[0], "u")
				_, onP := b.UnpackAs[Fun[Nat, Nat]](sides[1], "v")
				s, common := b.ObtainAs[B](
					"choose a site s of S ∩ P",
					"∃s:B. s ∈ S ∧ s ∈ P",
					BySets(overlap))
				same := b.Have(
					"both labels are y's label at s",
					"u = v",
					By(
						common,
						onS,
						onP,
						functions.NormalizeOnIn.At(S, zero, y, s),
						functions.NormalizeOnIn.At(P, zero, y, s)))
				b.Take(u)
				b.Show(
					"u is a label, and y reads u on S ∪ P and the default elsewhere",
					SplitConj(
						Case(
							"u is a label of L",
							By(onS)),
						Case(
							"y is the constant word u on S ∪ P",
							Funext(),
							Derive(func(c *Argument) {
								t := c.FixAs[B]("t")
								union := set_basic.InUnion.At(S, P, t)
								c.Cases(c.TermAs[Bool]("t ∈ S"))
								c.When(
									"on S, y reads u",
									func(d *Argument, inS Fact) {
										d.Show(
											"read the part on S",
											By(inS, onS, union, functions.NormalizeOnIn.At(S, zero, y, t)))
									})
								c.Otherwise(
									"off S",
									func(d *Argument, offS Fact) {
										d.Cases(d.TermAs[Bool]("t ∈ P"))
										d.When(
											"on P, y reads v, which is u",
											func(e *Argument, inP Fact) {
												e.Show(
													"read the part on P",
													By(inP, onP, same, union, functions.NormalizeOnIn.At(P, zero, y, t)))
											})
										d.Otherwise(
											"off S ∪ P, y reads the default",
											func(e *Argument, offP Fact) {
												e.Show(
													"y is padded with the default",
													By(Normalized, offS, offP, padded.At(t), union))
											})
									})
							}))))
			})
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S, P *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		finiteJ, sInJ, pInJ, overlap, finiteL Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		zero := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
		union := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S ∪ P, L)")
		onS := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, L)")
		onP := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, P, L)")
		diagonalOn := site_tensor.DiagonalOn.Read(R)
		unionInJ := a.Have(
			"S ∪ P is a part of J",
			"S ∪ P ⊆ J",
			BySets(sInJ, pInJ))
		unionOn := a.Have(
			"the diagonal on S ∪ P is a tensor on J",
			"site_tensor_on(R, J, site_diagonal(R, S ∪ P, L))",
			By(finiteJ, finiteL, unionInJ, diagonalOn.At(J, a.TermAs[Set[B]]("S ∪ P"), L)))
		productOn := a.Have(
			"and so is the product of the diagonals on S and on P",
			"site_tensor_on(R, J, site_product(R, site_diagonal(R, S, L), site_diagonal(R, P, L)))",
			By(
				finiteJ,
				finiteL,
				sInJ,
				pInJ,
				diagonalOn.At(J, S, L),
				diagonalOn.At(J, P, L),
				site_tensor.ProductOn.Read(R).At(J, onS, onP)))
		labels := a.Have(
			"splitting a label of the union diagonal along S and P gives a label of the product",
			Statement{
				Binders:    "∀t:B. ∀w:(num → num).",
				Hypotheses: []string{"t ∈ J", "w ∈ site_diagonal(R, S ∪ P, L).labels(t)"},
				Conclusion: "«split»(t, w) ∈ " +
					"site_product(R, site_diagonal(R, S, L), site_diagonal(R, P, L)).labels(t)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("t")
				b.FixAs[Fun[Nat, Nat]]("w")
				b.Assume()
				b.Do(Simp(
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteLabelsDef)))
				b.Cases(b.TermAs[Bool]("t ∈ S"))
				b.When(
					"t lies in S",
					func(c *Argument) {
						c.Cases(c.TermAs[Bool]("t ∈ P"))
						c.When(
							"and in P: w is paired with itself",
							SetTacLegacy())
						c.Otherwise(
							"but not in P: w is paired with the default",
							SetTacLegacy())
					})
				b.Otherwise(
					"t lies outside S",
					func(c *Argument) {
						c.Cases(c.TermAs[Bool]("t ∈ P"))
						c.When(
							"but in P: the default is paired with w",
							SetTacLegacy())
						c.Otherwise(
							"and outside P: the default is paired with itself",
							SetTacLegacy())
					})
			}))
		coefficients := a.Have(
			"splitting the labels of a word of the union diagonal keeps its coefficient",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(J, λs:B. λk:num. 0, site_diagonal(R, S ∪ P, L).labels)",
				},
				Conclusion: "site_diagonal(R, S ∪ P, L).coeff(y) = " +
					"site_product(R, site_diagonal(R, S, L), site_diagonal(R, P, L)).coeff( " +
					"    λs:B. COND(s ∈ J, «split»(s, y(s)), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				word := b.Assume()
				unionLabels := b.Have(
					"the union diagonal's labels are L on S ∪ P and the default elsewhere",
					"∀t:B. site_diagonal(R, S ∪ P, L).labels(t) = COND(t ∈ S ∪ P, L, {λk:num. 0})",
					Derive(func(c *Argument) {
						c.FixAs[B]("t")
						c.Show(
							"unfold the diagonal's labels",
							Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
							Refl())
					}))
				labelled := b.Have(
					"y reads such a label at every site",
					"∀t:B. y(t) ∈ COND(t ∈ S ∪ P, L, {λk:num. 0})",
					b.ForEach(func(t *Expr[B]) Action {
						return By(unionLabels.At(t), word, unionOn, WordLabelAtSite.At(ops, J, union, y, t))
					}))
				padded := b.Have(
					"y is the default off S ∪ P",
					"∀t:B. t ∉ S ∪ P ⇒ y(t) = λk:num. 0",
					Derive(func(c *Argument) {
						t := c.FixAs[B]("t")
						outside := c.Assume()
						c.Show(
							"the default is the only label there",
							BySets(outside, labelled.At(t)))
					}))
				partOnS := b.Have(
					"the part of y on S reads labels of the diagonal on S",
					"∀t:B. normalize_on(S, λk:num. 0, y, t) ∈ site_diagonal(R, S, L).labels(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[B]("t")
						c.Cases(c.TermAs[Bool]("t ∈ S"))
						c.When(
							"on S it reads y's label, one of L",
							func(d *Argument, inS Fact) {
								d.Show(
									"read y at t",
									BySets(inS, labelled.At(t), functions.NormalizeOnIn.At(S, zero, y, t)))
							})
						c.Otherwise(
							"off S it reads the default",
							func(d *Argument, offS Fact) {
								d.Show(
									"the default is the diagonal's label off S",
									BySets(offS, labelled.At(t), functions.NormalizeOnOut.At(S, zero, y, t)))
							})
					}))
				partOnP := b.Have(
					"the part of y on P reads labels of the diagonal on P",
					"∀t:B. normalize_on(P, λk:num. 0, y, t) ∈ site_diagonal(R, P, L).labels(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[B]("t")
						c.Cases(c.TermAs[Bool]("t ∈ P"))
						c.When(
							"on P it reads y's label, one of L",
							func(d *Argument, inP Fact) {
								d.Show(
									"read y at t",
									BySets(inP, labelled.At(t), functions.NormalizeOnIn.At(P, zero, y, t)))
							})
						c.Otherwise(
							"off P it reads the default",
							func(d *Argument, offP Fact) {
								d.Show(
									"the default is the diagonal's label off P",
									BySets(offP, labelled.At(t), functions.NormalizeOnOut.At(P, zero, y, t)))
							})
					}))
				pairedParts := b.Have(
					"the split word pairs the parts of y on S and on P",
					"(λs:B. COND(s ∈ J, «split»(s, y(s)), λk:num. 0)) = "+
						"λs:B. label_pair(normalize_on(S, λk:num. 0, y, s), normalize_on(P, λk:num. 0, y, s))",
					Funext(),
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.Cases(c.TermAs[Bool]("s ∈ J"))
						c.When(
							"on J the two read the same",
							func(d *Argument, inJ Fact) {
								d.Show(
									"unfold the parts at s",
									Simp(Fwd(inJ), Fwd(functions.NormalizeOnDef)),
									Basic())
							})
						c.Otherwise(
							"off J both are the default",
							func(d *Argument, offJ Fact) {
								outside := d.Have(
									"s lies outside S and outside P",
									"s ∉ S ∧ s ∉ P",
									BySets(offJ, sInJ, pInJ))
								d.Show(
									"the default paired with itself is the default",
									By(
										offJ,
										outside,
										functions.NormalizeOnOut.At(S, zero, y, s),
										functions.NormalizeOnOut.At(P, zero, y, s),
										site_tensor.LabelPairZero))
							})
					}))
				factors := b.Have(
					"the coefficient on S ∪ P is the product of the coefficients of the two parts",
					"site_diagonal(R, S ∪ P, L).coeff(y) = "+
						"site_diagonal(R, S, L).coeff(normalize_on(S, λk:num. 0, y)) * "+
						"site_diagonal(R, P, L).coeff(normalize_on(P, λk:num. 0, y))",
					Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
					Derive(func(c *Argument) {
						constant := c.Have(
							"y is constant on S ∪ P exactly when its parts on S and on P are",
							"(∃u:(num → num). u ∈ L ∧ y = «constant»(S ∪ P, u)) ⇔ "+
								"(∃u:(num → num). u ∈ L ∧ normalize_on(S, λk:num. 0, y) = «constant»(S, u)) ∧ "+
								"(∃u:(num → num). u ∈ L ∧ normalize_on(P, λk:num. 0, y) = «constant»(P, u))",
							By(overlap, padded, At(constantOnBoth, S, P, L, y)))
						c.Show(
							"the indicator of a conjunction is the product of the indicators",
							Simp(Fwd(constant)),
							By(
								R,
								IndicatorProduct.At(
									ops,
									c.TermAs[Bool]("∃u:(num → num). u ∈ L ∧ normalize_on(S, λk:num. 0, y) = «constant»(S, u)"),
									c.TermAs[Bool]("∃u:(num → num). u ∈ L ∧ normalize_on(P, λk:num. 0, y) = «constant»(P, u)"))))
					}))
				b.Show(
					"read the product's coefficient at the paired parts",
					By(
						partOnS,
						partOnP,
						pairedParts,
						factors,
						site_tensor.ProductCoeffPairing.At(
							ops,
							onS,
							onP,
							b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(S, λk:num. 0, y)"),
							b.TermAs[Fun2[B, Nat, Nat]]("normalize_on(P, λk:num. 0, y)"))))
			}))
		a.Show(
			"splitting the labels along S and P realizes the restriction",
			By(
				labels,
				coefficients,
				unionOn,
				productOn,
				site_tensor.RestrictionByLabelMap.Read(R).AsFact().At(
					J,
					union,
					a.TermAs[SiteTensor[A, B]]("site_product(R, site_diagonal(R, S, L), site_diagonal(R, P, L))"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λt:B. λw:(num → num). «split»(t, w)"))))
	})
}

// ExtensibleFamilyContainsWhole — a nonempty family of subsets of a finite set J in which every member
// other than J lies strictly inside another member contains J: a member maximal under inclusion has no
// strictly larger member, so it is J.
var ExtensibleFamilyContainsWhole = extensibleFamilyContainsWholeThm{family.Add(registry.ProofEntry{
	Name: "ExtensibleFamilyContainsWhole",
	Key:  "prop_56884e084b2bdb8c",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). ∀X:set(set(A)).",
		Hypotheses: []string{
			"finite(J)",
			"X ≠ ∅",
			"∀S:set(A). S ∈ X ⇒ S ⊆ J",
			"∀S:set(A). S ∈ X ∧ S ≠ J ⇒ ∃P:set(A). P ∈ X ∧ S ⊆ P ∧ P ≠ S",
		},
		Conclusion: "J ∈ X",
	}, func(
		a *Argument,
		J *Expr[Set[A]],
		X *Expr[Set[Set[A]]],
		finiteJ, nonempty, parts, extensible Fact,
	) {
		powerset := a.TermAs[Set[Set[A]]]("{S:set(A) | S ⊆ J}")
		withinPowerset := a.Have(
			"X is a family of subsets of J",
			"X ⊆ {S:set(A) | S ⊆ J}",
			BySets(parts))
		finiteX := a.Have(
			"so X is finite",
			"finite(X)",
			By(
				finiteJ,
				withinPowerset,
				finite_set.FinitePowerset.At(J),
				finite_set.FiniteSubset.At(X, powerset)))
		inclusion := a.Have(
			"inclusion preorders the subsets",
			"preorder(λS P:set(A). S ⊆ P)",
			By(order.SubsetPreorder))
		M, maximal := a.ObtainAs[Set[A]](
			"X has a member M maximal under inclusion",
			"∃M:set(A). maximal(λS P:set(A). S ⊆ P, X, M)",
			By(finiteX, nonempty, order.FiniteMaximal.Read(inclusion).At(X)))
		maximality := a.Conjuncts(
			a.Unfolded(maximal, order.MaximalDef),
			"M lies in X",
			"every member of X containing M is contained in it")
		full := a.Have(
			"M is J",
			"M = J",
			Derive(func(b *Argument) {
				short := b.SupposeNot()
				P, above := b.ObtainAs[Set[A]](
					"a member short of J lies strictly inside some member P of X",
					"∃P:set(A). P ∈ X ∧ M ⊆ P ∧ P ≠ M",
					By(extensible.At(M), short, maximality[0]))
				b.Show(
					"by maximality P lies inside M, so P is M",
					By(above, maximality[1], set_order.SubsetAntisym.At(M, P)))
			}))
		a.Show(
			"so J lies in X",
			By(Normalized, full, maximality[0]))
	}),
})}
