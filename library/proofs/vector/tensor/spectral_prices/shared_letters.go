// shared_letters.go — the price of letters shared among sites: n variables,
// the variable i taking a letter of X(i) and showing it at the sites Z(i);
// the indicator of the words an assignment of the letters writes is priced
// at the sum over the variables of the diagonal price of Z(i) with |X(i)|
// letters.

package spectral_prices

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PriceSharedLetters — n variables, the variable i taking a letter of the
// finite nonempty set X(i) and showing it at the sites Z(i) ⊆ J: a word map W
// on the assignments that is zero off J and tells two assignments apart at a
// site exactly by the letters shown there has an indicator priced at the sum
// over the variables of the diagonal price of Z(i) with |X(i)| letters. By
// induction on n: with no variable the indicator is one word, relabelled to
// the unit. With one more variable, W is relabelled to the paired word, which
// shows at a site the letters of the first n variables packed into one label
// beside the letter of the new variable; its indicator is the product of the
// packed indicator of the first n variables with the diagonal of the new
// letter, prices add on products, and the induction hypothesis prices the
// packed indicator.
var PriceSharedLetters = priceSharedLettersThm{family.Add(registry.ProofEntry{
	Name: "PriceSharedLetters",
	Key:  "prop_bf09d4cb2da185e0",
	Build: family.Sections(Statement{
		Binders: "∀R:integral_domain_on(A). " +
			"∀M:set(B). " +
			"∀H:(site_tensor(A, B) → real). " +
			"∀J:set(B). " +
			"∀X:(num → set(num)). " +
			"∀Z:(num → set(B)). " +
			"∀n:num. " +
			"∀W:((num → num) → B → num → num).",
		Hypotheses: []string{
			"spectral_prices(R, M, H)",
			"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
			"finite(J)",
			"J ⊆ M",
			"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅ ∧ Z(i) ⊆ J",
			"∀x:(num → num). ∀s:B. x ∈ «assignments»(n) ∧ s ∉ J ⇒ W(x, s) = (λk:num. 0)",
			"∀x y:(num → num). ∀s:B. " +
				"    x ∈ «assignments»(n) ∧ y ∈ «assignments»(n) ⇒ " +
				"    (W(x, s) = W(y, s) ⇔ (∀i:num. i < n ∧ s ∈ Z(i) ⇒ x(i) = y(i)))",
		},
		Conclusion: "H(site_indicator(R, «assignments»(n), W)) = " +
			"Σ_{i<n} price_diversity(R, H, Z(i)) * log(&card(X(i))) / log(&2)",
		Abbrev: Abbrev{
			{Name: "assignments", Text: "λm:num. indexed_functions({i:num | i < m}, λi:num. 0, X)"},
			{Name: "packed", Text: "λm:num. λx:(num → num). λs:B. " +
				"    label_pack(λi:num. COND(i < m ∧ s ∈ Z(i), number_label(x(i)), λk:num. 0))"},
			{Name: "paired", Text: "λm:num. λx:(num → num). λs:B. " +
				"    label_pair(«packed»(m, x, s), COND(s ∈ Z(m), number_label(x(m)), λk:num. 0))"},
			{Name: "labels", Text: "λS:set(num). {number_label(a) | a | a ∈ S}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An assignment of n + 1 variables is a letter of X(n) set at n over an
		// assignment of the first n.
		extension := ctx.Lemma(
			"∀X:num → set(num). ∀n:num. "+
				"    «assignments»(suc(n)) = "+
				"    {λi:num. COND(i = n, v, g(i)) | v, g | v ∈ X(n) ∧ g ∈ «assignments»(n)}",
			func(a *Argument, X *Arrow[Nat, Set[Nat]], n *Expr[Nat]) {
				rangeSuc := a.Have(
					"the numbers below suc(n) are n and those below n",
					"{i:num | i < suc(n)} = insert(n, {i:num | i < n})",
					BySets(nat_order.LessThanSucClause))
				a.Show(
					"a letter at each place below suc(n) is one at n beside one at each place below n",
					rangeSuc.Rw(),
					By(indexed_functions.IndexedFunctionsInsert.At(
						a.TermAs[Set[Nat]]("{i:num | i < n}"), n, a.TermAs[Fun[Nat, Nat]]("λi:num. 0"), X)))
			})
		// The assignments of the variables below m are finitely many and at least
		// one when their alphabets are.
		sizes := ctx.Lemma(Statement{
			Binders:    "∀X:num → set(num). ∀m:num.",
			Hypotheses: []string{"∀i:num. i < m ⇒ finite(X(i)) ∧ X(i) ≠ ∅"},
			Conclusion: "finite(«assignments»(m)) ∧ «assignments»(m) ≠ ∅",
		}, func(a *Argument, X *Arrow[Nat, Set[Nat]], m *Expr[Nat], factors Fact) {
			below := a.TermAs[Set[Nat]]("{i:num | i < m}")
			zeroWord := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
			a.Show(
				"a choice of a letter at each place below m",
				SplitConj(
					Case(
						"finitely many: finitely many places with finitely many letters each",
						ByIndex(factors, num_segment.FiniteBelowStrict.At(m))),
					Case(
						"at least one: every factor offers a letter",
						BySets(
							factors,
							indexed_functions.IndexedChoice.At(
								below,
								zeroWord,
								X,
								a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. ⊤"))))))
		})
		// The labels of a finite nonempty alphabet are finitely many, at least one
		// and as many as its letters.
		labels := ctx.Lemma(Statement{
			Binders:    "∀S:set(num).",
			Hypotheses: []string{"finite(S)", "S ≠ ∅"},
			Conclusion: "finite(«labels»(S)) ∧ «labels»(S) ≠ ∅ ∧ card(«labels»(S)) = card(S)",
		}, func(a *Argument, S *Expr[Set[Nat]], finiteS, inhabited Fact) {
			distinct := a.Have(
				"distinct letters have distinct labels",
				"injective_on(S, number_label)",
				By(functions.InjectiveOnDef, site_tensor.NumberLabelDef))
			a.Show(
				"the labels are the image of the alphabet under a one-to-one map",
				SplitConj(
					Case(
						"finitely many and at least one, as the letters are",
						By(finiteS, inhabited, set_image.SimpleImage, finite_set.FiniteImageNonempty)),
					Case(
						"as many as the letters",
						By(
							finiteS,
							distinct,
							set_image.SimpleImage,
							cardinality.CardImageInj.At(a.TermAs[Fun[Nat, Fun[Nat, Nat]]]("number_label"), S)))))
		})
		// The packed word of the variables below n: at a site, two assignments get
		// one label exactly when they agree on the letters shown there.
		packedLetters := ctx.Lemma(
			"∀Z:num → set(B). ∀n:num. ∀x y:num → num. ∀s:B. "+
				"    «packed»(n, x, s) = «packed»(n, y, s) ⇔ (∀i:num. i < n ∧ s ∈ Z(i) ⇒ x(i) = y(i))",
			func(a *Argument, Z *Arrow[Nat, Set[B]], n *Expr[Nat], x, y *Arrow[Nat, Nat], s *Expr[B]) {
				a.Show(
					"packs of letters agree exactly where the letters do",
					By(index_placement.PackedLetters.At(a.TermAs[Set[Nat]]("λi:num. i < n ∧ s ∈ Z(i)"), x, y)))
			})
		// The paired word adds the letter of the variable n: it tells assignments
		// apart by the letters of all n + 1 variables.
		pairedLetters := ctx.Lemma(
			"∀Z:num → set(B). ∀n:num. ∀x y:num → num. ∀s:B. "+
				"    «paired»(n, x, s) = «paired»(n, y, s) ⇔ (∀i:num. i < suc(n) ∧ s ∈ Z(i) ⇒ x(i) = y(i))",
			func(a *Argument, Z *Arrow[Nat, Set[B]], n *Expr[Nat], x, y *Arrow[Nat, Nat], s *Expr[B]) {
				letter := a.Have(
					"the new letters agree exactly when x and y agree at n or s is off Z(n)",
					"COND(s ∈ Z(n), number_label(x(n)), λk:num. 0) = COND(s ∈ Z(n), number_label(y(n)), λk:num. 0) ⇔ "+
						"(s ∈ Z(n) ⇒ x(n) = y(n))",
					By(site_tensor.NumberLabelDef))
				a.Show(
					"pairs agree exactly when both halves do",
					Simp(Fwd(site_tensor.LabelPairInjective)),
					By(letter, At(packedLetters, Z, n, x, y, s), nat_order.LessThanSucClause))
			})
		// The paired words of n + 1 variables are the packed words of the first n,
		// each paired with the label of a letter of X(n): their indicator is the
		// product of the packed indicator with the diagonal of those labels on Z(n).
		product := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀X:num → set(num). ∀Z:num → set(B). ∀n:num.",
			Hypotheses: []string{"X(n) ≠ ∅"},
			Conclusion: "site_product(R, " +
				"    site_indicator(R, «assignments»(n), «packed»(n)), " +
				"    site_diagonal(R, Z(n), «labels»(X(n)))) = " +
				"site_indicator(R, «assignments»(suc(n)), «paired»(n))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			X *Arrow[Nat, Set[Nat]],
			Z *Arrow[Nat, Set[B]],
			n *Expr[Nat],
			inhabited Fact,
		) {
			ignores := a.Have(
				"the packed word does not read the letter set at n",
				"∀v:num. ∀g:num → num. ∀s:B. «packed»(n, λi:num. COND(i = n, v, g(i)), s) = «packed»(n, g, s)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("v")
					g := b.FixAs[Fun[Nat, Nat]]("g")
					s := b.FixAs[B]("s")
					b.Show(
						"below n the extended assignment is g",
						By(
							At(packedLetters, Z, n, b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = n, v, g(i))"), g, s),
							nat_order.LessThanIrrefl))
				}))
			pairUp := a.Have(
				"an assignment of the first n with a letter of X(n) extends to one of n + 1 variables",
				Statement{
					Binders:    "∀g l:num → num.",
					Hypotheses: []string{"g ∈ «assignments»(n)", "l ∈ «labels»(X(n))"},
					Conclusion: "∃x:num → num. " +
						"    x ∈ «assignments»(suc(n)) ∧ " +
						"    «paired»(n, x) = (λs:B. label_pair(«packed»(n, g, s), COND(s ∈ Z(n), l, λk:num. 0)))",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Fun[Nat, Nat]]("g")
					b.FixAs[Fun[Nat, Nat]]("l")
					parts := b.Conjuncts(
						b.Assume(),
						"g is an assignment of the first n",
						"l is the label of a letter")
					letterA, letter := b.UnpackAs[Nat](parts[1], "a")
					b.Take(b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i = n, a, g(i))"))
					b.Show(
						"set the letter a at n over g",
						SplitConj(
							Case(
								"it is an assignment of n + 1 variables",
								Simp(Fwd(extension)),
								By(parts[0], letter)),
							Case(
								"its pair reads the packed letters of g and the letter of a",
								By(letter, ignores.At(letterA, g)))))
				}))
			split := a.Have(
				"an assignment of n + 1 variables splits into one of the first n and the label of its last letter",
				Statement{
					Binders:    "∀x:num → num.",
					Hypotheses: []string{"x ∈ «assignments»(suc(n))"},
					Conclusion: "∃g l:num → num. " +
						"    g ∈ «assignments»(n) ∧ " +
						"    l ∈ «labels»(X(n)) ∧ " +
						"    «paired»(n, x) = (λs:B. label_pair(«packed»(n, g, s), COND(s ∈ Z(n), l, λk:num. 0)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					member := b.Assume()
					v, g, parts := b.Obtain2As[Nat, Fun[Nat, Nat]](
						"the last letter v and the assignment g of the first n",
						"∃v:num. ∃g:num → num. v ∈ X(n) ∧ g ∈ «assignments»(n) ∧ x = (λi:num. COND(i = n, v, g(i)))",
						BySets(member, At(extension, X, n)))
					pieces := b.Conjuncts(
						parts,
						"v is a letter of X(n)",
						"g is an assignment of the first n",
						"x sets v at n over g")
					b.Take(g)
					b.Take(b.TermAs[Fun[Nat, Nat]]("number_label(v)"))
					b.Show(
						"g with the label of v",
						SplitConj(
							Case(
								"g is an assignment and the label of v a label of a letter",
								BySets(pieces[0], pieces[1])),
							Case(
								"the pair of x reads the packed letters of g and the letter v",
								pieces[2].Rw(),
								By(ignores.At(v, g)))))
				}))
			labelled := a.Have(
				"the nonempty alphabet has a label",
				"«labels»(X(n)) ≠ ∅",
				BySets(inhabited))
			a.Show(
				"the paired words are the packed words paired with the labels, so their indicator is the product",
				By(
					labelled,
					pairUp,
					split,
					site_tensor.IndicatorDiagonalProduct.Read(R).At(
						Z.Apply(n),
						a.TermAs[Set[Fun[Nat, Nat]]]("«labels»(X(n))"),
						a.TermAs[Set[Fun[Nat, Nat]]]("«assignments»(n)"),
						a.TermAs[Set[Fun[Nat, Nat]]]("«assignments»(suc(n))"),
						a.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«packed»(n)"),
						a.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«paired»(n)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R integral_domain.IntegralDomainFact[on.R],
			M *Expr[Set[B]],
			H *Arrow[SiteTensor[A, B], Real],
			J *Expr[Set[B]],
			X *Arrow[Nat, Set[Nat]],
			Z *Arrow[Nat, Set[B]],
			prices, twoSites, finiteSites, inside Fact,
		) {
			commRing := integral_domain.Ring.Read(R)
			oneNotZero := integral_domain.OneNotZero.Read(R)
			zeroWord := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
			a.Induct("n")
			a.Base(
				"with no variable the indicator is one word, relabelled to the unit, of price zero",
				func(b *Argument) {
					W := b.FixAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("W")
					given := b.Conjuncts(
						b.Assume(),
						"no variable has a factor",
						"W is zero off J",
						"W tells assignments apart by their letters")
					emptyRange := b.Have(
						"no number is below 0",
						"{i:num | i < 0} = ∅",
						BySets(nat_order.LessThanZeroClause))
					one := b.Have(
						"so the only assignment is λi. 0",
						"«assignments»(0) = {λi:num. 0}",
						emptyRange.Rw(),
						BySets(indexed_functions.IndexedFunctionsDef.At(b.TermAs[Set[Nat]]("∅"), zeroWord, X)))
					constant := b.Have(
						"W writes one word",
						"∀x y:num → num. ∀s:B. x ∈ «assignments»(0) ∧ y ∈ «assignments»(0) ⇒ W(x, s) = W(y, s)",
						By(given[2], nat_order.LessThanZeroClause))
					single := b.Have(
						"one assignment: finitely many and at least one",
						"finite(«assignments»(0)) ∧ «assignments»(0) ≠ ∅",
						one.Rw(),
						BySets(finite_set.FiniteSing))
					assignments := b.TermAs[Set[Fun[Nat, Nat]]]("«assignments»(0)")
					silent := b.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("λx:num → num. λs:B. λk:num. 0")
					relabel := b.Have(
						"the one word restricts to the zero word and back",
						"site_restriction(R, "+
							"    J, "+
							"    site_indicator(R, «assignments»(0), W), "+
							"    site_indicator(R, «assignments»(0), λx:num → num. λs:B. λk:num. 0)) ∧ "+
							"site_restriction(R, "+
							"    J, "+
							"    site_indicator(R, «assignments»(0), λx:num → num. λs:B. λk:num. 0), "+
							"    site_indicator(R, «assignments»(0), W))",
						By(
							finiteSites,
							single,
							given[1],
							constant,
							site_tensor.IndicatorRelabel.Read(commRing).At(J, assignments, W, silent)))
					unit := b.Have(
						"the indicator of the zero word is the unit",
						"site_indicator(R, «assignments»(0), λx:num → num. λs:B. λk:num. 0) = site_unit(R)",
						one.Rw(),
						Simp(
							Fwd(site_tensor.SiteIndicatorDef),
							Fwd(site_tensor.SiteUnitDef),
							Fwd(site_tensor.SiteTensorData.Inj)),
						SetTac())
					nonzero := b.Have(
						"both indicators are nonzero",
						"site_nonzero(R, site_indicator(R, «assignments»(0), W)) ∧ "+
							"site_nonzero(R, site_indicator(R, «assignments»(0), λx:num → num. λs:B. λk:num. 0))",
						By(oneNotZero, single, site_tensor.IndicatorNonzero))
					b.Show(
						"tensors that restrict to each other have one price, the unit's is zero, and so is the empty sum",
						By(
							prices,
							inside,
							twoSites,
							relabel,
							nonzero,
							unit,
							PriceMutualRestriction.Read(commRing).At(
								M,
								H,
								J,
								b.TermAs[SiteTensor[A, B]]("site_indicator(R, «assignments»(0), W)"),
								b.TermAs[SiteTensor[A, B]]("site_indicator(R, «assignments»(0), λx:num → num. λs:B. λk:num. 0)")),
							PriceUnit.Read(commRing).At(M, H),
							real_sum.BelowClauses))
				})
			a.Step(
				"one more variable: relabel W to the paired word, split off the new diagonal and add the prices",
				func(b *Argument, ih Fact) {
					n := b.TermAs[Nat]("n")
					W := b.FixAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("W")
					given := b.Conjuncts(
						b.Assume(),
						"every variable below suc(n) has a finite nonempty alphabet and sites in J",
						"W is zero off J",
						"W tells assignments apart by their letters")
					packed := b.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«packed»(n)")
					paired := b.TermAs[Fun3[Fun[Nat, Nat], B, Nat, Nat]]("«paired»(n)")
					newLabels := b.TermAs[Set[Fun[Nat, Nat]]]("«labels»(X(n))")
					belowN := b.Have(
						"the first n variables keep their alphabets and sites",
						"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅ ∧ Z(i) ⊆ J",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"below n is below suc(n)",
								By(Normalized, below, given[0].At(i), nat_order.LessThanSucClause))
						}))
					newLetter := b.Have(
						"the new variable has a finite nonempty alphabet and shows its letter inside J",
						"finite(X(n)) ∧ X(n) ≠ ∅ ∧ Z(n) ⊆ J",
						By(Normalized, given[0].At(n), nat_order.LessThanSucClause))
					vanish := b.Have(
						"off J no variable shows a letter, so the packed and the paired word are the zero label",
						"∀x:num → num. ∀s:B. s ∉ J ⇒ «packed»(n, x, s) = (λk:num. 0) ∧ «paired»(n, x, s) = (λk:num. 0)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("x")
							c.FixAs[B]("s")
							off := c.Assume()
							nowhere := c.Have(
								"s lies in none of the sets Z(i)",
								"∀i:num. i < suc(n) ⇒ s ∉ Z(i)",
								BySets(given[0], off))
							c.Show(
								"packs and pairs of zero labels are the zero label",
								By(nowhere, nat_order.LessThanSucClause, index_placement.LabelPackZero, site_tensor.LabelPairZero))
						}))
					same := b.Have(
						"relabelling W to the paired words keeps the price",
						"H(site_indicator(R, «assignments»(suc(n)), W)) = "+
							"H(site_indicator(R, «assignments»(suc(n)), «paired»(n)))",
						Derive(func(c *Argument) {
							newWords := c.TermAs[Set[Fun[Nat, Nat]]]("«assignments»(suc(n))")
							finitelyMany := c.Have(
								"the assignments of n + 1 variables are finitely many and at least one",
								"finite(«assignments»(suc(n))) ∧ «assignments»(suc(n)) ≠ ∅",
								By(given[0], At(sizes, X, c.TermAs[Nat]("suc(n)"))))
							alike := c.Have(
								"W and the paired word tell the same assignments apart",
								Statement{
									Binders:    "∀x y:num → num. ∀s:B.",
									Hypotheses: []string{"x ∈ «assignments»(suc(n)) ∧ y ∈ «assignments»(suc(n))"},
									Conclusion: "W(x, s) = W(y, s) ⇔ «paired»(n, x, s) = «paired»(n, y, s)",
								},
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Nat]]("x")
									y := d.FixAs[Fun[Nat, Nat]]("y")
									s := d.FixAs[B]("s")
									members := d.Assume()
									d.Show(
										"both by the letters of the n + 1 variables shown at s",
										By(members, given[2].At(x, y, s), At(pairedLetters, Z, n, x, y, s)))
								}))
							relabel := c.Have(
								"so the two indicators restrict to each other",
								"site_restriction(R, "+
									"    J, "+
									"    site_indicator(R, «assignments»(suc(n)), W), "+
									"    site_indicator(R, «assignments»(suc(n)), «paired»(n))) ∧ "+
									"site_restriction(R, "+
									"    J, "+
									"    site_indicator(R, «assignments»(suc(n)), «paired»(n)), "+
									"    site_indicator(R, «assignments»(suc(n)), W))",
								By(
									finiteSites,
									finitelyMany,
									vanish,
									given[1],
									alike,
									site_tensor.IndicatorRelabel.Read(commRing).At(J, newWords, W, paired)))
							nonzero := c.Have(
								"and neither is zero",
								"site_nonzero(R, site_indicator(R, «assignments»(suc(n)), W)) ∧ "+
									"site_nonzero(R, site_indicator(R, «assignments»(suc(n)), «paired»(n)))",
								By(oneNotZero, finitelyMany, site_tensor.IndicatorNonzero))
							c.Show(
								"nonzero tensors that restrict to each other have one price",
								By(
									prices,
									inside,
									twoSites,
									relabel,
									nonzero,
									PriceMutualRestriction.Read(commRing).At(
										M,
										H,
										J,
										c.TermAs[SiteTensor[A, B]]("site_indicator(R, «assignments»(suc(n)), W)"),
										c.TermAs[SiteTensor[A, B]]("site_indicator(R, «assignments»(suc(n)), «paired»(n))"))))
						}))
					adds := b.Have(
						"the paired indicator is the packed one times the diagonal of the new letter, and prices add",
						"H(site_indicator(R, «assignments»(suc(n)), «paired»(n))) = "+
							"H(site_indicator(R, «assignments»(n), «packed»(n))) + H(site_diagonal(R, Z(n), «labels»(X(n))))",
						Derive(func(c *Argument) {
							oldWords := c.TermAs[Set[Fun[Nat, Nat]]]("«assignments»(n)")
							finitelyMany := c.Have(
								"the assignments of the first n variables are finitely many and at least one",
								"finite(«assignments»(n)) ∧ «assignments»(n) ≠ ∅",
								By(belowN, At(sizes, X, n)))
							packedFactor := c.Have(
								"the packed indicator is a nonzero tensor on J",
								"site_tensor_on(R, J, site_indicator(R, «assignments»(n), «packed»(n))) ∧ "+
									"site_nonzero(R, site_indicator(R, «assignments»(n), «packed»(n)))",
								By(
									finiteSites,
									finitelyMany,
									vanish,
									site_tensor.IndicatorOn.Read(commRing).At(J, oldWords, packed),
									oneNotZero,
									site_tensor.IndicatorNonzero))
							diagonalFactor := c.Have(
								"and so is the diagonal of the new letter",
								"site_tensor_on(R, J, site_diagonal(R, Z(n), «labels»(X(n)))) ∧ "+
									"site_nonzero(R, site_diagonal(R, Z(n), «labels»(X(n))))",
								By(
									finiteSites,
									newLetter,
									At(labels, X.Apply(n)),
									site_tensor.DiagonalOn.Read(commRing),
									oneNotZero,
									site_tensor.DiagonalNonzero))
							c.Show(
								"the paired indicator is their product, and prices add on a product of nonzero tensors on J",
								By(
									newLetter,
									Read(product, commRing).At(X, Z, n),
									prices,
									inside,
									twoSites,
									packedFactor,
									diagonalFactor,
									PriceProduct.Read(R).At(
										M,
										H,
										J,
										c.TermAs[SiteTensor[A, B]]("site_indicator(R, «assignments»(n), «packed»(n))"),
										c.TermAs[SiteTensor[A, B]]("site_diagonal(R, Z(n), «labels»(X(n)))"))))
						}))
					old := b.Have(
						"the packed word is a word map of the first n variables, priced by the induction hypothesis",
						"H(site_indicator(R, «assignments»(n), «packed»(n))) = "+
							"Σ_{i<n} price_diversity(R, H, Z(i)) * log(&card(X(i))) / log(&2)",
						By(belowN, vanish, At(packedLetters, Z, n), ih.At(packed)))
					diagonalPrice := b.Have(
						"the new diagonal is priced by the diversity of its sites and the size of the alphabet",
						"H(site_diagonal(R, Z(n), «labels»(X(n)))) = "+
							"price_diversity(R, H, Z(n)) * log(&card(X(n))) / log(&2)",
						Derive(func(c *Argument) {
							placed := c.Have(
								"the sites of the new variable are finitely many points of M",
								"finite(Z(n)) ∧ Z(n) ⊆ M",
								By(finiteSites, newLetter, inside, finite_set.FiniteSubset, set_order.SubsetTrans))
							c.Show(
								"a diagonal on those sites with as many labels as the alphabet has letters",
								By(
									prices,
									placed,
									twoSites,
									newLetter,
									At(labels, X.Apply(n)),
									PriceDiagonal.Read(commRing).At(M, H, Z.Apply(n), newLabels)))
						}))
					b.Show(
						"so the price is the sum over the first n variables and the new one",
						By(same, adds, old, diagonalPrice, real_sum.BelowClauses))
				})
		})
	}),
})}
