// indicator.go — the laws of the indicator of a family of words,
// site_indicator(R, E, W): the tensor whose labels at a site are the letters
// the words of the family carry there, with coefficient one at each word and
// zero elsewhere. It is a tensor on any finite set of sites outside which
// every word carries the empty label, and a nonzero one when the family is not
// empty. Two indicators over one family whose words agree at a site exactly
// when they do restrict to each other, and the product of an indicator with a
// diagonal is the indicator of the words that pair each old word with a
// letter of the diagonal on its sites.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// IndicatorOn — the indicator of a finite nonempty family of words is a
// tensor on a finite set J of sites outside which every word carries the zero
// label: its labels at a site are the finitely many letters the words carry
// there, its coefficients are one and zero, and each word is a choice of its
// labels.
var IndicatorOn = indicatorOnThm{family.Add(registry.ProofEntry{
	Name:       "IndicatorOn",
	Key:        "prop_17b5fe71c43771ed",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀E:set(D). ∀W:(D → B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"finite(E)",
			"E ≠ ∅",
			"∀x:D. ∀s:B. x ∈ E ∧ s ∉ J ⇒ W(x, s) = λk:num. 0",
		},
		Conclusion: "site_tensor_on(R, J, site_indicator(R, E, W))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		E *Expr[Set[D]],
		W *Expr[Fun3[D, B, Nat, Nat]],
		finiteSites, finiteFamily, nonempty, outside Fact,
	) {
		finiteLabels := a.Have(
			"the labels at a site are the image of the finite family",
			"∀s:B. finite({W(x, s) | x | x ∈ E})",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.Show(
					"an image of a finite set is finite",
					By(finiteFamily, set_image.SimpleImage, finite_set.FiniteImage))
			}))
		zeroOutside := a.Have(
			"off J every word carries the empty label",
			"∀s:B. s ∉ J ⇒ {W(x, s) | x | x ∈ E} = {λk:num. 0}",
			BySets(nonempty, outside))
		choices := a.Have(
			"each word is a choice of the labels",
			"∀x:D. x ∈ E ⇒ W(x) ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. {W(y, s) | y | y ∈ E})",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(outside))
		a.Show(
			"finitely many labels, the empty label off J, coefficients one and zero, zero off the choices",
			Simp(Fwd(SiteIndicatorDef), Fwd(SiteTensorOnDef), Fwd(SiteLabelsDef), Fwd(SiteCoeffDef)),
			By(
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R),
				finiteLabels,
				zeroOutside,
				choices,
				finiteSites))
	}),
})}

// IndicatorNonzero — the indicator of a nonempty family of words is nonzero
// where one is not zero: it is one at the word of any member.
var IndicatorNonzero = indicatorNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "IndicatorNonzero",
	Key:        "prop_2c76f7c3bf1c8990",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀E:set(D). ∀W:(D → B → num → num).",
		Hypotheses: []string{
			"R.one ≠ R.zero",
			"E ≠ ∅",
		},
		Conclusion: "site_nonzero(R, site_indicator(R, E, W))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		E *Expr[Set[D]],
		W *Expr[Fun3[D, B, Nat, Nat]],
		oneNotZero, nonempty Fact,
	) {
		_, member := a.ObtainAs[D](
			"a member x of the family",
			"∃x:D. x ∈ E",
			BySets(nonempty))
		a.Show(
			"the coefficient at the word of x is one",
			By(member, oneNotZero, SiteNonzeroDef, SiteCoeffDef))
	}),
})}

// IndicatorRelabel — two indicators over one finite nonempty family, on a
// finite set J of sites outside which both carry the empty label, restrict to
// each other when two words of the first agree at a site exactly when the
// matching words of the second do. At each site the map φ sends the letter a
// member carries under W to the letter it carries under V, the same for any
// member carrying that letter, and ψ goes back: a choice of the first labels
// is a word of the family exactly when φ makes it one of the second.
var IndicatorRelabel = indicatorRelabelThm{family.Add(registry.ProofEntry{
	Name: "IndicatorRelabel",
	Key:  "prop_369f2fb0144e981e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀E:set(D). ∀W V:(D → B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"finite(E)",
			"E ≠ ∅",
			"∀x:D. ∀s:B. x ∈ E ∧ s ∉ J ⇒ W(x, s) = (λk:num. 0) ∧ V(x, s) = (λk:num. 0)",
			"∀x y:D. ∀s:B. x ∈ E ∧ y ∈ E ⇒ (W(x, s) = W(y, s) ⇔ V(x, s) = V(y, s))",
		},
		Conclusion: "site_restriction(R, J, site_indicator(R, E, W), site_indicator(R, E, V)) ∧ " +
			"site_restriction(R, J, site_indicator(R, E, V), site_indicator(R, E, W))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		E *Expr[Set[D]],
		W, V *Expr[Fun3[D, B, Nat, Nat]],
		finiteSites, finiteFamily, nonempty, outside, samePattern Fact,
	) {
		onJ := a.Have(
			"both indicators are tensors on J",
			"site_tensor_on(R, J, site_indicator(R, E, W)) ∧ site_tensor_on(R, J, site_indicator(R, E, V))",
			By(R, finiteSites, finiteFamily, nonempty, outside, IndicatorOn))
		φ, φDef := a.LetAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]](
			"φ",
			"λs:B. λw:num → num. V(εx:D. x ∈ E ∧ W(x, s) = w, s)")
		ψ, ψDef := a.LetAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]](
			"ψ",
			"λs:B. λw:num → num. W(εx:D. x ∈ E ∧ V(x, s) = w, s)")
		forward := a.Have(
			"a letter of W at s is carried by a member, and φ sends it to that member's letter under V",
			"∀s:B. ∀w:num → num. w ∈ {W(x, s) | x | x ∈ E} ⇒ ∃x:D. x ∈ E ∧ W(x, s) = w ∧ φ(s, w) = V(x, s)",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				letter := b.Assume()
				b.Show(
					"the chosen member carries the letter",
					By(HilbertDenoted, φDef, letter))
			}))
		backward := a.Have(
			"a letter of V at s is carried by a member, and ψ sends it to that member's letter under W",
			"∀s:B. ∀w:num → num. w ∈ {V(x, s) | x | x ∈ E} ⇒ ∃x:D. x ∈ E ∧ V(x, s) = w ∧ ψ(s, w) = W(x, s)",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				letter := b.Assume()
				b.Show(
					"the chosen member carries the letter",
					By(HilbertDenoted, ψDef, letter))
			}))
		onWords := a.Have(
			"φ sends each member's letter under W to its letter under V, and ψ back, the members agreeing",
			"∀x:D. ∀s:B. x ∈ E ⇒ φ(s, W(x, s)) = V(x, s) ∧ ψ(s, V(x, s)) = W(x, s)",
			Derive(func(b *Argument) {
				b.FixAs[D]("x")
				s := b.FixAs[B]("s")
				member := b.Assume()
				b.Show(
					"the member φ and ψ choose agrees with x at s under both maps",
					By(
						member,
						samePattern,
						forward.At(s, b.TermAs[Fun[Nat, Nat]]("W(x, s)")),
						backward.At(s, b.TermAs[Fun[Nat, Nat]]("V(x, s)"))))
			}))
		words := a.Have(
			"a choice of the labels of W is a word of the family exactly when φ makes it one under V",
			Statement{
				Binders:    "∀y:B → num → num.",
				Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. {W(x, s) | x | x ∈ E})"},
				Conclusion: "(∃x:D. x ∈ E ∧ y = W(x)) ⇔ " +
					"(∃x:D. x ∈ E ∧ (λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0)) = V(x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				choice := b.Assume()
				b.Iff()
				b.Forward(
					"the word of x is carried to the word of x",
					func(c *Argument, isWord Fact) {
						x, word := c.UnpackAs[D](isWord, "x")
						c.Take(x)
						c.Show(
							"φ takes the letters of x under W to those under V, and off J both are zero",
							By(word, onWords.At(x), outside.At(x)))
					})
				b.Backward(
					"a choice φ carries to the word of x is the word of x",
					func(c *Argument, carried Fact) {
						x, image := c.UnpackAs[D](carried, "x")
						parts := c.Conjuncts(
							image,
							"x is a member",
							"φ carries y to the word of x under V")
						c.Take(x)
						pointwise := c.Have(
							"y agrees with the word of x at every site",
							"∀s:B. y(s) = W(x, s)",
							Derive(func(d *Argument) {
								s := d.FixAs[B]("s")
								d.Cases(d.Term("s ∈ J"))
								d.When(
									"at a site of J the letter of y is carried by a member that agrees with x there",
									func(e *Argument, inJ Fact) {
										e.Show(
											"two members whose letters agree under V agree under W",
											ByIndex(
												inJ,
												parts[0],
												choice,
												parts[1],
												samePattern,
												forward.At(s, e.TermAs[Fun[Nat, Nat]]("y(s)"))))
									})
								d.Otherwise(
									"off J both are the empty label",
									func(e *Argument, offJ Fact) {
										e.Show(
											"a choice is zero off J, and so is every word",
											ByIndex(Normalized, offJ, parts[0], choice, outside.At(x, s)))
									})
							}))
						c.Show(
							"so y is the word of x",
							By(parts[0], pointwise))
					})
			}))
		coefficients := a.Have(
			"so the two indicators have the same coefficient at a choice and at its image",
			Statement{
				Binders:    "∀y:B → num → num.",
				Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. {W(x, s) | x | x ∈ E})"},
				Conclusion: "COND(∃x:D. x ∈ E ∧ y = W(x), R.one, R.zero) = " +
					"COND(∃x:D. x ∈ E ∧ (λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0)) = V(x), R.one, R.zero)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				choice := b.Assume()
				b.Show(
					"the conditions agree",
					By(choice, words.At(y)))
			}))
		intoV := a.Have(
			"φ sends a letter of W into the letters of V",
			"∀s:B. ∀w:num → num. s ∈ J ∧ w ∈ {W(x, s) | x | x ∈ E} ⇒ φ(s, w) ∈ {V(x, s) | x | x ∈ E}",
			By(forward))
		backIntoW := a.Have(
			"ψ sends a letter of V into the letters of W, and φ undoes it",
			Statement{
				Binders: "∀s:B. ∀w:(num → num).",
				Hypotheses: []string{
					"s ∈ J",
					"w ∈ {V(x, s) | x | x ∈ E}",
				},
				Conclusion: "ψ(s, w) ∈ {W(x, s) | x | x ∈ E} ∧ φ(s, ψ(s, w)) = w",
			},
			By(backward, onWords))
		a.Show(
			"φ and ψ relabel the sites of J both ways",
			By(
				onJ,
				intoV,
				backIntoW,
				coefficients,
				RestrictionBothWays.Read(R).At(
					J,
					a.TermAs[SiteTensor[A, B]]("site_indicator(R, E, W)"),
					a.TermAs[SiteTensor[A, B]]("site_indicator(R, E, V)"),
					φ,
					ψ)))
	}),
})}

// IndicatorDiagonalProduct — the product of the indicator of a family E of
// words with the diagonal of a nonempty set L of letters on the sites Z is the
// indicator of a family F whose members pair a member of E with a letter of
// L, the word of the pair carrying at each site the pair of the old word's
// letter and, on Z, the new letter. A choice of the product's labels pairs a
// choice of the indicator's labels with one of the diagonal's, and its
// coefficient is one exactly when both halves are words.
var IndicatorDiagonalProduct = indicatorDiagonalProductThm{family.Add(registry.ProofEntry{
	Name: "IndicatorDiagonalProduct",
	Key:  "prop_b9c760c8127a074e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀Z:set(B). " +
			"∀L:set(num → num). " +
			"∀E F:set(D). " +
			"∀W V:(D → B → num → num).",
		Hypotheses: []string{
			"L ≠ ∅",
			"∀x:D. " +
				"    x ∈ F ⇒ " +
				"    ∃g:D. ∃l:num → num. " +
				"        g ∈ E ∧ l ∈ L ∧ V(x) = (λs:B. label_pair(W(g, s), COND(s ∈ Z, l, λk:num. 0)))",
			"∀g:D. ∀l:num → num. " +
				"    g ∈ E ∧ l ∈ L ⇒ ∃x:D. x ∈ F ∧ V(x) = (λs:B. label_pair(W(g, s), COND(s ∈ Z, l, λk:num. 0)))",
		},
		Conclusion: "site_product(R, site_indicator(R, E, W), site_diagonal(R, Z, L)) = " +
			"site_indicator(R, F, V)",
		Abbrev: Abbrev{
			{Name: "pairsLetters", Text: "λz:(B → num → num). ∀s:B. ∃u v:num → num. " +
				"    u ∈ {W(x, s) | x | x ∈ E} ∧ v ∈ COND(s ∈ Z, L, {λk:num. 0}) ∧ z(s) = label_pair(u, v)"},
			{Name: "evenWord", Text: "λz:(B → num → num). ∃x:D. x ∈ E ∧ (λs:B. λk:num. z(s, 2 * k)) = W(x)"},
			{Name: "oddDiagonal", Text: "λz:(B → num → num). ∃l:num → num. " +
				"    l ∈ L ∧ (λs:B. λk:num. z(s, 2 * k + 1)) = (λs:B. COND(s ∈ Z, l, λk:num. 0))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		Z *Expr[Set[B]],
		L *Expr[Set[Fun[Nat, Nat]]],
		E, F *Expr[Set[D]],
		W, V *Expr[Fun3[D, B, Nat, Nat]],
		someLetter, split, paired Fact,
	) {
		pairsAt := a.Have(
			"at a site, a pair of a letter of W and a letter of the diagonal is the letter of a member of F",
			Statement{
				Binders:    "∀s:B. ∀g:D. ∀v:num → num.",
				Hypotheses: []string{"g ∈ E ∧ v ∈ COND(s ∈ Z, L, {λk:num. 0})"},
				Conclusion: "∃x:D. x ∈ F ∧ V(x, s) = label_pair(W(g, s), v)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				g := b.FixAs[D]("g")
				v := b.FixAs[Fun[Nat, Nat]]("v")
				given := b.Assume()
				b.Cases(b.Term("s ∈ Z"))
				b.When(
					"on Z the letter of the diagonal is a letter of L",
					func(c *Argument, inZ Fact) {
						c.Show(
							"pair g with it",
							By(inZ, given, paired.At(g, v)))
					})
				b.Otherwise(
					"off Z the diagonal carries the empty label, and any letter of L pairs g",
					func(c *Argument, offZ Fact) {
						zero := c.Have(
							"the letter is zero",
							"v = (λk:num. 0)",
							BySets(offZ, given))
						l, letter := c.ObtainAs[Fun[Nat, Nat]](
							"a letter l of L",
							"∃l:num → num. l ∈ L",
							BySets(someLetter))
						c.Show(
							"pair g with l",
							By(offZ, zero, letter, given, paired.At(g, l)))
					})
			}))
		splitAt := a.Have(
			"at a site, the letter of a member of F is a pair of a letter of W and a letter of the diagonal",
			Statement{
				Binders:    "∀s:B. ∀x:D.",
				Hypotheses: []string{"x ∈ F"},
				Conclusion: "∃g:D. ∃v:num → num. " +
					"    g ∈ E ∧ v ∈ COND(s ∈ Z, L, {λk:num. 0}) ∧ V(x, s) = label_pair(W(g, s), v)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				x := b.FixAs[D]("x")
				member := b.Assume()
				g, _, pairing := b.Unpack2As[D, Fun[Nat, Nat]](GroupPremises(member, split.At(x)), "g", "l")
				b.Take(g)
				b.Take(b.TermAs[Fun[Nat, Nat]]("COND(s ∈ Z, l, λk:num. 0)"))
				b.Show(
					"the letter of l on Z, the empty label off it",
					BySets(pairing))
			}))
		labels := a.Have(
			"the product's labels at a site are the letters of the members of F",
			"∀s:B. "+
				"    {label_pair(u, v) | u, v | u ∈ {W(x, s) | x | x ∈ E} ∧ v ∈ COND(s ∈ Z, L, {λk:num. 0})} = "+
				"    {V(x, s) | x | x ∈ F}",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				b.Show(
					"each pair is a letter of a member, and each letter of a member is a pair",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("w")
						c.Iff()
						c.Forward(
							"a pair of letters is the letter of a member of F",
							func(d *Argument, pair Fact) {
								d.Show(
									"by the pairing",
									By(pair, pairsAt.At(s)))
							})
						c.Backward(
							"the letter of a member of F is a pair of letters",
							func(d *Argument, letter Fact) {
								d.Show(
									"by the splitting",
									By(letter, splitAt.At(s)))
							})
					}))
			}))
		support := a.Have(
			"a choice is a word of F exactly when it is a pair of letters at each site whose halves are words",
			"∀z:B → num → num. (∃x:D. x ∈ F ∧ z = V(x)) ⇔ «pairsLetters»(z) ∧ «evenWord»(z) ∧ «oddDiagonal»(z)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("z")
				b.Iff()
				b.Forward(
					"the word of a member of F pairs the word of its member of E with its letter",
					func(c *Argument, isWord Fact) {
						x, word := c.UnpackAs[D](isWord, "x")
						wordParts := c.Conjuncts(
							word,
							"x is in F",
							"z is the word of x")
						g, l, pairing := c.Unpack2As[D, Fun[Nat, Nat]](GroupPremises(wordParts[0], split.At(x)), "g", "l")
						parts := c.Conjuncts(
							pairing,
							"g is in E",
							"l is in L",
							"the word of x pairs g with l")
						zIs := c.Have(
							"z pairs the word of g with l",
							"z = (λs:B. label_pair(W(g, s), COND(s ∈ Z, l, λk:num. 0)))",
							By(wordParts[1], parts[2]))
						c.Show(
							"its halves are the word of g and the diagonal word of l",
							zIs.Rw(),
							Simp(Fwd(LabelPairEval)),
							Derive(func(d *Argument) {
								d.Show(
									"each site pairs a letter of g with the letter of l there",
									SplitConj(
										Case(
											"pairs of letters whose even half is the word of g",
											SplitConj(
												Case(
													"the letter of g with the letter of l",
													Derive(func(e *Argument) {
														e.FixAs[B]("s")
														e.Take(e.TermAs[Fun[Nat, Nat]]("W(g, s)"))
														e.Take(e.TermAs[Fun[Nat, Nat]]("COND(s ∈ Z, l, λk:num. 0)"))
														e.Show(
															"both are letters",
															BySets(parts[0], parts[1]))
													})),
												Case(
													"the even half is the word of g",
													Derive(func(e *Argument) {
														e.Take(g)
														e.Show(
															"g is in E",
															By(parts[0]))
													})))),
										Case(
											"the odd half is the diagonal word of l",
											Derive(func(e *Argument) {
												e.Take(l)
												e.Show(
													"l is in L",
													By(parts[1]))
											}))))
							}))
					})
				b.Backward(
					"a pair of letters at each site whose halves are words is the word of a member of F",
					func(c *Argument, halves Fact) {
						parts := c.Conjuncts(
							halves,
							"pairs at each site",
							"the even half is a word",
							"the odd half is a word")
						g, even := c.UnpackAs[D](parts[1], "g")
						l, odd := c.UnpackAs[Fun[Nat, Nat]](parts[2], "l")
						rebuilt := c.Have(
							"z pairs the word of g with the diagonal word of l",
							"∀s:B. z(s) = label_pair(W(g, s), COND(s ∈ Z, l, λk:num. 0))",
							Derive(func(d *Argument) {
								s := d.FixAs[B]("s")
								_, _, pair := d.Unpack2As[Fun[Nat, Nat], Fun[Nat, Nat]](parts[0].At(s), "u", "v")
								d.Show(
									"the halves of a pair are its letters",
									By(pair, even, odd, LabelPairEval))
							}))
						c.Show(
							"the member of F pairing g with l",
							By(rebuilt, even, odd, paired.At(g, l)))
					})
			}))
		coefficients := a.Have(
			"the product's coefficient at a choice is one exactly at the words of F",
			"∀z:B → num → num. "+
				"    COND(«pairsLetters»(z), "+
				"        COND(«evenWord»(z), R.one, R.zero) * COND(«oddDiagonal»(z), R.one, R.zero), "+
				"        R.zero) = "+
				"    COND(∃x:D. x ∈ F ∧ z = V(x), R.one, R.zero)",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun2[B, Nat, Nat]]("z")
				b.Cases(b.Term("∃x:D. x ∈ F ∧ z = V(x)"))
				b.When(
					"at a word of F the halves are words and the coefficient is one",
					func(c *Argument, isWord Fact) {
						c.Show(
							"by the support",
							Simp(Fwd(comm_ring.IndicatorProduct.Read(R))),
							By(isWord, support.At(z)))
					})
				b.Otherwise(
					"off the words of F the coefficient is zero",
					func(c *Argument, notWord Fact) {
						c.Cases(c.Term("«pairsLetters»(z)"))
						c.When(
							"a pair of letters at each site has a half that is no word",
							func(d *Argument, pairs Fact) {
								noWord := d.Have(
									"so one of the halves is no word",
									"¬(«evenWord»(z) ∧ «oddDiagonal»(z))",
									By(notWord, pairs, support.At(z)))
								d.Show(
									"and the coefficient is zero",
									Simp(Fwd(comm_ring.IndicatorProduct.Read(R))),
									By(notWord, noWord, pairs))
							})
						c.Otherwise(
							"a choice that is no pair of letters has coefficient zero",
							func(d *Argument, noPairs Fact) {
								d.Show(
									"both sides are zero",
									Simp(Fwd(comm_ring.IndicatorProduct.Read(R))),
									By(noPairs, notWord))
							})
					})
			}))
		a.Show(
			"the product and the indicator of F have the same labels and coefficients",
			Simp(
				Fwd(SiteIndicatorDef),
				Fwd(SiteProductDef),
				Fwd(SiteDiagonalDef),
				Fwd(SiteTensorData.Ext),
				Fwd(SiteLabelsDef),
				Fwd(SiteCoeffDef)),
			By(Normalized, labels, coefficients))
	}),
})}
