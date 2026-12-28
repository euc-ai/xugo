// label_maps.go — a site map acting on one block of a tensor whose blocks are read off a control
// factor.
//
// The tensor with blocks under a control factor, labels paired, is a tensor on J.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionByWeightedLabelMap — a tensor T is a restriction of U when, on the sites of J, a map φ
// carries the labels of T to labels of U and each coefficient of T is the coefficient of U at the
// mapped word scaled by a product of local weights a(s, ·): the matrices with the weight a(s, v) at
// row v and column φ(s, v), and zero elsewhere, realize T from U.
var RestrictionByWeightedLabelMap = restrictionByWeightedLabelMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictionByWeightedLabelMap",
	Key:  "prop_a6dd733fcc7d589e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀φ:(B → (num → num) → num → num). " +
			"∀a:(B → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀v:(num → num). s ∈ J ∧ v ∈ T.labels(s) ⇒ φ(s, v) ∈ U.labels(s)",
			"∀s:B. ∀v:(num → num). a(s, v) ∈ R.carrier",
			"∀y:(B → num → num). " +
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = " +
				"    module_sum(R.mul, R.one, J, λs:B. a(s, y(s))) * " +
				"    U.coeff(λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0))",
		},
		Conclusion: "site_restriction(R, J, T, U)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		φ *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		a *Arrow2[B, Fun[Nat, Nat], A],
		onT, onU, labelsMapped, weightsIn, weighted Fact,
	) {
		type word = Fun2[B, Nat, Nat]
		ring := arg.TermAs[RingOps[A]]("R")
		wordsU := arg.TermAs[Set[word]]("indexed_functions(J, λs:B. λk:num. 0, U.labels)")
		products := comm_ring.MulMonoidOn.Read(R)
		sums := comm_ring.AddMonoidOn.Read(R)
		finiteSites := arg.Have(
			"J is finite, as U lies on it",
			"finite(J)",
			ByStructure(onU))
		finiteLabels := arg.Have(
			"each label set of U is finite",
			"∀s:B. finite(U.labels(s))",
			ByStructure(onU))
		finiteWords := arg.Have(
			"so U has finitely many words on J",
			"finite(indexed_functions(J, λs:B. λk:num. 0, U.labels))",
			ByIndex(finiteSites, finiteLabels))
		zeroIn := arg.Have(
			"zero lies in R",
			"R.zero ∈ R.carrier",
			By(R, comm_ring.ZeroIn.At(ring)))
		entriesIn := arg.Have(
			"each matrix entry is a weight or zero",
			"∀s:B. ∀v u:(num → num). COND(u = φ(s, v), a(s, v), R.zero) ∈ R.carrier",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				v := b.FixAs[Fun[Nat, Nat]]("v")
				b.FixAs[Fun[Nat, Nat]]("u")
				b.Show(
					"a weight lies in R, and so does zero",
					By(zeroIn, weightsIn.At(s, v)))
			}))
		contraction := arg.Have(
			"each coefficient of T is the contraction of the local matrices against U",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
				},
				Conclusion: "T.coeff(y) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(J, λs:B. λk:num. 0, U.labels), " +
					"    λz:(B → num → num). " +
					"        module_sum(R.mul, R.one, J, λs:B. COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero)) * " +
					"        U.coeff(z))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[word]("y")
				isWord := b.Assume()
				// C is the word of U the label map sends y to.
				C, CDef := b.LetAs[word]("C", "λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0)")
				imageIsWord := b.Have(
					"C is a word of U",
					"C ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelsMapped, CDef, isWord, indexed_functions.IndexedFunctionsCoordinate))
				weightsProduct := b.TermAs[A]("module_sum(R.mul, R.one, J, λs:B. a(s, y(s)))")
				_, VDef := b.LetAs[A]("V", "module_sum(R.mul, R.one, J, λs:B. a(s, y(s))) * U.coeff(C)")
				chosenEntries := b.Have(
					"at C each entry of the row of y is the prescribed weight",
					"∀s:B. s ∈ J ⇒ COND(C(s) = φ(s, y(s)), a(s, y(s)), R.zero) = a(s, y(s))",
					Derive(func(c *Argument) {
						c.FixAs[B]("s")
						active := c.Assume()
						c.Show(
							"C agrees with φ on J",
							By(CDef, active))
					}))
				chosenProduct := b.Have(
					"so the product along the row at C is the product of the weights",
					"module_sum(R.mul, R.one, J, λs:B. COND(C(s) = φ(s, y(s)), a(s, y(s)), R.zero)) = "+
						"module_sum(R.mul, R.one, J, λs:B. a(s, y(s)))",
					ByModuleSum(chosenEntries))
				factorsIn := b.Have(
					"each weight of the row lies in R",
					"∀s:B. s ∈ J ⇒ a(s, y(s)) ∈ R.carrier",
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.Assume()
						c.Show(
							"every weight lies in R",
							By(weightsIn.At(s, c.TermAs[Fun[Nat, Nat]]("y(s)"))))
					}))
				productIn := b.Have(
					"so their product lies in R",
					"module_sum(R.mul, R.one, J, λs:B. a(s, y(s))) ∈ R.carrier",
					ByModuleSum(products, finiteSites, factorsIn))
				VIn := b.Have(
					"V lies in R",
					"V ∈ R.carrier",
					By(
						R,
						onU,
						VDef,
						productIn,
						OnCoeffIn.At(ring, J, U, C),
						comm_ring.MulIn.At(ring, weightsProduct, b.TermAs[A]("U.coeff(C)"))))
				onlyChosen := b.Have(
					"only the word C contributes to the contraction",
					Statement{
						Binders: "∀z:(B → num → num).",
						Hypotheses: []string{
							"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
						},
						Conclusion: "module_sum(R.mul, R.one, J, λs:B. COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero)) * " +
							"U.coeff(z) = " +
							"COND(z = C, V, R.zero)",
					},
					Derive(func(c *Argument) {
						z := c.FixAs[word]("z")
						zIsWord := c.Assume()
						differs := c.Unless(
							c.TermAs[Bool]("z = C"),
							"at C the term is V",
							Given(func(d *Argument, atC Fact) {
								d.Show(
									"the row product at C is the weights' product",
									By(atC, VDef, chosenProduct))
							}))
						t, apart := c.ObtainAs[B](
							"a word of U other than C differs from it at a site of J",
							"∃t:B. t ∈ J ∧ z(t) ≠ C(t)",
							ByIndex(differs, imageIsWord, zIsWord))
						row := c.TermAs[Fun[B, A]]("λs:B. COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero)")
						entryZero := c.Have(
							"the row's entry vanishes at that site",
							"COND(z(t) = φ(t, y(t)), a(t, y(t)), R.zero) = R.zero",
							By(apart, CDef))
						rowIn := c.Have(
							"every entry of the row lies in R",
							"∀s:B. s ∈ J ⇒ COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero) ∈ R.carrier",
							Derive(func(d *Argument) {
								s := d.FixAs[B]("s")
								d.Assume()
								d.Show(
									"an entry is a weight or zero",
									By(entriesIn.At(s, d.TermAs[Fun[Nat, Nat]]("y(s)"), d.TermAs[Fun[Nat, Nat]]("z(s)"))))
							}))
						rowZero := c.Have(
							"so the product along the row is zero",
							"module_sum(R.mul, R.one, J, λs:B. COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero)) = R.zero",
							By(
								apart,
								entryZero,
								finiteSites,
								comm_ring.MulLeftZeroOn.Read(R),
								rowIn,
								finite_sum.ModuleSumAbsorbing.Read(products).At(J, t, c.TermAs[A]("R.zero"), row)))
						c.Show(
							"and so is the whole term",
							By(
								R,
								onU,
								differs,
								rowZero,
								OnCoeffIn.At(ring, J, U, z),
								comm_ring.MulLeftZeroOn.At(ring, c.TermAs[A]("U.coeff(z)"))))
					}))
				termsIn := b.Have(
					"each indicator term lies in R",
					Statement{
						Binders: "∀z:(B → num → num).",
						Hypotheses: []string{
							"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
						},
						Conclusion: "COND(z = C, V, R.zero) ∈ R.carrier",
					},
					By(VIn, zeroIn))
				termsZero := b.Have(
					"away from C the indicator term is zero",
					Statement{
						Binders: "∀z:(B → num → num).",
						Hypotheses: []string{
							"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
							"z ≠ C",
						},
						Conclusion: "COND(z = C, V, R.zero) = R.zero",
					},
					Derive(func(c *Argument) {
						c.FixAs[word]("z")
						other := c.Assume()
						c.Show(
							"the indicator is off",
							By(Normalized, other))
					}))
				indicator := b.TermAs[Fun[word, A]]("λz:(B → num → num). COND(z = C, V, R.zero)")
				indicatorSum := b.Have(
					"the sum of the indicator terms keeps the one at C",
					"module_sum(R.add, "+
						"    R.zero, "+
						"    indexed_functions(J, λs:B. λk:num. 0, U.labels), "+
						"    λz:(B → num → num). COND(z = C, V, R.zero)) = "+
						"V",
					By(
						finiteWords,
						imageIsWord,
						termsIn,
						termsZero,
						finite_sum.ModuleSumAtOneIndex.Read(sums).At(wordsU, C, indicator)))
				contractionIsIndicator := b.Have(
					"the contraction is that sum of indicator terms",
					"module_sum(R.add, "+
						"    R.zero, "+
						"    indexed_functions(J, λs:B. λk:num. 0, U.labels), "+
						"    λz:(B → num → num). "+
						"        module_sum(R.mul, R.one, J, λs:B. COND(z(s) = φ(s, y(s)), a(s, y(s)), R.zero)) * "+
						"        U.coeff(z)) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    indexed_functions(J, λs:B. λk:num. 0, U.labels), "+
						"    λz:(B → num → num). COND(z = C, V, R.zero))",
					ByModuleSum(onlyChosen))
				coefficientAtY := b.Have(
					"V is T's coefficient at y",
					"T.coeff(y) = V",
					By(CDef, VDef, isWord, weighted.At(y)))
				b.Show(
					"so the contraction is T's coefficient at y",
					By(coefficientAtY, indicatorSum, contractionIsIndicator))
			}))
		matrices := arg.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
			"λs:B. λv:(num → num). λu:(num → num). COND(u = φ(s, v), a(s, v), R.zero)")
		arg.Show(
			"the local matrices realize T from U",
			By(R, entriesIn, contraction, onT, onU, RestrictionByMatricesEverySite.At(ring, J, T, U, matrices)))
	}),
})}

// PairDiagonalCoefficient — read u ∈ L and v at distinct sites x and y,
// with the empty label elsewhere. The word lies on the diagonal precisely
// when u = v, so its coefficient is R.one if u = v and R.zero otherwise.
var PairDiagonalCoefficient = pairDiagonalCoefficientThm{family.Add(registry.ProofEntry{
	Name: "PairDiagonalCoefficient",
	Key:  "prop_6f47dfb34f7693a8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀x y:B. ∀L:set(num → num). ∀u v:(num → num).",
		Hypotheses: []string{
			"x ≠ y",
			"u ∈ L",
		},
		Conclusion: "site_diagonal(R, {x, y}, L).coeff( " +
			"    λs:B. COND(s = x, u, COND(s = y, v, λk:num. 0))) = " +
			"COND(u = v, R.one, R.zero)",
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		x, y *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		u, v *Arrow[Nat, Nat],
		distinct, uIn Fact,
	) {
		_, wordDef := arg.LetAs[Fun2[B, Nat, Nat]]("X", "λs:B. COND(s = x, u, COND(s = y, v, λk:num. 0))")
		diagonalWord := arg.Have(
			"the word is diagonal exactly when its two labels agree",
			"(∃l:(num → num). l ∈ L ∧ X = λs:B. COND(s ∈ {x, y}, l, λk:num. 0)) ⇔ u = v",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a common label of both sites is both u and v",
					func(c *Argument, diagonal Fact) {
						_, common := c.Unpack(diagonal, "l")
						c.Show(
							"x and y are distinct sites of the word",
							BySets(distinct, wordDef, common))
					})
				b.Backward(
					"equal labels make the word the diagonal word of u",
					func(c *Argument, equal Fact) {
						c.Take(u)
						c.Show(
							"u is a label of L",
							BySets(distinct, wordDef, equal, uIn))
					})
			}))
		pointwise := arg.Have(
			"the word is its own pointwise application",
			"(λs:B. X(s)) = X",
			Basic())
		arg.Show(
			"a diagonal has coefficient one at its diagonal words and zero elsewhere",
			Simp(Fwd(SiteDiagonalDef), Fwd(SiteCoeffDef)),
			By(diagonalWord, pointwise))
	}),
})}

// NumberLabelPairs — the pairs of two number labels below m form a finite set of m·m labels, and
// such a pair u is decoded by its first two coordinates: u(0) and u(1) are indices below m whose
// number labels pair back to u.
var NumberLabelPairs = numberLabelPairsThm{family.Add(registry.ProofEntry{
	Name: "NumberLabelPairs",
	Key:  "prop_5fb95d1e0244c4b",
	Build: family.Theorem(Statement{
		Binders: "∀m:num.",
		Conclusion: "finite(«pairs») ∧ " +
			"card(«pairs») = m * m ∧ " +
			"(∀u:(num → num). " +
			"    u ∈ «pairs» ⇒ u(0) < m ∧ u(1) < m ∧ label_pair(number_label(u(0)), number_label(u(1))) = u)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{label_pair(p, q):num → num | " +
				"    p:num → num, " +
				"    q:num → num | " +
				"    p ∈ number_labels(m) ∧ q ∈ number_labels(m)}"},
		},
	}, func(arg *Argument, m *Expr[Nat]) {
		_, pairsDef := arg.LetAs[Set[Fun[Nat, Nat]]]("L", "«pairs»")
		labels := arg.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
		alphabet := arg.Have(
			"there are m number labels below m",
			"finite(number_labels(m)) ∧ card(number_labels(m)) = m",
			By(NumberLabelsCard.At(m)))
		finitePairs := arg.Have(
			"so there are finitely many pairs",
			"finite(L)",
			By(
				pairsDef,
				alphabet,
				finite_set.FiniteProductDependent.At(
					arg.TermAs[Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Nat, Nat]]("label_pair"),
					labels,
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Bool]]("λp:(num → num). number_labels(m)"))))
		pairCount := arg.Have(
			"pairing multiplies the numbers of labels",
			"card(L) = m * m",
			By(pairsDef, alphabet, LabelPairsCard.At(labels, labels)))
		decoding := arg.Have(
			"a pair is decoded by its first two coordinates",
			Statement{
				Binders: "∀u:(num → num).",
				Hypotheses: []string{
					"u ∈ L",
				},
				Conclusion: "u(0) < m ∧ u(1) < m ∧ label_pair(number_label(u(0)), number_label(u(1))) = u",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("u")
				isPair := b.Assume()
				i, j, indices := b.Obtain2As[Nat, Nat](
					"u pairs the number labels of two indices below m",
					"∃i j:num. i < m ∧ j < m ∧ u = label_pair(number_label(i), number_label(j))",
					Derive(func(c *Argument) {
						_, _, factors := c.Obtain2(
							"u pairs two number labels below m",
							"∃p q:(num → num). p ∈ number_labels(m) ∧ q ∈ number_labels(m) ∧ u = label_pair(p, q)",
							BySets(pairsDef, isPair))
						i, iIndex := c.ObtainAs[Nat](
							"p is the number label of an index below m",
							"∃i:num. i < m ∧ p = number_label(i)",
							BySets(factors))
						j, jIndex := c.ObtainAs[Nat](
							"and so is q",
							"∃j:num. j < m ∧ q = number_label(j)",
							BySets(factors))
						c.Take(i)
						c.Take(j)
						c.Show(
							"the two indices give u",
							By(Normalized, factors, iIndex, jIndex))
					}))
				first := b.TermAs[Fun[Nat, Nat]]("number_label(i)")
				second := b.TermAs[Fun[Nat, Nat]]("number_label(j)")
				zero := b.TermAs[Nat]("0")
				firstIndex := b.Have(
					"u(0) is the first index",
					"u(0) = i",
					ByArith(indices, LabelPairEval.At(first, second, zero), NumberLabelDef.At(i, zero)))
				secondIndex := b.Have(
					"u(1) is the second index",
					"u(1) = j",
					ByArith(indices, LabelPairEval.At(first, second, zero), NumberLabelDef.At(j, zero)))
				b.Show(
					"so u's first two coordinates are below m and pair back to u",
					By(Normalized, indices, firstIndex, secondIndex))
			}))
		arg.Show(
			"the set of pairs is finite, of size m·m, and decoded",
			By(pairsDef, finitePairs, decoding, pairCount))
	}),
})}

// MixedTensorOn — the tensor whose labels at a site pair a label q of Q with a label of the block Ω
// that q reads, its coefficient at a word that of block κ at the first halves times Q's at the second
// halves, is a tensor on J when Q and every block are: its labels at a site are finitely many pairs,
// only the empty label off J, and its coefficients are products of coefficients in the ring.
var MixedTensorOn = mixedTensorOnThm{family.Add(registry.ProofEntry{
	Name: "MixedTensorOn",
	Key:  "prop_b693dd2a6bc971d6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀Q:site_tensor(A, B). " +
			"∀ϑ:(B → (num → num) → C). " +
			"∀κ:C. " +
			"∀Ω:(C → site_tensor(A, B)).",
		Hypotheses: []string{
			"site_tensor_on(R, J, Q)",
			"∀d:C. site_tensor_on(R, J, Ω(d))",
		},
		Conclusion: "site_tensor_on(R, J, «mixed»(Ω))",
		Abbrev: Abbrev{
			// A label that pairs two labels carries the first at its even places and the second at its odd
			// places; a word of such labels read site by site in its halves.
			{Name: "tag", Text: "λw:(num → num). λk:num. w(2 * k)"},
			{Name: "payload", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
			{Name: "tags", Text: "λx:(B → num → num). λt:B. «tag»(x(t))"},
			{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
			// The words on J with labels X.
			{Name: "words", Text: "λX:(B → set(num → num)). indexed_functions(J, λt:B. λk:num. 0, X)"},
			// The tensor with blocks Ω under a control factor Q: at t the pairs of a label l of the block
			// ϑ(t, q) with a label q of Q, at a word the coefficient of block κ at its first halves times
			// Q's at its second.
			{Name: "mixedLabels", Text: "λΩ:(C → site_tensor(A, B)). λt:B. " +
				"    {label_pair(l, q) | q, l | q ∈ Q.labels(t) ∧ l ∈ Ω(ϑ(t, q)).labels(t)}"},
			{Name: "mixed", Text: "λΩ:(C → site_tensor(A, B)). " +
				"    site_tensor_of(«mixedLabels»(Ω), " +
				"        λz:(B → num → num). " +
				"            COND(∀t:B. z(t) ∈ «mixedLabels»(Ω, t), " +
				"                Ω(κ).coeff(«tags»(z)) * Q.coeff(«payloads»(z)), " +
				"                R.zero))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		Q *Expr[SiteTensor[A, B]],
		ϑ *Arrow2[B, Fun[Nat, Nat], C],
		κ *Expr[C],
		Ω *Arrow[C, SiteTensor[A, B]],
		onQ, onΩ Fact,
	) {
		finiteLabels := a.Have(
			"at each site the labels are pairs of finitely many "+
				"labels of Q, each with finitely many of a block",
			"∀t:B. finite(«mixedLabels»(Ω, t))",
			Derive(func(b *Argument) {
				b.FixAs[B]("t")
				blocks := b.Have(
					"every block has finitely many labels at t",
					"∀d:C. finite(Ω(d).labels(t))",
					By(onΩ, OnLabelsFinite))
				b.Show(
					"pairs over Q's labels at t, each with the labels of the block it reads",
					By(blocks, onQ, OnLabelsFinite, finite_set.FiniteProductDependent))
			}))
		offJ := a.Have(
			"off J the only label is the empty label",
			"∀t:B. t ∉ J ⇒ «mixedLabels»(Ω, t) = {λk:num. 0}",
			Derive(func(b *Argument) {
				b.FixAs[B]("t")
				outside := b.Assume()
				empty := b.Have(
					"off J, Q and every block carry only the empty label",
					"Q.labels(t) = {λk:num. 0} ∧ (∀d:C. Ω(d).labels(t) = {λk:num. 0})",
					By(outside, onΩ, onQ, OnOutside))
				b.Show(
					"the pair of the empty label with itself is the empty label",
					BySets(empty, LabelPairZero))
			}))
		wordsIn := a.Have(
			"a choice of a label at every site is a word on J",
			"∀y:(B → num → num). (∀t:B. y(t) ∈ «mixedLabels»(Ω, t)) ⇒ y ∈ «words»(«mixedLabels»(Ω))",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(offJ))
		coeffIn := a.Have(
			"a coefficient of a block times one of Q, or zero, lies in the ring",
			"∀P:bool. ∀y z:(B → num → num). COND(P, Ω(κ).coeff(y) * Q.coeff(z), R.zero) ∈ R.carrier",
			By(onΩ, onQ, OnCoeffIn.Read(R), comm_ring.MulIn.Read(R), comm_ring.ZeroIn.Read(R)))
		coefficients := a.Have(
			"so every coefficient lies in the ring",
			"∀y:(B → num → num). «mixed»(Ω).coeff(y) ∈ R.carrier",
			Simp(Fwd(SiteCoeffDef)),
			By(coeffIn))
		offWords := a.Have(
			"off the words the coefficient is zero",
			"∀y:(B → num → num). y ∉ «words»(«mixedLabels»(Ω)) ⇒ «mixed»(Ω).coeff(y) = R.zero",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				off := b.Assume()
				b.Show(
					"some site of y carries none of the labels",
					Simp(Fwd(SiteCoeffDef)),
					By(off, wordsIn.At(y)))
			}))
		a.Show(
			"finitely many labels, the empty label off J, and "+
				"coefficients in the ring at the words and zero off them",
			Simp(Fwd(SiteTensorOnDef), Fwd(SiteLabelsDef)),
			By(finiteLabels, offJ, coefficients, offWords, onQ, OnFinite))
	}),
})}
