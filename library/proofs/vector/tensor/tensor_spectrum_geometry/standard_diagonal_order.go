package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// Across a cut S of the sites J, a tensor may factor through an index set K, site_cut_factorization:
// its coefficient at a word is a sum over K of products p(i, the word on S) · q(i, the word on J ∖ S).
// The diagonal on a label set K factors through its own labels; a restriction of a tensor that factors
// through K factors through K; and a diagonal that factors through K across a cut with sites on both
// sides has at most card(K) labels. Read at the diagonals on the labels 0, …, m − 1, this is the order
// on standard diagonals. Through a single index the sum is one product: the tensor is rank one across
// the cut.

// StandardDiagonalOrder — on a finite set of at least two sites the diagonal on m labels is a
// restriction of the one on n labels exactly when m ≤ n. Across a cut at one site the diagonal on n labels is a sum
// of n products, a restriction keeps that, and a diagonal on m labels needs m products; conversely a
// diagonal is a restriction of every diagonal with at least as many labels.
var StandardDiagonalOrder = standardDiagonalOrderThm{family.Add(registry.ProofEntry{
	Name: "StandardDiagonalOrder",
	Key:  "prop_f2340b31653a7cf8",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀J:set(B). ∀m n:num.",
		Hypotheses: []string{
			"finite(J)",
			"2 ≤ card(J)",
		},
		Conclusion: "site_restriction(field_ring(F), " +
			"    J, " +
			"    site_diagonal(field_ring(F), J, number_labels(m)), " +
			"    site_diagonal(field_ring(F), J, number_labels(n))) ⇔ " +
			"m ≤ n",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J *Expr[Set[B]],
		m, n *Expr[Nat],
		finiteJ, twoSites Fact,
	) {
		ring := field.RingOn.Read(F)
		ops := a.TermAs[RingOps[A]]("field_ring(F)")
		small := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
		large := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)")
		smallDiagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(m))")
		largeDiagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(n))")
		nonempty := a.Have(
			"J is not empty",
			"J ≠ ∅",
			ByArith(Normalized, finiteJ, twoSites, cardinality.CardEqZero.At(J)))
		a.Iff()
		a.Forward(
			"across a cut at one site a restriction keeps the "+
				"larger diagonal's n products, and the smaller needs m",
			func(b *Argument, restriction Fact) {
				noSingleton := b.Have(
					"J lies in no singleton",
					"¬∃s:B. J ⊆ {s}",
					ByArith(Normalized, finiteJ, twoSites, cardinality.AtMostOneIffInSingleton.At(J)))
				_, inJ := b.ObtainAs[B](
					"choose a site s of J",
					"∃s:B. s ∈ J",
					BySets(nonempty))
				single := b.TermAs[Set[B]]("{s}")
				cut := b.Have(
					"{s} is a cut of J with sites on both sides",
					"{s} ⊆ J ∧ {s} ≠ ∅ ∧ J ∖ {s} ≠ ∅",
					BySets(inJ, noSingleton))
				largeFactors := b.Have(
					"the diagonal on n labels is a sum of n products across {s}",
					"site_cut_factorization(field_ring(F), "+
						"    J, "+
						"    {s}, "+
						"    number_labels(n), "+
						"    site_diagonal(field_ring(F), J, number_labels(n)))",
					By(
						ring,
						cut,
						nonempty,
						site_tensor.NumberLabelsCard.At(n),
						DiagonalFactorsAcrossCut.At(ops, J, single, large)))
				smallFactors := b.Have(
					"so is the diagonal on m labels, which restricts to it",
					"site_cut_factorization(field_ring(F), "+
						"    J, "+
						"    {s}, "+
						"    number_labels(n), "+
						"    site_diagonal(field_ring(F), J, number_labels(m)))",
					By(
						ring,
						cut,
						restriction,
						largeFactors,
						site_tensor.NumberLabelsCard.At(n),
						RestrictionPreservesCutFactorization.At(ops, J, single, smallDiagonal, largeDiagonal, large)))
				b.Show(
					"a diagonal on m labels that is a sum of n products has m ≤ n",
					By(
						Normalized,
						F,
						cut,
						smallFactors,
						site_tensor.NumberLabelsCard.At(m),
						site_tensor.NumberLabelsCard.At(n),
						CutFactorizationBoundsDiagonal.At(a.TermAs[FieldOps[A]]("F"), J, single, small, large)))
			})
		a.Backward(
			"a diagonal restricts to every diagonal with at least as many labels",
			func(b *Argument, order Fact) {
				b.Cases(b.TermAs[Bool]("m = 0"))
				b.When(
					"with no labels it is the empty diagonal, which restricts to every tensor",
					func(c *Argument, none Fact) {
						empty := c.Have(
							"there are no labels",
							"number_labels(m) = ∅",
							By(Normalized, none, site_tensor.NumberLabelsCard.At(m), cardinality.CardEqZero.At(small)))
						c.Show(
							"the empty diagonal restricts to the diagonal on n labels, a tensor on J",
							By(
								Normalized,
								empty,
								nonempty,
								finiteJ,
								site_tensor.NumberLabelsCard.At(n),
								set_order.SubsetRefl.At(J),
								site_tensor.DiagonalOn.Read(ring).At(J, J, large),
								EmptyDiagonalRestricts.Read(ring).At(J, largeDiagonal)))
					})
				b.Otherwise(
					"a diagonal with labels restricts to one with at least as many",
					func(c *Argument, some Fact) {
						c.Show(
							"compare the label counts",
							By(
								finiteJ,
								some,
								order,
								site_tensor.NumberLabelsCard.At(m),
								site_tensor.NumberLabelsCard.At(n),
								set_order.SubsetRefl.At(J),
								cardinality.CardEqZero.At(small),
								site_tensor.DiagonalBelow.Read(ring).At(J, J, small, large)))
					})
			})
	}),
})}

// DiagonalFactorsAcrossCut — across any cut S of a nonempty set of sites J, the diagonal on a finite
// label set K is a sum over K of products: p(k, x) indicates that x is the constant word k on S, and
// q(k, x) that it is k on J ∖ S. Their product indicates that x is the constant word k on J, and a
// word is that for at most one label.
var DiagonalFactorsAcrossCut = diagonalFactorsAcrossCutThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFactorsAcrossCut",
	Key:  "prop_4f94317274f2cee4",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀K:set(num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"J ≠ ∅",
			"finite(K)",
		},
		Conclusion: "site_cut_factorization(R, J, S, K, site_diagonal(R, J, K))",
		Abbrev: Abbrev{
			{Name: "constant", Text: "λS:set(B). λu:(num → num). λt:B. COND(t ∈ S, u, λk:num. 0)"},
		},
	}, proveDiagonalFactorsAcrossCut),
})}

func proveDiagonalFactorsAcrossCut(ctx *Script, headline string) *GoalStackNode {
	// A word that is the default off J is the constant word k on J exactly when it is k on S and on
	// J ∖ S.
	wordFromParts := ctx.Lemma(Statement{
		Binders: "∀J S:set(B). ∀y:(B → num → num). ∀k:(num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"∀t:B. t ∉ J ⇒ y(t) = λi:num. 0",
		},
		Conclusion: "normalize_on(S, λi:num. 0, y) = «constant»(S, k) ∧ " +
			"normalize_on(J ∖ S, λi:num. 0, y) = «constant»(J ∖ S, k) ⇔ " +
			"y = «constant»(J, k)",
	}, func(
		a *Argument,
		J, S *Expr[Set[B]],
		y *Arrow2[B, Nat, Nat],
		k *Arrow[Nat, Nat],
		cut, padded Fact,
	) {
		zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		a.Iff()
		a.Forward(
			"k on S, k on J ∖ S and the default off J make y the constant word k on J",
			func(b *Argument, parts Fact) {
				sides := b.Conjuncts(
					parts,
					"y is k on S",
					"y is k on J ∖ S")
				b.Do(Funext())
				t := b.FixAs[B]("t")
				at := b.Term("λword:(B → num → num). word(t)")
				onS := b.Have(
					"read the part on S at t",
					"normalize_on(S, λi:num. 0, y, t) = (λr:B. COND(r ∈ S, k, λi:num. 0))(t)",
					sides[0].CongrArg(at),
					Basic())
				offS := b.Have(
					"read the part on J ∖ S at t",
					"normalize_on(J ∖ S, λi:num. 0, y, t) = (λr:B. COND(r ∈ J ∖ S, k, λi:num. 0))(t)",
					sides[1].CongrArg(at),
					Basic())
				b.Show(
					"t lies in S, in J ∖ S or off J",
					BySets(
						padded.At(t),
						onS,
						offS,
						cut,
						functions.NormalizeOnDef.At(S, zero, y),
						functions.NormalizeOnDef.At(b.TermAs[Set[B]]("J ∖ S"), zero, y)))
			})
		a.Backward(
			"the constant word k on J is k on each side",
			func(b *Argument, constant Fact) {
				b.Show(
					"read the constant word on S and on J ∖ S",
					constant.Rw(),
					Simp(Fwd(functions.NormalizeOnDef)),
					Funext(),
					BySets(cut))
			})
	})
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		K *Expr[Set[Fun[Nat, Nat]]],
		cut, nonempty, finiteK Fact,
	) {
		ops := arg.TermAs[RingOps[A]]("R")
		_, inJ := arg.ObtainAs[B](
			"choose a site a of J",
			"∃a:B. a ∈ J",
			BySets(nonempty))
		arg.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
		arg.Take(arg.TermAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]](
			"λk:(num → num). λx:(B → num → num). COND(x = «constant»(S, k), R.one, R.zero)"))
		arg.Take(arg.TermAs[Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A]](
			"λk:(num → num). λx:(B → num → num). COND(x = «constant»(J ∖ S, k), R.one, R.zero)"))
		arg.Show(
			"the indicators lie in R, and their products sum to the diagonal's coefficient",
			SplitConj(
				Case(
					"an indicator is one or zero, and one and zero lie in R",
					By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R))),
				Case(
					"summed over K the products pick out the one label a word is constant at",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun2[B, Nat, Nat]]("x")
						word := b.Assume()
						padded := b.Have(
							"x is the default off J",
							"∀t:B. t ∉ J ⇒ x(t) = λi:num. 0",
							BySets(b.Simplified(word, Fwd(indexed_functions.IndexedFunctionsDef))))
						products := b.Have(
							"at a label k the two indicators multiply to the indicator that x is the constant word k",
							"∀k:(num → num). "+
								"    COND(normalize_on(S, λi:num. 0, x) = «constant»(S, k), R.one, R.zero) * "+
								"    COND(normalize_on(J ∖ S, λi:num. 0, x) = «constant»(J ∖ S, k), R.one, R.zero) = "+
								"    COND(x = «constant»(J, k), R.one, R.zero)",
							Derive(func(c *Argument) {
								k := c.FixAs[Fun[Nat, Nat]]("k")
								parts := c.Have(
									"x is k on both sides exactly when it is the constant word k",
									"normalize_on(S, λi:num. 0, x) = «constant»(S, k) ∧ "+
										"normalize_on(J ∖ S, λi:num. 0, x) = «constant»(J ∖ S, k) ⇔ "+
										"x = «constant»(J, k)",
									By(padded, cut, At(wordFromParts, J, S, x, k)))
								c.Show(
									"multiply the indicators of the two sides",
									By(
										R,
										parts,
										IndicatorProduct.At(
											ops,
											c.TermAs[Bool]("normalize_on(S, λi:num. 0, x) = «constant»(S, k)"),
											c.TermAs[Bool](
												"normalize_on(J ∖ S, λi:num. 0, x) = «constant»(J ∖ S, k)"))))
							}))
						oneLabel := b.Have(
							"x is the constant word of at most one label",
							"∀k l:(num → num). k ∈ K ∧ l ∈ K ∧ x = «constant»(J, k) ∧ x = «constant»(J, l) ⇒ k = l",
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Nat]]("k")
								c.FixAs[Fun[Nat, Nat]]("l")
								constant := c.Conjuncts(
									c.Assume(),
									"k is a label",
									"l is a label",
									"x is the constant word k",
									"x is the constant word l")
								atA := c.Term("λword:(B → num → num). word(a)")
								readK := c.Have(
									"x reads k at the site a",
									"x(a) = (λt:B. COND(t ∈ J, k, λi:num. 0))(a)",
									constant[2].CongrArg(atA),
									Basic())
								readL := c.Have(
									"and l at the same site",
									"x(a) = (λt:B. COND(t ∈ J, l, λi:num. 0))(a)",
									constant[3].CongrArg(atA),
									Basic())
								c.Show(
									"so k and l agree",
									By(Normalized, readK, readL, inJ))
							}))
						b.Show(
							"the sum is the indicator that x is constant at a label of K, the diagonal's coefficient",
							By(
								R,
								finiteK,
								oneLabel,
								products,
								IndicatorSumAtMostOne.At(
									ops,
									K,
									b.TermAs[Set[Fun[Nat, Nat]]]("λk:(num → num). x = «constant»(J, k)")),
								finite_sum.ModuleSumCongruence.At(
									b.TermAs[Op[A]]("R.add"),
									b.TermAs[A]("R.zero"),
									K,
									b.TermAs[Fun[Fun[Nat, Nat], A]](
										"λk:(num → num). "+
											"    COND(normalize_on(S, λi:num. 0, x) = «constant»(S, k), R.one, R.zero) * "+
											"    COND(normalize_on(J ∖ S, λi:num. 0, x) = «constant»(J ∖ S, k), R.one, R.zero)"),
									b.TermAs[Fun[Fun[Nat, Nat], A]](
										"λk:(num → num). COND(x = «constant»(J, k), R.one, R.zero)"))))
					}))))
	})
}

// SiteMapCoefficient — a local map at a site s, by a matrix M from the labels of the tensor at s to
// new labels L, has at a word y the coefficient obtained by applying the row of M at y's label at s
// to the tensor's coefficients at the words that put each label u of s in y's place; and each of
// those words is a word of the tensor.
var SiteMapCoefficient = siteMapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "SiteMapCoefficient",
	Key:  "prop_6577af7013fab3dc",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"y ∈ «words»(J, site_map(R, s, L, M, T).labels)",
		},
		Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    T.labels(s), " +
			"    λu:(num → num). M(y(s), u) * T.coeff(«update»(y, s, u))) ∧ " +
			"(∀u:(num → num). u ∈ T.labels(s) ⇒ «update»(y, s, u) ∈ «words»(J, T.labels))",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "update", Text: "λx:(B → num → num). λs:B. λu:(num → num). λt:B. COND(t = s, u, x(t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		y *Arrow2[B, Nat, Nat],
		onT, active, word Fact,
	) {
		mapped := a.Simplified(
			word,
			Fwd(site_tensor.SiteMapDef),
			Fwd(site_tensor.SiteLabelsDef),
			Fwd(indexed_functions.IndexedFunctionsDef))
		chosen := a.Have(
			"y reads a label of L at s",
			"y(s) ∈ L",
			BySets(active, mapped))
		kept := a.Have(
			"y reads a label of T at every other site",
			"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[B]("t")
				other := b.Assume()
				b.Show(
					"read y at t, where off J T's only label is the default",
					BySets(other, mapped, onT, site_tensor.OnOutside.At(R, J, T, t)))
			}))
		a.Show(
			"read the local map's coefficient, and the words it sums over",
			SplitConj(
				Case(
					"the local map applies the row of M at y(s) to T's coefficients",
					Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
					By(chosen, kept)),
				Case(
					"putting a label u of T at s gives a word of T",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("u")
						label := b.Assume()
						b.Show(
							"only the label at s changes",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(active, kept, mapped, label))
					}))))
	}),
})}

// RestrictionPreservesCutFactorization — across a cut S of the sites, a restriction of a tensor that
// is a sum over K of products is again such a sum over the same K. A restriction is a chain of local
// maps; a map at a site of S is absorbed by the first factor of each product, and a map off S, after
// exchanging the two sides, by the second.
var RestrictionPreservesCutFactorization = restrictionPreservesCutFactorizationThm{family.Add(registry.ProofEntry{
	Name: "RestrictionPreservesCutFactorization",
	Key:  "prop_204f78f46c50951f",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀T U:site_tensor(A, B). ∀K:set(C).",
		Hypotheses: []string{
			"S ⊆ J",
			"finite(K)",
			"site_restriction(R, J, T, U)",
			"site_cut_factorization(R, J, S, K, U)",
		},
		Conclusion: "site_cut_factorization(R, J, S, K, T)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "update", Text: "λx:(B → num → num). λs:B. λu:(num → num). λt:B. COND(t = s, u, x(t))"},
		},
	}, proveRestrictionPreservesCutFactorization),
})}

func proveRestrictionPreservesCutFactorization(ctx *Script, headline string) *GoalStackNode {
	// Changing the label of a word at a site of S changes its part on S at that site alone, and leaves
	// its part on a set P without the site unchanged.
	wordUpdate := ctx.Lemma(Statement{
		Binders: "∀S P:set(B). ∀s:B. ∀u:(num → num). ∀y:(B → num → num).",
		Hypotheses: []string{
			"s ∈ S",
			"s ∉ P",
		},
		Conclusion: "normalize_on(S, λk:num. 0, «update»(y, s, u)) = " +
			"«update»(normalize_on(S, λk:num. 0, y), s, u) ∧ " +
			"normalize_on(P, λk:num. 0, «update»(y, s, u)) = normalize_on(P, λk:num. 0, y)",
	}, func(
		a *Argument,
		S, P *Expr[Set[B]],
		s *Expr[B],
		u *Arrow[Nat, Nat],
		y *Arrow2[B, Nat, Nat],
		inS, offP Fact,
	) {
		a.Show(
			"compare the two words site by site",
			Simp(Fwd(functions.NormalizeOnDef)),
			Funext(),
			BySets(inS, offP))
	})
	// A local map at a site of S, applied to a tensor that is a sum of the products of p and q, is the
	// sum of the products of q with p combined by the row of the matrix.
	mapCoefficientOnCut := ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀K:set(C). " +
			"∀p q:(C → (B → num → num) → A). " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"s ∈ S",
			"finite(K)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
			"∀i:C. ∀x:(B → num → num). p(i, x) ∈ R.carrier ∧ q(i, x) ∈ R.carrier",
			"∀x:(B → num → num). " +
				"    x ∈ «words»(J, T.labels) ⇒ " +
				"    T.coeff(x) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        K, " +
				"        λi:C. p(i, normalize_on(S, λk:num. 0, x)) * q(i, normalize_on(J ∖ S, λk:num. 0, x)))",
			"y ∈ «words»(J, site_map(R, s, L, M, T).labels)",
		},
		Conclusion: "site_map(R, s, L, M, T).coeff(y) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    K, " +
			"    λi:C. " +
			"        module_sum(R.add, " +
			"            R.zero, " +
			"            T.labels(s), " +
			"            λu:(num → num). M(y(s), u) * p(i, «update»(normalize_on(S, λk:num. 0, y), s, u))) * " +
			"        q(i, normalize_on(J ∖ S, λk:num. 0, y)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		K *Expr[Set[C]],
		p, q *Arrow2[C, Fun2[B, Nat, Nat], A],
		y *Arrow2[B, Nat, Nat],
		onT, active, inS, finiteK, entries, factorsIn, factorization, word Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)")
		readMap := SiteMapCoefficient.At(ops, J, T, s, L, M, y)
		eachTerm := a.Have(
			"with the label at s replaced by u, T's coefficient at y is a sum of products across the cut",
			Statement{
				Binders:    "∀u:(num → num).",
				Hypotheses: []string{"u ∈ T.labels(s)"},
				Conclusion: "T.coeff(«update»(y, s, u)) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    K, " +
					"    λi:C. " +
					"        p(i, «update»(normalize_on(S, λk:num. 0, y), s, u)) * " +
					"        q(i, normalize_on(J ∖ S, λk:num. 0, y)))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Nat]]("u")
				label := b.Assume()
				offRest := b.Have(
					"s lies outside J ∖ S",
					"s ∉ J ∖ S",
					BySets(inS))
				b.Show(
					"on S the word's part changes at s alone, and on J ∖ S it is unchanged",
					By(
						offRest,
						factorization.At(b.TermAs[Fun2[B, Nat, Nat]]("«update»(y, s, u)")),
						active,
						inS,
						word,
						label,
						onT,
						readMap,
						At(wordUpdate, S, b.TermAs[Set[B]]("J ∖ S"), s, u, y)))
			}))
		asRowSum := a.Have(
			"the mapped coefficient is the row of M at y(s) applied to those sums",
			"site_map(R, s, L, M, T).coeff(y) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    T.labels(s), "+
				"    λu:(num → num). "+
				"        M(y(s), u) * "+
				"        module_sum(R.add, "+
				"            R.zero, "+
				"            K, "+
				"            λi:C. "+
				"                p(i, «update»(normalize_on(S, λk:num. 0, y), s, u)) * "+
				"                q(i, normalize_on(J ∖ S, λk:num. 0, y))))",
			By(
				eachTerm,
				active,
				word,
				onT,
				readMap,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					labels,
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). M(y(s), u) * T.coeff(«update»(y, s, u))"),
					a.TermAs[Fun[Fun[Nat, Nat], A]](
						"λu:(num → num). "+
							"    M(y(s), u) * "+
							"    module_sum(R.add, "+
							"        R.zero, "+
							"        K, "+
							"        λi:C. "+
							"            p(i, «update»(normalize_on(S, λk:num. 0, y), s, u)) * "+
							"            q(i, normalize_on(J ∖ S, λk:num. 0, y)))"))))
		a.Show(
			"exchange the sum over the labels of s with the sum over K",
			By(
				R,
				finiteK,
				factorsIn,
				entries,
				asRowSum,
				onT,
				site_tensor.OnLabelsFinite.At(ops, J, T, s),
				comm_ring.ConvolutionInterchange.At(
					ops,
					labels,
					K,
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). M(y(s), u)"),
					a.TermAs[Fun2[Fun[Nat, Nat], C, A]](
						"λu:(num → num). λi:C. p(i, «update»(normalize_on(S, λk:num. 0, y), s, u))"),
					a.TermAs[Fun[C, A]]("λi:C. q(i, normalize_on(J ∖ S, λk:num. 0, y))"))))
	})
	// A local map at a site of S keeps a sum of products across S: its row combines the first factors.
	mapOnCut := ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀K:set(C).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"s ∈ S",
			"finite(K)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
			"site_cut_factorization(R, J, S, K, T)",
		},
		Conclusion: "site_cut_factorization(R, J, S, K, site_map(R, s, L, M, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		K *Expr[Set[C]],
		onT, active, inS, finiteK, entries, factors Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		p, q, products := a.Unpack2As[Fun2[C, Fun2[B, Nat, Nat], A], Fun2[C, Fun2[B, Nat, Nat], A]](
			a.Unfolded(factors, site_tensor.SiteCutFactorizationDef), "p", "q")
		a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
		a.Take(a.TermAs[Fun2[C, Fun2[B, Nat, Nat], A]](
			"λi:C. λx:(B → num → num). " +
				"    module_sum(R.add, R.zero, T.labels(s), λu:(num → num). M(x(s), u) * p(i, «update»(x, s, u)))"))
		a.Take(q)
		a.Show(
			"the row of M at s combines the first factors, and the second factors stay",
			SplitConjAll(
				Case(
					"the combined first factors lie in R",
					Derive(func(b *Argument) {
						b.FixAs[C]("i")
						b.FixAs[Fun2[B, Nat, Nat]]("x")
						b.Show(
							"a finite sum of products in R lies in R",
							By(
								comm_ring.MulIn.Read(R),
								entries,
								products,
								onT,
								site_tensor.OnLabelsFinite.At(ops, J, T, s),
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(
									b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
									b.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). M(x(s), u) * p(i, «update»(x, s, u))"))))
					})),
				Case(
					"the second factors lie in R",
					By(products)),
				Case(
					"their products with q sum to the mapped coefficients",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun2[B, Nat, Nat]]("x")
						word := b.Assume()
						b.Show(
							"on S the word keeps its label at s",
							By(
								R,
								finiteK,
								entries,
								active,
								inS,
								word,
								products,
								onT,
								At(mapCoefficientOnCut, ops, J, S, T, s, L, M, K, p, q, x),
								functions.NormalizeOnIn.At(S, b.TermAs[Fun[Nat, Nat]]("λk:num. 0"), x, s)))
					}))))
	})
	// Exchanging the two factors of every product exchanges the two sides of the cut.
	exchangeSides := ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀K:set(C).",
		Hypotheses: []string{
			"S ⊆ J",
			"site_cut_factorization(R, J, S, K, T)",
		},
		Conclusion: "site_cut_factorization(R, J, J ∖ S, K, T)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		K *Expr[Set[C]],
		cut, factors Fact,
	) {
		p, q, products := a.Unpack2As[Fun2[C, Fun2[B, Nat, Nat], A], Fun2[C, Fun2[B, Nat, Nat], A]](
			a.Unfolded(factors, site_tensor.SiteCutFactorizationDef), "p", "q")
		a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
		a.Take(q)
		a.Take(p)
		a.Show(
			"q now reads the side J ∖ S and p its complement S",
			SplitConj(
				Case(
					"the exchanged factors lie in R",
					By(products)),
				Case(
					"each product is the same in the other order",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[B, Nat, Nat]]("x")
						word := b.Assume()
						twice := b.Have(
							"the complement of J ∖ S in J is S",
							"J ∖ (J ∖ S) = S",
							BySets(cut))
						b.Show(
							"commute each product",
							By(
								comm_ring.MulCommOn.Read(R),
								twice,
								word,
								products,
								finite_sum.ModuleSumCongruence.At(
									b.TermAs[Op[A]]("R.add"),
									b.TermAs[A]("R.zero"),
									K,
									b.TermAs[Fun[C, A]](
										"λi:C. p(i, normalize_on(S, λk:num. 0, x)) * q(i, normalize_on(J ∖ S, λk:num. 0, x))"),
									b.TermAs[Fun[C, A]](
										"λi:C. q(i, normalize_on(J ∖ S, λk:num. 0, x)) * p(i, normalize_on(S, λk:num. 0, x))"))))
					}))))
	})
	// A local map at any site keeps a sum of products across S.
	mapPreserves := ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀K:set(C).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"S ⊆ J",
			"finite(K)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
			"site_cut_factorization(R, J, S, K, T)",
		},
		Conclusion: "site_cut_factorization(R, J, S, K, site_map(R, s, L, M, T))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		K *Expr[Set[C]],
		onT, active, cut, finiteK, entries, factors Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		rest := a.TermAs[Set[B]]("J ∖ S")
		a.Cases(a.TermAs[Bool]("s ∈ S"))
		a.When(
			"the map acts on the side S",
			func(b *Argument, inS Fact) {
				b.Show(
					"the first factors absorb it",
					By(R, finiteK, entries, factors, active, inS, cut, onT, At(mapOnCut, ops, J, S, T, s, L, M, K)))
			})
		a.Otherwise(
			"the map acts on the side J ∖ S: exchange the sides, map, and exchange back",
			func(b *Argument, offS Fact) {
				sides := b.Have(
					"s lies in J ∖ S, a part of J whose complement is S",
					"s ∈ J ∖ S ∧ J ∖ S ⊆ J ∧ J ∖ (J ∖ S) = S",
					BySets(active, offS, cut))
				exchanged := b.Have(
					"T is a sum of products across J ∖ S",
					"site_cut_factorization(R, J, J ∖ S, K, T)",
					By(R, cut, factors, At(exchangeSides, ops, J, S, T, K)))
				mapped := b.Have(
					"and so is the mapped tensor",
					"site_cut_factorization(R, J, J ∖ S, K, site_map(R, s, L, M, T))",
					By(R, finiteK, entries, exchanged, active, sides, onT, At(mapOnCut, ops, J, rest, T, s, L, M, K)))
				b.Show(
					"exchange the sides back",
					By(
						Normalized,
						R,
						sides,
						mapped,
						At(exchangeSides, ops, J, rest, b.TermAs[SiteTensor[A, B]]("site_map(R, s, L, M, T)"), K)))
			})
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		K *Expr[Set[C]],
		cut, finiteK, restriction, factors Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		chain := a.Unfolded(restriction, site_tensor.SiteRestrictionDef)
		step := a.Have(
			"a local map keeps a tensor on the sites that is a sum of products through K",
			Statement{
				Binders: "∀X Y:site_tensor(A, B).",
				Hypotheses: []string{
					"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
						"    s ∈ J ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)",
					"site_tensor_on(R, J, Y) ∧ site_cut_factorization(R, J, S, K, Y)",
				},
				Conclusion: "site_tensor_on(R, J, X) ∧ site_cut_factorization(R, J, S, K, X)",
			},
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				Y := b.FixAs[SiteTensor[A, B]]("Y")
				premises := b.Conjuncts(
					b.Assume(),
					"X is a local map of Y",
					"Y is on the sites",
					"Y is a sum of products through K")
				local, onY, factorsY := premises[0], premises[1], premises[2]
				s, L, M, mapData := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
					local, "s", "L", "M")
				data := b.Conjuncts(
					mapData,
					"s is a site of J",
					"L is finite",
					"M has entries in R",
					"X is the map of Y")
				b.Show(
					"substitute the map: it stays on the sites and keeps the sum of products",
					data[3].Rw(),
					By(
						finiteK,
						data[1],
						data[2],
						factorsY,
						data[0],
						cut,
						onY,
						site_tensor.MapOn.Read(R).At(J, s, L, M, Y),
						At(mapPreserves, ops, J, S, Y, s, L, M, K)))
			}))
		a.Show(
			"pass the property back along the chain of local maps from U to T",
			By(
				step,
				factors,
				chain,
				ReflexiveTransitiveClosureReflects.At(
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
						"λX Y:site_tensor(A, B). ∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
							"    s ∈ J ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"),
					a.TermAs[Set[SiteTensor[A, B]]](
						"λX:site_tensor(A, B). site_tensor_on(R, J, X) ∧ site_cut_factorization(R, J, S, K, X)"),
					T,
					U)))
	})
}

// CutFactorizationBoundsDiagonal — over a field, if the diagonal on a finite label set L is a sum
// over a finite K of products across a cut S of its sites with sites on both sides, then
// card(L) ≤ card(K). Read at the words that are u on S and v on J ∖ S, the factors give an L × K and
// a K × L matrix whose product is the identity on L.
var CutFactorizationBoundsDiagonal = cutFactorizationBoundsDiagonalThm{family.Add(registry.ProofEntry{
	Name: "CutFactorizationBoundsDiagonal",
	Key:  "prop_9b8ce74cdcfcd9a2",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀L K:set(num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"S ≠ ∅",
			"J ∖ S ≠ ∅",
			"finite(L)",
			"finite(K)",
			"site_cut_factorization(field_ring(F), J, S, K, site_diagonal(field_ring(F), J, L))",
		},
		Conclusion: "card(L) ≤ card(K)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "twoPart", Text: "λJ S:set(B). λu v:(num → num). λt:B. " +
				"    COND(t ∈ S, u, COND(t ∈ J, v, λk:num. 0))"},
			{Name: "constant", Text: "λS:set(B). λu:(num → num). λt:B. COND(t ∈ S, u, λk:num. 0)"},
		},
	}, proveCutFactorizationBoundsDiagonal),
})}

func proveCutFactorizationBoundsDiagonal(ctx *Script, headline string) *GoalStackNode {
	// The word that is u on S and v on J ∖ S is a word of the diagonal on L, whose coefficient there is
	// one exactly when u = v.
	twoPartWord := ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀J S:set(B). ∀a b:B. ∀L:set(num → num). ∀u v:(num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"a ∈ S",
			"b ∈ J ∖ S",
			"u ∈ L",
			"v ∈ L",
		},
		Conclusion: "«twoPart»(J, S, u, v) ∈ «words»(J, site_diagonal(R, J, L).labels) ∧ " +
			"site_diagonal(R, J, L).coeff(«twoPart»(J, S, u, v)) = COND(u = v, R.one, R.zero)",
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		J, S *Expr[Set[B]],
		a, b *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		u, v *Arrow[Nat, Nat],
		cut, inS, offS, uIn, vIn Fact,
	) {
		arg.Show(
			"the word reads u on S and v on J ∖ S",
			SplitConj(
				Case(
					"it reads a label of L on J and the default off J",
					Simp(
						Fwd(site_tensor.SiteDiagonalDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(cut, uIn, vIn)),
				Case(
					"its coefficient is one exactly when it is a constant word, that is when u = v",
					Derive(func(c *Argument) {
						constant := c.Have(
							"the word is constant on J exactly when u = v",
							"(∃h:(num → num). h ∈ L ∧ «twoPart»(J, S, u, v) = «constant»(J, h)) ⇔ u = v",
							Derive(func(d *Argument) {
								d.Iff()
								d.Forward(
									"a constant word reads one label at a ∈ S and at b ∈ J ∖ S",
									func(e *Argument, isConstant Fact) {
										_, labelled := e.UnpackAs[Fun[Nat, Nat]](isConstant, "h")
										parts := e.Conjuncts(
											labelled,
											"h is a label of L",
											"the word is the constant word h")
										readA := e.Have(
											"read the word at a",
											"(λt:B. COND(t ∈ S, u, COND(t ∈ J, v, λk:num. 0)))(a) = (λt:B. COND(t ∈ J, h, λk:num. 0))(a)",
											parts[1].CongrArg(e.Term("λword:(B → num → num). word(a)")),
											Basic())
										readB := e.Have(
											"and at b",
											"(λt:B. COND(t ∈ S, u, COND(t ∈ J, v, λk:num. 0)))(b) = (λt:B. COND(t ∈ J, h, λk:num. 0))(b)",
											parts[1].CongrArg(e.Term("λword:(B → num → num). word(b)")),
											Basic())
										e.Show(
											"u and v are both h",
											BySets(readA, readB, cut, inS, offS))
									})
								d.Backward(
									"for u = v the word is the constant word u",
									func(e *Argument, same Fact) {
										e.Take(u)
										e.Show(
											"u is a label, and the word reads u all over J",
											SplitConj(
												Case(
													"u is a label of L",
													By(uIn)),
												Case(
													"the word is the constant word u",
													Funext(),
													BySets(same, cut))))
									})
							}))
						c.Show(
							"the diagonal's coefficient is the indicator that its word is constant",
							Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
							constant.Rw(),
							Basic())
					}))))
	})
	// The two-part word is u on S and v on J ∖ S.
	twoPartSides := ctx.Lemma(
		"∀J S:set(B). ∀u v:(num → num). "+
			"    normalize_on(S, λk:num. 0, «twoPart»(J, S, u, v)) = «constant»(S, u) ∧ "+
			"    normalize_on(J ∖ S, λk:num. 0, «twoPart»(J, S, u, v)) = «constant»(J ∖ S, v)",
		func(a *Argument, J, S *Expr[Set[B]], u, v *Arrow[Nat, Nat]) {
			a.Show(
				"compare the words site by site",
				Simp(Fwd(functions.NormalizeOnDef)),
				Funext(),
				BySets())
		})
	return ctx.Theorem(headline, func(
		arg *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		L, K *Expr[Set[Fun[Nat, Nat]]],
		cut, nonemptyS, nonemptyRest, finiteL, finiteK, factors Fact,
	) {
		ops := arg.TermAs[RingOps[A]]("field_ring(F)")
		a, inS := arg.ObtainAs[B](
			"choose a site a of S",
			"∃a:B. a ∈ S",
			BySets(nonemptyS))
		b, offS := arg.ObtainAs[B](
			"and a site b of J ∖ S",
			"∃b:B. b ∈ J ∖ S",
			BySets(nonemptyRest))
		_, _, products := arg.Unpack2As[
			Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A],
			Fun2[Fun[Nat, Nat], Fun2[B, Nat, Nat], A],
		](arg.Unfolded(factors, site_tensor.SiteCutFactorizationDef), "p", "q")
		sides := arg.Conjuncts(
			products,
			"p and q take values in F",
			"the diagonal's coefficients are the sums of their products")
		atWords := arg.Have(
			"at the word that is u on S and v on J ∖ S the products "+
				"sum to the diagonal's coefficient, one exactly when u = v",
			Statement{
				Binders:    "∀u v:(num → num).",
				Hypotheses: []string{"u ∈ L", "v ∈ L"},
				Conclusion: "module_sum(field_ring(F).add, " +
					"    field_ring(F).zero, " +
					"    K, " +
					"    λk:(num → num). " +
					"        p(k, normalize_on(S, λi:num. 0, «twoPart»(J, S, u, v))) * " +
					"        q(k, normalize_on(J ∖ S, λi:num. 0, «twoPart»(J, S, u, v)))) = " +
					"COND(v = u, field_ring(F).one, field_ring(F).zero)",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Nat, Nat]]("u")
				v := c.FixAs[Fun[Nat, Nat]]("v")
				labels := c.Assume()
				c.Show(
					"read the diagonal's coefficient at that word",
					By(
						inS,
						offS,
						cut,
						labels,
						sides[1].At(c.TermAs[Fun2[B, Nat, Nat]]("«twoPart»(J, S, u, v)")),
						At(twoPartWord, ops, J, S, a, b, L, u, v)))
			}))
		identity := arg.Simplified(atWords, Fwd(twoPartSides))
		arg.Show(
			"the identity on L factors through K",
			By(
				field.RingOn.Read(F),
				F,
				finiteL,
				finiteK,
				identity,
				sides[0],
				field.FieldRingSubfield.Read(F),
				IdentityMatrixFactorBound.At(
					ops,
					arg.TermAs[Fun[A, A]]("F.inv"),
					L,
					K,
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"λu:(num → num). λk:(num → num). p(k, «constant»(S, u))"),
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"λk:(num → num). λv:(num → num). q(k, «constant»(J ∖ S, v))"))))
	})
}

// CutFactorizationSingleton — a tensor factors across a cut through a single index exactly when its
// coefficient at each of its words is one product, of a function of the word on the cut and a function
// of the word off it: a sum over one index is its one term.
var CutFactorizationSingleton = cutFactorizationSingletonThm{family.Add(registry.ProofEntry{
	Name: "CutFactorizationSingleton",
	Key:  "prop_6cddb3aa485f7647",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀i:C. ∀T:site_tensor(A, B).",
		Conclusion: "site_cut_factorization(R, J, S, {i}, T) ⇔ " +
			"∃p q:((B → num → num) → A). " +
			"    (∀x:(B → num → num). p(x) ∈ R.carrier ∧ q(x) ∈ R.carrier) ∧ " +
			"    (∀x:(B → num → num). " +
			"        x ∈ «Words»(J, T.labels) ⇒ T.coeff(x) = p(«left cut»(x)) * q(«right cut»(x)))",
		Abbrev: Abbrev{
			{Name: "left cut", Text: "λx:(B → num → num). normalize_on(S, λk:num. 0, x)"},
			{Name: "right cut", Text: "λx:(B → num → num). normalize_on(J ∖ S, λk:num. 0, x)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		i *Expr[C],
		T *Expr[SiteTensor[A, B]],
	) {
		single := a.TermAs[Set[C]]("{i}")
		sumOfOne := finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(R))
		a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
		a.Iff()
		a.Forward(
			"read both indexed factors at the one index",
			func(b *Argument, indexed Fact) {
				_, _, factorLaws := b.Unpack2As[Fun2[C, Fun2[B, Nat, Nat], A], Fun2[C, Fun2[B, Nat, Nat], A]](
					indexed, "indexedLeft", "indexedRight")
				b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λx:(B → num → num). indexedLeft(i, x)"))
				b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λx:(B → num → num). indexedRight(i, x)"))
				b.Show(
					"the factors at the index give the coefficient as one product",
					SplitConj(
						Case(
							"they lie in R",
							By(factorLaws)),
						Case(
							"a sum over one index is its term",
							Derive(func(c *Argument) {
								c.FixAs[Fun2[B, Nat, Nat]]("x")
								word := c.Assume()
								c.Show(
									"the term lies in R, and it is the sum",
									By(
										factorLaws,
										word,
										comm_ring.MulIn.Read(R),
										set_order.SubsetRefl.At(single),
										set_basic.InSing.At(i, i),
										sumOfOne.At(
											single,
											i,
											c.TermAs[Fun[C, A]](
												"λj:C. indexedLeft(j, «left cut»(x)) * indexedRight(j, «right cut»(x))"))))
							}))))
			})
		a.Backward(
			"read the two factors at every index",
			func(b *Argument, product Fact) {
				_, _, factorLaws := b.Unpack2As[Fun[Fun2[B, Nat, Nat], A], Fun[Fun2[B, Nat, Nat], A]](
					product, "left", "right")
				b.Take(b.TermAs[Fun2[C, Fun2[B, Nat, Nat], A]]("λj:C. λx:(B → num → num). left(x)"))
				b.Take(b.TermAs[Fun2[C, Fun2[B, Nat, Nat], A]]("λj:C. λx:(B → num → num). right(x)"))
				b.Show(
					"the sum over the one index is the product",
					SplitConj(
						Case(
							"they lie in R",
							By(factorLaws)),
						Case(
							"a sum over one index is its term",
							Derive(func(c *Argument) {
								c.FixAs[Fun2[B, Nat, Nat]]("x")
								word := c.Assume()
								c.Show(
									"the product lies in R, and it is the sum",
									By(
										factorLaws,
										word,
										comm_ring.MulIn.Read(R),
										set_order.SubsetRefl.At(single),
										set_basic.InSing.At(i, i),
										sumOfOne.At(
											single,
											i,
											c.TermAs[Fun[C, A]]("λj:C. left(«left cut»(x)) * right(«right cut»(x))"))))
							}))))
			})
	}),
})}
