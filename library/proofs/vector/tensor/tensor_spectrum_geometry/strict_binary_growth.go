package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
)

// binaryGrowthObstructsCut compares the number of labels available across the
// cut with the exponential number required by the binary diagonal powers.
func binaryGrowthObstructsCut(
	ctx *Script,
	cutProduct, rankOnePowers, binaryDiagonalPowers *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀V:site_tensor(A, B). ∀k:num.",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"S ≠ ∅",
			"J ∖ S ≠ ∅",
			"site_tensor_on(field_ring(F), J, V)",
			"∀n:num. " +
				"    0 < n ⇒ " +
				"    power_copies(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(2)), V, n, k)",
		},
		Conclusion: "¬site_cut_factorization(field_ring(F), J, S, {0}, V)",
		Abbrev: Abbrev{
			{Name: "large labels", Text: "number_labels(2 ^ suc(k))"},
			{Name: "small diagonal", Text: "site_diagonal(field_ring(F), J, number_labels(k))"},
			{Name: "large diagonal", Text: "site_diagonal(field_ring(F), J, «large labels»)"},
			{Name: "binary diagonal", Text: "site_diagonal(field_ring(F), J, number_labels(2))"},
			{Name: "source power", Text: "site_power(field_ring(F), V, suc(k))"},
			{Name: "binary power", Text: "site_power(field_ring(F), «binary diagonal», suc(k))"},
			{Name: "amplified source", Text: "site_product(field_ring(F), «small diagonal», «source power»)"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		V *Expr[SiteTensor[A, B]],
		k *Expr[Nat],
		finiteSites, cutContained, leftNonempty, rightNonempty, sourceOn, copyBound Fact,
	) {
		ringOn := field.RingOn.Read(F)
		contrary := a.SupposeNot()
		_, leftInCut := a.ObtainAs[B](
			"choose a site in the cut",
			"∃leftSite:B. leftSite ∈ S",
			BySets(leftNonempty),
			Named("leftSite"))
		sitesNonempty := a.Have(
			"the chosen cut site shows that J is not empty",
			"J ≠ ∅",
			BySets(leftInCut, cutContained))

		ring := a.TermAs[RingOps[A]]("field_ring(F)")
		n := a.TermAs[Nat]("suc(k)")
		powerSize := a.TermAs[Nat]("2 ^ suc(k)")
		smallLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(k)")
		largeLabels := a.TermAs[Set[Fun[Nat, Nat]]]("«large labels»")
		smallDiagonal := a.TermAs[SiteTensor[A, B]]("«small diagonal»")
		largeDiagonal := a.TermAs[SiteTensor[A, B]]("«large diagonal»")
		binaryDiagonal := a.TermAs[SiteTensor[A, B]]("«binary diagonal»")
		sourcePower := a.TermAs[SiteTensor[A, B]]("«source power»")
		binaryPower := a.TermAs[SiteTensor[A, B]]("«binary power»")
		amplified := a.TermAs[SiteTensor[A, B]]("«amplified source»")

		positive := a.Have(
			"use the first exponent larger than the copy count",
			"0 < suc(k)",
			ByArith())
		smallCard := a.Have(
			"the smaller label set has exactly k labels",
			"finite(number_labels(k)) ∧ card(number_labels(k)) = k",
			By(site_tensor.NumberLabelsCard.At(k)))
		largeCard := a.Have(
			"the larger label set has one label for each binary word of length suc(k)",
			"finite(«large labels») ∧ card(«large labels») = 2 ^ suc(k)",
			By(site_tensor.NumberLabelsCard.At(powerSize)))
		diagonalOn := a.Have(
			"the smaller diagonal is on the same sites",
			"site_tensor_on(field_ring(F), J, «small diagonal»)",
			By(
				finiteSites,
				smallCard,
				set_order.SubsetRefl.At(J),
				site_tensor.DiagonalOn.Read(ringOn).At(J, J, smallLabels)))
		powerOn := a.Have(
			"the chosen power stays on the same sites",
			"site_tensor_on(field_ring(F), J, «source power»)",
			By(sourceOn, SitePowerDef.At(ring, V, n), site_tensor.PowerOn.Read(ringOn).At(J, V, n)))
		diagonalFactors := a.Have(
			"the smaller diagonal has its label-indexed cut factorization",
			"site_cut_factorization(field_ring(F), J, S, number_labels(k), «small diagonal»)",
			By(
				ringOn,
				cutContained,
				sitesNonempty,
				smallCard,
				At(DiagonalFactorsAcrossCut.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					ring, J, S, smallLabels)))
		powerFactors := a.Have(
			"a positive power of a rank-one tensor is rank one across this cut",
			"site_cut_factorization(field_ring(F), J, S, {0}, «source power»)",
			By(
				ringOn,
				cutContained,
				sourceOn,
				contrary,
				At(ctx.AtTypeVars(rankOnePowers, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ring, J, S, V, k)))
		amplifiedFactors := a.Have(
			"multiplying by a rank-one factor keeps the same number of summands",
			"site_cut_factorization(field_ring(F), J, S, number_labels(k), «amplified source»)",
			By(
				ringOn,
				diagonalOn,
				powerOn,
				smallCard,
				diagonalFactors,
				powerFactors,
				At(
					ctx.AtTypeVars(
						cutProduct, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Fun[Nat, Nat]]()),
					ring,
					J,
					S,
					smallDiagonal,
					sourcePower,
					smallLabels)))

		toBinaryPower := a.Have(
			"the copy bound supplies the binary power from the amplified source",
			"site_restriction(field_ring(F), J, «binary power», «amplified source»)",
			By(positive, At(copyBound, n), PowerCopiesDef.At(ring, J, binaryDiagonal, V, n, k)))
		toLargeDiagonal := a.Have(
			"combine binary labels to obtain the large diagonal",
			"site_restriction(field_ring(F), J, «large diagonal», «binary power»)",
			By(
				ringOn,
				finiteSites,
				At(ctx.AtTypeVars(binaryDiagonalPowers, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ring, J, n)))
		toTarget := a.Have(
			"the restrictions together obtain the large diagonal from the amplified source",
			"site_restriction(field_ring(F), J, «large diagonal», «amplified source»)",
			By(
				toLargeDiagonal,
				toBinaryPower,
				site_tensor.RestrictionTrans.At(ring, J, largeDiagonal, binaryPower, amplified)))
		targetFactors := a.Have(
			"the restriction preserves the factor index set of the amplified source",
			"site_cut_factorization(field_ring(F), J, S, number_labels(k), «large diagonal»)",
			By(
				ringOn,
				cutContained,
				toTarget,
				smallCard,
				amplifiedFactors,
				At(
					RestrictionPreservesCutFactorization.Inst(
						TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Fun[Nat, Nat]]()),
					ring,
					J,
					S,
					largeDiagonal,
					amplified,
					smallLabels)))
		labelBound := a.Have(
			"the cut identity of the large diagonal requires at least as many factors as labels",
			"card(«large labels») ≤ card(number_labels(k))",
			By(
				F,
				cutContained,
				leftNonempty,
				rightNonempty,
				largeCard,
				smallCard,
				targetFactors,
				At(
					CutFactorizationBoundsDiagonal.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					a.TermAs[FieldOps[A]]("F"),
					J,
					S,
					largeLabels,
					smallLabels)))

		a.Show(
			"the large diagonal has more labels than the available factors",
			ByArith(Normalized, labelBound, smallCard, largeCard, At(nat_order.LessThanPowTwoSelf, n)))
	})
}

// numberedDiagonalsMultiply compares the two finite label sets of the product
// diagonal. Pairing two labels is a bijection from their Cartesian product.
func numberedDiagonalsMultiply(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀m n:num.",
		Hypotheses: []string{"finite(J)", "0 < m", "0 < n"},
		Conclusion: "site_restriction(R, J, «numbered product», «product») ∧ " +
			"site_restriction(R, J, «product», «numbered product»)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{label_pair(u, v) | u, v | u ∈ number_labels(m) ∧ v ∈ number_labels(n)}"},
			{Name: "numbered product", Text: "site_diagonal(R, J, number_labels(m * n))"},
			{Name: "product", Text: "site_product(R, " +
				"    site_diagonal(R, J, number_labels(m)), " +
				"    site_diagonal(R, J, number_labels(n)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		m, n *Expr[Nat],
		finiteSites, leftPositive, rightPositive Fact,
	) {
		left := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
		right := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)")
		size := a.TermAs[Nat]("m * n")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m * n)")
		pairs := a.TermAs[Set[Fun[Nat, Nat]]]("«pairs»")
		pairCount := a.Have(
			"the paired labels are finite and have the product cardinality",
			"finite(«pairs») ∧ card(«pairs») = m * n",
			By(
				site_tensor.NumberLabelsCard.At(m),
				site_tensor.NumberLabelsCard.At(n),
				site_tensor.LabelPairsCard.At(left, right),
				finite_set.FiniteProductDependent.At(
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]]("label_pair"),
					left, a.TermAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Nat]]]]("λu:(num → num). number_labels(n)"))))
		numberedCount := site_tensor.NumberLabelsCard.At(size)
		nonempty := a.Have(
			"both diagonals have a positive number of labels",
			"«pairs» ≠ ∅ ∧ number_labels(m * n) ≠ ∅",
			ByArith(
				leftPositive,
				rightPositive,
				pairCount,
				numberedCount,
				cardinality.CardEqZero.At(pairs),
				cardinality.CardEqZero.At(labels)))
		diagonalProduct := a.Have(
			"the tensor product is the diagonal on paired labels",
			"«product» = site_diagonal(R, J, «pairs»)",
			By(site_tensor.DiagonalProduct.Read(R).At(J, left, right)))
		a.Show(
			"each label set is finite, nonempty and has the same size as the other",
			diagonalProduct.Rw(),
			ByArith(
				finiteSites,
				nonempty,
				pairCount,
				numberedCount,
				set_order.SubsetRefl.At(J),
				site_tensor.DiagonalBelow.Read(R).At(J, J, pairs, labels),
				site_tensor.DiagonalBelow.Read(R).At(J, J, labels, pairs)))
	})
}

func binaryDiagonalPowerRestriction(ctx *Script, multiplyDiagonals *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀n:num.",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "site_restriction(R, J, «exponential diagonal»(n), «binary powers»(n))",
		Abbrev: Abbrev{
			{Name: "binary", Text: "site_diagonal(R, J, number_labels(2))"},
			{Name: "exponential diagonal", Text: "λj:num. site_diagonal(R, J, number_labels(2 ^ j))"},
			{Name: "binary powers", Text: "λj:num. site_power(R, «binary», j)"},
			{Name: "zero label", Text: "λk:num. 0"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		n *Expr[Nat],
		finiteSites Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		binary := a.TermAs[SiteTensor[A, B]]("«binary»")
		two := a.TermAs[Nat]("2")
		a.Induct(n)
		a.Base(
			"the zeroth binary power is the unit, which has one label",
			func(b *Argument) {
				labels := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(1)")
				unitLabels := b.TermAs[Set[Fun[Nat, Nat]]]("{«zero label»}")
				numberedCount := site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("1"))
				nonempty := b.Have(
					"the label set at exponent zero is nonempty",
					"number_labels(1) ≠ ∅",
					ByArith(numberedCount, cardinality.CardEqZero.At(labels)))
				b.Show(
					"restrict between the two diagonals with one label",
					Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.NatPow)),
					ByArith(
						Normalized,
						finiteSites,
						nonempty,
						numberedCount,
						set_order.SubsetRefl.At(J),
						site_tensor.UnitDiagonal.At(ring, J),
						finite_set.FiniteSing.At(b.TermAs[Fun[Nat, Nat]]("«zero label»")),
						cardinality.CardSing.At(b.TermAs[Fun[Nat, Nat]]("«zero label»")),
						site_tensor.DiagonalBelow.Read(R).At(J, J, labels, unitLabels)))
			})
		a.Step(
			"one more binary factor doubles the number of diagonal labels",
			func(b *Argument, preceding Fact) {
				precedingSize := b.TermAs[Nat]("2 ^ n")
				fromDiagonal := b.TermAs[SiteTensor[A, B]]("«exponential diagonal»(n)")
				fromPower := b.TermAs[SiteTensor[A, B]]("«binary powers»(n)")
				doubledDiagonal := b.TermAs[SiteTensor[A, B]]("«exponential diagonal»(suc(n))")
				productWithDiagonal := b.TermAs[SiteTensor[A, B]](
					"site_product(R, «binary», «exponential diagonal»(n))")
				productWithPower := b.TermAs[SiteTensor[A, B]]("site_product(R, «binary», «binary powers»(n))")
				refl := b.Have(
					"the binary diagonal restricts to itself",
					"site_restriction(R, J, «binary», «binary»)",
					By(
						finiteSites,
						set_order.SubsetRefl.At(J),
						site_tensor.NumberLabelsCard.At(two),
						site_tensor.DiagonalOn.Read(R).At(J, J, b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")),
						site_tensor.RestrictionRefl.At(ring, J, binary)))
				positiveSize := b.Have(
					"a binary label set has positive size at every exponent",
					"0 < 2 ^ n",
					ByArith(At(nat_order.LessThanPowTwoSelf, n)))
				doubleSize := b.Have(
					"multiplying by two gives the next binary label count",
					"2 ^ suc(n) = 2 * (2 ^ n)",
					Simp(Fwd(nat_arith.NatPow)),
					ByArith())
				diagonalStep := b.Have(
					"the doubled diagonal restricts from the product of the two diagonals",
					"site_restriction(R, "+
						"    J, "+
						"    «exponential diagonal»(suc(n)), "+
						"    site_product(R, «binary», «exponential diagonal»(n)))",
					ByArith(
						Normalized,
						R,
						finiteSites,
						positiveSize,
						doubleSize,
						At(ctx.AtTypeVars(multiplyDiagonals, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ring, J, two, precedingSize)))
				productStep := b.Have(
					"the preceding restriction acts on the second tensor factor",
					"site_restriction(R, "+
						"    J, "+
						"    site_product(R, «binary», «exponential diagonal»(n)), "+
						"    site_product(R, «binary», «binary powers»(n)))",
					By(
						R,
						preceding,
						refl,
						ProductPreservesBothRestrictions.At(ring, J, binary, binary, fromDiagonal, fromPower)))
				powerStep := b.Have(
					"the new power is the product by one binary diagonal",
					"«binary powers»(suc(n)) = site_product(R, «binary», «binary powers»(n))",
					Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
					Basic())
				b.Show(
					"compose the two restrictions and identify the new power",
					By(
						diagonalStep,
						productStep,
						powerStep,
						site_tensor.RestrictionTrans.At(ring, J, doubledDiagonal, productWithDiagonal, productWithPower)))
			})
	})
}

func normalizedWordComponents(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀y:(B → num → num).",
		Conclusion: "«even»(«on cut»(y)) = «on cut»(«even»(y)) ∧ «odd»(«on cut»(y)) = «on cut»(«odd»(y))",
		Abbrev: Abbrev{
			{Name: "on cut", Text: "λx:(B → num → num). normalize_on(S, λk:num. 0, x)"},
			{Name: "even", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k)"},
			{Name: "odd", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k + 1)"},
		},
	}, func(a *Argument, S *Expr[Set[B]], y *Arrow2[B, Nat, Nat]) {
		a.Show(
			"normalizing a word by zero padding commutes with taking either projection",
			Simp(Fwd(functions.NormalizeOnDef)),
			BySets())
	})
}

func admissibleWordsFromCoordinates(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "∀s:B. y(s) ∈ T.labels(s)"},
		Conclusion: "y ∈ indexed_functions(J, λt:B. λk:num. 0, T.labels)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		y *Arrow2[B, Nat, Nat],
		onSites, usesLabels Fact,
	) {
		padded := a.Have(
			"every coordinate off the active sites is forced to be zero",
			"∀s:B. s ∉ J ⇒ y(s) = λk:num. 0",
			Derive(func(b *Argument) {
				s := b.FixAs[B]()
				inactive := b.Assume()
				b.Show(
					"outside the active sites the label set is the zero singleton",
					BySets(inactive, onSites, At(usesLabels, s), site_tensor.OnOutside.At(R, J, T, s)))
			}))
		a.Show(
			"the labels on J and the zero padding describe a valid word",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(usesLabels, padded))
	})
}

// splitProductWord reads a word of a tensor product as the pairing of two component words, its even
// half a word of the first factor and its odd half one of the second, with the product's coefficient
// the product of the factors' coefficients there.
func splitProductWord(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀y:(B → num → num).",
		Hypotheses: []string{"∀s:B. y(s) ∈ site_product(R, T, U).labels(s)"},
		Conclusion: "(∀s:B. «even»(y)(s) ∈ T.labels(s)) ∧ " +
			"(∀s:B. «odd»(y)(s) ∈ U.labels(s)) ∧ " +
			"(λs:B. label_pair(«even»(y)(s), «odd»(y)(s))) = y ∧ " +
			"site_product(R, T, U).coeff(y) = T.coeff(«even»(y)) * U.coeff(«odd»(y))",
		Abbrev: Abbrev{
			{Name: "even", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k)"},
			{Name: "odd", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k + 1)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T, U *Expr[SiteTensor[A, B]],
		y *Arrow[B, Fun[Nat, Nat]],
		productLabels Fact,
	) {
		halves := a.Have(
			"at each site the label pairs its even half, a label of T, with its odd half, a label of U",
			"∀s:B. "+
				"    «even»(y)(s) ∈ T.labels(s) ∧ "+
				"    «odd»(y)(s) ∈ U.labels(s) ∧ "+
				"    label_pair(«even»(y)(s), «odd»(y)(s)) = y(s)",
			a.ForEach(func(s *Expr[B]) Action {
				return By(productLabels.At(s), ProductLabelHalves.At(R, T, U, s, y.Apply(s)))
			}))
		a.Show(
			"so the halves are the two component words, and the product's coefficient is the product of theirs",
			Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteCoeffDef)),
			By(halves))
	})
}

// productWithRankOneCut groups the two tensor factors separately on each side
// of the cut, leaving the finite factor index set unchanged.
func productWithRankOneCut(
	ctx *Script,
	splitWord, admissibleWords, normalizedParts *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀T V:site_tensor(A, B). ∀K:set(C).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, V)",
			"finite(K)",
			"site_cut_factorization(R, J, S, K, T)",
			"site_cut_factorization(R, J, S, {0}, V)",
		},
		Conclusion: "site_cut_factorization(R, J, S, K, site_product(R, T, V))",
		Abbrev: Abbrev{
			{Name: "even", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k)"},
			{Name: "odd", Text: "λx:(B → num → num). λs:B. λk:num. x(s, 2 * k + 1)"},
			{Name: "left cut", Text: "λx:(B → num → num). normalize_on(S, λk:num. 0, x)"},
			{Name: "right cut", Text: "λx:(B → num → num). normalize_on(J ∖ S, λk:num. 0, x)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T, V *Expr[SiteTensor[A, B]],
		K *Expr[Set[C]],
		firstOn, secondOn, finiteFactors, firstFactorization, secondFactorization Fact,
	) {
		_, _, finiteFactorsLaw := a.Unpack2As[Fun2[C, Fun2[B, Nat, Nat], A], Fun2[C, Fun2[B, Nat, Nat], A]](
			a.Unfolded(firstFactorization, site_tensor.SiteCutFactorizationDef), "firstLeft", "firstRight")
		_, _, rankOneLaw := a.Unpack2As[Fun[Fun2[B, Nat, Nat], A], Fun[Fun2[B, Nat, Nat], A]](
			a.Simplified(
				secondFactorization,
				Fwd(CutFactorizationSingleton.Inst(
					TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Nat]()))),
			"secondLeft",
			"secondRight")
		firstFactorProperties := a.Conjuncts(
			finiteFactorsLaw,
			"both first factors are in the coefficient ring",
			"the first coefficient is the sum of cut products")
		firstCarrier, firstExpansion := firstFactorProperties[0], firstFactorProperties[1]
		secondFactorProperties := a.Conjuncts(
			rankOneLaw,
			"the second left factor is in the coefficient ring",
			"the second right factor is in the coefficient ring",
			"the second coefficient is one cut product")
		secondLeftIn, secondRightIn, secondExpansion :=
			secondFactorProperties[0], secondFactorProperties[1], secondFactorProperties[2]

		_, leftWitness := a.LetAs[Fun2[C, Fun2[B, Nat, Nat], A]](
			"productLeft", "λk:C. λx:(B → num → num). firstLeft(k, «even»(x)) * secondLeft(«odd»(x))")
		_, rightWitness := a.LetAs[Fun2[C, Fun2[B, Nat, Nat], A]](
			"productRight", "λk:C. λx:(B → num → num). firstRight(k, «even»(x)) * secondRight(«odd»(x))")
		ringTerm := a.TermAs[RingOps[A]]("R")
		product := a.TermAs[SiteTensor[A, B]]("site_product(R, T, V)")
		onProduct := a.Have(
			"both factors and their product are tensors on the same sites",
			"site_tensor_on(R, J, site_product(R, T, V))",
			By(firstOn, secondOn, site_tensor.ProductOn.Read(R).At(J, T, V)))
		a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
		a.Take(a.TermAs[Fun2[C, Fun2[B, Nat, Nat], A]]("productLeft"))
		a.Take(a.TermAs[Fun2[C, Fun2[B, Nat, Nat], A]]("productRight"))
		a.Show(
			"the products of the factors' parts factor the product through K",
			SplitConj(
				Case(
					"the new operands on both sides are products of operands in the ring, so in the ring",
					leftWitness.Rw(),
					rightWitness.Rw(),
					By(firstCarrier, secondLeftIn, secondRightIn, comm_ring.MulIn.Read(R))),
				Case(
					"the new factorization gives the coefficient of every admissible product word",
					Derive(func(b *Argument) {
						word := b.FixAs[Fun2[B, Nat, Nat]]("word")
						wordAllowed := b.Assume()
						labelAtEverySite := b.Have(
							"a valid product word selects one product label at every site",
							"∀s:B. word(s) ∈ site_product(R, T, V).labels(s)",
							Derive(func(c *Argument) {
								site := c.FixAs[B]()
								c.Show(
									"read the chosen product label",
									By(
										onProduct,
										wordAllowed,
										At(WordLabelAtSite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ringTerm, J, product, word, site)))
							}))
						split := b.Have(
							"the projections select two component words and factor the product coefficient",
							"(∀s:B. «even»(word)(s) ∈ T.labels(s)) ∧ "+
								"(∀s:B. «odd»(word)(s) ∈ V.labels(s)) ∧ "+
								"(λs:B. label_pair(«even»(word)(s), «odd»(word)(s))) = word ∧ "+
								"site_product(R, T, V).coeff(word) = T.coeff(«even»(word)) * V.coeff(«odd»(word))",
							By(
								labelAtEverySite,
								At(ctx.AtTypeVars(splitWord,
									TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringTerm, T, V, word)))
						even := b.TermAs[Fun2[B, Nat, Nat]]("«even»(word)")
						odd := b.TermAs[Fun2[B, Nat, Nat]]("«odd»(word)")
						validWords := b.Have(
							"both component words are admissible on the active site set",
							"«even»(word) ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ∧ "+
								"«odd»(word) ∈ indexed_functions(J, λs:B. λk:num. 0, V.labels)",
							By(
								firstOn,
								secondOn,
								split,
								At(
									ctx.AtTypeVars(admissibleWords, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ringTerm,
									J,
									T,
									even),
								At(
									ctx.AtTypeVars(admissibleWords, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ringTerm,
									J,
									V,
									odd)))
						_, firstSummand := b.LetAs[Fun[C, A]]("firstSummand",
							"λk:C. firstLeft(k, «left cut»(«even»(word))) * firstRight(k, «right cut»(«even»(word)))")
						_, newSummand := b.LetAs[Fun[C, A]]("newSummand",
							"λk:C. productLeft(k, «left cut»(word)) * productRight(k, «right cut»(word))")
						_, distributedSummand := b.LetAs[Fun[C, A]]("distributedSummand",
							"λk:C. firstSummand(k) * V.coeff(«odd»(word))")
						firstCoeff := b.Have(
							"expand the first coefficient as its original indexed sum",
							"T.coeff(«even»(word)) = module_sum(R.add, R.zero, K, firstSummand)",
							By(firstSummand, validWords, At(firstExpansion, even)))
						secondCoeff := b.Have(
							"read the second coefficient as its rank-one product",
							"V.coeff(«odd»(word)) = "+
								"secondLeft(«left cut»(«odd»(word))) * secondRight(«right cut»(«odd»(word)))",
							By(validWords, At(secondExpansion, odd)))
						summandInRing := b.Have(
							"every first summand belongs to the coefficient ring",
							"∀k:C. k ∈ K ⇒ firstSummand(k) ∈ R.carrier",
							Derive(func(c *Argument) {
								i := c.FixAs[C]()
								c.Assume()
								c.Show(
									"both factors of this summand belong to the ring",
									firstSummand.Rw(),
									By(
										At(firstCarrier, i,
											c.TermAs[Fun2[B, Nat, Nat]]("«left cut»(«even»(word))")),
										At(firstCarrier, i, c.TermAs[Fun2[B, Nat, Nat]]("«right cut»(«even»(word))")),
										comm_ring.MulIn.Read(R)))
							}))
						secondInRing := b.Have(
							"the second coefficient belongs to the coefficient ring",
							"V.coeff(«odd»(word)) ∈ R.carrier",
							By(secondOn, site_tensor.OnCoeffIn.Read(R).At(J, V, odd)))
						distribute := b.Have(
							"multiply the first sum term by term by the second coefficient",
							"module_sum(R.add, R.zero, K, firstSummand) * V.coeff(«odd»(word)) = "+
								"module_sum(R.add, R.zero, K, distributedSummand)",
							By(
								finiteFactors,
								summandInRing,
								secondInRing,
								distributedSummand,
								At(ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)), K,
									b.TermAs[A]("V.coeff(«odd»(word))"), b.TermAs[Fun[C, A]]("firstSummand"))))
						pointwise := b.Have(
							"each distributed summand multiplies the left and right factors separately",
							"∀k:C. k ∈ K ⇒ distributedSummand(k) = newSummand(k)",
							Derive(func(c *Argument) {
								index := c.FixAs[C]("index")
								c.Assume()
								parts := ctx.AtTypeVars(normalizedParts, TypeBinder.BindB[B]())
								interchange := c.Have(
									"commute the middle operands in the coefficient ring",
									"(firstLeft(index, «left cut»(«even»(word))) * firstRight(index, «right cut»(«even»(word)))) * "+
										"(secondLeft(«left cut»(«odd»(word))) * secondRight(«right cut»(«odd»(word)))) = "+
										"(firstLeft(index, «left cut»(«even»(word))) * secondLeft(«left cut»(«odd»(word)))) * "+
										"(firstRight(index, «right cut»(«even»(word))) * secondRight(«right cut»(«odd»(word))))",
									By(
										At(firstCarrier, index, c.TermAs[Fun2[B, Nat, Nat]]("«left cut»(«even»(word))")),
										At(firstCarrier, index, c.TermAs[Fun2[B, Nat, Nat]]("«right cut»(«even»(word))")),
										At(secondLeftIn, c.TermAs[Fun2[B, Nat, Nat]]("«left cut»(«odd»(word))")),
										At(secondRightIn, c.TermAs[Fun2[B, Nat, Nat]]("«right cut»(«odd»(word))")),
										comm_monoid.InterchangeOn.Read(comm_ring.MulMonoidOn.Read(R))))
								cutProjections := c.Conjuncts(
									At(parts, S, word),
									"the even projection commutes with normalization on the cut",
									"the odd projection commutes with normalization on the cut")
								evenCut, oddCut := cutProjections[0], cutProjections[1]
								complementProjections := c.Conjuncts(
									At(parts, c.TermAs[Set[B]]("J ∖ S"), word),
									"the even projection commutes with normalization on the complement",
									"the odd projection commutes with normalization on the complement")
								evenComplement, oddComplement := complementProjections[0], complementProjections[1]
								c.Show(
									"project the normalized words and compare the two products",
									Simp(
										Fwd(distributedSummand),
										Fwd(newSummand),
										Fwd(firstSummand),
										Fwd(secondCoeff),
										Fwd(leftWitness),
										Fwd(rightWitness),
										Fwd(evenCut),
										Fwd(oddCut),
										Fwd(evenComplement),
										Fwd(oddComplement)),
									By(interchange))
							}))
						sameSum := b.Have(
							"the two indexed sums have equal summands",
							"module_sum(R.add, R.zero, K, distributedSummand) = module_sum(R.add, R.zero, K, newSummand)",
							By(
								pointwise,
								finite_sum.ModuleSumCongruence.At(b.TermAs[Op[A]]("R.add"), b.TermAs[A]("R.zero"), K,
									b.TermAs[Fun[C, A]]("distributedSummand"), b.TermAs[Fun[C, A]]("newSummand"))))
						b.Show(
							"the coefficient equals the sum of the new cut products",
							By(split, firstCoeff, distribute, sameSum, newSummand))
					}))))
	})
}

func rankOnePowersAcrossCut(ctx *Script, productCut *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀n:num.",
		Hypotheses: []string{
			"S ⊆ J",
			"site_tensor_on(R, J, T)",
			"site_cut_factorization(R, J, S, {0}, T)",
		},
		Conclusion: "site_cut_factorization(R, J, S, {0}, «powers»(suc(n)))",
		Abbrev: Abbrev{
			{Name: "powers", Text: "λn:num. site_power(R, T, n)"},
			{Name: "with unit", Text: "site_product(R, T, site_unit(R))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		n *Expr[Nat],
		cutContained, sourceOn, inputRankOne Fact,
	) {
		ringTerm := a.TermAs[RingOps[A]]("R")
		indices := a.TermAs[Set[Nat]]("{0}")
		finiteIndices := finite_set.FiniteSing.At(a.TermAs[Nat]("0"))

		a.Induct(n)
		a.Base(
			"a first power differs from the input only by a product with the unit",
			func(b *Argument) {
				firstPower := b.TermAs[SiteTensor[A, B]]("«powers»(suc(0))")
				firstEquation := b.Have(
					"the first power is the tensor product with the unit",
					"«powers»(suc(0)) = «with unit»",
					Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
					Basic())
				unitComparison := b.Have(
					"the first power is a restriction of the input",
					"site_restriction(R, J, «powers»(suc(0)), T)",
					By(
						Normalized,
						R,
						sourceOn,
						firstEquation,
						At(ProductUnitUpToRestriction.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ringTerm, J, T)))
				b.Show(
					"restriction keeps the factorization through one index",
					By(
						R,
						cutContained,
						finiteIndices,
						unitComparison,
						inputRankOne,
						At(
							RestrictionPreservesCutFactorization.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Nat]()),
							ringTerm,
							J,
							S,
							firstPower,
							T,
							indices)))
			})
		a.Step(
			"multiply the first factor by the preceding rank-one power",
			func(b *Argument, previousRankOne Fact) {
				previous := b.TermAs[SiteTensor[A, B]]("«powers»(suc(n))")
				exponent := b.TermAs[Nat]("suc(n)")
				previousOn := b.Have(
					"the preceding power is a tensor on J",
					"site_tensor_on(R, J, «powers»(suc(n)))",
					By(
						sourceOn,
						SitePowerDef.At(ringTerm, T, exponent),
						site_tensor.PowerOn.Read(R).At(J, T, exponent)))
				productRankOne := b.Have(
					"the product of the two rank-one factors is rank one",
					"site_cut_factorization(R, J, S, {0}, site_product(R, T, «powers»(suc(n))))",
					By(
						R,
						sourceOn,
						previousOn,
						finiteIndices,
						inputRankOne,
						previousRankOne,
						At(ctx.AtTypeVars(productCut,
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Nat]()),
							ringTerm, J, S, T, previous, indices)))
				nextEquation := b.Have(
					"the next power is this product",
					"«powers»(suc(suc(n))) = site_product(R, T, «powers»(suc(n)))",
					Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
					Basic())
				b.Show(
					"substitute the successor power",
					nextEquation.Rw(),
					By(productRankOne))
			})
	})
}

func proveStrictBinaryGrowthObstructsCut(ctx *Script) *GoalStackNode {
	cutProduct := productWithRankOneCut(
		ctx,
		splitProductWord(ctx),
		admissibleWordsFromCoordinates(ctx),
		normalizedWordComponents(ctx))
	rankOnePowers := rankOnePowersAcrossCut(ctx, cutProduct)
	binaryDiagonalPowers := binaryDiagonalPowerRestriction(ctx, numberedDiagonalsMultiply(ctx))
	return binaryGrowthObstructsCut(ctx, cutProduct, rankOnePowers, binaryDiagonalPowers)
}
