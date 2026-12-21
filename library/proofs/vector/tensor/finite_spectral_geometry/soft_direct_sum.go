package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// SoftDirectSum — the price of a direct sum on a part S of the sites is set by the binary width w of
// S: at positive width, log F(T ⊕ U) is w times the logarithm of the sum of the normalized prices
// exp(log F(T) / w) and exp(log F(U) / w), and at zero width each nonzero input has price one. At
// positive width the w-th powers of the binomial terms of the normalized prices bound the powered sum
// from below one by one and from above together, and the binomial row squeeze pins the normalized
// price of the sum down; at zero width a nonzero tensor sits between the unit and a diagonal of
// price one.
var SoftDirectSum = softDirectSumThm{family.Add(registry.ProofEntry{
	Name: "SoftDirectSum",
	Key:  "prop_e3508917eb71818c",
	Reading: "At positive local width the logarithmic price of a direct sum is the width-scaled " +
		"logarithm of the sum of the normalized prices. At zero width both nonzero inputs have price one.",

	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀S:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀w:real.",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
			"S ⊆ J",
			"S ≠ ∅",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"site_nonzero(R, T)",
			"site_nonzero(R, U)",
			"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(real_of_num(2))",
		},
		Conclusion: "(&0 < w ⇒ " +
			"    log(F(site_direct_sum(R, S, T, U))) = w * log(exp(log(F(T)) / w) + exp(log(F(U)) / w))) ∧ " +
			"(w = &0 ⇒ F(T) = &1 ∧ F(U) = &1)",
		Abbrev: Abbrev{
			{Name: "normalized price", Text: "λp w:real. exp(log(p) / w)"},
			{Name: "powered sum", Text: "λR:ring_ops(A). λS:set(B). λT U:site_tensor(A,B). λn:num. " +
				"    site_power(R, site_direct_sum(R, S, T, U), n)"},
			{Name: "binomial term", Text: "λa b:real. λn k:num. " +
				"    &binomial(n,k) * real_pow(a,k) * real_pow(b,n-k)"},
			{Name: "binomial block", Text: "λR:ring_ops(A). λS:set(B). λT U:site_tensor(A,B). λn k:num. " +
				"    site_product(R,site_diagonal(R,S,number_labels(binomial(n,k))),site_product( " +
				"            R,site_power(R,T,k),site_power(R,U,n-k)))"},
			{Name: "word count", Text: "λS:set(B). λT:site_tensor(A, B). " +
				"    card(indexed_functions(S, λs:B. λk:num. 0, T.labels))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// At zero width a nonzero tensor on S has price one: it costs at least the unit, and it
			// restricts from the diagonal counting its words, whose price is that count to the power zero.
			zeroWidthPrice := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀J S:set(B). ∀F:(site_tensor(A, B) → real). ∀T:site_tensor(A, B).",
				Hypotheses: []string{
					"∃D:field_on(A). R = field_ring(D)",
					"finite(J)",
					"asymptotic_spectrum(R, J, F)",
					"S ⊆ J",
					"S ≠ ∅",
					"site_tensor_on(R, S, T)",
					"site_nonzero(R, T)",
					"log(F(site_diagonal(R, S, number_labels(2)))) / log(&2) = &0",
				},
				Conclusion: "F(T) = &1",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					T *Expr[SiteTensor[A, B]],
					fieldExists, finiteJ, spectral, inside, nonempty, onS, nonzero, widthZero Fact,
				) {
					nonemptyJ := a.Have(
						"J is nonempty",
						"J ≠ ∅",
						BySets(inside, nonempty))
					onJ := a.Have(
						"T lies on J",
						"site_tensor_on(R, J, T)",
						By(finiteJ, inside, onS, site_tensor.OnMono.At(R, S, J, T)))
					atLeastOne := a.Have(
						"a nonzero tensor costs at least one",
						"&1 ≤ F(T)",
						By(fieldExists, nonemptyJ, spectral, onJ, nonzero, At(SpectralNonzeroAtLeastOne, R, J, F, T)))
					commutative := a.Have(
						"the field makes R a commutative ring",
						"comm_ring_on(R)",
						Derive(func(a *Argument) {
							D, presentation := a.UnpackAs[field.FieldOps[A]](fieldExists, "D")
							a.Show(
								"the ring of a field is commutative",
								By(Normalized, presentation, field.RingOn.At(D)))
						}))
					words := a.TermAs[Set[Fun2[B, Nat, Nat]]]("indexed_functions(S, λs:B. λk:num. 0, T.labels)")
					count := a.TermAs[Nat]("«word count»(S, T)")
					labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(«word count»(S, T))")
					diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(«word count»(S, T)))")
					wordsFinite := a.Have(
						"T has finitely many words on S",
						"finite(indexed_functions(S, λs:B. λk:num. 0, T.labels))",
						By(
							onS,
							site_tensor.OnFinite.At(R, S, T),
							At(site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, S, T),
							indexed_functions.IndexedFunctionsFinite.At(
								S,
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
								a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"))))
					v, survives := a.ObtainAs[Fun2[B, Nat, Nat]](
						"some coefficient of T is nonzero",
						"∃v:(B → num → num). T.coeff(v) ≠ R.zero",
						By(nonzero, site_tensor.SiteNonzeroDef.At(R, T)))
					wordsNonempty := a.Have(
						"a word with a nonzero coefficient is a word of T, so T has one",
						"indexed_functions(S, λs:B. λk:num. 0, T.labels) ≠ ∅",
						Derive(func(a *Argument) {
							isWord := a.Have(
								"v is a word of T",
								"v ∈ indexed_functions(S, λs:B. λk:num. 0, T.labels)",
								By(onS, survives, site_tensor.OnOffChoiceZero.At(R, S, T, v)))
							a.Show(
								"the empty set has no member",
								By(Normalized, isWord, set_basic.NotInEmpty.At(v)))
						}))
					labelCount := a.Have(
						"the counting labels are as many as the words",
						"finite(number_labels(«word count»(S, T))) ∧ "+
							"card(number_labels(«word count»(S, T))) = «word count»(S, T)",
						By(site_tensor.NumberLabelsCard.At(count)))
					labelsNonempty := a.Have(
						"so there is a counting label",
						"number_labels(«word count»(S, T)) ≠ ∅",
						By(
							labelCount,
							wordsFinite,
							wordsNonempty,
							cardinality.CardEqZero.At(words),
							cardinality.CardEqZero.At(labels)))
					diagonalPrice := a.Have(
						"at zero width the counting diagonal costs one",
						"F(site_diagonal(R, S, number_labels(«word count»(S, T)))) = &1",
						By(
							commutative,
							spectral,
							finiteJ,
							inside,
							labelCount,
							labelsNonempty,
							widthZero,
							asymptotic_spectrum.SpectralDiagonalPower.At(R, J, S, F, labels),
							real_rpow.RpowZeroExponent.At(a.TermAs[Real]("&card(number_labels(«word count»(S, T)))"))))
					fromDiagonal := a.Have(
						"T restricts from the counting diagonal on S",
						"site_restriction(R, S, T, site_diagonal(R, S, number_labels(«word count»(S, T))))",
						By(commutative, nonempty, onS, site_tensor.RestrictsFromWordDiagonal.At(R, S, T)))
					fromDiagonalOnJ := a.Have(
						"so it does on J",
						"site_restriction(R, J, T, site_diagonal(R, S, number_labels(«word count»(S, T))))",
						By(fromDiagonal, inside, finiteJ, site_tensor.RestrictionMono.At(R, S, J, T, diagonal)))
					atMostOne := a.Have(
						"a spectral point is monotone",
						"F(T) ≤ &1",
						By(
							fromDiagonalOnJ,
							spectral,
							diagonalPrice,
							asymptotic_spectrum.SpectralMonotone.At(R, J, F, T, diagonal)))
					a.Show(
						"the two bounds meet",
						ByArith(atLeastOne, atMostOne))
				})
			// Positive width needs two sites: on one site the binary diagonal is a restriction of the unit,
			// so it costs at most one, while positive width makes it cost 2^w > 1.
			positiveWidthSites := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀F:(site_tensor(A, B) → real). ∀w:real.",
				Hypotheses: []string{
					"finite(J)",
					"S ⊆ J",
					"S ≠ ∅",
					"asymptotic_spectrum(R, J, F)",
					"&0 < w",
					"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
				},
				Conclusion: "2 ≤ card(S)",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					w *Expr[Real],
					finiteJ, inside, nonempty, spectral, positive, width Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					binary := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
					binaryDiagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(2))")
					unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
					fewer := a.SupposeNot()
					finiteS := a.Have(
						"S is finite",
						"finite(S)",
						By(finiteJ, inside, finite_set.FiniteSubset.At(S, J)))
					oneSite := a.Have(
						"a nonempty S with fewer than two sites has one",
						"card(S) = 1",
						ByArith(finiteS, nonempty, fewer, cardinality.CardEqZero.At(S)))
					s, site := a.ObtainAs[B](
						"S has a site",
						"∃s:B. s ∈ S",
						BySets(nonempty))
					singleton := a.Have(
						"so S is that site alone",
						"S = {s}",
						By(finiteS, site, oneSite, cardinality.CardOneSingleton.At(S, s)))
					binaryCount := a.Have(
						"the binary diagonal has two labels",
						"finite(number_labels(2)) ∧ card(number_labels(2)) = 2",
						By(site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("2"))))
					binaryNonempty := a.Have(
						"so it has a label",
						"number_labels(2) ≠ ∅",
						ByArith(binaryCount, cardinality.CardEqZero.At(binary)))
					oneSiteRestricts := a.Have(
						"on one site the binary diagonal is a restriction of the unit",
						"site_restriction(R, {s}, site_diagonal(R, {s}, number_labels(2)), site_unit(R))",
						By(R, binaryCount, At(OneSiteDiagonalRestricts, ring, s, binary)))
					ambientRestricts := a.Have(
						"so it does on J",
						"site_restriction(R, J, site_diagonal(R, S, number_labels(2)), site_unit(R))",
						By(
							oneSiteRestricts,
							singleton,
							inside,
							finiteJ,
							site_tensor.RestrictionMono.At(ring, S, J, binaryDiagonal, unit)))
					atMostOne := a.Have(
						"so the binary diagonal costs at most the unit",
						"F(site_diagonal(R, S, number_labels(2))) ≤ &1",
						By(
							ambientRestricts,
							spectral,
							asymptotic_spectrum.SpectralMonotone.At(ring, J, F, binaryDiagonal, unit),
							asymptotic_spectrum.SpectralUnit.At(ring, J, F)))
					binaryPrice := a.Have(
						"it costs 2 to the width",
						"F(site_diagonal(R, S, number_labels(2))) = real_rpow(&2, w)",
						By(
							R,
							finiteJ,
							inside,
							spectral,
							binaryCount,
							binaryNonempty,
							width,
							asymptotic_spectrum.SpectralDiagonalPower.At(ring, J, S, F, binary)))
					a.Show(
						"but 2 to a positive power exceeds one",
						ByArith(
							positive,
							binaryPrice,
							atMostOne,
							real_rpow.RpowLessBase.At(a.TermAs[Real]("&1"), a.TermAs[Real]("&2"), w),
							real_rpow.RpowOneBase.At(w)))
				})
			// A family of tensors on S, the first nonzero, collects into one nonzero tensor on S that
			// every spectral point on S prices by the sum of the family's prices, and the ambient point
			// at most by that sum: add the members one at a time by direct sums over S.
			collectFamily := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J S:set(B). " +
					"∀F:(site_tensor(A, B) → real). " +
					"∀X:(num → site_tensor(A, B)). " +
					"∀n:num.",
				Hypotheses: []string{
					"finite(J)",
					"S ⊆ J",
					"S ≠ ∅",
					"asymptotic_spectrum(R, J, F)",
					"∀k:num. site_tensor_on(R, S, X(k))",
					"site_nonzero(R, X(0))",
				},
				Conclusion: "∃C:site_tensor(A, B). " +
					"    site_tensor_on(R, S, C) ∧ " +
					"    site_nonzero(R, C) ∧ " +
					"    F(C) ≤ Σ_{k∈0 .. n} F(X(k)) ∧ " +
					"    (∀G:(site_tensor(A, B) → real). asymptotic_spectrum(R, S, G) ⇒ G(C) = Σ_{k∈0 .. n} G(X(k)))",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					X *Arrow[Nat, SiteTensor[A, B]],
					finiteJ, inside, nonempty, spectral, familyOn, firstNonzero Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					zero := a.TermAs[Nat]("0")
					a.Induct("n")
					a.Base(
						"start from X(0) alone",
						func(a *Argument) {
							a.Take(a.TermAs[SiteTensor[A, B]]("X(0)"))
							a.Show(
								"X(0) alone has all four properties, a sum of one term being that term",
								SplitConj(
									Case(
										"X(0) lies on S, is nonzero, and is priced by its own price",
										ByArith(
											familyOn.At(zero),
											firstNonzero,
											real_sum.IntervalPoint.At(zero, a.TermAs[Fun[Nat, Real]]("λk:num. F(X(k))")))),
									Case(
										"every spectral point on S prices X(0) by its own price",
										Derive(func(a *Argument) {
											a.FixAs[Fun[SiteTensor[A, B], Real]]()
											a.Assume()
											a.Show(
												"the one-term sum of G-prices is G(X(0))",
												By(real_sum.IntervalPoint.At(zero, a.TermAs[Fun[Nat, Real]]("λk:num. G(X(k))"))))
										})),
								))
						})
					a.Step(
						"adjoin X(n + 1) to the collected tensor by a direct sum over S",
						func(a *Argument, collectedSoFar Fact) {
							C, collected := a.UnpackAs[SiteTensor[A, B]](collectedSoFar, "C")
							parts := a.Conjuncts(
								collected,
								"C lies on S",
								"C is nonzero",
								"F prices C at most by the partial sum",
								"every spectral point on S prices C by the partial sum")
							onS, nonzeroC, priceBound, spectralSum := parts[0], parts[1], parts[2], parts[3]
							n := a.TermAs[Nat]("n")
							next := a.TermAs[SiteTensor[A, B]]("X(suc(n))")
							sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, C, X(suc(n)))")
							nextOn := a.Have(
								"X(n + 1) lies on S",
								"site_tensor_on(R, S, X(suc(n)))",
								By(familyOn.At(a.TermAs[Nat]("suc(n)"))))
							a.Take(sum)
							a.Show(
								"the direct sum keeps the four properties one term further",
								SplitConjAll(
									Case(
										"it lies on S",
										By(R, onS, nextOn, site_tensor.DirectSumOn.At(ring, S, C, next))),
									Case(
										"it is nonzero, since the nonzero C is a restriction of it",
										Derive(func(a *Argument) {
											restricts := a.Have(
												"C is a restriction of the direct sum",
												"site_restriction(R, S, C, site_direct_sum(R, S, C, X(suc(n))))",
												By(R, onS, nextOn, tensor_restriction.LeftSummandRestricts.At(ring, S, C, next)))
											a.Show(
												"a tensor with a nonzero restriction is nonzero",
												By(R, restricts, nonzeroC, site_tensor.RestrictionNonzero.At(ring, S, C, sum)))
										})),
									Case(
										"F prices it at most by the next partial sum",
										Derive(func(a *Argument) {
											subadditive := a.Have(
												"F is subadditive on direct sums over S",
												"F(site_direct_sum(R, S, C, X(suc(n)))) ≤ F(C) + F(X(suc(n)))",
												By(
													R,
													finiteJ,
													inside,
													nonempty,
													spectral,
													onS,
													nextOn,
													At(LocalDirectSumSubadditive, ring, J, S, F, C, next)))
											a.Show(
												"the next partial sum adds F(X(n + 1))",
												ByArith(
													priceBound,
													subadditive,
													real_sum.IntervalClauses.At(zero, n, a.TermAs[Fun[Nat, Real]]("λk:num. F(X(k))"))))
										})),
									Case(
										"every spectral point on S prices it by the next partial sum",
										Derive(func(a *Argument) {
											G := a.FixAs[Fun[SiteTensor[A, B], Real]]()
											local := a.Assume()
											a.Show(
												"a spectral point on S is additive on direct sums over S",
												ByArith(
													onS,
													nextOn,
													local,
													spectralSum.At(G),
													asymptotic_spectrum.SpectralDirectSum.At(ring, S, G, C, next),
													real_sum.IntervalClauses.At(
														zero,
														n,
														a.TermAs[Fun[Nat, Real]]("λk:num. G(X(k))"))))
										})),
								))
						})
				})
			// A binomial block, a diagonal of size binomial(n, k) times Tᵏ times Uⁿ⁻ᵏ, lies on S.
			blockOnSites := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀S:set(B). ∀T U:site_tensor(A, B). ∀n k:num.",
				Hypotheses: []string{
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
				},
				Conclusion: "site_tensor_on(R, S, «binomial block»(R, S, T, U, n, k))",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					S *Expr[Set[B]],
					T, U *Expr[SiteTensor[A, B]],
					n, k *Expr[Nat],
					onT, onU Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					complement := a.TermAs[Nat]("n - k")
					firstPower := a.TermAs[SiteTensor[A, B]]("site_power(R, T, k)")
					secondPower := a.TermAs[SiteTensor[A, B]]("site_power(R, U, n - k)")
					finiteS := a.Have(
						"S is finite",
						"finite(S)",
						By(onT, site_tensor.OnFinite.At(ring, S, T)))
					diagonalOn := a.Have(
						"the diagonal of size binomial(n, k) lies on S",
						"site_tensor_on(R, S, site_diagonal(R, S, number_labels(binomial(n, k))))",
						By(
							R,
							finiteS,
							site_tensor.DiagonalOn.At(
								ring, S, S, a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(binomial(n, k))")),
							site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("binomial(n, k)")),
							set_order.SubsetRefl.At(S)))
					firstPowerOn := a.Have(
						"so does Tᵏ",
						"site_tensor_on(R, S, site_power(R, T, k))",
						By(
							Normalized,
							R,
							onT,
							site_tensor.PowerOn.At(ring, S, T, k),
							tensor_restriction.SitePowerDef.At(ring, T, k)))
					secondPowerOn := a.Have(
						"and Uⁿ⁻ᵏ",
						"site_tensor_on(R, S, site_power(R, U, n - k))",
						By(
							R,
							onU,
							site_tensor.PowerOn.At(ring, S, U, complement),
							tensor_restriction.SitePowerDef.At(ring, U, complement)))
					a.Show(
						"products of tensors on S lie on S",
						By(
							R,
							diagonalOn,
							firstPowerOn,
							secondPowerOn,
							site_tensor.ProductOn.At(ring, S, firstPower, secondPower),
							site_tensor.ProductOn.At(
								ring,
								S,
								a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(binomial(n, k)))"),
								a.TermAs[SiteTensor[A, B]]("site_product(R, site_power(R, T, k), site_power(R, U, n - k))"))))
				})
			// A spectral point on J prices a binomial block by the product of the prices of its diagonal
			// and of its two powers.
			blockPriceFactors := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J S:set(B). " +
					"∀F:(site_tensor(A, B) → real). " +
					"∀T U:site_tensor(A, B). " +
					"∀n k:num.",
				Hypotheses: []string{
					"finite(J)",
					"S ⊆ J",
					"asymptotic_spectrum(R, J, F)",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
				},
				Conclusion: "F(«binomial block»(R, S, T, U, n, k)) = " +
					"F(site_diagonal(R, S, number_labels(binomial(n, k)))) * F(T) ^ k * F(U) ^ (n - k)",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					T, U *Expr[SiteTensor[A, B]],
					n, k *Expr[Nat],
					finiteJ, inside, spectral, onT, onU Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					complement := a.TermAs[Nat]("n - k")
					firstPower := a.TermAs[SiteTensor[A, B]]("site_power(R, T, k)")
					secondPower := a.TermAs[SiteTensor[A, B]]("site_power(R, U, n - k)")
					firstOnJ := a.Have(
						"T lies on J",
						"site_tensor_on(R, J, T)",
						By(finiteJ, inside, onT, site_tensor.OnMono.At(ring, S, J, T)))
					firstPowerOn := a.Have(
						"so does Tᵏ",
						"site_tensor_on(R, J, site_power(R, T, k))",
						By(
							Normalized,
							R,
							firstOnJ,
							site_tensor.PowerOn.At(ring, J, T, k),
							tensor_restriction.SitePowerDef.At(ring, T, k)))
					firstPowerPrice := a.Have(
						"F prices Tᵏ at F(T)ᵏ",
						"F(site_power(R, T, k)) = F(T) ^ k",
						By(R, firstOnJ, spectral, tensor_restriction.SpectralPowerValue.At(ring, J, F, T, k)))
					secondOnJ := a.Have(
						"U lies on J",
						"site_tensor_on(R, J, U)",
						By(finiteJ, inside, onU, site_tensor.OnMono.At(ring, S, J, U)))
					secondPowerOn := a.Have(
						"so does Uⁿ⁻ᵏ",
						"site_tensor_on(R, J, site_power(R, U, n - k))",
						By(
							R,
							secondOnJ,
							site_tensor.PowerOn.At(ring, J, U, complement),
							tensor_restriction.SitePowerDef.At(ring, U, complement)))
					secondPowerPrice := a.Have(
						"F prices Uⁿ⁻ᵏ at F(U)ⁿ⁻ᵏ",
						"F(site_power(R, U, n - k)) = F(U) ^ (n - k)",
						By(R, secondOnJ, spectral, tensor_restriction.SpectralPowerValue.At(ring, J, F, U, complement)))
					diagonalOn := a.Have(
						"the diagonal lies on J",
						"site_tensor_on(R, J, site_diagonal(R, S, number_labels(binomial(n, k))))",
						By(
							R,
							finiteJ,
							inside,
							site_tensor.DiagonalOn.At(
								ring, J, S, a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(binomial(n, k))")),
							site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("binomial(n, k)"))))
					productOn := a.Have(
						"so does the product of the two powers",
						"site_tensor_on(R, J, site_product(R, site_power(R, T, k), site_power(R, U, n - k)))",
						By(R, firstPowerOn, secondPowerOn, site_tensor.ProductOn.At(ring, J, firstPower, secondPower)))
					a.Show(
						"a spectral point is multiplicative",
						ByArith(
							spectral,
							firstPowerPrice,
							secondPowerPrice,
							firstPowerOn,
							secondPowerOn,
							productOn,
							diagonalOn,
							asymptotic_spectrum.SpectralProduct.At(ring, J, F, firstPower, secondPower),
							asymptotic_spectrum.SpectralProduct.At(
								ring,
								J,
								F,
								a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(binomial(n, k)))"),
								a.TermAs[SiteTensor[A, B]]("site_product(R, site_power(R, T, k), site_power(R, U, n - k))"))))
				})
			// A spectral point on S, additive and multiplicative there and pricing a diagonal on S by
			// its size, prices (T ⊕ U)ⁿ by the binomial theorem.
			localBinomialExpansion := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀S:set(B). " +
					"∀G:(site_tensor(A, B) → real). " +
					"∀T U:site_tensor(A, B). " +
					"∀n:num.",
				Hypotheses: []string{
					"S ≠ ∅",
					"asymptotic_spectrum(R, S, G)",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
				},
				Conclusion: "G(«powered sum»(R, S, T, U, n)) = Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k))",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					S *Expr[Set[B]],
					G *Arrow[SiteTensor[A, B], Real],
					T, U *Expr[SiteTensor[A, B]],
					n *Expr[Nat],
					nonempty, spectral, onT, onU Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, T, U)")
					finiteS := a.Have(
						"S is finite",
						"finite(S)",
						By(onT, site_tensor.OnFinite.At(ring, S, T)))
					blockValues := a.Have(
						"G prices each block at its binomial term",
						"∀k:num. G(«binomial block»(R, S, T, U, n, k)) = «binomial term»(G(T), G(U), n, k)",
						Derive(func(a *Argument) {
							k := a.FixAs[Nat]()
							factors := a.Have(
								"G prices the block by the product of its factors",
								"G(«binomial block»(R, S, T, U, n, k)) = "+
									"G(site_diagonal(R, S, number_labels(binomial(n, k)))) * G(T) ^ k * G(U) ^ (n - k)",
								By(
									R,
									finiteS,
									set_order.SubsetRefl.At(S),
									spectral,
									onT,
									onU,
									At(blockPriceFactors, ring, S, S, G, T, U, n, k)))
							a.Show(
								"G prices a diagonal on S by its size",
								ByArith(
									factors,
									R,
									finiteS,
									nonempty,
									spectral,
									site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("binomial(n, k)")),
									asymptotic_spectrum.SpectralDiagonal.At(
										ring,
										S,
										G,
										a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(binomial(n, k))"))))
						}))
					sumOn := a.Have(
						"T ⊕ U lies on S",
						"site_tensor_on(R, S, site_direct_sum(R, S, T, U))",
						By(R, onT, onU, site_tensor.DirectSumOn.At(ring, S, T, U)))
					powerValue := a.Have(
						"G prices (T ⊕ U)ⁿ at G(T ⊕ U)ⁿ",
						"G(«powered sum»(R, S, T, U, n)) = G(site_direct_sum(R, S, T, U)) ^ n",
						By(R, sumOn, spectral, tensor_restriction.SpectralPowerValue.At(ring, S, G, sum, n)))
					a.Show(
						"G is additive on T ⊕ U, and the binomial theorem expands (G(T) + G(U))ⁿ",
						By(
							blockValues,
							powerValue,
							spectral,
							onT,
							onU,
							real_sum.CongruenceEverywhere.At(
								a.TermAs[Set[Nat]]("0 .. n"),
								a.TermAs[Fun[Nat, Real]]("λk:num. G(«binomial block»(R, S, T, U, n, k))"),
								a.TermAs[Fun[Nat, Real]]("λk:num. «binomial term»(G(T), G(U), n, k)")),
							real_pow.BinomialExpansion.At(n, a.TermAs[Real]("G(T)"), a.TermAs[Real]("G(U)")),
							asymptotic_spectrum.SpectralDirectSum.At(ring, S, G, T, U)))
				})
			// The w-th power of the n-th power of a normalized price is the n-th power of the price.
			normalizedPowerPrice := ctx.Lemma(Statement{
				Binders: "∀a w:real. ∀n:num.",
				Hypotheses: []string{
					"&0 < a",
					"w ≠ &0",
				},
				Conclusion: "real_rpow(«normalized price»(a, w) ^ n, w) = a ^ n",
			},
				func(arg *Argument, a, w *Expr[Real], n *Expr[Nat], aPositive, wNonzero Fact) {
					base := arg.TermAs[Real]("«normalized price»(a, w)")
					exponent := arg.TermAs[Real]("log(a) / w")
					basePositive := arg.Have(
						"a normalized price is positive",
						"&0 < «normalized price»(a, w)",
						By(real_exp_log.ExpPositive.At(exponent)))
					logScaled := arg.Have(
						"w times its logarithm is log(a)",
						"w * log(«normalized price»(a, w)) = log(a)",
						ByArith(wNonzero, real_exp_log.LogExp.At(exponent)))
					root := arg.Have(
						"so its w-th power is a",
						"real_rpow(«normalized price»(a, w), w) = a",
						By(aPositive, basePositive, logScaled, real_rpow.RpowExp.At(base, w), real_exp_log.ExpLog.At(a)))
					arg.Show(
						"the w-th power commutes with the n-th",
						ByArith(basePositive, root, At(RpowPowBase, base, w, n)))
				})
			// The w-th power of c times powers of two normalized prices is c^w times the powers of the
			// prices themselves.
			normalizedBlockPrice := ctx.Lemma(Statement{
				Binders: "∀a b c w:real. ∀i j:num.",
				Hypotheses: []string{
					"&0 < a",
					"&0 < b",
					"&0 ≤ c",
					"w ≠ &0",
				},
				Conclusion: "real_rpow(c * «normalized price»(a, w) ^ i * «normalized price»(b, w) ^ j, w) = " +
					"real_rpow(c, w) * a ^ i * b ^ j",
			},
				func(
					arg *Argument,
					a, b, c, w *Expr[Real],
					i, j *Expr[Nat],
					aPositive, bPositive, cNonnegative, wNonzero Fact,
				) {
					firstPower := arg.TermAs[Real]("«normalized price»(a, w) ^ i")
					firstPowerPositive := arg.Have(
						"the first normalized power is positive",
						"&0 < «normalized price»(a, w) ^ i",
						By(
							real_exp_log.ExpPositive.At(arg.TermAs[Real]("log(a) / w")),
							real_pow.PowPos.At(arg.TermAs[Real]("«normalized price»(a, w)"), i)))
					firstRoot := arg.Have(
						"its w-th power is aⁱ",
						"real_rpow(«normalized price»(a, w) ^ i, w) = a ^ i",
						By(aPositive, wNonzero, At(normalizedPowerPrice, a, w, i)))
					secondPowerPositive := arg.Have(
						"the second normalized power is positive",
						"&0 < «normalized price»(b, w) ^ j",
						By(
							real_exp_log.ExpPositive.At(arg.TermAs[Real]("log(b) / w")),
							real_pow.PowPos.At(arg.TermAs[Real]("«normalized price»(b, w)"), j)))
					secondRoot := arg.Have(
						"its w-th power is bʲ",
						"real_rpow(«normalized price»(b, w) ^ j, w) = b ^ j",
						By(bPositive, wNonzero, At(normalizedPowerPrice, b, w, j)))
					partialNonnegative := arg.Have(
						"c times the first power is nonnegative",
						"&0 ≤ c * «normalized price»(a, w) ^ i",
						ByArith(cNonnegative, firstPowerPositive))
					arg.Show(
						"the w-th power is multiplicative on nonnegative reals",
						ByArith(
							cNonnegative,
							firstPowerPositive,
							secondPowerPositive,
							partialNonnegative,
							firstRoot,
							secondRoot,
							real_rpow.RpowMulBase.At(c, firstPower, w),
							real_rpow.RpowMulBase.At(
								arg.TermAs[Real]("c * «normalized price»(a, w) ^ i"),
								arg.TermAs[Real]("«normalized price»(b, w) ^ j"),
								w)))
				})
			// Inside the row, the ambient point prices a binomial block at binomial(n, k)^w F(T)ᵏ
			// F(U)ⁿ⁻ᵏ, a positive price for positive F(T) and F(U).
			ambientBlockPrice := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀J S:set(B). " +
					"∀F:(site_tensor(A, B) → real). " +
					"∀T U:site_tensor(A, B). " +
					"∀w:real. " +
					"∀n k:num.",
				Hypotheses: []string{
					"finite(J)",
					"S ⊆ J",
					"asymptotic_spectrum(R, J, F)",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
					"&0 < F(T)",
					"&0 < F(U)",
					"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
					"k ≤ n",
				},
				Conclusion: "F(«binomial block»(R, S, T, U, n, k)) = " +
					"real_rpow(&binomial(n, k), w) * F(T) ^ k * F(U) ^ (n - k) ∧ " +
					"&0 < F(«binomial block»(R, S, T, U, n, k))",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					T, U *Expr[SiteTensor[A, B]],
					w *Expr[Real],
					n, k *Expr[Nat],
					finiteJ, inside, spectral, onT, onU, firstPositive, secondPositive, width, inRow Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(binomial(n, k))")
					countPositive := a.Have(
						"inside the row the binomial coefficient is positive",
						"&0 < &binomial(n, k)",
						Derive(func(a *Argument) {
							natural := a.Have(
								"binomial(n, k) vanishes only past the row",
								"0 < binomial(n, k)",
								ByArith(inRow, binomial.EqZero.At(n, k)))
							a.Show(
								"a positive count is a positive real",
								ByArith(natural))
						}))
					labelCount := a.Have(
						"the diagonal has binomial(n, k) labels",
						"finite(number_labels(binomial(n, k))) ∧ card(number_labels(binomial(n, k))) = binomial(n, k)",
						By(site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("binomial(n, k)"))))
					labelsNonempty := a.Have(
						"so it has a label",
						"number_labels(binomial(n, k)) ≠ ∅",
						ByArith(countPositive, labelCount, cardinality.CardEqZero.At(labels)))
					diagonalPrice := a.Have(
						"F prices it at binomial(n, k) to the width",
						"F(site_diagonal(R, S, number_labels(binomial(n, k)))) = real_rpow(&binomial(n, k), w)",
						By(
							Normalized,
							R,
							finiteJ,
							inside,
							spectral,
							labelCount,
							labelsNonempty,
							width,
							asymptotic_spectrum.SpectralDiagonalPower.At(ring, J, S, F, labels)))
					factors := a.Have(
						"so F prices the block by the product of the three factors",
						"F(«binomial block»(R, S, T, U, n, k)) = real_rpow(&binomial(n, k), w) * F(T) ^ k * F(U) ^ (n - k)",
						By(
							R,
							finiteJ,
							inside,
							spectral,
							onT,
							onU,
							diagonalPrice,
							At(blockPriceFactors, ring, J, S, F, T, U, n, k)))
					a.Show(
						"the three factors are positive",
						ByArith(
							Normalized,
							factors,
							firstPositive,
							secondPositive,
							countPositive,
							real_rpow.RpowPositive.At(a.TermAs[Real]("&binomial(n, k)"), w),
							real_pow.PowPos.At(a.TermAs[Real]("F(T)"), k),
							real_pow.PowPos.At(a.TermAs[Real]("F(U)"), a.TermAs[Nat]("n - k"))))
				})
			// At positive width, in each degree n, the w-th power of each binomial term of the
			// normalized prices is at most the w-th power of the normalized price of the sum to the n,
			// which is at most their sum: every normalized spectral point on S orders each block below
			// (T ⊕ U)ⁿ, and (T ⊕ U)ⁿ below the collected blocks, and local spectral comparison carries
			// both orders to F.
			poweredSumBounds := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀J:set(B). " +
					"∀F:(site_tensor(A, B) → real). " +
					"∀S:set(B). " +
					"∀T U:site_tensor(A, B). " +
					"∀w:real. " +
					"∀n:num.",
				Hypotheses: []string{
					"∃D:field_on(A). R = field_ring(D)",
					"finite(J)",
					"asymptotic_spectrum(R, J, F)",
					"S ⊆ J",
					"S ≠ ∅",
					"site_tensor_on(R, S, T)",
					"site_tensor_on(R, S, U)",
					"site_nonzero(R, T)",
					"site_nonzero(R, U)",
					"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
					"&0 < w",
				},
				Conclusion: "(∀k:num. " +
					"    k ∈ 0 .. n ⇒ " +
					"    real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), " +
					"        w) ≤ " +
					"    real_rpow(«normalized price»(F(site_direct_sum(R, S, T, U)), w) ^ n, w)) ∧ " +
					"real_rpow(«normalized price»(F(site_direct_sum(R, S, T, U)), w) ^ n, w) ≤ " +
					"Σ_{k∈0 .. n} real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), w)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					J *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					S *Expr[Set[B]],
					T, U *Expr[SiteTensor[A, B]],
					w *Expr[Real],
					n *Expr[Nat],
					fieldExists, finiteJ, spectral, inside, nonempty, onT, onU, nonzeroT, nonzeroU, width,
					positiveWidth Fact,
				) {
					zero := a.TermAs[Nat]("0")
					row := a.TermAs[Set[Nat]]("0 .. n")
					sum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, T, U)")
					power := a.TermAs[SiteTensor[A, B]]("«powered sum»(R, S, T, U, n)")
					sumPrice := a.TermAs[Real]("F(site_direct_sum(R, S, T, U))")
					nonemptyJ := a.Have(
						"J is nonempty",
						"J ≠ ∅",
						BySets(inside, nonempty))
					commutative := a.Have(
						"the field makes R a commutative ring",
						"comm_ring_on(R)",
						Derive(func(a *Argument) {
							D, presentation := a.UnpackAs[field.FieldOps[A]](fieldExists, "D")
							a.Show(
								"the ring of a field is commutative",
								By(Normalized, presentation, field.RingOn.At(D)))
						}))
					firstOnJ := a.Have(
						"T lies on J",
						"site_tensor_on(R, J, T)",
						By(finiteJ, inside, onT, site_tensor.OnMono.At(R, S, J, T)))
					secondOnJ := a.Have(
						"so does U",
						"site_tensor_on(R, J, U)",
						By(finiteJ, inside, onU, site_tensor.OnMono.At(R, S, J, U)))
					sumOnS := a.Have(
						"T ⊕ U lies on S",
						"site_tensor_on(R, S, site_direct_sum(R, S, T, U))",
						By(commutative, onT, onU, site_tensor.DirectSumOn.At(R, S, T, U)))
					sumOnJ := a.Have(
						"and on J",
						"site_tensor_on(R, J, site_direct_sum(R, S, T, U))",
						By(finiteJ, inside, sumOnS, site_tensor.OnMono.At(R, S, J, sum)))
					sumNonzero := a.Have(
						"T ⊕ U is nonzero, since the nonzero T is a restriction of it",
						"site_nonzero(R, site_direct_sum(R, S, T, U))",
						Derive(func(a *Argument) {
							restricts := a.Have(
								"T is a restriction of T ⊕ U",
								"site_restriction(R, S, T, site_direct_sum(R, S, T, U))",
								By(commutative, onT, onU, tensor_restriction.LeftSummandRestricts.At(R, S, T, U)))
							a.Show(
								"a tensor with a nonzero restriction is nonzero",
								By(commutative, restricts, nonzeroT, site_tensor.RestrictionNonzero.At(R, S, T, sum)))
						}))
					firstPositive := a.Have(
						"T costs at least one, so a positive price",
						"&0 < F(T)",
						ByArith(
							fieldExists,
							nonemptyJ,
							spectral,
							firstOnJ,
							nonzeroT,
							At(SpectralNonzeroAtLeastOne, R, J, F, T)))
					secondPositive := a.Have(
						"so does U",
						"&0 < F(U)",
						ByArith(
							fieldExists,
							nonemptyJ,
							spectral,
							secondOnJ,
							nonzeroU,
							At(SpectralNonzeroAtLeastOne, R, J, F, U)))
					sumPositive := a.Have(
						"and so does T ⊕ U",
						"&0 < F(site_direct_sum(R, S, T, U))",
						ByArith(
							fieldExists,
							nonemptyJ,
							spectral,
							sumOnJ,
							sumNonzero,
							At(SpectralNonzeroAtLeastOne, R, J, F, sum)))
					enoughSites := a.Have(
						"positive width gives S two sites",
						"2 ≤ card(S)",
						By(
							commutative,
							finiteJ,
							inside,
							nonempty,
							spectral,
							positiveWidth,
							width,
							At(positiveWidthSites, R, J, S, F, w)))
					powerOnS := a.Have(
						"(T ⊕ U)ⁿ lies on S",
						"site_tensor_on(R, S, «powered sum»(R, S, T, U, n))",
						By(
							commutative,
							sumOnS,
							site_tensor.PowerOn.At(R, S, sum, n),
							tensor_restriction.SitePowerDef.At(R, sum, n)))
					powerPrice := a.Have(
						"F prices (T ⊕ U)ⁿ at F(T ⊕ U)ⁿ",
						"F(«powered sum»(R, S, T, U, n)) = F(site_direct_sum(R, S, T, U)) ^ n",
						By(commutative, sumOnJ, spectral, tensor_restriction.SpectralPowerValue.At(R, J, F, sum, n)))
					powerPositive := a.Have(
						"so (T ⊕ U)ⁿ has a positive price",
						"&0 < F(«powered sum»(R, S, T, U, n))",
						ByArith(sumPositive, powerPrice, real_pow.PowPos.At(sumPrice, n)))
					blocksOnS := a.Have(
						"every binomial block lies on S",
						"∀k:num. site_tensor_on(R, S, «binomial block»(R, S, T, U, n, k))",
						a.ForEach(func(k *Expr[Nat]) Action {
							return By(commutative, onT, onU, At(blockOnSites, R, S, T, U, n, k))
						}))
					firstBlock := a.TermAs[SiteTensor[A, B]]("«binomial block»(R, S, T, U, n, 0)")
					firstBlockPositive := a.Have(
						"the block at k = 0 has a positive price",
						"&0 < F(«binomial block»(R, S, T, U, n, 0))",
						ByArith(
							commutative,
							finiteJ,
							inside,
							spectral,
							onT,
							onU,
							firstPositive,
							secondPositive,
							width,
							At(ambientBlockPrice, R, J, S, F, T, U, w, n, zero)))
					firstBlockOnJ := a.Have(
						"it lies on J",
						"site_tensor_on(R, J, «binomial block»(R, S, T, U, n, 0))",
						By(blocksOnS.At(zero), finiteJ, inside, site_tensor.OnMono.At(R, S, J, firstBlock)))
					firstBlockNonzero := a.Have(
						"so it is nonzero, as a spectral point prices a zero tensor at zero",
						"site_nonzero(R, «binomial block»(R, S, T, U, n, 0))",
						ByArith(
							Normalized,
							commutative,
							spectral,
							firstBlockOnJ,
							firstBlockPositive,
							asymptotic_spectrum.SpectralZero.At(R, J, F, firstBlock),
							site_tensor.SiteNonzeroDef.At(R, firstBlock)))
					C, collected := a.ObtainAs[SiteTensor[A, B]](
						"collect the blocks into one tensor C on S",
						"∃C:site_tensor(A, B). "+
							"    site_tensor_on(R, S, C) ∧ "+
							"    site_nonzero(R, C) ∧ "+
							"    F(C) ≤ Σ_{k∈0 .. n} F(«binomial block»(R, S, T, U, n, k)) ∧ "+
							"    (∀G:(site_tensor(A, B) → real). "+
							"        asymptotic_spectrum(R, S, G) ⇒ G(C) = Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k)))",
						By(
							commutative,
							finiteJ,
							inside,
							nonempty,
							spectral,
							blocksOnS,
							firstBlockNonzero,
							At(
								collectFamily,
								R,
								J,
								S,
								F,
								a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λk:num. «binomial block»(R, S, T, U, n, k)"),
								n)),
						Named("C"))
					parts := a.Conjuncts(
						collected,
						"C lies on S",
						"C is nonzero",
						"F prices C at most by the sum of the block prices",
						"every spectral point on S prices C by the sum of the block prices")
					collectedOn, collectedNonzero, collectedBound, collectedValues :=
						parts[0], parts[1], parts[2], parts[3]
					collectedOnJ := a.Have(
						"C lies on J",
						"site_tensor_on(R, J, C)",
						By(finiteJ, inside, collectedOn, site_tensor.OnMono.At(R, S, J, C)))
					collectedPositive := a.Have(
						"C costs at least one, so a positive price",
						"&0 < F(C)",
						ByArith(
							fieldExists,
							nonemptyJ,
							spectral,
							collectedOnJ,
							collectedNonzero,
							At(SpectralNonzeroAtLeastOne, R, J, F, C)))
					localValues := a.Have(
						"a normalized spectral point on S prices (T ⊕ U)ⁿ and C alike, by the sum of the block prices",
						Statement{
							Binders:    "∀G:(site_tensor(A, B) → real).",
							Hypotheses: []string{"G ∈ compact_spectrum(R, S)"},
							Conclusion: "asymptotic_spectrum(R, S, G) ∧ " +
								"G(«powered sum»(R, S, T, U, n)) = Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k)) ∧ " +
								"G(C) = Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k))",
						},
						Derive(func(a *Argument) {
							G := a.FixAs[Fun[SiteTensor[A, B], Real]]()
							normalized := a.Simplified(a.Assume(), Fwd(spectral_comparison.CompactSpectrumDef))
							local := a.Have(
								"a normalized spectral point on S is a spectral point on S",
								"asymptotic_spectrum(R, S, G)",
								BySets(normalized))
							expansion := a.Have(
								"it prices (T ⊕ U)ⁿ by the binomial theorem",
								"G(«powered sum»(R, S, T, U, n)) = Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k))",
								By(commutative, nonempty, local, onT, onU, At(localBinomialExpansion, R, S, G, T, U, n)))
							a.Show(
								"and C by the collection",
								By(local, expansion, collectedValues.At(G)))
						}))
					powerBelowCollected := a.Have(
						"every normalized spectral point on S orders (T ⊕ U)ⁿ below C",
						Statement{
							Binders:    "∀G:(site_tensor(A, B) → real).",
							Hypotheses: []string{"G ∈ compact_spectrum(R, S)"},
							Conclusion: "G(«powered sum»(R, S, T, U, n)) ≤ G(C)",
						},
						Derive(func(a *Argument) {
							G := a.FixAs[Fun[SiteTensor[A, B], Real]]()
							normalized := a.Assume()
							a.Show(
								"both are the sum of the block prices",
								ByArith(localValues.At(G), normalized))
						}))
					powerAtMostCollected := a.Have(
						"so F orders (T ⊕ U)ⁿ below C, by local spectral comparison",
						"F(«powered sum»(R, S, T, U, n)) ≤ F(C)",
						By(
							fieldExists,
							finiteJ,
							inside,
							enoughSites,
							spectral,
							powerOnS,
							collectedOn,
							collectedPositive,
							positiveWidth,
							width,
							powerBelowCollected,
							At(LocalSpectralComparison, R, J, S, F, power, C, w)))
					normalizedPower := a.Have(
						"F(T ⊕ U)ⁿ is the w-th power of the n-th power of the normalized price",
						"real_rpow(«normalized price»(F(site_direct_sum(R, S, T, U)), w) ^ n, w) = "+
							"F(«powered sum»(R, S, T, U, n))",
						ByArith(sumPositive, positiveWidth, powerPrice, At(normalizedPowerPrice, sumPrice, w, n)))
					normalizedBlocks := a.Have(
						"F prices each block of the row at the w-th power of its normalized binomial term",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k ∈ 0 .. n"},
							Conclusion: "F(«binomial block»(R, S, T, U, n, k)) = " +
								"real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), w)",
						},
						Derive(func(a *Argument) {
							k := a.FixAs[Nat]()
							inRow := a.Assume()
							index := a.Have(
								"k is at most n",
								"k ≤ n",
								By(inRow, num_segment.MembershipFromZero))
							factors := a.Have(
								"F prices the block by binomial(n, k)^w F(T)ᵏ F(U)ⁿ⁻ᵏ",
								"F(«binomial block»(R, S, T, U, n, k)) = real_rpow(&binomial(n, k), w) * F(T) ^ k * F(U) ^ (n - k)",
								By(
									commutative,
									finiteJ,
									inside,
									spectral,
									onT,
									onU,
									firstPositive,
									secondPositive,
									width,
									index,
									At(ambientBlockPrice, R, J, S, F, T, U, w, n, k)))
							a.Show(
								"which the w-th power of the normalized term distributes into",
								ByArith(
									factors,
									firstPositive,
									secondPositive,
									positiveWidth,
									At(
										normalizedBlockPrice,
										a.TermAs[Real]("F(T)"),
										a.TermAs[Real]("F(U)"),
										a.TermAs[Real]("&binomial(n, k)"),
										w,
										k,
										a.TermAs[Nat]("n - k"))))
						}))
					rowFinite := a.Have(
						"the row is finite",
						"finite(0 .. n)",
						By(num_segment.Finite.At(zero, n)))
					a.Show(
						"each block lies below the powered sum, and the powered sum below the collected blocks",
						SplitConj(
							Case(
								"no normalized binomial term exceeds the powered sum",
								Derive(func(a *Argument) {
									k := a.FixAs[Nat]()
									inRow := a.Assume()
									block := a.TermAs[SiteTensor[A, B]]("«binomial block»(R, S, T, U, n, k)")
									localBound := a.Have(
										"every normalized spectral point on S orders the block below (T ⊕ U)ⁿ",
										Statement{
											Binders:    "∀G:(site_tensor(A, B) → real).",
											Hypotheses: []string{"G ∈ compact_spectrum(R, S)"},
											Conclusion: "G(«binomial block»(R, S, T, U, n, k)) ≤ G(«powered sum»(R, S, T, U, n))",
										},
										Derive(func(a *Argument) {
											G := a.FixAs[Fun[SiteTensor[A, B], Real]]()
											normalized := a.Assume()
											local := a.Have(
												"G is a spectral point on S",
												"asymptotic_spectrum(R, S, G)",
												ByArith(localValues.At(G), normalized))
											sumBound := a.Have(
												"G prices (T ⊕ U)ⁿ at the sum of the block prices",
												"Σ_{k∈0 .. n} G(«binomial block»(R, S, T, U, n, k)) ≤ G(«powered sum»(R, S, T, U, n))",
												ByArith(localValues.At(G), normalized))
											nonnegative := a.Have(
												"G prices every block nonnegatively",
												"∀i:num. i ∈ 0 .. n ⇒ &0 ≤ G(«binomial block»(R, S, T, U, n, i))",
												Derive(func(a *Argument) {
													i := a.FixAs[Nat]()
													a.Assume()
													a.Show(
														"a spectral point is nonnegative",
														By(
															local,
															blocksOnS.At(i),
															asymptotic_spectrum.SpectralNonneg.At(
																R,
																S,
																G,
																a.TermAs[SiteTensor[A, B]]("«binomial block»(R, S, T, U, n, i)"))))
												}))
											a.Show(
												"a nonnegative term is at most the sum",
												By(
													rowFinite,
													nonnegative,
													sumBound,
													inRow,
													real_sum.TermBound.At(
														row,
														a.TermAs[Fun[Nat, Real]]("λk:num. G(«binomial block»(R, S, T, U, n, k))"),
														a.TermAs[Real]("G(«powered sum»(R, S, T, U, n))"),
														k)))
										}))
									ambientBound := a.Have(
										"so F orders the block below (T ⊕ U)ⁿ",
										"F(«binomial block»(R, S, T, U, n, k)) ≤ F(«powered sum»(R, S, T, U, n))",
										By(
											fieldExists,
											finiteJ,
											inside,
											enoughSites,
											spectral,
											positiveWidth,
											width,
											blocksOnS.At(k),
											powerOnS,
											powerPositive,
											localBound,
											At(LocalSpectralComparison, R, J, S, F, block, power, w)))
									a.Show(
										"read both prices through the normalized prices",
										ByArith(ambientBound, normalizedBlocks.At(k), inRow, normalizedPower))
								})),
							Case(
								"the normalized binomial terms sum to at least the powered sum",
								Derive(func(a *Argument) {
									rowSums := a.Have(
										"F prices the row of blocks at the sum of the normalized terms",
										"Σ_{k∈0 .. n} F(«binomial block»(R, S, T, U, n, k)) = "+
											"Σ_{k∈0 .. n} real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), w)",
										By(
											normalizedBlocks,
											real_sum.Congruence.At(
												row,
												a.TermAs[Fun[Nat, Real]]("λk:num. F(«binomial block»(R, S, T, U, n, k))"),
												a.TermAs[Fun[Nat, Real]](
													"λk:num. "+
														"    real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), "+
														"        w)"))))
									a.Show(
										"(T ⊕ U)ⁿ costs at most C, which costs at most the row",
										ByArith(powerAtMostCollected, collectedBound, normalizedPower, rowSums))
								})),
						))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				F *Arrow[SiteTensor[A, B], Real],
				S *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				w *Expr[Real],
				fieldExists, finiteJ, spectral, inside, nonempty, onT, onU, nonzeroT, nonzeroU, width Fact,
			) {
				firstNormalized := a.TermAs[Real]("«normalized price»(F(T), w)")
				secondNormalized := a.TermAs[Real]("«normalized price»(F(U), w)")
				sumNormalized := a.TermAs[Real]("«normalized price»(F(site_direct_sum(R, S, T, U)), w)")
				a.Show(
					"split on the sign of the width",
					SplitConj(
						Case(
							"at positive width the normalized price of the sum is the sum of the normalized prices",
							Derive(func(a *Argument) {
								positiveWidth := a.Assume()
								bounds := a.Have(
									"in every positive degree the binomial terms bound the powered sum",
									Statement{
										Binders:    "∀n:num.",
										Hypotheses: []string{"0 < n"},
										Conclusion: "(∀k:num. " +
											"    k ∈ 0 .. n ⇒ " +
											"    real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), " +
											"        w) ≤ " +
											"    real_rpow(«normalized price»(F(site_direct_sum(R, S, T, U)), w) ^ n, w)) ∧ " +
											"real_rpow(«normalized price»(F(site_direct_sum(R, S, T, U)), w) ^ n, w) ≤ " +
											"Σ_{k∈0 .. n} real_rpow(«binomial term»(«normalized price»(F(T), w), «normalized price»(F(U), w), n, k), w)",
									},
									Derive(func(a *Argument) {
										n := a.FixAs[Nat]()
										a.Assume()
										a.Show(
											"the bounds hold in every degree",
											By(
												fieldExists,
												finiteJ,
												spectral,
												inside,
												nonempty,
												onT,
												onU,
												nonzeroT,
												nonzeroU,
												width,
												positiveWidth,
												At(poweredSumBounds, R, J, F, S, T, U, w, n)))
									}))
								normalizedNonnegative := a.Have(
									"the normalized prices are nonnegative",
									"&0 ≤ «normalized price»(F(T), w) ∧ "+
										"&0 ≤ «normalized price»(F(U), w) ∧ "+
										"&0 ≤ «normalized price»(F(site_direct_sum(R, S, T, U)), w)",
									ByArith(
										real_exp_log.ExpPositive.At(a.TermAs[Real]("log(F(T)) / w")),
										real_exp_log.ExpPositive.At(a.TermAs[Real]("log(F(U)) / w")),
										real_exp_log.ExpPositive.At(a.TermAs[Real]("log(F(site_direct_sum(R, S, T, U))) / w"))))
								squeeze := a.Have(
									"by the binomial row squeeze, the normalized price of the sum is the sum of theirs",
									"«normalized price»(F(site_direct_sum(R, S, T, U)), w) = "+
										"«normalized price»(F(T), w) + «normalized price»(F(U), w)",
									By(
										positiveWidth,
										bounds,
										normalizedNonnegative,
										At(BinomialRowSqueeze, firstNormalized, secondNormalized, sumNormalized, w)))
								a.Show(
									"take logarithms and multiply by w",
									ByArith(
										positiveWidth,
										squeeze,
										real_exp_log.LogExp.At(a.TermAs[Real]("log(F(site_direct_sum(R, S, T, U))) / w"))))
							})),
						Case(
							"at zero width both prices are one",
							Derive(func(a *Argument) {
								zeroWidth := a.Assume()
								binaryWidthZero := a.Have(
									"the binary diagonal has width zero",
									"log(F(site_diagonal(R, S, number_labels(2)))) / log(&2) = &0",
									By(Normalized, zeroWidth, width))
								a.Show(
									"each nonzero input has price one",
									SplitConj(
										Case(
											"T has price one",
											By(
												fieldExists,
												finiteJ,
												spectral,
												inside,
												nonempty,
												onT,
												nonzeroT,
												binaryWidthZero,
												At(zeroWidthPrice, R, J, S, F, T))),
										Case(
											"U has price one",
											By(
												fieldExists,
												finiteJ,
												spectral,
												inside,
												nonempty,
												onU,
												nonzeroU,
												binaryWidthZero,
												At(zeroWidthPrice, R, J, S, F, U))),
									))
							})),
					))
			})
		}),
})}
