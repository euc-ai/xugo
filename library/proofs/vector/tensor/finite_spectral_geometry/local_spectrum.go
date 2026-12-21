package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/cut_rank"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// A tensor on a part S of the sites J is a tensor on J, and a spectral point on J prices it there.
// The laws below compare that ambient price with the structure on S: a nonzero tensor costs at least
// one, a direct sum formed over S costs at most its two summands, and an order seen by every
// normalized spectral point on S holds for the ambient point once S has positive binary width.

// SpectralNonzeroAtLeastOne — over a field, a spectral point on a nonempty set of sites gives every
// nonzero tensor there a price at least one: the unit is a restriction of the tensor, and a spectral
// point is monotone and prices the unit at one.
var SpectralNonzeroAtLeastOne = spectralNonzeroAtLeastOneThm{family.Add(registry.ProofEntry{
	Name: "SpectralNonzeroAtLeastOne",
	Key:  "prop_a25fbc242d73d027",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"J ≠ ∅",
			"asymptotic_spectrum(R, J, φ)",
			"site_tensor_on(R, J, T)",
			"site_nonzero(R, T)",
		},
		Conclusion: "&1 ≤ φ(T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		T *Expr[SiteTensor[A, B]],
		fieldExists, nonempty, spectral, onJ, nonzero Fact,
	) {
		D, presentation := a.UnpackAs[field.FieldOps[A]](fieldExists, "D")
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		unitBelow := a.Have(
			"the unit is a restriction of the nonzero tensor",
			"site_restriction(R, J, site_unit(R), T)",
			By(Normalized, presentation, nonempty, onJ, nonzero, cut_rank.UnitRestrictsFromNonzero.At(D, J, T)))
		a.Show(
			"a spectral point is monotone and prices the unit at one",
			By(
				Normalized,
				unitBelow,
				spectral,
				asymptotic_spectrum.SpectralUnit.At(R, J, φ),
				asymptotic_spectrum.SpectralMonotone.At(R, J, φ, unit, T)))
	}),
})}

// OneSiteDiagonalRestricts — on a single site every finite diagonal is a restriction of the unit:
// the constant label map sends each of its labels to the zero label, and each of its coefficients
// is one.
var OneSiteDiagonalRestricts = oneSiteDiagonalRestrictsThm{family.Add(registry.ProofEntry{
	Name: "OneSiteDiagonalRestricts",
	Key:  "prop_bdb8b673c3378f60",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀s:B. ∀L:set(num → num).",
		Hypotheses: []string{"finite(L)"},
		Conclusion: "site_restriction(R, {s}, site_diagonal(R, {s}, L), site_unit(R))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		finiteL Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		site := a.TermAs[Set[B]]("{s}")
		diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, {s}, L)")
		finiteSite := a.Have(
			"a single site is a finite set",
			"finite({s})",
			By(finite_set.FiniteSing.At(s)))
		diagonalOn := a.Have(
			"the diagonal is a tensor on the site",
			"site_tensor_on(R, {s}, site_diagonal(R, {s}, L))",
			By(
				R,
				finiteSite,
				finiteL,
				site_tensor.DiagonalOn.At(ring, site, site, L),
				set_order.SubsetRefl.At(site)))
		unitOn := a.Have(
			"so is the unit",
			"site_tensor_on(R, {s}, site_unit(R))",
			By(R, finiteSite, site_tensor.UnitOn.At(ring, site)))
		zeroLabelled := a.Have(
			"the zero label is a label of the unit at every site",
			"∀t:B. (λk:num. 0) ∈ site_unit(R).labels(t)",
			Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets())
		coefficientsAgree := a.Have(
			"every admissible word of the diagonal has the coefficient of the unit at the zero word",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions({s}, λt:B. λk:num. 0, site_diagonal(R, {s}, L).labels)",
				},
				Conclusion: "site_diagonal(R, {s}, L).coeff(y) = site_unit(R).coeff(λt:B. λk:num. 0)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun2[B, Nat, Nat]]()
				admissible := a.Simplified(
					a.Assume(),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(indexed_functions.IndexedFunctionsDef))
				parts := a.Conjuncts(
					a.Have(
						"y takes a label of L at s and the zero label elsewhere",
						"y(s) ∈ L ∧ (∀t:B. t ≠ s ⇒ y(t) = λk:num. 0)",
						BySets(Normalized, admissible)),
					"y takes a label of L at s",
					"y takes the zero label off s")
				labelAtSite, zeroOff := parts[0], parts[1]
				determined := a.Have(
					"y is determined by its label at s",
					"y = λt:B. COND(t ∈ {s}, y(s), λk:num. 0)",
					Derive(func(a *Argument) {
						a.Do(Funext())
						t := a.FixAs[B]()
						a.Show(
							"compare y with that word at s and off s",
							By(Normalized, zeroOff.At(t), set_basic.InSing.At(t, s)))
					}))
				diagonalWord := a.Have(
					"y is the diagonal word of a label of L",
					"∃l:(num → num). l ∈ L ∧ y = λt:B. COND(t ∈ {s}, l, λk:num. 0)",
					Witness(a.TermAs[Fun[Nat, Nat]]("y(s)")),
					By(labelAtSite, determined))
				a.Show(
					"the diagonal and the unit both give such a word the coefficient one",
					Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
					By(diagonalWord))
			}))
		a.Show(
			"the constant label map exhibits the diagonal as a restriction of the unit",
			By(
				R,
				zeroLabelled,
				coefficientsAgree,
				unitOn,
				diagonalOn,
				site_tensor.RestrictionByLabelMap.At(
					ring,
					site,
					diagonal,
					a.TermAs[SiteTensor[A, B]]("site_unit(R)"),
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("λt:B. λu:(num → num). λk:num. 0"))))
	}),
})}

// LocalDirectSumSubadditive — a spectral point on J prices a direct sum formed over a nonempty part
// S of J at most at the sum of the prices of its summands: it is a restriction of the direct sum
// formed over J, and a spectral point is monotone and additive on direct sums over J.
var LocalDirectSumSubadditive = localDirectSumSubadditiveThm{family.Add(registry.ProofEntry{
	Name: "LocalDirectSumSubadditive",
	Key:  "prop_bf1a56e61e345eae",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"S ≠ ∅",
			"asymptotic_spectrum(R, J, F)",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
		},
		Conclusion: "F(site_direct_sum(R, S, T, U)) ≤ F(T) + F(U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		F *Arrow[SiteTensor[A, B], Real],
		T, U *Expr[SiteTensor[A, B]],
		finiteJ, inside, nonempty, spectral, onT, onU Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		extra := a.TermAs[Set[B]]("J ∖ S")
		finiteExtra := a.Have(
			"finitely many sites of J lie outside S",
			"finite(J ∖ S)",
			By(finiteJ, finite_set.FiniteDiff.At(J, S)))
		extraOutside := a.Have(
			"they are outside S",
			"∀z:B. z ∈ J ∖ S ⇒ z ∉ S",
			BySets())
		restoredJ := a.Have(
			"adding them back gives J",
			"S ∪ (J ∖ S) = J",
			BySets(inside))
		fromAmbient := a.Have(
			"the direct sum over S is a restriction of the one over S ∪ (J ∖ S)",
			"site_restriction(R, "+
				"    S ∪ (J ∖ S), "+
				"    site_direct_sum(R, S, T, U), "+
				"    site_direct_sum(R, S ∪ (J ∖ S), T, U))",
			By(
				R,
				nonempty,
				onT,
				onU,
				finiteExtra,
				extraOutside,
				At(DirectSumRestrictsFromMoreSites, ring, S, T, U, extra)))
		firstOnJ := a.Have(
			"T lies on J",
			"site_tensor_on(R, J, T)",
			By(finiteJ, inside, onT, site_tensor.OnMono.At(ring, S, J, T)))
		secondOnJ := a.Have(
			"so does U",
			"site_tensor_on(R, J, U)",
			By(finiteJ, inside, onU, site_tensor.OnMono.At(ring, S, J, U)))
		fromJ := a.Have(
			"that is, of the one over J",
			"site_restriction(R, J, site_direct_sum(R, S, T, U), site_direct_sum(R, J, T, U))",
			By(Normalized, restoredJ, fromAmbient))
		a.Show(
			"monotonicity, then additivity over J",
			By(
				Normalized,
				spectral,
				firstOnJ,
				secondOnJ,
				fromJ,
				asymptotic_spectrum.SpectralMonotone.At(
					ring,
					J,
					F,
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, S, T, U)"),
					a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")),
				asymptotic_spectrum.SpectralDirectSum.At(ring, J, F, T, U)))
	}),
})}

// LocalSpectralComparison — over a field, if every normalized spectral point on a part S of the
// sites, with at least two sites, prices T at most at U, and S has positive binary width w in a
// spectral point F on J, then F(T) ≤ F(U) for positive F(U): spectral comparison on S gives powers
// Tⁿ restricting from k copies of Uⁿ with k subexponential in n, F charges the k copies at k^w, and
// such factors do not survive the n-th root.
var LocalSpectralComparison = localSpectralComparisonThm{family.Add(registry.ProofEntry{
	Name: "LocalSpectralComparison",
	Key:  "prop_f14559f9fd6d6c11",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J S:set(B). " +
			"∀F:(site_tensor(A, B) → real). " +
			"∀T U:site_tensor(A, B). " +
			"∀w:real.",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"finite(J)",
			"S ⊆ J",
			"2 ≤ card(S)",
			"asymptotic_spectrum(R, J, F)",
			"site_tensor_on(R, S, T)",
			"site_tensor_on(R, S, U)",
			"&0 < F(U)",
			"&0 < w",
			"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
			"∀G:(site_tensor(A, B) → real). G ∈ compact_spectrum(R, S) ⇒ G(T) ≤ G(U)",
		},
		Conclusion: "F(T) ≤ F(U)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// F charges a restriction of Tⁿ from k copies of Uⁿ on S at k^w.
			priceCopies := ctx.Lemma(Statement{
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
					"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
					"0 < k",
					"power_copies(R, S, T, U, n, k)",
				},
				Conclusion: "F(T) ^ n ≤ real_rpow(&k, w) * F(U) ^ n",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					J, S *Expr[Set[B]],
					F *Arrow[SiteTensor[A, B], Real],
					T, U *Expr[SiteTensor[A, B]],
					w *Expr[Real],
					n, k *Expr[Nat],
					finiteJ, inside, spectral, onT, onU, width, copiesPositive, copies Fact,
				) {
					ring := a.TermAs[RingOps[A]]("R")
					labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(k)")
					diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(k))")
					firstPower := a.TermAs[SiteTensor[A, B]]("site_power(R, T, n)")
					secondPower := a.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
					copiedPower := a.TermAs[SiteTensor[A, B]](
						"site_product(R, site_diagonal(R, S, number_labels(k)), site_power(R, U, n))")
					labelCount := a.Have(
						"the k copy labels form a finite set of size k",
						"finite(number_labels(k)) ∧ card(number_labels(k)) = k",
						By(site_tensor.NumberLabelsCard.At(k)))
					labelsNonempty := a.Have(
						"there is at least one copy label",
						"number_labels(k) ≠ ∅",
						ByArith(labelCount, copiesPositive, cardinality.CardEqZero.At(labels)))
					diagonalPrice := a.Have(
						"F prices the k copies at k^w",
						"F(site_diagonal(R, S, number_labels(k))) = real_rpow(&k, w)",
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
					diagonalOn := a.Have(
						"the copies form a tensor on J",
						"site_tensor_on(R, J, site_diagonal(R, S, number_labels(k)))",
						By(R, finiteJ, inside, labelCount, site_tensor.DiagonalOn.At(ring, J, S, labels)))
					firstOnJ := a.Have(
						"T lies on J",
						"site_tensor_on(R, J, T)",
						By(finiteJ, inside, onT, site_tensor.OnMono.At(ring, S, J, T)))
					secondOnJ := a.Have(
						"so does U",
						"site_tensor_on(R, J, U)",
						By(finiteJ, inside, onU, site_tensor.OnMono.At(ring, S, J, U)))
					secondPowerOn := a.Have(
						"and so does Uⁿ",
						"site_tensor_on(R, J, site_power(R, U, n))",
						By(
							Normalized,
							R,
							secondOnJ,
							site_tensor.PowerOn.At(ring, J, U, n),
							tensor_restriction.SitePowerDef.At(ring, U, n)))
					restrictsOnS := a.Have(
						"Tⁿ restricts from k copies of Uⁿ on S",
						"site_restriction(R, "+
							"    S, "+
							"    site_power(R, T, n), "+
							"    site_product(R, site_diagonal(R, S, number_labels(k)), site_power(R, U, n)))",
						By(copies, spectral_comparison.PowerCopiesDef.At(ring, S, T, U, n, k)))
					restrictsOnJ := a.Have(
						"so it does on J",
						"site_restriction(R, "+
							"    J, "+
							"    site_power(R, T, n), "+
							"    site_product(R, site_diagonal(R, S, number_labels(k)), site_power(R, U, n)))",
						By(
							restrictsOnS,
							inside,
							finiteJ,
							site_tensor.RestrictionMono.At(ring, S, J, firstPower, copiedPower)))
					firstPowerPrice := a.Have(
						"F prices Tⁿ at F(T)ⁿ",
						"F(site_power(R, T, n)) = F(T) ^ n",
						By(R, firstOnJ, spectral, tensor_restriction.SpectralPowerValue.At(ring, J, F, T, n)))
					secondPowerPrice := a.Have(
						"and Uⁿ at F(U)ⁿ",
						"F(site_power(R, U, n)) = F(U) ^ n",
						By(R, secondOnJ, spectral, tensor_restriction.SpectralPowerValue.At(ring, J, F, U, n)))
					a.Show(
						"F is monotone and multiplicative",
						By(
							firstPowerPrice,
							secondPowerPrice,
							diagonalPrice,
							secondPowerOn,
							diagonalOn,
							restrictsOnJ,
							spectral,
							asymptotic_spectrum.SpectralMonotone.At(ring, J, F, firstPower, copiedPower),
							asymptotic_spectrum.SpectralProduct.At(ring, J, F, diagonal, secondPower)))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J, S *Expr[Set[B]],
				F *Arrow[SiteTensor[A, B], Real],
				T, U *Expr[SiteTensor[A, B]],
				w *Expr[Real],
				fieldExists, finiteJ, inside, twoSites, spectral, onT, onU, secondPositive, widthPositive, width,
				localOrder Fact,
			) {
				finiteS := a.Have(
					"S is finite",
					"finite(S)",
					By(finiteJ, inside, finite_set.FiniteSubset.At(S, J)))
				smallCopies := a.Have(
					"spectral comparison on S gives copy counts subexponential in the degree",
					Statement{
						Binders:    "∀e:real.",
						Hypotheses: []string{"&0 < e"},
						Conclusion: "∃N:num. ∀n:num. " +
							"    N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, S, T, U, n, k)",
					},
					By(
						fieldExists,
						finiteS,
						twoSites,
						onT,
						onU,
						localOrder,
						spectral_comparison.SpectralComparison.At(R, S, T, U)))
				D, presentation := a.UnpackAs[field.FieldOps[A]](fieldExists, "D")
				commutative := a.Have(
					"the field makes R a commutative ring",
					"comm_ring_on(R)",
					By(Normalized, presentation, field.RingOn.At(D)))
				priceFactors := a.Have(
					"so F(T)ⁿ is at most k^w·F(U)ⁿ with log k at most εn",
					Statement{
						Binders:    "∀e:real.",
						Hypotheses: []string{"&0 < e"},
						Conclusion: "∃n k:num. 0 < n ∧ 0 < k ∧ log(&k) ≤ e * &n ∧ F(T) ^ n ≤ real_rpow(&k, w) * F(U) ^ n",
					},
					Derive(func(a *Argument) {
						e := a.FixAs[Real]()
						positive := a.Assume()
						_, threshold := a.ObtainAs[Nat](
							"choose a degree from which the copies cost at most ε per degree",
							"∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, S, T, U, n, k)",
							By(smallCopies.At(e), positive))
						degree := a.TermAs[Nat]("suc(N)")
						beyond := a.Have(
							"suc(N) lies beyond N",
							"N ≤ suc(N)",
							ByArith())
						k, chosen := a.ObtainAs[Nat](
							"take the copies at the positive degree suc(N)",
							"∃k:num. 0 < k ∧ log(&k) ≤ e * &suc(N) ∧ power_copies(R, S, T, U, suc(N), k)",
							By(threshold.At(degree), beyond))
						a.Take(degree)
						a.Take(k)
						a.Show(
							"F charges the copies at k^w",
							ByArith(
								commutative,
								finiteJ,
								inside,
								spectral,
								onT,
								onU,
								width,
								chosen,
								At(priceCopies, R, J, S, F, T, U, w, degree, k)))
					}))
				a.Show(
					"such factors keep the order of F(T) and F(U)",
					By(
						secondPositive,
						widthPositive,
						priceFactors,
						At(RpowSubexponentialFactorsKeepOrder, a.TermAs[Real]("F(T)"), a.TermAs[Real]("F(U)"), w)))
			})
		}),
})}
