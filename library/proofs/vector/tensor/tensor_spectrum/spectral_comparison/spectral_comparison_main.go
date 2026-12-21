package spectral_comparison

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/strassen_preorder"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/cut_rank"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// SpectralComparison identifies subexponential tensor restriction with
// comparison on normalized spectral points and absorbs the copies under a strict gap.
var SpectralComparison = spectralComparisonThm{family.Add(registry.ProofEntry{
	Name: "SpectralComparison",
	Key:  "prop_9a2784f8372090dd",
	Reading: "On a finite set of at least two sites, the normalized tensor spectrum is compact and " +
		"nonempty. Spectral comparison is equivalent to restriction of powers with subexponentially " +
		"many copies. Strict comparison eventually gives restriction without extra copies.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "compact_in(spectrum_topology(R, J), compact_spectrum(R, J)) ∧ " +
			"compact_spectrum(R, J) ≠ ∅ ∧ " +
			"((∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) ≤ f(U)) ⇔ " +
			"    ∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)) ∧ " +
			"((∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) < f(U)) ⇒ " +
			"    ∃N:num. ∀n:num. N ≤ n ⇒ site_restriction(R, J, site_power(R, T, n), site_power(R, U, n)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// Powers and copies read in the classes.
			tensorClassPower := ctx.Lemma(Statement{
				Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀n:num.",
				Hypotheses: []string{"site_tensor_on(R, J, T)"},
				Conclusion: "«powerClass»(R, J, T, n) = «restrictionClass»(R, J, site_power(R, T, n))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T *Expr[SiteTensor[A, B]],
				onT Fact,
				n *Expr[Nat],
			) {
				ops := a.TermAs[RingOps[A]]("R")
				a.Induct(n)
				a.Base(
					"the zeroth power of the class is the unit class, the class of the zeroth power",
					Simp(Fwd(tensor_restriction.SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
					Refl())
				a.Step(
					"one more factor of the class is the class of one more factor",
					func(b *Argument, previous Fact) {
						powerOn := b.Have(
							"the tensor power lies on the sites",
							"site_tensor_on(R, J, site_power(R, T, n))",
							By(
								Normalized,
								onT,
								At(site_tensor.PowerOn.Read(R), J, T, n),
								tensor_restriction.SitePowerDef.At(ops, T, n)))
						classStep := b.Have(
							"the next power of the class multiplies by the class",
							"«powerClass»(R, J, T, suc(n)) = "+
								"«classProduct»(R, J, «restrictionClass»(R, J, T), «powerClass»(R, J, T, n))",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							Refl())
						tensorStep := b.Have(
							"the next tensor power multiplies by the tensor",
							"site_power(R, T, suc(n)) = site_product(R, T, site_power(R, T, n))",
							Simp(Fwd(tensor_restriction.SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
							Refl())
						productClass := b.Have(
							"the product of the classes is the class of the product",
							"«classProduct»(R, "+
								"    J, "+
								"    «restrictionClass»(R, J, T), "+
								"    «restrictionClass»(R, J, site_power(R, T, n))) = "+
								"«restrictionClass»(R, J, site_product(R, T, site_power(R, T, n)))",
							By(
								R,
								onT,
								powerOn,
								TensorClassProduct.At(ops, J, T, b.TermAs[SiteTensor[A, B]]("site_power(R, T, n)"))))
						b.Show(
							"combine with the induction hypothesis",
							By(productClass, previous, classStep, tensorStep))
					})
			})
			classComparisonWithCopies := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n k:num.",
				Hypotheses: []string{
					"finite(J)",
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
				},
				Conclusion: "«classOrder»(R, " +
					"    J, " +
					"    «powerClass»(R, J, T, n), " +
					"    «classProduct»(R, " +
					"        J, " +
					"        «restrictionClass»(R, J, site_diagonal(R, J, number_labels(k))), " +
					"        «powerClass»(R, J, U, n))) ⇔ " +
					"power_copies(R, J, T, U, n, k)",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				n, k *Expr[Nat],
				finiteJ, onT, onU Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				copies := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(k))")
				targetPower := a.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
				powersOn := a.Have(
					"the two tensor powers lie on the sites",
					"site_tensor_on(R, J, site_power(R, T, n)) ∧ site_tensor_on(R, J, site_power(R, U, n))",
					By(
						Normalized,
						onT,
						onU,
						At(site_tensor.PowerOn.Read(R), J, T, n),
						At(site_tensor.PowerOn.Read(R), J, U, n),
						tensor_restriction.SitePowerDef.At(ops, T, n),
						tensor_restriction.SitePowerDef.At(ops, U, n)))
				sourcePower := a.Have(
					"the power of the source class is the class of the source power",
					"«powerClass»(R, J, T, n) = «restrictionClass»(R, J, site_power(R, T, n))",
					By(R, onT, At(tensorClassPower, ops, J, T, n)))
				targetClassPower := a.Have(
					"the power of the target class is the class of the target power",
					"«powerClass»(R, J, U, n) = «restrictionClass»(R, J, site_power(R, U, n))",
					By(R, onU, At(tensorClassPower, ops, J, U, n)))
				copiesOn := a.Have(
					"the diagonal of k copies lies on the sites",
					"site_tensor_on(R, J, site_diagonal(R, J, number_labels(k)))",
					By(finiteJ, site_tensor.NumberedDiagonalOn.Read(R).At(J, k)))
				withCopiesOn := a.Have(
					"the copies of the target power lie on the sites",
					"site_tensor_on(R, J, site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n)))",
					By(copiesOn, powersOn, At(site_tensor.ProductOn.Read(R), J, copies, targetPower)))
				withCopies := a.Have(
					"the class of the copies times the target class is the class of the copies of the target power",
					"«classProduct»(R, "+
						"    J, "+
						"    «restrictionClass»(R, J, site_diagonal(R, J, number_labels(k))), "+
						"    «restrictionClass»(R, J, site_power(R, U, n))) = "+
						"«restrictionClass»(R, "+
						"    J, "+
						"    site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n)))",
					By(R, copiesOn, powersOn, TensorClassProduct.At(ops, J, copies, targetPower)))
				byRepresentatives := a.Have(
					"compare the classes by their representatives",
					"«classOrder»(R, "+
						"    J, "+
						"    «restrictionClass»(R, J, site_power(R, T, n)), "+
						"    «restrictionClass»(R, "+
						"        J, "+
						"        site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n)))) ⇔ "+
						"power_copies(R, J, T, U, n, k)",
					By(
						powersOn,
						withCopiesOn,
						TensorClassOrder.At(ops, J, a.TermAs[SiteTensor[A, B]](
							"site_power(R, T, n)"), a.TermAs[SiteTensor[A, B]](
							"site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n))")),
						PowerCopiesDef.At(ops, J, T, U, n, k)))
				a.Show(
					"read the comparison of classes as copies of the target power",
					sourcePower.Rw(),
					targetClassPower.Rw(),
					withCopies.Rw(),
					By(byRepresentatives))
			})
			tensorRestrictionReadsQuotientPowerOrder := ctx.Lemma(Statement{
				Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀n k:num.",
				Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
				Conclusion: "«classOrder»(R, J, «powerClass»(R, J, T, n), «powerClass»(R, J, U, k)) ⇔ " +
					"site_restriction(R, J, site_power(R, T, n), site_power(R, U, k))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				n, k *Expr[Nat],
				onT, onU Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				powersOn := a.Have(
					"both powers lie on the sites",
					"site_tensor_on(R, J, site_power(R, T, n)) ∧ site_tensor_on(R, J, site_power(R, U, k))",
					By(
						Normalized,
						onT,
						onU,
						At(site_tensor.PowerOn.Read(R), J, T, n),
						At(site_tensor.PowerOn.Read(R), J, U, k),
						tensor_restriction.SitePowerDef.At(ops, T, n),
						tensor_restriction.SitePowerDef.At(ops, U, k)))
				sourcePower := a.Have(
					"the power of the source class is the class of the source power",
					"«powerClass»(R, J, T, n) = «restrictionClass»(R, J, site_power(R, T, n))",
					By(R, onT, At(tensorClassPower, ops, J, T, n)))
				targetPower := a.Have(
					"the power of the target class is the class of the target power",
					"«powerClass»(R, J, U, k) = «restrictionClass»(R, J, site_power(R, U, k))",
					By(R, onU, At(tensorClassPower, ops, J, U, k)))
				a.Show(
					"compare the classes of the powers by the powers themselves",
					sourcePower.Rw(),
					targetPower.Rw(),
					By(
						powersOn,
						TensorClassOrder.At(
							ops,
							J,
							a.TermAs[SiteTensor[A, B]]("site_power(R, T, n)"),
							a.TermAs[SiteTensor[A, B]]("site_power(R, U, k)"))))
			})
			binaryRestrictionReadsQuotientPowerOrder := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀U:site_tensor(A, B). ∀s h:num.",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(R, J, U)",
					"site_restriction(R, " +
						"    J, " +
						"    site_diagonal(R, J, number_labels(2)), " +
						"    site_power(R, site_power(R, U, s), h))",
				},
				Conclusion: "«classOrder»(R, J, «numeralClass»(R, J, 2), «powerClass»(R, J, U, s * h))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				U *Expr[SiteTensor[A, B]],
				s, h *Expr[Nat],
				finiteJ, nonempty, onU, binaryBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				block := a.TermAs[SiteTensor[A, B]]("site_power(R, U, s)")
				blockOn := a.Have(
					"the s-th power lies on the sites",
					"site_tensor_on(R, J, site_power(R, U, s))",
					By(
						Normalized,
						onU,
						At(site_tensor.PowerOn.Read(R), J, U, s),
						tensor_restriction.SitePowerDef.At(ops, U, s)))
				blockClass := a.Have(
					"its class is the s-th power of the class",
					"«powerClass»(R, J, U, s) = «restrictionClass»(R, J, site_power(R, U, s))",
					By(R, onU, At(tensorClassPower, ops, J, U, s)))
				repeatedOn := a.Have(
					"so does its h-th power",
					"site_tensor_on(R, J, site_power(R, site_power(R, U, s), h))",
					By(
						blockOn,
						At(site_tensor.PowerOn.Read(R), J, block, h),
						tensor_restriction.SitePowerDef.At(ops, block, h)))
				repeatedClass := a.Have(
					"whose class is the h-th power of the class of the s-th power",
					"«powerClass»(R, J, site_power(R, U, s), h) = "+
						"«restrictionClass»(R, J, site_power(R, site_power(R, U, s), h))",
					By(R, blockOn, At(tensorClassPower, ops, J, block, h)))
				inClasses := a.Have(
					"the restriction compares the classes",
					"«classOrder»(R, "+
						"    J, "+
						"    «restrictionClass»(R, J, site_diagonal(R, J, number_labels(2))), "+
						"    «restrictionClass»(R, J, site_power(R, site_power(R, U, s), h)))",
					By(
						finiteJ,
						site_tensor.NumberedDiagonalOn.Read(R).At(J, a.TermAs[Nat]("2")),
						repeatedOn,
						binaryBelow,
						TensorClassOrder.At(
							ops,
							J,
							a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(2))"),
							a.TermAs[SiteTensor[A, B]]("site_power(R, site_power(R, U, s), h)"))))
				two := a.Have(
					"the numeral class of two is the class of the binary diagonal",
					"«numeralClass»(R, J, 2) = «restrictionClass»(R, J, site_diagonal(R, J, number_labels(2)))",
					By(R, finiteJ, nonempty, TensorNumeralClassDiagonal.At(ops, J, a.TermAs[Nat]("2"))))
				productMonoid := a.Have(
					"the classes form a commutative monoid under the product",
					"comm_monoid_on(«tensorClasses»(R, J), «classProduct»(R, J), «unitClass»(R, J))",
					By(R, finiteJ, TensorClassProductMonoid.At(ops, J)))
				exponents := a.Have(
					"powers of a power multiply exponents",
					"monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «powerClass»(R, J, U, s), h) = "+
						"«powerClass»(R, J, U, s * h)",
					By(
						onU,
						TensorClassInQuotient.At(ops, J, U),
						At(
							comm_monoid.PowPowOn.Read(productMonoid),
							a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"),
							s,
							h)))
				a.Show(
					"rewrite the numeral and the repeated power",
					By(blockClass, repeatedClass, exponents, two, inClasses))
			})
			// The spectrum: a character of the classes is a normalized spectral point, so the spectrum is nonempty.
			normalizedSpectrumNonempty := ctx.Lemma(Statement{
				Binders:    "∀R:comm_ring_on(A). ∀J:set(B).",
				Hypotheses: []string{"finite(J)", "J ≠ ∅", "«tensorStrassenOrder»(R, J)"},
				Conclusion: "compact_spectrum(R, J) ≠ ∅",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				finiteSites, nonempty, order Fact,
			) {
				character, isCharacter := a.ObtainAs[Fun[Set[SiteTensor[A, B]], Real]](
					"the Strassen order of the classes has a character",
					"∃χ:(set(site_tensor(A, B)) → real). strassen_character(«tensorOrder»(R, J), χ)",
					By(
						order,
						strassen_preorder.StrassenOrderHasCharacter.Inst[Set[SiteTensor[A, B]]]().At(
							a.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(R, J)"))))
				point := a.Have(
					"the character read on classes is a normalized spectral point",
					"(λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), χ(«restrictionClass»(R, J, S)), &0)) ∈ "+
						"compact_spectrum(R, J)",
					By(
						R,
						finiteSites,
						nonempty,
						isCharacter,
						TensorClassCharacterSpectrumPoint.At(a.TermAs[RingOps[A]]("R"), J, character)))
				a.Show(
					"the spectrum has a point",
					BySets(point))
			})
			spectralOrderImpliesSmallCopyRate := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀e:real.",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
					"«tensorStrassenOrder»(R, J)",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) ≤ f(U)",
					"&0 < e",
				},
				Conclusion: "∃N:num. ∀n:num. " +
					"    N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, order, belowEverywhere Fact,
				e *Expr[Real],
				positive Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				record := a.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(R, J)")
				classT := a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)")
				classU := a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)")
				charactersCompare := a.Have(
					"every character of the classes compares the source class below the target class",
					Statement{
						Binders:    "∀f:(set(site_tensor(A, B)) → real).",
						Hypotheses: []string{"strassen_character(«tensorOrder»(R, J), f)"},
						Conclusion: "f(«restrictionClass»(R, J, T)) ≤ f(«restrictionClass»(R, J, U))",
					},
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[Set[SiteTensor[A, B]], Real]]("f")
						character := b.Assume()
						price := b.TermAs[Fun[SiteTensor[A, B], Real]](
							"λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)")
						spectralPoint := b.Have(
							"the character read on representatives is a normalized spectral point",
							"(λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)) ∈ "+
								"compact_spectrum(R, J)",
							By(R, finiteJ, nonempty, character, TensorClassCharacterSpectrumPoint.At(ops, J, f)))
						b.Show(
							"the spectral point compares the source and the target",
							By(onT, onU, spectralPoint, belowEverywhere.At(price)))
					}))
				asymptotic := a.Have(
					"so the source class is asymptotically below the target class",
					"subexp_copies(«tensorOrder»(R, J), «restrictionClass»(R, J, T), «restrictionClass»(R, J, U))",
					By(
						order,
						charactersCompare,
						TensorClassInQuotient.At(ops, J, T),
						TensorClassInQuotient.At(ops, J, U),
						onT,
						onU,
						strassen_preorder.StrassenPreorder.At(record, classT, classU)))
				N, eventually := a.ObtainAs[Nat](
					"at the rate e the asymptotic comparison holds from some exponent on",
					"∃N:num. ∀n:num. "+
						"    N ≤ n ⇒ "+
						"    ∃k:num. "+
						"        0 < k ∧ "+
						"        log(&k) ≤ e * &n ∧ "+
						"        «classOrder»(R, "+
						"            J, "+
						"            «powerClass»(R, J, T, n), "+
						"            «classProduct»(R, J, «numeralClass»(R, J, k), «powerClass»(R, J, U, n)))",
					By(asymptotic, positive, strassen_preorder.SubexpCopiesDef.At(record, classT, classU)))
				a.Take(N)
				n := a.FixAs[Nat]("n")
				past := a.Assume()
				k, copies := a.ObtainAs[Nat](
					"take the copy count at the exponent n",
					"∃k:num. "+
						"    0 < k ∧ "+
						"    log(&k) ≤ e * &n ∧ "+
						"    «classOrder»(R, "+
						"        J, "+
						"        «powerClass»(R, J, T, n), "+
						"        «classProduct»(R, J, «numeralClass»(R, J, k), «powerClass»(R, J, U, n)))",
					By(eventually.At(n), past))
				a.Take(k)
				a.Show(
					"the copy count is small and gives the comparison of powers",
					SplitConj(
						Case(
							"the count is positive and below the rate",
							By(copies)),
						Case(
							"the comparison of classes is a comparison with k copies",
							Derive(func(b *Argument) {
								b.Show(
									"the numeral class of k is that of the diagonal with k "+
										"labels: read the comparison as copies of the target power",
									By(
										R,
										finiteJ,
										nonempty,
										onT,
										onU,
										TensorNumeralClassDiagonal.At(ops, J, k),
										copies,
										At(classComparisonWithCopies, ops, J, T, U, n, k)))
							}))))
			})
			nonStrictTensorComparison := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"2 ≤ card(J)",
					"site_tensor_on(field_ring(F), J, T)",
					"site_tensor_on(field_ring(F), J, U)",
				},
				Conclusion: "compact_in(spectrum_topology(field_ring(F), J), " +
					"    compact_spectrum(field_ring(F), J)) ∧ " +
					"compact_spectrum(field_ring(F), J) ≠ ∅ ∧ " +
					"((∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ f(T) ≤ f(U)) ⇔ " +
					"    ∀e:real. " +
					"        &0 < e ⇒ " +
					"        ∃N:num. ∀n:num. " +
					"            N ≤ n ⇒ " +
					"            ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(field_ring(F), J, T, U, n, k))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, twoSites, onT, onU Fact,
			) {
				ops := a.TermAs[RingOps[A]]("field_ring(F)")
				ring := field.RingOn.Read(F)
				order := a.Have(
					"the classes carry a Strassen order",
					"«tensorStrassenOrder»(field_ring(F), J)",
					By(F, finiteJ, nonempty, twoSites, TensorClassesStrassenOrder.At(a.TermAs[FieldOps[A]]("F"), J)))
				a.Show(
					"compactness, nonemptiness, and comparison over the field",
					SplitConjAll(
						Case(
							"closed normalized prices in the bounded coordinate product",
							By(ring, finiteJ, nonempty, NormalizedSpectrumCompact.At(ops, J))),
						Case(
							"the tensor quotient has a normalized spectral point",
							By(ring, finiteJ, nonempty, order, At(normalizedSpectrumNonempty, ops, J))),
						Case(
							"spectral inequalities and subexponential copy restrictions",
							Derive(func(b *Argument) {
								b.Iff()
								b.Forward(
									"spectral comparison gives the copy rate",
									func(c *Argument, compares Fact) {
										rate := c.FixAs[Real]("rate")
										positiveRate := c.Assume()
										c.Show(
											"lift to quotient characters and compare quotient powers",
											By(
												ring,
												finiteJ,
												nonempty,
												onT,
												onU,
												order,
												compares,
												positiveRate,
												At(spectralOrderImpliesSmallCopyRate, ops, J, T, U, rate)))
									})
								b.Backward(
									"subexponential copies give the spectral inequality",
									func(c *Argument, rate Fact) {
										f := c.FixAs[Fun[SiteTensor[A, B], Real]]("f")
										normalized := c.Assume()
										spectral := c.Have(
											"the normalized coordinate is a spectral point",
											"asymptotic_spectrum(field_ring(F), J, f)",
											BySets(normalized, CompactSpectrumDef.At(ops, J)))
										c.Show(
											"apply the spectral point to copied powers",
											By(
												ring,
												finiteJ,
												nonempty,
												onT,
												onU,
												rate,
												spectral,
												SubexponentialRestrictionMonotone.At(ops, J, T, U, f)))
									})
							}))))
			})
			// Strict comparison: a uniform gap, uniform copies, and spare target factors absorbing them.
			coordinateContinuous := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(R, J, T)"},
				Conclusion: "continuous_map(«pointwiseTopology», " +
					"    real_topology, " +
					"    λf:(site_tensor(A, B) → real). f(T))",
			}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
				a.Show(
					"the tensor is a coordinate of the product, and a "+
						"coordinate projection of a product topology is continuous",
					BySets(
						onT,
						At(
							product_topology.IndexedProjectionContinuous.Inst(
								TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
							a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)"),
							a.TermAs[Fun[SiteTensor[A, B], Real]]("λX:site_tensor(A, B). &0"),
							a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λX:site_tensor(A, B). real_topology"),
							T)))
			})
			positiveGapOnCompactSpectrum := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
					"compact_spectrum(R, J) ≠ ∅",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃e:real. " +
					"    &0 < e ∧ (∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ e ≤ f(U) - f(T))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, someSpectrum, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				coordinates := a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("«pointwiseTopology»")
				spectrum := a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(R, J)")
				topology := a.Have(
					"the coordinate product of real lines is a topology",
					"is_topology(«pointwiseTopology»)",
					By(product_topology.IndexedProductTopology.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()).At(
						a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)"),
						a.TermAs[Fun[SiteTensor[A, B], Real]]("λT:site_tensor(A, B). &0"),
						a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λX:site_tensor(A, B). real_topology"))))
				difference := a.Have(
					"the prices of the source and of the target are continuous coordinates, and so is their difference",
					"continuous_map(«pointwiseTopology», real_topology, λf:(site_tensor(A, B) → real). f(U) - f(T))",
					By(
						topology,
						onT,
						At(coordinateContinuous, ops, J, T),
						onU,
						At(coordinateContinuous, ops, J, U),
						real_valued.ContinuousRealSub.Inst[Fun[SiteTensor[A, B], Real]]().At(
							coordinates,
							a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(U)"),
							a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)"))))
				compactSpectrum := a.Have(
					"the normalized spectrum is compact",
					"compact_in(spectrum_topology(R, J), compact_spectrum(R, J))",
					By(R, finiteJ, nonempty, NormalizedSpectrumCompact.At(ops, J)))
				compactInCoordinates := a.Have(
					"and compact in the coordinate product, whose subspace its topology is",
					"compact_in(«pointwiseTopology», compact_spectrum(R, J))",
					By(
						compactSpectrum,
						SpectrumTopologyDef.At(ops, J),
						set_order.SubsetRefl.Inst[Fun[SiteTensor[A, B], Real]]().At(spectrum),
						compact.CompactInSubtopology.Inst[Fun[SiteTensor[A, B], Real]]().At(
							coordinates, spectrum, spectrum)))
				p, minimum := a.ObtainAs[Fun[SiteTensor[A, B], Real]](
					"the difference attains its minimum on the nonempty compact spectrum",
					"∃p:(site_tensor(A, B) → real). "+
						"    p ∈ compact_spectrum(R, J) ∧ "+
						"    (∀q:(site_tensor(A, B) → real). q ∈ compact_spectrum(R, J) ⇒ p(U) - p(T) ≤ q(U) - q(T))",
					By(
						difference,
						compactInCoordinates,
						someSpectrum,
						real_valued.ContinuousCompactMinimum.Inst[Fun[SiteTensor[A, B], Real]]().At(
							coordinates,
							a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(U) - f(T)"),
							spectrum)))
				a.Take(a.TermAs[Real]("p(U) - p(T)"))
				a.Show(
					"the minimal difference is the gap",
					SplitConj(
						Case(
							"it is positive, the comparison being strict at the minimizing point",
							ByArith(Normalized, minimum, strictlyBelow.At(p))),
						Case(
							"it lies below every difference",
							By(minimum))))
			})
			uniformStrictTensorCopies := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
					"«tensorStrassenOrder»(R, J)",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃k:num. 0 < k ∧ (∀n:num. 0 < n ⇒ power_copies(R, J, T, U, n, k))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, order, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				charactersSeparate := a.Have(
					"every character of the classes puts the source class strictly below the target class",
					Statement{
						Binders:    "∀f:(set(site_tensor(A, B)) → real).",
						Hypotheses: []string{"strassen_character(«tensorOrder»(R, J), f)"},
						Conclusion: "f(«restrictionClass»(R, J, T)) < f(«restrictionClass»(R, J, U))",
					},
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[Set[SiteTensor[A, B]], Real]]("f")
						character := b.Assume()
						price := b.TermAs[Fun[SiteTensor[A, B], Real]](
							"λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)")
						spectralPoint := b.Have(
							"the character read on representatives is a normalized spectral point",
							"(λS:site_tensor(A, B). COND(site_tensor_on(R, J, S), f(«restrictionClass»(R, J, S)), &0)) ∈ "+
								"compact_spectrum(R, J)",
							By(R, finiteJ, nonempty, character, TensorClassCharacterSpectrumPoint.At(ops, J, f)))
						b.Show(
							"the spectral point compares the source and the target strictly",
							By(onT, onU, spectralPoint, strictlyBelow.At(price)))
					}))
				k, copies := a.ObtainAs[Nat](
					"strict comparison of the two classes under every "+
						"character gives one copy count for every positive power",
					"∃k:num. "+
						"    0 < k ∧ "+
						"    (∀n:num. "+
						"        0 < n ⇒ "+
						"        «classOrder»(R, "+
						"            J, "+
						"            «powerClass»(R, J, T, n), "+
						"            «classProduct»(R, J, «numeralClass»(R, J, k), «powerClass»(R, J, U, n))))",
					By(
						order,
						charactersSeparate,
						onT,
						TensorClassInQuotient.At(ops, J, T),
						onU,
						TensorClassInQuotient.At(ops, J, U),
						strassen_preorder.StrictCopies.At(
							a.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(R, J)"),
							a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
							a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"))))
				a.Take(k)
				a.Show(
					"take that copy count",
					SplitConj(
						Case(
							"the copy count is positive",
							By(copies)),
						Case(
							"each positive power is below k copies of the target power",
							Derive(func(b *Argument) {
								n := b.FixAs[Nat]("n")
								positive := b.Assume()
								b.Show(
									"read the comparison of classes as copies of the target power",
									By(
										R,
										finiteJ,
										nonempty,
										onT,
										onU,
										TensorNumeralClassDiagonal.At(ops, J, k),
										copies,
										positive,
										At(
											classComparisonWithCopies,
											ops,
											J,
											T,
											U,
											n,
											k)))
							}))))
			})
			strictTensorBlockGap := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(field_ring(F), J, T)",
					"site_tensor_on(field_ring(F), J, U)",
					"site_nonzero(field_ring(F), T)",
					"compact_spectrum(field_ring(F), J) ≠ ∅",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃d:num. " +
					"    0 < d ∧ " +
					"    (∀f:(site_tensor(A, B) → real). " +
					"        f ∈ compact_spectrum(field_ring(F), J) ⇒ " +
					"        f(site_power(field_ring(F), T, d + 1)) < f(site_power(field_ring(F), U, d)))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, nonzero, someSpectrum, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("field_ring(F)")
				words := a.TermAs[Real]("&card(«Words»(J, T.labels))")
				ring := a.Have(
					"the field operations give a commutative ring",
					"comm_ring_on(field_ring(F))",
					By(F, At(field.RingOn.Inst[A](), a.TermAs[FieldOps[A]]("F"))))
				bounds := a.Have(
					"the source price lies between one and the number of its words",
					Statement{
						Binders:    "∀f:(site_tensor(A, B) → real).",
						Hypotheses: []string{"f ∈ compact_spectrum(field_ring(F), J)"},
						Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(«Words»(J, T.labels))",
					},
					By(F, nonempty, onT, nonzero, At(NonzeroTensorPriceBounds, a.TermAs[FieldOps[A]]("F"), J, T)))
				wordsPositive := a.Have(
					"the source has a word",
					"&0 < &card(«Words»(J, T.labels))",
					Derive(func(b *Argument) {
						p, inSpectrum := b.ObtainAs[Fun[SiteTensor[A, B], Real]](
							"take a normalized spectral point",
							"∃p:(site_tensor(A, B) → real). p ∈ compact_spectrum(field_ring(F), J)",
							By(
								someSpectrum,
								set_basic.MemberNotEmpty.Inst[Fun[SiteTensor[A, B], Real]]().At(
									b.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(field_ring(F), J)"))))
						b.Show(
							"its price at the source is at least one and at most the number of words",
							ByArith(Normalized, inSpectrum, bounds.At(p)))
					}))
				e, gap := a.ObtainAs[Real](
					"on the compact spectrum the strict comparison has a uniform gap",
					"∃e:real. "+
						"    &0 < e ∧ "+
						"    (∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ e ≤ f(U) - f(T))",
					By(
						ring,
						finiteJ,
						nonempty,
						someSpectrum,
						strictlyBelow,
						onT,
						onU,
						At(
							positiveGapOnCompactSpectrum,
							ops,
							J,
							T,
							U)))
				d, overtake := a.ObtainAs[Nat](
					"one exponent makes shifted powers overtake across that gap",
					"∃d:num. "+
						"    0 < d ∧ "+
						"    (∀x y:real. &0 < x ∧ x ≤ &card(«Words»(J, T.labels)) ∧ x + e ≤ y ⇒ x ^ (d + 1) < y ^ d)",
					By(gap, wordsPositive, real_pow.ShiftedPowersOvertake.At(e, words)))
				a.Take(d)
				a.Show(
					"that exponent separates the powers at every spectral point",
					SplitConj(
						Case(
							"the exponent is positive",
							By(overtake)),
						Case(
							"at each spectral point the price of a power is the power of the price",
							Derive(func(b *Argument) {
								f := b.FixAs[Fun[SiteTensor[A, B], Real]]("f")
								inSpectrum := b.Assume()
								spectral := b.Have(
									"a normalized spectral point is an asymptotic spectral point",
									"asymptotic_spectrum(field_ring(F), J, f)",
									BySets(inSpectrum, CompactSpectrumDef.At(ops, J)))
								sourcePower := b.Have(
									"the price of the source power",
									"f(site_power(field_ring(F), T, d + 1)) = f(T) ^ (d + 1)",
									By(
										ring,
										spectral,
										onT,
										tensor_restriction.SpectralPowerValue.At(ops, J, f, T, b.TermAs[Nat]("d + 1"))))
								targetPower := b.Have(
									"the price of the target power",
									"f(site_power(field_ring(F), U, d)) = f(U) ^ d",
									By(ring, spectral, onU, tensor_restriction.SpectralPowerValue.At(ops, J, f, U, d)))
								overtaken := b.Have(
									"the prices are positive, bounded and shifted by the gap",
									"f(T) ^ (d + 1) < f(U) ^ d",
									ByArith(Normalized, inSpectrum, overtake, bounds.At(f), gap))
								b.Show(
									"rewrite the prices of the powers",
									By(sourcePower, targetPower, overtaken))
							}))))
			})
			targetPowerAboveBinaryDiagonal := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(field_ring(F), J, T)",
					"site_tensor_on(field_ring(F), J, U)",
					"site_nonzero(field_ring(F), T)",
					"compact_spectrum(field_ring(F), J) ≠ ∅",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃h:num. " +
					"    0 < h ∧ " +
					"    (∀f:(site_tensor(A, B) → real). " +
					"        f ∈ compact_spectrum(field_ring(F), J) ⇒ " +
					"        f(site_diagonal(field_ring(F), J, number_labels(2))) < " +
					"        f(site_power(field_ring(F), U, h)))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, nonzero, someSpectrum, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("field_ring(F)")
				ring := a.Have(
					"the field operations give a commutative ring",
					"comm_ring_on(field_ring(F))",
					By(F, At(field.RingOn.Inst[A](), a.TermAs[FieldOps[A]]("F"))))
				bounds := a.Have(
					"the source price is at least one",
					Statement{
						Binders:    "∀f:(site_tensor(A, B) → real).",
						Hypotheses: []string{"f ∈ compact_spectrum(field_ring(F), J)"},
						Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(«Words»(J, T.labels))",
					},
					By(F, nonempty, onT, nonzero, At(NonzeroTensorPriceBounds, a.TermAs[FieldOps[A]]("F"), J, T)))
				e, gap := a.ObtainAs[Real](
					"on the compact spectrum the strict comparison has a uniform gap",
					"∃e:real. "+
						"    &0 < e ∧ "+
						"    (∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ e ≤ f(U) - f(T))",
					By(
						ring,
						finiteJ,
						nonempty,
						someSpectrum,
						strictlyBelow,
						onT,
						onU,
						At(
							positiveGapOnCompactSpectrum,
							ops,
							J,
							T,
							U)))
				h, many := a.ObtainAs[Nat](
					"by the Archimedean property some number of gaps exceeds one",
					"∃h:num. &1 < &h * e",
					By(gap, At(real_archimedean.Archimedean, e, a.TermAs[Real]("&1"))))
				a.Take(h)
				a.Show(
					"that many factors of the target outweigh the binary diagonal",
					SplitConj(
						Case(
							"the exponent is positive",
							ByArith(Normalized, many)),
						Case(
							"at each spectral point the target power is priced above two",
							Derive(func(b *Argument) {
								f := b.FixAs[Fun[SiteTensor[A, B], Real]]("f")
								inSpectrum := b.Assume()
								spectral := b.Have(
									"a normalized spectral point is an asymptotic spectral point",
									"asymptotic_spectrum(field_ring(F), J, f)",
									BySets(inSpectrum, CompactSpectrumDef.At(ops, J)))
								binary := b.Have(
									"the binary diagonal is priced two",
									"f(site_diagonal(field_ring(F), J, number_labels(2))) = &2",
									By(
										finiteJ,
										nonempty,
										spectral,
										At(site_tensor.NumberLabelsCard, b.TermAs[Nat]("2")),
										At(
											asymptotic_spectrum.SpectralDiagonal.Read(ring),
											J,
											f,
											b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)"))))
								targetPower := b.Have(
									"the price of the target power is the power of the price",
									"f(site_power(field_ring(F), U, h)) = f(U) ^ h",
									By(ring, spectral, onU, tensor_restriction.SpectralPowerValue.At(ops, J, f, U, h)))
								aboveGap := b.Have(
									"the target is priced at least one plus the gap",
									"&0 ≤ &1 + e ∧ &1 + e ≤ f(U)",
									ByArith(Normalized, inSpectrum, bounds.At(f), gap))
								bernoulli := b.Have(
									"by Bernoulli's inequality the h-th power of one plus the gap exceeds two",
									"&2 < (&1 + e) ^ h",
									ByArith(Normalized, gap, many, At(real_pow.Bernoulli, e, h)))
								b.Show(
									"raise the gap bound to the h-th power and chain the comparisons",
									ByArith(
										Normalized,
										binary,
										targetPower,
										aboveGap,
										At(real_pow.PowMonoBase, b.TermAs[Real]("&1 + e"), b.TermAs[Real]("f(U)"), h),
										bernoulli))
							}))))
			})
			strictBlocksWithUniformCopies := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀d:num.",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"site_tensor_on(R, J, T)",
					"site_tensor_on(R, J, U)",
					"«tensorStrassenOrder»(R, J)",
					"∀f:(site_tensor(A, B) → real). " +
						"    f ∈ compact_spectrum(R, J) ⇒ f(site_power(R, T, d + 1)) < f(site_power(R, U, d))",
				},
				Conclusion: "∃k:num. " +
					"    0 < k ∧ " +
					"    (∀q:num. " +
					"        0 < q ⇒ " +
					"        «classOrder»(R, " +
					"            J, " +
					"            «powerClass»(R, J, T, (d + 1) * q), " +
					"            «classProduct»(R, J, «numeralClass»(R, J, k), «powerClass»(R, J, U, d * q))))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				d *Expr[Nat],
				finiteJ, nonempty, onT, onU, order, strictBlocks Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				nextD := a.TermAs[Nat]("d + 1")
				sourceBlock := a.TermAs[SiteTensor[A, B]]("site_power(R, T, d + 1)")
				targetBlock := a.TermAs[SiteTensor[A, B]]("site_power(R, U, d)")
				blocksOn := a.Have(
					"the two blocks lie on the sites",
					"site_tensor_on(R, J, site_power(R, T, d + 1)) ∧ site_tensor_on(R, J, site_power(R, U, d))",
					By(
						onT,
						onU,
						At(site_tensor.PowerOn.Read(R), J, T, nextD),
						At(site_tensor.PowerOn.Read(R), J, U, d),
						tensor_restriction.SitePowerDef.At(ops, T, nextD),
						tensor_restriction.SitePowerDef.At(ops, U, d)))
				k, copies := a.ObtainAs[Nat](
					"the strict comparison of the blocks gives one copy count for all their positive powers",
					"∃k:num. "+
						"    0 < k ∧ "+
						"    (∀q:num. 0 < q ⇒ power_copies(R, J, site_power(R, T, d + 1), site_power(R, U, d), q, k))",
					By(
						R,
						finiteJ,
						nonempty,
						blocksOn,
						order,
						strictBlocks,
						At(
							uniformStrictTensorCopies,
							ops,
							J,
							sourceBlock,
							targetBlock)))
				productMonoid := a.Have(
					"the classes form a commutative monoid under the product",
					"comm_monoid_on(«tensorClasses»(R, J), «classProduct»(R, J), «unitClass»(R, J))",
					By(R, finiteJ, TensorClassProductMonoid.At(ops, J)))
				sourceBlockClass := a.Have(
					"the class of the source block is a power of the source class",
					"«powerClass»(R, J, T, d + 1) = «restrictionClass»(R, J, site_power(R, T, d + 1))",
					By(R, onT, At(tensorClassPower, ops, J, T, nextD)))
				targetBlockClass := a.Have(
					"the class of the target block is a power of the target class",
					"«powerClass»(R, J, U, d) = «restrictionClass»(R, J, site_power(R, U, d))",
					By(R, onU, At(tensorClassPower, ops, J, U, d)))
				a.Take(k)
				a.Show(
					"take that copy count",
					SplitConj(
						Case(
							"the copy count is positive",
							By(copies)),
						Case(
							"every repetition of the blocks compares with k copies",
							Derive(func(b *Argument) {
								q := b.FixAs[Nat]("q")
								positive := b.Assume()
								sourceExponents := b.Have(
									"the source class is a class, so powers of its powers multiply exponents",
									"monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «powerClass»(R, J, T, d + 1), q) = "+
										"«powerClass»(R, J, T, (d + 1) * q)",
									By(
										onT,
										TensorClassInQuotient.At(ops, J, T),
										At(
											comm_monoid.PowPowOn.Read(productMonoid),
											b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
											nextD,
											q)))
								sourceRepeated := b.Have(
									"so the repeated source block is a power of the source class",
									"«powerClass»(R, J, site_power(R, T, d + 1), q) = «powerClass»(R, J, T, (d + 1) * q)",
									By(sourceBlockClass, sourceExponents))
								targetExponents := b.Have(
									"the target class is a class, so powers of its powers multiply exponents",
									"monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «powerClass»(R, J, U, d), q) = "+
										"«powerClass»(R, J, U, d * q)",
									By(
										onU,
										TensorClassInQuotient.At(ops, J, U),
										At(
											comm_monoid.PowPowOn.Read(productMonoid),
											b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"),
											d,
											q)))
								targetRepeated := b.Have(
									"so the repeated target block is a power of the target class",
									"«powerClass»(R, J, site_power(R, U, d), q) = «powerClass»(R, J, U, d * q)",
									By(targetBlockClass, targetExponents))
								inClasses := b.Have(
									"the q-th powers of the blocks compare with k copies, read as a comparison of classes",
									"«classOrder»(R, "+
										"    J, "+
										"    «powerClass»(R, J, site_power(R, T, d + 1), q), "+
										"    «classProduct»(R, "+
										"        J, "+
										"        «restrictionClass»(R, J, site_diagonal(R, J, number_labels(k))), "+
										"        «powerClass»(R, J, site_power(R, U, d), q)))",
									By(
										R,
										finiteJ,
										nonempty,
										blocksOn,
										positive,
										copies,
										At(
											classComparisonWithCopies,
											ops,
											J,
											sourceBlock,
											targetBlock,
											q,
											k)))
								b.Show(
									"rewrite the repeated blocks and the copies",
									By(
										R,
										finiteJ,
										nonempty,
										sourceBlockClass,
										targetBlockClass,
										sourceRepeated,
										targetRepeated,
										sourceExponents,
										targetExponents,
										TensorNumeralClassDiagonal.At(ops, J, k),
										inClasses))
							}))))
			})
			strictBinaryGrowthObstructsCut := proveStrictBinaryGrowthObstructsCut(ctx)
			extractBinaryDiagonalFromUniformCopies := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀V:site_tensor(A, B). ∀k:num.",
				Hypotheses: []string{
					"finite(J)",
					"2 ≤ card(J)",
					"site_tensor_on(field_ring(F), J, V)",
					"∀n:num. " +
						"    0 < n ⇒ " +
						"    power_copies(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(2)), V, n, k)",
				},
				Conclusion: "∃n:num. " +
					"    0 < n ∧ " +
					"    site_restriction(field_ring(F), " +
					"        J, " +
					"        site_diagonal(field_ring(F), J, number_labels(2)), " +
					"        site_power(field_ring(F), V, n))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				J *Expr[Set[B]],
				V *Expr[SiteTensor[A, B]],
				k *Expr[Nat],
				finiteJ, twoSites, onV, uniformCopies Fact,
			) {
				crossingPairs := a.Have(
					"every nontrivial cut is crossed by a binary diagonal",
					Statement{
						Binders:    "∀S:set(B).",
						Hypotheses: []string{"S ⊆ J", "S ≠ ∅", "J ∖ S ≠ ∅"},
						Conclusion: "∃s t:B. " +
							"    s ∈ S ∧ " +
							"    t ∈ J ∖ S ∧ " +
							"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), V)",
					},
					Derive(func(b *Argument) {
						S := b.FixAs[Set[B]]("S")
						cut := b.Assume()
						noFactorization := b.Have(
							"copies of the binary diagonal forbid a rank-one factorization across the cut",
							"¬site_cut_factorization(field_ring(F), J, S, {0}, V)",
							By(
								F,
								finiteJ,
								cut,
								onV,
								uniformCopies,
								At(strictBinaryGrowthObstructsCut,
									a.TermAs[FieldOps[A]]("F"), J, S, V, k)))
						b.Show(
							"without a factorization the cut is crossed by a binary diagonal",
							By(onV, cut, noFactorization, cut_rank.RankTwoAcrossCut.Read(F).At(J, S, V)))
					}))
				a.Show(
					"binary diagonals across every cut give the binary diagonal of a power",
					By(
						finiteJ,
						twoSites,
						onV,
						crossingPairs,
						cut_rank.BinaryDiagonalFromCrossingPairs.Read(field.RingOn.Read(F)).At(J, V)))
			})
			strictTensorComparison := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"2 ≤ card(J)",
					"site_tensor_on(field_ring(F), J, T)",
					"site_tensor_on(field_ring(F), J, U)",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃N:num. ∀n:num. " +
					"    N ≤ n ⇒ " +
					"    site_restriction(field_ring(F), " +
					"        J, " +
					"        site_power(field_ring(F), T, n), " +
					"        site_power(field_ring(F), U, n))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, twoSites, onT, onU, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("field_ring(F)")
				fieldOps := a.TermAs[FieldOps[A]]("F")
				commutativeRing := a.Have(
					"the field operations give a commutative ring",
					"comm_ring_on(field_ring(F))",
					By(F, At(field.RingOn.Inst[A](), fieldOps)))
				quotientOrder := a.Have(
					"the classes carry a Strassen order",
					"«tensorStrassenOrder»(field_ring(F), J)",
					By(F, finiteJ, nonempty, twoSites, TensorClassesStrassenOrder.At(fieldOps, J)))
				inhabitedSpectrum := a.Have(
					"the normalized spectrum has a point",
					"compact_spectrum(field_ring(F), J) ≠ ∅",
					By(commutativeRing, finiteJ, nonempty, quotientOrder, At(normalizedSpectrumNonempty, ops, J)))
				a.Cases(a.TermAs[Bool]("site_nonzero(field_ring(F), T)"))
				a.When(
					"a nonzero source: absorb the block scale in spare target factors",
					func(b *Argument, sourceNonzero Fact) {
						sourcePriceBounds := b.Have(
							"the nonzero source is priced between one and its number of words",
							Statement{
								Binders:    "∀f:(site_tensor(A, B) → real).",
								Hypotheses: []string{"f ∈ compact_spectrum(field_ring(F), J)"},
								Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(«Words»(J, T.labels))",
							},
							By(F, nonempty, onT, sourceNonzero, At(NonzeroTensorPriceBounds, fieldOps, J, T)))
						nonzeroTarget := b.Have(
							"the strict price gap forces the target to be nonzero",
							"site_nonzero(field_ring(F), U)",
							Derive(func(c *Argument) {
								zeroTarget := c.SupposeNot()
								noCoefficients := c.Have(
									"a zero target has no coefficients",
									"∀y:(B → num → num). U.coeff(y) = field_ring(F).zero",
									By(Normalized, zeroTarget, site_tensor.SiteNonzeroDef.At(ops, U)))
								f, inSpectrum := c.ObtainAs[Fun[SiteTensor[A, B], Real]](
									"take a normalized spectral point",
									"∃f:(site_tensor(A, B) → real). f ∈ compact_spectrum(field_ring(F), J)",
									By(
										inhabitedSpectrum,
										set_basic.MemberNotEmpty.Inst[Fun[SiteTensor[A, B], Real]]().At(
											c.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(field_ring(F), J)"))))
								spectral := c.Have(
									"a normalized spectral point is an asymptotic spectral point",
									"asymptotic_spectrum(field_ring(F), J, f)",
									BySets(inSpectrum, CompactSpectrumDef.At(ops, J)))
								zeroPrice := c.Have(
									"so it prices the target zero",
									"f(U) = &0",
									By(
										onU,
										noCoefficients,
										spectral,
										At(asymptotic_spectrum.SpectralZero.Read(commutativeRing), J, f, U)))
								c.Show(
									"while it prices the source at least one, below the target",
									ByArith(Normalized, zeroPrice, inSpectrum, sourcePriceBounds.At(f), strictlyBelow.At(f)))
							}))
						unitRestrictsFromTarget := b.Have(
							"the unit tensor restricts to the nonzero target",
							"site_restriction(field_ring(F), J, site_unit(field_ring(F)), U)",
							By(F, nonempty, onU, nonzeroTarget, cut_rank.UnitRestrictsFromNonzero.At(fieldOps, J, U)))
						unitBelowTargetClass := b.Have(
							"the unit tensor lies on the sites, so the unit class lies below the target class",
							"«classOrder»(field_ring(F), "+
								"    J, "+
								"    «unitClass»(field_ring(F), J), "+
								"    «restrictionClass»(field_ring(F), J, U))",
							By(
								finiteJ,
								At(site_tensor.UnitOn.Read(commutativeRing), J),
								onU,
								unitRestrictsFromTarget,
								TensorClassOrder.At(ops, J, b.TermAs[SiteTensor[A, B]]("site_unit(field_ring(F))"), U)))
						targetScale, targetPowerPriceGap := b.ObtainAs[Nat](
							"some target power is priced above the binary diagonal",
							"∃targetScale:num. "+
								"    0 < targetScale ∧ "+
								"    (∀f:(site_tensor(A, B) → real). "+
								"        f ∈ compact_spectrum(field_ring(F), J) ⇒ "+
								"        f(site_diagonal(field_ring(F), J, number_labels(2))) < "+
								"        f(site_power(field_ring(F), U, targetScale)))",
							By(
								F,
								finiteJ,
								nonempty,
								onT,
								onU,
								sourceNonzero,
								inhabitedSpectrum,
								strictlyBelow,
								At(
									targetPowerAboveBinaryDiagonal,
									fieldOps,
									J,
									T,
									U)))
						targetPower := b.TermAs[SiteTensor[A, B]]("site_power(field_ring(F), U, targetScale)")
						targetPowerOn := b.Have(
							"the chosen target power lies on the sites",
							"site_tensor_on(field_ring(F), J, site_power(field_ring(F), U, targetScale))",
							By(
								onU,
								At(site_tensor.PowerOn.Read(commutativeRing), J, U, targetScale),
								tensor_restriction.SitePowerDef.At(ops, U, targetScale)))
						diagonalCopies, uniformDiagonalCopies := b.ObtainAs[Nat](
							"the strict comparison gives one copy count of the "+
								"target power for all powers of the binary diagonal",
							"∃diagonalCopies:num. "+
								"    0 < diagonalCopies ∧ "+
								"    (∀n:num. "+
								"        0 < n ⇒ "+
								"        power_copies(field_ring(F), "+
								"            J, "+
								"            site_diagonal(field_ring(F), J, number_labels(2)), "+
								"            site_power(field_ring(F), U, targetScale), "+
								"            n, "+
								"            diagonalCopies))",
							By(
								commutativeRing,
								finiteJ,
								nonempty,
								site_tensor.NumberedDiagonalOn.Read(commutativeRing).At(J, b.TermAs[Nat]("2")),
								targetPowerOn,
								quotientOrder,
								targetPowerPriceGap,
								At(
									uniformStrictTensorCopies,
									ops,
									J,
									b.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(2))"),
									targetPower)))
						diagonalPower, binaryDiagonalRestriction := b.ObtainAs[Nat](
							"so some power of the target power restricts to the binary diagonal",
							"∃diagonalPower:num. "+
								"    0 < diagonalPower ∧ "+
								"    site_restriction(field_ring(F), "+
								"        J, "+
								"        site_diagonal(field_ring(F), J, number_labels(2)), "+
								"        site_power(field_ring(F), site_power(field_ring(F), U, targetScale), diagonalPower))",
							By(
								F,
								finiteJ,
								twoSites,
								targetPowerOn,
								uniformDiagonalCopies,
								At(
									extractBinaryDiagonalFromUniformCopies,
									fieldOps,
									J,
									targetPower,
									diagonalCopies)))
						binaryDiagonalBelowTargetPower := b.Have(
							"the numeral class of two lies below a power of the target class",
							"«classOrder»(field_ring(F), "+
								"    J, "+
								"    «numeralClass»(field_ring(F), J, 2), "+
								"    «powerClass»(field_ring(F), J, U, targetScale * diagonalPower))",
							By(
								commutativeRing,
								finiteJ,
								nonempty,
								onU,
								binaryDiagonalRestriction,
								At(
									binaryRestrictionReadsQuotientPowerOrder,
									ops,
									J,
									U,
									targetScale,
									diagonalPower)))
						blockSize, blockPriceGap := b.ObtainAs[Nat](
							"some block of the source is priced below a block of the target one factor shorter",
							"∃blockSize:num. "+
								"    0 < blockSize ∧ "+
								"    (∀f:(site_tensor(A, B) → real). "+
								"        f ∈ compact_spectrum(field_ring(F), J) ⇒ "+
								"        f(site_power(field_ring(F), T, blockSize + 1)) < "+
								"        f(site_power(field_ring(F), U, blockSize)))",
							By(
								F,
								finiteJ,
								nonempty,
								onT,
								onU,
								sourceNonzero,
								inhabitedSpectrum,
								strictlyBelow,
								At(
									strictTensorBlockGap,
									fieldOps,
									J,
									T,
									U)))
						blockCopies, uniformBlockCopies := b.ObtainAs[Nat](
							"one copy count serves every repetition of the blocks",
							"∃blockCopies:num. "+
								"    0 < blockCopies ∧ "+
								"    (∀q:num. "+
								"        0 < q ⇒ "+
								"        «classOrder»(field_ring(F), "+
								"            J, "+
								"            «powerClass»(field_ring(F), J, T, (blockSize + 1) * q), "+
								"            «classProduct»(field_ring(F), "+
								"                J, "+
								"                «numeralClass»(field_ring(F), J, blockCopies), "+
								"                «powerClass»(field_ring(F), J, U, blockSize * q))))",
							By(
								commutativeRing,
								finiteJ,
								nonempty,
								onT,
								onU,
								quotientOrder,
								blockPriceGap,
								At(
									strictBlocksWithUniformCopies,
									ops,
									J,
									T,
									U,
									blockSize)))
						copyNumeralInQuotient := b.Have(
							"the numeral class of the copy count is a class",
							"«numeralClass»(field_ring(F), J, blockCopies) ∈ «tensorClasses»(field_ring(F), J)",
							By(
								commutativeRing,
								finiteJ,
								nonempty,
								site_tensor.NumberedDiagonalOn.Read(commutativeRing).At(J, blockCopies),
								TensorNumeralClassDiagonal.At(ops, J, blockCopies),
								TensorClassInQuotient.At(
									ops, J, b.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(blockCopies))"))))
						restrictionThreshold, absorbedCopyBounds := b.ObtainAs[Nat](
							"spare target factors absorb the copies, ordering all large powers",
							"∃restrictionThreshold:num. ∀n:num. "+
								"    restrictionThreshold ≤ n ⇒ "+
								"    «classOrder»(field_ring(F), "+
								"        J, "+
								"        «powerClass»(field_ring(F), J, T, n), "+
								"        «powerClass»(field_ring(F), J, U, n))",
							By(
								quotientOrder,
								onT,
								onU,
								TensorClassInQuotient.At(ops, J, T),
								TensorClassInQuotient.At(ops, J, U),
								copyNumeralInQuotient,
								unitBelowTargetClass,
								binaryDiagonalBelowTargetPower,
								uniformBlockCopies,
								strassen_preorder.AbsorbPowerBlocks.At(
									b.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(field_ring(F), J)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(field_ring(F), J, T)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(field_ring(F), J, U)"),
									b.TermAs[Set[SiteTensor[A, B]]]("«numeralClass»(field_ring(F), J, blockCopies)"),
									blockSize,
									b.TermAs[Nat]("targetScale * diagonalPower"))))
						b.Take(restrictionThreshold)
						exponent := b.FixAs[Nat]("n")
						pastThreshold := b.Assume()
						b.Show(
							"an order of classes of powers is a restriction of the powers",
							By(
								commutativeRing,
								onT,
								onU,
								pastThreshold,
								absorbedCopyBounds.At(exponent),
								At(
									tensorRestrictionReadsQuotientPowerOrder,
									ops,
									J,
									T,
									U,
									exponent,
									exponent)))
					})
				a.Otherwise(
					"a zero source: its powers restrict from the first power on",
					func(b *Argument, sourceZero Fact) {
						b.Take(b.TermAs[Nat]("1"))
						n := b.FixAs[Nat]("n")
						late := b.Assume()
						positive := b.Have(
							"the exponent is positive",
							"0 < n",
							ByArith(late))
						b.Show(
							"a positive power of a zero tensor restricts to every power",
							By(
								commutativeRing,
								nonempty,
								onT,
								onU,
								sourceZero,
								positive,
								tensor_restriction.ZeroTensorPowersRestrict.At(ops, J, T, U, n)))
					})
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				fieldPresentation, finiteSites, twoSites, sourceOn, targetOn Fact,
			) {
				F, fieldWitness := a.UnpackAs[FieldOps[A]](fieldPresentation, "F")
				fieldParts := a.Conjuncts(
					fieldWitness,
					"the presenting field",
					"the underlying ring is R")
				fieldLaw, ringEquality := fieldParts[0], fieldParts[1]
				nonempty := a.Have(
					"at least two sites give a nonempty site set",
					"J ≠ ∅",
					ByArith(finiteSites, twoSites, cardinality.CardEqZero.At(J)))
				sourceInField := a.Have(
					"the source lies on J over the presenting field",
					"site_tensor_on(field_ring(F), J, T)",
					By(Normalized, ringEquality, sourceOn))
				targetInField := a.Have(
					"the target lies on J over the presenting field",
					"site_tensor_on(field_ring(F), J, U)",
					By(Normalized, ringEquality, targetOn))
				a.Show(
					"over the presenting field: compactness, a spectral point and "+
						"the comparison with copies, and strict comparison without copies",
					ringEquality.Rw(),
					By(
						fieldLaw,
						finiteSites,
						nonempty,
						twoSites,
						sourceInField,
						targetInField,
						At(nonStrictTensorComparison, F, J, T, U),
						At(strictTensorComparison, F, J, T, U)))
			})
		},
	),
})}
