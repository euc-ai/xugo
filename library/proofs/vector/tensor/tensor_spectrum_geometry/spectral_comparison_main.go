package tensor_spectrum_geometry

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
		Abbrev: Abbrev{
			{Name: "rankAcrossCut", Text: "λF:field_ops(A). λJ:set(B). λV:site_tensor(A,B). ∀S:set(B). " +
				"    S ⊆ J ⇒ " +
				"    S ≠ ∅ ⇒ " +
				"    J ∖ S ≠ ∅ ⇒ " +
				"    ¬site_cut_factorization(field_ring(F), J, S, {0}, V) ⇒ " +
				"    ∃s t:B. " +
				"        s ∈ S ∧ " +
				"        t ∈ J ∖ S ∧ " +
				"        site_restriction(field_ring(F),J,site_diagonal(field_ring(F),{s,t},number_labels(2)),V)"},
			{Name: "binaryFromPairs", Text: "λR:ring_ops(A). λJ:set(B). λV:site_tensor(A,B). " +
				"    (∀S:set(B). " +
				"        S ⊆ J ∧ S ≠ ∅ ∧ J ∖ S ≠ ∅ ⇒ " +
				"        ∃s t:B. " +
				"            s ∈ S ∧ " +
				"            t ∈ J ∖ S ∧ " +
				"            site_restriction(R,J,site_diagonal(R,{s,t},number_labels(2)),V)) ⇒ " +
				"    ∃n:num. 0 < n ∧ site_restriction(R,J,site_diagonal(R,J,number_labels(2)),site_power(R,V,n))"},
			{Name: "tensorBlockAbsorption", Text: "λR:ring_ops(A). " +
				"λJ:set(B). " +
				"λT U:site_tensor(A,B). " +
				"∀k d h:num. " +
				"    «numeralClass»(R,J,k) ∈ «tensorClasses»(R,J) ⇒ " +
				"    «classOrder»(R,J,«unitClass»(R,J),«restrictionClass»(R,J,U)) ⇒ " +
				"    «classOrder»(R,J,«numeralClass»(R,J,2),«powerClass»(R,J,U,h)) ⇒ " +
				"    (∀q:num. " +
				"        0 < q ⇒ " +
				"        «classOrder»(R,J,«powerClass»(R,J,T,(d+1)*q), " +
				"            «classProduct»(R,J,«numeralClass»(R,J,k),«powerClass»(R,J,U,d*q)))) ⇒ " +
				"    ∃N:num. ∀n:num. N ≤ n ⇒ «classOrder»(R,J,«powerClass»(R,J,T,n),«powerClass»(R,J,U,n))"},
		},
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
					Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
					Refl())
				a.Step(
					"one more factor of the class is the class of one more factor",
					func(b *Argument, previous Fact) {
						powerOn := b.Have(
							"the tensor power lies on the sites",
							"site_tensor_on(R, J, site_power(R, T, n))",
							By(Normalized, onT, At(site_tensor.PowerOn.Read(R), J, T, n), SitePowerDef.At(ops, T, n)))
						classStep := b.Have(
							"the next power of the class multiplies by the class",
							"«powerClass»(R, J, T, suc(n)) = "+
								"«classProduct»(R, J, «restrictionClass»(R, J, T), «powerClass»(R, J, T, n))",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							Refl())
						tensorStep := b.Have(
							"the next tensor power multiplies by the tensor",
							"site_power(R, T, suc(n)) = site_product(R, T, site_power(R, T, n))",
							Simp(Fwd(SitePowerDef), Fwd(comm_monoid.MonoidPowDef)),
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
				classPower := ctx.AtTypeVars(tensorClassPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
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
						SitePowerDef.At(ops, T, n),
						SitePowerDef.At(ops, U, n)))
				sourcePower := a.Have(
					"the power of the source class is the class of the source power",
					"«powerClass»(R, J, T, n) = «restrictionClass»(R, J, site_power(R, T, n))",
					By(R, onT, At(classPower, ops, J, T, n)))
				targetClassPower := a.Have(
					"the power of the target class is the class of the target power",
					"«powerClass»(R, J, U, n) = «restrictionClass»(R, J, site_power(R, U, n))",
					By(R, onU, At(classPower, ops, J, U, n)))
				copiesOn := a.Have(
					"the diagonal of k copies lies on the sites",
					"site_tensor_on(R, J, site_diagonal(R, J, number_labels(k)))",
					By(
						finiteJ,
						set_order.SubsetRefl.Inst[B]().At(J),
						At(site_tensor.NumberLabelsCard, k),
						At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(k)"))))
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
				classPower := ctx.AtTypeVars(tensorClassPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				powersOn := a.Have(
					"both powers lie on the sites",
					"site_tensor_on(R, J, site_power(R, T, n)) ∧ site_tensor_on(R, J, site_power(R, U, k))",
					By(
						Normalized,
						onT,
						onU,
						At(site_tensor.PowerOn.Read(R), J, T, n),
						At(site_tensor.PowerOn.Read(R), J, U, k),
						SitePowerDef.At(ops, T, n),
						SitePowerDef.At(ops, U, k)))
				sourcePower := a.Have(
					"the power of the source class is the class of the source power",
					"«powerClass»(R, J, T, n) = «restrictionClass»(R, J, site_power(R, T, n))",
					By(R, onT, At(classPower, ops, J, T, n)))
				targetPower := a.Have(
					"the power of the target class is the class of the target power",
					"«powerClass»(R, J, U, k) = «restrictionClass»(R, J, site_power(R, U, k))",
					By(R, onU, At(classPower, ops, J, U, k)))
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
				classPower := ctx.AtTypeVars(tensorClassPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				block := a.TermAs[SiteTensor[A, B]]("site_power(R, U, s)")
				blockOn := a.Have(
					"the s-th power lies on the sites",
					"site_tensor_on(R, J, site_power(R, U, s))",
					By(Normalized, onU, At(site_tensor.PowerOn.Read(R), J, U, s), SitePowerDef.At(ops, U, s)))
				blockClass := a.Have(
					"its class is the s-th power of the class",
					"«powerClass»(R, J, U, s) = «restrictionClass»(R, J, site_power(R, U, s))",
					By(R, onU, At(classPower, ops, J, U, s)))
				repeatedOn := a.Have(
					"so does its h-th power",
					"site_tensor_on(R, J, site_power(R, site_power(R, U, s), h))",
					By(blockOn, At(site_tensor.PowerOn.Read(R), J, block, h), SitePowerDef.At(ops, block, h)))
				repeatedClass := a.Have(
					"whose class is the h-th power of the class of the s-th power",
					"«powerClass»(R, J, site_power(R, U, s), h) = "+
						"«restrictionClass»(R, J, site_power(R, site_power(R, U, s), h))",
					By(R, blockOn, At(classPower, ops, J, block, h)))
				binaryOn := a.Have(
					"the binary diagonal lies on the sites",
					"site_tensor_on(R, J, site_diagonal(R, J, number_labels(2)))",
					By(
						finiteJ,
						nonempty,
						At(site_tensor.NumberLabelsCard, a.TermAs[Nat]("2")),
						set_order.SubsetRefl.Inst[B]().At(J),
						At(site_tensor.DiagonalOn.Read(R), J, J, a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)"))))
				inClasses := a.Have(
					"the restriction compares the classes",
					"«classOrder»(R, "+
						"    J, "+
						"    «restrictionClass»(R, J, site_diagonal(R, J, number_labels(2))), "+
						"    «restrictionClass»(R, J, site_power(R, site_power(R, U, s), h)))",
					By(
						binaryOn,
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
					"∀n:num. «numeralClass»(R, J, n) = «restrictionClass»(R, J, site_diagonal(R, J, number_labels(n)))",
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
				finiteJ, nonempty, onT, onU, order, numerals, belowEverywhere Fact,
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
								asDiagonal := b.Have(
									"the numeral class of k is the class of the diagonal with k labels",
									"«classOrder»(R, "+
										"    J, "+
										"    «powerClass»(R, J, T, n), "+
										"    «classProduct»(R, "+
										"        J, "+
										"        «restrictionClass»(R, J, site_diagonal(R, J, number_labels(k))), "+
										"        «powerClass»(R, J, U, n)))",
									By(numerals.At(k), copies))
								b.Show(
									"read the comparison of classes as copies of the target power",
									By(
										R,
										finiteJ,
										onT,
										onU,
										asDiagonal,
										At(
											ctx.AtTypeVars(classComparisonWithCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											T,
											U,
											n,
											k)))
							}))))
			})
			nonStrictTensorComparison := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A,B).",
				Hypotheses: []string{
					"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
					"finite(J)", "2 ≤ card(J)", "site_tensor_on(R,J,T)", "site_tensor_on(R,J,U)",
				},
				Conclusion: "compact_in(spectrum_topology(R,J), compact_spectrum(R,J)) ∧ " +
					"compact_spectrum(R,J) ≠ ∅ ∧ " +
					"((∀f:(site_tensor(A,B) → real). f ∈ compact_spectrum(R,J) ⇒ f(T) ≤ f(U)) ⇔ " +
					"    ∀e:real. " +
					"        &0 < e ⇒ " +
					"        ∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R,J,T,U,n,k))",
			}, func(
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
				fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
				commutativeRing := a.Have(
					"the underlying ring is commutative",
					"comm_ring_on(field_ring(F))",
					By(fieldLaw, field.RingOn.At(F)),
				)
				nonempty := a.Have(
					"the site set is nonempty",
					"J ≠ ∅",
					ByArith(finiteSites, twoSites, cardinality.CardEqZero.Inst[B]().At(J)),
				)
				sourceInField := a.Have(
					"the source lies on J over the presenting field",
					"site_tensor_on(field_ring(F),J,T)",
					By(Normalized, ringEquality, sourceOn),
				)
				targetInField := a.Have(
					"the target lies on J over the presenting field",
					"site_tensor_on(field_ring(F),J,U)",
					By(Normalized, ringEquality, targetOn),
				)
				order := a.Have(
					"the quotient is a Strassen preorder",
					"«tensorStrassenOrder»(field_ring(F),J)",
					By(fieldLaw, finiteSites, nonempty, twoSites, TensorClassesStrassenOrder.At(F, J)),
				)
				numeral := a.Have(
					"the additive numeral is the class of the numbered diagonal",
					"∀n:num. "+
						"    «numeralClass»(field_ring(F),J,n) = "+
						"    «restrictionClass»(field_ring(F),J,site_diagonal(field_ring(F),J,number_labels(n)))",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"identify the numeral at n",
							By(commutativeRing, finiteSites, nonempty, TensorNumeralClassDiagonal.At(fieldRing, J, n)),
						)
					}),
				)
				a.Show(
					"compactness, nonemptiness, and comparison in the presenting field",
					ringEquality.Rw(),
					SplitConjAll(
						Case(
							"closed normalized prices in the bounded coordinate product",
							By(commutativeRing, finiteSites, nonempty, NormalizedSpectrumCompact.At(fieldRing, J)),
						),
						Case(
							"the tensor quotient has a normalized spectral point",
							By(
								commutativeRing,
								finiteSites,
								nonempty,
								order,
								At(
									ctx.AtTypeVars(normalizedSpectrumNonempty, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									fieldRing,
									J)),
						),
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
												commutativeRing,
												finiteSites,
												nonempty,
												sourceInField,
												targetInField,
												order,
												numeral,
												compares,
												positiveRate,
												At(
													ctx.AtTypeVars(spectralOrderImpliesSmallCopyRate, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
													fieldRing,
													J,
													T,
													U, rate)),
										)
									},
								)
								b.Backward(
									"subexponential copies give the spectral inequality",
									func(c *Argument, rate Fact) {
										f := c.FixAs[Fun[SiteTensor[A, B], Real]]("f")
										normalized := c.Assume()
										spectral := c.Have(
											"the normalized coordinate is a spectral point",
											"asymptotic_spectrum(field_ring(F),J,f)",
											BySets(normalized, CompactSpectrumDef.At(fieldRing, J)),
										)
										c.Show(
											"apply the spectral point to copied powers",
											By(
												commutativeRing,
												finiteSites,
												nonempty,
												sourceInField,
												targetInField,
												rate,
												spectral,
												SubexponentialRestrictionMonotone.At(fieldRing, J, T, U, f)),
										)
									},
								)
							}),
						),
					),
				)
			})
			// Strict comparison: a uniform gap, uniform copies, and spare target factors absorbing them.
			coordinatePriceDifferenceContinuous := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(R, J, T)"},
				Conclusion: "continuous_map(indexed_product_topology(«tensorDomain»(R, J), " +
					"        λT:site_tensor(A, B). &0, " +
					"        λT:site_tensor(A, B). real_topology), " +
					"    real_topology, " +
					"    λf:(site_tensor(A, B) → real). f(T))",
			}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onT Fact) {
				inDomain := a.Have(
					"the tensor is a coordinate of the product",
					"T ∈ «tensorDomain»(R, J)",
					BySets(onT))
				a.Show(
					"a coordinate projection of a product topology is continuous",
					By(
						inDomain,
						At(
							product_topology.IndexedProjectionContinuous.Inst(
								TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
							a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)"),
							a.TermAs[Fun[SiteTensor[A, B], Real]]("λT:site_tensor(A, B). &0"),
							a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λT:site_tensor(A, B). real_topology"),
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
				Abbrev: Abbrev{
					{Name: "coordinates", Text: "indexed_product_topology(«tensorDomain»(R, J), " +
						"    λT:site_tensor(A, B). &0, " +
						"    λT:site_tensor(A, B). real_topology)"},
				},
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, someSpectrum, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				coordinates := a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("«coordinates»")
				spectrum := a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(R, J)")
				coordinate := ctx.AtTypeVars(
					coordinatePriceDifferenceContinuous, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				topology := a.Have(
					"the coordinate product of real lines is a topology",
					"is_topology(«coordinates»)",
					By(product_topology.IndexedProductTopology.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()).At(
						a.TermAs[Set[SiteTensor[A, B]]]("«tensorDomain»(R, J)"),
						a.TermAs[Fun[SiteTensor[A, B], Real]]("λT:site_tensor(A, B). &0"),
						a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λX:site_tensor(A, B). real_topology"))))
				atSource := a.Have(
					"the price of the source is a continuous coordinate",
					"continuous_map(«coordinates», real_topology, λf:(site_tensor(A, B) → real). f(T))",
					By(onT, At(coordinate, ops, J, T)))
				atTarget := a.Have(
					"the price of the target is a continuous coordinate",
					"continuous_map(«coordinates», real_topology, λf:(site_tensor(A, B) → real). f(U))",
					By(onU, At(coordinate, ops, J, U)))
				difference := a.Have(
					"so is the difference of the two prices",
					"continuous_map(«coordinates», real_topology, λf:(site_tensor(A, B) → real). f(U) - f(T))",
					By(
						topology,
						atSource,
						atTarget,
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
					"compact_in(«coordinates», compact_spectrum(R, J))",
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
					"∀n:num. «numeralClass»(R, J, n) = «restrictionClass»(R, J, site_diagonal(R, J, number_labels(n)))",
					"∀f:(site_tensor(A, B) → real). f ∈ compact_spectrum(R, J) ⇒ f(T) < f(U)",
				},
				Conclusion: "∃k:num. 0 < k ∧ (∀n:num. 0 < n ⇒ power_copies(R, J, T, U, n, k))",
			}, func(
				a *Argument,
				R comm_ring.CommRingFact[on.R],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				finiteJ, nonempty, onT, onU, order, numerals, strictlyBelow Fact,
			) {
				ops := a.TermAs[RingOps[A]]("R")
				sourceClass := a.Have(
					"the source class is a class",
					"«restrictionClass»(R, J, T) ∈ «tensorClasses»(R, J)",
					By(onT, TensorClassInQuotient.At(ops, J, T)))
				targetClass := a.Have(
					"the target class is a class",
					"«restrictionClass»(R, J, U) ∈ «tensorClasses»(R, J)",
					By(onU, TensorClassInQuotient.At(ops, J, U)))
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
					"strict comparison under every character gives one copy count for every positive power",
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
						sourceClass,
						targetClass,
						strassen_preorder.StrictCopies.At(
							a.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]]("«tensorOrder»(R, J)"),
							a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, T)"),
							a.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"))))
				asDiagonal := a.Have(
					"the numeral class of k is the class of the diagonal with k labels",
					Statement{
						Binders:    "∀n:num.",
						Hypotheses: []string{"0 < n"},
						Conclusion: "«classOrder»(R, " +
							"    J, " +
							"    «powerClass»(R, J, T, n), " +
							"    «classProduct»(R, " +
							"        J, " +
							"        «restrictionClass»(R, J, site_diagonal(R, J, number_labels(k))), " +
							"        «powerClass»(R, J, U, n)))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						positive := b.Assume()
						b.Show(
							"rewrite the numeral class",
							By(numerals.At(k), copies, positive))
					}))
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
										onT,
										onU,
										asDiagonal.At(n),
										positive,
										At(
											ctx.AtTypeVars(classComparisonWithCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
				words := a.TermAs[Real]("&card(indexed_functions(J, λs:B. λk:num. 0, T.labels))")
				ring := a.Have(
					"the field operations give a commutative ring",
					"comm_ring_on(field_ring(F))",
					By(F, At(field.RingOn.Inst[A](), a.TermAs[FieldOps[A]]("F"))))
				bounds := a.Have(
					"the source price lies between one and the number of its words",
					Statement{
						Binders:    "∀f:(site_tensor(A, B) → real).",
						Hypotheses: []string{"f ∈ compact_spectrum(field_ring(F), J)"},
						Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(indexed_functions(J, λs:B. λk:num. 0, T.labels))",
					},
					By(
						F,
						nonempty,
						onT,
						nonzero,
						At(
							NonzeroTensorPriceBounds.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							a.TermAs[FieldOps[A]]("F"),
							J,
							T)))
				wordsPositive := a.Have(
					"the source has a word",
					"&0 < &card(indexed_functions(J, λs:B. λk:num. 0, T.labels))",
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
							ctx.AtTypeVars(positiveGapOnCompactSpectrum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops,
							J,
							T,
							U)))
				d, overtake := a.ObtainAs[Nat](
					"one exponent makes shifted powers overtake across that gap",
					"∃d:num. "+
						"    0 < d ∧ "+
						"    (∀x y:real. "+
						"        &0 < x ∧ x ≤ &card(indexed_functions(J, λs:B. λk:num. 0, T.labels)) ∧ x + e ≤ y ⇒ "+
						"        x ^ (d + 1) < y ^ d)",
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
									By(ring, spectral, onT, SpectralPowerValue.At(ops, J, f, T, b.TermAs[Nat]("d + 1"))))
								targetPower := b.Have(
									"the price of the target power",
									"f(site_power(field_ring(F), U, d)) = f(U) ^ d",
									By(ring, spectral, onU, SpectralPowerValue.At(ops, J, f, U, d)))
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
						Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(indexed_functions(J, λs:B. λk:num. 0, T.labels))",
					},
					By(
						F,
						nonempty,
						onT,
						nonzero,
						At(
							NonzeroTensorPriceBounds.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							a.TermAs[FieldOps[A]]("F"),
							J,
							T)))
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
							ctx.AtTypeVars(positiveGapOnCompactSpectrum, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
									By(ring, spectral, onU, SpectralPowerValue.At(ops, J, f, U, h)))
								aboveGap := b.Have(
									"the target is priced at least one plus the gap",
									"&0 ≤ &1 + e ∧ &1 + e ≤ f(U)",
									ByArith(Normalized, inSpectrum, bounds.At(f), gap))
								powerAboveGap := b.Have(
									"so its h-th power is at least the h-th power of one plus the gap",
									"(&1 + e) ^ h ≤ f(U) ^ h",
									By(aboveGap, At(real_pow.PowMonoBase, b.TermAs[Real]("&1 + e"), b.TermAs[Real]("f(U)"), h)))
								bernoulli := b.Have(
									"by Bernoulli's inequality that power exceeds two",
									"&2 < (&1 + e) ^ h",
									ByArith(Normalized, gap, many, At(real_pow.Bernoulli, e, h)))
								b.Show(
									"chain the comparisons",
									ByArith(Normalized, binary, targetPower, powerAboveGap, bernoulli))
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
				classPower := ctx.AtTypeVars(tensorClassPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				nextD := a.TermAs[Nat]("d + 1")
				sourceBlock := a.TermAs[SiteTensor[A, B]]("site_power(R, T, d + 1)")
				targetBlock := a.TermAs[SiteTensor[A, B]]("site_power(R, U, d)")
				numerals := a.Have(
					"each numeral class is the class of the diagonal with that many labels",
					"∀n:num. «numeralClass»(R, J, n) = «restrictionClass»(R, J, site_diagonal(R, J, number_labels(n)))",
					By(
						R,
						finiteJ,
						nonempty,
						At(TensorNumeralClassDiagonal.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)))
				blocksOn := a.Have(
					"the two blocks lie on the sites",
					"site_tensor_on(R, J, site_power(R, T, d + 1)) ∧ site_tensor_on(R, J, site_power(R, U, d))",
					By(
						onT,
						onU,
						At(site_tensor.PowerOn.Read(R), J, T, nextD),
						At(site_tensor.PowerOn.Read(R), J, U, d),
						SitePowerDef.At(ops, T, nextD),
						SitePowerDef.At(ops, U, d)))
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
						numerals,
						strictBlocks,
						At(
							ctx.AtTypeVars(uniformStrictTensorCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							ops,
							J,
							sourceBlock,
							targetBlock)))
				productMonoid := a.Have(
					"the classes form a commutative monoid under the product",
					"comm_monoid_on(«tensorClasses»(R, J), «classProduct»(R, J), «unitClass»(R, J))",
					By(R, finiteJ, TensorClassProductMonoid.At(ops, J)))
				sourceClass := a.Have(
					"the source class is a class",
					"«restrictionClass»(R, J, T) ∈ «tensorClasses»(R, J)",
					By(onT, TensorClassInQuotient.At(ops, J, T)))
				targetClass := a.Have(
					"the target class is a class",
					"«restrictionClass»(R, J, U) ∈ «tensorClasses»(R, J)",
					By(onU, TensorClassInQuotient.At(ops, J, U)))
				sourceBlockClass := a.Have(
					"the class of the source block is a power of the source class",
					"«powerClass»(R, J, T, d + 1) = «restrictionClass»(R, J, site_power(R, T, d + 1))",
					By(R, onT, At(classPower, ops, J, T, nextD)))
				targetBlockClass := a.Have(
					"the class of the target block is a power of the target class",
					"«powerClass»(R, J, U, d) = «restrictionClass»(R, J, site_power(R, U, d))",
					By(R, onU, At(classPower, ops, J, U, d)))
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
									"powers of a power of the source class multiply exponents",
									"monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «powerClass»(R, J, T, d + 1), q) = "+
										"«powerClass»(R, J, T, (d + 1) * q)",
									By(
										sourceClass,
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
									"powers of a power of the target class multiply exponents",
									"monoid_pow(«classProduct»(R, J), «unitClass»(R, J), «powerClass»(R, J, U, d), q) = "+
										"«powerClass»(R, J, U, d * q)",
									By(
										targetClass,
										At(
											comm_monoid.PowPowOn.Read(productMonoid),
											b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(R, J, U)"),
											d,
											q)))
								targetRepeated := b.Have(
									"so the repeated target block is a power of the target class",
									"«powerClass»(R, J, site_power(R, U, d), q) = «powerClass»(R, J, U, d * q)",
									By(sourceBlockClass, targetBlockClass, sourceRepeated, sourceExponents, targetExponents))
								blockCopies := b.Have(
									"the q-th powers of the blocks compare with k copies",
									"power_copies(R, J, site_power(R, T, d + 1), site_power(R, U, d), q, k)",
									By(positive, copies))
								inClasses := b.Have(
									"read as a comparison of classes",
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
										blockCopies,
										At(
											ctx.AtTypeVars(classComparisonWithCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
											ops,
											J,
											sourceBlock,
											targetBlock,
											q,
											k)))
								b.Show(
									"rewrite the repeated blocks and the copies",
									By(
										sourceBlockClass,
										targetBlockClass,
										sourceRepeated,
										targetRepeated,
										sourceExponents,
										targetExponents,
										numerals.At(k),
										inClasses))
							}))))
			})
			strictBinaryGrowthObstructsCut := proveStrictBinaryGrowthObstructsCut(ctx)
			extractBinaryDiagonalFromUniformCopies := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀V:site_tensor(A, B). ∀k:num.",
				Hypotheses: []string{
					"finite(J)",
					"site_tensor_on(field_ring(F), J, V)",
					"∀n:num. " +
						"    0 < n ⇒ " +
						"    power_copies(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(2)), V, n, k)",
					"«rankAcrossCut»(F, J, V)",
					"«binaryFromPairs»(field_ring(F), J, V)",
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
				finiteJ, onV, uniformCopies, rankAcrossCuts, binaryFromPairs Fact,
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
								At(ctx.AtTypeVars(strictBinaryGrowthObstructsCut, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									a.TermAs[FieldOps[A]]("F"), J, S, V, k)))
						b.Show(
							"without a factorization the cut is crossed by a binary diagonal",
							By(noFactorization, cut, rankAcrossCuts.At(S)))
					}))
				a.Show(
					"binary diagonals across every cut give the binary diagonal of a power",
					By(binaryFromPairs, crossingPairs))
			})
			strictTensorComparison := ctx.Lemma(Statement{
				Binders: "∀F:field_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"finite(J)",
					"J ≠ ∅",
					"2 ≤ card(J)",
					"site_tensor_on(field_ring(F), J, T)",
					"site_tensor_on(field_ring(F), J, U)",
					"∀V:site_tensor(A, B). site_tensor_on(field_ring(F), J, V) ⇒ «rankAcrossCut»(F, J, V)",
					"∀V:site_tensor(A, B). " +
						"    site_tensor_on(field_ring(F), J, V) ⇒ «binaryFromPairs»(field_ring(F), J, V)",
					"«tensorBlockAbsorption»(field_ring(F), J, T, U)",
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
				finiteJ, nonempty, twoSites, onT, onU, rankAcrossCuts, binaryFromCrossingPairs, absorbTensorBlocks, strictlyBelow Fact,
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
					By(
						commutativeRing,
						finiteJ,
						nonempty,
						quotientOrder,
						At(
							ctx.AtTypeVars(normalizedSpectrumNonempty, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)))
				a.Cases(a.TermAs[Bool]("site_nonzero(field_ring(F), T)"))
				a.When(
					"a nonzero source: absorb the block scale in spare target factors",
					func(b *Argument, sourceNonzero Fact) {
						sourcePriceBounds := b.Have(
							"the nonzero source is priced between one and its number of words",
							Statement{
								Binders:    "∀f:(site_tensor(A, B) → real).",
								Hypotheses: []string{"f ∈ compact_spectrum(field_ring(F), J)"},
								Conclusion: "&1 ≤ f(T) ∧ f(T) ≤ &card(indexed_functions(J, λs:B. λk:num. 0, T.labels))",
							},
							By(
								F,
								nonempty,
								onT,
								sourceNonzero,
								At(NonzeroTensorPriceBounds.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), fieldOps, J, T)))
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
							By(F, nonempty, onU, nonzeroTarget, UnitRestrictsFromNonzero.At(fieldOps, J, U)))
						unitOn := b.Have(
							"the unit tensor lies on the sites",
							"site_tensor_on(field_ring(F), J, site_unit(field_ring(F)))",
							By(finiteJ, At(site_tensor.UnitOn.Read(commutativeRing), J)))
						unitBelowTargetClass := b.Have(
							"so the unit class lies below the target class",
							"«classOrder»(field_ring(F), "+
								"    J, "+
								"    «unitClass»(field_ring(F), J), "+
								"    «restrictionClass»(field_ring(F), J, U))",
							By(
								unitOn,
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
									ctx.AtTypeVars(targetPowerAboveBinaryDiagonal, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									fieldOps,
									J,
									T,
									U)))
						numeralClasses := b.Have(
							"each numeral class is the class of the diagonal with that many labels",
							"∀n:num. "+
								"    «numeralClass»(field_ring(F), J, n) = "+
								"    «restrictionClass»(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(n)))",
							By(
								commutativeRing,
								finiteJ,
								nonempty,
								At(TensorNumeralClassDiagonal.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ops, J)))
						binaryDiagonalOn := b.Have(
							"the binary diagonal lies on the sites",
							"site_tensor_on(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(2)))",
							By(
								finiteJ,
								nonempty,
								set_order.SubsetRefl.Inst[B]().At(J),
								At(site_tensor.NumberLabelsCard, b.TermAs[Nat]("2")),
								At(
									site_tensor.DiagonalOn.Read(commutativeRing),
									J,
									J,
									b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)"))))
						targetPower := b.TermAs[SiteTensor[A, B]]("site_power(field_ring(F), U, targetScale)")
						targetPowerOn := b.Have(
							"the chosen target power lies on the sites",
							"site_tensor_on(field_ring(F), J, site_power(field_ring(F), U, targetScale))",
							By(
								onU,
								At(site_tensor.PowerOn.Read(commutativeRing), J, U, targetScale),
								SitePowerDef.At(ops, U, targetScale)))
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
								binaryDiagonalOn,
								targetPowerOn,
								numeralClasses,
								quotientOrder,
								targetPowerPriceGap,
								At(
									ctx.AtTypeVars(uniformStrictTensorCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									b.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(2))"),
									targetPower)))
						rankTwoAcrossTargetCuts := b.Have(
							"a cut of the target power without a rank-one factorization has a crossing pair",
							"«rankAcrossCut»(F, J, site_power(field_ring(F), U, targetScale))",
							By(targetPowerOn, rankAcrossCuts.At(targetPower)))
						binaryDiagonalFromTargetPairs := b.Have(
							"crossing pairs of the target power give a binary diagonal in one of its powers",
							"«binaryFromPairs»(field_ring(F), J, site_power(field_ring(F), U, targetScale))",
							By(targetPowerOn, binaryFromCrossingPairs.At(targetPower)))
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
								targetPowerOn,
								uniformDiagonalCopies,
								rankTwoAcrossTargetCuts,
								binaryDiagonalFromTargetPairs,
								At(
									ctx.AtTypeVars(
										extractBinaryDiagonalFromUniformCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
									ctx.AtTypeVars(
										binaryRestrictionReadsQuotientPowerOrder, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
									ctx.AtTypeVars(strictTensorBlockGap, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
									ctx.AtTypeVars(strictBlocksWithUniformCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
									ops,
									J,
									T,
									U,
									blockSize)))
						copyNumeralInQuotient := b.Have(
							"the numeral class of the copy count is a class",
							"«numeralClass»(field_ring(F), J, blockCopies) ∈ «tensorClasses»(field_ring(F), J)",
							Derive(func(c *Argument) {
								copiesOn := c.Have(
									"the diagonal with that many labels lies on the sites",
									"site_tensor_on(field_ring(F), J, site_diagonal(field_ring(F), J, number_labels(blockCopies)))",
									By(
										finiteJ,
										nonempty,
										At(site_tensor.NumberLabelsCard, blockCopies),
										set_order.SubsetRefl.Inst[B]().At(J),
										At(
											site_tensor.DiagonalOn.Read(commutativeRing),
											J,
											J,
											c.TermAs[Set[Fun[Nat, Nat]]]("number_labels(blockCopies)"))))
								c.Show(
									"the numeral class is the class of that diagonal",
									By(
										copiesOn,
										numeralClasses.At(blockCopies),
										TensorClassInQuotient.At(
											ops, J, c.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), J, number_labels(blockCopies))"))))
							}))
						restrictionThreshold, absorbedCopyBounds := b.ObtainAs[Nat](
							"spare target factors absorb the copies, ordering all large powers",
							"∃restrictionThreshold:num. ∀n:num. "+
								"    restrictionThreshold ≤ n ⇒ "+
								"    «classOrder»(field_ring(F), "+
								"        J, "+
								"        «powerClass»(field_ring(F), J, T, n), "+
								"        «powerClass»(field_ring(F), J, U, n))",
							By(
								copyNumeralInQuotient,
								uniformBlockCopies,
								unitBelowTargetClass,
								binaryDiagonalBelowTargetPower,
								absorbTensorBlocks.At(blockCopies, blockSize, b.TermAs[Nat]("targetScale * diagonalPower"))))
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
									ctx.AtTypeVars(
										tensorRestrictionReadsQuotientPowerOrder, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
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
								ZeroTensorPowersRestrict.At(ops, J, T, U, n)))
					})
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				J *Expr[Set[B]],
				T, U *Expr[SiteTensor[A, B]],
				fieldPresentation, finiteSites, twoSites, sourceOn, targetOn Fact,
			) {
				nonStrict := a.Have(
					"compactness, nonemptiness, and the comparison with a copy rate",
					"compact_in(spectrum_topology(R,J), compact_spectrum(R,J)) ∧ "+
						"compact_spectrum(R,J) ≠ ∅ ∧ "+
						"((∀f:(site_tensor(A,B) → real). f ∈ compact_spectrum(R,J) ⇒ f(T) ≤ f(U)) ⇔ "+
						"    ∀e:real. "+
						"        &0 < e ⇒ "+
						"        ∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R,J,T,U,n,k))",
					By(
						fieldPresentation,
						finiteSites,
						twoSites,
						sourceOn,
						targetOn,
						At(
							ctx.AtTypeVars(nonStrictTensorComparison, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
							R,
							J,
							T,
							U)),
				)
				F, fieldWitness := a.UnpackAs[FieldOps[A]](fieldPresentation, "F")
				fieldParts := a.Conjuncts(
					fieldWitness,
					"the presenting field",
					"the underlying ring is R")
				fieldLaw, ringEquality := fieldParts[0], fieldParts[1]
				fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
				commutativeRing := a.Have(
					"the underlying ring is commutative",
					"comm_ring_on(field_ring(F))",
					By(fieldLaw, field.RingOn.At(F)),
				)
				nonempty := a.Have(
					"at least two sites gives a nonempty site set",
					"J ≠ ∅",
					ByArith(finiteSites, twoSites, cardinality.CardEqZero.Inst[B]().At(J)),
				)
				sourceInField := a.Have(
					"the source uses the presenting field",
					"site_tensor_on(field_ring(F), J, T)",
					By(Normalized, ringEquality, sourceOn),
				)
				targetInField := a.Have(
					"the target uses the presenting field",
					"site_tensor_on(field_ring(F), J, U)",
					By(Normalized, ringEquality, targetOn),
				)
				quotientOrder := a.Have(
					"the mutual restriction classes carry Strassen order",
					"«tensorStrassenOrder»(field_ring(F),J)",
					By(fieldLaw, finiteSites, nonempty, twoSites, TensorClassesStrassenOrder.At(F, J)),
				)
				rankAcrossCuts := a.Have(
					"a cut without rank-one factors supplies a crossing pair restriction",
					"∀V:site_tensor(A,B). site_tensor_on(field_ring(F),J,V) ⇒ «rankAcrossCut»(F,J,V)",
					Derive(func(b *Argument) {
						V := b.FixAs[SiteTensor[A, B]]("V")
						valid := b.Assume()
						S := b.FixAs[Set[B]]("S")
						inside := b.Assume()
						leftNonempty := b.Assume()
						rightNonempty := b.Assume()
						noFactors := b.Assume()
						b.Show(
							"extract the binary diagonal across the cut",
							By(
								fieldLaw,
								valid,
								inside,
								leftNonempty,
								rightNonempty,
								noFactors,
								RankTwoAcrossCut.At(F, J, S, V)),
						)
					}),
				)
				extractBinary := a.Have(
					"crossing pairs supply a binary diagonal in some positive power",
					"∀V:site_tensor(A,B). site_tensor_on(field_ring(F),J,V) ⇒ «binaryFromPairs»(field_ring(F),J,V)",
					Derive(func(b *Argument) {
						V := b.FixAs[SiteTensor[A, B]]("V")
						valid := b.Assume()
						crosses := b.Assume()
						b.Show(
							"join the pair diagonals on the site set",
							By(
								commutativeRing,
								finiteSites,
								twoSites,
								valid,
								crosses,
								BinaryDiagonalFromCrossingPairs.At(fieldRing, J, V)),
						)
					}),
				)
				scaleAbsorbs := a.Have(
					"a binary target power absorbs the bounded block scale in the quotient",
					"«tensorBlockAbsorption»(field_ring(F),J,T,U)",
					Derive(func(b *Argument) {
						sourceClass := b.Have(
							"the source class lies in the quotient",
							"«restrictionClass»(field_ring(F),J,T) ∈ «tensorClasses»(field_ring(F),J)",
							By(sourceInField, TensorClassInQuotient.At(fieldRing, J, T)),
						)
						targetClass := b.Have(
							"the target class lies in the quotient",
							"«restrictionClass»(field_ring(F),J,U) ∈ «tensorClasses»(field_ring(F),J)",
							By(targetInField, TensorClassInQuotient.At(fieldRing, J, U)),
						)
						b.FixAs[Nat]("k")
						d := b.FixAs[Nat]("d")
						h := b.FixAs[Nat]("h")
						copyClass := b.Assume()
						unitBelow := b.Assume()
						binaryBelow := b.Assume()
						blockComparison := b.Assume()
						record := b.TermAs[strassen_preorder.StrassenOps[Set[SiteTensor[A, B]]]](
							"«tensorOrder»(field_ring(F), J)")
						x := b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(field_ring(F),J,T)")
						y := b.TermAs[Set[SiteTensor[A, B]]]("«restrictionClass»(field_ring(F),J,U)")
						c := b.TermAs[Set[SiteTensor[A, B]]]("«numeralClass»(field_ring(F),J,k)")
						b.Show(
							"absorb the fixed scale in spare target factors",
							By(
								quotientOrder,
								sourceClass,
								targetClass,
								copyClass,
								unitBelow,
								binaryBelow,
								blockComparison,
								strassen_preorder.AbsorbPowerBlocks.At(record, x, y, c, d, h)),
						)
					}),
				)
				a.Show(
					"combine the four spectral comparison conclusions",
					SplitConjAll(
						Case(
							"compactness in the tensor spectrum topology",
							By(nonStrict),
						),
						Case(
							"existence of a normalized spectral point",
							By(nonStrict),
						),
						Case(
							"equivalence with subexponential copy restriction",
							By(nonStrict),
						),
						Case(
							"strict comparison eventually restricts without extra copies",
							ringEquality.Rw(),
							Derive(func(b *Argument) {
								strict := b.Assume()
								b.Show(
									"apply strict comparison over the presenting field",
									By(
										fieldLaw,
										finiteSites,
										nonempty,
										twoSites,
										sourceInField,
										targetInField,
										rankAcrossCuts,
										extractBinary,
										scaleAbsorbs,
										strict,
										At(
											ctx.AtTypeVars(strictTensorComparison, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), F, J, T, U)),
								)
							}),
						),
					),
				)
			})
		},
	),
})}
