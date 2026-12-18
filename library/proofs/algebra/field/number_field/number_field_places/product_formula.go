package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/lefschetz"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductFormula balances the archimedean and finite logarithms of a
// nonzero number-field element and identifies their normalization in a tower.
var ProductFormula = productFormulaThm{family.Add(registry.ProofEntry{
	Name: "ProductFormula",
	Key:  "prop_9992e36cf82618fe",
	Reading: "The weighted sum of logarithmic absolute values of a nonzero " +
		"scalar is zero. Normalized local weights sum compatibly under extension.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "finite(nf_support(K, x)) ∧ " +
			"real_sum(nf_embeddings(K), λu:(complex → complex). log(|u(x)|)) / &nf_degree(K) + " +
			"real_sum(nf_support(K, x), λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, x)) = " +
			"&0 ∧ " +
			"(∀E:field_ops(complex). ∀P:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ⇒ " +
			"    real_sum(nf_fibre(K, E, P), nf_weight(E)) = nf_weight(K, P)) ∧ " +
			"(∀E:field_ops(complex). ∀P W:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ∧ W ∈ nf_fibre(K, E, P) ⇒ " +
			"    nf_log_abs(E, W, x) = nf_log_abs(K, P, x))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			degreeTower := absoluteDegreeTowerSection(ctx)
			weights := relativeWeightsSection(ctx, degreeTower)
			logRestriction := relativeLogAbsSection(ctx)
			embeddingAbsPositive := embeddingAbsPositiveSection(ctx)
			archNorm := principalNormLogSection(ctx, embeddingAbsPositive)
			finite := integralFiniteSumSection(ctx)
			integral := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(complex). ∀x:complex.",
				Hypotheses: []string{"nf_host(K)", "x ∈ nf_integers(K).carrier", "x ≠ &0"},
				Conclusion: "finite(nf_support(K, x)) ∧ " +
					"sum(nf_embeddings(K), λu:(complex → complex). log(|u(x)|)) / &nf_degree(K) + " +
					"sum(nf_support(K, x), λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, x)) = " +
					"&0",
			}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
				archimedean := a.Have(
					"The embedding logarithms sum to the logarithm of the principal ideal norm",
					"log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier)))) = "+
						"sum(nf_embeddings(K), λu:(complex → complex). log(|u(x)|))",
					By(host, integral, nonzero, At(archNorm, K, x)),
				)
				nonarchimedean := a.Have(
					"The weighted finite logarithms contribute the negative normalized norm logarithm",
					"finite(nf_support(K, x)) ∧ "+
						"sum(nf_support(K, x), λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, x)) = "+
						"(-&1 / &nf_degree(K)) * "+
						"log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier))))",
					By(host, integral, nonzero, At(finite, K, x)),
				)
				positive := a.Have(
					"The absolute degree is positive",
					"&0 < real_of_num(nf_degree(K))",
					ByArith(host, DegreePositive.At(K)))
				a.Show(
					"The archimedean and finite terms cancel",
					ByArith(archimedean, nonarchimedean, positive))
			})
			archAdd := archLogAddSection(ctx, embeddingAbsPositive)
			finiteAdd := finiteLogAddSection(ctx)
			product := productFormulaFractionSection(ctx, integral, archAdd, finiteAdd)
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				x *Expr[Complex],
				host, inK, nonzero Fact,
			) {
				a.Do(SplitConjAll(
					Case(
						"Only finitely many finite primes have nonzero order",
						By(host, inK, nonzero, At(product, K, x))),
					Case(
						"The normalized archimedean and finite logarithms sum to zero",
						By(host, inK, nonzero, At(product, K, x))),
					Case(
						"Weights above a prime add to its weight",
						Derive(func(a *Argument) {
							E := a.FixAs[FieldOps[Complex]]("E")
							P := a.FixAs[Set[Complex]]("P")
							extension := a.Assume()
							a.Show(
								"Sum the weights in the relative fibre",
								By(extension, At(weights, K, E, P)))
						})),
					Case(
						"Normalized logarithms agree under restriction",
						Derive(func(a *Argument) {
							E := a.FixAs[FieldOps[Complex]]("E")
							P := a.FixAs[Set[Complex]]("P")
							W := a.FixAs[Set[Complex]]("W")
							extension := a.Assume()
							a.Show(
								"Restrict the logarithmic absolute value from W to P",
								By(inK, nonzero, extension, At(logRestriction, K, E, P, W, x)))
						})),
				))
			})
		}),
})}

// ExtensionFinite — in a tower ℚ ⊆ F ⊆ E of number fields both steps are
// finite: E is finite over its rationals, which are those of F and so lie in F,
// and a finite extension is finite over an intermediate field, which is finite
// over the bottom.
var ExtensionFinite = extensionFiniteThm{family.Add(registry.ProofEntry{
	Name: "ExtensionFinite",
	Key:  "prop_ff0dbef7ec479abd",
	Build: family.Theorem(Statement{
		Binders:    "∀F E:field_ops(complex).",
		Hypotheses: []string{"nf_extension(F, E)"},
		Conclusion: "finite_extension(E, rational_image(E), F.carrier) ∧ " +
			"finite_extension(E, F.carrier, E.carrier)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension Fact) {
		inclusion := a.Have(
			"F and E are number fields and F is a subfield of E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ subfield(E, F.carrier)",
			By(extension, ExtensionSubfield.At(F, E)))
		rationals := a.Have(
			"the rationals of E are those of F, so they lie in F",
			"rational_image(E) ⊆ F.carrier",
			By(
				Normalized,
				extension,
				inclusion,
				NfHostDef.At(F),
				HostRationalExtension.At(F),
				ExtensionRationals.At(F, E),
				field.SubfieldSubset.At(F, a.TermAs[Set[Complex]]("rational_image(F)"))))
		a.Show(
			"E is finite over its rationals, so over F, and F over the rationals",
			By(
				inclusion,
				rationals,
				NfHostDef.At(E),
				HostRationalExtension.At(E),
				field.CarrierSubfield.At(E),
				field_extension.TowerFinite.At(E,
					a.TermAs[Set[Complex]]("rational_image(E)"),
					a.TermAs[Set[Complex]]("F.carrier"),
					a.TermAs[Set[Complex]]("E.carrier"))))
	}),
})}

// DegreePositive — a number field has positive degree: it is a finite extension
// of its rational subfield, and a finite extension has positive degree.
var DegreePositive = degreePositiveThm{family.Add(registry.ProofEntry{
	Name: "DegreePositive",
	Key:  "prop_dc2ab641b91690db",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "0 < nf_degree(K)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		extension := a.Have(
			"K is finite over its rational subfield",
			"field_on(K) ∧ subfield(K, rational_image(K)) ∧ finite_extension(K, rational_image(K), K.carrier)",
			By(host, NfHostDef.At(K), HostRationalExtension.At(K)),
		)
		q := a.TermAs[Set[Complex]]("rational_image(K)")
		carrier := a.TermAs[Set[Complex]]("K.carrier")
		fullField := a.Have(
			"Read K as the top field of the extension",
			"subfield(K, K.carrier) ∧ rational_image(K) ⊆ K.carrier",
			By(extension, field.CarrierSubfield.At(K), field.SubfieldSubset.At(K, q)),
		)
		a.Show(
			"The degree of a finite field extension is positive",
			By(
				Normalized,
				extension,
				fullField,
				NfDegreeDef.At(K),
				field_extension.ExtensionDegreePositive.At(K, q, carrier)))
	}),
})}

func absoluteDegreeTowerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K E:field_ops(complex).",
		Hypotheses: []string{"nf_extension(K, E)"},
		Conclusion: "nf_degree(E) = nf_degree(K) * extension_degree(E, K.carrier, E.carrier)",
	}, func(a *Argument, K, E *Expr[FieldOps[Complex]], extension Fact) {
		inclusion := a.Have(
			"The base is the restriction of the upper field to its subfield",
			"nf_host(K) ∧ "+
				"nf_host(E) ∧ "+
				"K.carrier ⊆ E.carrier ∧ "+
				"K = restrict_field(E, K.carrier) ∧ "+
				"subfield(E, K.carrier)",
			By(extension, ExtensionSubfield.At(K, E)),
		)
		Q := a.TermAs[Set[Complex]]("rational_image(E)")
		C := a.TermAs[Set[Complex]]("K.carrier")
		D := a.TermAs[Set[Complex]]("E.carrier")
		rationals := a.Have(
			"The base and upper fields have the same rational subfield",
			"rational_image(K) = rational_image(E) ∧ rational_image(E) ⊆ K.carrier",
			By(
				Normalized,
				extension,
				inclusion,
				NfHostDef.At(K),
				HostRationalExtension.At(K),
				ExtensionRationals.At(K, E),
				field.SubfieldSubset.At(K, a.TermAs[Set[Complex]]("rational_image(K)"))),
		)
		tower := a.Have(
			"The degree over the rationals factors through K",
			"extension_degree(E, rational_image(E), E.carrier) = "+
				"extension_degree(E, rational_image(E), K.carrier) * extension_degree(E, K.carrier, E.carrier)",
			By(
				extension,
				inclusion,
				rationals,
				NfHostDef.At(E),
				HostRationalExtension.At(E),
				field.CarrierSubfield.At(E),
				ExtensionFinite.At(K, E),
				field_extension.TowerLaw.At(E, Q, C, D)),
		)
		restrictedDegree := a.Have(
			"Reading the rational degree in a restriction of the upper field gives the same value",
			"extension_degree(restrict_field(E, K.carrier), rational_image(E), K.carrier) = "+
				"extension_degree(E, rational_image(E), K.carrier)",
			By(field_extension.RestrictedFieldExtension.At(E, C, Q, C)),
		)
		baseDegree := a.Have(
			"The degree of K is unchanged when computed in the upper field",
			"nf_degree(K) = extension_degree(E, rational_image(E), K.carrier)",
			By(Normalized, inclusion, rationals, restrictedDegree, NfDegreeDef.At(K)),
		)
		a.Show(
			"The absolute degrees satisfy the tower law",
			By(Normalized, tower, baseDegree, NfDegreeDef.At(E)))
	})
}

func relativeWeightsSection(
	ctx *Script,
	degreeTower *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{"nf_extension(K, E)", "nf_prime(K, P)"},
		Conclusion: "sum(nf_fibre(K, E, P), nf_weight(E)) = nf_weight(K, P)",
		Abbrev: Abbrev{
			{Name: "placeDegree", Text: "λW:set(complex). nf_rel_e(K, E, P, W) * nf_rel_f(K, E, P, W)"},
			{Name: "baseOverUpper", Text: "real_of_num(nf_e(K, P) * nf_f(K, P)) / &nf_degree(E)"},
		},
	}, func(a *Argument, K, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
		fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(K, E, P)")
		placeDegree := a.TermAs[Fun[Set[Complex], Nat]]("«placeDegree»")
		placeDegreeReal := a.TermAs[Fun[Set[Complex], Real]](
			"λW:set(complex). real_of_num(«placeDegree»(W))")
		coefficient := a.TermAs[Real]("«baseOverUpper»")
		finite := a.Have(
			"There are finitely many primes of E over P",
			"finite(nf_fibre(K, E, P))",
			By(extension, prime, RelativeDegreeSum.At(K, E, P)),
		)
		positive := a.Have(
			"The absolute degrees are positive",
			"&0 < real_of_num(nf_degree(K)) ∧ &0 < real_of_num(nf_degree(E))",
			ByArith(extension, NfExtensionDef.At(K, E), DegreePositive.At(K), DegreePositive.At(E)),
		)
		castDegrees := a.Have(
			"The degree tower identity also holds over the reals",
			"real_of_num(nf_degree(E)) = "+
				"&nf_degree(K) * real_of_num(extension_degree(E, K.carrier, E.carrier))",
			ByArith(extension, At(degreeTower, K, E)),
		)
		positiveRelative := a.Have(
			"The relative degree is positive",
			"&0 < real_of_num(extension_degree(E, K.carrier, E.carrier))",
			ByArith(positive, castDegrees),
		)
		castDegreeSum := a.Have(
			"The sum of the local relative degrees is the global relative degree",
			"sum(nf_fibre(K, E, P), λW:set(complex). real_of_num(«placeDegree»(W))) = "+
				"real_of_num(extension_degree(E, K.carrier, E.carrier))",
			By(
				extension,
				prime,
				finite,
				RelativeDegreeSum.At(K, E, P),
				At(real_sum.RealOfNatSum.Inst[Set[Complex]](), fibre, placeDegree)),
		)
		individual := a.Have(
			"The weight at W is proportional to its relative local degree",
			Statement{
				Binders: "∀W:set(complex).",
				Hypotheses: []string{
					"W ∈ nf_fibre(K, E, P)",
				},
				Conclusion: "nf_weight(E, W) = «baseOverUpper» * real_of_num(«placeDegree»(W))",
			},
			Derive(func(a *Argument) {
				W := a.FixAs[Set[Complex]]("W")
				inFibre := a.Assume()
				ramification := a.Have(
					"Ramification indices multiply",
					"nf_e(E, W) = nf_e(K, P) * nf_rel_e(K, E, P, W)",
					By(extension, prime, inFibre, RamificationProduct.At(K, E, P, W)))
				residue := a.Have(
					"Residue degrees multiply",
					"nf_f(E, W) = nf_f(K, P) * nf_rel_f(K, E, P, W)",
					By(extension, prime, inFibre, ResidueExtension.At(K, E, P, W)))
				a.Show(
					"Multiply the absolute indices and divide by the degree of E",
					Simp(Fwd(NfWeightDef), Fwd(ramification), Fwd(residue)),
					ByArith(positive))
			}),
		)
		fibreSum := a.Have(
			"The fibre weight is the common coefficient times the relative degree",
			"sum(nf_fibre(K, E, P), nf_weight(E)) = "+
				"«baseOverUpper» * real_of_num(extension_degree(E, K.carrier, E.carrier))",
			By(
				individual,
				castDegreeSum,
				At(
					real_sum.Congruence.Inst[Set[Complex]](),
					fibre,
					a.TermAs[Fun[Set[Complex], Real]]("nf_weight(E)"),
					a.TermAs[Fun[Set[Complex], Real]](
						"λW:set(complex). «baseOverUpper» * real_of_num(«placeDegree»(W))")),
				At(real_sum.ScalarLeft.Inst[Set[Complex]](), coefficient, placeDegreeReal, fibre)),
		)
		cancel := a.Have(
			"Cancel the relative degree against its factor in the absolute degree",
			"«baseOverUpper» * real_of_num(extension_degree(E, K.carrier, E.carrier)) = nf_weight(K, P)",
			Simp(
				Fwd(NfWeightDef),
				Fwd(castDegrees),
				Fwd(real_field.RealDivDef),
				Fwd(field.InvMul.Read(real_field.Field))),
			ByArith(positive, positiveRelative),
		)
		a.Show(
			"The sum of the upper weights is the base weight",
			By(fibreSum, cancel))
	})
}

func relativeLogAbsSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(K, E)",
			"nf_prime(K, P)",
			"W ∈ nf_fibre(K, E, P)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "nf_log_abs(E, W, x) = nf_log_abs(K, P, x)",
	}, func(
		a *Argument,
		K, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		x *Expr[Complex],
		extension, prime, inFibre, inK, nonzero Fact,
	) {
		upperPrime := a.Have(
			"W is a prime of the upper field",
			"nf_prime(E, W)",
			BySets(inFibre, NfFibreDef.At(K, E, P)),
		)
		primeBelow := a.Have(
			"The two places lie over the same rational prime",
			"nf_below(E, W) = nf_below(K, P)",
			By(extension, prime, inFibre, CommonRationalPrime.At(K, E, P, W)),
		)
		positive := a.Have(
			"The absolute ramification indices are positive",
			"&0 < real_of_num(nf_e(K, P)) ∧ &0 < real_of_num(nf_e(E, W))",
			ByArith(
				extension,
				prime,
				upperPrime,
				NfExtensionDef.At(K, E),
				FinitePlaceData.At(K, P),
				FinitePlaceData.At(E, W)),
		)
		ramification := a.Have(
			"The absolute index scales by the relative ramification index",
			"real_of_num(nf_e(E, W)) = real_of_num(nf_e(K, P)) * real_of_num(nf_rel_e(K, E, P, W))",
			ByArith(extension, prime, inFibre, RamificationProduct.At(K, E, P, W)),
		)
		order := a.Have(
			"The order of x scales by the same index",
			"real_of_int(nf_order(E, W, x)) = &nf_rel_e(K, E, P, W) * real_of_int(nf_order(K, P, x))",
			By(
				extension,
				prime,
				inFibre,
				inK,
				nonzero,
				OrderRestriction.At(K, E, P, W, x),
				real_int.MulBridge.At(
					a.TermAs[Int]("int_of_num(nf_rel_e(K, E, P, W))"), a.TermAs[Int]("nf_order(K, P, x)")),
				real_int.OfNumBridge.At(a.TermAs[Nat]("nf_rel_e(K, E, P, W)"))),
		)
		positiveRelative := a.Have(
			"The relative ramification index is positive",
			"&0 < real_of_num(nf_rel_e(K, E, P, W))",
			ByArith(positive, ramification),
		)
		a.Show(
			"The scaling factors cancel in the normalized logarithm",
			Simp(
				Fwd(NfLogAbsDef),
				Fwd(primeBelow),
				Fwd(ramification),
				Fwd(order),
				Fwd(real_field.RealDivDef),
				Fwd(field.InvMul.Read(real_field.Field))),
			ByArith(positive, positiveRelative))
	})
}

func embeddingAbsPositiveSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex.",
		Hypotheses: []string{"nf_host(K)", "u ∈ nf_embeddings(K)", "x ∈ K.carrier", "x ≠ &0"},
		Conclusion: "&0 < |u(x)|",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		host, embedding, inK, nonzero Fact,
	) {
		fieldRing := a.Have(
			"The field uses complex arithmetic",
			"field_on(K) ∧ field_ring(K).carrier = K.carrier ∧ field_ring(K).zero = &0",
			By(host, IntegersSubring.At(K), FieldRingProjections.At(K)),
		)
		hom := a.Have(
			"An embedding is a homomorphism to the complex field",
			"ring_homomorphism(field_ring(K), field_ring(complex_field_ops), u)",
			BySets(embedding, At(NfEmbeddingsDef, K), complex_field.ComplexFieldRing),
		)
		target := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		injective := a.Have(
			"A field homomorphism is injective",
			"injective_on(K.carrier, u)",
			By(
				fieldRing,
				hom,
				complex_field.FieldOn,
				At(
					ring_homomorphism.FieldHomomorphismInjective.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
					K,
					target,
					u)),
		)
		imageNonzero := a.Have(
			"An embedding sends a nonzero element to a nonzero complex number",
			"u(x) ≠ &0",
			By(
				Normalized,
				inK,
				nonzero,
				fieldRing,
				hom,
				injective,
				complex_field.ComplexFieldRing,
				complex_field.ComplexRingDef,
				At(
					ring_homomorphism.ZeroIffImageZero.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
					a.Term("field_ring(K)"),
					a.Term("field_ring(complex_field_ops)"),
					u,
					x)),
		)
		a.Show(
			"The modulus of a nonzero complex number is positive",
			By(imageNonzero, complex_abs.AbsPosIffNonzero.At(u.Apply(x))))
	})
}

func archLogAddSection(
	ctx *Script,
	embeddingAbsPositive *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
			"x ≠ &0",
			"y ≠ &0",
		},
		Conclusion: "log(|u(K.mul(x, y))|) = log(|u(x)|) + log(|u(y)|)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x, y *Expr[Complex],
		host, embedding, xInK, yInK, xNonzero, yNonzero Fact,
	) {
		product := a.Have(
			"The embedding and modulus preserve products",
			"|u(K.mul(x, y))| = |u(x)| * |u(y)|",
			By(
				Normalized,
				host,
				embedding,
				xInK,
				yInK,
				HostComplexOperations.At(K),
				EmbeddingMultiplicative.At(K, u, x, y),
				complex_abs.AbsMul.At(u.Apply(x), u.Apply(y))),
		)
		a.Show(
			"The logarithms add because both moduli are positive",
			By(
				host,
				embedding,
				xInK,
				yInK,
				xNonzero,
				yNonzero,
				product,
				At(embeddingAbsPositive, K, u, x),
				At(embeddingAbsPositive, K, u, y),
				real_exp_log.LogMul.At(a.TermAs[Real]("|u(x)|"), a.TermAs[Real]("|u(y)|"))))
	})
}

func finiteLogAddSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
			"x ≠ &0",
			"y ≠ &0",
		},
		Conclusion: "nf_order(K, P, K.mul(x, y)) = nf_order(K, P, x) + nf_order(K, P, y) ∧ " +
			"nf_weight(K, P) * nf_log_abs(K, P, K.mul(x, y)) = " +
			"nf_weight(K, P) * nf_log_abs(K, P, x) + nf_weight(K, P) * nf_log_abs(K, P, y)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		x, y *Expr[Complex],
		host, prime, xInK, yInK, xNonzero, yNonzero Fact,
	) {
		order := a.Have(
			"The discrete order takes a product to a sum",
			"nf_order(K, P, K.mul(x, y)) = nf_order(K, P, x) + nf_order(K, P, y)",
			By(host, xInK, yInK, xNonzero, yNonzero, HostComplexOperations.At(K), OrderProduct.At(K, P, x, y)),
		)
		orderReal := a.Have(
			"The real-valued orders add as well",
			"real_of_int(nf_order(K, P, K.mul(x, y))) = "+
				"real_of_int(nf_order(K, P, x)) + real_of_int(nf_order(K, P, y))",
			By(
				order,
				real_int.AddBridge.At(a.TermAs[Int]("nf_order(K, P, x)"), a.TermAs[Int]("nf_order(K, P, y)"))),
		)
		positive := a.Have(
			"The absolute ramification index is positive",
			"&0 < real_of_num(nf_e(K, P))",
			ByArith(host, prime, PositiveRamification.At(K, P)),
		)
		weighted := a.Have(
			"Multiplying each order by the same normalization preserves additivity",
			"nf_weight(K, P) * nf_log_abs(K, P, K.mul(x, y)) = "+
				"nf_weight(K, P) * nf_log_abs(K, P, x) + nf_weight(K, P) * nf_log_abs(K, P, y)",
			Simp(Fwd(NfLogAbsDef), Fwd(orderReal)),
			ByArith(positive),
		)
		a.Show(
			"The order and weighted logarithm are additive",
			By(order, weighted))
	})
}

func productFormulaFractionSection(
	ctx *Script,
	integralFormula, archLogAdd, finiteLogAdd *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{"nf_host(K)", "x ∈ K.carrier", "x ≠ &0"},
		Conclusion: "finite(nf_support(K, x)) ∧ «archLogSum»(x) / &nf_degree(K) + «finiteLogSum»(x) = &0",
		Abbrev: Abbrev{
			{Name: "finiteLog", Text: "λz:complex. λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, z)"},
			{Name: "finiteLogSum", Text: "λz:complex. sum(nf_support(K, z), «finiteLog»(z))"},
			{Name: "archLog", Text: "λz:complex. λu:(complex → complex). log(|u(z)|)"},
			{Name: "archLogSum", Text: "λz:complex. sum(nf_embeddings(K), «archLog»(z))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, inK, nonzero Fact) {
		y, b, clear := a.Obtain2As[Complex, Complex](
			"Clear the denominator of x: x·b = y for nonzero algebraic integers y and b",
			"∃y b:complex. "+
				"    y ∈ nf_integers(K).carrier ∧ b ∈ nf_integers(K).carrier ∧ y ≠ &0 ∧ b ≠ &0 ∧ K.mul(x, b) = y",
			By(host, inK, nonzero, HostComplexOperations.At(K), ClearDenominator.At(K, x)),
		)
		bothInField := a.Have(
			"Both numerator and denominator are in the field",
			"y ∈ K.carrier ∧ b ∈ K.carrier",
			BySets(host, clear, FieldRingProjections.At(K)),
		)
		numeratorFormula := a.Have(
			"Apply the integral formula to the numerator",
			"finite(nf_support(K, y)) ∧ «archLogSum»(y) / &nf_degree(K) + «finiteLogSum»(y) = &0",
			By(host, clear, At(integralFormula, K, y)),
		)
		denominatorFormula := a.Have(
			"Apply the integral formula to the denominator",
			"finite(nf_support(K, b)) ∧ «archLogSum»(b) / &nf_degree(K) + «finiteLogSum»(b) = &0",
			By(host, clear, At(integralFormula, K, b)),
		)
		S, union := a.LetAs[Set[Set[Complex]]]("S", "nf_support(K, y) ∪ nf_support(K, b)")
		finiteUnion := a.Have(
			"The primes occurring in either integer are finite",
			"finite(S)",
			By(Normalized, numeratorFormula, denominatorFormula, union, finite_set.FiniteUnion))
		orderAdd := a.Have(
			"At every finite prime the orders and weighted logarithms add",
			Statement{
				Binders: "∀P:set(complex).",
				Hypotheses: []string{
					"nf_prime(K, P)",
				},
				Conclusion: "nf_order(K, P, y) = nf_order(K, P, x) + nf_order(K, P, b) ∧ " +
					"«finiteLog»(y, P) = «finiteLog»(x, P) + «finiteLog»(b, P)",
			},
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				prime := a.Assume()
				a.Show(
					"Apply additivity to x and b",
					By(host, prime, inK, nonzero, clear, bothInField, At(finiteLogAdd, K, P, x, b)))
			}),
		)
		primesInUnion := a.Have(
			"Every ideal in S is a prime",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(K, P)",
			BySets(union, NfSupportDef.At(K, y), NfSupportDef.At(K, b)),
		)
		noNewOrders := a.Have(
			"If neither integer has nonzero order at a prime, x has zero order there",
			"∀P:set(complex). nf_prime(K, P) ∧ P ∉ S ⇒ nf_order(K, P, x) = 0",
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				point := a.Assume()
				ordersZero := a.Have(
					"Both orders on the integral elements vanish",
					"nf_order(K, P, y) = 0 ∧ nf_order(K, P, b) = 0",
					BySets(point, union, NfSupportDef.At(K, y), NfSupportDef.At(K, b)),
				)
				a.Show(
					"Subtract the denominator order from the numerator order",
					ByArith(point, ordersZero, orderAdd.At(P)))
			}),
		)
		supportInUnion := a.Have(
			"A nonzero order of x requires a nonzero order of its numerator or denominator",
			"nf_support(K, x) ⊆ S",
			BySets(noNewOrders, NfSupportDef.At(K, x)),
		)
		finiteSupport := a.Have(
			"The order support of x is finite",
			"finite(nf_support(K, x))",
			By(
				finiteUnion,
				supportInUnion,
				At(
					finite_set.FiniteSubset.Inst[Set[Complex]](), a.TermAs[Set[Set[Complex]]]("nf_support(K, x)"), S)),
		)
		allSums := a.Have(
			"Summing over S is unchanged by adding primes with order zero",
			"∀z:complex. nf_support(K, z) ⊆ S ⇒ «finiteLogSum»(z) = sum(S, «finiteLog»(z))",
			Derive(func(a *Argument) {
				z := a.FixAs[Complex]("z")
				contained := a.Assume()
				vanish := a.Have(
					"Outside the order support the weighted log is zero",
					"∀P:set(complex). P ∈ S ∧ P ∉ nf_support(K, z) ⇒ «finiteLog»(z, P) = &0",
					Derive(func(a *Argument) {
						P := a.FixAs[Set[Complex]]("P")
						point := a.Assume()
						zero := a.Have(
							"A prime outside the support has zero order",
							"nf_order(K, P, z) = 0",
							BySets(point, primesInUnion.At(P), NfSupportDef.At(K, z)))
						a.Show(
							"The logarithm is proportional to the order",
							Simp(Fwd(NfLogAbsDef), Fwd(zero), Fwd(real_int.OfNumBridge)),
							ByArith())
					}),
				)
				a.Show(
					"Adding zero summands does not change the sum",
					By(
						contained,
						vanish,
						At(real_sum.Superset.Inst[Set[Complex]](), a.TermAs[Set[Set[Complex]]]("nf_support(K, z)"), S,
							a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(z)"))))
			}),
		)
		includesBoth := a.Have(
			"The union contains both integer supports",
			"nf_support(K, y) ⊆ S ∧ nf_support(K, b) ⊆ S",
			BySets(union),
		)
		finitePointwise := a.Have(
			"The finite logarithms add at every prime of S",
			"∀P:set(complex). P ∈ S ⇒ «finiteLog»(y, P) = «finiteLog»(x, P) + «finiteLog»(b, P)",
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				member := a.Assume()
				a.Show(
					"Apply additivity at this prime",
					By(member, primesInUnion.At(P), orderAdd.At(P)))
			}),
		)
		finiteSumAdd := a.Have(
			"The finite logarithmic sums of x and b add to that of y",
			"«finiteLogSum»(y) = «finiteLogSum»(x) + «finiteLogSum»(b)",
			By(
				finiteUnion,
				supportInUnion,
				includesBoth,
				allSums.At(x),
				allSums.At(y),
				allSums.At(b),
				finitePointwise,
				At(real_sum.Add.Inst[Set[Complex]](), a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(x)"),
					a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(b)"), S),
				At(real_sum.Congruence.Inst[Set[Complex]](), S, a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(y)"),
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). «finiteLog»(x, P) + «finiteLog»(b, P)"))),
		)
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		archPointwise := a.Have(
			"The embedding logarithm of y is the sum of those of x and b",
			Statement{
				Binders: "∀u:(complex → complex).",
				Hypotheses: []string{
					"u ∈ nf_embeddings(K)",
				},
				Conclusion: "«archLog»(y, u) = «archLog»(x, u) + «archLog»(b, u)",
			},
			Derive(func(a *Argument) {
				u := a.FixAs[Fun[Complex, Complex]]("u")
				embedding := a.Assume()
				a.Show(
					"Apply the embedding logarithm law",
					By(host, embedding, inK, nonzero, clear, bothInField, At(archLogAdd, K, u, x, b)))
			}),
		)
		archSumAdd := a.Have(
			"The archimedean logarithmic sums of x and b add to that of y",
			"«archLogSum»(y) = «archLogSum»(x) + «archLogSum»(b)",
			By(
				host,
				EmbeddingCount.At(K),
				archPointwise,
				At(
					real_sum.Add.Inst[Fun[Complex, Complex]](),
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("«archLog»(x)"),
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("«archLog»(b)"),
					embeddings),
				At(
					real_sum.Congruence.Inst[Fun[Complex, Complex]](),
					embeddings,
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("«archLog»(y)"),
					a.TermAs[Fun[Fun[Complex, Complex], Real]](
						"λu:(complex → complex). «archLog»(x, u) + «archLog»(b, u)"))),
		)
		a.Show(
			"Subtract the denominator’s product formula from the numerator’s",
			ByArith(
				finiteSupport,
				archSumAdd,
				finiteSumAdd,
				numeratorFormula,
				denominatorFormula,
				host,
				DegreePositive.At(K)))
	})
}

func principalNormLogSection(
	ctx *Script,
	embeddingAbsPositive *GoalStackNode,
) *GoalStackNode {
	// The norm from the host field K to ℚ of an element is the product of its
	// images under the embeddings of K into ℂ: ℂ being algebraically closed, the
	// norm is the product over the embeddings fixing ℚ, which are all the
	// embeddings, finitely many.
	normOverEmbeddings := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
		},
		Conclusion: "field_norm(field_ring(K), rational_image(K), x) = Π_{u∈nf_embeddings(K)} u(x)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, xInK Fact) {
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		identity := a.TermAs[Fun[Complex, Complex]]("λz:complex. z")
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		overEmbeddings := a.Have(
			"ℂ is algebraically closed, so the norm is the fold of the images "+
				"under the embeddings fixing ℚ, which are the embeddings of K",
			"field_norm(field_ring(K), rational_image(K), x) = "+
				"module_sum(complex_mul, &1, nf_embeddings(K), λu:(complex → complex). u(x))",
			By(
				Normalized,
				host,
				xInK,
				NfHostDef.At(K),
				HostRationalExtension.At(K),
				RationalImageInclusion.At(K),
				lefschetz.ComplexModel,
				separable_trace_norm.TraceNormEmbeddings.At(K, C, Q, identity, x),
				complex_field.ComplexFieldOpsDef,
				NormalizedEmbeddings.At(K)))
		a.Show(
			"there are finitely many embeddings, so the fold of the images is their product",
			By(
				host,
				overEmbeddings,
				EmbeddingCount.At(K),
				complex_field.ComplexProductModuleSum.At(
					a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)"),
					embeddings)))
	})

	// The logarithm of the norm of the principal ideal x𝒪 of a nonzero algebraic
	// integer x is the sum of log |u(x)| over the embeddings: the index of x𝒪 is
	// the absolute value of the rational norm of x, the product of the images of
	// x, and these are nonzero, so the logarithm turns the product into a sum.
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ &0",
		},
		Conclusion: "log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»)))) = " +
			"Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "O", Text: "nf_integers(K).carrier"},
			{Name: "absoluteNorm", Text: "field_norm(field_ring(K), rational_image(K), x)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, inIntegers, nonzero Fact) {
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		image := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)")
		absImage := a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |u(x)|")
		realMul := a.TermAs[Op[Real]]("real_mul")
		one := a.TermAs[Real]("&1")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.Have(
			"The designated carrier is the ring of algebraic integers",
			"«O» = ring_of_integers(field_ring(K))",
			By(IntegerRingProjections.At(K)),
		)
		integral := a.Have(
			"The generator is integral",
			"x ∈ ring_of_integers(field_ring(K))",
			By(integers, inIntegers),
		)
		index := a.Have(
			"the norm of x𝒪 is the absolute value of the rational norm of x",
			"real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»))) = "+
				"|rational_value(K, «absoluteNorm»)|",
			By(
				host,
				numberField,
				integral,
				nonzero,
				HostComplexOperations.At(K),
				integers,
				ideal_norm.PrincipalIdealIndexAbsNorm.Read(fieldK).At(x)))
		z, integer := a.ObtainAs[Int](
			"the norm of an algebraic integer is an integer",
			"∃z:int. «absoluteNorm» = integer_map(field_ring(K), z)",
			BySets(
				numberField,
				integral,
				characteristic_zero.IntegerImageDef,
				ring_of_integers.IntegralNormInInt.Read(fieldK).At(x)))
		characteristic := a.Have(
			"K has characteristic zero",
			"characteristic_zero(field_ring(K))",
			By(numberField, number_field.NumberFieldScalars.Read(fieldK)))
		zReal := a.TermAs[Real]("real_of_int(z)")
		rationalZ := a.Have(
			"The integer z is rational",
			"rational(real_of_int(z))",
			By(real_int.RepresentativeIsInteger.At(z), rational.IntegerRational.At(zReal)),
		)
		rationalMap := a.Have(
			"The rational embedding sends z to the same integer of K",
			"rational_map(K, real_of_int(z)) = integer_map(field_ring(K), z)",
			By(characteristic, rational_image.RationalEmbedding.Read(fieldK)),
		)
		pulledBack := a.Have(
			"The rational value of the norm is z",
			"rational_value(K, «absoluteNorm») = real_of_int(z)",
			By(characteristic, integer, rationalMap, rationalZ, rational_image.RationalEmbedding.Read(fieldK)),
		)
		embeddedNorm := a.Have(
			"In the host field the norm is the complex number z",
			"«absoluteNorm» = complex_of_real(real_of_int(z))",
			By(Normalized, host, integer, HostIntegerMap.At(K, z)),
		)
		rationalValue := a.Have(
			"The rational and complex readings of the norm have the same absolute value",
			"|rational_value(K, «absoluteNorm»)| = |«absoluteNorm»|",
			By(pulledBack, embeddedNorm, complex_abs.AbsOfReal.At(zReal)),
		)

		inField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(integral, integral_closure.RingOfIntegersDef))
		finite := a.Have(
			"K has finitely many embeddings",
			"finite(nf_embeddings(K))",
			By(host, EmbeddingCount.At(K)))
		positive := a.Have(
			"x is nonzero at every embedding",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ &0 < |u(x)|",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				embedding := b.Assume()
				b.Show(
					"an embedding does not vanish at a nonzero element of K",
					By(host, embedding, inField, nonzero, At(embeddingAbsPositive, K, u, x)))
			}))

		absProduct := a.Have(
			"the absolute value of the product of the images is the product of their absolute values",
			"|Π_{u∈nf_embeddings(K)} u(x)| = Π_{u∈nf_embeddings(K)} |u(x)|",
			Derive(func(b *Argument) {
				absOne := b.Have(
					"|1| = 1",
					"|complex_of_real(&1)| = &1",
					ByArith(complex_abs.AbsOfNonnegReal.At(one)))
				multiplicative := b.Have(
					"the absolute value is multiplicative",
					"∀u v:complex. u ∈ 𝕌 ∧ v ∈ 𝕌 ⇒ |u * v| = |u| * |v|",
					By(complex_abs.AbsMul))
				values := b.Have(
					"the images are complex numbers",
					"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ u(x) ∈ 𝕌",
					BySets())
				folds := b.Have(
					"so the absolute value of the fold of the images is the fold of their absolute values",
					"|module_sum(complex_mul, &1, nf_embeddings(K), λu:(complex → complex). u(x))| = "+
						"module_sum(real_mul, &1, nf_embeddings(K), λu:(complex → complex). |u(x)|)",
					By(
						absOne,
						multiplicative,
						values,
						finite,
						finite_sum.ModuleSumMonoidHomomorphism.Read(
							comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)).At(
							realMul,
							one,
							a.TermAs[Fun[Complex, Real]]("λz:complex. |z|"),
							embeddings,
							image),
						complex_field.ComplexRingDef))
				b.Show(
					"both folds are the products",
					By(
						folds,
						finite,
						complex_field.ComplexProductModuleSum.At(image, embeddings),
						real_ring.MulMonoid,
						real_product.RealProductDef,
						finite_sum.ModuleSumIteratedOp.At(realMul, one, embeddings, absImage)))
			}))
		logs := a.Have(
			"the logarithm of the product is the sum of the logarithms",
			"&0 < Π_{u∈nf_embeddings(K)} |u(x)| ∧ "+
				"log(Π_{u∈nf_embeddings(K)} |u(x)|) = Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
			By(finite, positive, real_exp_log.LogProduct.At(embeddings, absImage)))
		a.Show(
			"log N(x𝒪) = log |N(x)| = log Π_u |u(x)|",
			By(index, rationalValue, At(normOverEmbeddings, K, x), inField, host, absProduct, logs))
	})
}

func integralFiniteSumSection(ctx *Script) *GoalStackNode {
	castFactorLog := ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀m:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)", "nf_prime(K, P)", "nf_order(K, P, x) = int_of_num(m)",
		},
		Conclusion: "&0 < real_of_num(number_ideal_norm(field_ring(K), P) ^ m) ∧ " +
			"nf_weight(K, P) * nf_log_abs(K, P, x) = " +
			"(-&1 / &nf_degree(K)) * log(real_of_num(number_ideal_norm(field_ring(K), P) ^ m))",
		Abbrev: Abbrev{{Name: "primeNorm", Text: "number_ideal_norm(field_ring(K), P)"}},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		m *Expr[Nat],
		x *Expr[Complex],
		host, prime, exponent Fact,
	) {
		place := a.Have(
			"The norm of a prime ideal is a power of the prime below it",
			"nat_prime(nf_below(K, P)) ∧ 0 < nf_e(K, P) ∧ «primeNorm» = nf_below(K, P) ^ nf_f(K, P)",
			By(host, prime, FinitePlaceData.At(K, P)),
		)
		p := a.TermAs[Nat]("nf_below(K, P)")
		f := a.TermAs[Nat]("nf_f(K, P)")
		norm := a.TermAs[Nat]("«primeNorm»")
		positivePrime := a.Have(
			"The rational prime below P is positive",
			"&0 < real_of_num(nf_below(K, P))",
			ByArith(place, nat_prime.PrimeAtLeastTwo.At(p)),
		)
		positiveNorm := a.Have(
			"The norm is positive",
			"&0 < real_of_num(«primeNorm»)",
			By(
				positivePrime,
				place,
				real_pow.OfNumPow.At(p, f),
				real_pow.PowPos.At(a.TermAs[Real]("&nf_below(K, P)"), f)),
		)
		positivePower := a.Have(
			"Each factor of the principal norm is positive",
			"&0 < real_of_num(«primeNorm» ^ m)",
			By(
				Normalized,
				positiveNorm,
				real_pow.OfNumPow.At(norm, m),
				real_pow.PowPos.At(a.TermAs[Real]("real_of_num(«primeNorm»)"), m)),
		)
		logs := a.Have(
			"Taking logarithms multiplies by the residue degree and the principal order",
			"log(real_of_num(«primeNorm» ^ m)) = &m * (&nf_f(K, P) * log(&nf_below(K, P)))",
			By(
				place,
				positivePrime,
				positiveNorm,
				real_pow.OfNumPow.At(p, f),
				real_pow.OfNumPow.At(norm, m),
				real_exp_log.LogPow.At(a.TermAs[Real]("&nf_below(K, P)"), f),
				real_exp_log.LogPow.At(a.TermAs[Real]("real_of_num(«primeNorm»)"), m)),
		)
		order := a.Have(
			"The order is the exponent of P in the principal ideal",
			"real_of_int(nf_order(K, P, x)) = &m",
			By(Normalized, exponent, real_int.OfNumBridge.At(m)),
		)
		denominators := a.Have(
			"The degree and ramification index are positive",
			"&0 < real_of_num(nf_degree(K)) ∧ &0 < real_of_num(nf_e(K, P))",
			ByArith(host, place, DegreePositive.At(K)),
		)
		weightedLog := a.Have(
			"The ramification index cancels in the weighted logarithm",
			"nf_weight(K, P) * nf_log_abs(K, P, x) = "+
				"(-&1 / &nf_degree(K)) * (&m * (&nf_f(K, P) * log(&nf_below(K, P))))",
			Simp(Fwd(NfWeightDef), Fwd(NfLogAbsDef), Fwd(order)),
			ByArith(denominators),
		)
		a.Show(
			"Read the weighted logarithm as a scaled logarithm of the ideal norm",
			By(positivePower, weightedLog, logs))
	})

	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{"nf_host(K)", "x ∈ nf_integers(K).carrier", "x ≠ &0"},
		Conclusion: "finite(nf_support(K, x)) ∧ " +
			"sum(nf_support(K, x), «finiteLog»(x)) = " +
			"(-&1 / &nf_degree(K)) * log(real_of_num(«principalIndex»))",
		Abbrev: Abbrev{
			{Name: "finiteLog", Text: "λz:complex. λP:set(complex). nf_weight(K, P) * nf_log_abs(K, P, z)"},
			{Name: "principalIndex", Text: "number_ideal_norm(field_ring(K), " +
				"    image(K.mul(x), nf_integers(K).carrier))"},
			{Name: "idealFactorNorm", Text: "λP:set(complex). number_ideal_norm(field_ring(K), P) ^ v(P)"},
			{Name: "factorLog", Text: "λP:set(complex). log(real_of_num(«idealFactorNorm»(P)))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
		v, factors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"Factor the principal ideal into a finite product of prime powers",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(K, P)) ∧ "+
				"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    (∀P:set(complex). nf_order(K, P, x) = v(P))",
			By(host, integral, nonzero, HostComplexOperations.At(K), IntegralPrincipalFactorization.At(K, x)),
		)
		parts := a.Conjuncts(
			factors,
			"The factorization has finite support",
			"Active factors are prime",
			"The factors multiply to the principal ideal",
			"The exponents are the orders")
		finiteFactors, primeFactors, idealProduct, exponents := parts[0], parts[1], parts[2], parts[3]
		carrier := a.TermAs[Set[Set[Complex]]]("fun_support(0, v)")
		support := a.TermAs[Set[Set[Complex]]]("nf_support(K, x)")
		sameIndices := a.Have(
			"An ideal indexes a nontrivial prime power exactly when its order is nonzero",
			"∀P:set(complex). P ∈ fun_support(0, v) ⇔ P ∈ nf_support(K, x)",
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				a.Show(
					"Identify support membership with a nonzero exponent",
					BySets(
						primeFactors.At(P),
						exponents.At(P),
						int_embed.OfNumEq.At(a.TermAs[Nat]("v(P)"), a.TermAs[Nat]("0")),
						NfSupportDef.At(K, x)))
			}),
		)
		indexSupport := a.Have(
			"The prime powers are indexed by the primes where x has nonzero order",
			"fun_support(0, v) = nf_support(K, x)",
			BySets(sameIndices),
		)
		finite := a.Have(
			"The order support is finite",
			"finite(nf_support(K, x))",
			By(Normalized, indexSupport, finiteFactors),
		)
		nonzeroIdeals := a.Have(
			"The factors are nonzero integral ideals",
			"∀P:set(complex). v(P) ≠ 0 ⇒ ring_ideal(nf_integers(K), P) ∧ P ≠ {nf_integers(K).zero}",
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				active := a.Assume()
				a.Show(
					"Apply the ideal properties of a nonzero prime",
					By(host, primeFactors.At(P), active, IntegerRingProjections.At(K), NonzeroPrimeIdeal.At(K, P)))
			}),
		)
		factorNorm := a.TermAs[Fun[Set[Complex], Nat]]("«idealFactorNorm»")
		normFold := a.Have(
			"The ideal norm multiplies over the prime power factors",
			"«principalIndex» = module_sum(λm n:num. m * n, 1, fun_support(0, v), «idealFactorNorm»)",
			By(host, finiteFactors, idealProduct, nonzeroIdeals, IdealFactorizationNorm.At(K, v)),
		)
		naturalProduct := a.Have(
			"The finite multiplicative fold is the natural-number product",
			"«principalIndex» = Π_{P∈fun_support(0, v)} «idealFactorNorm»(P)",
			By(
				normFold,
				finiteFactors,
				nat_product.NatProductDef,
				finite_sum.ModuleSumIteratedOp.Read(nat_product.CommMonoidNatMul).At(carrier, factorNorm)),
		)
		factorEquality := a.Have(
			"Each norm factor is positive and gives the corresponding weighted logarithm",
			Statement{
				Binders: "∀P:set(complex).",
				Hypotheses: []string{
					"P ∈ nf_support(K, x)",
				},
				Conclusion: "&0 < real_of_num(«idealFactorNorm»(P)) ∧ " +
					"«finiteLog»(x, P) = -&1 / &nf_degree(K) * «factorLog»(P)",
			},
			Derive(func(a *Argument) {
				P := a.FixAs[Set[Complex]]("P")
				member := a.Assume()
				prime := a.Have(
					"Only prime ideals occur in the order support",
					"nf_prime(K, P)",
					BySets(member, NfSupportDef.At(K, x)))
				a.Show(
					"Read the logarithm of this prime power",
					By(host, prime, exponents.At(P), At(castFactorLog, K, P, a.TermAs[Nat]("v(P)"), x)))
			}),
		)
		castProduct := a.Have(
			"Cast the finite norm product to the reals",
			"real_of_num(«principalIndex») = Π_{P∈nf_support(K, x)} real_of_num(«idealFactorNorm»(P))",
			By(
				finiteFactors,
				naturalProduct,
				indexSupport,
				At(real_product.RealOfNatProduct.Inst[Set[Complex]](), carrier, factorNorm)),
		)
		positiveFactors := a.Have(
			"Every factor in the norm product is positive",
			"∀P:set(complex). P ∈ nf_support(K, x) ⇒ &0 < real_of_num(«idealFactorNorm»(P))",
			By(factorEquality),
		)
		logProduct := a.Have(
			"The log of the norm is the sum of the logs of its factors",
			"log(real_of_num(«principalIndex»)) = sum(nf_support(K, x), «factorLog»)",
			By(
				finite,
				castProduct,
				positiveFactors,
				At(
					real_exp_log.LogProduct.Inst[Set[Complex]](),
					support,
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). real_of_num(«idealFactorNorm»(P))"))),
		)
		scaledFactors := a.Have(
			"The scaled factor logarithms agree with the weighted logarithms",
			"sum(nf_support(K, x), «finiteLog»(x)) = "+
				"sum(nf_support(K, x), λP:set(complex). (-&1 / &nf_degree(K)) * «factorLog»(P))",
			By(
				factorEquality,
				At(real_sum.Congruence.Inst[Set[Complex]](), support,
					a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(x)"),
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). (-&1 / &nf_degree(K)) * «factorLog»(P)"))),
		)
		a.Show(
			"Pull the common normalization factor outside the finite sum",
			By(
				finite,
				logProduct,
				scaledFactors,
				At(real_sum.ScalarLeft.Inst[Set[Complex]](),
					a.TermAs[Real]("-&1 / &nf_degree(K)"), a.TermAs[Fun[Set[Complex], Real]]("«factorLog»"), support)))
	})
}
