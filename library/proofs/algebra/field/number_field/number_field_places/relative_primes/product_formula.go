package relative_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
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
			"(Σ_{u∈nf_embeddings(K)} log(|u(x)|)) / &nf_degree(K) + " +
			"(Σ_{P∈nf_support(K, x)} nf_weight(K, P) * nf_log_abs(K, P, x)) = " +
			"&0 ∧ " +
			"(∀E:field_ops(complex). ∀P:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ⇒ " +
			"    Σ_{W∈nf_fibre(K, E, P)} nf_weight(E, W) = nf_weight(K, P)) ∧ " +
			"(∀E:field_ops(complex). ∀P W:set(complex). " +
			"    nf_extension(K, E) ∧ nf_prime(K, P) ∧ W ∈ nf_fibre(K, E, P) ⇒ " +
			"    nf_log_abs(E, W, x) = nf_log_abs(K, P, x))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			degreeTower := absoluteDegreeTowerSection(ctx)
			weights := relativeWeightsSection(ctx, degreeTower)
			logRestriction := relativeLogAbsSection(ctx)
			finite := integralFiniteSumSection(ctx)
			integral := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(complex). ∀x:complex.",
				Hypotheses: []string{"nf_host(K)", "x ∈ nf_integers(K).carrier", "x ≠ &0"},
				Conclusion: "finite(nf_support(K, x)) ∧ " +
					"(Σ_{u∈nf_embeddings(K)} log(|u(x)|)) / &nf_degree(K) + " +
					"(Σ_{P∈nf_support(K, x)} nf_weight(K, P) * nf_log_abs(K, P, x)) = " +
					"&0",
			}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
				archimedean := a.Have(
					"The embedding logarithms sum to the logarithm of the principal ideal norm",
					"log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier)))) = "+
						"Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
					By(host, integral, nonzero, number_field_places.PrincipalNormLogOverEmbeddings.At(K, x)),
				)
				nonarchimedean := a.Have(
					"The weighted finite logarithms contribute the negative normalized norm logarithm",
					"finite(nf_support(K, x)) ∧ "+
						"(Σ_{P∈nf_support(K, x)} nf_weight(K, P) * nf_log_abs(K, P, x)) = "+
						"(-&1 / &nf_degree(K)) * "+
						"log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), nf_integers(K).carrier))))",
					By(host, integral, nonzero, At(finite, K, x)),
				)
				a.Show(
					"The archimedean and finite terms cancel, the absolute degree being positive",
					ByArith(archimedean, nonarchimedean, host, number_field_places.DegreePositive.At(K)))
			})
			finiteAdd := finiteLogAddSection(ctx)
			product := productFormulaFractionSection(ctx, integral, finiteAdd)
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
		inclusion := GroupPremises(extension, ExtensionSubfield.At(F, E))
		rationals := a.Have(
			"the rationals of E are those of F, so they lie in F",
			"rational_image(E) ⊆ F.carrier",
			By(
				Normalized,
				inclusion,
				number_field_places.NfHostDef.At(F),
				number_field.NumberFieldFiniteOverRationals.At(F),
				ExtensionRationals.At(F, E),
				field.SubfieldSubset.At(F, a.TermAs[Set[Complex]]("rational_image(F)"))))
		a.Show(
			"E is finite over its rationals, so over F, and F over the rationals",
			By(
				inclusion,
				rationals,
				number_field_places.NfHostDef.At(E),
				number_field.NumberFieldFiniteOverRationals.At(E),
				field.CarrierSubfield.At(E),
				field_extension.TowerFinite.At(E,
					a.TermAs[Set[Complex]]("rational_image(E)"),
					a.TermAs[Set[Complex]]("F.carrier"),
					a.TermAs[Set[Complex]]("E.carrier"))))
	}),
})}

func absoluteDegreeTowerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K E:field_ops(complex).",
		Hypotheses: []string{"nf_extension(K, E)"},
		Conclusion: "nf_degree(E) = nf_degree(K) * extension_degree(E, K.carrier, E.carrier)",
	}, func(a *Argument, K, E *Expr[FieldOps[Complex]], extension Fact) {
		inclusion := GroupPremises(extension, ExtensionSubfield.At(K, E))
		Q := a.TermAs[Set[Complex]]("rational_image(E)")
		C := a.TermAs[Set[Complex]]("K.carrier")
		D := a.TermAs[Set[Complex]]("E.carrier")
		rationals := a.Have(
			"The base and upper fields have the same rational subfield",
			"rational_image(K) = rational_image(E) ∧ rational_image(E) ⊆ K.carrier",
			By(
				Normalized,
				inclusion,
				number_field_places.NfHostDef.At(K),
				number_field.NumberFieldFiniteOverRationals.At(K),
				ExtensionRationals.At(K, E),
				field.SubfieldSubset.At(K, a.TermAs[Set[Complex]]("rational_image(K)"))),
		)
		tower := a.Have(
			"The degree over the rationals factors through K",
			"extension_degree(E, rational_image(E), E.carrier) = "+
				"extension_degree(E, rational_image(E), K.carrier) * extension_degree(E, K.carrier, E.carrier)",
			By(
				inclusion,
				rationals,
				number_field_places.NfHostDef.At(E),
				number_field.NumberFieldFiniteOverRationals.At(E),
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
			By(Normalized, inclusion, rationals, restrictedDegree, number_field_places.NfDegreeDef.At(K)),
		)
		a.Show(
			"The absolute degrees satisfy the tower law",
			By(Normalized, tower, baseDegree, number_field_places.NfDegreeDef.At(E)))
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
			ByArith(
				extension,
				number_field_places.NfExtensionDef.At(K, E),
				number_field_places.DegreePositive.At(K),
				number_field_places.DegreePositive.At(E)),
		)
		castDegrees := a.Have(
			"The degree tower identity also holds over the reals",
			"real_of_num(nf_degree(E)) = "+
				"&nf_degree(K) * real_of_num(extension_degree(E, K.carrier, E.carrier))",
			ByArith(extension, At(degreeTower, K, E)),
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
				real_sum.RealOfNatSum.At(fibre, placeDegree)),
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
					Simp(Fwd(number_field_places.NfWeightDef), Fwd(ramification), Fwd(residue)),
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
				real_sum.Congruence.At(
					fibre,
					a.TermAs[Fun[Set[Complex], Real]]("nf_weight(E)"),
					a.TermAs[Fun[Set[Complex], Real]](
						"λW:set(complex). «baseOverUpper» * real_of_num(«placeDegree»(W))")),
				real_sum.ScalarLeft.At(coefficient, placeDegreeReal, fibre)),
		)
		cancel := a.Have(
			"Cancel the relative degree against its factor in the absolute degree",
			"«baseOverUpper» * real_of_num(extension_degree(E, K.carrier, E.carrier)) = nf_weight(K, P)",
			Simp(
				Fwd(number_field_places.NfWeightDef),
				Fwd(castDegrees),
				Fwd(real_field.RealDivDef),
				Fwd(field.InvMul.Read(real_field.Field))),
			ByArith(positive, castDegrees),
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
			BySets(inFibre, number_field_places.NfFibreDef.At(K, E, P)),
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
				number_field_places.NfExtensionDef.At(K, E),
				number_field_places.FinitePlaceData.At(K, P),
				number_field_places.FinitePlaceData.At(E, W)),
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
		a.Show(
			"The scaling factors cancel in the normalized logarithm",
			Simp(
				Fwd(number_field_places.NfLogAbsDef),
				Fwd(primeBelow),
				Fwd(ramification),
				Fwd(order),
				Fwd(real_field.RealDivDef),
				Fwd(field.InvMul.Read(real_field.Field))),
			ByArith(positive, ramification))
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
			By(
				host,
				xInK,
				yInK,
				xNonzero,
				yNonzero,
				number_field_places.HostOperations.At(K),
				number_field_places.OrderProduct.At(K, P, x, y)),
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
			ByArith(host, prime, number_field_places.PositiveRamification.At(K, P)),
		)
		weighted := a.Have(
			"Multiplying each order by the same normalization preserves additivity",
			"nf_weight(K, P) * nf_log_abs(K, P, K.mul(x, y)) = "+
				"nf_weight(K, P) * nf_log_abs(K, P, x) + nf_weight(K, P) * nf_log_abs(K, P, y)",
			Simp(Fwd(number_field_places.NfLogAbsDef), Fwd(orderReal)),
			ByArith(positive),
		)
		a.Show(
			"The order and weighted logarithm are additive",
			By(order, weighted))
	})
}

func productFormulaFractionSection(
	ctx *Script,
	integralFormula, finiteLogAdd *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{"nf_host(K)", "x ∈ K.carrier", "x ≠ &0"},
		Conclusion: "finite(nf_support(K, x)) ∧ «archLogSum»(x) / &nf_degree(K) + «finiteLogSum»(x) = &0",
		Abbrev: Abbrev{
			{Name: "finiteLogSum", Text: "λz:complex. sum(nf_support(K, z), «finiteLog»(z))"},
			{Name: "archLog", Text: "λz:complex. λu:(complex → complex). log(|u(z)|)"},
			{Name: "archLogSum", Text: "λz:complex. sum(nf_embeddings(K), «archLog»(z))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, inK, nonzero Fact) {
		y, b, clear := a.Obtain2As[Complex, Complex](
			"Clear the denominator of x: x·b = y for nonzero algebraic integers y and b",
			"∃y b:complex. "+
				"    y ∈ nf_integers(K).carrier ∧ b ∈ nf_integers(K).carrier ∧ y ≠ &0 ∧ b ≠ &0 ∧ K.mul(x, b) = y",
			By(
				host,
				inK,
				nonzero,
				number_field_places.HostOperations.At(K),
				number_field_places.ClearDenominator.At(K, x)),
		)
		bothInField := a.Have(
			"Both numerator and denominator are in the field",
			"y ∈ K.carrier ∧ b ∈ K.carrier",
			BySets(host, clear, number_field_places.HostRingOperations.At(K)),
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
			BySets(union, number_field_places.NfSupportDef.At(K, y), number_field_places.NfSupportDef.At(K, b)),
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
					BySets(
						point,
						union,
						number_field_places.NfSupportDef.At(K, y),
						number_field_places.NfSupportDef.At(K, b)),
				)
				a.Show(
					"Subtract the denominator order from the numerator order",
					ByArith(point, ordersZero, orderAdd.At(P)))
			}),
		)
		supportInUnion := a.Have(
			"A nonzero order of x requires a nonzero order of its numerator or denominator",
			"nf_support(K, x) ⊆ S",
			BySets(noNewOrders, number_field_places.NfSupportDef.At(K, x)),
		)
		finiteSupport := a.Have(
			"The order support of x is finite",
			"finite(nf_support(K, x))",
			By(
				finiteUnion,
				supportInUnion,
				finite_set.FiniteSubset.At(a.TermAs[Set[Set[Complex]]]("nf_support(K, x)"), S)),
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
							BySets(point, primesInUnion.At(P), number_field_places.NfSupportDef.At(K, z)))
						a.Show(
							"The logarithm is proportional to the order",
							Simp(Fwd(number_field_places.NfLogAbsDef), Fwd(zero), Fwd(real_int.OfNumBridge)),
							ByArith())
					}),
				)
				a.Show(
					"Adding zero summands does not change the sum",
					By(
						contained,
						vanish,
						real_sum.Superset.At(a.TermAs[Set[Set[Complex]]]("nf_support(K, z)"), S,
							a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(z)"))))
			}),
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
			BySets(
				finiteUnion,
				supportInUnion,
				union,
				allSums.At(x),
				allSums.At(y),
				allSums.At(b),
				finitePointwise,
				real_sum.Add.At(a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(x)"),
					a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(b)"), S),
				real_sum.Congruence.At(S, a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(y)"),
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
					By(
						host,
						embedding,
						inK,
						nonzero,
						clear,
						bothInField,
						number_field_places.HostOperations.At(K),
						number_field_places.EmbeddingLogMul.At(K, u, x, b)))
			}),
		)
		archSumAdd := a.Have(
			"The archimedean logarithmic sums of x and b add to that of y",
			"«archLogSum»(y) = «archLogSum»(x) + «archLogSum»(b)",
			By(
				host,
				number_field_places.EmbeddingCount.At(K),
				archPointwise,
				real_sum.Add.At(
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("«archLog»(x)"),
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("«archLog»(b)"),
					embeddings),
				real_sum.Congruence.At(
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
				number_field_places.DegreePositive.At(K)))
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
			By(host, prime, number_field_places.FinitePlaceData.At(K, P)),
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
			ByArith(host, place, number_field_places.DegreePositive.At(K)),
		)
		weightedLog := a.Have(
			"The ramification index cancels in the weighted logarithm",
			"nf_weight(K, P) * nf_log_abs(K, P, x) = "+
				"(-&1 / &nf_degree(K)) * (&m * (&nf_f(K, P) * log(&nf_below(K, P))))",
			Simp(Fwd(number_field_places.NfWeightDef), Fwd(number_field_places.NfLogAbsDef), Fwd(order)),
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
			By(
				host,
				integral,
				nonzero,
				number_field_places.HostOperations.At(K),
				number_field_places.IntegralPrincipalFactorization.At(K, x)),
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
						number_field_places.NfSupportDef.At(K, x)))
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
					By(
						host,
						primeFactors.At(P),
						active,
						number_field_places.IntegerRingProjections.At(K),
						number_field_places.NonzeroPrimeIdeal.At(K, P)))
			}),
		)
		factorNorm := a.TermAs[Fun[Set[Complex], Nat]]("«idealFactorNorm»")
		normFold := a.Have(
			"The ideal norm multiplies over the prime power factors",
			"«principalIndex» = module_sum(λm n:num. m * n, 1, fun_support(0, v), «idealFactorNorm»)",
			By(
				host,
				finiteFactors,
				idealProduct,
				nonzeroIdeals,
				number_field_places.IdealFactorizationNorm.At(K, v)),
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
				a.Show(
					"Only prime ideals occur in the order support, so read the logarithm of this prime power",
					BySets(
						host,
						member,
						number_field_places.NfSupportDef.At(K, x),
						exponents.At(P),
						At(castFactorLog, K, P, a.TermAs[Nat]("v(P)"), x)))
			}),
		)
		castProduct := a.Have(
			"Cast the finite norm product to the reals",
			"real_of_num(«principalIndex») = Π_{P∈nf_support(K, x)} real_of_num(«idealFactorNorm»(P))",
			By(
				finiteFactors,
				naturalProduct,
				indexSupport,
				real_product.RealOfNatProduct.At(carrier, factorNorm)),
		)
		logProduct := a.Have(
			"The log of the norm is the sum of the logs of its factors",
			"log(real_of_num(«principalIndex»)) = sum(nf_support(K, x), «factorLog»)",
			By(
				finite,
				castProduct,
				factorEquality,
				real_exp_log.LogProduct.At(
					support,
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). real_of_num(«idealFactorNorm»(P))"))),
		)
		a.Show(
			"The weighted logarithms are the scaled factor logarithms: "+
				"pull the common normalization factor outside the finite sum",
			By(
				finite,
				logProduct,
				factorEquality,
				real_sum.Congruence.At(support,
					a.TermAs[Fun[Set[Complex], Real]]("«finiteLog»(x)"),
					a.TermAs[Fun[Set[Complex], Real]]("λP:set(complex). (-&1 / &nf_degree(K)) * «factorLog»(P)")),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("-&1 / &nf_degree(K)"), a.TermAs[Fun[Set[Complex], Real]]("«factorLog»"), support)))
	})
}
