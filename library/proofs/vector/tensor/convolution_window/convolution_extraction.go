package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_convolution"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// ExtractionRow fixes the power correction of the rows of k
// inputs on each of two blocks: at the degree from which the integer
// expansion of a monomial in the convolution coefficients is available,
// every row has an integral table over its words, uniformly in the lifts
// and the query parameters. The residual exponents of a row determine
// the integer table; its coefficients are multiplied by the binomial
// product and by the inverse power correcting the degree.
var ExtractionRow = extractionRowThm{family.Add(registry.ProofEntry{
	Name: "ExtractionRow",
	Key:  "prop_206ad08a90a7de75",
	Reading: "power_correction(k, B) is the integral row read at the field of rational functions " +
		"over the complex numbers: for every integral valued scale γ and every pair of exponents p ≥ " +
		"q supported on the 2k inputs there is a table M on conv_words(k, B, p, q), integral at " +
		"every word, through which γ to the gain conv_gain(k, B, p) times the column of the query " +
		"entries at (p, q) is the sum over the words of M times the output and residual monomials " +
		"times the column of the zero-lift seeds at (q, q), whatever the lifts c and the multipliers " +
		"u and η. The B is the degree of ConvolutionEvaluationTable and depends on k alone.",
	Build: family.Sections(Statement{
		Binders:    "∀k:num.",
		Conclusion: "∃B:num. power_correction(k, B)",
		Abbrev: Abbrev{
			{Name: "left", Text: "λv:(num → num). Σ_{i<k} v(i)"},
			{Name: "right", Text: "λv:(num → num). Σ_{i<k} v(k + i)"},
			{Name: "difference", Text: "λf g:(num → num). λi:num. f(i) - g(i)"},
			{Name: "gain", Text: "λt:num. λv:(num → num). nat_min(«left»(v), «right»(v)) - t"},
			{Name: "G", Text: "λr s d:num. set_cross(weak_compositions(2 * k - 1, d), «bigrade»(r, s))"},
			{Name: "sites", Text: "λt:num. λv:(num → num). " +
				"    «G»(«left»(v) - «gain»(t, v), «right»(v) - «gain»(t, v), «gain»(t, v))"},
			{Name: "column", Text: "λF:field_ops(rational_function(complex)). " +
				"λf:(num → rational_function(complex)). " +
				"    module_sum(F.mul, F.one, «convVars», f)"},
			{Name: "convolve", Text: "λF:field_ops(rational_function(complex)). " +
				"λv:(num → rational_function(complex)). " +
				"λj:num. " +
				"    module_sum(F.add, F.zero, «convDiag»(j), λi:num. F.mul(v(i), v(k + (j - i))))"},
			{Name: "evaluation", Text: "λF:field_ops(rational_function(complex)). " +
				"λv w:(num → rational_function(complex)). " +
				"λz:prod(num → num, num → num). " +
				"    F.mul(monomial_eval(field_ring(F), w, fst(z)), monomial_eval(field_ring(F), v, snd(z)))"},
			{Name: "lifts", Text: "λF:field_ops(rational_function(complex)). " +
				"λx:rational_function(complex). " +
				"λf:(num → rational_function(complex)). " +
				"λi:num. " +
				"    F.mul(x, f(i))"},
			{Name: "gap", Text: "«difference»(p, q)"},
			{Name: "a", Text: "«left»(«gap») - «gain»(B, «gap»)"},
			{Name: "b", Text: "«right»(«gap») - «gain»(B, «gap»)"},
			{Name: "T", Text: "«sites»(B, «gap»)"},
			{Name: "prod", Text: "«column»(K)"},
			{Name: "pow", Text: "λz:rational_function(complex). λn:num. monoid_pow(K.mul, K.one, z, n)"},
			{Name: "entry", Text: "λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))"},
			{Name: "seed", Text: "λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))"},
			{Name: "scaled", Text: "«lifts»(K, u, c)"},
			{Name: "I", Text: "{x:rational_function(complex) | x ∈ K.carrier ∧ (x = K.zero ∨ ν(x) ≤ &0)}"},
			{Name: "Q", Text: "Σ_{i<2 * k} q(i)"},
			{Name: "adjust", Text: "«pow»(K.inv(γ), «gain»(B, «gap») + «Q» - «gain»(B, p))"},
			{Name: "choose", Text: "λi:num. integer_map(field_ring(K), int_of_num(binomial(p(i), q(i))))"},
			{Name: "weight", Text: "K.mul(«adjust», «prod»(«choose»))"},
			{Name: "coeff", Text: "λz:prod(num → num, num → num). integer_map(field_ring(K), Λ(z))"},
			{Name: "row", Text: "λz:prod(num → num, num → num). K.mul(«weight», «coeff»(z))"},
			{Name: "residual", Text: "monomial_eval(field_ring(K), «scaled», «gap»)"},
			{Name: "table", Text: "λv:(num → rational_function(complex)). λz:prod(num → num, num → num). " +
				"    K.mul(«coeff»(z), «evaluation»(K, v, «convolve»(K, v), z))"},
			{Name: "extracted", Text: "λx y:num. nat_min(x, y) - B"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type exponent = Fun[Nat, Nat]
		type index = Prod[exponent, exponent]

		scaledOutput := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀n d:num. " +
				"∀v w:(num → rational_function(complex)). " +
				"∀γ:rational_function(complex). " +
				"∀m:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"γ ∈ K.carrier",
				"∀j:num. j < n ⇒ v(j) ∈ K.carrier",
				"∀j:num. j < n ⇒ w(j) = v(j) * γ",
				"m ∈ weak_compositions(n, d)",
			},
			Conclusion: "monomial_eval(field_ring(K), v, m) ∈ K.carrier ∧ " +
				"monomial_eval(field_ring(K), w, m) = monomial_eval(field_ring(K), v, m) * «pow»(γ, d)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			n, d *Expr[Nat],
			v, w *Arrow[Nat, blockScalar],
			γ *Expr[blockScalar],
			m *Arrow[Nat, Nat],
			isField field.FieldFact[on.K],
			scaleIn, values, scaled, composition Fact,
		) {
			R := a.TermAs[RingOps[blockScalar]]("field_ring(K)")
			outputs := a.TermAs[Set[Nat]]("{j:num | j < n}")
			ringFact := field.RingOn.Read(isField)
			monomial := a.Have(
				"The output exponent is supported on the n output positions",
				"m ∈ monomials({j:num | j < n})",
				By(composition, polynomial_convolution.WeakCompositionMonomial.At(n, d, m)))
			support := polynomial_algebra.MonomialSupport.At(outputs, m)
			agree := a.Have(
				"On the support each power of the scaled output is the power of the output times γ",
				"∀x:num. x ∈ fun_support(0, m) ⇒ «pow»(w(x), m(x)) = «pow»(v(x) * γ, m(x))",
				By(scaled, monomial, support, functions.FunSupportDef))
			degree := a.Have(
				"Omitting zero exponents preserves the total degree",
				"sum(fun_support(0, m), m) = d",
				BySets(
					monomial,
					composition,
					weak_compositions.WeakCompositionsDef,
					functions.FunSupportDef,
					support,
					nat_sum.Superset.At(a.TermAs[Set[Nat]]("fun_support(0, m)"), outputs, m)))
			a.Show(
				"The monomial has a field value and scales by its total degree",
				SplitConj(
					Case(
						"Evaluate on the output positions",
						By(values, monomial, ringFact, polynomial_algebra_evaluation.MonomialEvalIn.At(R, outputs, v, m))),
					Case(
						"Only values on the support enter the product",
						CalcEq(
							Leg(
								a.TermAs[blockScalar]("monomial_eval(field_ring(K), λj:num. v(j) * γ, m)"),
								"Replace w by the scaled output on the support",
								Simp(Fwd(polynomial_algebra_evaluation.MonomialEvalDef)),
								By(agree, finite_sum.ModuleSumCongruence)),
							FinalLeg(
								"Each of the d factors contributes one γ",
								By(
									values,
									degree,
									scaleIn,
									monomial,
									ringFact,
									polynomial_algebra_evaluation.MonomialEvalScale.At(R, outputs, v, γ, m)))))))
		})

		scaleTable := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀k r s d:num. " +
				"∀Λ:(prod(num → num, num → num) → int). " +
				"∀γ C S:rational_function(complex). " +
				"∀v w:(num → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"γ ∈ K.carrier",
				"C ∈ K.carrier",
				"S ∈ K.carrier",
				"∀i:num. i < 2 * k ⇒ v(i) ∈ K.carrier",
				"∀j:num. j < 2 * k - 1 ⇒ w(j) = «convolve»(K, v, j) * γ",
			},
			Conclusion: "«factor» * «sum»(«table»(v)) = " +
				"«sum»(λz:prod(num → num, num → num). C * «coeff»(z) * («evaluation»(K, v, w, z) * S))",
			Abbrev: Abbrev{
				{Name: "sum", Text: "λf:(prod(num → num, num → num) → rational_function(complex)). " +
					"    module_sum(K.add, K.zero, «G»(r, s, d), f)"},
				{Name: "factor", Text: "C * «pow»(γ, d) * S"},
				{Name: "output", Text: "λz:prod(num → num, num → num). " +
					"    monomial_eval(field_ring(K), «convolve»(K, v), fst(z))"},
				{Name: "weighted", Text: "λz:prod(num → num, num → num). monomial_eval(field_ring(K), w, fst(z))"},
				{Name: "input", Text: "λz:prod(num → num, num → num). monomial_eval(field_ring(K), v, snd(z))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			k, r, s, d *Expr[Nat],
			Λ *Arrow[index, Int],
			γ, C, S *Expr[blockScalar],
			v, w *Arrow[Nat, blockScalar],
			isField field.FieldFact[on.K],
			scaleIn, coefficientIn, seedIn, values, scaled Fact,
		) {
			ringFact := field.RingOn.Read(isField)
			mulIn := comm_ring.MulIn.Read(ringFact)
			diagonals := a.Have(
				"Each convolution coefficient is a finite sum of field elements",
				"∀j:num. j < 2 * k - 1 ⇒ «convolve»(K, v, j) ∈ K.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Assume()
					diag := b.TermAs[Set[Nat]]("«convDiag»(j)")
					finite := b.Have(
						"The diagonal is contained in the first block",
						"finite(«convDiag»(j))",
						BySets(
							num_segment.FiniteBelowStrict.At(k),
							finite_set.FiniteSubset.At(diag, b.TermAs[Set[Nat]]("{i:num | i < k}"))))
					terms := b.Have(
						"Each pair of positions contributes a product in the field",
						"∀i:num. i ∈ «convDiag»(j) ⇒ v(i) * v(k + (j - i)) ∈ K.carrier",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							inDiag := c.Assume()
							bounds := c.Have(
								"Both indices lie in the input range",
								"i < 2 * k ∧ k + (j - i) < 2 * k",
								ByArith(inDiag))
							c.Show(
								"Multiply the two input values",
								By(bounds, values.At(i), values.At(c.TermAs[Nat]("k + (j - i)")), mulIn))
						}))
					b.Show(
						"Sum the products on this diagonal",
						By(
							finite,
							terms,
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ringFact)).At(
								diag, b.TermAs[Fun[Nat, blockScalar]]("λi:num. v(i) * v(k + (j - i))"))))
				}))
			positions := a.Have(
				"A table index supplies an output composition and a residual monomial",
				Statement{
					Binders:    "∀z:prod(num → num, num → num).",
					Hypotheses: []string{"z ∈ «G»(r, s, d)"},
					Conclusion: "fst(z) ∈ weak_compositions(2 * k - 1, d) ∧ snd(z) ∈ monomials(«convVars»)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[index]("z")
					inside := b.Assume()
					b.Show(
						"Read the output and input exponents from the two projections",
						By(
							inside,
							set_product.InCrossProjections.At(
								b.TermAs[Set[exponent]]("weak_compositions(2 * k - 1, d)"),
								b.TermAs[Set[exponent]]("«bigrade»(r, s)"),
								z)))
				}))
			outputs := a.Have(
				"Every output monomial absorbs the same d powers of γ",
				Statement{
					Binders:    "∀z:prod(num → num, num → num).",
					Hypotheses: []string{"z ∈ «G»(r, s, d)"},
					Conclusion: "«output»(z) ∈ K.carrier ∧ «weighted»(z) = «output»(z) * «pow»(γ, d)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[index]("z")
					inside := b.Assume()
					b.Show(
						"Apply homogeneity to the first projection",
						By(
							isField,
							scaled,
							diagonals,
							positions.At(z),
							scaleIn,
							inside,
							At(
								scaledOutput,
								K,
								b.TermAs[Nat]("2 * k - 1"),
								d,
								b.TermAs[Fun[Nat, blockScalar]]("«convolve»(K, v)"),
								w,
								γ,
								b.TermAs[exponent]("fst(z)"))))
				}))
			inputs := a.Have(
				"The residual input monomials have values in the field",
				"∀z:prod(num → num, num → num). z ∈ «G»(r, s, d) ⇒ «input»(z) ∈ K.carrier",
				Derive(func(b *Argument) {
					z := b.FixAs[index]("z")
					inside := b.Assume()
					b.Show(
						"Evaluate the second projection on the two input blocks",
						By(
							values,
							positions.At(z),
							inside,
							ringFact,
							polynomial_algebra_evaluation.MonomialEvalIn.At(
								b.TermAs[RingOps[blockScalar]]("field_ring(K)"),
								b.TermAs[Set[Nat]]("«convVars»"),
								v,
								b.TermAs[exponent]("snd(z)"))))
				}))
			terms := a.Have(
				"In each summand put C on the coefficient and S on the evaluated monomials",
				Statement{
					Binders:    "∀z:prod(num → num, num → num).",
					Hypotheses: []string{"z ∈ «G»(r, s, d)"},
					Conclusion: "«table»(v, z) ∈ K.carrier ∧ " +
						"«factor» * «table»(v, z) = C * «coeff»(z) * («evaluation»(K, v, w, z) * S)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[index]("z")
					inside := b.Assume()
					data := b.Have(
						"The integer coefficient and both monomials lie in "+
							"the field, with the output scaled by γ to degree d",
						"«output»(z) ∈ K.carrier ∧ "+
							"«input»(z) ∈ K.carrier ∧ "+
							"«coeff»(z) ∈ K.carrier ∧ "+
							"«weighted»(z) = «output»(z) * «pow»(γ, d)",
						By(
							inputs.At(z),
							outputs.At(z),
							inside,
							characteristic_zero.IntegerMapInCarrier.Read(ringFact).At(Λ.Apply(z))))
					b.Show(
						"Multiply the factors and collect the powers of γ",
						SplitConj(
							Case(
								"The original summand lies in the field",
								By(data, mulIn)),
							Case(
								"Transfer the power to the first monomial",
								Derive(func(c *Argument) {
									parts := c.Conjuncts(
										data,
										"Output value",
										"Residual value",
										"Integer coefficient",
										"Output scaling")
									c.Show(
										"Rearrange the factors in the field",
										ByArith(isField, coefficientIn, seedIn, scaleIn, parts[3], parts[2], parts[1], parts[0]))
								}))))
				}))
			finite := a.Have(
				"Both index sets are finite",
				"finite(«G»(r, s, d))",
				By(
					finite_set.FiniteProduct,
					weak_compositions.WeakCompositionsFinite,
					polynomial_convolution.ConvolutionBidegreeFinite))
			factorIn := a.Have(
				"The common multiplier belongs to the field",
				"«factor» ∈ K.carrier",
				By(
					coefficientIn,
					seedIn,
					scaleIn,
					mulIn,
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ringFact))))
			a.Show(
				"Distribute the multiplier over the whole table",
				CalcEq(
					Leg(
						a.TermAs[blockScalar]("«sum»(λz:prod(num → num, num → num). «factor» * «table»(v, z))"),
						"Distribute over the finite sum",
						By(
							finite,
							terms,
							factorIn,
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(ringFact)).AsFact().At(
								a.TermAs[Set[index]]("«G»(r, s, d)"),
								a.TermAs[blockScalar]("«factor»"),
								a.TermAs[Fun[index, blockScalar]]("«table»(v)")))),
					FinalLeg(
						"Apply the scaled identity at every index",
						By(terms, finite_sum.ModuleSumCongruence))))
		})

		correctDegree := ctx.Lemma(Statement{
			Binders: "∀k B:num. " +
				"∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀γ:rational_function(complex). " +
				"∀p q:(num → num).",
			Hypotheses: []string{
				"integral_valued(K, ν, γ)",
				"∀i:num. i < 2 * k ⇒ q(i) ≤ p(i)",
			},
			Conclusion: "«adjust» ∈ «I» ∧ «adjust» * «pow»(γ, «gain»(B, «gap») + «Q») = «pow»(γ, «gain»(B, p))",
		}, func(
			a *Argument,
			k, B *Expr[Nat],
			K *Expr[FieldOps[blockScalar]],
			ν *Arrow[blockScalar, Real],
			γ *Expr[blockScalar],
			p, q *Arrow[Nat, Nat],
			integral, ordered Fact,
		) {
			tail := a.TermAs[exponent]("λi:num. q(k + i)")
			split := a.Have(
				"Split the correction exponents after the first block",
				"∀n:num. Σ_{i<k + n} q(i) = «left»(q) + (Σ_{i<n} q(k + i))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Induct(n)
					b.Base(
						"The second block is empty",
						ByArith(nat_sum.BelowClauses.At(tail)))
					b.Step(
						"Adjoin the next correction exponent",
						func(c *Argument, previous Fact) {
							c.Show(
								"Both sums gain q at the next position",
								ByArith(previous, nat_sum.BelowClauses.At(q), nat_sum.BelowClauses.At(tail)))
						})
				}))
			total := a.Have(
				"The two blocks exhaust the correction",
				"«Q» = «left»(q) + «right»(q)",
				ByArith(split.At(k)))
			recover := a.Have(
				"Adding the correction recovers the original exponent at each position",
				"∀i:num. i < k ⇒ «gap»(i) + q(i) = p(i) ∧ «gap»(k + i) + q(k + i) = p(k + i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inside := b.Assume()
					b.Show(
						"Subtraction is exact in each block",
						ByArith(inside, ordered.At(i), ordered.At(b.TermAs[Nat]("k + i"))))
				}))
			block := a.TermAs[Set[Nat]]("{i:num | i < k}")
			finite := num_segment.FiniteBelowStrict.At(k)
			degrees := a.Have(
				"Recover the original bidegree by summing the two blocks",
				"«left»(«gap») + «left»(q) = «left»(p) ∧ «right»(«gap») + «right»(q) = «right»(p)",
				SplitConj(
					Case(
						"Sum over the left block",
						By(
							recover,
							finite,
							nat_sum.Add.At(a.TermAs[exponent]("«gap»"), q, block),
							nat_sum.Congruence.At(block, a.TermAs[exponent]("λi:num. «gap»(i) + q(i)"), p))),
					Case(
						"Sum over the right block",
						By(
							recover,
							finite,
							nat_sum.Add.At(a.TermAs[exponent]("λi:num. «gap»(k + i)"), tail, block),
							nat_sum.Congruence.At(
								block,
								a.TermAs[exponent]("λi:num. «gap»(k + i) + q(k + i)"),
								a.TermAs[exponent]("λi:num. p(k + i)"))))))
			combined := a.Have(
				"Add the two correction degrees to the extracted degree",
				"«gain»(B, «gap») + «Q» = «gain»(B, «gap») + «left»(q) + «right»(q)",
				ByArith(total))
			a.Show(
				"Remove the excess by an integral inverse power",
				By(
					combined,
					integral,
					degrees,
					At(
						CorrectionFactor,
						K,
						ν,
						γ,
						a.TermAs[Nat]("«left»(«gap»)"),
						a.TermAs[Nat]("«right»(«gap»)"),
						a.TermAs[Nat]("«left»(q)"),
						a.TermAs[Nat]("«right»(q)"),
						B)))
		})

		integralWeights := ctx.Lemma(Statement{
			Binders: "∀k:num. " +
				"∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀p q:(num → num). " +
				"∀D:rational_function(complex).",
			Hypotheses: []string{"ultrametric_log_abs(K, ν)", "D ∈ «I»"},
			Conclusion: "«prod»(«choose») ∈ K.carrier ∧ " +
				"(∀z:int. D * «prod»(«choose») * integer_map(field_ring(K), z) ∈ «I»)",
		}, func(
			a *Argument,
			k *Expr[Nat],
			K *Expr[FieldOps[blockScalar]],
			ν *Arrow[blockScalar, Real],
			p, q *Arrow[Nat, Nat],
			D *Expr[blockScalar],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			integral Fact,
		) {
			integers := ultrametric_log_abs.IntegralElementsRing.Read(valuation)
			mapped := a.Have(
				"Every rational integer maps into the valuation ring",
				"∀z:int. integer_map(field_ring(K), z) ∈ «I»",
				Derive(func(b *Argument) {
					z := b.FixAs[Int]("z")
					b.Show(
						"Restriction to the valuation ring preserves the integer map",
						By(
							characteristic_zero.IntegerMapInCarrier.Read(integers).At(z),
							characteristic_zero.IntegerMapRestriction.At(
								b.TermAs[RingOps[blockScalar]]("field_ring(K)"), b.TermAs[Set[blockScalar]]("«I»"), z)))
				}))
			binomials := a.Have(
				"The finite product of binomial coefficients is integral",
				"«prod»(«choose») ∈ «I»",
				By(
					mapped,
					num_segment.FiniteBelowStrict,
					finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(integers)).At(
						a.TermAs[Set[Nat]]("«convVars»"), a.TermAs[Fun[Nat, blockScalar]]("«choose»"))))
			a.Show(
				"Multiply inside the valuation ring",
				SplitConj(
					Case(
						"The binomial product is a field element",
						By(binomials)),
					Case(
						"The corrected integer weights are integral",
						Derive(func(b *Argument) {
							z := b.FixAs[Int]("z")
							multiply := comm_ring.MulIn.Read(integers).AsFact()
							b.Show(
								"All three factors belong to the valuation ring",
								By(
									mapped.At(z),
									integral,
									binomials,
									multiply.At(D, b.TermAs[blockScalar]("«prod»(«choose»)")),
									multiply.At(
										b.TermAs[blockScalar]("D * «prod»(«choose»)"),
										b.TermAs[blockScalar]("integer_map(field_ring(K), z)"))))
						}))))
		})

		seedProduct := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀k d n:num. " +
				"∀p q:(num → num). " +
				"∀γ D u η:rational_function(complex). " +
				"∀c:(num → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"γ ∈ K.carrier",
				"D ∈ K.carrier",
				"u ∈ K.carrier",
				"η ∈ K.carrier",
				"∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier",
				"fun_support(0, «gap») ⊆ «convVars»",
				"«prod»(«choose») ∈ K.carrier",
				"«residual» ∈ K.carrier",
				"D * «pow»(γ, d + «Q») = «pow»(γ, n)",
			},
			Conclusion: "«prod»(«seed») ∈ K.carrier ∧ " +
				"«pow»(γ, n) * «prod»(«entry») = D * «prod»(«choose») * «pow»(γ, d) * «prod»(«seed») * «residual»",
		}, func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			k, d, n *Expr[Nat],
			p, q *Arrow[Nat, Nat],
			γ, D, u, η *Expr[blockScalar],
			c *Arrow[Nat, blockScalar],
			isField field.FieldFact[on.K],
			scaleIn, correctionIn, uIn, ηIn, lifts, supported, binomials, residual, corrected Fact,
		) {
			ringFact := field.RingOn.Read(isField)
			product := comm_ring.MulMonoidOn.Read(ringFact)
			entries := a.Have(
				"The original and diagonal entries take values in the field",
				"∀i:num. i < 2 * k ⇒ «entry»(i) ∈ K.carrier ∧ «seed»(i) ∈ K.carrier",
				Simp(Fwd(power_query.PowerQueryEntryDef)),
				By(
					lifts,
					uIn,
					scaleIn,
					ηIn,
					comm_ring.MulIn.Read(ringFact),
					comm_monoid.PowIn.Read(product),
					characteristic_zero.IntegerMapInCarrier.Read(ringFact),
					comm_ring.ZeroIn.Read(ringFact)))
			variables := a.TermAs[Set[Nat]]("«convVars»")
			productIn := finite_sum.ModuleSumIn.Read(product)
			products := a.Have(
				"Both column products belong to the field",
				"«prod»(«seed») ∈ K.carrier ∧ «prod»(«entry») ∈ K.carrier",
				By(
					entries,
					num_segment.FiniteBelowStrict,
					productIn.At(variables, a.TermAs[Fun[Nat, blockScalar]]("«seed»")),
					productIn.At(variables, a.TermAs[Fun[Nat, blockScalar]]("«entry»"))))
			a.Show(
				"Separate the seed and the residual monomial",
				SplitConj(
					Case(
						"The seed product has a field value",
						By(products)),
					Case(
						"The correction leaves d powers for the output monomial",
						Derive(func(b *Argument) {
							column := b.Have(
								"The correction exponents supply the diagonal seed",
								"«pow»(γ, «Q») * «prod»(«entry») = «prod»(«choose») * «residual» * «prod»(«seed»)",
								By(isField, lifts, uIn, scaleIn, ηIn, supported, At(SeedColumn, K, k, u, γ, η, c, p, q)))
							Q := b.TermAs[Nat]("«Q»")
							b.Show(
								"Split the corrected power and substitute the column identity",
								CalcEq(
									Leg(
										b.TermAs[blockScalar]("D * «pow»(γ, d + «Q») * «prod»(«entry»)"),
										"Write the power of γ through the correction",
										ByArith(isField, correctionIn, scaleIn, products, corrected)),
									Leg(
										b.TermAs[blockScalar]("D * «pow»(γ, d) * («pow»(γ, «Q») * «prod»(«entry»))"),
										"Split the corrected power and group the correction powers with the query column",
										ByArith(
											isField,
											correctionIn,
											scaleIn,
											products,
											comm_monoid.PowAddOn.Read(product).AsFact().At(γ, d, Q))),
									FinalLeg(
										"Collect the binomial factors with the correction",
										ByArith(isField, correctionIn, scaleIn, residual, binomials, products, column))))
						}))))
		})

		return ctx.Theorem(headline, func(a *Argument, k *Expr[Nat]) {
			B, expand := a.UnpackAs[Nat](
				polynomial_convolution.ConvolutionEvaluationTable.At[blockScalar](k), "B")
			a.Take(B)
			a.Do(Unfold(PowerCorrectionDef), Unfold(ConvWordsDef), Unfold(ConvGainDef), Unfold(ConvBigradeDef))
			K := a.FixAs[FieldOps[blockScalar]]("K")
			ν := a.FixAs[Fun[blockScalar, Real]]("ν")
			γ := a.FixAs[blockScalar]("γ")
			p, q := a.FixAs[exponent]("p"), a.FixAs[exponent]("q")
			data := a.Conjuncts(
				a.Assume(),
				"The scale is integral valued",
				"The residual exponents are supported on the inputs",
				"The correction exponents fit the original powers")
			integral, supported, ordered := data[0], data[1], data[2]
			scale := a.Conjuncts(
				a.Unfolded(integral, IntegralValuedDef),
				"The field carries an ultrametric logarithm",
				"The scale lies in the field",
				"The scale is nonzero",
				"Its logarithm is nonnegative")
			valuation, scaleIn := scale[0], scale[1]
			gap := a.TermAs[exponent]("«gap»")
			variables := a.TermAs[Set[Nat]]("«convVars»")
			monomial := a.Have(
				"The residual exponents form a monomial in the two blocks",
				"«gap» ∈ monomials(«convVars»)",
				By(
					supported,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 * k")),
					finite_set.FiniteSubset.At(a.TermAs[Set[Nat]]("fun_support(0, «gap»)"), variables),
					polynomial_algebra.MonomialsMember.At(variables, gap)))
			split := a.Have(
				"Extracting the excess over B leaves both degrees at least B whenever the extraction is positive",
				"∀x y:num. "+
					"    («extracted»(x, y) = 0 ∨ B ≤ x - «extracted»(x, y) ∧ B ≤ y - «extracted»(x, y)) ∧ "+
					"    x = x - «extracted»(x, y) + «extracted»(x, y) ∧ "+
					"    y = y - «extracted»(x, y) + «extracted»(x, y)",
				ByArith())
			degree := a.Have(
				"The gap has exactly the bidegree required by the integer table",
				"(«gain»(B, «gap») = 0 ∨ B ≤ «a» ∧ B ≤ «b») ∧ "+
					"«gap» ∈ «bigrade»(«a» + «gain»(B, «gap»), «b» + «gain»(B, «gap»))",
				By(monomial, split.At(a.TermAs[Nat]("«left»(«gap»)"), a.TermAs[Nat]("«right»(«gap»)"))))
			r, s, d := a.TermAs[Nat]("«a»"), a.TermAs[Nat]("«b»"), a.TermAs[Nat]("«gain»(B, «gap»)")
			Λ, evaluate := a.UnpackAs[Fun[index, Int]](GroupPremises(degree, expand.At(r, s, d, gap)), "Λ")
			correction := a.Have(
				"An integral inverse power corrects the combined degree",
				"«adjust» ∈ «I» ∧ «adjust» * «pow»(γ, «gain»(B, «gap») + «Q») = «pow»(γ, «gain»(B, p))",
				By(integral, ordered, At(correctDegree, k, B, K, ν, γ, p, q)))
			adjust := a.TermAs[blockScalar]("«adjust»")
			weights := a.Have(
				"The corrected binomial product sends every integer coefficient into the valuation ring",
				"«prod»(«choose») ∈ K.carrier ∧ (∀z:int. «weight» * integer_map(field_ring(K), z) ∈ «I»)",
				By(valuation, correction, At(integralWeights, k, K, ν, p, q, adjust)))
			a.Take(a.TermAs[Fun[index, blockScalar]]("«row»"))
			a.Show(
				"The same integral row works for every choice of input values",
				SplitConj(
					Case(
						"Every entry is integral",
						By(weights)),
					Case(
						"Evaluate the row on the powers and the zero-lift seed",
						Derive(func(b *Argument) {
							u, η := b.FixAs[blockScalar]("u"), b.FixAs[blockScalar]("η")
							c, w := b.FixAs[Fun[Nat, blockScalar]]("c"), b.FixAs[Fun[Nat, blockScalar]]("w")
							assignment := b.Assume()
							isField := ultrametric_log_abs.LogAbsField.Read(valuation)
							ringFact := field.RingOn.Read(isField)
							mulIn := comm_ring.MulIn.Read(ringFact)
							lifts := b.Have(
								"Scaling the lifts preserves field membership",
								"∀i:num. i < 2 * k ⇒ «scaled»(i) ∈ K.carrier",
								By(assignment, mulIn))
							R := b.TermAs[RingOps[blockScalar]]("field_ring(K)")
							v := b.TermAs[Fun[Nat, blockScalar]]("«scaled»")
							evaluated := b.Have(
								"Evaluate the integer table at the scaled lifts",
								"«residual» ∈ K.carrier ∧ «residual» = module_sum(K.add, K.zero, «T», «table»(«scaled»))",
								By(
									lifts,
									monomial,
									ringFact,
									evaluate.At(R, v),
									polynomial_algebra_evaluation.MonomialEvalIn.At(R, variables, v, gap)))
							seed := b.Have(
								"Split the corrected column into the common coefficient, "+
									"the output scale, the seed and the residual monomial",
								"«prod»(«seed») ∈ K.carrier ∧ "+
									"«pow»(γ, «gain»(B, p)) * «prod»(«entry») = "+
									"«weight» * «pow»(γ, «gain»(B, «gap»)) * «prod»(«seed») * «residual»",
								By(
									isField,
									scaleIn,
									supported,
									evaluated,
									weights,
									correction,
									assignment,
									At(seedProduct, K, k, d, b.TermAs[Nat]("«gain»(B, p)"), p, q, γ, adjust, u, η, c)))
							multiplier := b.Have(
								"The common coefficient lies in the field",
								"«weight» ∈ K.carrier",
								By(weights, correction, mulIn))
							b.Show(
								"Distribute over the integer table and absorb the output scale into w",
								By(
									isField,
									lifts,
									scaleIn,
									multiplier,
									evaluated,
									seed,
									assignment,
									At(
										scaleTable,
										K,
										k,
										r,
										s,
										d,
										Λ,
										γ,
										b.TermAs[blockScalar]("«weight»"),
										b.TermAs[blockScalar]("«prod»(«seed»)"),
										v,
										w)))
						}))))
		})
	}),
})}
