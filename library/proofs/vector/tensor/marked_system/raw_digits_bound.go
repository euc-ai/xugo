package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// rawScalarPower computes the order of a positive integer power in the
// host and records that the embedded scalar is nonzero.
func rawScalarPower(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀m q:num.",
		Hypotheses: []string{"nf_host(E)", "nf_prime(E, P)", "0 < m"},
		Conclusion: "complex_of_real(&(m ^ q)) ∈ E.carrier ∧ " +
			"complex_of_real(&(m ^ q)) ≠ E.zero ∧ " +
			"nf_order(E, P, &(m ^ q)) = int_of_num(q * num_of_int(nf_order(E, P, &m)))",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		m, q *Expr[Nat],
		host, prime, positive Fact,
	) {
		scalar := a.TermAs[Complex]("complex_of_real(&m)")
		integral := a.Have(
			"The scalar is rational and integral",
			"complex_of_real(&m) ∈ nf_integers(E).carrier ∧ complex_of_real(&m) ∈ rational_image(E)",
			By(host, number_field_places.NaturalScalarInIntegers.At(E, m)))
		member := a.Have(
			"The host contains the rational scalars",
			"complex_of_real(&m) ∈ E.carrier",
			BySets(host, integral, number_field_places.HostAlgebraic.At(E)))
		nonzero := a.Have(
			"The positive scalar is nonzero",
			"complex_of_real(&m) ≠ E.zero",
			ByArith(
				host,
				positive,
				number_field_places.HostOperations.At(E),
				complex_field.OfRealInjective.At(a.TermAs[Real]("&m"), a.TermAs[Real]("&0"))))
		nonnegative := a.Have(
			"Integrality makes the order nonnegative",
			"int_of_num(0) ≤ nf_order(E, P, &m)",
			By(host, prime, integral, nonzero, number_field_places.IntegralOrder.At(E, P, scalar)))
		embedded := a.Have(
			"The natural power embeds as the complex power",
			"&(m ^ q) = monoid_pow(complex_mul, &1, &m, q)",
			By(real_pow.OfNumPow.At(m, q), complex_field.OfRealPow.At(a.TermAs[Real]("&m"), q)))
		a.Show(
			"The exponent multiplies the natural order of the base",
			ByArith(
				host,
				member,
				nonzero,
				nonnegative,
				embedded,
				number_field_places.OrderPower.At(E, P, scalar, q),
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(E, P, &m)"))))
	})
}

// RawDigitsBound — the number of digits at any prime is bounded uniformly
// in the frame and the truncation index. In the order of the modulus,
// the split prime contributes at most its exponent and the fixed factors
// have bounded orders. The extra digits at the split prime fit in one batch.
var RawDigitsBound = rawDigitsBoundThm{family.Add(registry.ProofEntry{
	Name: "RawDigitsBound",
	Key:  "prop_f496c5fa5318d0f",
	Build: family.Sections(Statement{
		Binders:    "∀E:field_ops(complex). ∀x:real. ∀F:set(num).",
		Hypotheses: []string{"nf_host(E)"},
		Conclusion: "∃R:real. " +
			"    &1 ≤ R ∧ " +
			"    (∀G p d a₁ a₂ n:num. ∀δ:complex. ∀P:set(complex). " +
			"        digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ 1 ≤ G ∧ nf_prime(E, P) ⇒ " +
			"        &raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n), P) ≤ " +
			"        R * &calibration_batch(G) * &G ^ 100)",
		Abbrev: Abbrev{
			{Name: "ord", Text: "λP:set(complex). λm:num. num_of_int(nf_order(E, P, &m))"},
			{Name: "V", Text: "nf_order(E, P, &(p ^ k * D ^ j))"},
			{Name: "sum", Text: "k * «ord»(P, p) + j * «ord»(P, D)"},
			{Name: "D", Text: "Π_{t∈F} t"},
			{Name: "k", Text: "a₁ - n * (2 * window_far_leaves(x))"},
			{Name: "H", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "digits", Text: "raw_digits(E, G, p, d, «H», P)"},
			{Name: "C", Text: "&3 / (&2 * log(&2))"},
			{Name: "R", Text: "&1 + «C» + &2 * &B"},
			{Name: "blocks", Text: "&1 + &a₁ + &a₂ * &B"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		fixedBound := ctx.Lemma(Statement{
			Binders:    "∀E:field_ops(complex). ∀D:num.",
			Hypotheses: []string{"nf_host(E)"},
			Conclusion: "∃B:num. ∀P:set(complex). 0 < D ⇒ «ord»(P, D) ≤ B",
		}, func(a *Argument, E *Expr[FieldOps[Complex]], D *Expr[Nat], host Fact) {
			positive := a.Assuming(
				a.TermAs[Bool]("0 < D"),
				"If D vanishes there is no order to bound",
				Given(func(b *Argument, vanishes Fact) {
					b.Take(b.TermAs[Nat]("0"))
					b.Show(
						"The positivity hypothesis fails",
						By(vanishes))
				}))
			nonzero := a.Have(
				"A positive integer stays nonzero in the field",
				"complex_of_real(&D) ≠ E.zero",
				ByArith(
					host,
					positive,
					number_field_places.HostOperations.At(E),
					complex_field.OfRealInjective.At(a.TermAs[Real]("&D"), a.TermAs[Real]("&0"))))
			v, orders := a.ObtainAs[Fun[Set[Complex], Nat]](
				"Factor the principal ideal into finitely many prime powers",
				"∃v:(set(complex) → num). "+
					"    finite(fun_support(0, v)) ∧ (∀Q:set(complex). nf_order(E, Q, &D) = int_of_num(v(Q)))",
				By(
					host,
					nonzero,
					number_field_places.NaturalScalarInIntegers.At(E, D),
					number_field_places.IntegralPrincipalFactorization.At(E, a.TermAs[Complex]("complex_of_real(&D)"))))
			a.Take(a.TermAs[Nat]("Σ_{Q∈fun_support(0, v)} v(Q)"))
			P := a.FixAs[Set[Complex]]("P")
			a.Show(
				"Each exponent is zero off the support and bounded by the total on it",
				ByArith(
					orders,
					functions.InFunSupport.At(a.TermAs[Nat]("0"), v, P),
					nat_sum.TermLeSum.At(v, a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"), P),
					int_embed.OfNumRetract.At(a.TermAs[Nat]("v(P)"))))
		})

		scalarPower := rawScalarPower(ctx)
		unramifiedOrder := ctx.Lemma(Statement{
			Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀p:num.",
			Hypotheses: []string{"nf_host(E)", "nf_prime(E, P)", "nf_unramified(E, p)"},
			Conclusion: "«ord»(P, p) ≤ 1",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			p *Expr[Nat],
			host, prime, noRamification Fact,
		) {
			unramified := a.Have(
				"All ramification indices above the unramified prime are one",
				"nat_prime(p) ∧ (∀Q:set(complex). Q ∈ nf_above(E, p) ⇒ nf_e(E, Q) = 1)",
				By(noRamification, number_field_places.NfUnramifiedDef.At(E, p)))
			nonzero := a.Have(
				"The rational prime gives a nonzero scalar",
				"complex_of_real(&p) ≠ E.zero",
				ByArith(
					host,
					unramified,
					nat_prime.PrimeAtLeastTwo.At(p),
					number_field_places.HostOperations.At(E),
					complex_field.OfRealInjective.At(a.TermAs[Real]("&p"), a.TermAs[Real]("&0"))))
			outside := a.Have(
				"The order vanishes away from p",
				"complex_of_real(&p) ∉ P ⇒ nf_order(E, P, &p) = int_of_num(0)",
				By(
					host,
					prime,
					nonzero,
					number_field_places.NaturalScalarInIntegers.At(E, p),
					number_field_places.IntegralOrder.At(E, P, a.TermAs[Complex]("complex_of_real(&p)"))))
			above := a.Have(
				"A prime containing p lies above it",
				"complex_of_real(&p) ∈ P ⇒ P ∈ nf_above(E, p)",
				BySets(prime, number_field_places.NfAboveDef.At(E, p)))
			inside := a.Have(
				"Above p the order is its ramification index",
				"P ∈ nf_above(E, p) ⇒ nf_order(E, P, &p) = int_of_num(1)",
				By(
					Normalized,
					host,
					prime,
					unramified,
					number_field_places.ResidueDegree.At(E, P),
					number_field_places.RationalPrimeOrder.At(E, P)))
			alternatives := a.Have(
				"The two orders are unchanged on passing to naturals",
				"«ord»(P, p) = 0 ∨ «ord»(P, p) = 1",
				By(
					Normalized,
					outside,
					inside,
					above,
					int_embed.OfNumRetract.At(a.TermAs[Nat]("0")),
					int_embed.OfNumRetract.At(a.TermAs[Nat]("1"))))
			a.Show(
				"An unramified prime contributes at most one",
				ByArith(alternatives))
		})

		productOrder := ctx.Lemma(Statement{
			Binders:    "∀E:field_ops(complex). ∀P:set(complex). ∀p D k j:num.",
			Hypotheses: []string{"nf_host(E)", "nf_prime(E, P)", "nf_unramified(E, p)", "0 < D"},
			Conclusion: "«ord»(P, p ^ k * D ^ j) ≤ k + j * «ord»(P, D)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			p, D, k, j *Expr[Nat],
			host, prime, noRamification, positive Fact,
		) {
			base := a.Have(
				"The unramified prime is positive",
				"0 < p",
				ByArith(
					noRamification,

					number_field_places.NfUnramifiedDef.At(E, p),
					nat_prime.PrimeAtLeastTwo.At(p)))
			product := a.Have(
				"The two powers embed multiplicatively",
				"&(p ^ k * D ^ j) = complex_of_real(&(p ^ k)) * complex_of_real(&(D ^ j))",
				ByArith(complex_field.OfRealMul.At(a.TermAs[Real]("&(p ^ k)"), a.TermAs[Real]("&(D ^ j)"))))
			order := a.Have(
				"Each exponent weights the order of its base",
				"«V» = int_of_num(k * «ord»(P, p)) + int_of_num(j * «ord»(P, D))",
				By(
					host,
					prime,
					base,
					positive,
					product,
					At(scalarPower, E, P, p, k),
					At(scalarPower, E, P, D, j),
					number_field_places.OrderProduct.At(
						E,
						P,
						a.TermAs[Complex]("complex_of_real(&(p ^ k))"),
						a.TermAs[Complex]("complex_of_real(&(D ^ j))"))))
			total := a.Have(
				"The order is the image of the natural sum",
				"«V» = int_of_num(«sum»)",
				ByArith(order))
			a.Show(
				"Only the fixed integer can have order greater than one",
				ByArith(
					total,
					host,
					prime,
					noRamification,
					int_embed.OfNumRetract.At(a.TermAs[Nat]("«sum»")),
					At(unramifiedOrder, E, P, p)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			F *Expr[Set[Nat]],
			host Fact,
		) {
			logPositive := a.Have(
				"The logarithm of two is positive",
				"&0 < log(&2)",
				ByArith(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
			D := a.TermAs[Nat]("«D»")
			_, bounded := a.UnpackAs[Nat](GroupPremises(host, At(fixedBound, E, D)), "B")
			a.Take(a.TermAs[Real]("«R»"))
			a.Show(
				"The same coefficient works at every scale and every prime",
				SplitConj(
					Case(
						"The coefficient includes one full batch",
						ByArith(logPositive)),
					Case(
						"Bound the two powers and the auxiliary increment separately",
						Derive(func(b *Argument) {
							G, p, d := b.FixAs[Nat]("G"), b.FixAs[Nat]("p"), b.FixAs[Nat]("d")
							a1, a2, n := b.FixAs[Nat]("a₁"), b.FixAs[Nat]("a₂"), b.FixAs[Nat]("n")
							b.FixAs[Complex]("δ")
							P := b.FixAs[Set[Complex]]("P")
							conditions := b.Conjuncts(
								b.Assume(),
								"The data form a digit frame",
								"The scale is at least one",
								"P is a nonzero prime")
							data := b.Unfolded(conditions[0], DigitFrameDef)
							large, prime := conditions[1], conditions[2]
							factors := b.Have(
								"Each fixed prime is at least two",
								"∀q:num. q ∈ F ⇒ 2 ≤ q",
								By(data, nat_prime.PrimeAtLeastTwo))
							product := b.Have(
								"The fixed product is positive even when F is empty",
								"0 < «D»",
								ByArith(
									data,
									factors,
									nat_product.NatProductLowerBound.At(F, b.TermAs[Fun[Nat, Nat]]("λq:num. q"), b.TermAs[Nat]("2"))))
							cap := b.Have(
								"The uniform bound applies to the order of this product",
								"«ord»(P, «D») ≤ B",
								By(product, bounded.At(P)))
							noRamification := b.Have(
								"The split prime of the frame is unramified",
								"nf_unramified(E, p)",
								By(data, number_field_places.NfSplitDef.At(E, p)))
							lower := b.Have(
								"The auxiliary prime is also at least two",
								"2 ≤ p",
								By(noRamification, number_field_places.NfUnramifiedDef.At(E, p), nat_prime.PrimeAtLeastTwo.At(p)))
							order := b.Have(
								"Factor the modulus at the remaining exponent",
								"«ord»(P, «H») ≤ «k» + a₂ * «ord»(P, «D»)",
								By(
									host,
									prime,
									noRamification,
									product,
									At(productOrder, E, P, p, D, b.TermAs[Nat]("«k»"), a2),
									RawModulusDef.At(x, F, p, a1, a2, n)))
							uniform := b.Have(
								"Truncation can only decrease the contribution from p",
								"«ord»(P, «H») ≤ a₁ + a₂ * B",
								ByArith(order, cap))

							one := b.TermAs[Nat]("1")
							logLower := b.Have(
								"The logarithm has a uniform positive lower bound",
								"log(&2) ≤ log(&p)",
								ByArith(lower, real_exp_log.LogPowerLessEq.At(b.TermAs[Nat]("2"), p, one, one)))
							bounds := b.Have(
								"Read the upper bounds on the exponents and the increment",
								"&a₁ * log(&p) ≤ &3 / &2 * &G ^ 100 ∧ "+
									"a₂ ≤ 2 * G ^ 99 ∧ "+
									"4 * nf_degree(E) * d ≤ calibration_batch(G)",
								By(data))
							auxiliary := b.Have(
								"Divide the logarithmic budget by the lower bound",
								"&a₁ ≤ «C» * &G ^ 100",
								ByArith(
									logPositive,
									logLower,
									bounds,
									real_order_ring.LessEqMulLeft.At(
										b.TermAs[Real]("&a₁"), b.TermAs[Real]("log(&2)"), b.TermAs[Real]("log(&p)"))))
							scale := b.TermAs[Real]("&G")
							hundred := b.TermAs[Nat]("100")
							fixed := b.Have(
								"Use the same power of G for the fixed factors",
								"&a₂ ≤ &2 * &G ^ 100",
								ByArith(bounds, large, real_pow.PowMonoExp.At(scale, b.TermAs[Nat]("99"), hundred)))
							increment := b.Have(
								"The extra digits fit in one batch",
								"d ≤ calibration_batch(G)",
								ByArith(bounds, host, number_field_places.DegreePositive.At(E)))
							count := b.Have(
								"The increment appears only above p",
								"«digits» = calibration_batch(G) * «ord»(P, «H») + COND(complex_of_real(&p) ∈ P, d, 0)",
								By(RawDigitsDef.At(E, G, p, d, b.TermAs[Nat]("«H»"))))
							raw := b.Have(
								"Allow one extra batch at every prime",
								"«digits» ≤ calibration_batch(G) * (1 + a₁ + a₂ * B)",
								ByArith(count, increment, uniform))
							blocks := b.Have(
								"Sum the three bounds at the common scale",
								"«blocks» ≤ «R» * &G ^ 100",
								ByArith(
									large,
									auxiliary,
									fixed,
									real_pow.OneLessEqPow.At(scale, hundred),
									real_order_ring.LessEqMulRight.At(
										b.TermAs[Real]("&a₂"), b.TermAs[Real]("&2 * &G ^ 100"), b.TermAs[Real]("&B"))))
							b.Show(
								"Multiply by the batch size to count digits",
								ByArith(
									raw,
									blocks,
									real_order_ring.LessEqMulLeft.At(
										b.TermAs[Real]("&calibration_batch(G)"),
										b.TermAs[Real]("«blocks»"),
										b.TermAs[Real]("«R» * &G ^ 100"))))
						}))))
		})
	}),
})}
