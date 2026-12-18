// exp_log.go — the exponential and the logarithm as formal series: the
// coefficients of exp(log(1 + X)) − 1 and of log(1 + (exp(X) − 1)), each
// read through the powers of the inner series, are those of X.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpTailEulerDerivative — the Euler derivative of the exponential tail is
// the exponential: (j + 1) times 1/(j + 1)! is 1/j!, since (j + 1)! is
// (j + 1)·j!.
var ExpTailEulerDerivative = expTailEulerDerivativeThm{family.Add(registry.ProofEntry{
	Name: "ExpTailEulerDerivative",
	Key:  "prop_876ed2f26926827",
	Build: family.Theorem("∀j:num. &(suc(j)) * series_exp_tail(suc(j)) = &1 / &factorial(j)",
		func(a *Argument, j *Expr[Nat]) {
			positive := a.Have(
				"j! is not 0, so its image in ℝ is positive",
				"real_of_num(0) < real_of_num(factorial(j))",
				ByArith(
					nat_arith.FactorialNonzero.At(j),
					real_order_ring.OfNumLessThan.At(a.TermAs[Nat]("0"), a.TermAs[Nat]("factorial(j)"))))
			tail := a.Have(
				"past 0 the tail is 1/(j + 1)!",
				"series_exp_tail(suc(j)) = &1 / &factorial(suc(j))",
				By(peano.SucNotZero.At(j), SeriesExpTailDef.At(a.TermAs[Nat]("suc(j)"))))
			weight := a.Have(
				"(j + 1)! is (j + 1)·j!",
				"real_of_num(suc(j)) * (real_of_num(1) / real_of_num(factorial(suc(j)))) = "+
					"real_of_num(1) / real_of_num(factorial(j))",
				ByArith(
					positive,
					nat_arith.Factorial,
					real_construction.OfNumMul.At(a.TermAs[Nat]("suc(j)"), a.TermAs[Nat]("factorial(j)"))))
			a.Show(
				"so (j + 1) cancels against (j + 1)!",
				ByArith(weight, tail))
		}),
})}

// ExpOfLogCoefficients — substituting log(1 + X) into exp(X) − 1 gives X:
// the Lagrange term of the exponential tail at the logarithm's is 1 at
// degree 1 and 0 elsewhere. The coefficients a(n) of Σ Lʲ/j!, L the
// logarithm, obey the Euler form of the chain rule, n·a(n) = Σ i·L(i)·a(n − i),
// a recurrence whose counting sequence i·L(i) = (−1)^(i+1) is that of the
// linear factor 1 + X; over ℝ such a recurrence determines its series, so
// a is 1 + X, and the Lagrange term is a less its constant 1.
var ExpOfLogCoefficients = expOfLogCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "ExpOfLogCoefficients",
	Key:  "prop_b836643670d65b0c",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "formal_lagrange_term(series_exp_tail, series_log_tail, n) = COND(n = 1, &1, &0)",
		Abbrev: Abbrev{{
			Name: "1+X",
			Text: "vec_sub(real_sub, " +
				"    basis_vector(real_of_num(0), real_of_num(1), 0), " +
				"    vec_scalar_mul(real_mul, -&1, basis_vector(real_of_num(0), real_of_num(1), 1)))",
		}},
	},
		func(arg *Argument, n *Expr[Nat]) {
			logTail := arg.TermAs[Fun[Nat, Real]]("series_log_tail")
			a, aDef := arg.LetAs[Fun[Nat, Real]](
				"a",
				"λm:num. "+
					"    Σ_{j∈{j:num | j ≤ m}} &1 / "+
					"    &factorial(j) * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m)")
			aAt := arg.Have(
				"a(m) is the m-th coefficient of Σ Lʲ/j!",
				"∀m:num. "+
					"    a(m) = "+
					"    Σ_{j∈{j:num | j ≤ m}} &1 / "+
					"    &factorial(j) * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m)",
				By(aDef))
			noConstant := arg.Have(
				"the logarithm has no constant term",
				"series_log_tail(0) = &0",
				By(SeriesLogTailDef.At(arg.TermAs[Nat]("0"))))
			euler := arg.Have(
				"the chain rule in Euler form: m·a(m) = Σ i·L(i)·a(m − i)",
				"∀m:num. &m * a(m) = Σ_{i∈{i:num | i ≤ m}} (&i * series_log_tail(i)) * a(m - i)",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					inner := b.Have(
						"the derivative's coefficients (j + 1)/(j + 1)! are again 1/j!",
						"∀i:num. "+
							"    (&i * series_log_tail(i)) * "+
							"    Σ_{j∈{j:num | j ≤ m - i}} (&(suc(j)) * (&1 / &factorial(suc(j)))) * "+
							"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i) = "+
							"    (&i * series_log_tail(i)) * a(m - i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							termwise := c.Have(
								"term by term",
								"∀j:num. "+
									"    (&(suc(j)) * (&1 / &factorial(suc(j)))) * "+
									"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i) = "+
									"    &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i)",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									tail := d.Have(
										"past 0 the tail is 1/(j + 1)!",
										"series_exp_tail(suc(j)) = &1 / &factorial(suc(j))",
										By(peano.SucNotZero.At(j), SeriesExpTailDef.At(d.TermAs[Nat]("suc(j)"))))
									d.Show(
										"by the Euler derivative of the exponential tail",
										ByArith(tail, ExpTailEulerDerivative.At(j)))
								}))
							c.Show(
								"so the inner sum is a(m − i)",
								By(
									aAt.At(c.TermAs[Nat]("m - i")),
									termwise,
									real_sum.CongruenceEverywhere.At(
										c.TermAs[Set[Nat]]("{j:num | j ≤ m - i}"),
										c.TermAs[Fun[Nat, Real]](
											"λj:num. "+
												"    (&(suc(j)) * (&1 / &factorial(suc(j)))) * "+
												"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i)"),
										c.TermAs[Fun[Nat, Real]](
											"λj:num. "+
												"    &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i)"))))
						}))
					b.Show(
						"the Euler derivative of a substitution",
						By(
							aAt.At(m),
							inner,
							noConstant,
							SubstitutionEulerDerivative.At(b.TermAs[Fun[Nat, Real]]("λj:num. &1 / &factorial(j)"), logTail, m),
							real_sum.CongruenceEverywhere.At(
								b.TermAs[Set[Nat]]("{i:num | i ≤ m}"),
								b.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    (&i * series_log_tail(i)) * "+
										"    Σ_{j∈{j:num | j ≤ m - i}} (&(suc(j)) * (&1 / &factorial(suc(j)))) * "+
										"    polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, m - i)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. (&i * series_log_tail(i)) * a(m - i)"))))
				}))
			start := arg.Have(
				"a starts at 1",
				"a(0) = &1",
				ByArith(
					aAt.At(arg.TermAs[Nat]("0")),
					num_segment.Below.At(arg.TermAs[Nat]("0")),
					real_sum.IntervalPoint.At(
						arg.TermAs[Nat]("0"),
						arg.TermAs[Fun[Nat, Real]](
							"λj:num. &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, 0)")),
					polynomial.PolynomialPowZero.Read(real_ring.CommRingOn).At(logTail),
					vec_space.BasisVectorDef.At(
						arg.TermAs[Real]("&0"),
						arg.TermAs[Real]("&1"),
						arg.TermAs[Nat]("0"),
						arg.TermAs[Nat]("0")),
					nat_arith.Factorial))
			recurrence := arg.Have(
				"so a satisfies the recurrence counted by i·L(i)",
				"series_recurrence(real_ring, a, λi:num. &i * series_log_tail(i))",
				Derive(func(b *Argument) {
					steps := b.Have(
						"at m > 0 the term i = 0 of the Euler form is 0",
						Statement{
							Binders:    "∀m:num.",
							Hypotheses: []string{"0 < m"},
							Conclusion: "monoid_pow(real_add, &0, &1, m) * a(m) = " +
								"module_sum(real_add, &0, {i:num | 0 < i ∧ i ≤ m}, λi:num. &i * series_log_tail(i) * a(m - i))",
						},
						Derive(func(c *Argument) {
							m := c.FixAs[Nat]("m")
							c.Assume()
							shorter := c.TermAs[Set[Nat]]("{i:num | 0 < i ∧ i ≤ m}")
							terms := c.TermAs[Fun[Nat, Real]]("λi:num. &i * series_log_tail(i) * a(m - i)")
							inside := c.Have(
								"the positive indices up to m are among those up to m",
								"{i:num | 0 < i ∧ i ≤ m} ⊆ {i:num | i ≤ m}",
								BySets())
							finite := c.Have(
								"so they are finitely many",
								"finite({i:num | 0 < i ∧ i ≤ m})",
								By(
									inside,
									num_segment.FiniteBelow.At(m),
									finite_set.FiniteSubset.At(shorter, c.TermAs[Set[Nat]]("{i:num | i ≤ m}"))))
							atZero := c.Have(
								"the index 0 contributes 0",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ {i:num | i ≤ m}", "i ∉ {i:num | 0 < i ∧ i ≤ m}"},
									Conclusion: "&i * series_log_tail(i) * a(m - i) = &0",
								},
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									outside := d.Assume()
									isZero := d.Have(
										"it is the index 0",
										"i = 0",
										ByArith(outside))
									d.Show(
										"where the factor i vanishes",
										ByArith(isZero))
								}))
							c.Show(
								"m ones sum to m, and the sum over 0 < i ≤ m is the one over i ≤ m",
								ByArith(
									inside,
									atZero,
									finite,
									euler.At(m),
									real_ring.AddPowOne.At(m),
									real_sum.RealModuleSum.At(terms, shorter),
									real_sum.Superset.At(shorter, c.TermAs[Set[Nat]]("{i:num | i ≤ m}"), terms)))
						}))
					noCount := b.Have(
						"the count at 0 is 0",
						"&0 * series_log_tail(0) = &0",
						ByArith())
					b.Show(
						"the recurrence holds, from a(0) = 1 and the Euler form",
						Unfold(formal_series.SeriesRecurrenceDef),
						By(start, noCount, steps, set_basic.InUniv))
				}))
			counts := arg.Have(
				"the counts of 1 + X are i·L(i) = (−1)^(i+1)",
				"∀i:num. COND(i = 0, &0, -monoid_pow(real_mul, &1, -&1, i)) = &i * series_log_tail(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"at i = 0 both sides are 0",
						func(c *Argument, atZero Fact) {
							c.Show(
								"the factor i vanishes",
								ByArith(atZero))
						})
					b.Otherwise(
						"at i > 0 the factor i cancels the denominator of L(i)",
						func(c *Argument, nonzero Fact) {
							positive := c.Have(
								"i is positive",
								"real_of_num(0) < real_of_num(i)",
								ByArith(nonzero, real_order_ring.OfNumLessThan.At(c.TermAs[Nat]("0"), i)))
							c.Show(
								"−(−1)ⁱ is (−1)^(i+1)",
								ByArith(
									nonzero,
									positive,
									SeriesLogTailDef.At(i),
									real_pow.MonoidPow.At(c.TermAs[Real]("-&1"), i),
									real_pow.Pow))
						})
				}))
			linear := arg.Have(
				"1 + X satisfies the same recurrence",
				"series_recurrence(real_ring, «1+X», λi:num. &i * series_log_tail(i))",
				By(
					formal_series.RecurrenceLinearFactor.Read(real_ring.CommRingOn).AsFact().At(
						arg.TermAs[Real]("-&1")),
					set_basic.InUniv,
					counts))
			same := arg.Have(
				"over ℝ the recurrence determines the series: a is 1 + X",
				"a = «1+X»",
				By(
					recurrence,
					linear,
					real_field.RealCharacteristicZero,
					formal_series.RecurrenceDeterminesCoefficients.Read(real_field.RealIntegralDomain).At(
						a,
						arg.TermAs[Fun[Nat, Real]]("«1+X»"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. &i * series_log_tail(i)"))))
			values := arg.Have(
				"so a(n) is 1 at degrees 0 and 1 and 0 elsewhere",
				"a(n) = COND(n = 0, &1, &0) + COND(n = 1, &1, &0)",
				same.Rw(),
				ByArith(
					vec_space.VecSubDef.At(
						arg.TermAs[Fun2[Real, Real, Real]]("real_sub"),
						arg.TermAs[Fun[Nat, Real]]("basis_vector(real_of_num(0), real_of_num(1), 0)"),
						arg.TermAs[Fun[Nat, Real]](
							"vec_scalar_mul(real_mul, -&1, basis_vector(real_of_num(0), real_of_num(1), 1))"),
						n),
					vec_space.VecScalarMulDef.At(
						arg.TermAs[Fun2[Real, Real, Real]]("real_mul"),
						arg.TermAs[Real]("-&1"),
						arg.TermAs[Fun[Nat, Real]]("basis_vector(real_of_num(0), real_of_num(1), 1)"),
						n),
					vec_space.BasisVectorDef))
			unit := arg.Have(
				"L⁰ is the unit series",
				"polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n) = COND(n = 0, &1, &0)",
				By(
					polynomial.PolynomialPowZero.Read(real_ring.CommRingOn).At(logTail),
					vec_space.BasisVectorDef.At(
						arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1"), arg.TermAs[Nat]("0"), n)))
			termwise := arg.Have(
				"the exponential tail is 1/j! less 1 at j = 0",
				"∀j:num. "+
					"    series_exp_tail(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n) = "+
					"    &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n) - "+
					"    COND(j = 0, polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n), &0)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j = 0"))
					b.When(
						"at j = 0 the tail is 0 and 1/0! is 1",
						func(c *Argument, atZero Fact) {
							c.Show(
								"both sides are 0",
								ByArith(atZero, SeriesExpTailDef.At(j), nat_arith.Factorial))
						})
					b.Otherwise(
						"past 0 the tail is 1/j!",
						func(c *Argument, nonzero Fact) {
							c.Show(
								"read the tail",
								ByArith(nonzero, SeriesExpTailDef.At(j)))
						})
				}))
			terms := arg.TermAs[Fun[Nat, Real]](
				"λj:num. &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n)")
			unitTerm := arg.TermAs[Fun[Nat, Real]](
				"λj:num. COND(j = 0, polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n), &0)")
			lessConstant := arg.Have(
				"so Σ E(j)·Lʲ is a less its constant term",
				"Σ_{j∈{j:num | j ≤ n}} series_exp_tail(j) * "+
					"polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n) = "+
					"a(n) - polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n)",
				ByArith(
					aAt.At(n),
					termwise,
					num_segment.FiniteBelow.At(n),
					real_sum.CongruenceEverywhere.At(
						arg.TermAs[Set[Nat]]("{j:num | j ≤ n}"),
						arg.TermAs[Fun[Nat, Real]](
							"λj:num. series_exp_tail(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n)"),
						arg.TermAs[Fun[Nat, Real]](
							"λj:num. "+
								"    &1 / &factorial(j) * polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, j, n) - "+
								"    COND(j = 0, polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n), &0)")),
					real_sum.Sub.At(arg.TermAs[Set[Nat]]("{j:num | j ≤ n}"), terms, unitTerm),
					real_sum.Delta.At(
						arg.TermAs[Real]("polynomial_pow(real_add, &0, real_mul, &1, series_log_tail, 0, n)"),
						arg.TermAs[Set[Nat]]("{j:num | j ≤ n}"),
						arg.TermAs[Nat]("0"))))
			arg.Show(
				"the Lagrange term is Σ E(j)·Lʲ at degree n",
				ByArith(
					lessConstant,
					values,
					unit,
					noConstant,
					LagrangeTermPowers.At(arg.TermAs[Fun[Nat, Real]]("series_exp_tail"), logTail, n)))
		}),
})}

// LogOfExpCoefficients — substituting exp(X) − 1 into log(1 + X) gives X: the
// Lagrange term of the logarithm's tail at the exponential's is 1 at degree
// 1 and 0 elsewhere. By the chain rule in Euler form, n times the term is
// Σ i·E(i)·B(n − i), where B = Σ (−1)ʲ·Eʲ, the series of the logarithm's
// derivative at E, inverts 1 + E. As i·E(i) = 1/(i − 1)! is the coefficient
// of 1 + E one degree lower, the sum is the coefficient of (1 + E)·B at
// degree n − 1: 1 at n = 1 and 0 at every other n ≥ 1. At n = 0 the term is
// L(0) = 0.
var LogOfExpCoefficients = logOfExpCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "LogOfExpCoefficients",
	Key:  "prop_c7879f22c4469c24",
	Build: family.Theorem("∀n:num. "+
		"    formal_lagrange_term(series_log_tail, series_exp_tail, n) = COND(n = 1, &1, &0)",
		func(arg *Argument, n *Expr[Nat]) {
			expTail := arg.TermAs[Fun[Nat, Real]]("series_exp_tail")
			logTail := arg.TermAs[Fun[Nat, Real]]("series_log_tail")
			_, bDef := arg.LetAs[Fun[Nat, Real]](
				"B",
				"λk:num. "+
					"    Σ_{j∈{j:num | j ≤ k}} (-&1) ^ j * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, k)")
			bAt := arg.Have(
				"B(k) is the k-th coefficient of Σ (−1)ʲ·Eʲ",
				"∀k:num. "+
					"    B(k) = "+
					"    Σ_{j∈{j:num | j ≤ k}} (-&1) ^ j * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, k)",
				By(bDef))
			noConstant := arg.Have(
				"the exponential tail has no constant term",
				"series_exp_tail(0) = &0",
				By(SeriesExpTailDef.At(arg.TermAs[Nat]("0"))))
			inverse := arg.Have(
				"B inverts 1 + E",
				"∀k:num. B(k) + Σ_{i∈{i:num | i ≤ k}} series_exp_tail(i) * B(k - i) = COND(k = 0, &1, &0)",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					inner := c.Have(
						"the inner sums are values of B",
						"∀i:num. "+
							"    series_exp_tail(i) * "+
							"    Σ_{j∈{j:num | j ≤ k - i}} (-&1) ^ j * "+
							"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, k - i) = "+
							"    series_exp_tail(i) * B(k - i)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Show(
								"read B at k − i",
								By(bAt.At(d.TermAs[Nat]("k - i"))))
						}))
					c.Show(
						"Σ (−1)ʲ·Eʲ inverts 1 + E",
						By(
							bAt.At(k),
							inner,
							noConstant,
							AlternatingPowersInverse.At(expTail, k),
							real_sum.CongruenceEverywhere.At(
								c.TermAs[Set[Nat]]("{i:num | i ≤ k}"),
								c.TermAs[Fun[Nat, Real]]("λi:num. "+
									"    series_exp_tail(i) * "+
									"    Σ_{j∈{j:num | j ≤ k - i}} (-&1) ^ j * "+
									"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, k - i)"),
								c.TermAs[Fun[Nat, Real]]("λi:num. series_exp_tail(i) * B(k - i)"))))
				}))
			logWeights := arg.Have(
				"the Euler derivative of the logarithm's tail alternates: (j + 1)·L(j + 1) = (−1)ʲ",
				"∀j:num. &(suc(j)) * series_log_tail(suc(j)) = (-&1) ^ j",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					positive := c.Have(
						"j + 1 is positive",
						"real_of_num(0) < real_of_num(suc(j))",
						ByArith(real_order_ring.OfNumLessThan.At(c.TermAs[Nat]("0"), c.TermAs[Nat]("suc(j)"))))
					c.Show(
						"(−1)ʲ⁺² is (−1)ʲ, and j + 1 cancels",
						ByArith(
							positive,
							Scaled(c.TermAs[Real]("&(suc(j))"), SeriesLogTailDef.At(c.TermAs[Nat]("suc(j)"))),
							real_pow.PowExpSucClause.At(c.TermAs[Real]("-&1"), c.TermAs[Nat]("suc(j)")),
							real_pow.PowExpSucClause.At(c.TermAs[Real]("-&1"), j)))
				}))
			euler := arg.Have(
				"the chain rule in Euler form: n times the term is Σ i·E(i)·B(n − i)",
				"&n * "+
					"(Σ_{j∈{j:num | j ≤ n}} series_log_tail(j) * "+
					"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n)) = "+
					"Σ_{i∈{i:num | i ≤ n}} (&i * series_exp_tail(i)) * B(n - i)",
				Derive(func(c *Argument) {
					inner := c.Have(
						"the derivative's coefficients are the signs (−1)ʲ",
						"∀i:num. "+
							"    (&i * series_exp_tail(i)) * "+
							"    Σ_{j∈{j:num | j ≤ n - i}} (&(suc(j)) * series_log_tail(suc(j))) * "+
							"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i) = "+
							"    (&i * series_exp_tail(i)) * B(n - i)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							termwise := d.Have(
								"term by term",
								"∀j:num. "+
									"    (&(suc(j)) * series_log_tail(suc(j))) * "+
									"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i) = "+
									"    (-&1) ^ j * polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i)",
								d.ForEach(func(j *Expr[Nat]) Action { return ByArith(logWeights.At(j)) }))
							d.Show(
								"so the inner sum is B(n − i)",
								By(
									bAt.At(d.TermAs[Nat]("n - i")),
									termwise,
									real_sum.CongruenceEverywhere.At(
										d.TermAs[Set[Nat]]("{j:num | j ≤ n - i}"),
										d.TermAs[Fun[Nat, Real]](
											"λj:num. "+
												"    (&(suc(j)) * series_log_tail(suc(j))) * "+
												"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i)"),
										d.TermAs[Fun[Nat, Real]](
											"λj:num. (-&1) ^ j * polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i)"))))
						}))
					c.Show(
						"the Euler derivative of a substitution",
						By(
							inner,
							noConstant,
							SubstitutionEulerDerivative.At(logTail, expTail, n),
							real_sum.CongruenceEverywhere.At(
								c.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
								c.TermAs[Fun[Nat, Real]](
									"λi:num. "+
										"    (&i * series_exp_tail(i)) * "+
										"    Σ_{j∈{j:num | j ≤ n - i}} (&(suc(j)) * series_log_tail(suc(j))) * "+
										"    polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n - i)"),
								c.TermAs[Fun[Nat, Real]]("λi:num. (&i * series_exp_tail(i)) * B(n - i)"))))
				}))
			powers := arg.Have(
				"the Lagrange term is Σ L(j)·Eʲ at degree n",
				"formal_lagrange_term(series_log_tail, series_exp_tail, n) = "+
					"Σ_{j∈{j:num | j ≤ n}} series_log_tail(j) * "+
					"polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n)",
				By(noConstant, LagrangeTermPowers.At(logTail, expTail, n)))
			arg.Cases(arg.TermAs[Bool]("n = 0"))
			arg.When(
				"at n = 0 the only term is L(0) = 0",
				func(c *Argument, atZero Fact) {
					vanish := c.Have(
						"every term vanishes",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ {j:num | j ≤ n}"},
							Conclusion: "series_log_tail(j) * " +
								"polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n) = " +
								"&0",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							inRange := d.Assume()
							isZero := d.Have(
								"j is 0",
								"j = 0",
								ByArith(inRange, atZero))
							d.Show(
								"and L(0) = 0",
								ByArith(isZero, SeriesLogTailDef.At(d.TermAs[Nat]("0"))))
						}))
					c.Show(
						"so the term is 0",
						ByArith(
							atZero,
							powers,
							vanish,
							real_sum.EqZero.At(
								c.TermAs[Set[Nat]]("{j:num | j ≤ n}"),
								c.TermAs[Fun[Nat, Real]](
									"λj:num. series_log_tail(j) * polynomial_pow(real_add, &0, real_mul, &1, series_exp_tail, j, n)"))))
				})
			arg.Otherwise(
				"at n ≥ 1 the sum is the coefficient of (1 + E)·B at degree n − 1",
				func(c *Argument, positive Fact) {
					terms := c.TermAs[Fun[Nat, Real]]("λi:num. (&i * series_exp_tail(i)) * B(n - i)")
					sameRange := c.Have(
						"the indices up to n are those below n + 1",
						"{i:num | i ≤ n} = {i:num | i < n + 1}",
						ByArith(set_basic.Extension))
					shorter := c.Have(
						"and those below n are those up to n − 1",
						"{i:num | i < n} = {i:num | i ≤ n - 1}",
						ByArith(positive, set_basic.Extension))
					peeled := c.Have(
						"peel off the term i = 0, which carries the factor 0",
						"Σ_{i∈{i:num | i ≤ n}} (&i * series_exp_tail(i)) * B(n - i) = "+
							"Σ_{i∈{i:num | i ≤ n - 1}} (&(suc(i)) * series_exp_tail(suc(i))) * B(n - suc(i))",
						ByArith(sameRange, shorter, real_sum.SumBelowPeelFirst.At(n, terms), nat_arith.Add1))
					shifted := c.Have(
						"i·E(i) is 1/(i − 1)!, the coefficient of 1 + E one degree lower",
						"∀i:num. "+
							"    (&(suc(i)) * series_exp_tail(suc(i))) * B(n - suc(i)) = "+
							"    COND(i = 0, B(n - 1), &0) + series_exp_tail(i) * B(n - 1 - i)",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							index := d.Have(
								"n − (i + 1) is n − 1 − i",
								"n - suc(i) = n - 1 - i",
								ByArith())
							d.Cases(d.TermAs[Bool]("i = 0"))
							d.When(
								"at i = 0 it is 1/0! = 1, and E(0) = 0",
								func(e *Argument, atZero Fact) {
									e.Show(
										"by the Euler derivative of the exponential tail",
										index.Rw(),
										ByArith(atZero, ExpTailEulerDerivative.At(i), SeriesExpTailDef.At(i), nat_arith.Factorial))
								})
							d.Otherwise(
								"past 0 it is 1/i! = E(i)",
								func(e *Argument, nonzero Fact) {
									e.Show(
										"by the Euler derivative of the exponential tail",
										index.Rw(),
										ByArith(nonzero, ExpTailEulerDerivative.At(i), SeriesExpTailDef.At(i)))
								})
						}))
					lower := c.TermAs[Set[Nat]]("{i:num | i ≤ n - 1}")
					unitTerm := c.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, B(n - 1), &0)")
					tailTerm := c.TermAs[Fun[Nat, Real]]("λi:num. series_exp_tail(i) * B(n - 1 - i)")
					product := c.Have(
						"so the sum is the coefficient of (1 + E)·B at degree n − 1",
						"Σ_{i∈{i:num | i ≤ n}} (&i * series_exp_tail(i)) * B(n - i) = "+
							"B(n - 1) + Σ_{i∈{i:num | i ≤ n - 1}} series_exp_tail(i) * B(n - 1 - i)",
						ByArith(
							peeled,
							shifted,
							num_segment.FiniteBelow.At(c.TermAs[Nat]("n - 1")),
							real_sum.CongruenceEverywhere.At(
								lower,
								c.TermAs[Fun[Nat, Real]]("λi:num. (&(suc(i)) * series_exp_tail(suc(i))) * B(n - suc(i))"),
								c.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, B(n - 1), &0) + series_exp_tail(i) * B(n - 1 - i)")),
							real_sum.Add.At(unitTerm, tailTerm, lower),
							real_sum.Delta.At(c.TermAs[Real]("B(n - 1)"), lower, c.TermAs[Nat]("0"))))
					nonzero := c.Have(
						"n is positive",
						"real_of_num(0) < real_of_num(n)",
						ByArith(positive, real_order_ring.OfNumLessThan.At(c.TermAs[Nat]("0"), n)))
					c.Show(
						"n times the term is 1 at n = 1 and 0 beyond",
						ByArith(positive, nonzero, powers, euler, product, inverse.At(c.TermAs[Nat]("n - 1"))))
				})
		}),
})}

// FormalExpLog — over the rational formal series in one variable
// exp(X) − 1 and log(1 + X) are inverse under composition in both orders.
// The rationals are a subring of ℝ holding the coefficients 1/j! and
// (−1)ʲ⁺¹/j, so each composite is the lift of the Lagrange terms of the two
// series, which are those of X. (The addition formula of the exponential,
// coefficient by coefficient, is real_pow.BinomialOverFactorial.)
var FormalExpLog = formalExpLogThm{family.Add(registry.ProofEntry{
	Name: "FormalExpLog",
	Key:  "prop_af8b3d2b80647cd5",
	Reading: "Over rational formal series exp(X)−1 and " +
		"log(1+X) are inverse under composition in both orders.",
	Build: family.Theorem(
		"∀n:num. "+
			"    formal_lagrange_term(series_exp_tail, series_log_tail, n) = COND(n = 1, &1, &0) ∧ "+
			"    formal_lagrange_term(series_log_tail, series_exp_tail, n) = COND(n = 1, &1, &0) ∧ "+
			"    formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
			"        {0}, "+
			"        {0}, "+
			"        rational_series_lift(series_exp_tail), "+
			"        λj:num. rational_series_lift(series_log_tail)) = "+
			"    polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0) ∧ "+
			"    formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
			"        {0}, "+
			"        {0}, "+
			"        rational_series_lift(series_log_tail), "+
			"        λj:num. rational_series_lift(series_exp_tail)) = "+
			"    polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0)",
		func(arg *Argument, n *Expr[Nat]) {
			rationals := arg.TermAs[Set[Real]]("rational_image(real_field_ops)")
			expTail := arg.TermAs[Fun[Nat, Real]]("series_exp_tail")
			logTail := arg.TermAs[Fun[Nat, Real]]("series_log_tail")
			ring := arg.Have(
				"the rationals are a subring of ℝ: the rational image is a subfield of ℝ",
				"comm_ring_on(restrict_ring(real_ring, rational_image(real_field_ops)))",
				By(
					real_field.RealFieldRing,
					real_field.RealCharacteristicZero,
					rational_image.RationalEmbedding.Read(real_field.FieldOn),
					field.SubfieldCommRing.Read(real_field.FieldOn).At(rationals)))
			expRational := arg.Have(
				"the coefficients 0 and 1/j! of exp(X) − 1 are rational",
				"∀j:num. series_exp_tail(j) ∈ rational_image(real_field_ops)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"a quotient of naturals is rational",
						By(
							rational_image.RealRationalImage.At(b.TermAs[Real]("series_exp_tail(j)")),
							SeriesExpTailDef.At(j),
							rational.OfNumRational,
							rational.RationalDiv.At(b.TermAs[Real]("real_of_num(1)"), b.TermAs[Real]("&factorial(j)"))))
				}))
			logRational := arg.Have(
				"the coefficients 0 and (−1)ʲ⁺¹/j of log(1 + X) are rational",
				"∀j:num. series_log_tail(j) ∈ rational_image(real_field_ops)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					sign := b.TermAs[Real]("(-&1) ^ suc(j)")
					unit := b.Have(
						"the sign (−1)ʲ⁺¹ has absolute value 1",
						"|(-&1) ^ suc(j)| = &1",
						ByArith(real_pow.AbsPow, real_pow.OnePow))
					signRational := b.Have(
						"so it is an integer, and rational",
						"rational((-&1) ^ suc(j))",
						By(unit, rational.IntegerRational.At(sign), real_int.IntegerDef.At(sign)))
					b.Show(
						"a sign over a natural is rational",
						By(
							signRational,
							rational_image.RealRationalImage.At(b.TermAs[Real]("series_log_tail(j)")),
							SeriesLogTailDef.At(j),
							rational.OfNumRational,
							rational.RationalDiv.At(sign, b.TermAs[Real]("&j"))))
				}))
			expZero := arg.Have(
				"exp(X) − 1 has no constant term",
				"series_exp_tail(0) = &0",
				By(SeriesExpTailDef.At(arg.TermAs[Nat]("0"))))
			logZero := arg.Have(
				"log(1 + X) has no constant term",
				"series_log_tail(0) = &0",
				By(SeriesLogTailDef.At(arg.TermAs[Nat]("0"))))
			variable := arg.Have(
				"X is the lift of the sequence 1 at degree 1 and 0 elsewhere",
				"rational_series_lift(λn:num. COND(n = 1, real_of_num(1), real_of_num(0))) = "+
					"polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0)",
				By(liftVar.At(rationals)))
			expOfLog := arg.Have(
				"the Lagrange terms of exp(X) − 1 at log(1 + X) are those of X",
				"(λn:num. formal_lagrange_term(series_exp_tail, series_log_tail, n)) = "+
					"(λn:num. COND(n = 1, real_of_num(1), real_of_num(0)))",
				Funext(),
				By(ExpOfLogCoefficients))
			logOfExp := arg.Have(
				"the Lagrange terms of log(1 + X) at exp(X) − 1 are those of X",
				"(λn:num. formal_lagrange_term(series_log_tail, series_exp_tail, n)) = "+
					"(λn:num. COND(n = 1, real_of_num(1), real_of_num(0)))",
				Funext(),
				By(LogOfExpCoefficients))
			expLog := arg.Have(
				"so exp(log(1 + X)) − 1 is X",
				"formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
					"    {0}, "+
					"    {0}, "+
					"    rational_series_lift(series_exp_tail), "+
					"    λj:num. rational_series_lift(series_log_tail)) = "+
					"polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0)",
				By(
					ring,
					expRational,
					logRational,
					logZero,
					expOfLog,
					variable,
					ComposeLiftLagrange.At(rationals, expTail, logTail)))
			logExp := arg.Have(
				"and log(1 + (exp(X) − 1)) is X",
				"formal_compose(restrict_ring(real_ring, rational_image(real_field_ops)), "+
					"    {0}, "+
					"    {0}, "+
					"    rational_series_lift(series_log_tail), "+
					"    λj:num. rational_series_lift(series_exp_tail)) = "+
					"polynomial_algebra_var(restrict_ring(real_ring, rational_image(real_field_ops)), 0)",
				By(
					ring,
					expRational,
					logRational,
					expZero,
					logOfExp,
					variable,
					ComposeLiftLagrange.At(rationals, logTail, expTail)))
			arg.Show(
				"the four statements together",
				By(ExpOfLogCoefficients.At(n), LogOfExpCoefficients.At(n), expLog, logExp))
		}),
})}
