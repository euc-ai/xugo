// recurrence.go — reciprocal products and the recurrences of their
// coefficients: their recursion and that of the power sums, convolution by a
// linear factor and its geometric inverse, the inverse of the denominator
// (1 − T)(1 − qT), and the counting sequences of a finite reciprocal product and
// of its quotient by that denominator, read from the recurrence calculus of
// formal_series at the ring ℂ.

package finite_spectrum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ReciprocalProductClauses — the empty reciprocal product is one, and adding
// the next reciprocal root multiplies it by its linear factor: the convolution
// factors commute, so finite-set recursion applies to the indexed spectrum.
var ReciprocalProductClauses = reciprocalProductClausesThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalProductClauses",
	Key:  "prop_17b55166e5f089f9",
	Build: family.Theorem(
		"∀s:num. ∀a:(num → complex). "+
			"    reciprocal_product(0, a) = basis_vector(0) ∧ "+
			"    reciprocal_product(suc(s), a) = "+
			"    polynomial_mul(«linearFactor»(a(s)), reciprocal_product(s, a))",
		func(arg *Argument, s *Expr[Nat], a *Arrow[Nat, Complex]) {
			step := arg.TermAs[Fun2[Nat, Fun[Nat, Complex], Fun[Nat, Complex]]](
				"λi:num. λP:(num → complex). polynomial_mul(«linearFactor»(a(i)), P)")
			unit := arg.TermAs[Fun[Nat, Complex]]("basis_vector(0)")
			commute := arg.Have(
				"multiplication by two indexed factors commutes",
				Statement{
					Binders:    "∀x y:num. ∀P:(num → complex).",
					Hypotheses: []string{"x ≠ y"},
					Conclusion: "polynomial_mul(«linearFactor»(a(x)), polynomial_mul(«linearFactor»(a(y)), P)) = " +
						"polynomial_mul(«linearFactor»(a(y)), polynomial_mul(«linearFactor»(a(x)), P))",
				},
				By(
					set_basic.InUniv.Inst[Complex](),
					polynomial.PolynomialMulLeftComm.Read(complex_field.CommRingOn)))
			arg.Do(SplitConj(
				Case(
					"the empty spectrum contributes the multiplicative identity",
					Simp(Fwd(ReciprocalProductDef), Fwd(num_segment.BelowStrictClauses)),
					By(commute, cardinality.FiniteRecursion.At(step, unit))),
				Case(
					"the next reciprocal root contributes its linear factor",
					Simp(Fwd(ReciprocalProductDef), Fwd(num_segment.BelowStrictClauses)),
					By(
						Normalized,
						commute,
						cardinality.FiniteRecursion.At(step, unit),
						num_segment.FiniteBelowStrict.At(s),
						nat_order.LessThanIrrefl.At(s))),
			))
		}),
})}

// ReciprocalProductCongruence — reciprocal products depend only on their
// listed prefix: induction on its length compares the last factors.
var ReciprocalProductCongruence = reciprocalProductCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalProductCongruence",
	Key:  "prop_b1ce946e8150e2b6",
	Build: family.Theorem(Statement{
		Binders:    "∀s:num. ∀a b:(num → complex).",
		Hypotheses: []string{"∀i:num. i < s ⇒ a(i) = b(i)"},
		Conclusion: "reciprocal_product(s, a) = reciprocal_product(s, b)",
	}, func(arg *Argument, s *Expr[Nat], a, b *Arrow[Nat, Complex]) {
		arg.Induct(s)
		arg.Base(
			"both empty products are the unit",
			Simp(Fwd(ReciprocalProductClauses)),
			Basic())
		arg.Step(
			"equal prefixes and equal last factors give equal products",
			func(step *Argument, ih Fact) {
				agree := step.Assume()
				prefix := step.Have(
					"agreement on the longer prefix includes its last entry",
					"(∀i:num. i < s ⇒ a(i) = b(i)) ∧ a(s) = b(s)",
					ByArith(agree))
				step.Show(
					"apply the product recursion to the equal factors",
					Simp(Fwd(ReciprocalProductClauses)),
					By(Normalized, ih, prefix))
			})
	}),
})}

// PowerSumClauses — the empty spectrum has zero power sums, and the next
// indexed reciprocal root adds its power: the finite prefix-sum recursion retains
// every index, including repetitions among the reciprocal roots.
var PowerSumClauses = powerSumClausesThm{family.Add(registry.ProofEntry{
	Name: "PowerSumClauses",
	Key:  "prop_551ae2d9e5e9696b",
	Build: family.Theorem(
		"∀s m:num. ∀a:(num → complex). "+
			"    finite_power_sum(0, a, m) = &0 ∧ "+
			"    finite_power_sum(suc(s), a, m) = finite_power_sum(s, a, m) + a(s) ^ m",
		func(arg *Argument, s, m *Expr[Nat], a *Arrow[Nat, Complex]) {
			arg.Do(Simp(Fwd(PowerSumDef)))
			powers := arg.TermAs[Fun[Nat, Complex]]("λi:num. a(i) ^ m")
			arg.Show(
				"the prefix sum starts at zero and adds the last indexed power",
				By(
					set_basic.InUniv.Inst[Complex](),
					finite_sum.ModuleSumBelowClauses.Read(
						comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)).At(
						powers)))
		}),
})}

// LinearFactorBinomial — the reciprocal linear factor at r is the binomial
// 1 − rT of the polynomial chapter: both are one at 0, minus r at 1 and zero
// beyond.
var LinearFactorBinomial = linearFactorBinomialThm{family.Add(registry.ProofEntry{
	Name: "LinearFactorBinomial",
	Key:  "prop_7db5de5d51fcc35e",
	Build: family.Theorem(
		"∀r:complex. «linearFactor»(r) = basis_vector(0) - r • basis_vector(1)",
		func(arg *Argument, r *Expr[Complex]) {
			arg.Do(Simp(
				Fwd(vec_space.VecSubDef),
				Fwd(vec_space.VecScalarMulDef),
				Fwd(vec_space.BasisVectorDef)), Funext())
			arg.FixAs[Nat]("j")
			notZero := arg.Unless(
				arg.TermAs[Bool]("j = 0"),
				"both constant coefficients are one, the variable term vanishing at zero",
				Given(func(arg *Argument, isZero Fact) {
					arg.Do(ByArith(isZero))
				}))
			notOne := arg.Unless(
				arg.TermAs[Bool]("j = 1"),
				"both linear coefficients are minus r, the constant term vanishing at one",
				Given(func(arg *Argument, isOne Fact) {
					arg.Do(ByArith(notZero, isOne))
				}))
			arg.Show(
				"all higher coefficients vanish",
				ByArith(notZero, notOne))
		}),
})}

// ReciprocalLinearConvolution — multiplication by the reciprocal linear factor
// 1 − rT takes a coefficient p(n) to p(n) − r·p(n − 1), the second term absent
// at n = 0: the factor is the binomial 1 − rT of the polynomial chapter.
var ReciprocalLinearConvolution = reciprocalLinearConvolutionThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalLinearConvolution",
	Key:  "prop_9aa0c460ab00e5e4",
	Build: family.Theorem(
		"∀r:complex. ∀p:(num → complex). ∀n:num. "+
			"    polynomial_mul(«linearFactor»(r), p, n) = p(n) + COND(1 ≤ n, -(r * p(n - 1)), &0)",
		func(arg *Argument, r *Expr[Complex], p *Arrow[Nat, Complex], n *Expr[Nat]) {
			arg.Show(
				"the factor is the binomial 1 − rT, whose convolution is read at degree one",
				Simp(Fwd(LinearFactorBinomial)),
				By(
					set_basic.InUniv.Inst[Complex](),
					polynomial.BinomialConvolution.Read(complex_field.CommRingOn).AsFact().At(
						r, arg.TermAs[Nat]("1"), n, p)))
		}),
})}

// ReciprocalLinearRecurrence — a reciprocal linear factor has the negative
// powers of its reciprocal root as its counting sequence, past the zero at
// n = 0: the factor is the binomial 1 − rT, whose counting sequence that is over
// every commutative ring.
var ReciprocalLinearRecurrence = reciprocalLinearRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalLinearRecurrence",
	Key:  "prop_f56b03100665851",
	Build: family.Theorem(
		"∀r:complex. series_recurrence(complex_ring, «linearFactor»(r), «linearCounts»(r))",
		func(arg *Argument, r *Expr[Complex]) {
			arg.Show(
				"the factor is the binomial 1 − rT, which has the negative powers of r as its counts",
				Simp(Fwd(LinearFactorBinomial)),
				By(
					set_basic.InUniv.Inst[Complex](),
					formal_series.RecurrenceLinearFactor.Read(complex_field.CommRingOn).AsFact().At(r)))
		}),
})}

// ReciprocalProductRecurrence — adjoining a reciprocal root adds its negative
// powers to the counting sequence; induction starts with the unit, whose
// counting sequence is zero.
var ReciprocalProductRecurrence = reciprocalProductRecurrenceThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalProductRecurrence",
	Key:  "prop_91312c6bd89772d9",
	Build: family.Sections(
		"∀s:num. ∀a:(num → complex). "+
			"    series_recurrence(complex_ring, reciprocal_product(s, a), «spectrumCounts»(s, a))",
		func(ctx *Script, headline string) *GoalStackNode {
			emptyCounts := ctx.Lemma("∀a:(num → complex). "+
				"    «spectrumCounts»(0, a) = (λn:num. complex_of_real(&0))", func(
				arg *Argument,
				a *Arrow[Nat, Complex],
			) {
				arg.Do(Simp(Fwd(PowerSumClauses)), Funext())
				arg.FixAs[Nat]("n")
				arg.Cases(arg.TermAs[Bool]("n = 0"))
				arg.When(
					"the constant term is zero",
					func(arg *Argument, isZero Fact) {
						arg.Do(ByArith(isZero))
					})
				arg.Otherwise(
					"a positive term is the negative empty sum, which is zero",
					func(arg *Argument, nonzero Fact) {
						arg.Do(ByArith(nonzero))
					})
			})
			nextCounts := ctx.Lemma("∀s:num. ∀a:(num → complex). "+
				"    (λn:num. «linearCounts»(a(s), n) + «spectrumCounts»(s, a, n)) = "+
				"    «spectrumCounts»(suc(s), a)", func(
				arg *Argument,
				s *Expr[Nat],
				a *Arrow[Nat, Complex],
			) {
				arg.Do(Simp(Fwd(PowerSumClauses)), Funext())
				arg.FixAs[Nat]("n")
				arg.Cases(arg.TermAs[Bool]("n = 0"))
				arg.When(
					"the constant terms add to zero",
					func(arg *Argument, isZero Fact) {
						arg.Do(ByArith(isZero))
					})
				arg.Otherwise(
					"negation distributes across the power-sum step, adding the next power",
					func(arg *Argument, nonzero Fact) {
						arg.Do(ByArith(nonzero))
					})
			})
			return ctx.Theorem(headline, func(arg *Argument, s *Expr[Nat], a *Arrow[Nat, Complex]) {
				arg.Induct(s)
				arg.Base(
					"the empty product is the unit with the zero counting sequence",
					Simp(Fwd(ReciprocalProductClauses), Fwd(emptyCounts)),
					By(formal_series.RecurrenceUnit.Read(complex_field.CommRingOn)))
				arg.Step(
					"adjoin the next reciprocal linear factor",
					func(arg *Argument, ih Fact) {
						countStep := arg.Have(
							"the new factor adds its counting sequence of negative powers",
							"(λn:num. «linearCounts»(a(s), n) + «spectrumCounts»(s, a, n)) = «spectrumCounts»(suc(s), a)",
							By(At(nextCounts, s, a)))
						arg.Do(countStep.RwRev(), Simp(Fwd(ReciprocalProductClauses)))
						arg.Show(
							"the product rule adds the two counting sequences",
							By(
								ih,
								ReciprocalLinearRecurrence.At(arg.TermAs[Complex]("a(s)")),
								formal_series.RecurrenceProduct.Read(complex_field.CommRingOn)))
					})
			})
		}),
})}
