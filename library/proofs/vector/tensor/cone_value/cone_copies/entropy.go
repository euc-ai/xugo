// entropy.go — the entropy of a value f on a context read through the shares of the assignments:
// the share of an assignment is the proportion of the assignments with its value of f; the entropy
// is the mean over the assignments of minus the logarithm of the share, so it is not negative, and
// the mean of the exponential of a small multiple of that logarithm stays below the exponential of
// the multiple of the entropy.

package cone_copies

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeValueShareBounds — among finitely many assignments, the share of an
// assignment z, the proportion of the assignments with the value f(z), is
// positive and at most 1, so minus its logarithm is not negative: z has its
// own value, and no more assignments have it than there are.
var ConeValueShareBounds = coneValueShareBoundsThm{family.Add(registry.ProofEntry{
	Name: "ConeValueShareBounds",
	Key:  "prop_235744bd50b775b0",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀f:((num → num) → num). ∀z:(num → num).",
		Hypotheses: []string{"finite(cone_assignments(C))", "z ∈ cone_assignments(C)"},
		Conclusion: "&0 < «share»(z) ∧ «share»(z) ≤ &1 ∧ &0 ≤ -log(«share»(z))",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
			{Name: "alike", Text: "{y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		z *Arrow[Nat, Nat],
		finiteC, inC Fact,
	) {
		all := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		alike := a.TermAs[Set[Fun[Nat, Nat]]]("«alike»")
		among := a.Have(
			"the assignments with the value of z are finitely many assignments of C, z one of them",
			"finite(«alike») ∧ z ∈ «alike» ∧ «alike» ⊆ cone_assignments(C)",
			BySets(
				finiteC,
				inC,
				finite_set.FiniteRestrict.At(all, a.TermAs[Set[Fun[Nat, Nat]]]("λy:(num → num). f(y) = f(z)"))))
		counts := a.Have(
			"so their number is not zero and at most the number of the assignments",
			"card(«alike») ≠ 0 ∧ card(«alike») ≤ card(cone_assignments(C))",
			BySets(finiteC, among, cardinality.CardEqZero.At(alike), cardinality.CardSubset.At(alike, all)))
		atLeastOne := a.Have(
			"it is at least one",
			"1 ≤ card(«alike»)",
			ByArith(counts))
		asReals := a.Have(
			"as real numbers, the two counts are positive and the first at most the second",
			"&0 < &card(«alike») ∧ "+
				"&card(«alike») ≤ &card(cone_assignments(C)) ∧ "+
				"&0 < &card(cone_assignments(C))",
			ByArith(atLeastOne, counts))
		bounds := a.Have(
			"so their quotient, the share of z, is positive and at most 1",
			"&0 < «share»(z) ∧ «share»(z) ≤ &1",
			ByArith(asReals))
		a.Show(
			"and its logarithm is at most log 1 = 0",
			ByArith(
				bounds,
				real_exp_log.LogLessIff.At(a.TermAs[Real]("&1"), a.TermAs[Real]("«share»(z)")),
				real_exp_log.LogOne))
	}),
})}

// ConeEntropyMean — the entropy of f, times the number of assignments, is the
// sum over the assignments of minus the logarithm of the share: grouped by the
// values of f, the assignments with one value have one share and contribute
// their number times minus its logarithm, which is the number of assignments
// times the term of the entropy at that value.
var ConeEntropyMean = coneEntropyMeanThm{family.Add(registry.ProofEntry{
	Name: "ConeEntropyMean",
	Key:  "prop_4cd52e5d3006a901",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀f:((num → num) → num).",
		Hypotheses: []string{"finite(cone_assignments(C))", "cone_assignments(C) ≠ ∅"},
		Conclusion: "&card(cone_assignments(C)) * cone_entropy(C, f) = " +
			"Σ_{z∈cone_assignments(C)} -log(«share»(z))",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
			{Name: "valued", Text: "λc:num. {x:num → num | x ∈ cone_assignments(C) ∧ f(x) = c}"},
			{Name: "term", Text: "λc:num. " +
				"    &card(«valued»(c)) / " +
				"    &card(cone_assignments(C)) * " +
				"    log(&card(«valued»(c)) / &card(cone_assignments(C)))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		finiteC, nonempty Fact,
	) {
		all := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		values := a.TermAs[Set[Nat]]("image(f, cone_assignments(C))")
		atLeastOne := a.Have(
			"there is at least one assignment",
			"1 ≤ card(cone_assignments(C))",
			ByArith(finiteC, nonempty, cardinality.CardEqZero.At(all)))
		byValue := a.Have(
			"the assignments with the value c have one share, "+
				"and contribute their number times minus its logarithm",
			"∀c:num. "+
				"    Σ_{z∈«valued»(c)} -log(«share»(z)) = "+
				"    &card(«valued»(c)) * -log(&card(«valued»(c)) / &card(cone_assignments(C)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				constant := b.Have(
					"an assignment with the value c has the share of c",
					Statement{
						Binders:    "∀z:(num → num).",
						Hypotheses: []string{"z ∈ «valued»(c)"},
						Conclusion: "-log(«share»(z)) = -log(&card(«valued»(c)) / &card(cone_assignments(C)))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Nat]]()
						hasValue := d.Assume()
						value := d.Have(
							"its value is c",
							"f(z) = c",
							BySets(hasValue))
						d.Show(
							"so the assignments with its value are those with the value c",
							value.Rw(),
							Basic())
					}))
				b.Show(
					"and a constant summand sums to its multiple by the number of terms",
					By(
						constant,
						finiteC,
						finite_set.FiniteRestrict.At(all, b.TermAs[Set[Fun[Nat, Nat]]]("λx:(num → num). f(x) = c")),
						real_sum.Congruence.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("«valued»(c)"),
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). -log(«share»(z))"),
							b.TermAs[Fun[Fun[Nat, Nat], Real]](
								"λz:(num → num). -log(&card(«valued»(c)) / &card(cone_assignments(C)))")),
						real_sum.Const.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("«valued»(c)"),
							b.TermAs[Real]("-log(&card(«valued»(c)) / &card(cone_assignments(C)))"))))
			}))
		regrouped := a.Have(
			"the sum over the assignments, grouped by the values of f",
			"Σ_{z∈cone_assignments(C)} -log(«share»(z)) = "+
				"Σ_{c∈image(f, cone_assignments(C))} Σ_{z∈«valued»(c)} -log(«share»(z))",
			By(
				finiteC,
				real_sum.Fibres.At(all, f, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). -log(«share»(z))"))))
		scaled := a.Have(
			"the number of assignments times a term of the entropy is "+
				"the number with that value times the logarithm of their share",
			"∀c:num. "+
				"    &card(cone_assignments(C)) * -«term»(c) = "+
				"    &card(«valued»(c)) * -log(&card(«valued»(c)) / &card(cone_assignments(C)))",
			ByArith(atLeastOne))
		entropy := a.Have(
			"the entropy, times the number of assignments, as a sum over the values of f",
			"&card(cone_assignments(C)) * cone_entropy(C, f) = "+
				"Σ_{c∈image(f, cone_assignments(C))} &card(cone_assignments(C)) * -«term»(c)",
			By(
				ConeEntropyDef.At(C, f),
				real_sum.Neg.At(a.TermAs[Fun[Nat, Real]]("λc:num. «term»(c)"), values),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("&card(cone_assignments(C))"),
					a.TermAs[Fun[Nat, Real]]("λc:num. -«term»(c)"),
					values)))
		termwise := a.Have(
			"each of its terms is the sum over the assignments with that value",
			"∀c:num. &card(cone_assignments(C)) * -«term»(c) = Σ_{z∈«valued»(c)} -log(«share»(z))",
			By(scaled, byValue))
		summed := a.Have(
			"so the two sums over the values agree",
			"Σ_{c∈image(f, cone_assignments(C))} &card(cone_assignments(C)) * -«term»(c) = "+
				"Σ_{c∈image(f, cone_assignments(C))} Σ_{z∈«valued»(c)} -log(«share»(z))",
			By(termwise, real_sum.CongruenceEverywhere))
		a.Show(
			"and the second is the sum over the assignments",
			By(entropy, regrouped, summed))
	}),
})}

// ConeEntropyNonneg — the entropy of a value on a context with finitely many
// assignments, at least one, is not negative: the number of assignments, which is positive,
// times the entropy is a sum of the numbers minus the logarithm of a share,
// none of them negative.
var ConeEntropyNonneg = coneEntropyNonnegThm{family.Add(registry.ProofEntry{
	Name: "ConeEntropyNonneg",
	Key:  "prop_daa353bc112fb542",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀f:((num → num) → num).",
		Hypotheses: []string{"finite(cone_assignments(C))", "cone_assignments(C) ≠ ∅"},
		Conclusion: "&0 ≤ cone_entropy(C, f)",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		finiteC, nonempty Fact,
	) {
		all := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		mean := a.Have(
			"the number of assignments times the entropy is the sum of minus the logarithms of the shares",
			"&card(cone_assignments(C)) * cone_entropy(C, f) = Σ_{z∈cone_assignments(C)} -log(«share»(z))",
			By(finiteC, nonempty, At(ConeEntropyMean, C, f)))
		terms := a.Have(
			"no term of the sum is negative",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ &0 ≤ -log(«share»(z))",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]()
				inC := b.Assume()
				b.Show(
					"a share is at most 1",
					By(finiteC, inC, At(ConeValueShareBounds, C, f, z)))
			}))
		total := a.Have(
			"so neither is the sum",
			"&0 ≤ Σ_{z∈cone_assignments(C)} -log(«share»(z))",
			By(
				terms,
				real_sum.Nonneg.At(all, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). -log(«share»(z))"))))
		atLeastOne := a.Have(
			"there is at least one assignment",
			"1 ≤ card(cone_assignments(C))",
			ByArith(finiteC, nonempty, cardinality.CardEqZero.At(all)))
		a.Show(
			"and a positive number times the entropy is not negative",
			ByArith(atLeastOne, mean, total))
	}),
})}

// ConeEntropyExponentialMoment — for ε > 0 there are a rate t > 0 and a margin
// c > 0 such that the sum over the assignments of exp(t · ℓ), ℓ minus the
// logarithm of the share, is at most the number of assignments times
// exp(t · (H + ε) − c), H the entropy: with t small enough that t · ℓ ≤ 1 on
// the assignments, exp(t · ℓ) ≤ 1 + t · ℓ + t² · ℓ², so the mean of exp(t · ℓ)
// is at most 1 + t · H + t² · V, V the mean of ℓ², which is at most
// 1 + t · H + t · ε / 2 once t · V ≤ ε / 2, hence at most
// exp(t · H + t · ε / 2); the margin is c = t · ε / 2.
var ConeEntropyExponentialMoment = coneEntropyExponentialMomentThm{family.Add(registry.ProofEntry{
	Name: "ConeEntropyExponentialMoment",
	Key:  "prop_573fc94084e23f0e",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀f:((num → num) → num). ∀ε:real.",
		Hypotheses: []string{
			"finite(cone_assignments(C))",
			"cone_assignments(C) ≠ ∅",
			"&0 < ε",
		},
		Conclusion: "∃t c:real. " +
			"    &0 < t ∧ " +
			"    &0 < c ∧ " +
			"    Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z))) ≤ " +
			"    &card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - c)",
		Abbrev: Abbrev{
			{Name: "share", Text: "λz:(num → num). " +
				"    &card({y:num → num | y ∈ cone_assignments(C) ∧ f(y) = f(z)}) / &card(cone_assignments(C))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		ε *Expr[Real],
		finiteC, nonempty, positive Fact,
	) {
		all := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		length := a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). -log(«share»(z))")
		lengths := a.Have(
			"the lengths, minus the logarithms of the shares, are not negative",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ &0 ≤ -log(«share»(z))",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]()
				inC := b.Assume()
				b.Show(
					"a share is at most 1",
					By(finiteC, inC, At(ConeValueShareBounds, C, f, z)))
			}))
		L, total := a.LetAs[Real]("L", "Σ_{z∈cone_assignments(C)} -log(«share»(z))")
		_, squares := a.LetAs[Real]("Q", "Σ_{z∈cone_assignments(C)} (-log(«share»(z))) ^ 2")
		totalSign := a.Have(
			"the total L of the lengths is not negative",
			"&0 ≤ L",
			By(lengths, total, real_sum.Nonneg.At(all, length)))
		squaresSign := a.Have(
			"nor is the total Q of their squares",
			"&0 ≤ Q",
			By(
				squares,
				real_sum.Nonneg.At(
					all, a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). (-log(«share»(z))) ^ 2")),
				real_pow.PowTwoNonneg))
		within := a.Have(
			"the lengths sum to at most L, being L",
			"Σ_{z∈cone_assignments(C)} -log(«share»(z)) ≤ L",
			ByArith(total))
		bounded := a.Have(
			"so each length is at most L",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ -log(«share»(z)) ≤ L",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]()
				inC := b.Assume()
				b.Show(
					"a term of a sum of nonnegative terms is at most the sum",
					By(lengths, within, inC, finiteC, real_sum.TermBound.At(all, length, L, z)))
			}))
		_, denominator := a.LetAs[Real]("W", "ε + ε * L + &2 * Q")
		denominatorSign := a.Have(
			"W is positive",
			"&0 < W",
			ByArith(denominator, totalSign, squaresSign, positive))
		t, rate := a.ObtainAs[Real](
			"a rate t, the quotient ε / W, that keeps t · L at most 1 and t · Q at most ε / 2",
			"∃t:real. &0 < t ∧ t * L ≤ &1 ∧ t * Q ≤ ε / &2",
			Witness(a.TermAs[Real]("ε / W")),
			ByArith(denominator, totalSign, squaresSign, denominatorSign, positive))
		quadratic := a.Have(
			"each exponential is below its quadratic polynomial",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(C)"},
				Conclusion: "exp(t * -log(«share»(z))) ≤ " +
					"&1 + t * -log(«share»(z)) + t ^ 2 * (-log(«share»(z))) ^ 2",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]()
				inC := b.Assume()
				exponent := b.Have(
					"the exponent lies between 0 and t · L, which is at most 1",
					"&0 ≤ t * -log(«share»(z)) ∧ t * -log(«share»(z)) ≤ &1",
					ByArith(bounded.At(z), lengths.At(z), inC, rate))
				small := b.Have(
					"so its absolute value is at most 1",
					"|t * -log(«share»(z))| ≤ &1",
					ByArith(exponent))
				b.Show(
					"where the exponential is within the square of the exponent of its linear part",
					ByArith(small, real_exp_log.ExpQuadraticBound.At(b.TermAs[Real]("t * -log(«share»(z))"))))
			}))
		below := a.Have(
			"so the sum of the exponentials is below the sum of the polynomials",
			"Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z))) ≤ "+
				"Σ_{z∈cone_assignments(C)} (&1 + t * -log(«share»(z)) + t ^ 2 * (-log(«share»(z))) ^ 2)",
			By(
				quadratic,
				finiteC,
				real_sum.Monotone.At(
					all,
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). exp(t * -log(«share»(z)))"),
					a.TermAs[Fun[Fun[Nat, Nat], Real]](
						"λz:(num → num). &1 + t * -log(«share»(z)) + t ^ 2 * (-log(«share»(z))) ^ 2"))))
		closedForm := a.Have(
			"which is the number of assignments, t times L and t² times Q",
			"Σ_{z∈cone_assignments(C)} (&1 + t * -log(«share»(z)) + t ^ 2 * (-log(«share»(z))) ^ 2) = "+
				"&card(cone_assignments(C)) + t * L + t ^ 2 * Q",
			ByArith(
				total,
				squares,
				finiteC,
				real_sum.Add.At(
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). &1 + t * -log(«share»(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). t ^ 2 * (-log(«share»(z))) ^ 2"),
					all),
				real_sum.Add.At(
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). &1"),
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). t * -log(«share»(z))"),
					all),
				real_sum.CardAsSum.At(all),
				real_sum.ScalarLeft.At(t, length, all),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("t ^ 2"),
					a.TermAs[Fun[Fun[Nat, Nat], Real]]("λz:(num → num). (-log(«share»(z))) ^ 2"),
					all)))
		atLeastOne := a.Have(
			"there is at least one assignment",
			"1 ≤ card(cone_assignments(C))",
			ByArith(finiteC, nonempty, cardinality.CardEqZero.At(all)))
		mean := a.Have(
			"L is the number of assignments times the entropy",
			"L = &card(cone_assignments(C)) * cone_entropy(C, f)",
			ByArith(total, finiteC, nonempty, At(ConeEntropyMean, C, f)))
		squareTerm := a.Have(
			"t² · Q is at most t · ε / 2",
			"t ^ 2 * Q ≤ t * (ε / &2)",
			ByArith(rate))
		spread := a.Have(
			"which is at most its multiple by the number of assignments",
			"t * (ε / &2) ≤ &card(cone_assignments(C)) * (t * (ε / &2))",
			Derive(func(b *Argument) {
				signs := b.Have(
					"t · ε / 2 is not negative, and there is at least one assignment",
					"&0 ≤ t * (ε / &2) ∧ &1 ≤ &card(cone_assignments(C))",
					ByArith(atLeastOne, positive, rate))
				b.Show(
					"a nonnegative number is at most its multiple by a number that is at least 1",
					ByArith(signs))
			}))
		tangent := a.Have(
			"the exponential lies above its tangent at 0, here times the number of assignments",
			"&card(cone_assignments(C)) * (&1 + (t * (cone_entropy(C, f) + ε) - t * ε / &2)) ≤ "+
				"&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - t * ε / &2)",
			ByArith(
				atLeastOne,
				real_exp_log.ExpTangent.At(a.TermAs[Real]("t * (cone_entropy(C, f) + ε) - t * ε / &2"))))
		estimate := a.Have(
			"so the sum of the exponentials is at most the number of "+
				"assignments times the exponential of t · (H + ε) − t · ε / 2",
			"Σ_{z∈cone_assignments(C)} exp(t * -log(«share»(z))) ≤ "+
				"&card(cone_assignments(C)) * exp(t * (cone_entropy(C, f) + ε) - t * ε / &2)",
			ByArith(mean, closedForm, spread, tangent, squareTerm, below))
		a.Take(t)
		a.Take(a.TermAs[Real]("t * ε / &2"))
		a.Show(
			"with the positive margin c = t · ε / 2",
			ByArith(estimate, positive, rate))
	}),
})}
