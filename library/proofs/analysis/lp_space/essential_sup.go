// essential_sup.go — the essential supremum of a function: the least of its
// essential bounds, attained almost everywhere when it is finite, and zero
// exactly for the functions that vanish almost everywhere.

package lp_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/registry"
)

// EssentialSupLeast — the essential supremum of f is at most every
// nonnegative C that bounds |f| almost everywhere: such a C is one of the
// essential bounds whose infimum the essential supremum is.
var EssentialSupLeast = essentialSupLeastThm{family.Add(registry.ProofEntry{
	Name: "EssentialSupLeast",
	Key:  "prop_1da0b0530862384",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀f:(A → complex). " +
			"∀C:real.",
		Hypotheses: []string{"&0 ≤ C", "measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ C)"},
		Conclusion: "essential_sup(Ω, S, μ, f) ≤ extended_of_real(C)",
		Abbrev: Abbrev{
			{Name: "bounds", Text: "{r:extended_nonneg_real | " +
				"    ∃D:real. &0 ≤ D ∧ r = extended_of_real(D) ∧ measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ D)}"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		C *Expr[Real],
		nonneg, bounded Fact,
	) {
		bound := a.Have(
			"C is an essential bound of f",
			"extended_of_real(C) ∈ «bounds»",
			BySets(nonneg, bounded))
		a.Show(
			"the infimum of the essential bounds lies below each of them",
			By(
				bound,
				EssentialSupDef.At(Ω, S, μ, f),
				extended_nonneg_real.InfLower.At(
					a.TermAs[Set[ExtendedNonnegReal]]("«bounds»"),
					a.TermAs[ExtendedNonnegReal]("extended_of_real(C)"))))
	}),
})}

// EssentialSupBound — a finite essential supremum M is itself an essential
// bound: |f| is at most M almost everywhere. Every real C above M bounds |f|
// almost everywhere, since some essential bound lies strictly between M and
// C. The bounds at the cutoffs M + 1/(n+1) then hold together off one null
// set, a countable intersection, and a value at most every cutoff is at most
// M.
var EssentialSupBound = essentialSupBoundThm{family.Add(registry.ProofEntry{
	Name: "EssentialSupBound",
	Key:  "prop_acf93ce6350fb7a6",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"essential_sup(Ω, S, μ, f) ≠ extended_infinity",
		},
		Conclusion: "measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «essSupNorm»(Ω, S, μ, f))",
		Abbrev: Abbrev{
			{Name: "bounds", Text: "{r:extended_nonneg_real | " +
				"    ∃D:real. &0 ≤ D ∧ r = extended_of_real(D) ∧ measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ D)}"},
			{Name: "M", Text: "«essSupNorm»(Ω, S, μ, f)"},
		},
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure, finite Fact,
	) {
		supremum := a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")
		M := a.TermAs[Real]("«M»")
		embedded := a.Have(
			"the finite essential supremum is the image of its real value M",
			"extended_of_real(«M») = essential_sup(Ω, S, μ, f)",
			By(finite, extended_nonneg_real.OfRealToReal.At(supremum)))
		above := a.Have(
			"every real above M bounds |f| almost everywhere",
			"∀C:real. «M» < C ⇒ measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ C)",
			Derive(func(b *Argument) {
				C := b.FixAs[Real]("C")
				larger := b.Assume()
				positive := b.Have(
					"C is positive, being above the nonnegative M",
					"&0 < C",
					ByArith(larger, extended_nonneg_real.ToRealNonneg.At(supremum)))
				below := b.Have(
					"so the essential supremum lies strictly below the image of C",
					"essential_sup(Ω, S, μ, f) < extended_of_real(C)",
					By(larger, positive, embedded, extended_nonneg_real.OfRealLt.At(M, C)))
				_, near := b.ObtainAs[ExtendedNonnegReal](
					"an infimum strictly below the image of C has an essential bound r strictly below it too",
					"∃r:extended_nonneg_real. r ∈ «bounds» ∧ r < extended_of_real(C)",
					By(
						below,
						EssentialSupDef.At(Ω, S, μ, f),
						extended_nonneg_real.InfApprox.At(
							b.TermAs[Set[ExtendedNonnegReal]]("«bounds»"),
							b.TermAs[ExtendedNonnegReal]("extended_of_real(C)"))))
				D, bound := b.ObtainAs[Real](
					"r is the image of a real D that bounds |f| almost everywhere",
					"∃D:real. &0 ≤ D ∧ r = extended_of_real(D) ∧ measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ D)",
					BySets(near))
				smaller := b.Have(
					"D lies below C, as its image lies below that of C",
					"D < C",
					By(Normalized, near, bound, extended_nonneg_real.OfRealLt.At(D, C)))
				weaker := b.Have(
					"wherever |f| is at most D it is at most C",
					"∀x:A. x ∈ Ω ∧ |f(x)| ≤ D ⇒ |f(x)| ≤ C",
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						atMostD := c.Assume()
						c.Show(
							"|f(x)| ≤ D < C",
							ByArith(smaller, atMostD))
					}))
				b.Show(
					"so |f| is at most C almost everywhere",
					By(
						bound,
						weaker,
						measure_space.AEMono.At(
							Ω,
							S,
							μ,
							b.TermAs[Set[A]]("λx:A. |f(x)| ≤ D"),
							b.TermAs[Set[A]]("λx:A. |f(x)| ≤ C"))))
			}))
		cutoffs := a.Have(
			"in particular |f| is at most M + 1/(n+1) almost everywhere, for every n",
			"∀n:num. measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ «M» + real_inv(&n + &1))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				positive := b.Have(
					"1/(n+1) is positive",
					"&0 < real_inv(&n + &1)",
					ByArith(real_order_field.InvPos.At(b.TermAs[Real]("&n + &1"))))
				b.Show(
					"so M + 1/(n+1) lies above M, and bounds |f| almost everywhere",
					ByArith(positive, above.At(b.TermAs[Real]("«M» + real_inv(&n + &1)"))))
			}))
		together := a.Have(
			"off one null set, |f| is at most every cutoff",
			"measure_ae(Ω, S, μ, λx:A. ∀n:num. |f(x)| ≤ «M» + real_inv(&n + &1))",
			By(
				measure,
				cutoffs,
				measure_space.AECountable.At(
					Ω,
					S,
					μ,
					a.TermAs[Fun2[Nat, A, Bool]]("λn:num. λx:A. |f(x)| ≤ «M» + real_inv(&n + &1)"))))
		limit := a.Have(
			"a value at most every cutoff is at most M",
			"∀x:A. x ∈ Ω ∧ (∀n:num. |f(x)| ≤ «M» + real_inv(&n + &1)) ⇒ |f(x)| ≤ «M»",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				cutoff := b.Conjuncts(
					b.Assume(),
					"x lies in Ω",
					"|f(x)| is at most every cutoff")[1]
				exceeds := b.SupposeNot()
				excess := b.TermAs[Real]("|f(x)| - «M»")
				gap := b.Have(
					"the excess of |f(x)| over M is positive",
					"&0 < |f(x)| - «M»",
					ByArith(exceeds))
				n, small := b.ObtainAs[Nat](
					"some reciprocal 1/(n+1) lies below the excess",
					"∃n:num. real_inv(&n + &1) < |f(x)| - «M»",
					By(gap, real_archimedean.ExistsReciprocalBelow.At(excess)))
				b.Show(
					"which the cutoff M + 1/(n+1) contradicts",
					ByArith(small, cutoff.At(n)))
			}))
		a.Show(
			"so |f| is at most M almost everywhere",
			By(
				together,
				limit,
				measure_space.AEMono.At(
					Ω,
					S,
					μ,
					a.TermAs[Set[A]]("λx:A. ∀n:num. |f(x)| ≤ «M» + real_inv(&n + &1)"),
					a.TermAs[Set[A]]("λx:A. |f(x)| ≤ «M»"))))
	}),
})}

// EssentialSupZeroIffAE — on a measure space the essential supremum of f is
// zero exactly when f vanishes almost everywhere. |f(x)| ≤ 0 exactly where
// f(x) = 0. A zero essential supremum is finite, so |f| is at most it almost
// everywhere; conversely 0 is then an essential bound, so the essential
// supremum is at most 0.
var EssentialSupZeroIffAE = essentialSupZeroIffAEThm{family.Add(registry.ProofEntry{
	Name: "EssentialSupZeroIffAE",
	Key:  "prop_f8ef7e8da1cc5ab2",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀μ:(set(A) → extended_nonneg_real). ∀f:(A → complex).",
		Hypotheses: []string{"measure_on(Ω, S, μ)"},
		Conclusion: "essential_sup(Ω, S, μ, f) = extended_of_real(&0) ⇔ " +
			"measure_ae(Ω, S, μ, λx:A. f(x) = &0)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		μ *Arrow[Set[A], ExtendedNonnegReal],
		f *Arrow[A, Complex],
		measure Fact,
	) {
		supremum := a.TermAs[ExtendedNonnegReal]("essential_sup(Ω, S, μ, f)")
		vanishing := a.Have(
			"|f(x)| is at most 0 exactly where f(x) = 0",
			"(λx:A. |f(x)| ≤ &0) = (λx:A. f(x) = &0)",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				fx := f.Apply(x)
				modulus := b.Have(
					"the modulus, being nonnegative, is at most 0 exactly when it is 0",
					"|f(x)| ≤ &0 ⇔ |f(x)| = &0",
					ByArith(complex_abs.AbsNonneg.At(fx)))
				b.Show(
					"and it is 0 exactly where f(x) is",
					By(Normalized, modulus, complex_abs.AbsEqZero.At(fx)))
			}))
		a.Iff()
		a.Forward(
			"a zero essential supremum is finite, so |f| is at most 0 almost everywhere",
			func(b *Argument, isZero Fact) {
				finite := b.Have(
					"the essential supremum is finite",
					"essential_sup(Ω, S, μ, f) ≠ extended_infinity",
					By(isZero, extended_nonneg_real.ZeroNotInfinity))
				b.Show(
					"and |f| ≤ 0 almost everywhere is f = 0 almost everywhere",
					By(
						measure,
						finite,
						isZero,
						vanishing,
						EssentialSupBound.At(Ω, S, μ, f),
						extended_nonneg_real.ToRealZero))
			})
		a.Backward(
			"if f vanishes almost everywhere, 0 is an essential bound",
			func(b *Argument, vanishes Fact) {
				bounded := b.Have(
					"|f| is at most 0 almost everywhere",
					"measure_ae(Ω, S, μ, λx:A. |f(x)| ≤ &0)",
					vanishing.Rw(),
					By(vanishes))
				b.Show(
					"so the essential supremum lies between 0 and 0",
					By(
						bounded,
						EssentialSupLeast.At(Ω, S, μ, f, b.TermAs[Real]("&0")),
						extended_nonneg_real.ZeroLe.At(supremum),
						extended_nonneg_real.LeAntisym.At(supremum, b.TermAs[ExtendedNonnegReal]("&0"))))
			})
	}),
})}
