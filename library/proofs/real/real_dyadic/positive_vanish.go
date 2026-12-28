package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/registry"
)

// DyadicPositiveVanish — a finite sum of integers scaled by powers of two agrees exactly modulo 2
// with the part of it whose exponents are at most 0: a term at a positive exponent is twice an
// integer, so the terms dropped add up to twice an integer.
var DyadicPositiveVanish = dyadicPositiveVanishThm{family.Add(registry.ProofEntry{
	Name: "DyadicPositiveVanish",
	Key:  "prop_469ea3de35d074af",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀c σ:(A → int).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "real_near(1, &0, Σ_{ζ∈S} «term»(ζ), Σ_{ζ∈{ζ:A | ζ ∈ S ∧ c(ζ) ≤ 0}} «term»(ζ))",
		Abbrev: Abbrev{
			{Name: "term", Text: "λζ:A. real_zpow(&2, c(ζ)) * real_of_int(σ(ζ))"},
			// Read by the proof alone.
			{Name: "kept", Text: "λζ:A. COND(c(ζ) ≤ 0, «term»(ζ), &0)"},
			{Name: "above", Text: "λζ:A. COND(0 < c(ζ), «term»(ζ), &0)"},
		},
	},
		func(a *Argument, S *Expr[Set[A]], c, σ *Arrow[A, Int], finite Fact) {
			two := a.TermAs[Real]("&2")
			kept := a.TermAs[Fun[A, Real]]("«kept»")
			above := a.TermAs[Fun[A, Real]]("«above»")

			either := a.Have(
				"each exponent is at most 0 or positive",
				"∀ζ:A. «term»(ζ) = «kept»(ζ) + «above»(ζ)",
				ByArith())
			split := a.Have(
				"so the sum is the part at exponents at most 0 plus the part at positive exponents",
				"Σ_{ζ∈S} «term»(ζ) = Σ_{ζ∈S} «kept»(ζ) + Σ_{ζ∈S} «above»(ζ)",
				By(finite, either, real_sum.Add.At(kept, above, S), real_sum.CongruenceEverywhere))
			keptSum := a.Have(
				"the terms at exponents at most 0 make up the first part",
				"Σ_{ζ∈{ζ:A | ζ ∈ S ∧ c(ζ) ≤ 0}} «term»(ζ) = Σ_{ζ∈S} «kept»(ζ)",
				By(real_sum.Restrict.At(S, a.TermAs[Set[A]]("λζ:A. c(ζ) ≤ 0"), a.TermAs[Fun[A, Real]]("«term»"))))

			halves := a.Have(
				"half of each term at a positive exponent is an integer",
				"∀ζ:A. integer(«above»(ζ) / &2)",
				Derive(func(b *Argument) {
					ζ := b.FixAs[A]("ζ")
					b.Cases(b.TermAs[Bool]("0 < c(ζ)"))
					b.When(
						"for a positive exponent 2^c(ζ)/2 = 2^(c(ζ) − 1) is an integer",
						func(w *Argument, positive Fact) {
							w.Show(
								"and so is its product with the integer σ(ζ)",
								ByArith(
									positive,
									real_zpow.ZpowSub.At(two, c.Apply(ζ), w.TermAs[Int]("1")),
									real_zpow.ZpowOne.At(two),
									real_zpow.IntegerClosedUnderZpow.At(two, w.TermAs[Int]("c(ζ) - 1")),
									real_int.IntegerOfNum.At(w.TermAs[Nat]("2")),
									real_int.IntegerClosedUnderMul.At(
										w.TermAs[Real]("real_zpow(&2, c(ζ) - 1)"),
										w.TermAs[Real]("real_of_int(σ(ζ))")),
									real_int.RepresentativeIsInteger.At(σ.Apply(ζ))))
						})
					b.Otherwise(
						"otherwise the term is 0",
						func(w *Argument, outside Fact) {
							w.Show(
								"and 0 is an integer",
								ByArith(outside, real_int.IntegerOfNum.At(w.TermAs[Nat]("0"))))
						})
				}))
			halfInteger := a.Have(
				"so half the part at positive exponents is an integer",
				"integer(Σ_{ζ∈S} «above»(ζ) / &2)",
				By(
					finite,
					halves,
					real_int.IntegerClosedUnderSum.At(S, a.TermAs[Fun[A, Real]]("λζ:A. «above»(ζ) / &2"))))
			regroup := a.Have(
				"halving the part at positive exponents halves each of its terms",
				"(Σ_{ζ∈S} «above»(ζ)) / &2 = Σ_{ζ∈S} «above»(ζ) / &2",
				Simp(Fwd(real_field.RealDivDef)),
				Cite(real_sum.ScalarRight))

			a.Do(Simp(Fwd(RealNearDef)))
			a.Take(a.TermAs[Real]("Σ_{ζ∈S} «above»(ζ) / &2"))
			a.Show(
				"the part at positive exponents is twice that integer, and nothing is left over",
				ByArith(halfInteger, regroup, split, keptSum))
		}),
})}
