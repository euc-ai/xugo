// order.go — the power increases in its base at a positive exponent,
// strictly and weakly, and so determines a nonnegative base; it decreases
// strictly at a negative exponent and weakly at an exponent at most 0; it
// increases in its exponent, strictly at a base above 1 and weakly at a
// base at least 1. Exp and log preserve order, and positive reciprocals
// reverse it. So a positive power of a nonnegative sequence tending to 0
// tends to 0.

package real_rpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/registry"
)

// RpowLessBase — at a positive exponent the power is strictly increasing
// in a nonnegative base. For positive x, log x < log y, so a·log x <
// a·log y, and exp is increasing; at x = 0 the power is 0, below the
// positive y^a.
var RpowLessBase = rpowLessBaseThm{family.Add(registry.ProofEntry{
	Name: "RpowLessBase",
	Key:  "prop_1913d437ff6ba093",
	Build: family.Theorem(Statement{
		Binders: "∀x y a:real.",
		Hypotheses: []string{
			"&0 ≤ x",
			"x < y",
			"&0 < a",
		},
		Conclusion: "real_rpow(x, a) < real_rpow(y, a)",
	},
		func(arg *Argument, x, y, a *Expr[Real], nonneg, below, positiveA Fact) {
			positiveY := arg.Have(
				"y is positive, being above x ≥ 0",
				"&0 < y",
				ByArith(nonneg, below))
			arg.Cases(arg.Term("&0 < x"))
			arg.When(
				"for positive x, exp(a·log x) < exp(a·log y)",
				func(b *Argument, positiveX Fact) {
					b.Show(
						"log x < log y, log being increasing; a > 0 keeps it, and exp is increasing",
						Simp(Fwd(RealRpowDef)),
						ByArith(
							below,
							positiveA,
							positiveX,
							positiveY,
							real_exp_log.ExpLessIff.At(b.TermAs[Real]("a * log(x)"), b.TermAs[Real]("a * log(y)")),
							real_exp_log.LogLessIff.At(x, y)))
				})
			arg.Otherwise(
				"otherwise x is 0, and 0 to the power a is 0",
				func(b *Argument, notPositive Fact) {
					zero := b.Have(
						"x is 0",
						"x = &0",
						ByArith(notPositive, nonneg))
					b.Show(
						"0^a = 0, a being nonzero, and y^a is positive",
						ByArith(zero, positiveA, positiveY, RpowZeroBase.At(a), RpowPositive.At(y, a)))
				})
		}),
})}

// RpowLessEqBase — at a positive exponent the power is increasing in a
// nonnegative base. Equal bases give equal powers, and distinct ordered
// bases are strictly ordered, where RpowLessBase orders their powers.
var RpowLessEqBase = rpowLessEqBaseThm{family.Add(registry.ProofEntry{
	Name: "RpowLessEqBase",
	Key:  "prop_316bcb67781150e1",
	Build: family.Theorem(Statement{
		Binders: "∀x y a:real.",
		Hypotheses: []string{
			"&0 ≤ x",
			"x ≤ y",
			"&0 < a",
		},
		Conclusion: "real_rpow(x, a) ≤ real_rpow(y, a)",
	},
		func(arg *Argument, x, y, a *Expr[Real], nonneg, ordered, positiveA Fact) {
			arg.Show(
				"equal bases give equal powers, and below y the power of x is strictly smaller",
				ByArith(nonneg, ordered, positiveA, RpowLessBase.At(x, y, a)))
		}),
})}

// RpowBaseInjective — at a positive exponent two nonnegative bases with
// the same power are equal. Were they different, the smaller would have
// the strictly smaller power by RpowLessBase.
var RpowBaseInjective = rpowBaseInjectiveThm{family.Add(registry.ProofEntry{
	Name: "RpowBaseInjective",
	Key:  "prop_5a548f0f4de2b893",
	Build: family.Theorem(Statement{
		Binders: "∀x y a:real.",
		Hypotheses: []string{
			"&0 ≤ x",
			"&0 ≤ y",
			"&0 < a",
			"real_rpow(x, a) = real_rpow(y, a)",
		},
		Conclusion: "x = y",
	},
		func(arg *Argument, x, y, a *Expr[Real], nonnegX, nonnegY, positiveA, equal Fact) {
			arg.Show(
				"neither base is below the other, since the smaller would have the strictly smaller power",
				ByArith(nonnegX, nonnegY, positiveA, equal, RpowLessBase.At(x, y, a), RpowLessBase.At(y, x, a)))
		}),
})}

// RpowTendsToZero — at a positive exponent the powers of a nonnegative
// sequence tending to 0 tend to 0: given ε > 0, from the index where u(n)
// falls below r = ε^(1/a), the power u(n)^a falls below r^a = ε.
var RpowTendsToZero = rpowTendsToZeroThm{family.Add(registry.ProofEntry{
	Name: "RpowTendsToZero",
	Key:  "prop_4939d6e665368a2d",
	Build: family.Theorem(Statement{
		Binders: "∀u:(num → real). ∀a:real.",
		Hypotheses: []string{
			"&0 < a",
			"∀n:num. &0 ≤ u(n)",
			"u ⟶ &0",
		},
		Conclusion: "(λn:num. real_rpow(u(n), a)) ⟶ &0",
	},
		func(arg *Argument, u *Arrow[Nat, Real], a *Expr[Real], positive, nonneg, null Fact) {
			near := arg.Unfolded(null, real_sequences.RealConvergesToDef)
			arg.Do(Unfold(real_sequences.RealConvergesToDef))
			ε := arg.FixAs[Real]("ε")
			positiveError := arg.Assume()
			inverse := arg.TermAs[Real]("real_inv(a)")
			r, rDef := arg.LetAs[Real]("r", "real_rpow(ε, real_inv(a))")
			reciprocal := arg.Have(
				"1/a and a are reciprocal",
				"real_inv(a) * a = &1",
				ByArith(positive))
			root := arg.Have(
				"r is positive and its ath power is ε",
				"&0 < r ∧ real_rpow(r, a) = ε",
				ByArith(
					rDef,
					positiveError,
					reciprocal,
					RpowPositive.At(ε, inverse),
					RpowRpow.At(ε, inverse, a),
					RpowOneExponent.At(ε)))
			N, tail := arg.ObtainAs[Nat](
				"u falls below r from some N on",
				"∃N:num. ∀n:num. N ≤ n ⇒ |u(n) - &0| < r",
				By(root, near.At(r)))
			arg.Take(N)
			n := arg.FixAs[Nat]("n")
			past := arg.Assume()
			arg.Show(
				"so u(n)^a < r^a = ε",
				ByArith(
					past,
					positive,
					root,
					tail.At(n),
					nonneg.At(n),
					RpowLessBase.At(u.Apply(n), r, a),
					RpowNonneg.At(u.Apply(n), a)))
		}),
})}

// RpowLessBaseNegative — at a negative exponent the power is strictly
// decreasing in a positive base. Powers with the positive opposite
// exponent increase, and their positive reciprocals reverse the order.
var RpowLessBaseNegative = rpowLessBaseNegativeThm{family.Add(registry.ProofEntry{
	Name: "RpowLessBaseNegative",
	Key:  "prop_85160f5c051c2420",
	Build: family.Theorem(Statement{
		Binders: "∀x y a:real.",
		Hypotheses: []string{
			"&0 < x",
			"x < y",
			"a < &0",
		},
		Conclusion: "real_rpow(y, a) < real_rpow(x, a)",
	},
		func(arg *Argument, x, y, a *Expr[Real], conditions Fact) {
			reciprocals := arg.Have(
				"the negative power is the reciprocal of the power with the positive opposite exponent",
				"∀t:real. &0 < t ⇒ real_rpow(t, a) = real_inv(real_rpow(t, -a))",
				Derive(func(b *Argument) {
					b.FixAs[Real]("t")
					b.Assume()
					b.Show(
						"the negative-power law and double negation give the reciprocal representation",
						Simp(Rev(RpowNeg), Fwd(real_ring.NegNeg)),
						Refl())
				}))
			opposite := arg.TermAs[Real]("-a")
			increasing := arg.Have(
				"the positive opposite-exponent powers are positive and increase between the bases",
				"&0 < real_rpow(x, -a) ∧ real_rpow(x, -a) < real_rpow(y, -a)",
				ByArith(conditions, RpowPositive.At(x, opposite), RpowLessBase.At(x, y, opposite)))
			arg.Show(
				"taking positive reciprocals reverses the comparison of the opposite-exponent powers",
				ByArith(
					conditions,
					increasing,
					reciprocals.At(x),
					reciprocals.At(y),
					real_order_field.InvAntitone.At(
						arg.TermAs[Real]("real_rpow(x, -a)"),
						arg.TermAs[Real]("real_rpow(y, -a)"))))
		}),
})}

// RpowLessEqBaseNonpos — at an exponent at most 0 the power is decreasing
// in a positive base: log x ≤ log y, multiplying by a ≤ 0 reverses the
// comparison, and exp is increasing.
var RpowLessEqBaseNonpos = rpowLessEqBaseNonposThm{family.Add(registry.ProofEntry{
	Name: "RpowLessEqBaseNonpos",
	Key:  "prop_484287439848f196",
	Build: family.Theorem(Statement{
		Binders: "∀x y a:real.",
		Hypotheses: []string{
			"&0 < x",
			"x ≤ y",
			"a ≤ &0",
		},
		Conclusion: "real_rpow(y, a) ≤ real_rpow(x, a)",
	},
		func(arg *Argument, x, y, a *Expr[Real], positive, ordered, nonpositive Fact) {
			positiveY := arg.Have(
				"y is positive, being at least x",
				"&0 < y",
				ByArith(positive, ordered))
			scaled := arg.Have(
				"log x ≤ log y, log being increasing, and multiplying by a ≤ 0 reverses the comparison",
				"a * log(y) ≤ a * log(x)",
				ByArith(positive, ordered, nonpositive, positiveY, real_exp_log.LogLessIff.At(y, x)))
			arg.Show(
				"exp is increasing",
				Simp(Fwd(RealRpowDef)),
				ByArith(
					scaled,
					real_exp_log.ExpLessIff.At(arg.TermAs[Real]("a * log(x)"), arg.TermAs[Real]("a * log(y)"))))
		}),
})}

// RpowLessExponent — at a base above 1 the power is strictly increasing in
// the exponent: log x > log 1 = 0, so a·log x < b·log x, and exp is
// increasing.
var RpowLessExponent = rpowLessExponentThm{family.Add(registry.ProofEntry{
	Name: "RpowLessExponent",
	Key:  "prop_4339bfe0313075c2",
	Build: family.Theorem(Statement{
		Binders: "∀x a b:real.",
		Hypotheses: []string{
			"&1 < x",
			"a < b",
		},
		Conclusion: "real_rpow(x, a) < real_rpow(x, b)",
	},
		func(arg *Argument, x, a, b *Expr[Real], aboveOne, below Fact) {
			arg.Show(
				"a·log x < b·log x, log x being positive as x exceeds 1, and exp is increasing",
				Simp(Fwd(RealRpowDef)),
				ByArith(
					below,
					aboveOne,
					real_exp_log.LogPos.At(x),
					real_exp_log.ExpLessIff.At(arg.TermAs[Real]("a * log(x)"), arg.TermAs[Real]("b * log(x)"))))
		}),
})}

// RpowLessEqExponent — at a base at least 1 the power is increasing in
// the exponent: log x ≥ 0, so a·log x ≤ b·log x, and exp is increasing.
var RpowLessEqExponent = rpowLessEqExponentThm{family.Add(registry.ProofEntry{
	Name: "RpowLessEqExponent",
	Key:  "prop_c3cca3c4570b64f9",
	Build: family.Theorem(Statement{
		Binders: "∀x a b:real.",
		Hypotheses: []string{
			"&1 ≤ x",
			"a ≤ b",
		},
		Conclusion: "real_rpow(x, a) ≤ real_rpow(x, b)",
	},
		func(arg *Argument, x, a, b *Expr[Real], atLeastOne, below Fact) {
			arg.Have(
				"x is positive",
				"&0 < x",
				ByArith(atLeastOne))
			arg.Show(
				"a·log x ≤ b·log x, log x being nonnegative, and exp is increasing",
				Simp(Fwd(RealRpowDef)),
				ByArith(
					below,
					atLeastOne,
					real_exp_log.LogNonneg.At(x),
					real_exp_log.ExpLessIff.At(arg.TermAs[Real]("b * log(x)"), arg.TermAs[Real]("a * log(x)"))))
		}),
})}
