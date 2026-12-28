package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// NearSum — closeness modulo 2^h adds up over a finite set: when each p(y) is within 2^-H of
// q(y) modulo 2^h, over at most 2^G indices, the two sums are within 2^-n of each other modulo
// 2^h once G + n ≤ H. The chosen multiples of 2^h add up to one integer, and the errors to at most
// 2^G · 2^-H.
var NearSum = nearSumThm{family.Add(registry.ProofEntry{
	Name: "NearSum",
	Key:  "prop_80d889feb7ec2e37",
	Build: family.Theorem(Statement{
		Binders: "∀h n G H:num. ∀Y:set(A). ∀p q:(A → real).",
		Hypotheses: []string{
			"finite(Y)",
			"card(Y) ≤ 2 ^ G",
			"G + n ≤ H",
			"∀y:A. y ∈ Y ⇒ real_near(h, &1 / &2 ^ H, p(y), q(y))",
		},
		Conclusion: "real_near(h, &1 / &2 ^ n, Σ_{y∈Y} p(y), Σ_{y∈Y} q(y))",
	},
		func(
			arg *Argument,
			h, n, G, H *Expr[Nat],
			Y *Expr[Set[A]],
			p, q *Arrow[A, Real],
			finite, few, room, near Fact,
		) {
			Z, multiples := arg.ObtainAs[Fun[A, Real]](
				"choose for each index the multiple of 2^h that brings p(y) near q(y)",
				"∃Z:(A → real). ∀y:A. y ∈ Y ⇒ integer(Z(y)) ∧ |p(y) - q(y) - &2 ^ h * Z(y)| ≤ &1 / &2 ^ H",
				By(near, RealNearDef))
			multiple := arg.Have(
				"their sum is an integer",
				"integer(Σ_{y∈Y} Z(y))",
				By(finite, multiples, real_int.IntegerClosedUnderSum.At(Y, Z)))
			difference := arg.Have(
				"the difference of the sums less 2^h times that sum is the sum of the errors",
				"Σ_{y∈Y} p(y) - Σ_{y∈Y} q(y) - &2 ^ h * Σ_{y∈Y} Z(y) = Σ_{y∈Y} (p(y) - q(y) - &2 ^ h * Z(y))",
				ByArith(
					finite,
					real_sum.Sub.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. p(y) - q(y)"),
						arg.TermAs[Fun[A, Real]]("λy:A. &2 ^ h * Z(y)")),
					real_sum.Sub.At(Y, p, q),
					real_sum.ScalarLeft.At(arg.TermAs[Real]("&2 ^ h"), Z, Y)))
			total := arg.Have(
				"the errors add up to at most card(Y) · 2^-H",
				"|Σ_{y∈Y} (p(y) - q(y) - &2 ^ h * Z(y))| ≤ &card(Y) * (&1 / &2 ^ H)",
				By(
					finite,
					multiples,
					real_sum.Dominated.At(
						Y,
						arg.TermAs[Fun[A, Real]]("λy:A. p(y) - q(y) - &2 ^ h * Z(y)"),
						arg.TermAs[Fun[A, Real]]("λy:A. &1 / &2 ^ H")),
					real_sum.Const.At(Y, arg.TermAs[Real]("&1 / &2 ^ H"))))
			two := arg.TermAs[Real]("&2")
			small := arg.Have(
				"and card(Y) · 2^-H is at most 2^G · 2^-H ≤ 2^-n",
				"&card(Y) * (&1 / &2 ^ H) ≤ &1 / &2 ^ n",
				ByArith(
					few,
					room,
					real_pow.OfNumPow.At(arg.TermAs[Nat]("2"), G),
					real_pow.PowAdd.At(two, G, n),
					real_pow.PowMonoExp.At(two, arg.TermAs[Nat]("G + n"), H),
					real_pow.PowPos.At(two, H),
					real_pow.PowPos.At(two, n),
					real_pow.PowPos.At(two, G)))
			arg.Show(
				"the sum of the multiples brings the sums within 2^-n",
				Simp(Fwd(RealNearDef)),
				Witness(arg.TermAs[Real]("Σ_{y∈Y} Z(y)")),
				ByArith(multiple, difference, total, small))
		}),
})}
