package mellin_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexAddPow — the n-th power of x in the additive monoid of ℂ is n·x: by
// induction on n, the power at suc(n) adds one more x to the power at n.
var ComplexAddPow = complexAddPowThm{family.Add(registry.ProofEntry{
	Name: "ComplexAddPow",
	Key:  "prop_8227533d315ac147",
	Build: family.Theorem("∀n:num. ∀x:complex. monoid_pow(complex_add, &0, x, n) = &n * x", func(
		a *Argument,
		n *Expr[Nat],
		x *Expr[Complex],
	) {
		a.Induct(n)
		a.Base(
			"at 0 both sides are 0",
			ByArith(Normalized, comm_monoid.MonoidPowDef))
		a.Step(
			"one more power adds one more x",
			func(b *Argument, ih Fact) {
				power := b.Have(
					"the power at suc(n) adds x to the power at n",
					"monoid_pow(complex_add, &0, x, suc(n)) = x + monoid_pow(complex_add, &0, x, n)",
					By(comm_monoid.MonoidPowDef))
				cast := b.Have(
					"and suc(n) is n + 1 in ℂ",
					"complex_of_real(&suc(n)) = complex_of_real(&n) + &1",
					ByArith(Normalized, real_ring.OfNumSuc.At(n), complex_field.OfRealAdd))
				b.Show(
					"so the power at suc(n) is (n + 1)·x",
					ByArith(Normalized, cast, ih, power))
			})
	}),
})}
