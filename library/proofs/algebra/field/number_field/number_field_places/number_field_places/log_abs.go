// log_abs.go — the logarithm of the absolute value at a finite place is the
// logarithm of a non-archimedean absolute value on the host.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// NfLogAbsUltrametric — at a nonzero prime P of a number field K, log|·|_P is the logarithm of a
// non-archimedean absolute value on K: it is minus the order at P times the positive constant
// log p / e, p the prime below P and e its ramification index, and the order adds on products and is
// at least the smaller order on a sum.
var NfLogAbsUltrametric = nfLogAbsUltrametricThm{family.Add(registry.ProofEntry{
	Name: "NfLogAbsUltrametric",
	Key:  "prop_d7e314865e286441",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "ultrametric_log_abs(K, λx:complex. nf_log_abs(K, P, x))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		ops := a.Conjuncts(
			a.Have(
				"K adds and multiplies as the complex numbers",
				"K.add = complex_add ∧ K.mul = complex_mul",
				By(host, HostComplexArithmetic.At(K))),
			"K adds as the complex numbers",
			"K multiplies as the complex numbers")
		below := a.TermAs[Nat]("nf_below(K, P)")
		scale := a.Have(
			"the log of the prime below P, over the ramification index e "+
				"of P, is positive: the prime is at least 2 and e is positive",
			"&0 < log(&nf_below(K, P)) / &nf_e(K, P)",
			ByArith(
				host,
				prime,
				FinitePlaceData.At(K, P),
				nat_prime.PrimeAtLeastTwo.At(below),
				real_exp_log.LogPos.At(a.TermAs[Real]("&nf_below(K, P)"))))
		a.Show(
			"log|·|_P is minus a positive multiple of the order at P, which "+
				"adds on products and is at least the smaller order on a sum",
			ultrametric_log_abs.UltrametricLogAbs.Intro(
				Case(
					"K is a field",
					By(host, IntegersSubring.At(K))),
				Case(
					"in the operations of ℂ log|·|_P is minus the order at P "+
						"times a positive constant, and the order adds on products",
					Simp(Fwd(ops[1]), Fwd(NfLogAbsDef)),
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						y := b.FixAs[Complex]("y")
						nonzero := b.Assume()
						b.Show(
							"so log|·|_P adds too",
							ByArith(
								GroupPremises(host, nonzero, OrderProduct.At(K, P, x, y)),
								real_int.AddBridge.At(b.TermAs[Int]("nf_order(K, P, x)"), b.TermAs[Int]("nf_order(K, P, y)"))))
					})),
				Case(
					"and the order of a nonzero sum is at least the smaller order",
					Simp(Fwd(ops[0]), Fwd(NfLogAbsDef)),
					Derive(func(b *Argument) {
						x := b.FixAs[Complex]("x")
						y := b.FixAs[Complex]("y")
						nonzero := b.Assume()
						orderX := b.TermAs[Int]("nf_order(K, P, x)")
						orderY := b.TermAs[Int]("nf_order(K, P, y)")
						orderSum := b.TermAs[Int]("nf_order(K, P, x + y)")
						bound := GroupPremises(host, nonzero, OrderSumLowerBound.At(K, P, x, y))
						b.Cases(b.TermAs[Bool]("nf_order(K, P, x) ≤ nf_order(K, P, y)"))
						b.When(
							"the order of x is the smaller",
							func(c *Argument, smaller Fact) {
								c.Show(
									"the order of the sum is at least that of x",
									ByArith(bound, smaller, scale, real_int.LessEqBridge.At(orderX, orderSum)))
							})
						b.Otherwise(
							"the order of y is the smaller",
							func(c *Argument, larger Fact) {
								c.Show(
									"the order of the sum is at least that of y",
									ByArith(bound, larger, scale, real_int.LessEqBridge.At(orderY, orderSum)))
							})
					}))))
	}),
})}
