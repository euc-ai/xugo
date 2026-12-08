package finite_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimePowerNumeralNonzero — in a field containing a finite subfield k, every
// power of a prime l that does not divide the size of k is nonzero as a
// multiple of one. The size of k is a positive power of the characteristic p,
// so p ≠ l, p divides no power of l, and an integer is zero in the field
// exactly when p divides it.
var PrimePowerNumeralNonzero = primePowerNumeralNonzeroThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerNumeralNonzero",
	Key:  "prop_64ca045fbda72673",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀l j:num.",
		Hypotheses: []string{
			"subfield(M, k)",
			"finite(k)",
			"nat_prime(l)",
			"¬(l ∣ card(k))",
		},
		Conclusion: "«numeral»(M, l ^ j) ≠ M.zero",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		l, j *Expr[Nat],
		subK, finiteK, primeL, offSize Fact,
	) {
		p, e, size := a.Obtain2As[Nat, Nat](
			"k has a positive power of the characteristic p of elements",
			"∃p e:num. ring_prime_characteristic(field_ring(M), p) ∧ 0 < e ∧ card(k) = p ^ e ∧ 2 ≤ card(k)",
			By(subK, finiteK, FiniteSubfieldPrimePower.Read(M).At(k)),
			Named("p", "e"))
		parts := a.Conjuncts(
			size,
			"p is the characteristic of M",
			"the exponent is positive",
			"k has p^e elements",
			"k has at least two elements")
		primeP := a.Have(
			"the characteristic is prime",
			"nat_prime(p)",
			By(parts[0], ring.PrimeCharacteristicDef))
		pDividesSize := a.Have(
			"p divides the size of k",
			"p ∣ card(k)",
			ByArith(parts[2], parts[1], nat_divides.PowDividesPow.At(p, a.TermAs[Nat]("1"), e)))
		offPower := a.Have(
			"p is not l, so p divides no power of l",
			"¬(p ∣ l ^ j)",
			By(
				Normalized,
				primeP,
				primeL,
				pDividesSize,
				offSize,
				nat_prime.PrimeDividesPrime.At(p, l),
				nat_prime.PrimeDividesPower.At(p, l, j)))
		characteristic := a.Have(
			"M has characteristic p",
			"field_characteristic(M, p)",
			ByArith(primeP, parts[0], nat_prime.PrimeAtLeastTwo.At(p), FieldCharacteristicDef))
		power := a.TermAs[Nat]("l ^ j")
		a.Show(
			"an integer vanishes in M only if p divides it",
			By(
				M,
				characteristic,
				offPower,
				IntegerMapKernel.At(a.TermAs[FieldOps[A]]("M"), p, a.TermAs[Int]("int_of_num(l ^ j)")),
				int_divides.OfNumDivides.At(p, power),
				characteristic_zero.IntegerMapOfNum.Read(field.RingOn.Read(M)).At(power)))
	}),
})}
