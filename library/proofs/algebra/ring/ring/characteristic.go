// characteristic.go — the characteristic of a ring, read in its addition,
// zero and one alone: characteristic zero, where no positive multiple of
// one vanishes, and a prime characteristic p, a prime whose multiple of
// one is zero; and in characteristic zero the multiples of one tell their
// counts apart.

package ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CharacteristicZeroDef — no positive natural multiple of one vanishes.
var CharacteristicZeroDef = characteristicZeroDefThm{family.Define(registry.DefEntry{
	Name:  "CharacteristicZeroDef",
	Key:   "prop_68709e14740ad5f0",
	Deps:  []registry.EntryLike{},
	Const: "characteristic_zero",
	Type:  "ring_ops(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    characteristic_zero(R) ⇔ (∀n:num. 0 < n ⇒ monoid_pow(R.add, R.zero, R.one, n) ≠ R.zero)",
	},
})}

// PrimeCharacteristicDef — `ring_prime_characteristic(R, p)`: p is a prime
// and the p-fold sum of one is zero in R.
var PrimeCharacteristicDef = primeCharacteristicDefThm{family.Define(registry.DefEntry{
	Name:  "PrimeCharacteristicDef",
	Key:   "prop_7410608b714714b8",
	Const: "ring_prime_characteristic",
	Type:  "ring_ops(A) → num → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀p:num. " +
			"    ring_prime_characteristic(R, p) ⇔ nat_prime(p) ∧ monoid_pow(R.add, R.zero, R.one, p) = R.zero",
	},
	Reading: "This predicate asserts a prime annihilator of one. For a nonzero " +
		"ring it is its characteristic; the zero ring satisfies it at every prime.",
})}

// CharacteristicZeroMultipleOfOneInjective — in characteristic zero, n
// copies of one equal d copies only when n = d: the larger count is the
// smaller plus some k, the k extra copies of one add nothing, so they
// vanish, and in characteristic zero only zero copies of one vanish.
var CharacteristicZeroMultipleOfOneInjective = characteristicZeroMultipleOfOneInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CharacteristicZeroMultipleOfOneInjective",
	Key:  "prop_b99ba1ad23b4ec74",
	Build: RingOn.Law(Statement{
		Binders: "∀n d:num.",
		Hypotheses: []string{
			"characteristic_zero(R)",
			"monoid_pow(R.add, R.zero, R.one, n) = monoid_pow(R.add, R.zero, R.one, d)",
		},
		Conclusion: "n = d",
	},
		func(a *Argument, ring RingFact[on.R], n, d *Expr[Nat], characteristic, equalCopies Fact) {
			additiveGroup := AddGroupOn.Read(ring)
			additive := abelian_group.MonoidOn.Read(additiveGroup)
			sums := abelian_group.GroupOn.Read(additiveGroup)
			one := a.MemberOf[on.R](a.TermAs[A]("R.one"), OneIn.Read(ring))
			extra := a.Have(
				"copies of one that add nothing to m copies are no copies",
				"∀m k:num. monoid_pow(R.add, R.zero, R.one, m + k) = monoid_pow(R.add, R.zero, R.one, m) ⇒ k = 0",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.FixAs[Nat]("k")
					same := b.Assume()
					copiesIn := comm_monoid.PowIn.Read(additive)
					vanish := b.Have(
						"m + k copies are the m copies plus the k copies, so the k copies vanish",
						"monoid_pow(R.add, R.zero, R.one, k) = R.zero",
						CalcEq(
							Leg(
								b.TermAs[A]("-monoid_pow(R.add, R.zero, R.one, m) + "+
									"(monoid_pow(R.add, R.zero, R.one, m) + monoid_pow(R.add, R.zero, R.one, k))"),
								"take the m copies away again",
								By(group.InvMulCancelLeftOn.Read(sums), copiesIn, one)),
							Leg(
								b.TermAs[A]("-monoid_pow(R.add, R.zero, R.one, m) + monoid_pow(R.add, R.zero, R.one, m)"),
								"the m copies and the k copies are the m + k copies, which are the m copies",
								Simp(Rev(comm_monoid.PowAddOn.Read(additive)), Fwd(OneIn.Read(ring)), Fwd(same)),
								Basic()),
							FinalLeg(
								"what is taken away is what was there",
								By(group.LeftInverseOn.Read(sums), copiesIn, one)),
						))
					b.Show(
						"a positive number of copies of one does not vanish",
						ByArith(vanish, characteristic, CharacteristicZeroDef.At(a.TermAs[RingOps[A]]("R"))))
				}))
			a.Cases(a.TermAs[Bool]("n ≤ d"))
			a.When(
				"d is n copies and some more",
				func(b *Argument, below Fact) {
					k, sum := b.ObtainAs[Nat](
						"write d as n + k",
						"∃k:num. d = n + k",
						By(below, nat_order.LessEqExists.At(d, n)))
					b.Show(
						"the k extra copies are none",
						ByArith(equalCopies, sum, extra.At(n, k)))
				})
			a.Otherwise(
				"n is d copies and some more",
				func(b *Argument, above Fact) {
					k, sum := b.ObtainAs[Nat](
						"write n as d + k",
						"∃k:num. n = d + k",
						ByArith(above, nat_order.LessEqExists.At(n, d)))
					b.Show(
						"the k extra copies are none",
						ByArith(equalCopies, sum, extra.At(d, k)))
				})
		}),
})}
