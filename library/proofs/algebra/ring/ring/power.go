// power.go — powers and numerals in a ring: the powers of a member lie in
// the carrier, one's powers are one, a power of c passes every member c
// commutes with, and the ring's numerals — the sums of copies of one —
// commute with every member.

package ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/registry"
)

// PowIn — the powers of a member lie in the carrier: x⁰ is one, and each
// further power is x times the one before.
var PowIn = powInThm{family.Add(registry.ProofEntry{
	Name: "PowIn",
	Key:  "prop_1ce541061e38fd7c",
	Build: RingOn.Law(Statement{
		Binders: "∀x:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "monoid_pow(R.mul, R.one, x, n) ∈ R.carrier",
	},
		func(a *Argument, ring RingFact[on.R], x *Member[A, on.R], n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"x⁰ is one, which lies in c",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				By(OneIn, ring))
			a.Step(
				"xⁿ⁺¹ is x times xⁿ, both in c",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(comm_monoid.MonoidPowDef)), By(MulIn, ring, x, ih))
				})
		}),
})}

// OnePowOn — every power of one is one.
var OnePowOn = onePowOnThm{family.Add(registry.ProofEntry{
	Name: "OnePowOn",
	Key:  "prop_af5084be0e95892d",
	Build: RingOn.Law("∀n:num. monoid_pow(R.mul, R.one, R.one, n) = R.one",
		func(a *Argument, ring RingFact[on.R], n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"one⁰ is one",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			a.Step(
				"one more factor of one changes nothing",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(comm_monoid.MonoidPowDef)), ih.Rw(), By(OneMulOn, ring, OneIn))
				})
		}),
})}

// PowCommuteOn — a power of c passes every member c commutes with: cⁿ⁺¹·d
// is c·(cⁿ·d), which is c·(d·cⁿ) by the power before, and c·d is d·c.
var PowCommuteOn = powCommuteOnThm{family.Add(registry.ProofEntry{
	Name: "PowCommuteOn",
	Key:  "prop_3c73e46580c6ad41",
	Build: RingOn.Law(Statement{
		Binders: "∀c d:A. ∀n:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"d ∈ R.carrier",
			"c * d = d * c",
		},
		Conclusion: "monoid_pow(R.mul, R.one, c, n) * d = d * monoid_pow(R.mul, R.one, c, n)",
	},
		func(a *Argument, ring RingFact[on.R], c, d *Member[A, on.R], n *Expr[Nat], commute Fact) {
			a.Induct(n)
			a.Base(
				"c⁰ is one, which passes every member",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Simp(Fwd(OneMulOn.Read(ring)), Fwd(MulOneOn.Read(ring))),
				Basic())
			a.Step(
				"cⁿ passes d, and then c does",
				func(b *Argument, ih Fact) {
					b.Show(
						"c·cⁿ·d is d·c·cⁿ",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						CalcEq(
							Leg(
								b.TermAs[A]("c * (monoid_pow(R.mul, R.one, c, n) * d)"),
								"the product associates",
								By(MulAssocOn, ring, c, d, PowIn)),
							Leg(
								b.TermAs[A]("c * (d * monoid_pow(R.mul, R.one, c, n))"),
								"cⁿ passes d",
								ih.Rw(),
								Basic()),
							Leg(
								b.TermAs[A]("c * d * monoid_pow(R.mul, R.one, c, n)"),
								"the product associates",
								By(MulAssocOn, ring, c, d, PowIn)),
							Leg(
								b.TermAs[A]("d * c * monoid_pow(R.mul, R.one, c, n)"),
								"c and d commute",
								commute.Rw(),
								Basic()),
							FinalLeg(
								"the product associates",
								By(MulAssocOn, ring, c, d, PowIn)),
						))
				})
		}),
})}

// NumeralCommuteOn — the ring's numerals commute with every member: zero
// absorbs on both sides, and one more copy of one distributes on both
// sides into x plus the numeral before.
var NumeralCommuteOn = numeralCommuteOnThm{family.Add(registry.ProofEntry{
	Name: "NumeralCommuteOn",
	Key:  "prop_ea27cf242ccdf33e",
	Build: RingOn.Law(Statement{
		Binders: "∀x:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "monoid_pow(R.add, R.zero, R.one, n) * x = x * monoid_pow(R.add, R.zero, R.one, n)",
	},
		func(a *Argument, ring RingFact[on.R], x *Member[A, on.R], n *Expr[Nat]) {
			additive := abelian_group.MonoidOn.Read(AddGroupOn.Read(ring))
			a.Induct(n)
			a.Base(
				"zero absorbs on both sides",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Simp(Fwd(MulLeftZeroOn.Read(ring)), Fwd(MulRightZeroOn.Read(ring))),
				Basic())
			a.Step(
				"one more copy of one distributes on both sides",
				func(b *Argument, ih Fact) {
					b.Do(
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						Simp(
							Fwd(RightDistribOn.Read(ring)),
							Fwd(LeftDistribOn.Read(ring)),
							Fwd(OneMulOn.Read(ring)),
							Fwd(MulOneOn.Read(ring)),
							Fwd(OneIn.Read(ring)),
							Fwd(comm_monoid.PowIn.Read(additive))),
						ih.Rw(),
						Basic())
				})
		}),
})}

// MulLeftCommuteOn — a member x that commutes with y passes y in front of
// any third member: x·(y·z) is (x·y)·z, which is (y·x)·z, which is
// y·(x·z).
var MulLeftCommuteOn = mulLeftCommuteOnThm{family.Add(registry.ProofEntry{
	Name: "MulLeftCommuteOn",
	Key:  "prop_3e6a6e448eff24b",
	Build: RingOn.Law(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
			"x * y = y * x",
		},
		Conclusion: "x * (y * z) = y * (x * z)",
	},
		func(a *Argument, ring RingFact[on.R], x, y, z *Member[A, on.R], commute Fact) {
			a.Show(
				"regroup, swap x and y, regroup back",
				CalcEq(
					Leg(
						a.TermAs[A]("x * y * z"),
						"the product associates",
						By(MulAssocOn, ring, x, y, z)),
					Leg(
						a.TermAs[A]("y * x * z"),
						"x and y commute",
						commute.Rw(),
						Basic()),
					FinalLeg(
						"the product associates",
						By(MulAssocOn, ring, x, y, z)),
				))
		}),
})}
