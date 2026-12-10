// instances.go — ℤ is a commutative ring: the instances the abstract
// chapters read, built up from the laws in the order the structures
// nest, the four fold facts they yield, the ring's carrier holding every
// integer, ℤ as an integral domain, and the additive monoid's powers of
// one. Nothing is proved twice: the additive group is a group plus
// commutativity, the ring is the two structures plus distributivity and
// subtraction, the domain is the ring plus the vanishing of products.

package int_ring

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AddMonoid — integer addition, with zero, is a commutative monoid.
var AddMonoid = addMonoidThm{family.Add(registry.ProofEntry{
	Name: "AddMonoid",
	Key:  "prop_7038d51aa5e70578",
	Build: family.Instance(comm_monoid.CommMonoid, "comm_monoid(int_add, &0)",
		Case(
			"addition commutes",
			Cite(AddSym)),
		Case(
			"addition associates",
			Cite(AddAssoc)),
		Case(
			"zero is a left identity",
			Cite(AddLeftIdentity))),
})}

// MulMonoid — integer multiplication, with one, is a commutative monoid.
var MulMonoid = mulMonoidThm{family.Add(registry.ProofEntry{
	Name: "MulMonoid",
	Key:  "prop_ff37e9568c598836",
	Build: family.Instance(comm_monoid.CommMonoid, "comm_monoid(int_mul, &1)",
		Case(
			"multiplication commutes",
			Cite(MulSym)),
		Case(
			"multiplication associates",
			Cite(MulAssoc)),
		Case(
			"one is a left identity",
			Cite(MulLeftIdentity))),
})}

// IntRingDef — integer ring operations and its whole-type carrier.
var IntRingDef = intRingDefThm{family.Define(registry.DefEntry{
	Name: "IntRingDef",
	Key:  "prop_bbc7db31f13394aa", Const: "int_ring", Type: "ring_ops(int)",
	Equations: []string{"int_ring = mk_ring(int_add, &0, int_neg, int_mul, &1, int_sub, 𝕌)"},
})}

// AddGroup — integer addition, with zero and negation, is an abelian
// group: a group whose addition commutes.
var AddGroup = addGroupThm{family.Add(registry.ProofEntry{
	Name: "AddGroup",
	Key:  "prop_ec194e5e68b7c616",
	Build: family.Instance(abelian_group.AbelianGroup, "abelian_group(additive_group(int_ring))",
		Case(
			"addition, zero and negation form a group",
			Unfold(group.Group),
			SplitConjAll(
				Case(
					"addition associates",
					Cite(AddAssoc)),
				Case(
					"zero is a left identity",
					Cite(AddLeftIdentity)),
				Case(
					"negation is a left inverse",
					Cite(AddLeftInverse)))),
		Case(
			"addition commutes",
			Cite(AddSym))),
})}

// CommRing — ℤ is a commutative ring.
var CommRing = commRingThm{family.Add(registry.ProofEntry{
	Name: "CommRing",
	Key:  "prop_e162d5d0433fb1e2",
	Build: family.Theorem("comm_ring(int_ring)", func(a *Argument) {
		a.Do(Simp(Fwd(comm_ring.CommRingMonoidIff)), SplitConjAll(
			Case(
				"the additive group",
				Cite(AddGroup)),
			Case(
				"the multiplicative monoid",
				Cite(MulMonoid)),
			Case(
				"multiplication distributes over addition",
				Cite(LeftDistrib)),
			Case(
				"subtraction is addition of the negation",
				Cite(SubAddNeg))))
	}),
})}

// CommRingOn — ℤ is a commutative ring on its carrier, the whole type:
// the ring restricted to 𝕌 is the ring itself, so the whole-type ring
// is the ring on its carrier. A chapter that reads the laws of a ring on
// a set reads them at ℤ through this instance.
var CommRingOn = commRingOnThm{family.Add(registry.ProofEntry{
	Name: "CommRingOn",
	Key:  "prop_fcbef1aec6142a72",
	Build: family.Theorem("comm_ring_on(int_ring)", func(a *Argument) {
		whole := a.Have(
			"ℤ's ring restricted to the whole type is ℤ's ring",
			"restrict_ring(int_ring, 𝕌) = int_ring",
			Simp(Fwd(module_record.RestrictRingDef), Fwd(IntRingDef)),
			Refl())
		a.Show(
			"so ℤ's ring laws hold on its carrier",
			By(Normalized, comm_ring.CommRingOnUniverse, CommRing, whole))
	}),
})}

// AddGroupOn — ℤ under addition is a group on its carrier: the additive
// group of a commutative ring on its carrier is an abelian group there,
// read at CommRingOn.
var AddGroupOn = addGroupOnThm{family.Add(registry.ProofEntry{
	Name: "AddGroupOn",
	Key:  "prop_f43842b961f9b257",
	Build: family.Theorem("group_on(additive_group(int_ring))", func(a *Argument) {
		a.Show(
			"the additive group of the ring ℤ on its carrier",
			By(abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(CommRingOn))))
	}),
})}

// IntegerRingCarrierUniversal — every native integer lies in the carrier of
// the integer ring, which is the whole type.
var IntegerRingCarrierUniversal = integerRingCarrierUniversalThm{family.Add(registry.ProofEntry{
	Name: "IntegerRingCarrierUniversal",
	Key:  "prop_bdeb4ce1365d7869",
	Build: family.Theorem("∀c:int. c ∈ int_ring.carrier", func(a *Argument, c *Expr[Int]) {
		a.Show(
			"the integer ring's carrier is the whole type",
			Simp(Fwd(IntRingDef)),
			By(set_basic.InUniv.Inst[Int]()))
	}),
})}

// IntegralDomainOn — ℤ is an integral domain on its carrier: one is not
// zero, and a product of integers vanishes only where a factor does.
var IntegralDomainOn = integralDomainOnThm{family.Add(registry.ProofEntry{
	Name: "IntegralDomainOn",
	Key:  "prop_3916349f3a965189",
	Build: family.Theorem("integral_domain_on(int_ring)", func(a *Argument) {
		a.Show(
			"one is nonzero and an integer product vanishes only with a zero factor",
			Simp(Fwd(IntRingDef), Fwd(integral_domain.IntegralDomainOn)),
			By(
				CommRingOn,
				IntRingDef,
				MulEqZero,
				ZeroLessThanOne,
				NotEqualOfLessThan.At(a.TermAs[Int]("0"), a.TermAs[Int]("1"))))
	}),
})}

// MonoidalAdd — integer addition folds. Each of these four closes is
// the law applied at the instance, and records no key.
var MonoidalAdd = monoidalAddThm{family.Add(registry.ProofEntry{
	Name:  "MonoidalAdd",
	Key:   "prop_ea8627338d664973",
	Build: family.Theorem("monoidal_op(int_add)", By(comm_monoid.Monoidal, AddMonoid)),
})}

// NeutralAdd — and it folds from zero.
var NeutralAdd = neutralAddThm{family.Add(registry.ProofEntry{
	Name:  "NeutralAdd",
	Key:   "prop_6a21aa284e741531",
	Build: family.Theorem("neutral_elem(int_add) = &0", By(comm_monoid.Neutral, AddMonoid)),
})}

// MonoidalMul — integer multiplication folds.
var MonoidalMul = monoidalMulThm{family.Add(registry.ProofEntry{
	Name:  "MonoidalMul",
	Key:   "prop_bd45895e051952d2",
	Build: family.Theorem("monoidal_op(int_mul)", By(comm_monoid.Monoidal, MulMonoid)),
})}

// NeutralMul — and it folds from one.
var NeutralMul = neutralMulThm{family.Add(registry.ProofEntry{
	Name:  "NeutralMul",
	Key:   "prop_27f0494a91076a5a",
	Build: family.Theorem("neutral_elem(int_mul) = &1", By(comm_monoid.Neutral, MulMonoid)),
})}
