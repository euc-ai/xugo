// ring.go — the chapter: a ring with one, on a set and on the whole type.
//
// Every law of the ring is proved once, on a carrier set c, and stated
// beside it on the whole type as the view of that proof (RingAtUniverse;
// constitution §Structures, "One proof per law"). The additive group is
// the first conjunct of the definition; the product has no structure
// predicate of its own, and its monoid laws are the definition's
// conjuncts.

package ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The structures
// ---------------------------------------------------------------------------

// Ring — a ring on the whole type, using the operations held in R: an
// abelian group under the addition, an associative product with a
// two-sided one, distributivity on both sides, and subtraction as
// addition of the negation. Its carrier field does not restrict these
// axioms.
var Ring = ringThm{family.DefineStructure(registry.DefEntry{
	Name:    "Ring",
	Key:     "prop_5dc74c4b1188f20c",
	Const:   "ring",
	Subject: "R",
	Type:    "ring_ops(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    ring(R) ⇔ " +
			"    abelian_group(additive_group(R)) ∧ " +
			"    (∀x y z:A. R.mul(x, R.mul(y, z)) = R.mul(R.mul(x, y), z)) ∧ " +
			"    (∀x:A. R.mul(R.one, x) = x) ∧ " +
			"    (∀x:A. R.mul(x, R.one) = x) ∧ " +
			"    (∀x y z:A. R.mul(x, R.add(y, z)) = R.add(R.mul(x, y), R.mul(x, z))) ∧ " +
			"    (∀x y z:A. R.mul(R.add(x, y), z) = R.add(R.mul(x, z), R.mul(y, z))) ∧ " +
			"    (∀x y:A. R.sub(x, y) = R.add(x, R.neg(y)))",
	},
})}

// RingOn — a ring on R.carrier: its additive group is an abelian group on
// the carrier, the carrier holds one and is closed under the product, the
// product associates and has one on both sides, it distributes over the
// sum on both sides, and the difference is the sum with the negation.
var RingOn = ringOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "RingOn",
	Key:     "prop_7a3ae79cea16534a",
	Const:   "ring_on",
	Subject: "R",
	Type:    "ring_ops(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    ring_on(R) ⇔ " +
			"    abelian_group_on(additive_group(R)) ∧ " +
			"    R.one ∈ R.carrier ∧ " +
			"    (∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ R.mul(x, y) ∈ R.carrier) ∧ " +
			"    (∀x y z:A. " +
			"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ z ∈ R.carrier ⇒ " +
			"        R.mul(x, R.mul(y, z)) = R.mul(R.mul(x, y), z)) ∧ " +
			"    (∀x:A. x ∈ R.carrier ⇒ R.mul(R.one, x) = x) ∧ " +
			"    (∀x:A. x ∈ R.carrier ⇒ R.mul(x, R.one) = x) ∧ " +
			"    (∀x y z:A. " +
			"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ z ∈ R.carrier ⇒ " +
			"        R.mul(x, R.add(y, z)) = R.add(R.mul(x, y), R.mul(x, z))) ∧ " +
			"    (∀x y z:A. " +
			"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ z ∈ R.carrier ⇒ " +
			"        R.mul(R.add(x, y), z) = R.add(R.mul(x, z), R.mul(y, z))) ∧ " +
			"    (∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ R.sub(x, y) = R.add(x, R.neg(y)))",
	},
})}

// RingOnUniverse — a ring on the whole type is the carrier ring obtained
// by retaining its operations and replacing its carrier by 𝕌.
var RingOnUniverse = ringOnUniverseThm{family.Add(registry.ProofEntry{
	Name: "RingOnUniverse",
	Key:  "prop_7f8eb93aa6c208b2",
	Build: family.Theorem("∀R:ring_ops(A). ring(R) ⇔ ring_on(restrict_ring(R, 𝕌))",
		func(a *Argument, R *Expr[module_record.RingOps[A]]) {
			a.Show(
				"the additive group is the group on 𝕌, and the laws lose their guards",
				Unfold(Ring),
				Unfold(RingOn),
				Simp(
					Fwd(module_record.AdditiveGroupDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(abelian_group.AbelianGroupOnUniverse),
					Fwd(group.RestrictGroupDef),
					Fwd(set_basic.InUniv)),
				Basic())
		}),
})}

// RingAtUniverse — the whole-type view of a law proved on the carrier.
var RingAtUniverse = Ring.AtUniverseRecord(
	RingOn, RingOnUniverse, "restrict_ring(R, 𝕌)", set_basic.InUniv)

// ---------------------------------------------------------------------------
// The axioms
// ---------------------------------------------------------------------------

// AddGroupOn — the additive structure on c is an abelian group on c.
var AddGroupOn = addGroupOnThm{family.Add(registry.ProofEntry{
	Name:  "AddGroupOn",
	Key:   "prop_318956c2d2661bf6",
	Build: RingOn.Axiom("abelian_group_on(additive_group(R))"),
})}

// AddGroup — the additive structure is an abelian group on the whole type.
var AddGroup = addGroupThm{family.Add(registry.ProofEntry{
	Name:  "AddGroup",
	Key:   "prop_b73917932c5fd1a2",
	Build: Ring.Axiom("abelian_group(additive_group(R))"),
})}

// OneIn — one lies in the carrier.
var OneIn = oneInThm{family.Add(registry.ProofEntry{
	Name:  "OneIn",
	Key:   "prop_f344edf92433b69a",
	Build: RingOn.Axiom("R.one ∈ R.carrier"),
})}

// MulIn — the carrier is closed under the product.
var MulIn = mulInThm{family.Add(registry.ProofEntry{
	Name: "MulIn",
	Key:  "prop_3dec0ae18e7d84e1",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x * y ∈ R.carrier",
	}),
})}

// MulAssocOn — the product associates on the carrier.
var MulAssocOn = mulAssocOnThm{family.Add(registry.ProofEntry{
	Name: "MulAssocOn",
	Key:  "prop_fa61d4a349057022",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
		},
		Conclusion: "x * (y * z) = x * y * z",
	}),
})}

// MulAssoc — MulAssocOn on the whole type.
var MulAssoc = mulAssocThm{family.Add(registry.ProofEntry{
	Name:  "MulAssoc",
	Key:   "prop_7d37f9d9748a47a8",
	Build: RingAtUniverse.Law("∀x y z:A. x * (y * z) = x * y * z", MulAssocOn),
})}

// OneMulOn — one is a left identity of the product.
var OneMulOn = oneMulOnThm{family.Add(registry.ProofEntry{
	Name: "OneMulOn",
	Key:  "prop_effe406f4ecbd0f5",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "R.one * x = x",
	}),
})}

// OneMul — OneMulOn on the whole type.
var OneMul = oneMulThm{family.Add(registry.ProofEntry{
	Name:  "OneMul",
	Key:   "prop_51c5d9e11703b012",
	Build: RingAtUniverse.Law("∀x:A. R.one * x = x", OneMulOn),
})}

// MulOneOn — one is a right identity of the product.
var MulOneOn = mulOneOnThm{family.Add(registry.ProofEntry{
	Name: "MulOneOn",
	Key:  "prop_11cde31a4daa6fb4",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "x * R.one = x",
	}),
})}

// LeftDistribOn — the product distributes over the sum from the left.
var LeftDistribOn = leftDistribOnThm{family.Add(registry.ProofEntry{
	Name: "LeftDistribOn",
	Key:  "prop_b289a04769c634db",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
		},
		Conclusion: "x * (y + z) = x * y + x * z",
	}),
})}

// RightDistribOn — the product distributes over the sum from the right.
var RightDistribOn = rightDistribOnThm{family.Add(registry.ProofEntry{
	Name: "RightDistribOn",
	Key:  "prop_ebda592a70a3a178",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
		},
		Conclusion: "(x + y) * z = x * z + y * z",
	}),
})}

// SubAddNegOn — subtraction is addition of the negation.
var SubAddNegOn = subAddNegOnThm{family.Add(registry.ProofEntry{
	Name: "SubAddNegOn",
	Key:  "prop_e7ea82b129330ee6",
	Build: RingOn.Axiom(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x - y = x + -y",
	}),
})}

// ---------------------------------------------------------------------------
// What zero does to a product
// ---------------------------------------------------------------------------

// MulLeftZeroOn — zero absorbs a product from the left: zero · x is x under
// the sum zero + zero, so it is its own double, and the only element of a
// group that is its own double is the identity.
var MulLeftZeroOn = mulLeftZeroOnThm{family.Add(registry.ProofEntry{
	Name: "MulLeftZeroOn",
	Key:  "prop_a30343ade93143ea",
	Build: RingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "R.zero * x = R.zero",
	},
		func(a *Argument, ring RingFact[on.R], x *Member[A, on.R]) {
			// The group on c is read as a value, never made resident: its
			// `*` would meet the ring's.
			additive := abelian_group.GroupOn.Read(AddGroupOn.Read(ring))
			zeroIn := group.OneIn.Read(additive)
			double := a.Have(
				"zero · x is its own double",
				"R.zero * x + R.zero * x = R.zero * x",
				CalcEq(
					Leg(
						a.TermAs[A]("(R.zero + R.zero) * x"),
						"the two copies are x under the sum zero + zero",
						By(RightDistribOn, ring, x, zeroIn)),
					FinalLeg(
						"and zero + zero is zero",
						Simp(Fwd(group.LeftIdentityOn.Read(additive)), Fwd(zeroIn)),
						Basic()),
				))
			a.Show(
				"an element of a group that is its own double is the identity",
				By(double, group.IdempotentIsOneOn.Read(additive), ring, zeroIn, x, MulIn))
		}),
})}

// MulRightZeroOn — zero absorbs a product from the right, by the same
// argument with the product distributed from the left.
var MulRightZeroOn = mulRightZeroOnThm{family.Add(registry.ProofEntry{
	Name: "MulRightZeroOn",
	Key:  "prop_c52090c799fd1a7c",
	Build: RingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "x * R.zero = R.zero",
	},
		func(a *Argument, ring RingFact[on.R], x *Member[A, on.R]) {
			additive := abelian_group.GroupOn.Read(AddGroupOn.Read(ring))
			zeroIn := group.OneIn.Read(additive)
			double := a.Have(
				"x · zero is its own double",
				"x * R.zero + x * R.zero = x * R.zero",
				CalcEq(
					Leg(
						a.TermAs[A]("x * (R.zero + R.zero)"),
						"the two copies are x times the sum zero + zero",
						By(LeftDistribOn, ring, x, zeroIn)),
					FinalLeg(
						"and zero + zero is zero",
						Simp(Fwd(group.LeftIdentityOn.Read(additive)), Fwd(zeroIn)),
						Basic()),
				))
			a.Show(
				"an element of a group that is its own double is the identity",
				By(double, group.IdempotentIsOneOn.Read(additive), ring, zeroIn, x, MulIn))
		}),
})}
