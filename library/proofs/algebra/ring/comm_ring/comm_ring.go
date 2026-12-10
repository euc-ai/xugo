// comm_ring.go — the chapter: a commutative ring with one, and the ring
// on a set.
//
// Every law of the ring is proved once, on a carrier set c, and stated
// beside it on the whole type as the view of that proof
// (CommRingAtUniverse; constitution §Structures, "One proof per law").
// The three projections onto the additive group and the two monoids are
// axioms or laws of each form; the fold laws stay on the whole type,
// where the fold lives, and the alternating-sign laws on the carrier,
// where every reader states them.

package comm_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The structures and their axioms
// ---------------------------------------------------------------------------

// CommRing — a commutative ring on the whole type: a ring whose product
// commutes, using the operations held in R. Its carrier field does not
// restrict these axioms.
var CommRing = commRingThm{family.DefineStructure(registry.DefEntry{
	Name: "CommRing", Key: "prop_8720e6ff3f7c7fda", Const: "comm_ring", Subject: "R",
	Type: "ring_ops(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). comm_ring(R) ⇔ ring(R) ∧ (∀x y:A. R.mul(x, y) = R.mul(y, x))",
	},
})}

// CommRingOn — a commutative ring on R.carrier: a ring on the carrier
// whose product commutes there.
var CommRingOn = commRingOnThm{family.DefineStructure(registry.DefEntry{
	Name:  "CommRingOn",
	Key:   "prop_c247aef125f9ae4c",
	Const: "comm_ring_on", Subject: "R",
	Type: "ring_ops(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"    comm_ring_on(R) ⇔ " +
			"    ring_on(R) ∧ (∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ R.mul(x, y) = R.mul(y, x))",
	},
})}

// CommRingOnUniverse — a ring on the whole type is the carrier ring
// obtained by retaining its operations and replacing its carrier by 𝕌.
var CommRingOnUniverse = commRingOnUniverseThm{family.Add(registry.ProofEntry{
	Name: "CommRingOnUniverse", Key: "prop_f6dc7a8fdd02a70b",
	Build: family.Theorem("∀R:ring_ops(A). comm_ring(R) ⇔ comm_ring_on(restrict_ring(R, 𝕌))",
		func(a *Argument, R *Expr[RingOps[A]]) {
			a.Show(
				"the ring is the ring on 𝕌, and commutativity loses its guards",
				Unfold(CommRing),
				Unfold(CommRingOn),
				Simp(Fwd(ring.RingOnUniverse), Fwd(module_record.RestrictRingDef), Fwd(set_basic.InUniv)),
				Basic())
		}),
})}

// CommRingAtUniverse — the whole-type view of a law proved on the carrier.
var CommRingAtUniverse = CommRing.AtUniverseRecord(
	CommRingOn, CommRingOnUniverse, "restrict_ring(R, 𝕌)", set_basic.InUniv)

// Ring — a commutative ring is a ring: the sub-structure at which the
// ring chapter's laws apply.
var Ring = ringThm{family.Add(registry.ProofEntry{
	Name:  "Ring",
	Key:   "prop_3e0a42c6027bbf44",
	Build: CommRing.Axiom("ring(R)"),
})}

// RingOn — a commutative ring on c is a ring on c.
var RingOn = ringOnThm{family.Add(registry.ProofEntry{
	Name:  "RingOn",
	Key:   "prop_8a5d8b0916cebd10",
	Build: CommRingOn.Axiom("ring_on(R)"),
})}

// MulCommOn — the product commutes on the carrier.
var MulCommOn = mulCommOnThm{family.Add(registry.ProofEntry{
	Name: "MulCommOn",
	Key:  "prop_514a2990e164c267",
	Build: CommRingOn.Axiom(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x * y = y * x",
	}),
})}

// MulComm — the product commutes on the whole type.
var MulComm = mulCommThm{family.Add(registry.ProofEntry{
	Name:  "MulComm",
	Key:   "prop_a7b0752388afb75a",
	Build: CommRing.Axiom("∀x y:A. x * y = y * x"),
})}

// CommRingOnMonoidIff — a commutative ring on c is an abelian group and a
// commutative monoid on c joined by one distributive law, with the
// difference the sum with the negation: commutativity gives the product's
// right identity and its right distributive law from the left ones.
var CommRingOnMonoidIff = commRingOnMonoidIffThm{family.Add(registry.ProofEntry{
	Name: "CommRingOnMonoidIff",
	Key:  "prop_d6dc515bf8a5092c",
	Build: family.Theorem("∀R:ring_ops(A). "+
		"    comm_ring_on(R) ⇔ "+
		"    abelian_group_on(additive_group(R)) ∧ "+
		"    comm_monoid_on(R.carrier, R.mul, R.one) ∧ "+
		"    (∀x y z:A. "+
		"        x ∈ R.carrier ∧ y ∈ R.carrier ∧ z ∈ R.carrier ⇒ "+
		"        R.mul(x, R.add(y, z)) = R.add(R.mul(x, y), R.mul(x, z))) ∧ "+
		"    (∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ R.sub(x, y) = R.add(x, R.neg(y)))",
		func(a *Argument, R *Expr[RingOps[A]]) {
			a.Iff()
			a.Backward(
				"an abelian group and a commutative monoid joined by distributivity are a commutative ring",
				func(b *Argument, parts Fact) {
					facts := b.Conjuncts(
						parts,
						"the additive group",
						"the multiplicative monoid",
						"distributivity from the left",
						"and the difference")
					additive, monoid, distributes, difference := facts[0], facts[1], facts[2], facts[3]
					commutes := Read(comm_monoid.CommOn, monoid)
					rightDistributes := b.Have(
						"the product distributes from the right",
						Statement{
							Binders: "∀x y z:A.",
							Hypotheses: []string{
								"x ∈ R.carrier",
								"y ∈ R.carrier",
								"z ∈ R.carrier",
							},
							Conclusion: "R.mul(R.add(x, y), z) = R.add(R.mul(x, z), R.mul(y, z))",
						},
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							c.FixAs[A]("y")
							c.FixAs[A]("z")
							members := c.Assume()
							swing := c.Have(
								"the product swings around",
								"R.mul(R.add(x, y), z) = R.mul(z, R.add(x, y))",
								By(commutes, members, Read(comm_monoid.OpIn, Read(abelian_group.MonoidOn, additive))))
							left := c.Have(
								"z · x is x · z",
								"R.mul(z, x) = R.mul(x, z)",
								By(commutes, members))
							right := c.Have(
								"and z · y is y · z",
								"R.mul(z, y) = R.mul(y, z)",
								By(commutes, members))
							c.Show(
								"swing the product around, distribute from the left, swing each summand back",
								swing.Rw(),
								Simp(Fwd(distributes)),
								left.Rw(),
								right.Rw(),
								Basic())
						}))
					b.Do(Unfold(CommRingOn), Unfold(ring.RingOn), SplitConjAll(
						Case(
							"the additive group is the one given",
							By(additive)),
						Case(
							"one lies in c, being the monoid's identity",
							By(Read(comm_monoid.IdentityIn, monoid))),
						Case(
							"c is closed under the product, being the monoid's carrier",
							By(Read(comm_monoid.OpIn, monoid))),
						Case(
							"the product associates, being the monoid's",
							By(Read(comm_monoid.AssocOn, monoid))),
						Case(
							"one is a left identity, being the monoid's",
							By(Read(comm_monoid.LeftIdentityOn, monoid))),
						Case(
							"one is a right identity: the product commutes",
							By(Read(comm_monoid.RightIdentityOn, monoid))),
						Case(
							"the product distributes from the left, as given",
							By(distributes)),
						Case(
							"and from the right, as shown",
							By(rightDistributes)),
						Case(
							"the difference is the sum with the negation, as given",
							By(difference)),
						Case(
							"the product commutes, being the monoid's",
							By(commutes)),
					))
				})
			a.Forward(
				"a commutative ring has its additive group, its "+
					"multiplicative monoid, distributivity and the difference",
				func(b *Argument, commutative Fact) {
					b.Show(
						"each is a law of the commutative ring",
						By(
							Read(AddGroupOn, commutative),
							Read(MulMonoidOn, commutative),
							Read(LeftDistribOn, commutative),
							Read(SubAddNegOn, commutative)))
				})
		}),
})}

// CommRingMonoidIff — a commutative ring on the whole type is an abelian
// group and a commutative monoid joined by one distributive law, with the
// difference the sum with the negation: CommRingOnMonoidIff on 𝕌, where
// every guard holds and each structure on a set is its whole-type form.
var CommRingMonoidIff = commRingMonoidIffThm{family.Add(registry.ProofEntry{
	Name: "CommRingMonoidIff",
	Key:  "prop_276edb7f107a56c6",
	Build: family.Theorem("∀R:ring_ops(A). "+
		"    comm_ring(R) ⇔ "+
		"    abelian_group(additive_group(R)) ∧ "+
		"    comm_monoid(R.mul, R.one) ∧ "+
		"    (∀x y z:A. R.mul(x, R.add(y, z)) = R.add(R.mul(x, y), R.mul(x, z))) ∧ "+
		"    (∀x y:A. R.sub(x, y) = R.add(x, R.neg(y)))",
		func(a *Argument, R *Expr[RingOps[A]]) {
			a.Show(
				"the ring on 𝕌 in its monoid form: each structure on 𝕌 "+
					"is its whole-type form, and the laws lose their guards",
				Simp(
					Fwd(CommRingOnUniverse),
					Fwd(CommRingOnMonoidIff),
					Fwd(module_record.AdditiveGroupDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(abelian_group.AbelianGroupOnUniverse),
					Fwd(group.RestrictGroupDef),
					Fwd(comm_monoid.CommMonoidOnUniverse),
					Fwd(set_basic.InUniv)),
				Basic())
		}),
})}

// AddGroup — the additive structure is an abelian group: the ring's.
var AddGroup = addGroupThm{family.Add(registry.ProofEntry{
	Name: "AddGroup",
	Key:  "prop_52fb09f39e581b56",
	Build: CommRing.Law("abelian_group(additive_group(R))",
		func(a *Argument, commutative Fact) {
			a.Show(
				"the ring's additive group",
				By(Read(ring.AddGroup, Read(Ring, commutative))))
		}),
})}

// AddGroupOn — the additive structure on c is an abelian group on c: the
// ring's.
var AddGroupOn = addGroupOnThm{family.Add(registry.ProofEntry{
	Name: "AddGroupOn",
	Key:  "prop_b0b34b5cc5653cb0",
	Build: CommRingOn.Law("abelian_group_on(additive_group(R))",
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's additive group",
				By(ring.AddGroupOn.Read(RingOn.Read(commutative))))
		}),
})}

// AddMonoid — the additive structure's operation and identity form a
// commutative monoid: the group's own projection, stated once at the
// ring so that a consumer of an additive-monoid law at a ring cites one
// fact rather than chaining the two projections.
var AddMonoid = addMonoidThm{family.Add(registry.ProofEntry{
	Name: "AddMonoid",
	Key:  "prop_1a330e1670587b53",
	Build: CommRing.Law("comm_monoid(R.add, R.zero)",
		func(a *Argument, ring Fact) {
			a.Show(
				"the additive group's monoid",
				By(Read(abelian_group.Monoid, Read(AddGroup, ring))))
		}),
})}

// AddMonoidOn — the additive structure on c as a commutative monoid on
// c: the abelian group's own projection, stated once at the ring.
var AddMonoidOn = addMonoidOnThm{family.Add(registry.ProofEntry{
	Name: "AddMonoidOn",
	Key:  "prop_e8afa8a5ef87d42a",
	Build: CommRingOn.Law("comm_monoid_on(R.carrier, R.add, R.zero)",
		func(a *Argument, ring CommRingFact[on.R]) {
			a.Show(
				"the additive group's monoid",
				By(Read(abelian_group.MonoidOn, Read(AddGroupOn, ring))))
		}),
})}

// MulMonoid — the multiplicative structure is a commutative monoid: the
// ring's product associates and has one on the left, and here it
// commutes.
var MulMonoid = mulMonoidThm{family.Add(registry.ProofEntry{
	Name: "MulMonoid",
	Key:  "prop_f28face7cf44c9ac",
	Build: CommRing.Law("comm_monoid(R.mul, R.one)",
		func(a *Argument, commutative Fact) {
			underlying := Read(Ring, commutative)
			a.Do(Unfold(comm_monoid.CommMonoid), SplitConjAll(
				Case(
					"the product commutes",
					By(MulComm, commutative)),
				Case(
					"it associates, being a ring's",
					By(Read(ring.MulAssoc, underlying))),
				Case(
					"one is its left identity, being the ring's",
					By(Read(ring.OneMul, underlying))),
			))
		}),
})}

// MulMonoidOn — the multiplicative structure on c is a commutative
// monoid on c: the ring's one and closure, its associative product with
// one on the left, and commutativity.
var MulMonoidOn = mulMonoidOnThm{family.Add(registry.ProofEntry{
	Name: "MulMonoidOn",
	Key:  "prop_7ce07cddc27cf98f",
	Build: CommRingOn.Law("comm_monoid_on(R.carrier, R.mul, R.one)",
		func(a *Argument, commutative CommRingFact[on.R]) {
			underlying := RingOn.Read(commutative)
			a.Do(Unfold(comm_monoid.CommMonoidOn), SplitConjAll(
				Case(
					"one lies in c, being the ring's",
					By(ring.OneIn.Read(underlying))),
				Case(
					"c is closed under the product, being the ring's carrier",
					By(ring.MulIn.Read(underlying))),
				Case(
					"the product commutes",
					By(MulCommOn, commutative)),
				Case(
					"it associates, being a ring's",
					By(ring.MulAssocOn.Read(underlying))),
				Case(
					"one is its left identity, being the ring's",
					By(ring.OneMulOn.Read(underlying))),
			))
		}),
})}

// The ring's closure laws, read through its two sub-structures: what a
// proof names beside a law asking a formed term's membership, so the
// rung decides it from the ring fact alone.

// ZeroIn — zero lies in the carrier.
var ZeroIn = zeroInThm{family.Add(registry.ProofEntry{
	Name: "ZeroIn",
	Key:  "prop_f498000d04e9e29f",
	Build: CommRingOn.Law("R.zero ∈ R.carrier",
		func(a *Argument, ring CommRingFact[on.R]) {
			a.Show(
				"the additive group's identity",
				By(Read(group.OneIn, Read(abelian_group.GroupOn, Read(AddGroupOn, ring)))))
		}),
})}

// AddIn — the carrier is closed under the sum.
var AddIn = addInThm{family.Add(registry.ProofEntry{
	Name: "AddIn",
	Key:  "prop_a12b7ae060db7a01",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x + y ∈ R.carrier",
	},
		func(a *Argument, ring CommRingFact[on.R]) {
			a.Show(
				"the additive group's closure",
				By(Read(group.MulIn, Read(abelian_group.GroupOn, Read(AddGroupOn, ring)))))
		}),
})}

// NegIn — the carrier is closed under the negation.
var NegIn = negInThm{family.Add(registry.ProofEntry{
	Name: "NegIn",
	Key:  "prop_3f4b5045b1d0a9df",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "-x ∈ R.carrier",
	},
		func(a *Argument, ring CommRingFact[on.R]) {
			a.Show(
				"the additive group's closure under the inverse",
				By(Read(group.InvIn, Read(abelian_group.GroupOn, Read(AddGroupOn, ring)))))
		}),
})}

// OneIn — one lies in the carrier: the ring's one.
var OneIn = oneInThm{family.Add(registry.ProofEntry{
	Name: "OneIn",
	Key:  "prop_c137647e7e0be73",
	Build: CommRingOn.Law("R.one ∈ R.carrier",
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's one",
				By(ring.OneIn.Read(RingOn.Read(commutative))))
		}),
})}

// MulIn — the carrier is closed under the product, being the ring's carrier.
var MulIn = mulInThm{family.Add(registry.ProofEntry{
	Name: "MulIn",
	Key:  "prop_fa5fe4640b31b4da",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x * y ∈ R.carrier",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's closure under the product",
				By(ring.MulIn.Read(RingOn.Read(commutative))))
		}),
})}

// SubIn — the carrier is closed under the difference: x - y is x + -y.
var SubIn = subInThm{family.Add(registry.ProofEntry{
	Name: "SubIn",
	Key:  "prop_b54748323e77b5f7",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x - y ∈ R.carrier",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			a.Show(
				"x - y is x + -y, a sum of members",
				Simp(Fwd(SubAddNegOn.Read(ring))),
				By(AddIn.Read(ring), NegIn.Read(ring), x, y))
		}),
})}

// SubAddCancelOn — adding back what was subtracted returns the first member.
var SubAddCancelOn = subAddCancelOnThm{family.Add(registry.ProofEntry{
	Name: "SubAddCancelOn",
	Key:  "prop_59b85ceb5e2c3f48",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x - y + y = x",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			a.Show(
				"−y and y cancel",
				ByArith(ring, x, y))
		}),
})}

// SubEqZeroIffOn — a difference of two members is zero exactly when they are
// equal.
var SubEqZeroIffOn = subEqZeroIffOnThm{family.Add(registry.ProofEntry{
	Name: "SubEqZeroIffOn",
	Key:  "prop_cca1ad57a6a2f458",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x - y = R.zero ⇔ x = y",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			a.Iff()
			a.Forward(
				"adding y to both sides of x − y = 0 gives x = y",
				func(b *Argument, zero Fact) {
					b.Show(
						"x is x − y + y",
						ByArith(ring, x, y, zero))
				})
			a.Backward(
				"the difference of a member with itself is zero",
				func(b *Argument, equal Fact) {
					b.Show(
						"x − x is zero",
						ByArith(ring, x, y, equal))
				})
		}),
})}

// ClosedSubsetRingOn — a subset of the carrier holding zero and one and
// closed under the sum, the negation and the product is a ring on its own
// set: each axiom on T is the axiom on c read at members of T, and the
// closure conditions are the hypotheses.
var ClosedSubsetRingOn = closedSubsetRingOnThm{family.Add(registry.ProofEntry{
	Name: "ClosedSubsetRingOn",
	Key:  "prop_6ca55f22feb34523",
	Build: CommRingOn.Law(Statement{
		Binders: "∀T:set(A).",
		Hypotheses: []string{
			"T ⊆ R.carrier",
			"R.zero ∈ T",
			"∀x y:A. x ∈ T ∧ y ∈ T ⇒ x + y ∈ T",
			"∀x:A. x ∈ T ⇒ -x ∈ T",
			"R.one ∈ T",
			"∀x y:A. x ∈ T ∧ y ∈ T ⇒ x * y ∈ T",
		},
		Conclusion: "comm_ring_on(restrict_ring(R, T))",
	},
		func(a *Argument, ring CommRingFact[on.R], T *Expr[Set[A]], closed Fact) {
			parts := a.Conjuncts(
				closed,
				"T lies in c",
				"T holds zero",
				"T is closed under the sum",
				"and under the negation",
				"T holds one",
				"and T is closed under the product")
			inC := a.Unfolded(parts[0], set_basic.SubsetDef)
			abelian := AddGroupOn.Read(ring)
			additive := abelian_group.GroupOn.Read(abelian)
			multiplicative := MulMonoidOn.Read(ring)
			// Each axiom on T is had before the group and monoid predicates
			// are unfolded: the unfolding opens those on c as well.
			addAssoc := a.Have(
				"the sum associates on T",
				"∀x y z:A. x ∈ T ∧ y ∈ T ∧ z ∈ T ⇒ x + (y + z) = x + y + z",
				By(group.AssocOn.Read(additive), inC))
			addZero := a.Have(
				"zero is a left identity on T",
				"∀x:A. x ∈ T ⇒ R.zero + x = x",
				By(group.LeftIdentityOn.Read(additive), inC))
			addNeg := a.Have(
				"-x is a left inverse of x on T",
				"∀x:A. x ∈ T ⇒ -x + x = R.zero",
				By(group.LeftInverseOn.Read(additive), inC))
			addComm := a.Have(
				"the sum commutes on T",
				"∀x y:A. x ∈ T ∧ y ∈ T ⇒ x + y = y + x",
				By(abelian_group.CommOn.Read(abelian), inC))
			mulAssoc := a.Have(
				"the product associates on T",
				"∀x y z:A. x ∈ T ∧ y ∈ T ∧ z ∈ T ⇒ x * (y * z) = x * y * z",
				By(comm_monoid.AssocOn.Read(multiplicative), inC))
			mulOne := a.Have(
				"one is a left identity on T",
				"∀x:A. x ∈ T ⇒ R.one * x = x",
				By(comm_monoid.LeftIdentityOn.Read(multiplicative), inC))
			mulComm := a.Have(
				"the product commutes on T",
				"∀x y:A. x ∈ T ∧ y ∈ T ⇒ x * y = y * x",
				By(comm_monoid.CommOn.Read(multiplicative), inC))
			distributes := a.Have(
				"the product distributes over the sum on T",
				"∀x y z:A. x ∈ T ∧ y ∈ T ∧ z ∈ T ⇒ x * (y + z) = x * y + x * z",
				By(LeftDistribOn.Read(ring), inC))
			subtraction := a.Have(
				"the difference is the sum with the negation on T",
				"∀x y:A. x ∈ T ∧ y ∈ T ⇒ x - y = x + -y",
				By(SubAddNegOn.Read(ring), inC))
			a.Show(
				"so T is a ring on its own set: in its monoid form, "+
					"comm_ring_on(T) asks T's closure conditions and these nine axioms",
				Simp(Fwd(CommRingOnMonoidIff)),
				Unfold(abelian_group.AbelianGroupOn),
				Unfold(group.GroupOn),
				Unfold(comm_monoid.CommMonoidOn),
				By(
					parts[1],
					parts[2],
					parts[3],
					parts[4],
					parts[5],
					addAssoc,
					addZero,
					addNeg,
					addComm,
					mulAssoc,
					mulOne,
					mulComm,
					distributes,
					subtraction))
		}),
})}

// LeftDistribOn — multiplication distributes over addition, from the
// left: the ring's law.
var LeftDistribOn = leftDistribOnThm{family.Add(registry.ProofEntry{
	Name: "LeftDistribOn",
	Key:  "prop_b3bac3732c7df305",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
		},
		Conclusion: "x * (y + z) = x * y + x * z",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's distributive law",
				By(ring.LeftDistribOn.Read(RingOn.Read(commutative))))
		}),
})}

// LeftDistrib — LeftDistribOn on the whole type.
var LeftDistrib = leftDistribThm{family.Add(registry.ProofEntry{
	Name:  "LeftDistrib",
	Key:   "prop_be271bb774435072",
	Build: CommRingAtUniverse.Law("∀x y z:A. x * (y + z) = x * y + x * z", LeftDistribOn),
})}

// SubAddNegOn — subtraction is addition of the negation: the ring's own
// spelling of the difference, so that a difference on any carrier reads
// through the additive group.
var SubAddNegOn = subAddNegOnThm{family.Add(registry.ProofEntry{
	Name: "SubAddNegOn",
	Key:  "prop_2e344404a7936063",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x - y = x + -y",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's subtraction law",
				By(ring.SubAddNegOn.Read(RingOn.Read(commutative))))
		}),
})}

// SubAddNeg — SubAddNegOn on the whole type.
var SubAddNeg = subAddNegThm{family.Add(registry.ProofEntry{
	Name:  "SubAddNeg",
	Key:   "prop_30802dcad1e5d29a",
	Build: CommRingAtUniverse.Law("∀x y:A. x - y = x + -y", SubAddNegOn),
})}

// ---------------------------------------------------------------------------
// What the two operations say to each other
// ---------------------------------------------------------------------------

// Every proof here works on the carrier: the two monoids on c are had
// as facts, so that a term the argument forms — a sum, a product, a
// negation — lies in c by their closure axioms, named where a law asks.

// RightDistribOn — multiplication distributes over addition from the right:
// the ring's law.
var RightDistribOn = rightDistribOnThm{family.Add(registry.ProofEntry{
	Name: "RightDistribOn",
	Key:  "prop_1c081c9b621627f5",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"z ∈ R.carrier",
		},
		Conclusion: "(x + y) * z = x * z + y * z",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"the ring's distributive law from the right",
				By(ring.RightDistribOn.Read(RingOn.Read(commutative))))
		}),
})}

// RightDistrib — RightDistribOn on the whole type.
var RightDistrib = rightDistribThm{family.Add(registry.ProofEntry{
	Name:  "RightDistrib",
	Key:   "prop_e26f66d466427c83",
	Build: CommRingAtUniverse.Law("∀x y z:A. (x + y) * z = x * z + y * z", RightDistribOn),
})}

// MulLeftZeroOn — zero absorbs multiplication from the left: the ring's law.
var MulLeftZeroOn = mulLeftZeroOnThm{family.Add(registry.ProofEntry{
	Name: "MulLeftZeroOn",
	Key:  "prop_4fab5b63d84423f",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "R.zero * x = R.zero",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"zero absorbs a product in any ring",
				By(ring.MulLeftZeroOn.Read(RingOn.Read(commutative))))
		}),
})}

// MulLeftZero — MulLeftZeroOn on the whole type.
var MulLeftZero = mulLeftZeroThm{family.Add(registry.ProofEntry{
	Name:  "MulLeftZero",
	Key:   "prop_42a21eb65d29314",
	Build: CommRingAtUniverse.Law("∀x:A. R.zero * x = R.zero", MulLeftZeroOn),
})}

// MulLeftNeg — a negation passes out of a product on the left. In the
// additive group the inverse is characterised by what it annihilates,
// so mul(neg(x), y) is neg(mul(x, y)) as soon as the two products sum
// to zero — and they do: distributivity gathers them into a single
// product whose left factor is the inverse pair add(neg(x), x), which
// is zero, and zero absorbs.
// MulLeftNegOn — a negation passes out of a product from the left.
var MulLeftNegOn = mulLeftNegOnThm{family.Add(registry.ProofEntry{
	Name: "MulLeftNegOn",
	Key:  "prop_e3ba3e9abaa078cc",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "-x * y = -(x * y)",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			// The group on c is read as a value, never made resident: its
			// `*` would meet the ring's.
			additive := Read(abelian_group.GroupOn, Read(AddGroupOn, ring))
			mulMonoid := a.Have(
				"the multiplicative monoid on c",
				"comm_monoid_on(R.carrier, R.mul, R.one)",
				By(MulMonoidOn, ring))
			vanishes := a.Have(
				"the two products cancel each other",
				"-x * y + x * y = R.zero",
				CalcEq(
					Leg(
						a.TermAs[A]("(-x + x) * y"),
						"distributivity backwards: the two products share the factor y",
						Simp(Rev(RightDistribOn), Fwd(group.InvIn.Read(additive))),
						Basic()),
					Leg(
						a.TermAs[A]("R.zero * y"),
						"and the left factor is the inverse pair, which is zero",
						Simp(Fwd(group.LeftInverseOn.Read(additive))),
						Basic()),
					FinalLeg(
						"zero absorbs on the left",
						By(MulLeftZeroOn, ring, x, y)),
				))
			a.Show(
				"a summand that cancels x * y is its inverse",
				By(
					vanishes,
					group.InvUniqueOn.Read(additive),
					x,
					y,
					group.InvIn.Read(additive),
					mulMonoid,
					comm_monoid.OpIn))
		}),
})}

// MulLeftNeg — MulLeftNegOn on the whole type.
var MulLeftNeg = mulLeftNegThm{family.Add(registry.ProofEntry{
	Name:  "MulLeftNeg",
	Key:   "prop_55c6c3ae7158176c",
	Build: CommRingAtUniverse.Law("∀x y:A. -x * y = -(x * y)", MulLeftNegOn),
})}

// MulRightZeroOn — zero absorbs multiplication from the right: the ring's
// law.
var MulRightZeroOn = mulRightZeroOnThm{family.Add(registry.ProofEntry{
	Name: "MulRightZeroOn",
	Key:  "prop_2a10ae2e9ffc320b",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "x * R.zero = R.zero",
	},
		func(a *Argument, commutative CommRingFact[on.R]) {
			a.Show(
				"zero absorbs a product in any ring",
				By(ring.MulRightZeroOn.Read(RingOn.Read(commutative))))
		}),
})}

// MulRightZero — MulRightZeroOn on the whole type.
var MulRightZero = mulRightZeroThm{family.Add(registry.ProofEntry{
	Name:  "MulRightZero",
	Key:   "prop_2135ed96f7b1b211",
	Build: CommRingAtUniverse.Law("∀x:A. x * R.zero = R.zero", MulRightZeroOn),
})}

// MulRightNeg — a negation passes out of a product on the right, by
// commuting it to the left and back.
// MulRightNegOn — a negation passes out of a product from the right.
var MulRightNegOn = mulRightNegOnThm{family.Add(registry.ProofEntry{
	Name: "MulRightNegOn",
	Key:  "prop_288553dd1b2fe303",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "x * -y = -(x * y)",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			additive := Read(abelian_group.GroupOn, Read(AddGroupOn, ring))
			commute := Read(comm_monoid.CommOn, Read(MulMonoidOn, ring))
			swap := a.Have(
				"the product commutes",
				"x * -y = -y * x",
				By(commute, x, y, group.InvIn.Read(additive)))
			back := a.Have(
				"and so does the one under the negation",
				"y * x = x * y",
				By(commute, x, y))
			a.Show(
				"commute, pass the negation out on the left, commute back",
				swap.Rw(),
				Simp(Fwd(MulLeftNegOn)),
				back.Rw(),
				Basic())
		}),
})}

// MulRightNeg — MulRightNegOn on the whole type.
var MulRightNeg = mulRightNegThm{family.Add(registry.ProofEntry{
	Name:  "MulRightNeg",
	Key:   "prop_9ac75d8a30776a93",
	Build: CommRingAtUniverse.Law("∀x y:A. x * -y = -(x * y)", MulRightNegOn),
})}

// MulNegNeg — two negations in a product cancel: each passes out, and
// the inverse is an involution.
// MulNegNegOn — two negations in a product cancel.
var MulNegNegOn = mulNegNegOnThm{family.Add(registry.ProofEntry{
	Name: "MulNegNegOn",
	Key:  "prop_7f954e5ded40271b",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
			"y ∈ R.carrier",
		},
		Conclusion: "-x * -y = x * y",
	},
		func(a *Argument, ring CommRingFact[on.R], x, y *Member[A, on.R]) {
			additive := Read(abelian_group.GroupOn, Read(AddGroupOn, ring))
			a.Have(
				"the multiplicative monoid on c",
				"comm_monoid_on(R.carrier, R.mul, R.one)",
				By(MulMonoidOn, ring))
			a.Show(
				"pass both negations out of the product; they cancel",
				Simp(
					Fwd(MulLeftNegOn),
					Fwd(MulRightNegOn),
					Fwd(group.InvInvOn.Read(additive)),
					Fwd(group.InvIn.Read(additive)),
					Fwd(comm_monoid.OpIn)),
				Basic())
		}),
})}

// MulNegNeg — MulNegNegOn on the whole type.
var MulNegNeg = mulNegNegThm{family.Add(registry.ProofEntry{
	Name:  "MulNegNeg",
	Key:   "prop_7e9e56471796ea5",
	Build: CommRingAtUniverse.Law("∀x y:A. -x * -y = x * y", MulNegNegOn),
})}

// NegOneMul — negation is multiplication by the negative of one: the
// negation passes out of the product, leaving one times x.
// NegOneMulOn — multiplication by negative one negates.
var NegOneMulOn = negOneMulOnThm{family.Add(registry.ProofEntry{
	Name: "NegOneMulOn",
	Key:  "prop_3a6a9c2c9906bd8f",
	Build: CommRingOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ R.carrier",
		},
		Conclusion: "-R.one * x = -x",
	},
		func(a *Argument, ring CommRingFact[on.R], x *Member[A, on.R]) {
			mulMonoid := a.Have(
				"the multiplicative monoid on c, whose identity lies in c",
				"comm_monoid_on(R.carrier, R.mul, R.one)",
				By(MulMonoidOn, ring))
			a.Show(
				"pass the negation out, then one is the identity",
				Simp(
					Fwd(MulLeftNegOn),
					Fwd(comm_monoid.LeftIdentityOn.Read(mulMonoid)),
					Fwd(comm_monoid.IdentityIn)),
				Basic())
		}),
})}

// NegOneMul — NegOneMulOn on the whole type.
var NegOneMul = negOneMulThm{family.Add(registry.ProofEntry{
	Name:  "NegOneMul",
	Key:   "prop_86580fd9f4b38a6b",
	Build: CommRingAtUniverse.Law("∀x:A. -R.one * x = -x", NegOneMulOn),
})}

// ---------------------------------------------------------------------------
// Powers of a negation
// ---------------------------------------------------------------------------
//
// The ring's power is its multiplicative monoid's
// (comm_monoid.MonoidPowDef), spelled with the ring's components: the
// short `x ^ n` reads `op` and `e`, and here they are `mul` and `one`.

// NegPowEven — an even power forgets the sign: (−x)²ⁿ = ((−x)²)ⁿ and
// x²ⁿ = (x²)ⁿ, and the two squares agree, (−x)·(−x) = x·x.
var NegPowEven = negPowEvenThm{family.Add(registry.ProofEntry{
	Name: "NegPowEven",
	Key:  "prop_1e45b078e2d6c75e",
	Build: CommRing.Law("∀x:A. ∀n:num. "+
		"    monoid_pow(R.mul, R.one, -x, 2 * n) = monoid_pow(R.mul, R.one, x, 2 * n)",
		func(a *Argument, ring Fact, x, n Term) {
			monoid := Read(MulMonoid, ring)
			negEven := a.Have(
				"(−x)²ⁿ is ((−x)²)ⁿ",
				"monoid_pow(R.mul, R.one, -x, 2 * n) = "+
					"monoid_pow(R.mul, R.one, monoid_pow(R.mul, R.one, -x, 2), n)",
				By(comm_monoid.PowPow.Read(monoid)))
			even := a.Have(
				"x²ⁿ is (x²)ⁿ",
				"monoid_pow(R.mul, R.one, x, 2 * n) = monoid_pow(R.mul, R.one, monoid_pow(R.mul, R.one, x, 2), n)",
				By(comm_monoid.PowPow.Read(monoid)))
			negTwo := a.Have(
				"(−x)² is (−x)·(−x)",
				"monoid_pow(R.mul, R.one, -x, 2) = -x * -x",
				By(comm_monoid.PowTwo.Read(monoid)))
			two := a.Have(
				"x² is x·x",
				"monoid_pow(R.mul, R.one, x, 2) = x * x",
				By(comm_monoid.PowTwo.Read(monoid)))
			square := a.Have(
				"and the two squares agree",
				"-x * -x = x * x",
				By(Read(MulNegNeg, ring)))
			a.Show(
				"both are the n-th power of one square",
				negEven.Rw(),
				even.Rw(),
				negTwo.Rw(),
				two.Rw(),
				square.Rw(),
				Basic())
		}),
})}

// NegPowOdd — an odd power keeps the sign: (−x)²ⁿ⁺¹ is −x times the even
// power, which forgets the sign, and the negation passes out of the
// product.
var NegPowOdd = negPowOddThm{family.Add(registry.ProofEntry{
	Name: "NegPowOdd",
	Key:  "prop_d07d0cbb52773b17",
	Build: CommRing.Law("∀x:A. ∀n:num. "+
		"    monoid_pow(R.mul, R.one, -x, 2 * n + 1) = -monoid_pow(R.mul, R.one, x, 2 * n + 1)",
		func(a *Argument, ring Fact, x, n Term) {
			negOdd := a.Have(
				"(−x)²ⁿ⁺¹ is −x times (−x)²ⁿ",
				"monoid_pow(R.mul, R.one, -x, 2 * n + 1) = -x * monoid_pow(R.mul, R.one, -x, 2 * n)",
				Simp(Rev(nat_arith.Add1)),
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			odd := a.Have(
				"x²ⁿ⁺¹ is x times x²ⁿ",
				"monoid_pow(R.mul, R.one, x, 2 * n + 1) = x * monoid_pow(R.mul, R.one, x, 2 * n)",
				Simp(Rev(nat_arith.Add1)),
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			even := a.Have(
				"the even power forgets the sign",
				"monoid_pow(R.mul, R.one, -x, 2 * n) = monoid_pow(R.mul, R.one, x, 2 * n)",
				By(NegPowEven, ring))
			a.Show(
				"so the sign of −x passes out of the product",
				negOdd.Rw(),
				odd.Rw(),
				even.Rw(),
				By(Read(MulLeftNeg, ring)))
		}),
})}

// ZeroPowOn — a positive power of zero is zero: 0ⁿ⁺¹ = 0 · 0ⁿ, and zero
// times a member of the carrier is zero.
var ZeroPowOn = zeroPowOnThm{family.Add(registry.ProofEntry{
	Name: "ZeroPowOn",
	Key:  "prop_20359bb6a19f5ea",
	Build: CommRingOn.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"0 < n",
		},
		Conclusion: "monoid_pow(R.mul, R.one, R.zero, n) = R.zero",
	},
		func(a *Argument, ring CommRingFact[on.R], n *Expr[Nat], positive Fact) {
			j, predecessor := a.ObtainAs[Nat](
				"a positive exponent is a successor",
				"∃j:num. n = suc(j)",
				ByArith(positive, peano.Cases.At(n)))
			zero := a.TermAs[A]("R.zero")
			lower := a.TermAs[A]("monoid_pow(R.mul, R.one, R.zero, j)")
			lowerIn := a.Have(
				"the lower power of zero lies in the carrier",
				"monoid_pow(R.mul, R.one, R.zero, j) ∈ R.carrier",
				By(ZeroIn.Read(ring), comm_monoid.PowIn.Read(MulMonoidOn.Read(ring)).AsFact().At(zero, j)))
			a.Show(
				"the power is zero times the lower power, which is zero",
				By(predecessor, lowerIn, comm_monoid.MonoidPowDef, MulLeftZeroOn.Read(ring).AsFact().At(lower)))
		}),
})}

// ---------------------------------------------------------------------------
// The alternating signs
// ---------------------------------------------------------------------------
//
// The signs one, −one, one, … of the ring, group.AlternatingSignDef at
// its one and negation: they lie in the carrier, follow the exponent law,
// square to one, and cancel in adjacent pairs.

// AlternatingSignIn — the signs lie in the ring's carrier: they are the
// ring's one negated again and again, which stays in the carrier of the
// additive group (group.AlternatingSignIn).
var AlternatingSignIn = alternatingSignInThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSignIn",
	Key:  "prop_31caed4a7e0355ac",
	Build: CommRingOn.Law("∀i:num. alternating_sign(i) ∈ R.carrier",
		func(a *Argument, ring CommRingFact[on.R], i *Expr[Nat]) {
			a.Show(
				"the ring's one negated i times stays in the additive group",
				By(
					OneIn.Read(ring),
					group.AlternatingSignIn.Read(abelian_group.GroupOn.Read(AddGroupOn.Read(ring)))))
		}),
})}

// AlternatingSignAdd — the alternating signs follow the exponent law:
// the sign at p + j is the product of the signs at p and at j. By
// induction on j: at 0 the right factor is one, and one step further
// negates both sides, the negation passing out of the right factor.
var AlternatingSignAdd = alternatingSignAddThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSignAdd",
	Key:  "prop_160c09e614297412",
	Build: CommRingOn.Law("∀p j:num. "+
		"    alternating_sign(p + j) = alternating_sign(p) * alternating_sign(j)",
		func(a *Argument, ring CommRingFact[on.R]) {
			signIn := AlternatingSignIn.Read(ring)
			a.Induct("j")
			a.Base(
				"the sign at 0 is one, so the right factor drops",
				func(b *Argument) {
					p := b.FixAs[Nat]("p")
					b.Show(
						"the sign at p times one is the sign at p",
						Simp(Fwd(group.AlternatingSignDef)),
						ByArith(ring, signIn.At(p)))
				})
			a.Step(
				"one step further negates both sides",
				func(b *Argument, ih Fact) {
					p := b.FixAs[Nat]("p")
					j := b.TermAs[Nat]("j")
					b.Show(
						"the negation of the product passes out of its right factor",
						Simp(Fwd(nat_arith.AddSuc), Fwd(group.AlternatingSignDef)),
						ByArith(ring, ih.At(p), signIn.At(p), signIn.At(j), signIn.At(b.TermAs[Nat]("p + j"))))
				})
		}),
})}

// AlternatingSignSquare — every alternating sign squares to one. By
// induction on n: one squares to one, and (−x)(−x) is x·x.
var AlternatingSignSquare = alternatingSignSquareThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSignSquare",
	Key:  "prop_f2772409e0b111c8",
	Build: CommRingOn.Law("∀n:num. alternating_sign(n) * alternating_sign(n) = R.one",
		func(a *Argument, ring CommRingFact[on.R]) {
			signIn := AlternatingSignIn.Read(ring)
			a.Induct("n")
			a.Base(
				"the sign at 0 is one, which squares to one",
				Simp(Fwd(group.AlternatingSignDef)),
				ByArith(ring, OneIn.Read(ring)))
			a.Step(
				"the sign at n + 1 negates the sign at n, and (−x)(−x) is x·x",
				func(b *Argument, ih Fact) {
					b.Show(
						"the square of the negation is the square",
						Simp(Fwd(group.AlternatingSignDef)),
						ByArith(ring, ih, signIn.At(b.TermAs[Nat]("n"))))
				})
		}),
})}

// AlternatingSignSuc — each alternating sign cancels against the next,
// the sign at n + 1 being the negation of the sign at n.
var AlternatingSignSuc = alternatingSignSucThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSignSuc",
	Key:  "prop_e55ff1827264c924",
	Build: CommRingOn.Law("∀n:num. alternating_sign(n + 1) + alternating_sign(n) = R.zero",
		func(a *Argument, ring CommRingFact[on.R], n *Expr[Nat]) {
			a.Show(
				"a sign plus its negation is zero",
				Simp(Rev(nat_arith.Add1), Fwd(group.AlternatingSignDef)),
				ByArith(ring, AlternatingSignIn.Read(ring).At(n)))
		}),
})}

// NegOnePowAlternatingSign — the powers of the negative of one are the
// alternating signs: by induction on n, both are one at 0, and one step
// further multiplies the power by −one, which negates it, and negates the
// sign.
var NegOnePowAlternatingSign = negOnePowAlternatingSignThm{family.Add(registry.ProofEntry{
	Name: "NegOnePowAlternatingSign",
	Key:  "prop_f3f173b9006412c5",
	Build: CommRingOn.Law("∀n:num. monoid_pow(R.mul, R.one, -R.one, n) = alternating_sign(n)",
		func(a *Argument, ring CommRingFact[on.R], n *Expr[Nat]) {
			signIn := AlternatingSignIn.Read(ring)
			a.Induct(n)
			a.Base(
				"both are one at 0",
				Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(group.AlternatingSignDef)),
				Basic())
			a.Step(
				"one step further multiplies the power by −one and negates the sign",
				func(b *Argument, ih Fact) {
					b.Show(
						"−one times a sign is its negation",
						Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(group.AlternatingSignDef)),
						ByArith(ring, ih, signIn.At(b.TermAs[Nat]("n"))))
				})
		}),
})}

// ---------------------------------------------------------------------------
// The ring's numerals, and the two fold laws a ring carries
// ---------------------------------------------------------------------------
//
// The additive powers of one are the ring's numerals (AddPowMulOn). Each
// of the ring's operations is a commutative monoid, so each folds: Σ and
// Π over any ring are the fold mechanism read at these two laws, with
// the neutral elements computed alongside.

// MonoidalMul — multiplication folds. Each of these four is the
// monoid chapter's law read at the ring's projected monoid — one
// reading, nothing searched.
var MonoidalMul = monoidalMulThm{family.Add(registry.ProofEntry{
	Name: "MonoidalMul",
	Key:  "prop_cea745fe23fdd5dc",
	Build: CommRing.Law("monoidal_op(R.mul)",
		func(a *Argument, ring Fact) {
			a.Show(
				"the multiplicative monoid folds",
				By(Read(comm_monoid.Monoidal, Read(MulMonoid, ring))))
		}),
})}

// NeutralMul — and it folds from one.
var NeutralMul = neutralMulThm{family.Add(registry.ProofEntry{
	Name: "NeutralMul",
	Key:  "prop_272d0accaa614a05",
	Build: CommRing.Law("neutral_elem(R.mul) = R.one",
		func(a *Argument, ring Fact) {
			a.Show(
				"the multiplicative monoid's identity",
				By(Read(comm_monoid.Neutral, Read(MulMonoid, ring))))
		}),
})}

// MonoidalAdd — addition folds: the additive group's monoid does.
var MonoidalAdd = monoidalAddThm{family.Add(registry.ProofEntry{
	Name: "MonoidalAdd",
	Key:  "prop_3737bd860e70dc4a",
	Build: CommRing.Law("monoidal_op(R.add)",
		func(a *Argument, ring Fact) {
			a.Show(
				"the additive group's monoid folds",
				By(Read(comm_monoid.Monoidal, Read(abelian_group.Monoid, Read(AddGroup, ring)))))
		}),
})}

// NeutralAdd — and it folds from zero.
var NeutralAdd = neutralAddThm{family.Add(registry.ProofEntry{
	Name: "NeutralAdd",
	Key:  "prop_85b24a4620d3036",
	Build: CommRing.Law("neutral_elem(R.add) = R.zero",
		func(a *Argument, ring Fact) {
			a.Show(
				"the additive group's identity",
				By(Read(comm_monoid.Neutral, Read(abelian_group.Monoid, Read(AddGroup, ring)))))
		}),
})}

// AddPowMulOn — the additive power of one at a product of exponents is
// the product of the powers: n copies of one, taken m times, is m·n
// copies. By induction on m; at the step the exponent grows by n and
// the power by one, and distributivity spreads the extra one over the n
// copies, every power lying in c (PowIn at the additive monoid). With
// PowAddOn at the additive monoid this makes the additive powers of one
// a copy of ℕ inside every commutative ring — the ring's numerals, which
// the arithmetic closer's structure ring folds coefficients with.
var AddPowMulOn = addPowMulOnThm{family.Add(registry.ProofEntry{
	Name: "AddPowMulOn",
	Key:  "prop_8968dac65d9ed3db",
	Build: CommRingOn.Law("∀m n:num. "+
		"    monoid_pow(R.add, R.zero, R.one, m * n) = "+
		"    monoid_pow(R.add, R.zero, R.one, m) * monoid_pow(R.add, R.zero, R.one, n)",
		func(a *Argument, ring CommRingFact[on.R], m, n Term) {
			additive := AddMonoidOn.Read(ring)
			multiplicative := MulMonoidOn.Read(ring)
			powers := comm_monoid.PowIn.Read(additive)
			a.Induct(m)
			a.Base(
				"at m = 0 both sides are R.zero: no copies of R.one, "+
					"and R.zero absorbs the n copies, which lie in R.carrier",
				Simp(Fwd(nat_arith.MulLeftZeroClause), Fwd(comm_monoid.MonoidPowDef)),
				Simp(Fwd(MulLeftZeroOn.Read(ring)), Fwd(powers), Fwd(OneIn.Read(ring))),
				Refl())
			a.Step(
				"one more copy of one: the exponent grows by n, and the extra one spreads over the n copies",
				func(d *Argument, ih Fact) {
					d.Do(Simp(Fwd(nat_arith.Mul), Fwd(comm_monoid.MonoidPowDef)),
						Simp(Fwd(comm_monoid.PowAddOn.Read(additive)), Fwd(OneIn.Read(ring))), ih.Rw(),
						Simp(
							Fwd(RightDistribOn.Read(ring)),
							Fwd(comm_monoid.LeftIdentityOn.Read(multiplicative)),
							Fwd(powers),
							Fwd(OneIn.Read(ring)),
							Fwd(MulIn.Read(ring))),
						By(comm_monoid.CommOn.Read(additive), powers, OneIn.Read(ring), MulIn.Read(ring)))
				})
		}),
})}

// AddPowMul — AddPowMulOn on the whole type.
var AddPowMul = addPowMulThm{family.Add(registry.ProofEntry{
	Name: "AddPowMul",
	Key:  "prop_fc26fed743794c51",
	Build: CommRingAtUniverse.Law(
		"∀m n:num. "+
			"    monoid_pow(R.add, R.zero, R.one, m * n) = "+
			"    monoid_pow(R.add, R.zero, R.one, m) * monoid_pow(R.add, R.zero, R.one, n)",
		AddPowMulOn),
})}
