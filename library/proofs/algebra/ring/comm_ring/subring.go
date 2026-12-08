// subring.go — subrings of a ring on a set: the subsets the ring's
// operations never leave, each a ring on its own set.

package comm_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Subrings
// ---------------------------------------------------------------------------

// SubringDef — a subset of R's carrier holding zero and one and closed
// under addition, negation and multiplication.
var SubringDef = subringDefThm{family.Define(registry.DefEntry{
	Name:  "SubringDef",
	Key:   "prop_8df50f1478d5e716",
	Const: "subring", Type: "ring_ops(A) → set(A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀S:set(A). " +
			"    subring(R, S) ⇔ " +
			"    S ⊆ R.carrier ∧ " +
			"    R.zero ∈ S ∧ " +
			"    R.one ∈ S ∧ " +
			"    (∀x y:A. x ∈ S ∧ y ∈ S ⇒ R.add(x, y) ∈ S) ∧ " +
			"    (∀x:A. x ∈ S ⇒ R.neg(x) ∈ S) ∧ " +
			"    (∀x y:A. x ∈ S ∧ y ∈ S ⇒ R.mul(x, y) ∈ S)",
	},
})}

// The conditions, each a law a proof cites instead of unfolding the
// definition. They ask nothing of the ring, so each spells the
// components.

// SubringSubset — a subring lies in the carrier.
var SubringSubset = subringSubsetThm{family.Add(registry.ProofEntry{
	Name:  "SubringSubset",
	Key:   "prop_916ae26899c1841c",
	Build: SubringDef.Entry().Conjunct("S ⊆ R.carrier"),
})}

// SubringZero — a subring holds zero.
var SubringZero = subringZeroThm{family.Add(registry.ProofEntry{
	Name:  "SubringZero",
	Key:   "prop_e41bb9266134b60b",
	Build: SubringDef.Entry().Conjunct("R.zero ∈ S"),
})}

// SubringOne — and one.
var SubringOne = subringOneThm{family.Add(registry.ProofEntry{
	Name:  "SubringOne",
	Key:   "prop_d0a71b9c81c89018",
	Build: SubringDef.Entry().Conjunct("R.one ∈ S"),
})}

// SubringAdd — a subring holds the sum of two of its members.
var SubringAdd = subringAddThm{family.Add(registry.ProofEntry{
	Name: "SubringAdd",
	Key:  "prop_da5468853c4cc0f8",
	Build: SubringDef.Entry().Conjunct(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ S",
			"y ∈ S",
		},
		Conclusion: "R.add(x, y) ∈ S",
	}),
})}

// SubringNeg — the negation of a member.
var SubringNeg = subringNegThm{family.Add(registry.ProofEntry{
	Name: "SubringNeg",
	Key:  "prop_2d7caaaf29f400eb",
	Build: SubringDef.Entry().Conjunct(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ S",
		},
		Conclusion: "R.neg(x) ∈ S",
	}),
})}

// SubringMul — and the product of two members.
var SubringMul = subringMulThm{family.Add(registry.ProofEntry{
	Name: "SubringMul",
	Key:  "prop_83ae580c66f3e57d",
	Build: SubringDef.Entry().Conjunct(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ S",
			"y ∈ S",
		},
		Conclusion: "R.mul(x, y) ∈ S",
	}),
})}

// SubringRestrict — a subring of R lying in T is a subring of R restricted
// to T: restriction keeps R's operations, so the zero, the one and the
// closure conditions read as they did, and T is the carrier S lies in.
var SubringRestrict = subringRestrictThm{family.Add(registry.ProofEntry{
	Name: "SubringRestrict",
	Key:  "prop_95ec1b1da5804add",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S T:set(A).",
		Hypotheses: []string{
			"subring(R, S)",
			"S ⊆ T",
		},
		Conclusion: "subring(restrict_ring(R, T), S)",
	},
		func(a *Argument, R *Expr[RingOps[A]], S, T *Expr[Set[A]], subring, inT Fact) {
			a.Show(
				"the conditions on S are those of R, and S lies in the carrier T",
				By(
					subring,
					inT,
					SubringDef.At(R, S),
					SubringDef.At(a.TermAs[RingOps[A]]("restrict_ring(R, T)"), S)))
		}),
})}

// ---------------------------------------------------------------------------
// A subring is a ring on its set
// ---------------------------------------------------------------------------

// SubringRingOn — under a ring on R.carrier, a subring is exactly a subset
// of R.carrier that is a ring on its own set with the same operations:
// the closure conditions are the subring's, and every axiom on S is an
// instance of the ring's on R.carrier (ClosedSubsetRingOn); a ring on S
// holds zero and one and is closed under its operations by its own
// closure laws.
var SubringRingOn = subringRingOnThm{family.Add(registry.ProofEntry{
	Name: "SubringRingOn",
	Key:  "prop_145ebb7855923f8",
	Reading: "The conjunct S ⊆ R.carrier is load-bearing in ⇐: " +
		"comm_ring_on(restrict_ring(R, S)) alone does not put S inside the ambient carrier.",
	Build: CommRingOn.Law("∀S:set(A). "+
		"    subring(R, S) ⇔ S ⊆ R.carrier ∧ comm_ring_on(restrict_ring(R, S))",
		func(a *Argument, ring CommRingFact[on.R], S *Expr[Set[A]]) {
			a.Iff()
			a.Forward(
				"S lies in R.carrier, holds zero and one and is closed under "+
					"the three operations, so the ring's laws restrict to it",
				func(b *Argument, subring Fact) {
					closed := b.Unfolded(subring, SubringDef)
					b.Show(
						"S lies in R.carrier, and is a ring on its own set",
						By(closed, ClosedSubsetRingOn.Read(ring).At(S)))
				})
			a.Backward(
				"a ring on S holds zero and one and is closed under its operations",
				func(b *Argument, given Fact) {
					parts := b.Conjuncts(
						given,
						"S lies in R.carrier",
						"S is a ring on its own set")
					b.Do(Unfold(SubringDef), SplitConjAll(
						Case(
							"S lies in R.carrier",
							By(parts[0])),
						Case(
							"S holds zero",
							By(ZeroIn.Read(parts[1]))),
						Case(
							"and one",
							By(OneIn.Read(parts[1]))),
						Case(
							"S is closed under the sum",
							By(AddIn.Read(parts[1]))),
						Case(
							"under the negation",
							By(NegIn.Read(parts[1]))),
						Case(
							"and under the product",
							By(MulIn.Read(parts[1]))),
					))
				})
		}),
})}

// CarrierSubring — the carrier is a subring of its own ring: it lies in
// itself, and each closure condition is one of the ring's own.
var CarrierSubring = carrierSubringThm{family.Add(registry.ProofEntry{
	Name: "CarrierSubring",
	Key:  "prop_1ea4fee31d00ec4f",
	Build: CommRingOn.Law("subring(R, R.carrier)",
		func(a *Argument, ring CommRingFact[on.R]) {
			a.Do(Unfold(SubringDef), SplitConjAll(
				Case(
					"R.carrier lies in itself",
					By(set_order.SubsetRefl)),
				Case(
					"R.carrier holds zero",
					By(ZeroIn.Read(ring))),
				Case(
					"R.carrier holds one",
					By(OneIn.Read(ring))),
				Case(
					"R.carrier is closed under the sum",
					By(AddIn.Read(ring))),
				Case(
					"R.carrier is closed under the negation",
					By(NegIn.Read(ring))),
				Case(
					"R.carrier is closed under the product",
					By(MulIn.Read(ring))),
			))
		}),
})}

// MulOntoSubringIff — multiplication by a member u of the carrier maps a
// subring S onto itself exactly when u is a unit of S: u is the image of
// one, and one is the image of an inverse; conversely each x of S is u
// times v·x, for v the inverse of u.
var MulOntoSubringIff = mulOntoSubringIffThm{family.Add(registry.ProofEntry{
	Name: "MulOntoSubringIff",
	Key:  "prop_b9e68f316d7a6894",
	Build: CommRingOn.Law(Statement{
		Binders: "∀S:set(A). ∀u:A.",
		Hypotheses: []string{
			"subring(R, S)",
			"u ∈ R.carrier",
		},
		Conclusion: "image(R.mul(u), S) = S ⇔ u ∈ S ∧ (∃v:A. v ∈ S ∧ u * v = R.one)",
	},
		func(a *Argument, ring CommRingFact[on.R], S *Expr[Set[A]], u *Expr[A], sub, uIn Fact) {
			inCarrier := SubringSubset.Read(sub)
			oneIn := SubringOne.Read(sub)
			monoid := MulMonoidOn.Read(ring)
			a.Iff()
			a.Forward(
				"u is the image of one, and one is the image of an inverse of u",
				func(b *Argument, onto Fact) {
					member := b.Have(
						"the image of one is u",
						"u ∈ S",
						By(
							Normalized,
							oneIn,
							onto,
							uIn,
							set_image.FunInImage.At(b.TermAs[Fun[A, A]]("R.mul(u)"), S, b.TermAs[A]("R.one")),
							comm_monoid.RightIdentityOn.Read(monoid).AsFact().At(u)))
					b.Show(
						"one has a preimage in S",
						By(member, oneIn, onto, set_basic.InImage))
				})
			a.Backward(
				"the inverse supplies a preimage for every member of S",
				func(b *Argument, unit Fact) {
					parts := b.Conjuncts(
						unit,
						"u lies in S",
						"and has an inverse v in S")
					v, inverse := b.UnpackAs[A](parts[1], "v")
					b.Do(Simp(Fwd(set_basic.Extension)))
					x := b.FixAs[A]("x")
					b.Do(Simp(Fwd(set_basic.InImage)))
					b.Iff()
					b.Forward(
						"u times a member of S stays in S",
						func(c *Argument, point Fact) {
							y, represented := c.UnpackAs[A](point, "y")
							c.Show(
								"S is closed under the product",
								By(Normalized, parts[0], represented, SubringMul.Read(sub).AsFact().At(u, y)))
						})
					b.Backward(
						"x is u times v·x, a product of members of S",
						func(c *Argument, member Fact) {
							both := c.Have(
								"x and v lie in the carrier",
								"x ∈ R.carrier ∧ v ∈ R.carrier",
								BySets(member, inverse, inCarrier))
							c.Show(
								"v·x lies in S, and u·(v·x) = (u·v)·x = x",
								Witness(c.TermAs[A]("v * x")),
								By(
									Normalized,
									member,
									inverse,
									both,
									uIn,
									comm_monoid.AssocOn.Read(monoid).AsFact().At(u, v, x),
									comm_monoid.LeftIdentityOn.Read(monoid).AsFact().At(x),
									SubringMul.Read(sub).AsFact().At(v, x)))
						})
				})
		}),
})}

// SubringOfRestrict — a subring of a ring restricted to a subset of its carrier is a subring of the ring: the restricted ring has the ring's operations.
var SubringOfRestrict = subringOfRestrictThm{family.Add(registry.ProofEntry{
	Name: "SubringOfRestrict",
	Key:  "prop_f6fb64e2d073b7f5",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀X P:set(A).",
		Hypotheses: []string{"X ⊆ R.carrier", "subring(restrict_ring(R, X), P)"},
		Conclusion: "subring(R, P)",
	}, func(a *Argument, R *Expr[RingOps[A]], X, P *Expr[Set[A]], inside, ring Fact) {
		laws := a.Simplified(ring, Fwd(SubringDef), Fwd(module_record.RestrictRingDef))
		a.Show(
			"the subring laws in the restricted ring are those of the ring",
			Simp(Fwd(SubringDef)),
			BySets(inside, laws))
	}),
})}

// ChainUnionSubring — the union of a nonempty chain of subrings is a
// subring: two of its points lie in one member, the larger of their two
// members, which holds their sum and product; zero and one lie in any
// member.
var ChainUnionSubring = chainUnionSubringThm{family.Add(registry.ProofEntry{
	Name: "ChainUnionSubring",
	Key:  "prop_bbf6f894aa2d0c21",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀c:set(set(A)).",
		Hypotheses: []string{
			"c ≠ ∅",
			"∀B:set(A). B ∈ c ⇒ subring(R, B)",
			"∀B C:set(A). B ∈ c ∧ C ∈ c ⇒ B ⊆ C ∨ C ⊆ B",
		},
		Conclusion: "subring(R, ⋃c)",
	}, func(a *Argument, R *Expr[RingOps[A]], c *Expr[Set[Set[A]]], nonempty, subrings, chain Fact) {
		pair := a.Have(
			"two points of the union lie in one member of the chain",
			"∀u v:A. u ∈ ⋃c ∧ v ∈ ⋃c ⇒ ∃B:set(A). B ∈ c ∧ u ∈ B ∧ v ∈ B",
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				b.FixAs[A]("v")
				points := b.Conjuncts(
					b.Assume(),
					"u lies in the union",
					"v lies in the union")
				first, uIn := b.UnpackAs[Set[A]](
					b.Have(
						"u lies in a member B₁",
						"∃B₁:set(A). B₁ ∈ c ∧ u ∈ B₁",
						By(points[0], set_basic.InUnions)),
					"B₁")
				second, vIn := b.UnpackAs[Set[A]](
					b.Have(
						"v lies in a member B₂",
						"∃B₂:set(A). B₂ ∈ c ∧ v ∈ B₂",
						By(points[1], set_basic.InUnions)),
					"B₂")
				b.Show(
					"one of B₁ and B₂ holds the other",
					By(uIn, vIn, chain.At(first, second), set_basic.SubsetDef))
			}))
		member, inC := a.UnpackAs[Set[A]](
			a.Have(
				"the chain has a member B₀",
				"∃B₀:set(A). B₀ ∈ c",
				By(nonempty, set_basic.MemberNotEmpty)),
			"B₀")
		base := a.Have(
			"B₀ is a subring",
			"subring(R, B₀)",
			By(inC, subrings.At(member)))
		inside := a.Have(
			"the union lies in the carrier, as every member does",
			"⋃c ⊆ R.carrier",
			BySets(subrings, SubringSubset))
		constants := a.Have(
			"zero and one lie in B₀ and so in the union",
			"R.zero ∈ ⋃c ∧ R.one ∈ ⋃c",
			By(inC, SubringZero.Read(base), SubringOne.Read(base), set_basic.InUnions))
		sums := a.Have(
			"a sum and a product of two points of the union lie in a member holding both",
			"∀u v:A. u ∈ ⋃c ∧ v ∈ ⋃c ⇒ u + v ∈ ⋃c ∧ u * v ∈ ⋃c",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				v := b.FixAs[A]("v")
				points := b.Assume()
				holder, both := b.UnpackAs[Set[A]](GroupPremises(points, pair.At(u, v)), "B")
				parts := b.Conjuncts(
					both,
					"B is a member of the chain",
					"u lies in B",
					"v lies in B")
				ringB := b.Have(
					"B is a subring",
					"subring(R, B)",
					By(parts[0], subrings.At(holder)))
				b.Show(
					"which B holds",
					By(
						parts[0],
						parts[1],
						parts[2],
						SubringAdd.Read(ringB),
						SubringMul.Read(ringB),
						set_basic.InUnions))
			}))
		negatives := a.Have(
			"the negative of a point of the union lies in its member",
			"∀u:A. u ∈ ⋃c ⇒ -u ∈ ⋃c",
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				point := b.Assume()
				holder, in := b.UnpackAs[Set[A]](
					b.Have(
						"u lies in a member B",
						"∃B:set(A). B ∈ c ∧ u ∈ B",
						By(point, set_basic.InUnions)),
					"B")
				parts := b.Conjuncts(
					in,
					"B is a member of the chain",
					"u lies in B")
				ringB := b.Have(
					"B is a subring",
					"subring(R, B)",
					By(parts[0], subrings.At(holder)))
				b.Show(
					"which B holds",
					By(parts[0], parts[1], SubringNeg.Read(ringB), set_basic.InUnions))
			}))
		a.Show(
			"the conditions of a subring",
			Simp(Fwd(SubringDef)),
			By(inside, constants, sums, negatives))
	}),
})}
