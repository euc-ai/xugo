// power.go — the powers of a member of a group on a set, the exponents at
// which they lie in a subgroup, the powers along a chain of roots, and
// the alternating signs: a member negated again and again.

package group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PowIn — the powers of a member of a group on a set stay in its carrier.
// The induction of comm_monoid.PowIn — the identity at 0, one more factor of
// x at the step — uses no commutativity, and runs here on the group's own
// product and identity.
var PowIn = powInThm{family.Add(registry.ProofEntry{
	Name: "PowIn",
	Key:  "prop_84d8382ea328e3a3",
	Build: GroupOn.Law(Statement{
		Binders: "∀x:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, n) ∈ G.carrier",
	},
		func(a *Argument, grp GroupFact[on.G], x *Member[A, on.G], n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"x ^ 0 is the identity, which lies in the carrier",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				By(OneIn, grp))
			a.Step(
				"x ^ suc(n) is x times x ^ n, both in the carrier",
				func(b *Argument, ih Fact) {
					b.Show(
						"a product of two members is a member",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						By(MulIn, grp, x, ih))
				})
		}),
})}

// PowOne — the first power of a member of a group on a set is the member:
// 1 is the successor of 0, and x times the identity is x. It is
// comm_monoid.PowOneOn for a product that need not commute.
var PowOne = powOneThm{family.Add(registry.ProofEntry{
	Name: "PowOne",
	Key:  "prop_9205bd00b5033a30",
	Build: GroupOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, 1) = x",
	},
		func(a *Argument, grp GroupFact[on.G], x *Member[A, on.G]) {
			a.Show(
				"x ^ suc(0) is x times the identity",
				Simp(Fwd(nat_arith.OneIsSucZero)),
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				By(RightIdentityOn, grp, x))
		}),
})}

// PowAdd — exponents add in a group on a set, whose product need not
// commute: by induction on m, the step reassociates one more factor of x
// past xᵐ, which associativity alone allows.
var PowAdd = powAddThm{family.Add(registry.ProofEntry{
	Name: "PowAdd",
	Key:  "prop_4a5efb6597f242aa",
	Build: GroupOn.Law(Statement{
		Binders: "∀x:A. ∀m n:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, m + n) = " +
			"monoid_pow(G.mul, G.one, x, m) * monoid_pow(G.mul, G.one, x, n)",
	},
		func(a *Argument, grp GroupFact[on.G], x *Member[A, on.G], m, n *Expr[Nat]) {
			a.Induct(m)
			a.Base(
				"at m = 0 the sum is n, and x ^ 0 is the identity",
				Simp(Fwd(nat_arith.AddLeftZeroClause), Fwd(comm_monoid.MonoidPowDef)),
				By(LeftIdentityOn, grp, x, PowIn))
			a.Step(
				"one more factor of x, reassociated past x ^ m",
				func(b *Argument, ih Fact) {
					b.Show(
						"regroup x * (x ^ m * x ^ n)",
						Simp(Fwd(nat_arith.AddLeftSucClause), Fwd(comm_monoid.MonoidPowDef)),
						ih.Rw(),
						By(AssocOn, grp, x, PowIn))
				})
		}),
})}

// PowPow — in a group on a set a power of a power is the power at the
// product of the exponents: by induction on n, m · suc(n) being m + m · n,
// which PowAdd above splits without commuting a factor.
var PowPow = powPowThm{family.Add(registry.ProofEntry{
	Name: "PowPow",
	Key:  "prop_4f8bae77df45f6c7",
	Build: GroupOn.Law(Statement{
		Binders: "∀x:A. ∀m n:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, x, m), n) = " +
			"monoid_pow(G.mul, G.one, x, m * n)",
	},
		func(a *Argument, grp GroupFact[on.G], x *Member[A, on.G], m, n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"both powers are the identity, m · 0 being 0",
				Simp(Fwd(nat_arith.MulZero), Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			a.Step(
				"one more factor of x ^ m, and m · suc(n) = m + m · n",
				func(b *Argument, ih Fact) {
					b.Show(
						"exponents add",
						Simp(Fwd(nat_arith.MulSuc), Fwd(comm_monoid.MonoidPowDef)),
						ih.Rw(),
						By(PowAdd, grp, x))
				})
		}),
})}

// OnePow — every power of the identity is the identity: by induction
// on n, one more factor of the identity changing nothing.
var OnePow = onePowThm{family.Add(registry.ProofEntry{
	Name: "OnePow",
	Key:  "prop_708646cca2201f9c",
	Build: GroupOn.Law("∀n:num. monoid_pow(G.mul, G.one, G.one, n) = G.one",
		func(a *Argument, grp GroupFact[on.G], n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"G.one ^ 0 is the identity",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			a.Step(
				"one more factor of the identity changes nothing",
				func(b *Argument, ih Fact) {
					b.Show(
						"the identity times itself is the identity",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						ih.Rw(),
						By(LeftIdentityOn, grp, OneIn))
				})
		}),
})}

// PowInSubgroupIffDivides — the exponents at which the powers of a member
// g lie in a subgroup H are the multiples of a single exponent d. When
// some positive power of g lies in H, d is the least exponent of one: a
// multiple d · k gives (gᵈ)ᵏ, a power of a member of H; and when
// gⁿ lies in H, n is d · q + r with r below d, and gʳ is
// G.inv((g ^ d) ^ q) * gⁿ, again in H, so r is not positive. When no
// positive power of g lies in H, d is 0: only g⁰, the identity, does.
var PowInSubgroupIffDivides = powInSubgroupIffDividesThm{family.Add(registry.ProofEntry{
	Name: "PowInSubgroupIffDivides",
	Key:  "prop_c85bed32dea7bd1",
	Build: GroupOn.Law(Statement{
		Binders: "∀g:A. ∀H:set(A).",
		Hypotheses: []string{
			"g ∈ G.carrier",
			"subgroup(G, H)",
		},
		Conclusion: "∃d:num. ∀n:num. monoid_pow(G.mul, G.one, g, n) ∈ H ⇔ d ∣ n",
	},
		func(a *Argument, grp GroupFact[on.G], g *Member[A, on.G], H *Expr[Set[A]], subgroup Fact) {
			onH := a.Have(
				"H is a group under the operations of G",
				"group_on(restrict_group(G, H))",
				By(grp, subgroup, SubgroupGroupOn))
			a.Cases(a.Term("∃k:num. 0 < k ∧ monoid_pow(G.mul, G.one, g, k) ∈ H"))
			a.When(
				"some positive power of g lies in H: d is the least exponent of one",
				func(b *Argument, some Fact) {
					d, least := b.ObtainAs[Nat](
						"take the least positive d with g ^ d in H",
						"∃d:num. "+
							"    0 < d ∧ "+
							"    monoid_pow(G.mul, G.one, g, d) ∈ H ∧ "+
							"    (∀m:num. m < d ⇒ ¬(0 < m ∧ monoid_pow(G.mul, G.one, g, m) ∈ H))",
						By(
							some,
							nat_order.WellOrdering.At(
								b.TermAs[Set[Nat]]("λk:num. 0 < k ∧ monoid_pow(G.mul, G.one, g, k) ∈ H"))))
					parts := b.Conjuncts(
						least,
						"d is positive",
						"g ^ d lies in H",
						"no power of g at a positive exponent below d does")
					dm := b.MemberOf[on.Any](b.TermAs[A]("monoid_pow(G.mul, G.one, g, d)"), parts[1])
					b.Take(d)
					n := b.FixAs[Nat]("n")
					b.Iff()
					b.Backward(
						"at a multiple d · k of d, g ^ n is (g ^ d) ^ k, a power of a member of H",
						func(c *Argument, divides Fact) {
							k, multiple := c.UnpackAs[Nat](c.Unfolded(divides, nat_divides.DividesFactor), "k")
							c.Show(
								"g ^ (d · k) is (g ^ d) ^ k",
								multiple.Rw(),
								Simp(Rev(PowPow)),
								By(PowIn.Read(onH).At(dm, k)))
						})
					b.Forward(
						"when g ^ n lies in H, the remainder of n by d puts a power of g in H below d",
						func(c *Argument, inH Fact) {
							division := c.Have(
								"n is a multiple of d plus its remainder",
								"n = d * div(n, d) + rem(n, d)",
								ByArith(parts[0], nat_div_mod.Division.At(n, d)))
							split := c.Have(
								"so g ^ n is (g ^ d) ^ div(n, d) * g ^ rem(n, d)",
								"monoid_pow(G.mul, G.one, g, n) = "+
									"monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, g, d), div(n, d)) * "+
									"monoid_pow(G.mul, G.one, g, rem(n, d))",
								Simp(Fwd(PowPow), Rev(PowAdd)),
								division.RwRev(),
								Basic())
							cancelled := c.Have(
								"and the factor (g ^ d) ^ div(n, d) cancels",
								"G.inv(monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, g, d), div(n, d))) * "+
									"monoid_pow(G.mul, G.one, g, n) = "+
									"monoid_pow(G.mul, G.one, g, rem(n, d))",
								split.Rw(),
								By(grp, g, InvMulCancelLeftOn, PowIn))
							remainderIn := c.Have(
								"so g ^ rem(n, d) lies in H, a product of members of H",
								"monoid_pow(G.mul, G.one, g, rem(n, d)) ∈ H",
								cancelled.RwRev(),
								By(MulIn.Read(onH), InvIn.Read(onH), PowIn.Read(onH), inH, parts[1]))
							c.Show(
								"the remainder lies below d, so it is 0, and d divides n",
								By(
									remainderIn,
									parts[2].At(c.TermAs[Nat]("rem(n, d)")),
									parts[0],
									nat_div_mod.Division.At(n, d),
									nat_divides.DividesMod,
									nat_order.PosIffNonzero))
						})
				})
			a.Otherwise(
				"no positive power of g lies in H: d is 0",
				func(b *Argument, none Fact) {
					b.Take(b.TermAs[Nat]("0"))
					b.FixAs[Nat]("n")
					b.Iff()
					b.Forward(
						"g ^ n lies in H only when n is 0, which 0 divides",
						func(c *Argument, inH Fact) {
							c.Show(
								"n is not positive, so it is 0",
								By(none, inH, nat_order.PosIffNonzero, nat_divides.DividesZero))
						})
					b.Backward(
						"0 divides only 0, and g ^ 0 is the identity, which H holds",
						func(c *Argument, divides Fact) {
							c.Show(
								"g ^ 0 is the identity of G",
								By(divides, subgroup, nat_divides.ZeroDivides, comm_monoid.MonoidPowDef, SubgroupOne))
						})
				})
		}),
})}

// IteratedRootChain — in a chain of l-th roots in a group on a set, each
// term is the l^n-th power of the term n places later: one more transition
// multiplies the exponent by l.
var IteratedRootChain = iteratedRootChainThm{family.Add(registry.ProofEntry{
	Name: "IteratedRootChain",
	Key:  "prop_3b301ae94a455e0e",
	Build: GroupOn.Law(Statement{
		Binders: "∀l:num. ∀r:(num → A). ∀j n:num.",
		Hypotheses: []string{
			"∀k:num. r(k) ∈ G.carrier ∧ r(k) = monoid_pow(G.mul, G.one, r(k + 1), l)",
		},
		Conclusion: "monoid_pow(G.mul, G.one, r(j + n), l ^ n) = r(j)",
	},
		func(a *Argument, grp GroupFact[on.G], l *Expr[Nat], r *Arrow[Nat, A], given Fact) {
			j, n := a.FixAs[Nat]("j"), a.FixAs[Nat]("n")
			a.Induct(n)
			a.Base(
				"zero transitions leave the coordinate fixed",
				func(b *Argument) {
					unchanged := b.Have(
						"the initial index is j",
						"j + 0 = j",
						ByArith())
					b.Show(
						"the exponent is one",
						By(Normalized, unchanged, given, nat_arith.NatPow, PowOne.Read(grp).AsFact().At(r.Apply(j))))
				})
			a.Step(
				"one more transition multiplies the exponent by l",
				func(b *Argument, ih Fact) {
					next := b.Have(
						"the later index is the successor of the preceding one",
						"j + suc(n) = (j + n) + 1",
						ByArith(nat_arith.Add1.At(n)))
					step := b.Have(
						"one transition raises the last coordinate to the l-th power",
						"r(j + suc(n)) ∈ G.carrier ∧ r(j + n) = monoid_pow(G.mul,G.one,r(j + suc(n)),l)",
						By(Normalized, given, next))
					b.Show(
						"compose the last power with the preceding n powers",
						By(
							ih,
							given,
							step,
							nat_arith.NatPow,
							PowPow.Read(grp).AsFact().At(b.TermAs[A]("r(j + suc(n))"), l, b.TermAs[Nat]("l ^ n"))))
				})
		}),
})}

// ---------------------------------------------------------------------------
// The alternating signs
// ---------------------------------------------------------------------------
//
// A member negated again and again: x, G.inv(x), x, …, the action of
// (−1)^i written with the group's inverse.

// AlternatingSignDef — `alternating_sign(one, neg, i)`: `one` at 0, and
// `neg` applied once more at each step. At a member x and a group's
// inverse it is x, G.inv(x), x, …; under a ring, which writes
// `alternating_sign(i)` with its one and negation implicit, it is the
// signs one, −one, one, ….
var AlternatingSignDef = alternatingSignDefThm{family.Define(registry.DefEntry{
	Name:     "AlternatingSignDef",
	Key:      "prop_aa724367e7a9e55a",
	Const:    "alternating_sign",
	Type:     "A → (A → A) → num → A",
	Implicit: []string{"one", "neg"},
	Equations: []string{
		"∀one:A. ∀neg:(A → A). alternating_sign(one, neg, 0) = one",
		"∀one:A. ∀neg:(A → A). ∀i:num. " +
			"    alternating_sign(one, neg, suc(i)) = neg(alternating_sign(one, neg, i))",
	},
})}

// AlternatingSignIn — a member negated any number of times stays in the
// carrier: by induction on i, the member itself at 0, and the carrier
// closed under the inverse at each step.
var AlternatingSignIn = alternatingSignInThm{family.Add(registry.ProofEntry{
	Name: "AlternatingSignIn",
	Key:  "prop_5aec14ddbda7a5a0",
	Build: GroupOn.Law(Statement{
		Binders: "∀x:A. ∀i:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "alternating_sign(x, G.inv, i) ∈ G.carrier",
	},
		func(a *Argument, grp GroupFact[on.G], x *Member[A, on.G], i *Expr[Nat]) {
			a.Induct(i)
			a.Base(
				"the sign at 0 is x itself",
				Simp(Fwd(AlternatingSignDef)),
				By(x))
			a.Step(
				"the sign at i + 1 is the inverse of the sign at i",
				func(b *Argument, ih Fact) {
					b.Show(
						"the inverse of a member of the carrier",
						Simp(Fwd(AlternatingSignDef)),
						By(ih, InvIn, grp))
				})
		}),
})}
