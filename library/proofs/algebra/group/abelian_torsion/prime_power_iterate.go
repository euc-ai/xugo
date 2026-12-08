// prime_power_iterate.go — the iterates of a map that is z·q(z) on the ℓ-torsion: its ℓ^k-th iterate is the
// identity times the ℓ^k-th iterate of q (PrimePowerIterateSplit), Frobenius in the ring of endomorphisms of the
// ℓ-torsion; and the comparison of the ℓ-th iterate with the ℓ-th power (FixedPowerStep), which splits f the same
// way, as x times its difference x⁻¹·f(x).

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimePowerIterateSplit — where f(z) = z·q(z) on the ℓ-torsion of an abelian group, for endomorphisms f and
// q and a prime ℓ, the ℓ^k-th iterate of f is x times the ℓ^k-th iterate of q at every ℓ-torsion point x: at the
// prime f = 1 + q in the ring of endomorphisms of the ℓ-torsion, which has characteristic ℓ, so Frobenius gives
// f^ℓ = 1 + q^ℓ; and the ℓ^(k+1)-th iterates are ℓ blocks of the ℓ^k-th.
var PrimePowerIterateSplit = primePowerIterateSplitThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerIterateSplit",
	Key:  "prop_168be79b1ff24ebe",
	Build: family.Sections(
		Statement{
			Binders: "∀G:abelian_group_on(A). ∀f q:(A→A). ∀l k:num. ∀x:A.",
			Hypotheses: []string{
				"nat_prime(l)",
				"group_homomorphism(G,G,f)",
				"group_homomorphism(G,G,q)",
				"∀z:A. z∈group_torsion(G,l) ⇒ f(z)=G.mul(z,q(z))",
				"x∈group_torsion(G,l)",
			},
			Conclusion: "function_iterate(f,l^k,x)=G.mul(x,function_iterate(q,l^k,x))",
		},
		primePowerIterateSplits),
})}

// primePowerIterateSplits — the ℓ^k-th iterates split as x times the iterate of q, by induction on k: the prime
// case at the ℓ^k-th iterates gives the ℓ^(k+1)-th.
func primePowerIterateSplits(ctx *Script, headline string) *GoalStackNode {
	primeIterateSplits := primeIterateSplits(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		abelian abelian_group.AbelianGroupFact[on.G],
		f, q *Arrow[A, A],
		l *Expr[Nat],
		prime, homF, homQ, difference Fact,
	) {
		endomorphisms := a.Have(
			"both iterated maps are group endomorphisms",
			"∀n:num. "+
				"    group_homomorphism(G,G,function_iterate(f,n)) ∧ group_homomorphism(G,G,function_iterate(q,n))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"every iterate of f and of q is an endomorphism",
					By(
						homF,
						homQ,
						At(group_homomorphism.IterateHom, b.TermAs[GroupOps[A]]("G"), f, n),
						At(group_homomorphism.IterateHom, b.TermAs[GroupOps[A]]("G"), q, n)))
			}))
		a.Induct("k")
		a.Base(
			"one iterate satisfies the given difference identity",
			func(b *Argument) {
				b.FixAs[A]("x")
				torsionPoint := b.Assume()
				firstIterate := b.Have(
					"one iteration applies the map once",
					"∀g:(A→A). function_iterate(g,1,x)=g(x)",
					Simp(
						Fwd(nat_arith.OneIsSucZero),
						Fwd(nat_arith.FunctionIterateSuc),
						Fwd(nat_arith.FunctionIterateZero)),
					Basic())
				zerothPower := b.Have(
					"the zeroth power of the prime is one",
					"l^0=1",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(nat_arith.NatPow)))
						c.Show(
							"unfold the natural power",
							Refl())
					}))
				b.Show(
					"at k = 0 the splitting is the hypothesis",
					By(Normalized, torsionPoint, difference, zerothPower, At(firstIterate, f), At(firstIterate, q)))
			})
		a.Step(
			"apply the prime-step identity to both preceding iterates",
			func(b *Argument, inductive Fact) {
				x := b.FixAs[A]("x")
				torsionPoint := b.Assume()
				nextBlock := b.Have(
					"the l-th iterates of f^(l^k) and q^(l^k) split at x",
					"function_iterate(function_iterate(f,l^k),l,x)=G.mul(x,function_iterate( "+
						"        function_iterate(q,l^k),l,x))",
					By(
						abelian,
						prime,
						inductive,
						torsionPoint,
						At(endomorphisms, b.Term("l^k")),
						At(
							primeIterateSplits,
							b.TermAs[GroupOps[A]]("G"),
							b.TermAs[Fun[A, A]]("function_iterate(f,l^k)"),
							b.TermAs[Fun[A, A]]("function_iterate(q,l^k)"),
							l,
							x)))
				nextIndex := b.Have(
					"A further block multiplies the step count by the prime",
					"l^suc(k)=(l^k)*l",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(nat_arith.NatPow)))
						c.Show(
							"unfold the natural power at k + 1",
							ByArith())
					}))
				b.Show(
					"l^(k+1) iterates are l blocks of l^k",
					By(
						nextBlock,
						nextIndex,
						At(nat_arith.FunctionIterateMul, f, b.Term("l^k"), l, x),
						At(nat_arith.FunctionIterateMul, q, b.Term("l^k"), l, x)))
			})
	})
}

// primeIterateSplits — if f(x) = x·q(x) on the ℓ-torsion, then f^ℓ(x) = x·q^ℓ(x) there. The ℓ-torsion is an
// abelian group, and f and q restrict to members of its ring of endomorphisms, where f = 1 + q. That ring has
// characteristic ℓ, since ℓ copies of one send each point of the ℓ-torsion to its ℓ-th power, G.one; and one
// commutes with q, so Frobenius gives (1 + q)^ℓ = 1 + q^ℓ. A power there is an iterate on the ℓ-torsion, where
// the restrictions iterate as f and q do.
func primeIterateSplits(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:abelian_group_on(A). ∀f q:(A→A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"group_homomorphism(G,G,f)",
			"group_homomorphism(G,G,q)",
			"∀x:A. x∈group_torsion(G,l) ⇒ f(x)=G.mul(x,q(x))",
		},
		Conclusion: "∀x:A. x∈group_torsion(G,l) ⇒ function_iterate(f,l,x)=G.mul(x,function_iterate(q,l,x))",
		Abbrev: Abbrev{
			{Name: "torsion", Text: "restrict_group(G, group_torsion(G, l))"},
			{Name: "endomorphisms", Text: "endomorphism_ring(restrict_group(G, group_torsion(G, l)))"},
			{Name: "restricted", Text: "λg:(A → A). λz:A. COND(z ∈ group_torsion(G, l), g(z), G.one)"},
		},
	}, func(
		a *Argument,
		abelian abelian_group.AbelianGroupFact[on.G],
		f *Arrow[A, A],
		q *Arrow[A, A],
		l *Expr[Nat],
		hypotheses Fact,
		x *Expr[A],
		torsionPoint Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		parts := a.Conjuncts(
			hypotheses,
			"ℓ is prime",
			"f is an endomorphism",
			"q is an endomorphism",
			"f is the identity times q on the ℓ-torsion")
		prime, homF, homQ, split := parts[0], parts[1], parts[2], parts[3]
		// The parts of the ring of endomorphisms of the ℓ-torsion, at a point.
		unitAt := a.Have(
			"one is the identity on the ℓ-torsion and G.one off it",
			"∀z:A. «endomorphisms».one(z) = COND(z ∈ group_torsion(G, l), z, G.one)",
			Simp(Fwd(ring.EndomorphismRingDef), Fwd(group.RestrictGroupDef)),
			Basic())
		sumAt := a.Have(
			"the sum is the pointwise product",
			"∀g h:(A → A). ∀z:A. «endomorphisms».add(g, h)(z) = G.mul(g(z), h(z))",
			Simp(Fwd(ring.EndomorphismRingDef), Fwd(group.RestrictGroupDef)),
			Basic())
		zeroAt := a.Have(
			"zero is the constant map to G.one",
			"∀z:A. «endomorphisms».zero(z) = G.one",
			Simp(Fwd(ring.EndomorphismRingDef), Fwd(group.RestrictGroupDef)),
			Basic())
		torsionSubgroup := a.Have(
			"the ℓ-torsion is a subgroup",
			"subgroup(G, group_torsion(G, l))",
			By(abelian, GroupTorsionSubgroup))
		torsionAbelian := a.Have(
			"the ℓ-torsion is an abelian group",
			"abelian_group_on(«torsion»)",
			By(torsionSubgroup, abelian_group.SubgroupAbelian.Read(abelian)))
		endomorphismRing := a.Have(
			"its endomorphisms form a ring",
			"ring_on(«endomorphisms»)",
			By(torsionAbelian, ring.EndomorphismRingOn))
		members := a.Have(
			"an endomorphism of G, restricted to the ℓ-torsion, is a member of that ring",
			"∀g:(A → A). group_homomorphism(G, G, g) ⇒ «restricted»(g) ∈ «endomorphisms».carrier",
			Derive(func(b *Argument) {
				g := b.FixAs[Fun[A, A]]("g")
				hom := b.Assume()
				onTorsion := b.Have(
					"g keeps the ℓ-torsion, so it is an endomorphism of it",
					"group_homomorphism(«torsion», «torsion», g)",
					By(hom, torsionSubgroup, HomomorphismKeepsTorsion, group_homomorphism.RestrictEndomorphism))
				agree := b.Have(
					"its restriction agrees with g on the ℓ-torsion",
					"∀z:A. z ∈ «torsion».carrier ⇒ «restricted»(g, z) = g(z)",
					Simp(Fwd(group.RestrictGroupDef)),
					Derive(func(c *Argument) {
						c.FixAs[A]("z")
						onCarrier := c.Assume()
						c.Show(
							"on the ℓ-torsion the restriction is g",
							By(onCarrier))
					}))
				torsion := b.TermAs[GroupOps[A]]("«torsion»")
				restrictedHom := b.Have(
					"so the restriction is an endomorphism of it too",
					"group_homomorphism(«torsion», «torsion», «restricted»(g))",
					By(
						onTorsion,
						agree,
						group_homomorphism.AgreeingMapHomomorphism.At(
							torsion, torsion, g, b.TermAs[Fun[A, A]]("«restricted»(g)"))))
				offTorsion := b.Have(
					"off the ℓ-torsion the restriction is the identity of the ℓ-torsion, G.one",
					"∀z:A. z ∉ «torsion».carrier ⇒ «restricted»(g, z) = «torsion».one",
					Simp(Fwd(group.RestrictGroupDef)),
					Derive(func(c *Argument) {
						c.FixAs[A]("z")
						offCarrier := c.Assume()
						c.Show(
							"off the ℓ-torsion the restriction is G.one",
							By(offCarrier))
					}))
				b.Show(
					"a homomorphism of the ℓ-torsion that is its identity off it",
					Simp(Fwd(ring.EndomorphismRingDef)),
					BySets(restrictedHom, offTorsion))
			}))
		sumForm := a.Have(
			"f, restricted, is one plus q, restricted: on the "+
				"ℓ-torsion f(z) = z·q(z), and off it G.one = G.one·G.one",
			"«restricted»(f) = «endomorphisms».add(«endomorphisms».one, «restricted»(q))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[A]("z")
				b.Cases(b.TermAs[Bool]("z ∈ group_torsion(G, l)"))
				b.When(
					"on the ℓ-torsion f(z) is z·q(z)",
					func(c *Argument, onTorsion Fact) {
						c.Show(
							"one is the identity at z",
							By(onTorsion, split, sumAt, unitAt))
					})
				b.Otherwise(
					"off the ℓ-torsion both sides are G.one",
					func(c *Argument, offTorsion Fact) {
						c.Show(
							"G.one·G.one is G.one",
							By(offTorsion, sumAt, unitAt, group.LeftIdentityOn.Read(grp), group.OneIn.Read(grp)))
					})
			}))
		copies := a.Have(
			"a sum of n copies of a member is, at each point, the n-th power of its value",
			"∀g:(A → A). ∀n:num. ∀z:A. "+
				"    monoid_pow(«endomorphisms».add, «endomorphisms».zero, g, n)(z) = "+
				"    monoid_pow(G.mul, G.one, g(z), n)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, A]]("g")
				b.Induct("n")
				b.Base(
					"no copies are zero, the constant map to G.one",
					func(c *Argument) {
						c.FixAs[A]("z")
						c.Show(
							"G.one on both sides",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							By(zeroAt))
					})
				b.Step(
					"one more copy multiplies the value in once more",
					func(c *Argument, ih Fact) {
						c.FixAs[A]("z")
						c.Show(
							"the sum is the pointwise product",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							By(sumAt, ih))
					})
			}))
		characteristic := a.Have(
			"the ring has characteristic ℓ: ℓ copies of one send "+
				"each point of the ℓ-torsion to its ℓ-th power, G.one",
			"ring_prime_characteristic(«endomorphisms», l)",
			Derive(func(b *Argument) {
				vanish := b.Have(
					"ℓ copies of one are zero",
					"monoid_pow(«endomorphisms».add, «endomorphisms».zero, «endomorphisms».one, l) = "+
						"«endomorphisms».zero",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[A]("z")
						c.Cases(c.TermAs[Bool]("z ∈ group_torsion(G, l)"))
						c.When(
							"a point of the ℓ-torsion has ℓ-th power G.one",
							func(d *Argument, onTorsion Fact) {
								order := d.Have(
									"a point of the ℓ-torsion has ℓ-th power G.one",
									"monoid_pow(G.mul, G.one, z, l) = G.one",
									BySets(onTorsion, At(GroupTorsionDef, d.TermAs[GroupOps[A]]("G"), l)))
								d.Show(
									"its ℓ-th power is G.one",
									By(onTorsion, order, copies, unitAt, zeroAt))
							})
						c.Otherwise(
							"off the ℓ-torsion one sends the point to G.one, whose powers are G.one",
							func(d *Argument, offTorsion Fact) {
								d.Show(
									"G.one to the ℓ is G.one",
									By(offTorsion, copies, unitAt, zeroAt, group.OnePow.Read(grp)))
							})
					}))
				b.Show(
					"ℓ is prime and ℓ copies of one vanish",
					By(ring.PrimeCharacteristicDef, prime, vanish))
			}))
		qIn := a.Have(
			"q, restricted, is a member",
			"«restricted»(q) ∈ «endomorphisms».carrier",
			By(homQ, members))
		commute := a.Have(
			"one commutes with it",
			"«endomorphisms».mul(«endomorphisms».one, «restricted»(q)) = "+
				"«endomorphisms».mul(«restricted»(q), «endomorphisms».one)",
			CalcEq(
				Leg(
					a.TermAs[Fun[A, A]]("«restricted»(q)"),
					"one is a left identity",
					By(qIn, ring.OneMulOn.Read(endomorphismRing))),
				FinalLeg(
					"and a right identity",
					By(qIn, ring.MulOneOn.Read(endomorphismRing))),
			))
		unit := a.TermAs[Fun[A, A]]("«endomorphisms».one")
		restrictedQ := a.TermAs[Fun[A, A]]("«restricted»(q)")
		frobenius := a.Have(
			"Frobenius: the ℓ-th power of one plus q is the sum of their ℓ-th powers",
			"monoid_pow(«endomorphisms».mul, "+
				"    «endomorphisms».one, "+
				"    «endomorphisms».add(«endomorphisms».one, «restricted»(q)), "+
				"    l) = "+
				"«endomorphisms».add( "+
				"    monoid_pow(«endomorphisms».mul, «endomorphisms».one, «endomorphisms».one, l), "+
				"    monoid_pow(«endomorphisms».mul, «endomorphisms».one, «restricted»(q), l))",
			By(
				characteristic,
				qIn,
				commute,
				ring.OneIn.Read(endomorphismRing),
				ring.FrobeniusCommuting.Read(endomorphismRing).AsFact().At(l, unit, restrictedQ)))
		unitPower := a.Have(
			"one to the ℓ is one",
			"monoid_pow(«endomorphisms».mul, «endomorphisms».one, «endomorphisms».one, l) = "+
				"«endomorphisms».one",
			By(ring.OnePowOn.Read(endomorphismRing).At(l)))
		powerOfF := a.Have(
			"so the ℓ-th power of f, restricted, is one plus the ℓ-th power of q, restricted",
			"monoid_pow(«endomorphisms».mul, «endomorphisms».one, «restricted»(f), l) = "+
				"«endomorphisms».add(«endomorphisms».one, "+
				"    monoid_pow(«endomorphisms».mul, «endomorphisms».one, «restricted»(q), l))",
			sumForm.Rw(),
			frobenius.Rw(),
			unitPower.Rw(),
			Basic())
		iterates := a.Have(
			"on the ℓ-torsion a restriction iterates as the map does: the map keeps the ℓ-torsion",
			"∀g:(A → A). "+
				"    group_homomorphism(G, G, g) ⇒ "+
				"    ∀n:num. ∀z:A. "+
				"        z ∈ group_torsion(G, l) ⇒ "+
				"        function_iterate(«restricted»(g), n, z) = function_iterate(g, n, z)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, A]]("g")
				hom := b.Assume()
				b.Induct("n")
				b.Base(
					"no iterations leave z where it is",
					func(c *Argument) {
						c.FixAs[A]("z")
						c.Assume()
						c.Show(
							"both are z",
							Simp(Fwd(nat_arith.FunctionIterateZero)),
							Basic())
					})
				b.Step(
					"the first step agrees at z, and the rest start from g(z), which is in the ℓ-torsion",
					func(c *Argument, ih Fact) {
						c.FixAs[A]("z")
						onTorsion := c.Assume()
						image := c.Have(
							"g keeps the ℓ-torsion",
							"g(z) ∈ group_torsion(G, l)",
							By(hom, onTorsion, HomomorphismKeepsTorsion))
						first := c.Have(
							"the restriction agrees with g at z",
							"«restricted»(g, z) = g(z)",
							By(onTorsion))
						c.Show(
							"peel off the first step on both sides",
							By(ih, image, first, nat_arith.FunctionIterateSucInner))
					})
			}))
		inTorsion := a.Have(
			"x lies in the carrier of the ℓ-torsion",
			"x ∈ «torsion».carrier",
			Simp(Fwd(group.RestrictGroupDef)),
			By(torsionPoint))
		a.Show(
			"f's ℓ-th iterate is its ℓ-th power in the ring, one plus q's, at x",
			CalcEq(
				Leg(
					a.TermAs[A]("function_iterate(«restricted»(f), l, x)"),
					"on the ℓ-torsion f iterates as its restriction",
					By(iterates, homF, torsionPoint)),
				Leg(
					a.TermAs[A]("monoid_pow(«endomorphisms».mul, «endomorphisms».one, «restricted»(f), l)(x)"),
					"a power in the ring is an iterate",
					By(inTorsion, ring.EndomorphismPowIterate)),
				Leg(
					a.TermAs[A](
						"G.mul(x, monoid_pow(«endomorphisms».mul, «endomorphisms».one, «restricted»(q), l)(x))"),
					"Frobenius, and one is the identity at x",
					By(powerOfF, sumAt, unitAt, torsionPoint)),
				Leg(
					a.TermAs[A]("G.mul(x, function_iterate(«restricted»(q), l, x))"),
					"a power in the ring is an iterate",
					By(inTorsion, ring.EndomorphismPowIterate)),
				FinalLeg(
					"on the ℓ-torsion q iterates as its restriction",
					By(iterates, homQ, torsionPoint)),
			))
	})
}

// FixedPowerStep — for an endomorphism f of an abelian group fixing the ℓ²-torsion, and x whose difference
// x⁻¹·f(x) has ℓ-power order, f fixes the ℓ-th power of x exactly when its ℓ-th iterate fixes x: both say that
// the ℓ-th power of the difference is the unit. Forward, the exponent that kills the difference is lowered one ℓ
// at a time; backward, a difference killed by ℓ lies in the ℓ²-torsion, which f fixes, so the ℓ-th iterate
// multiplies x by the ℓ-th power of the difference, the unit.
var FixedPowerStep = fixedPowerStepThm{family.Add(registry.ProofEntry{
	Name: "FixedPowerStep", Key: "prop_d78c7099f65844d7",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → A). ∀l:num. ∀x:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"group_homomorphism(G,G,f)",
			"∀z:A. z∈group_torsion(G,l^2) ⇒ f(z)=z",
			"x∈G.carrier",
			"∃n:num. «difference»(G,f,x)∈group_torsion(G,l^n)",
		},
		Conclusion: "function_iterate(f,l,x)=x ⇔ " +
			"f(monoid_pow(G.mul,G.one,x,l))=monoid_pow(G.mul,G.one,x,l)",
	}, func(ctx *Script, head string) *GoalStackNode {
		shift := fixedDifferenceIterates(ctx)
		descent := differenceTorsionDescent(ctx, shift)
		return ctx.Theorem(head, func(
			a *Argument,
			G *Expr[GroupOps[A]],
			f *Arrow[A, A],
			l *Expr[Nat],
			abelian, endomorphism, fixesSquare Fact,
			x *Expr[A],
			xIn, primary Fact,
		) {
			grp := a.Have(
				"the abelian group has the group and monoid laws",
				"group_on(G) ∧ comm_monoid_on(G.carrier, G.mul, G.one)",
				By(abelian, abelian_group.GroupOn, abelian_group.MonoidOn))
			image := a.Have(
				"the image of x belongs to the group",
				"f(x) ∈ G.carrier",
				By(endomorphism, xIn, group_homomorphism.MapIn.At(G, G, f, x)))
			inv := a.Have(
				"the inverse of x belongs to the group",
				"G.inv(x) ∈ G.carrier",
				By(xIn, grp, group.InvIn.At(G, x)))
			difference := a.Have(
				"the image of x is x times its difference",
				"«difference»(G, f, x) ∈ G.carrier ∧ f(x) = G.mul(x, «difference»(G, f, x))",
				By(
					grp,
					xIn,
					image,
					inv,
					group.MulIn.At(G, a.TermAs[A]("G.inv(x)"), a.TermAs[A]("f(x)")),
					group.MulInvCancelLeftOn.At(G, x, a.TermAs[A]("f(x)"))))
			inside := a.Have(
				"powers of x and of its difference stay in the group",
				"∀j:num. "+
					"    monoid_pow(G.mul, G.one, x, j) ∈ G.carrier ∧ "+
					"    monoid_pow(G.mul, G.one, «difference»(G, f, x), j) ∈ G.carrier",
				By(difference, grp, xIn, At(group.PowIn.Inst[A](), G)))
			Y := a.TermAs[A]("«difference»(G, f, x)")
			Xl := a.TermAs[A]("monoid_pow(G.mul, G.one, x, l)")
			Yl := a.TermAs[A]("monoid_pow(G.mul, G.one, «difference»(G, f, x), l)")
			one := a.TermAs[A]("G.one")
			mapped := a.Have(
				"f takes the ℓ-th power of x to that power times the ℓ-th power of the difference",
				"f(monoid_pow(G.mul, G.one, x, l)) = "+
					"G.mul(monoid_pow(G.mul, G.one, x, l), monoid_pow(G.mul, G.one, «difference»(G, f, x), l))",
				By(
					endomorphism,
					xIn,
					grp,
					difference,
					group_homomorphism.MapPow.At(G, G, f, x, l),
					comm_monoid.MulPowOn.At(
						a.TermAs[Set[A]]("G.carrier"),
						a.TermAs[Fun2[A, A, A]]("G.mul"),
						one,
						x,
						Y,
						l)))
			cancel := a.Have(
				"f fixes the ℓ-th power of x exactly when the ℓ-th power of the difference is the unit",
				"(f(monoid_pow(G.mul, G.one, x, l)) = monoid_pow(G.mul, G.one, x, l)) ⇔ "+
					"monoid_pow(G.mul, G.one, «difference»(G, f, x), l) = G.one",
				By(
					grp,
					mapped,
					inside.At(l),
					group.RightIdentityOn.At(G, Xl),
					group.OneIn.At(G),
					group.LeftCancelOn.At(G, Xl, Yl, one)))
			_, exponent := a.UnpackAs[Nat](primary, "n")
			killed := a.Conjuncts(
				a.Unfolded(exponent, GroupTorsionDef),
				"the difference lies in the group",
				"the ℓ^n-th power of the difference is the unit")[1]
			forward := a.Have(
				"lowering the exponent one ℓ at a time, a fixed ℓ-th iterate leaves the difference killed by ℓ",
				"function_iterate(f, l, x) = x ⇒ monoid_pow(G.mul, G.one, «difference»(G, f, x), l) = G.one",
				By(abelian, endomorphism, fixesSquare, xIn, difference, killed, At(descent, G, f, l)))
			divides := a.Have(
				"ℓ divides ℓ²",
				"l ∣ l ^ 2",
				By(Normalized, nat_divides.DividesOwnMultiple.At(l, l), nat_arith.PowTwo.At(l)))
			layers := a.Have(
				"so the ℓ-torsion lies in the ℓ²-torsion",
				"group_torsion(G, l) ⊆ group_torsion(G, l ^ 2)",
				By(grp, divides, TorsionLayerInclusion.At(G, l, a.TermAs[Nat]("l ^ 2"))))
			constant := a.Have(
				"a fixed difference is taken once more at each iterate",
				Statement{
					Hypotheses: []string{"f(«difference»(G, f, x)) = «difference»(G, f, x)"},
					Conclusion: "function_iterate(f, l, x) = " +
						"G.mul(x, monoid_pow(G.mul, G.one, «difference»(G, f, x), l))",
				},
				Derive(func(b *Argument) {
					fixed := b.Assume()
					b.Show(
						"the ℓ-th iterate is x times ℓ copies of the difference",
						By(endomorphism, xIn, difference, fixed, At(shift, G, f, x, Y, l)))
				}))
			back := a.Have(
				"when the difference is killed by ℓ, it lies in the "+
					"ℓ²-torsion, f fixes it, and the ℓ-th iterate fixes x",
				"monoid_pow(G.mul, G.one, «difference»(G, f, x), l) = G.one ⇒ function_iterate(f, l, x) = x",
				BySets(
					layers,
					constant,
					fixesSquare,
					xIn,
					difference,
					grp,
					GroupTorsionDef.At(G, l),
					group.RightIdentityOn.At(G, x)))
			a.Show(
				"the two fixing conditions both say the ℓ-th power of the difference is the unit",
				By(cancel, forward, back))
		})
	}),
})}

// differenceTorsionDescent — when the ℓ-th iterate of f fixes x, a difference y of x (f(x) = x·y) killed by some
// ℓ^n is killed by ℓ: by induction on n, the ℓ-th powers of x and y satisfy the same hypotheses with ℓ^n, so the
// ℓ-th power of y is killed by ℓ, y lies in the ℓ²-torsion, f fixes it, and the ℓ-th iterate gives y^ℓ = 1.
func differenceTorsionDescent(ctx *Script, shift *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"group_homomorphism(G,G,f)",
			"∀z:A. z∈group_torsion(G,l^2) ⇒ f(z)=z",
		},
		Conclusion: "∀n:num. ∀x y:A. " +
			"    x∈G.carrier ∧ " +
			"    y∈G.carrier ∧ " +
			"    f(x)=G.mul(x,y) ∧ " +
			"    function_iterate(f,l,x)=x ∧ " +
			"    monoid_pow(G.mul,G.one,y,l^n)=G.one ⇒ " +
			"    monoid_pow(G.mul,G.one,y,l)=G.one",
	}, func(a *Argument, G *Expr[GroupOps[A]], f *Arrow[A, A], l *Expr[Nat], h Fact) {
		grp := a.Have(
			"the group product is a commutative monoid",
			"group_on(G) ∧ comm_monoid_on(G.carrier,G.mul,G.one)",
			By(h, abelian_group.GroupOn, abelian_group.MonoidOn))
		inside := a.Have(
			"powers preserve the group carrier",
			"∀a:A. ∀j:num. a∈G.carrier ⇒ monoid_pow(G.mul,G.one,a,j)∈G.carrier",
			By(grp, At(group.PowIn.Inst[A](), G)))
		mapPow := a.Have(
			"the endomorphism commutes with every power",
			"∀a:A. ∀j:num. a∈G.carrier ⇒ f(monoid_pow(G.mul,G.one,a,j))=monoid_pow(G.mul,G.one,f(a),j)",
			By(h, At(group_homomorphism.MapPow.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, f)))
		F := a.TermAs[Fun[A, A]]("function_iterate(f,l)")
		itHom := a.Have(
			"the l-th iterate is an endomorphism",
			"group_homomorphism(G,G,function_iterate(f,l))",
			By(h, At(Inst(group_homomorphism.IterateHom, TypeBinder.BindA[A]()), G, f)))
		itMap := a.Have(
			"the l-th iterate commutes with powers",
			Statement{
				Binders: "∀a:A. ∀j:num.",
				Hypotheses: []string{
					"a ∈ G.carrier",
				},
				Conclusion: "function_iterate(f, l, monoid_pow(G.mul, G.one, a, j)) = " +
					"monoid_pow(G.mul, G.one, function_iterate(f, l, a), j)",
			},
			By(
				itHom,
				At(group_homomorphism.MapPow.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, F)))
		prod := a.Have(
			"the power of a product is the product of the powers",
			Statement{
				Binders: "∀a b:A. ∀j:num.",
				Hypotheses: []string{
					"a ∈ G.carrier",
					"b ∈ G.carrier",
				},
				Conclusion: "monoid_pow(G.mul, G.one, G.mul(a, b), j) = " +
					"G.mul(monoid_pow(G.mul, G.one, a, j), monoid_pow(G.mul, G.one, b, j))",
			},
			By(
				grp,
				At(
					comm_monoid.MulPowOn.Inst[A](),
					a.TermAs[Set[A]]("G.carrier"),
					a.TermAs[Fun2[A, A, A]]("G.mul"),
					a.TermAs[A]("G.one"))))
		power := a.Have(
			"taking successive powers multiplies exponents",
			Statement{
				Binders: "∀a:A. ∀r s:num.",
				Hypotheses: []string{
					"a ∈ G.carrier",
				},
				Conclusion: "monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, a, r), s) = " +
					"monoid_pow(G.mul, G.one, a, r * s)",
			},
			By(grp, At(group.PowPow.Inst[A](), G)))
		a.Induct("n")
		a.Base(
			"at n = 0 the difference is killed by ℓ⁰ = 1, so it is the unit",
			func(b *Argument) {
				b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				bound := b.Assume()
				b.Show(
					"and every power of the unit is the unit",
					By(Normalized, bound, grp, nat_arith.NatPow, group.PowOne.At(G, y), group.OnePow.At(G, l)))
			})
		a.Step(
			"from ℓ^(n+1) to ℓ^n: pass to the ℓ-th powers of x and of the difference",
			func(b *Argument, ih Fact) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				old := b.Assume()
				X := b.TermAs[A]("monoid_pow(G.mul,G.one,x,l)")
				Y := b.TermAs[A]("monoid_pow(G.mul,G.one,y,l)")
				lift := b.Have(
					"the ℓ-th powers of x and y satisfy the difference relation, and the ℓ-th iterate fixes the first",
					"f(monoid_pow(G.mul,G.one,x,l))=G.mul(monoid_pow(G.mul,G.one,x,l),monoid_pow(G.mul,G.one,y,l)) ∧ "+
						"function_iterate(f,l,monoid_pow(G.mul,G.one,x,l))=monoid_pow(G.mul,G.one,x,l)",
					By(old, mapPow.At(x, l), prod.At(x, y, l), itMap.At(x, l)))
				shorter := b.Have(
					"the ℓ-th power of y is killed by ℓ^n",
					"monoid_pow(G.mul,G.one,monoid_pow(G.mul,G.one,y,l),l^n)=G.one",
					By(old, power.At(y, l, b.TermAs[Nat]("l^n")), nat_arith.NatPow))
				square := b.Have(
					"so, by the induction hypothesis, it is killed by ℓ",
					"monoid_pow(G.mul,G.one,monoid_pow(G.mul,G.one,y,l),l)=G.one",
					By(ih.At(X, Y), lift, shorter, old, inside.At(x, l), inside.At(y, l)))
				squareOrder := b.Have(
					"so y is killed by ℓ²",
					"monoid_pow(G.mul,G.one,y,l^2)=G.one",
					By(square, old, power.At(y, l, l), nat_arith.PowTwo.At(l)))
				fixed := b.Have(
					"f fixes y, which lies in the ℓ²-torsion",
					"f(y)=y",
					BySets(old, h, squareOrder, GroupTorsionDef.At(G, b.TermAs[Nat]("l^2"))))
				endpoint := b.Have(
					"the ℓ-th iterate of x is x times the ℓ-th power of y",
					"function_iterate(f,l,x)=G.mul(x,monoid_pow(G.mul,G.one,y,l))",
					By(old, h, fixed, At(shift, G, f, x, y, l)))
				equal := b.Have(
					"the two products with left factor x agree",
					"G.mul(x,monoid_pow(G.mul,G.one,y,l))=G.mul(x,G.one)",
					By(endpoint, old, grp, group.RightIdentityOn.At(G, x)))
				members := b.Have(
					"left cancellation takes place in the group carrier",
					"x∈G.carrier ∧ monoid_pow(G.mul,G.one,y,l)∈G.carrier ∧ G.one∈G.carrier",
					By(grp, old, inside.At(y, l), group.OneIn.At(G)))
				b.Show(
					"cancelling x, the ℓ-th power of y is the unit",
					By(grp, equal, members, group.LeftCancelOn.At(G, x, Y, b.TermAs[A]("G.one"))))
			})
	})
}

// fixedDifferenceIterates — when f(x) = x·y and f fixes y, the n-th iterate of f takes x to x·yⁿ: each iterate
// multiplies by one more copy of y.
func fixedDifferenceIterates(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → A). ∀x y:A. ∀n:num.",
		Hypotheses: []string{
			"group_homomorphism(G,G,f)",
			"x∈G.carrier",
			"y∈G.carrier",
			"f(x)=G.mul(x,y)",
			"f(y)=y",
		},
		Conclusion: "function_iterate(f,n,x)=G.mul(x,monoid_pow(G.mul,G.one,y,n))",
	}, func(a *Argument, G *Expr[GroupOps[A]], f *Arrow[A, A], x, y *Expr[A], n *Expr[Nat], h Fact) {
		grp := a.Have(
			"the endomorphism acts on a group",
			"group_on(G)",
			By(h, group_homomorphism.GroupHomomorphism.At(G, G, f)))
		inside := a.Have(
			"all powers of y lie in the group",
			"∀j:num. monoid_pow(G.mul,G.one,y,j)∈G.carrier",
			By(h, grp, At(group.PowIn.Inst[A](), G, y)))
		fixed := a.Have(
			"f fixes all powers of y",
			"∀j:num. f(monoid_pow(G.mul,G.one,y,j))=monoid_pow(G.mul,G.one,y,j)",
			By(h, At(group_homomorphism.MapPow.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, f, y)))
		a.Induct(n)
		a.Base(
			"the zeroth iterate is x = x·y⁰",
			func(b *Argument) {
				b.Show(
					"y⁰ is the unit",
					By(
						Normalized,
						At(nat_arith.FunctionIterateZero, f, x),
						h,
						grp,
						comm_monoid.MonoidPowDef,
						group.RightIdentityOn.At(G, x)))
			})
		a.Step(
			"each iterate multiplies by one more copy of y",
			func(b *Argument, ih Fact) {
				yn := b.TermAs[A]("monoid_pow(G.mul,G.one,y,n)")
				first := b.Have(
					"the (n+1)-th iterate is f of the n-th",
					"function_iterate(f,suc(n),x)=f(G.mul(x,monoid_pow(G.mul,G.one,y,n)))",
					By(At(nat_arith.FunctionIterateSuc, f, n, x), ih))
				mapped := b.Have(
					"f fixes yⁿ and takes x to x·y",
					"f(G.mul(x,monoid_pow(G.mul,G.one,y,n)))=G.mul(G.mul(x,y),monoid_pow(G.mul,G.one,y,n))",
					By(h, fixed.At(n), inside.At(n), group_homomorphism.MapMul.At(G, G, f, x, yn)))
				next := b.Have(
					"one copy of y extends the power",
					"monoid_pow(G.mul,G.one,y,suc(n))=G.mul(y,monoid_pow(G.mul,G.one,y,n))",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					Basic())
				b.Show(
					"so it is x·yⁿ⁺¹, regrouped",
					By(first, mapped, next, grp, h, inside.At(n), group.AssocOn.At(G, x, y, yn)))
			})
	})
}
