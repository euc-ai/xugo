// coordinates.go — the Tate module read coordinate by coordinate: its operations at each level
// (TateModuleCoordinates), the coordinates of a Tate sequence as compatible roots in the divisible part,
// a natural number acting by its power, the image and kernel of evaluation at level k
// (TateCoordinateImage, TateCoordinateKernel), and no torsion over the ℓ-adic integers
// (TateModuleTorsionFree).

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// TateModuleCoordinates — at each coordinate the zero, sum, inverse and scalar multiple of the Tate module are the
// unit, the group product, the group inverse and the scalar's residue there acting as an integer, since the
// inverse limit takes its operations from the sequences of its torsion tower.
var TateModuleCoordinates = tateModuleCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "TateModuleCoordinates",
	Key:  "prop_d695f2a783594113",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀l k:num. ∀u v:(num → A). ∀a:(num → int).",
		Conclusion: "tate_module(G,l).zero(k)=G.one ∧ " +
			"tate_module(G,l).add(u,v,k)=G.mul(u(k),v(k)) ∧ " +
			"tate_module(G,l).neg(u,k)=G.inv(u(k)) ∧ " +
			"tate_module(G,l).smul(a,u,k)=group_integer_module(G).smul(a(k),u(k))",
	}, func(a *Argument) {
		a.Show(
			"read the operations of the inverse limit of the torsion tower at the coordinate",
			Simp(
				Fwd(TateModuleDef),
				Fwd(adic_integers.AdicLimitModuleDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModNegDef),
				Fwd(module_record.ModSmulDef),
				Fwd(derived_limit.SequenceModuleCoordinates),
				Fwd(module_record.RestrictModuleDef),
				Fwd(GroupIntegerModuleDef)),
			Basic())
	}),
})}

// divisibleCoordinates — each coordinate of a Tate sequence lies in the
// torsion of its level and in the divisible part, and the coordinate n places
// later is an l^n-th root of it.
var divisibleCoordinates = divisibleCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "divisibleCoordinates",
	Key:  "prop_97d7bf51ec13897a",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num. ∀s:(num → A).",
		Hypotheses: []string{"group_on(G)", "s ∈ tate_module(G,l).carrier"},
		Conclusion: "(∀j:num. " +
			"    s(j) ∈ G.carrier ∧ s(j) ∈ group_torsion(G,l ^ j) ∧ s(j) ∈ group_divisible_part(G,l)) ∧ " +
			"(∀j n:num. monoid_pow(G.mul,G.one,s(j + n),l ^ n) = s(j))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		s *Arrow[Nat, A],
		given Fact,
	) {
		compatible := a.Have(
			"each coordinate lies in its torsion level and has a compatible successor",
			"(∀k:num. s(k) ∈ group_torsion(G,l ^ k)) ∧ (∀k:num. s(k) = monoid_pow(G.mul,G.one,s(k + 1),l))",
			By(given, TateModuleMembership.At(G, l, s)))
		groupChain := a.Have(
			"the torsion sequence is a root chain in the group carrier",
			"∀k:num. s(k) ∈ G.carrier ∧ s(k) = monoid_pow(G.mul,G.one,s(k + 1),l)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"membership in the torsion group includes group membership",
					BySets(compatible, abelian_torsion.GroupTorsionDef.At(G, b.TermAs[Nat]("l ^ k"))))
			}))
		powers := a.Have(
			"an iterated transition has exponent l to the number of steps",
			"∀j n:num. monoid_pow(G.mul,G.one,s(j + n),l ^ n) = s(j)",
			By(groupChain, given, At(group.IteratedRootChain, G, l, s)))
		divisible := a.Have(
			"the later coordinate witnesses every required root",
			"∀j n:num. ∃y:A. y ∈ G.carrier ∧ monoid_pow(G.mul,G.one,y,l ^ n) = s(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("n")
				b.Take(b.TermAs[A]("s(j + n)"))
				b.Show(
					"the later point belongs to G and maps to the chosen coordinate",
					By(powers, groupChain))
			}))
		a.Show(
			"all coordinates belong to the divisible part with the stated transition formula",
			BySets(divisible, powers, compatible, groupChain, abelian_torsion.GroupDivisiblePartDef.At(G, l)))
	}),
	Reading: "Every required l-power root of a coordinate is present later in the same " +
		"sequence. This places the coordinate in the divisible part before any finiteness assumption.",
})}

func reducePowerExponent(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀x:A. ∀N n:num.",
		Hypotheses: []string{
			"group_on(G)",
			"x ∈ G.carrier",
			"0 < N",
			"monoid_pow(G.mul, G.one, x, N) = G.one",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, n) = monoid_pow(G.mul, G.one, x, rem(n, N))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		x *Expr[A],
		N, n *Expr[Nat],
		given Fact,
	) {
		nonzero := a.Have(
			"the modulus is nonzero",
			"N ≠ 0",
			ByArith(given))
		quotient := a.TermAs[Nat]("div(n,N)")
		rem := a.TermAs[Nat]("rem(n,N)")
		product := a.TermAs[Nat]("N * div(n,N)")
		division := a.Have(
			"write the exponent as its multiple of N plus its remainder",
			"n = N * div(n,N) + rem(n,N)",
			By(Normalized, nonzero, nat_div_mod.Division.At(n, N), nat_arith.MulSym.At(N, quotient)))
		multiple := a.Have(
			"the multiple of N contributes the identity",
			"monoid_pow(G.mul,G.one,x,N * div(n,N)) = G.one",
			By(given, group.PowPow.At(G, x, N, quotient), group.OnePow.At(G, quotient)))
		a.Show(
			"only the remainder acts",
			By(
				given,
				division,
				multiple,
				group.PowAdd.At(G, x, product, rem),
				group.PowIn.At(G, x, rem),
				group.LeftIdentityOn.At(G, a.TermAs[A]("monoid_pow(G.mul,G.one,x,rem(n,N))"))))
	})
}

// naturalScalarCoordinates — the embedded natural number m acts on every
// coordinate of a Tate sequence by the m-th power.
var naturalScalarCoordinates = naturalScalarCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "naturalScalarCoordinates",
	Key:  "prop_a1c492e701fbdc64",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l m j:num. ∀s:(num → A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
			"s ∈ tate_module(G, l).carrier",
		},
		Conclusion: "tate_module(G, l).smul(integer_map(adic_integer_ring(l), int_of_num(m)), s, j) = " +
			"monoid_pow(G.mul, G.one, s(j), m)",
	}, func(
		ctx *Script,
		headline string,
	) *GoalStackNode {
		powerRem := reducePowerExponent(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			G *Expr[GroupOps[A]],
			l, m, j *Expr[Nat],
			s *Arrow[Nat, A],
			given Fact,
		) {
			order := a.TermAs[Nat]("l ^ j")
			torsion := a.Have(
				"the level exponent kills the chosen coordinate",
				"s(j) ∈ G.carrier ∧ monoid_pow(G.mul,G.one,s(j),l ^ j) = G.one",
				BySets(
					given,
					abelian_group.GroupOn.At(G),
					At(divisibleCoordinates, G, l, s),
					abelian_torsion.GroupTorsionDef.At(G, order)))
			positive := a.Have(
				"the level exponent is positive",
				"0 < l ^ j",
				ByArith(given, nat_arith.PowEqZero.At(l, j)))
			residue := a.Have(
				"the j-th residue of the embedded scalar is the natural remainder",
				"integer_map(adic_integer_ring(l),int_of_num(m),j) = int_of_num(rem(m,l ^ j))",
				By(
					given,
					adic_integers.AdicIntegerMapResidues.At(l),
					int_div_rem.OfNumRem.At(m, order),
					int_pow.OfNumPow.At(l, j)))
			a.Do(Simp(Fwd(TateModuleCoordinates)))
			rem := a.TermAs[Nat]("rem(m,l ^ j)")
			a.Show(
				"the coordinate power is unchanged by reduction modulo its annihilator",
				By(
					positive,
					residue,
					torsion,
					given,
					int_embed.EmbedNonneg.At(rem),
					int_embed.OfNumRetract.At(rem),
					abelian_group.GroupOn.At(G),
					At(powerRem, G, s.Apply(j), order, m)))
		})
	}),
	Reading: "The integer defining the scalar is reduced modulo l^j in coordinate " +
		"j. The coordinate is killed by l^j, so reduction leaves the power unchanged.",
})}

// TateCoordinateImage — evaluating a Tate sequence at level k maps onto the
// l^k-torsion in the divisible part.
var TateCoordinateImage = tateCoordinateImageThm{family.Add(registry.ProofEntry{
	Name: "TateCoordinateImage",
	Key:  "prop_bbfe5aca7dc10675",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l k:num.",
		Hypotheses: []string{"abelian_group_on(G)", "finite(group_torsion(G,l))"},
		Conclusion: "image(λs:(num → A). s(k),tate_module(G,l).carrier) = " +
			"group_divisible_part(G,l) ∩ group_torsion(G,l ^ k)",
	}, func(a *Argument, G *Expr[GroupOps[A]], l, k *Expr[Nat], given Fact) {
		_, dDef := a.LetAs[Set[A]]("D", "group_divisible_part(G,l)")
		inclusion := a.Have(
			"the divisible part is contained in the group",
			"D ⊆ G.carrier",
			BySets(dDef, abelian_torsion.GroupDivisiblePartDef.At(G, l)))
		roots := a.Have(
			"each divisible point has a divisible l-th root",
			"∀y:A. y ∈ D ⇒ ∃z:A. z ∈ D ∧ y = monoid_pow(G.mul,G.one,z,l)",
			By(dDef, given, At(abelian_torsion.DivisiblePartPowerSurjective, G, l)))
		onto := a.Have(
			"a divisible point killed by the level exponent lifts to a Tate sequence",
			"∀x:A. x ∈ D ∩ group_torsion(G,l ^ k) ⇒ ∃s:(num → A). s ∈ tate_module(G,l).carrier ∧ s(k) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				point := b.Assume()
				order := b.TermAs[Nat]("l ^ k")
				killed := b.Have(
					"the level exponent kills x",
					"x ∈ D ∧ monoid_pow(G.mul,G.one,x,l ^ k) = G.one",
					BySets(point, abelian_torsion.GroupTorsionDef.At(G, order)))
				pred := b.TermAs[Fun2[Nat, A, Bool]]("λn:num. λy:A. y ∈ D")
				rel := b.TermAs[Fun3[Nat, A, A, Bool]]("λn:num. λy:A. λz:A. y = monoid_pow(G.mul,G.one,z,l)")
				r, chain := b.ObtainAs[Fun[Nat, A]](
					"choose successive roots, starting at x",
					"∃r:(num → A). r(0) = x ∧ (∀j:num. r(j) ∈ D ∧ r(j) = monoid_pow(G.mul,G.one,r(j + 1),l))",
					By(killed, roots, nat_arith.DependentChoice.At(pred, rel, x)))
				f, fDef := b.LetAs[Fun[A, A]]("f", "λy:A. monoid_pow(G.mul,G.one,y,l ^ k)")
				b.Take(b.TermAs[Fun[Nat, A]]("λn:num. f(r(n))"))
				groupChain := b.Have(
					"these roots form a compatible chain in G",
					"∀j:num. r(j) ∈ G.carrier ∧ r(j) = monoid_pow(G.mul,G.one,r(j + 1),l)",
					BySets(chain, inclusion))
				returns := b.Have(
					"the j-th root raised to l^j returns to x",
					"∀j:num. monoid_pow(G.mul,G.one,r(j),l ^ j) = x",
					By(
						chain,
						groupChain,
						given,
						abelian_group.GroupOn.At(G),
						At(group.IteratedRootChain, G, l, r, b.TermAs[Nat]("0")),
						nat_arith.AddLeftZeroClause))
				powerHom := b.Have(
					"the l^k-th power preserves products",
					"group_homomorphism(G,G,f)",
					By(fDef, given, group_homomorphism.PowerHomomorphism.At(G, order)))
				coordinates := b.Have(
					"raising the root chain to l^k gives compatible torsion coordinates",
					"∀j:num. f(r(j)) ∈ group_torsion(G,l ^ j) ∧ f(r(j)) = monoid_pow(G.mul,G.one,f(r(j + 1)),l)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						rj := c.TermAs[A]("r(j)")
						orderJ := c.TermAs[Nat]("l ^ j")
						mapped := c.Have(
							"the l^j-th power of f(r(j)) is f(x), the identity",
							"f(r(j)) ∈ G.carrier ∧ monoid_pow(G.mul,G.one,f(r(j)),l ^ j) = G.one",
							By(
								killed,
								fDef,
								powerHom,
								returns,
								groupChain,
								group_homomorphism.MapIn.At(G, G, f, rj),
								group_homomorphism.MapPow.At(G, G, f, rj, orderJ)))
						c.Show(
							"the power map commutes with the transition to j",
							BySets(
								mapped,
								powerHom,
								groupChain,
								abelian_torsion.GroupTorsionDef.At(G, orderJ),
								group_homomorphism.MapPow.At(G, G, f, c.TermAs[A]("r(j + 1)"), l)))
					}))
				b.Show(
					"the resulting sequence has x in coordinate k",
					BySets(
						TateModuleMembership.At(G, l, b.TermAs[Fun[Nat, A]]("λn:num. f(r(n))")),
						coordinates,
						returns,
						fDef))
			}))
		lands := a.Have(
			"every coordinate belongs to the divisible torsion at its level",
			"∀s:(num → A). s ∈ tate_module(G,l).carrier ⇒ s(k) ∈ D ∩ group_torsion(G,l ^ k)",
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, A]]("s")
				inside := b.Assume()
				b.Show(
					"later coordinates supply every required root",
					BySets(dDef, given, inside, abelian_group.GroupOn.At(G), At(divisibleCoordinates, G, l, s)))
			}))
		a.Show(
			"the lift and the coordinate inclusion identify the image",
			BySets(lands, onto))
	}),
	Reading: "Starting at a divisible l^k-torsion point x, choose successive l-th roots " +
		"r(j) in the divisible part. The sequence whose j-th coordinate is r(j) raised to " +
		"l^k is compatible and lies in the j-th torsion group. Its k-th coordinate is x.",
})}

// TateCoordinateKernel — evaluation at level k kills exactly the l^k-multiples
// of the Tate module.
var TateCoordinateKernel = tateCoordinateKernelThm{family.Add(registry.ProofEntry{
	Name: "TateCoordinateKernel",
	Key:  "prop_ffdf71a442bdd717",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l k:num. ∀s:(num → A).",
		Hypotheses: []string{"abelian_group_on(G)", "0 < l", "s ∈ tate_module(G,l).carrier"},
		Conclusion: "s(k) = G.one ⇔ " +
			"∃t:(num → A). " +
			"    t ∈ tate_module(G,l).carrier ∧ " +
			"    s = tate_module(G,l).smul(integer_map(adic_integer_ring(l),int_of_num(l ^ k)),t)",
	}, func(a *Argument, G *Expr[GroupOps[A]], l, k *Expr[Nat], s *Arrow[Nat, A], given Fact) {
		order := a.TermAs[Nat]("l ^ k")
		a.Iff()
		a.Forward(
			"a sequence trivial at level k is divisible by l to the k",
			func(b *Argument, trivial Fact) {
				t, tDef := b.LetAs[Fun[Nat, A]]("t", "λj:num. s(k + j)")
				b.Take(t)
				levels := b.Have(
					"the shifted sequence satisfies the torsion and compatibility conditions",
					"∀j:num. t(j) ∈ group_torsion(G,l ^ j) ∧ t(j) = monoid_pow(G.mul,G.one,t(j + 1),l)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						shift := c.Have(
							"taking a successor commutes with shifting",
							"k + (j + 1) = (k + j) + 1",
							ByArith())
						killed := c.Have(
							"the later coordinate maps to the identity at level k",
							"s(k + j) ∈ G.carrier ∧ monoid_pow(G.mul,G.one,s(k + j),l ^ j) = G.one",
							By(Normalized, trivial, given, abelian_group.GroupOn.At(G), At(divisibleCoordinates, G, l, s)))
						compatible := c.Have(
							"the shifted adjacent coordinates are still compatible",
							"s(k + j) = monoid_pow(G.mul,G.one,s((k + j) + 1),l)",
							BySets(given, TateModuleMembership.At(G, l, s)))
						c.Show(
							"shifting gives a point of the required torsion and preserves the transition",
							BySets(
								tDef,
								shift,
								killed,
								compatible,
								abelian_torsion.GroupTorsionDef.At(G, c.TermAs[Nat]("l ^ j"))))
					}))
				member := b.Have(
					"the shifted sequence is a Tate sequence",
					"t ∈ tate_module(G,l).carrier",
					BySets(levels, TateModuleMembership.At(G, l, t)))
				equality := b.Have(
					"multiplying the shift recovers the original sequence",
					"s = tate_module(G,l).smul(integer_map(adic_integer_ring(l),int_of_num(l ^ k)),t)",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"an iterated transition computes each original coordinate",
							By(
								tDef,
								member,
								given,
								At(naturalScalarCoordinates, G, l, order, j, t),
								abelian_group.GroupOn.At(G),
								At(divisibleCoordinates, G, l, s),
								nat_arith.AddSym.At(j, k)))
					}))
				b.Show(
					"the shift is the required root",
					By(member, equality))
			})
		a.Backward(
			"a multiple by l to the k is trivial at level k",
			func(b *Argument, exists Fact) {
				t, multiple := b.UnpackAs[Fun[Nat, A]](exists, "t")
				inLevel := b.Have(
					"the k-th coordinate of t belongs to the k-th torsion subgroup",
					"t(k) ∈ group_torsion(G,l ^ k)",
					BySets(multiple, TateModuleMembership.At(G, l, t)))
				killed := b.Have(
					"its power by l to the k is the identity",
					"monoid_pow(G.mul,G.one,t(k),l ^ k) = G.one",
					BySets(inLevel, abelian_torsion.GroupTorsionDef.At(G, order)))
				b.Show(
					"the scalar acts by this power in coordinate k",
					By(multiple, killed, given, At(naturalScalarCoordinates, G, l, order, k, t)))
			})
	}),
	Reading: "The k-th coordinate is killed by the l^k-th power. Conversely, if this " +
		"coordinate equals the identity, the sequence shifted by k places satisfies the " +
		"original torsion bounds, and applying l^k to that shift recovers every coordinate.",
})}

func tatePrimePowerInjective(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k:num. ∀s:(num → A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
			"s ∈ tate_module(G,l).carrier",
			"tate_module(G,l).smul(integer_map(adic_integer_ring(l),int_of_num(l ^ k)),s) = " +
				"tate_module(G,l).zero",
		},
		Conclusion: "s = tate_module(G,l).zero",
	}, func(a *Argument, G *Expr[GroupOps[A]], l, k *Expr[Nat], s *Arrow[Nat, A], given Fact) {
		a.Do(Funext())
		j := a.FixAs[Nat]("j")
		exp := a.TermAs[Nat]("l ^ k")
		higher := a.TermAs[Nat]("j+k")
		killed := a.Have(
			"the prime power kills the higher coordinate",
			"monoid_pow(G.mul,G.one,s(j+k),l ^ k) = G.one",
			By(
				given,
				At(TateModuleCoordinates, G, l, higher),
				At(naturalScalarCoordinates, G, l, exp, higher, s)))
		a.Show(
			"compatibility identifies the killed power with the lower coordinate",
			By(
				given,
				killed,
				At(TateModuleCoordinates, G, l, j),
				abelian_group.GroupOn.At(G),
				At(divisibleCoordinates, G, l, s)))
	})
}

func adicScalarDividesPower(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀l:num. ∀c:(num → int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"c ∈ adic_integer_ring(l).carrier",
			"c ≠ adic_integer_ring(l).zero",
		},
		Conclusion: "∃k:num. ∃b:(num → int). " +
			"    b ∈ adic_integer_ring(l).carrier ∧ " +
			"    integer_map(adic_integer_ring(l),int_of_num(l ^ k)) = adic_integer_ring(l).mul(b,c)",
	}, func(a *Argument, l *Expr[Nat], c *Arrow[Nat, Int], given Fact) {
		R, rDef := a.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		I, iDef := a.LetAs[Set[Fun[Nat, Int]]]("I", "ideal_span(R,{c})")
		ring := a.Have(
			"the adic integral domain is a commutative ring",
			"comm_ring_on(R)",
			By(given, rDef, At(adic_integers.AdicIntegerRing, l), At(integral_domain.Ring, R)))
		singleton := a.TermAs[Set[Fun[Nat, Int]]]("{c}")
		inside := a.Have(
			"the singleton generator lies in the carrier",
			"{c} ⊆ R.carrier",
			BySets(given))
		ideal := a.Have(
			"the generated ideal contains its nonzero generator",
			"ring_ideal(R,I) ∧ c ∈ I",
			BySets(
				iDef,
				ring,
				inside,
				At(ring_ideal.SpanIdeal, R, singleton),
				At(ring_ideal.SpanContains, R, singleton)))
		nonzero := a.Have(
			"this ideal differs from the zero ideal",
			"I ≠ {R.zero}",
			BySets(ideal, given))
		applicable := a.Have(
			"the scalar generates a nonzero ideal in the adic ring",
			"ring_ideal(adic_integer_ring(l),I) ∧ I ≠ {adic_integer_ring(l).zero}",
			By(Normalized, rDef, ideal, nonzero))
		k, gen := a.ObtainAs[Nat](
			"classify the ideal by a prime power",
			"∃k:num. I = image(R.mul(integer_map(R,int_pow(int_of_num(l),k))),R.carrier)",
			Simp(Fwd(rDef)),
			By(applicable, given, At(adic_integers.AdicNonzeroIdeal, l, I)))
		p, pDef := a.LetAs[Fun[Nat, Int]]("p", "integer_map(R,int_of_num(l ^ k))")
		image := a.Have(
			"the natural and integer powers give the same generator",
			"I = image(R.mul(p),R.carrier)",
			By(gen, pDef, int_pow.OfNumPow.At(l, k)))
		carrier := a.Have(
			"the prime power lies in the ring",
			"p ∈ R.carrier",
			By(
				Normalized,
				pDef,
				ring,
				At(characteristic_zero.IntegerMapInCarrier, R, a.TermAs[Int]("int_of_num(l ^ k)"))))
		one := a.TermAs[Fun[Nat, Int]]("R.one")
		unit := a.Have(
			"multiplication by one fixes the power",
			"R.one ∈ R.carrier ∧ R.mul(p,R.one) = p",
			By(
				ring,
				carrier,
				At(comm_ring.OneIn, R),
				At(comm_ring.MulMonoidOn, R),
				At(
					comm_monoid.RightIdentityOn,
					a.TermAs[Set[Fun[Nat, Int]]]("R.carrier"),
					a.TermAs[Fun2[Fun[Nat, Int], Fun[Nat, Int], Fun[Nat, Int]]]("R.mul"),
					one,
					p)))
		inI := a.Have(
			"the image contains the power itself",
			"p ∈ I",
			BySets(unit, image))
		factor := a.Have(
			"the principal ideal consists of multiples of its generator",
			"∃b:(num → int). b ∈ R.carrier ∧ p = R.mul(b,c)",
			BySets(given, ring, inI, iDef, At(ring_ideal.PrincipalIdealMultiples, R, c)))
		a.Take(k)
		a.Show(
			"the chosen multiple is the k-th prime power",
			By(Normalized, pDef, factor))
	})
}

// TateModuleTorsionFree — no nonzero adic scalar annihilates a nonzero Tate sequence.
var TateModuleTorsionFree = tateModuleTorsionFreeThm{family.Add(registry.ProofEntry{
	Name: "TateModuleTorsionFree",
	Key:  "prop_4627f8c19b07e4a1",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"nat_prime(l)",
		},
		Conclusion: "module_torsion_free(adic_integer_ring(l),tate_module(G,l))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		divide := adicScalarDividesPower(ctx)
		injective := tatePrimePowerInjective(ctx)
		return ctx.Theorem(headline, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
			positive := a.Have(
				"the prime base is positive",
				"0 < l",
				ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
			M := a.TermAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("tate_module(G,l)")
			R := a.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
			mod := a.Have(
				"the Tate sequences form an adic module",
				"module_on(adic_integer_ring(l),tate_module(G,l))",
				By(positive, given, At(TateModuleOn, G, l)))
			a.Do(Simp(Fwd(principal_ideal_domain.TorsionFreeDef)))
			c := a.FixAs[Fun[Nat, Int]]("c")
			v := a.FixAs[Fun[Nat, A]]("v")
			kills := a.Assume()
			k, b, multiple := a.Obtain2As[Nat, Fun[Nat, Int]](
				"the scalar divides a prime power",
				"∃k:num. ∃b:(num → int). "+
					"    b ∈ adic_integer_ring(l).carrier ∧ "+
					"    integer_map(adic_integer_ring(l),int_of_num(l^k)) = adic_integer_ring(l).mul(b,c)",
				By(given, kills, At(divide, l, c)))
			killed := a.Have(
				"the prime power also kills v",
				"tate_module(G,l).smul(integer_map(adic_integer_ring(l),int_of_num(l ^ k)),v) = "+
					"tate_module(G,l).zero",
				By(mod, kills, multiple, At(module.SmulMul, R, M, b, c, v), At(module.SmulZero, R, M, b)))
			a.Show(
				"multiplication by the prime power is injective",
				By(given, positive, kills, killed, At(injective, G, l, k, v)))
		})
	}),
	Reading: "l is prime so that every nonzero ideal of the l-adic integers is " +
		"generated by a power of l: a nonzero scalar c divides some l^k, and a sequence " +
		"v that c kills is killed by l^k. Multiplication by l^k is injective on the Tate " +
		"module: by compatibility v(j) is the l^k-th power of v(j + k), which is the " +
		"coordinate j + k of l^k·v, so l^k·v = 0 forces every coordinate of v to vanish.",
})}
