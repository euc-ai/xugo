// ring.go — the residuewise operations make a commutative ring into which
// the integers embed by their residues; for a prime ℓ it is an integral
// domain of characteristic zero.

package adic_integers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_congruence"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicIntegerCommRing — the compatible residues form a commutative ring for every positive base.
var AdicIntegerCommRing = adicIntegerCommRingThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerCommRing",
	Key:  "prop_45aeea94ac7571df",
	Build: family.Theorem(Statement{
		Binders: "∀l:num.",
		Hypotheses: []string{
			"0 < l",
		},
		Conclusion: "comm_ring_on(adic_integer_ring(l))",
	}, func(a *Argument, l *Expr[Nat], positive Fact) {
		_, ringDef := a.LetAs[comm_ring.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		a.Do(Simp(
			Fwd(comm_ring.CommRingOnMonoidIff),
			Fwd(abelian_group.AbelianGroupOn),
			Fwd(group.GroupOn),
			Fwd(comm_monoid.CommMonoidOn),
			Fwd(module_record.AdditiveGroupDef)))
		a.Show(
			"the residue sequences satisfy the commutative ring laws",
			SplitConjAll(
				Case(
					"the ring's zero lies in the carrier",
					Derive(func(b *Argument) {
						value := b.Have(
							"the zero is the residue sequence of the integer 0",
							"R.zero = λk:num. rem(int_of_num(0), «power»(l, k))",
							Simp(Fwd(ringDef), Fwd(AdicIntegerRingDef), Fwd(int_div_rem.ZeroRem)),
							Basic())
						b.Show(
							"these residues form a compatible sequence",
							value.Rw(),
							ringDef.Rw(),
							By(positive, At(AdicIntegerResiduesInCarrier, l, b.TermAs[Int]("0"))))
					})),
				Case(
					"addition preserves the carrier",
					Derive(func(b *Argument) {
						b.Do(ringDef.Rw())
						x := b.FixAs[Fun[Nat, Int]]("x")
						y := b.FixAs[Fun[Nat, Int]]("y")
						inputs := b.Assume()
						operation := b.Have(
							"the operation reduces the integer result coordinatewise",
							"adic_integer_ring(l).add(x, y) = λk:num. rem(x(k) + y(k), «power»(l, k))",
							Funext(),
							Simp(Fwd(AdicIntegerCoordinates)),
							Basic())
						b.Show(
							"the integer operation respects reduction, so the output is compatible",
							operation.Rw(),
							By(
								positive,
								inputs,
								int_congruence.RemOfSum,
								At(adicBinaryResidues, l, b.TermAs[Fun[Int, Fun[Int, Int]]]("int_add"), x, y)))
					})),
				Case(
					"negation preserves the carrier",
					Derive(func(b *Argument) {
						b.Do(ringDef.Rw())
						x := b.FixAs[Fun[Nat, Int]]("x")
						inputs := b.Assume()
						operation := b.Have(
							"the operation reduces the integer result coordinatewise",
							"adic_integer_ring(l).neg(x) = λk:num. rem(-x(k), «power»(l, k))",
							Funext(),
							Simp(Fwd(AdicIntegerCoordinates)),
							Basic())
						b.Show(
							"negation is a binary operation ignoring its second argument, and it respects reduction",
							operation.Rw(),
							By(
								positive,
								inputs,
								int_congruence.RemOfNegation,
								At(adicBinaryResidues, l, b.TermAs[Fun[Int, Fun[Int, Int]]]("λu:int. λv:int. -u"), x, x)))
					})),
				Case(
					"addition associates after reduction",
					Simp(
						Fwd(ringDef),
						Fwd(AdicIntegerRingDef),
						Fwd(int_congruence.RemOfSumReducedSummand),
						Fwd(int_real_lift.AddAssoc)),
					Basic()),
				Case(
					"zero acts as the identity at every coordinate",
					Derive(func(b *Argument) {
						b.Do(ringDef.Rw())
						x := b.FixAs[Fun[Nat, Int]]("x")
						member := b.Assume()
						b.Do(Funext())
						k := b.FixAs[Nat]("k")
						b.Show(
							"reducing the coordinate of a member fixes it",
							Simp(Fwd(AdicIntegerRingDef), Fwd(int_real_lift.AddLeftIdentity)),
							By(
								Normalized,
								member,
								At(AdicIntegerCompatibility, l, k, b.TermAs[Nat]("0"), x),
								nat_arith.AddZero.At(k)))
					})),
				Case(
					"each residue cancels its negative",
					Simp(
						Fwd(ringDef),
						Fwd(AdicIntegerRingDef),
						Fwd(int_congruence.RemOfSumReducedSummand),
						Fwd(int_real_lift.AddLeftInverse),
						Fwd(int_div_rem.ZeroRem)),
					Basic()),
				Case(
					"addition commutes at every level",
					Simp(Fwd(ringDef), Fwd(AdicIntegerRingDef), Fwd(int_real_lift.AddSym)),
					Basic()),
				Case(
					"the ring's one lies in the carrier",
					Derive(func(b *Argument) {
						value := b.Have(
							"the one is the residue sequence of the integer 1",
							"R.one = λk:num. rem(int_of_num(1), «power»(l, k))",
							Simp(Fwd(ringDef), Fwd(AdicIntegerRingDef)),
							Basic())
						b.Show(
							"these residues form a compatible sequence",
							value.Rw(),
							ringDef.Rw(),
							By(positive, At(AdicIntegerResiduesInCarrier, l, b.TermAs[Int]("1"))))
					})),
				Case(
					"multiplication preserves the carrier",
					Derive(func(b *Argument) {
						b.Do(ringDef.Rw())
						x := b.FixAs[Fun[Nat, Int]]("x")
						y := b.FixAs[Fun[Nat, Int]]("y")
						inputs := b.Assume()
						operation := b.Have(
							"the operation reduces the integer result coordinatewise",
							"adic_integer_ring(l).mul(x, y) = λk:num. rem(x(k) * y(k), «power»(l, k))",
							Funext(),
							Simp(Fwd(AdicIntegerCoordinates)),
							Basic())
						b.Show(
							"the integer operation respects reduction, so the output is compatible",
							operation.Rw(),
							By(
								positive,
								inputs,
								int_congruence.RemOfProduct,
								At(adicBinaryResidues, l, b.TermAs[Fun[Int, Fun[Int, Int]]]("int_mul"), x, y)))
					})),
				Case(
					"multiplication commutes at every level",
					Simp(Fwd(ringDef), Fwd(AdicIntegerRingDef), Fwd(int_real_lift.MulSym)),
					Basic()),
				Case(
					"multiplication associates after reduction",
					Simp(
						Fwd(ringDef),
						Fwd(AdicIntegerRingDef),
						Fwd(int_congruence.RemOfProductReducedFactor),
						Fwd(int_real_lift.MulAssoc)),
					Basic()),
				Case(
					"one acts as the identity at every coordinate",
					Derive(func(b *Argument) {
						b.Do(ringDef.Rw())
						x := b.FixAs[Fun[Nat, Int]]("x")
						member := b.Assume()
						b.Do(Funext())
						k := b.FixAs[Nat]("k")
						b.Show(
							"reducing the coordinate of a member fixes it",
							Simp(
								Fwd(AdicIntegerRingDef),
								Fwd(int_congruence.RemOfProductReducedFactor),
								Fwd(int_real_lift.MulLeftIdentity)),
							By(
								Normalized,
								member,
								At(AdicIntegerCompatibility, l, k, b.TermAs[Nat]("0"), x),
								nat_arith.AddZero.At(k)))
					})),
				Case(
					"multiplication distributes over addition at every level",
					Simp(
						Fwd(ringDef),
						Fwd(AdicIntegerRingDef),
						Fwd(int_congruence.RemOfSumReducedSummand),
						Fwd(int_congruence.RemOfProductReducedFactor),
						Fwd(int_real_lift.LeftDistrib)),
					Basic()),
				Case(
					"subtraction adds the negative at every level",
					Simp(
						Fwd(ringDef),
						Fwd(AdicIntegerRingDef),
						Fwd(int_congruence.RemOfSumReducedSummand),
						Fwd(int_real_lift.SubAddNeg)),
					Basic()),
			))
	}),
})}

// AdicIntegerMapResidues — the integer map sends each integer to its sequence of residues.
var AdicIntegerMapResidues = adicIntegerMapResiduesThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerMapResidues", Key: "prop_5f2988f1fcc32e5d",
	Build: family.Theorem(Statement{
		Binders:    "∀l:num.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "integer_map(adic_integer_ring(l)) = λz:int. λk:num. rem(z, «power»(l, k))",
	}, func(a *Argument, l *Expr[Nat], positive Fact) {
		_, fDef := a.LetAs[Fun[Int, Fun[Nat, Int]]](
			"f", "λz:int. λk:num. rem(z, «power»(l, k))")
		R, ringDef := a.LetAs[comm_ring.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		values := a.Have(
			"every residue sequence belongs to the ring",
			"∀z:int. f(z) ∈ R.carrier",
			fDef.Rw(),
			ringDef.Rw(),
			By(positive, At(AdicIntegerResiduesInCarrier, l)))
		image := a.Have(
			"the image lies in the carrier",
			"image(f, 𝕌) ⊆ R.carrier",
			BySets(values))
		additive := a.Have(
			"reduction preserves one and addition",
			"f(1) = R.one ∧ (∀x y:int. f(x+y) = R.add(f(x),f(y)))",
			Simp(Fwd(fDef), Fwd(ringDef), Fwd(AdicIntegerRingDef), Rev(int_congruence.RemOfSum)),
			Basic())
		ring := a.Have(
			"the target is a commutative ring",
			"comm_ring_on(R)",
			ringDef.Rw(),
			By(positive, At(AdicIntegerCommRing, l)))
		a.Show(
			"the integer map is the unique additive map taking one to one",
			By(ring, image, additive, characteristic_zero.IntegerMapHom.At(R)))
	}),
})}

// AdicPrimePowers — the powers of ℓ in the ℓ-adic integers: ℓ^0 is the
// ring's one, every ℓ^n is an ℓ-adic integer, ℓ^(n+1) is ℓ^n times ℓ, and the
// n-th residue of ℓ^n is zero. The integers map into the ring by a
// homomorphism, which keeps one and products, and the residue of ℓ^n at
// level n is its remainder modulo itself.
var AdicPrimePowers = adicPrimePowersThm{family.Add(registry.ProofEntry{
	Name: "AdicPrimePowers",
	Key:  "prop_a8d509b33d399779",
	Build: family.Theorem(Statement{
		Binders:    "∀l n:num.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "«generator»(l, 0) = adic_integer_ring(l).one ∧ " +
			"«generator»(l, n) ∈ adic_integer_ring(l).carrier ∧ " +
			"«generator»(l, n + 1) = adic_integer_ring(l).mul(«generator»(l, n), «generator»(l, 1)) ∧ " +
			"«generator»(l, n, n) = 0",
	}, func(arg *Argument, l *Expr[Nat], n *Expr[Nat], given Fact) {
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		h, hDef := arg.LetAs[Fun[Int, Fun[Nat, Int]]]("h", "integer_map(R)")
		ints := arg.TermAs[module_record.RingOps[Int]]("int_ring")
		exponent := arg.TermAs[Nat]("l ^ n")
		power := arg.TermAs[Int]("«power»(l, n)")
		mapRing := arg.Have(
			"integer residues give a homomorphism to the adic ring",
			"comm_ring_on(R) ∧ ring_homomorphism(int_ring, R, h)",
			By(
				Normalized,
				given,
				rDef,
				hDef,
				At(AdicIntegerCommRing, l),
				At(characteristic_zero.IntegerMapHomomorphism, R)))
		arg.Do(SplitConjAll(Case(
			"the zeroth power maps to one",
			By(mapRing, rDef, hDef, At(ring_homomorphism.MapOne, ints, R, h), int_pow.PowClauses)), Case(
			"every prime power gives an adic integer",
			By(mapRing, rDef, hDef, At(characteristic_zero.IntegerMapInCarrier, R, power))), Case(
			"successive powers differ by one factor of l",
			Derive(func(c *Argument) {
				product := c.Have(
					"the power identity holds in the integers",
					"«power»(l, n + 1) = «power»(l, n) * «power»(l, 1)",
					By(int_pow.PowAdd.At(c.TermAs[Int]("int_of_num(l)"), n, c.TermAs[Nat]("1"))))
				c.Show(
					"the integer homomorphism preserves this product",
					BySets(
						product,
						mapRing,
						rDef,
						hDef,
						At(ring_homomorphism.MapMul, ints, R, h, power, c.TermAs[Int]("«power»(l, 1)"))))
			})), Case(
			"the residue of the modulus at its own level is zero",
			Derive(func(c *Argument) {
				rem := c.Have(
					"each integer power divides itself",
					"rem(«power»(l, n), «power»(l, n)) = 0",
					By(
						At(int_pow.OfNumPow, l, n),
						At(int_div_rem.DividesIffRemZero, power, power),
						At(int_divides.OfNumDivides, exponent, exponent),
						At(nat_divides.DividesRefl, exponent)))
				c.Show(
					"the n-th residue is this remainder",
					By(Normalized, rem, given, rDef, hDef, At(AdicIntegerMapResidues, l)))
			}))))
	}),
})}

// AdicNaturalResidueLift — a natural number t below ℓ^k maps to an ℓ-adic
// integer whose k-th residue has t as its natural representative: the
// integer map takes t to its residues, and t is its own residue modulo ℓ^k.
var AdicNaturalResidueLift = adicNaturalResidueLiftThm{family.Add(registry.ProofEntry{
	Name: "AdicNaturalResidueLift",
	Key:  "prop_5e4f8688547cf7f7",
	Build: family.Theorem(Statement{
		Binders:    "∀l k t:num.",
		Hypotheses: []string{"0 < l", "t < l^k"},
		Conclusion: "integer_map(adic_integer_ring(l), int_of_num(t)) ∈ adic_integer_ring(l).carrier ∧ " +
			"num_of_int(integer_map(adic_integer_ring(l), int_of_num(t), k)) = t",
	}, func(d *Argument, l, k, t *Expr[Nat], given Fact) {
		in := d.Have(
			"the image of a natural number is an adic integer",
			"integer_map(adic_integer_ring(l), int_of_num(t)) ∈ adic_integer_ring(l).carrier",
			By(
				Normalized,
				given,
				At(AdicIntegerMapResidues, l),
				At(AdicIntegerResiduesInCarrier, l, d.TermAs[Int]("int_of_num(t)"))))
		at := d.Have(
			"a bounded representative is unchanged at level k",
			"integer_map(adic_integer_ring(l), int_of_num(t), k) = int_of_num(t)",
			By(
				Normalized,
				given,
				At(AdicIntegerMapResidues, l),
				At(int_pow.OfNumPow, l, k),
				At(int_div_rem.OfNumRem, t, d.TermAs[Nat]("l^k")),
				At(nat_div_mod.ModLessThan, t, d.TermAs[Nat]("l^k"))))
		d.Show(
			"the residue of the lift is the original natural number",
			By(Normalized, in, at, At(int_embed.OfNumRetract, t)))
	}),
})}

// AdicIntegerCharacteristicZero — a base of at least two gives characteristic zero, since the residue of n at level n still equals n.
var AdicIntegerCharacteristicZero = adicIntegerCharacteristicZeroThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerCharacteristicZero", Key: "prop_c486007523c8b37f",
	Build: family.Theorem(Statement{
		Binders:    "∀l:num.",
		Hypotheses: []string{"2 ≤ l"},
		Conclusion: "characteristic_zero(adic_integer_ring(l))",
	}, func(a *Argument, l *Expr[Nat], large Fact) {
		R, rDef := a.LetAs[comm_ring.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		positive := a.Have(
			"the base is positive",
			"0 < l",
			ByArith(large))
		residueRing := a.Have(
			"the residues form a commutative ring",
			"comm_ring_on(R)",
			rDef.Rw(),
			By(positive, At(AdicIntegerCommRing, l)))
		a.Do(Simp(Fwd(ring.CharacteristicZeroDef)))
		n := a.FixAs[Nat]("n")
		nonzero := a.Assume()
		residue := a.Have(
			"the modulus at level n exceeds n",
			"rem(int_of_num(n),«power»(l,n)) = int_of_num(n)",
			By(
				large,
				nat_order.LessThanPowSelf.At(l, n),
				int_pow.OfNumPow.At(l, n),
				int_embed.OfNumLt.At(n, a.TermAs[Nat]("nat_pow(l,n)")),
				int_embed.EmbedNonneg.At(n),
				int_div_rem.RemOfSmall.At(
					a.TermAs[Int]("int_of_num(n)"), a.TermAs[Int]("«power»(l,n)"))))
		value := a.Have(
			"the image of n therefore has coordinate n at that level",
			"integer_map(R,int_of_num(n),n) = int_of_num(n)",
			rDef.Rw(),
			By(Normalized, positive, residue, At(AdicIntegerMapResidues, l)))
		zero := a.Have(
			"the zero sequence has zero there",
			"R.zero(n) = int_of_num(0)",
			Simp(Fwd(rDef), Fwd(AdicIntegerCoordinates)),
			Basic())
		a.Show(
			"the positive additive multiple of one differs from zero at level n",
			By(
				residueRing,
				nonzero,
				zero,
				value,
				characteristic_zero.IntegerMapOfNum.At(R, n),
				int_embed.OfNumEq.At(n, a.TermAs[Nat]("0")),
				nat_order.PosIffNonzero.At(n)))
	}),
})}

// adicProductNonzero — for a prime base, coordinates detecting the two nonzero factors give a nonzero product coordinate at the sum of their levels.
var adicProductNonzero = adicProductNonzeroThm{family.Add(registry.ProofEntry{
	Name: "adicProductNonzero", Key: "prop_552b7e0d65a89196",
	Build: family.Sections(Statement{
		Binders: "∀l r s:num. ∀a b:(num → int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"a ∈ adic_integer_ring(l).carrier",
			"b ∈ adic_integer_ring(l).carrier",
			"a(r) ≠ 0",
			"b(s) ≠ 0",
		},
		Conclusion: "adic_integer_ring(l).mul(a,b,r+s) ≠ 0",
	}, func(ctx *Script, headline string) *GoalStackNode {
		valuations := ctx.Lemma(Statement{
			Binders:    "∀p r s u v:num.",
			Hypotheses: []string{"nat_prime(p)", "¬(nat_pow(p,r) ∣ u)", "¬(nat_pow(p,s) ∣ v)"},
			Conclusion: "¬(nat_pow(p,r+s) ∣ u*v)",
		}, func(a *Argument, p, r, s, u, v *Expr[Nat], prime, first, second Fact) {
			guards := a.Have(
				"the base is at least two and the factors and their product are nonzero",
				"2 ≤ p ∧ u ≠ 0 ∧ v ≠ 0 ∧ u*v ≠ 0",
				By(
					Normalized,
					prime,
					first,
					second,
					nat_prime.PrimeAtLeastTwo.At(p),
					nat_divides.DividesZero.At(a.TermAs[Nat]("nat_pow(p,r)")),
					nat_divides.DividesZero.At(a.TermAs[Nat]("nat_pow(p,s)")),
					nat_arith.MulEqZero.At(u, v)))
			a.Show(
				"the prime multiplicities add, so the product's is less than r+s",
				ByArith(
					prime,
					first,
					second,
					guards,
					nat_multiplicity.DividesIff.At(p, u, r),
					nat_multiplicity.DividesIff.At(p, v, s),
					nat_multiplicity.DividesIff.At(p, a.TermAs[Nat]("u*v"), a.TermAs[Nat]("r+s")),
					nat_multiplicity.MultiplicityMul.At(p, u, v)))
		})
		return ctx.Theorem(headline, func(
			d *Argument,
			l, r, s *Expr[Nat],
			a, b *Arrow[Nat, Int],
			prime, inA, inB, nonzeroA, nonzeroB Fact,
		) {
			u, left := d.ObtainAs[Nat](
				"the first factor at the common level is not divisible by the first power",
				"∃u:num. a(r+s) = int_of_num(u) ∧ ¬(nat_pow(l,r) ∣ u)",
				By(nonzeroA, inA, At(nondivisibleRepresentative, l, r, s, a)))
			v, right := d.ObtainAs[Nat](
				"the second factor there is not divisible by the second power",
				"∃v:num. b(r+s) = int_of_num(v) ∧ ¬(nat_pow(l,s) ∣ v)",
				By(
					Normalized,
					nonzeroB,
					inB,
					At(nondivisibleRepresentative, l, s, r, b),
					nat_arith.AddSym.At(r, s)))
			product := d.Have(
				"the product is not divisible by the modulus at the common level",
				"¬(nat_pow(l,r+s) ∣ u*v)",
				By(prime, left, right, At(valuations, l, r, s, u, v)))
			d.Show(
				"its integer residue is therefore nonzero",
				Simp(Fwd(AdicIntegerCoordinates)),
				By(
					product,
					left,
					right,
					int_pow.OfNumPow.At(l, d.TermAs[Nat]("r+s")),
					int_div_rem.OfNumDividesIffRemZero.At(d.TermAs[Nat]("u*v"), d.TermAs[Nat]("nat_pow(l,r+s)")),
					int_embed.OfNumMul.At(u, v)))
		})
	}),
})}

// AdicIntegerRing — For a prime ℓ the ℓ-adic integers are an integral domain of characteristic zero into which ℤ embeds by residues.
var AdicIntegerRing = adicIntegerRingThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerRing",
	Key:  "prop_dea7efa441f77c87",
	Build: family.Sections(Statement{
		Binders: "∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
		},
		Conclusion: "integral_domain_on(adic_integer_ring(l)) ∧ " +
			"characteristic_zero(adic_integer_ring(l)) ∧ " +
			"ring_homomorphism(int_ring, adic_integer_ring(l), integer_map(adic_integer_ring(l))) ∧ " +
			"injective_on(𝕌, integer_map(adic_integer_ring(l))) ∧ " +
			"(∀z:int. ∀k:num. integer_map(adic_integer_ring(l), z, k) = rem(z, «power»(l, k)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		domain := ctx.Lemma(Statement{
			Binders:    "∀l:num.",
			Hypotheses: []string{"nat_prime(l)"},
			Conclusion: "integral_domain_on(adic_integer_ring(l))",
		}, func(a *Argument, l *Expr[Nat], prime Fact) {
			_, ringDef := a.LetAs[comm_ring.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
			a.Do(Simp(Fwd(integral_domain.IntegralDomainOn)))
			a.Show(
				"the prime base gives a nontrivial ring without zero divisors",
				SplitConjAll(
					Case(
						"the compatible sequences form a commutative ring",
						ringDef.Rw(),
						ByArith(prime, At(AdicIntegerCommRing, l), nat_prime.PrimeAtLeastTwo.At(l))),
					Case(
						"one and zero differ modulo the prime",
						Derive(func(b *Argument) {
							distinct := b.Have(
								"the residues of one and zero already differ at level one",
								"R.one(1) ≠ R.zero(1)",
								Simp(Fwd(ringDef), Fwd(AdicIntegerRingDef), Rev(int_pow.OfNumPow), Fwd(nat_arith.PowOne)),
								ByArith(
									prime,
									nat_prime.PrimeAtLeastTwo.At(l),
									int_embed.OfNumLt.At(b.TermAs[Nat]("1"), l),
									int_div_rem.RemOfSmall.At(b.TermAs[Int]("1"), b.TermAs[Int]("int_of_num(l)"))))
							b.Show(
								"the sequences differ at that coordinate",
								By(Normalized, distinct))
						})),
					Case(
						"two nonzero sequences cannot have zero product",
						Derive(func(b *Argument) {
							b.Do(ringDef.Rw())
							x := b.FixAs[Fun[Nat, Int]]("x")
							y := b.FixAs[Fun[Nat, Int]]("y")
							productZero := b.Assume()
							xNonzero := b.Unless(
								b.Term("x = adic_integer_ring(l).zero"),
								"the first factor is zero",
								Given(func(c *Argument, zero Fact) {
									c.Show(
										"the first alternative holds",
										By(Normalized, zero))
								}))
							yNonzero := b.Unless(
								b.Term("y = adic_integer_ring(l).zero"),
								"the second factor is zero",
								Given(func(c *Argument, zero Fact) {
									c.Show(
										"the second alternative holds",
										By(Normalized, zero))
								}))
							r, atR := b.ObtainAs[Nat](
								"some coordinate detects the first factor",
								"∃r:num. x(r) ≠ 0",
								By(xNonzero, At(nonzeroAtSomeCoordinate, l, x)))
							s, atS := b.ObtainAs[Nat](
								"some coordinate detects the second factor",
								"∃s:num. y(s) ≠ 0",
								By(yNonzero, At(nonzeroAtSomeCoordinate, l, y)))
							detected := b.Have(
								"the product is nonzero at the sum of those levels",
								"adic_integer_ring(l).mul(x,y,r+s) ≠ 0",
								By(prime, atR, atS, productZero, At(adicProductNonzero, l, r, s, x, y)))
							b.Show(
								"the zero sequence has zero at that level",
								By(detected, productZero, At(AdicIntegerCoordinates, l, b.TermAs[Nat]("r+s"), x, y)))
						}))))
		})
		return ctx.Theorem(headline, func(a *Argument, l *Expr[Nat], prime Fact) {
			bounds := a.Have(
				"a prime base is at least two",
				"2 ≤ l ∧ 0 < l",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(l)))
			ring := a.Have(
				"the compatible sequences form a commutative ring of characteristic zero",
				"comm_ring_on(adic_integer_ring(l)) ∧ characteristic_zero(adic_integer_ring(l))",
				By(bounds, At(AdicIntegerCommRing, l), At(AdicIntegerCharacteristicZero, l)))
			R := a.TermAs[comm_ring.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
			a.Show(
				"the integer embedding and domain laws follow",
				SplitConjAll(
					Case(
						"the adic ring has no zero divisors",
						By(prime, At(domain, l))),
					Case(
						"its characteristic is zero",
						By(ring)),
					Case(
						"the integer map is a ring homomorphism",
						By(ring, characteristic_zero.IntegerMapHomomorphism.At(R))),
					Case(
						"characteristic zero makes the integer map injective",
						By(ring, characteristic_zero.IntegerMapInjective.At(R))),
					Case(
						"each coordinate is the corresponding residue",
						By(Normalized, bounds, At(AdicIntegerMapResidues, l)))))
		})
	}),
	Reading: "Primality is used for the absence of zero divisors and for one ≠ " +
		"zero; the ring laws and the residue formula hold for every ℓ ≥ 1. At ℓ = 6 the " +
		"ring is the product of the 2-adic and the 3-adic integers and has zero divisors.",
})}
