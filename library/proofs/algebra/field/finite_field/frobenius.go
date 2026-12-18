// frobenius.go — the Frobenius power of prime characteristic p: the p-th
// power preserves addition (comm_ring.FrobeniusAdditive), so its iterates
// are ring endomorphisms; it fixes the image of every integer, so it
// commutes with a polynomial of integer coefficients; and on a finite
// field it is one-to-one and onto.

package finite_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusRingHomomorphism — the p^n power map is a ring endomorphism:
// iterate p-power additivity and use the commutative monoid power laws.
var FrobeniusRingHomomorphism = frobeniusRingHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusRingHomomorphism",
	Key:  "prop_8dcb6218a312444c",
	Reading: "Equality and the ring map laws are on the carrier. At n=0 the " +
		"map is the identity there; no surjectivity is asserted for positive n.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀p n:num.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, p)",
		},
		Conclusion: "ring_homomorphism(R, R, frobenius_power(R, p ^ n))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λx:A. monoid_pow(R.mul, R.one, x, p ^ n)"},
			{Name: "map", Text: "frobenius_power(R, p ^ n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		additivePowers := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀p:num. ∀a b:A. ∀n:num.",
			Hypotheses: []string{
				"ring_prime_characteristic(R, p)",
				"a ∈ R.carrier",
				"b ∈ R.carrier",
			},
			Conclusion: "«power»(a + b) = «power»(a) + «power»(b)",
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			p *Expr[Nat],
			characteristic Fact,
			a, b *Member[A, on.R],
		) {
			multiplicative := comm_ring.MulMonoidOn.Read(R)
			arg.Induct("n")
			arg.Base(
				"At exponent p^0 the map is the identity on the carrier",
				func(c *Argument) {
					c.Show(
						"The first power leaves each carrier element unchanged",
						Simp(
							Fwd(nat_arith.NatPow),
							Fwd(comm_monoid.PowOneOn.Read(multiplicative)),
							Fwd(comm_ring.AddIn.Read(R))),
						Basic())
				})
			arg.Step(
				"One more p-th power preserves the preceding additive law",
				func(c *Argument, ih Fact) {
					exponent := c.Have(
						"The next exponent applies the p-th power once more",
						"p ^ suc(n) = p ^ n * p",
						ByArith(nat_arith.NatPow))
					powerA := comm_monoid.PowIn.Read(multiplicative).At(a, c.TermAs[Nat]("p ^ n"))
					powerB := comm_monoid.PowIn.Read(multiplicative).At(b, c.TermAs[Nat]("p ^ n"))
					powersIn := c.Have(
						"The preceding powers lie in the ring carrier",
						"«power»(a) ∈ R.carrier ∧ «power»(b) ∈ R.carrier",
						By(comm_monoid.PowIn.Read(multiplicative), a, b))
					c.Show(
						"Apply p-power additivity to the preceding carrier powers",
						Simp(
							Fwd(exponent),
							Rev(comm_monoid.PowPowOn.Read(multiplicative)),
							Fwd(comm_ring.AddIn.Read(R)),
							Fwd(ih)),
						By(R, powersIn, characteristic, comm_ring.FrobeniusAdditive.Read(R).At(p, powerA, powerB)))
				})
		})
		return ctx.Theorem(headline,
			func(arg *Argument, R comm_ring.CommRingFact[on.R], p, n *Expr[Nat], characteristic Fact) {
				multiplicative := comm_ring.MulMonoidOn.Read(R)
				carries := arg.Have(
					"The iterated power map preserves the carrier",
					"∀x:A. x ∈ R.carrier ⇒ «map»(x) ∈ R.carrier",
					Simp(Fwd(FrobeniusPowerDef)),
					By(comm_monoid.PowIn.Read(multiplicative)))
				additive := arg.Have(
					"The iterated power map preserves addition on the carrier",
					"∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ «map»(x + y) = «map»(x) + «map»(y)",
					Simp(Fwd(FrobeniusPowerDef)),
					By(R, characteristic, additivePowers))
				products := arg.Have(
					"The iterated power map preserves multiplication on the carrier",
					"∀x y:A. x ∈ R.carrier ∧ y ∈ R.carrier ⇒ «map»(x * y) = «map»(x) * «map»(y)",
					Simp(Fwd(FrobeniusPowerDef)),
					By(comm_monoid.MulPowOn.Read(multiplicative)))
				one := arg.Have(
					"The iterated power map preserves one",
					"«map»(R.one) = R.one",
					Simp(Fwd(FrobeniusPowerDef)),
					By(comm_monoid.IdentityPowOn.Read(multiplicative)))
				ring := arg.TermAs[RingOps[A]]("R")
				arg.Show(
					"These are exactly the carrier ring-homomorphism laws",
					By(
						R,
						additive,
						products,
						carries,
						one,
						ring_homomorphism.RingHomomorphism.At(ring, ring, arg.TermAs[Fun[A, A]]("«map»"))))
			})
	}),
})}

// FrobeniusFixesIntegers — in characteristic q the q-th power map fixes the
// image of every integer. The map x ↦ x^q is a ring homomorphism, so it fixes
// the numeral n·1; an integer is n or −n, its image n·1 or −(n·1), and the
// homomorphism keeps negatives.
var FrobeniusFixesIntegers = frobeniusFixesIntegersThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusFixesIntegers",
	Key:  "prop_ea9c0e9a91ab499d",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀q:num. ∀z:int.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, q)",
		},
		Conclusion: "monoid_pow(R.mul, R.one, integer_map(R, z), q) = integer_map(R, z)",
	},
		func(
			arg *Argument,
			ring comm_ring.CommRingFact[on.R],
			q *Expr[Nat],
			z *Expr[Int],
			characteristic Fact,
		) {
			frobenius := arg.Have(
				"in characteristic q the q-th power map is a ring homomorphism",
				"ring_homomorphism(R, R, frobenius_power(R, q ^ 1))",
				By(FrobeniusRingHomomorphism.Read(ring), characteristic))
			n, signs := arg.ObtainAs[Nat](
				"z is a natural number n or its negative",
				"∃n:num. z = n ∨ z = -n",
				By(int_construction.Image.At(z)))
			one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
			numeral := comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(ring)).At(one, n)
			fixed := arg.Have(
				"so it fixes the numeral n·1",
				"monoid_pow(R.mul, R.one, monoid_pow(R.add, R.zero, R.one, n), q) = "+
					"monoid_pow(R.add, R.zero, R.one, n)",
				By(ring_homomorphism.RingMapNumeral.Read(frobenius), FrobeniusPowerDef, nat_arith.PowOne))
			arg.Show(
				"the image of z is n·1 or its negative",
				signs.SplitDisj(
					LeftHolds(
						"z = n: its image is the numeral n·1",
						Given(func(b *Argument, natural Fact) {
							b.Show(
								"which the q-th power fixes",
								By(natural, fixed, characteristic_zero.IntegerMapOfNum.Read(ring).At(n)))
						})),
					RightHolds(
						"z = −n: its image is −(n·1)",
						Given(func(b *Argument, negative Fact) {
							b.Show(
								"the homomorphism keeps the negative of the numeral it fixes",
								By(
									negative,
									fixed,
									numeral,
									characteristic_zero.IntegerMapNegOfNum.Read(ring).At(n),
									ring_homomorphism.MapNeg.Read(frobenius).AsFact().At(numeral),
									FrobeniusPowerDef,
									nat_arith.PowOne))
						}))))
		}),
})}

// IntegerPolynomialFrobenius — in prime characteristic p, raising to the p-th
// power commutes with a polynomial whose coefficients are integers: the p-th
// power map is a ring endomorphism, evaluation commutes with it, and it fixes
// each coefficient, the image of an integer.
var IntegerPolynomialFrobenius = integerPolynomialFrobeniusThm{family.Add(registry.ProofEntry{
	Name: "IntegerPolynomialFrobenius",
	Key:  "prop_5e69b226e218d2b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀p:num. ∀h:(num → A). ∀b:A.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, p)",
			"polynomial_over(integer_image(R), h)",
			"b ∈ R.carrier",
		},
		Conclusion: "polynomial_eval(h, monoid_pow(R.mul, R.one, b, p)) = " +
			"monoid_pow(R.mul, R.one, polynomial_eval(h, b), p)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		p *Expr[Nat],
		characteristic Fact,
		h *Arrow[Nat, A],
		integral Fact,
		b *Member[A, on.R],
	) {
		ring := a.TermAs[RingOps[A]]("R")
		frobenius := a.Have(
			"in characteristic p the p-th power map is a ring endomorphism of R",
			"ring_homomorphism(R, R, frobenius_power(R, p))",
			By(
				Normalized,
				characteristic,
				FrobeniusRingHomomorphism.Read(R).At(p, a.Ctx().Nat(1)),
				nat_arith.PowOne.At(p)))
		overR := a.Have(
			"the image of the integers lies in the carrier, so h is a polynomial over R",
			"polynomial_over(R.carrier, h)",
			By(
				integral,
				polynomial.PolynomialOverMono.At(
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[A]]("integer_image(R)"),
					a.TermAs[Set[A]]("R.carrier"),
					h),
				characteristic_zero.IntegerImageDef,
				characteristic_zero.IntegerMapHom.Read(R)))
		fixed := a.Have(
			"the p-th power fixes each coefficient of h",
			"∀i:num. monoid_pow(R.mul, R.one, h(i), p) = h(i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]()
				c.Show(
					"h(i) is the image of its integer value, and the p-th power fixes the image of an integer",
					By(
						Normalized,
						characteristic,
						polynomial.CoefficientIn.Read(integral).At(i),
						characteristic_zero.IntegerValueRightInverse.At(ring, h.Apply(i)),
						FrobeniusFixesIntegers.Read(R).At(p, c.TermAs[Int]("integer_value(R, h(i))"))))
			}))
		a.Show(
			"raise the coefficients of h to the p-th power, then take the p-th power out of the evaluation",
			CalcEq(
				Leg(
					a.Term(
						"polynomial_eval(λi:num. monoid_pow(R.mul, R.one, h(i), p), monoid_pow(R.mul, R.one, b, p))"),
					"which leaves each coefficient of h as it is",
					By(fixed)),
				FinalLeg(
					"evaluation commutes with the ring endomorphism x ↦ xᵖ",
					Simp(Rev(FrobeniusPowerDef)),
					By(
						b,
						overR,
						frobenius,
						polynomial_evaluation.EvalAlongHomomorphism.At(
							ring,
							ring,
							a.TermAs[Fun[A, A]]("frobenius_power(R, p)"),
							h,
							b)))))
	}),
})}

// FiniteFieldPerfect — every power of the characteristic is bijective on a
// finite field: it is a field endomorphism, hence injective, and a finite
// self-injection is onto.
var FiniteFieldPerfect = finiteFieldPerfectThm{family.Add(registry.ProofEntry{
	Name: "FiniteFieldPerfect",
	Key:  "prop_8a090b69fd3b9fb",
	Build: family.Theorem(Statement{
		Binders: "∀k:field_on(A). ∀p n:num.",
		Hypotheses: []string{
			"finite(k.carrier)",
			"ring_prime_characteristic(field_ring(k), p)",
		},
		Conclusion: "injective_on(k.carrier, frobenius_power(field_ring(k), p ^ n)) ∧ " +
			"image(frobenius_power(field_ring(k), p ^ n), k.carrier) = k.carrier",
	}, func(a *Argument, k Fact, p, n *Expr[Nat], finite, characteristic Fact) {
		ring := field.RingOn.Read(k)
		ringValue := a.TermAs[RingOps[A]]("field_ring(k)")
		fieldValue := a.TermAs[FieldOps[A]]("k")
		power := a.TermAs[Fun[A, A]]("frobenius_power(field_ring(k), p ^ n)")
		hom := a.Have(
			"The p^n-th power is a field endomorphism",
			"ring_homomorphism(field_ring(k), field_ring(k), frobenius_power(field_ring(k), p ^ n))",
			By(ring, characteristic, FrobeniusRingHomomorphism.At(ringValue, p, n)))
		injective := a.Have(
			"A field endomorphism is injective on its carrier",
			"injective_on(k.carrier, frobenius_power(field_ring(k), p ^ n))",
			By(k, hom, ring_homomorphism.FieldHomomorphismInjective.At(fieldValue, fieldValue, power)))
		a.Show(
			"An injection of the finite carrier into itself is onto",
			BySets(
				ring_homomorphism.MapIn.Read(hom),
				injective,
				finite,
				cardinality.SurjectiveIffInjective.At(a.TermAs[Set[A]]("k.carrier"), power)))
	}),
})}

// PolynomialRingCharacteristic — the polynomials over a ring of prime
// characteristic p have characteristic p: the constants carry the numerals
// of the ring to those of the polynomials, and they keep zero.
var PolynomialRingCharacteristic = polynomialRingCharacteristicThm{family.Add(registry.ProofEntry{
	Name: "PolynomialRingCharacteristic",
	Key:  "prop_28b650414009ca0e",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀p:num.",
		Hypotheses: []string{
			"ring_prime_characteristic(R, p)",
		},
		Conclusion: "ring_prime_characteristic(polynomial_ring(R), p)",
	},
		func(a *Argument, coefficientRing comm_ring.CommRingFact[on.R], p *Expr[Nat], characteristic Fact) {
			constants := polynomial.ConstantPolynomialHomomorphism.Read(coefficientRing)
			additive := comm_ring.AddMonoidOn.Read(coefficientRing)
			one := a.TermAs[A]("R.one")
			oneMember := a.MemberOf[on.R](one, comm_ring.OneIn.Read(coefficientRing))
			prime := a.Unfolded(characteristic, ring.PrimeCharacteristicDef)
			numerals := a.Have(
				"the constants carry each numeral of R to that numeral of the polynomials",
				"∀n:num. "+
					"    monoid_pow(R.add, R.zero, R.one, n) • basis_vector(0) = "+
					"    monoid_pow(vec_add, vec_zero, basis_vector(0), n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Induct(n)
					b.Base(
						"the zeroth numerals are the zeros, which the constants keep",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						By(ring_homomorphism.MapZero.Read(constants)))
					b.Step(
						"one more summand is one in both rings, and the constants keep sums",
						func(c *Argument, ih Fact) {
							c.Show(
								"the constants keep one and sums",
								Simp(Fwd(comm_monoid.MonoidPowDef)),
								By(
									ih,
									oneMember,
									ring_homomorphism.MapOne.Read(constants),
									comm_monoid.PowIn.Read(additive).AsFact().At(oneMember, n),
									ring_homomorphism.MapAdd.Read(constants).AsFact().At(
										one, c.TermAs[A]("monoid_pow(R.add, R.zero, R.one, n)"))))
						})
				}))
			vanishes := a.Have(
				"the numeral p of the polynomials is the constant of the numeral p of R, which is zero",
				"monoid_pow(vec_add, vec_zero, basis_vector(0), p) = vec_zero",
				By(numerals.At(p), prime, ring_homomorphism.MapZero.Read(constants)))
			a.Show(
				"p is prime and the numeral p of the polynomials is zero",
				By(
					prime,
					vanishes,
					ring.PrimeCharacteristicDef.At(
						a.TermAs[module_record.RingOps[Fun[Nat, A]]]("polynomial_ring(R)"), p)))
		}),
})}

// PowersInsideSubfield — a subfield holds the p-th powers of its points, a power
// of a point being a product of points.
var PowersInsideSubfield = powersInsideSubfieldThm{family.Add(registry.ProofEntry{
	Name: "PowersInsideSubfield",
	Key:  "prop_3c9df36cc5197e95",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀p:num. ∀S:set(A).",
		Hypotheses: []string{"subfield(M, S)"},
		Conclusion: "image(frobenius_power(field_ring(M), p), S) ⊆ S",
	}, func(a *Argument, M field.FieldFact[on.M], p *Expr[Nat], S *Expr[Set[A]], subfieldS Fact) {
		restricted := a.Have(
			"S is a field under the operations of M",
			"field_on(restrict_field(M, S))",
			By(subfieldS, field.SubfieldFieldOn.Read(M).At(S)))
		a.Show(
			"a power of a point of S is a product of points of S",
			BySets(
				comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(restricted))),
				FrobeniusPowerDef))
	}),
})}

// SumPrimePowerInIdeal — modulo an ideal I that contains the prime p, the p-th
// power of a finite sum lies in I as soon as the p-th power of each term does.
// The quotient ring R/I has characteristic p, so its p-th power map is a ring
// homomorphism; composed with the projection it carries the sum to the sum of
// the terms' images, each zero.
var SumPrimePowerInIdeal = sumPrimePowerInIdealThm{family.Add(registry.ProofEntry{
	Name: "SumPrimePowerInIdeal",
	Key:  "prop_8c5230ec05f66589",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(A). ∀p:num. ∀S:set(B). ∀f:(B → A).",
		Hypotheses: []string{
			"ring_ideal(R, I)",
			"nat_prime(p)",
			"monoid_pow(R.add, R.zero, R.one, p) ∈ I",
			"finite(S)",
			"∀i:B. i ∈ S ⇒ f(i) ∈ R.carrier ∧ monoid_pow(R.mul, R.one, f(i), p) ∈ I",
		},
		Conclusion: "monoid_pow(R.mul, R.one, module_sum(R.add, R.zero, S, f), p) ∈ I",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		I *Expr[Set[A]],
		p *Expr[Nat],
		S *Expr[Set[B]],
		f *Arrow[B, A],
		ideal, prime, numeral, finite, terms Fact,
	) {
		quotient := a.Have(
			"the quotient R/I is a commutative ring",
			"comm_ring_on(ideal_quotient_ring(R, I))",
			By(ideal, quotient_ring.QuotientRingOn.Read(R)))
		projection := a.Have(
			"and the projection onto it is a ring homomorphism",
			"ring_homomorphism(R, ideal_quotient_ring(R, I), ideal_quotient_projection(R, I))",
			By(ideal, quotient_ring.ProjectionHomomorphism.Read(R)))

		numeralClass := a.Have(
			"p·1 lies in I, so its class is zero",
			"ideal_quotient_projection(R, I, monoid_pow(R.add, R.zero, R.one, p)) = I",
			Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
			By(
				ideal,
				numeral,
				quotient_ring.CosetEqIdealIff.Read(R),
				comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(R)),
				comm_ring.OneIn.Read(R)))
		characteristic := a.Have(
			"so R/I has characteristic p",
			"ring_prime_characteristic(ideal_quotient_ring(R, I), p)",
			Unfold(ring.PrimeCharacteristicDef),
			By(
				prime,
				numeralClass,
				ring_homomorphism.RingMapNumeral.Read(projection).At(p),
				quotient_ring.IdealQuotientRingDef))
		frobenius := a.Have(
			"in characteristic p the p-th power map of R/I is a ring homomorphism",
			"ring_homomorphism(ideal_quotient_ring(R, I), "+
				"    ideal_quotient_ring(R, I), "+
				"    λz:set(A). monoid_pow(ideal_quotient_ring(R, I).mul, ideal_quotient_ring(R, I).one, z, p))",
			By(
				characteristic,
				FrobeniusRingHomomorphism.Read(quotient).At(p, a.TermAs[Nat]("1")),
				FrobeniusPowerDef,
				nat_arith.PowOne))
		powerOfClass := a.Have(
			"so is the p-th power of the class of an element",
			"ring_homomorphism(R, "+
				"    ideal_quotient_ring(R, I), "+
				"    λx:A. "+
				"        monoid_pow(ideal_quotient_ring(R, I).mul, "+
				"            ideal_quotient_ring(R, I).one, "+
				"            ideal_quotient_projection(R, I, x), "+
				"            p))",
			By(projection, frobenius, ring_homomorphism.RingHomCompose))

		termsVanish := a.Have(
			"it sends each term to zero, the term's p-th power lying in I",
			Statement{
				Binders:    "∀i:B.",
				Hypotheses: []string{"i ∈ S"},
				Conclusion: "monoid_pow(ideal_quotient_ring(R, I).mul, " +
					"    ideal_quotient_ring(R, I).one, " +
					"    ideal_quotient_projection(R, I, f(i)), " +
					"    p) = " +
					"ideal_quotient_ring(R, I).zero",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				inS := b.Assume()
				members := b.Have(
					"f(i) lies in R and its p-th power in I, so in R too",
					"f(i) ∈ R.carrier ∧ "+
						"monoid_pow(R.mul, R.one, f(i), p) ∈ I ∧ "+
						"monoid_pow(R.mul, R.one, f(i), p) ∈ R.carrier",
					By(terms.At(i), inS, comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(R))))
				powerClass := b.Have(
					"the class of f(i)ᵖ is zero",
					"ideal_quotient_projection(R, I, monoid_pow(R.mul, R.one, f(i), p)) = "+
						"ideal_quotient_ring(R, I).zero",
					Simp(Fwd(quotient_ring.IdealQuotientProjectionDef), Fwd(quotient_ring.IdealQuotientRingDef)),
					By(ideal, members, quotient_ring.CosetEqIdealIff.Read(R)))
				b.Show(
					"and it is the p-th power of the class of f(i)",
					By(
						powerClass,
						members,
						At(ring_homomorphism.RingMapPower.Read(projection), p, b.TermAs[A]("f(i)"))))
			}))
		sumVanishes := a.Have(
			"so it sends the sum to zero",
			"monoid_pow(ideal_quotient_ring(R, I).mul, "+
				"    ideal_quotient_ring(R, I).one, "+
				"    ideal_quotient_projection(R, I, module_sum(R.add, R.zero, S, f)), "+
				"    p) = "+
				"ideal_quotient_ring(R, I).zero",
			By(
				finite,
				terms,
				termsVanish,
				ring_homomorphism.MapSum.Read(powerOfClass).At(S, f),
				finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(quotient))))

		sumMembers := a.Have(
			"the sum and its p-th power lie in R",
			"module_sum(R.add, R.zero, S, f) ∈ R.carrier ∧ "+
				"monoid_pow(R.mul, R.one, module_sum(R.add, R.zero, S, f), p) ∈ R.carrier",
			By(
				finite,
				terms,
				finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
				comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(R))))
		sumPowerClass := a.Simplified(
			a.Have(
				"the class of the p-th power of the sum is the p-th power of its class, zero",
				"ideal_quotient_projection(R, I, monoid_pow(R.mul, R.one, module_sum(R.add, R.zero, S, f), p)) = "+
					"ideal_quotient_ring(R, I).zero",
				By(
					Normalized,
					sumVanishes,
					sumMembers,
					At(
						ring_homomorphism.RingMapPower.Read(projection),
						p,
						a.TermAs[A]("module_sum(R.add, R.zero, S, f)")))),
			Fwd(quotient_ring.IdealQuotientProjectionDef),
			Fwd(quotient_ring.IdealQuotientRingDef))
		a.Show(
			"a class is zero exactly when the element lies in I",
			By(sumPowerClass, ideal, sumMembers, quotient_ring.CosetEqIdealIff.Read(R)))
	}),
})}
