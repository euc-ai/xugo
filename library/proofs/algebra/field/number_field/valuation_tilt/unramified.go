package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UnramifiedResidueLift — at a prime W above a prime p unramified in a number
// field E Galois over the rationals, every ring automorphism u of the residue
// ring at W is induced by exactly one element g of the Galois group, and g
// fixes W. Over the rational subfield F of E and the prime P₀ of F below W, a
// ring automorphism fixes the class of every integer, and the integers of F
// are the rational integers; so the lift of residue automorphisms over F
// gives g in the decomposition group of W. A second element h inducing u
// agrees with g modulo W on the integers, and at the unramified W that makes
// h = g.
var UnramifiedResidueLift = unramifiedResidueLiftThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedResidueLift",
	Key:  "prop_d2f77ace56c4426f",
	Reading: "At a prime W above an unramified p in a number field Galois over " +
		"the rationals, every automorphism of the residue ring at W is induced by " +
		"exactly one element of the Galois group, and that element fixes W.",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀p:num. ∀W:set(complex). ∀u:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"W ∈ nf_above(E, p)",
			"ring_isomorphism(ideal_quotient_ring(nf_integers(E), W), " +
				"    ideal_quotient_ring(nf_integers(E), W), " +
				"    u)",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_group(E).carrier ∧ " +
			"    image(permutation_map(g), W) = W ∧ " +
			"    «induces»(g) ∧ " +
			"    (∀h:permutation(complex). h ∈ nf_group(E).carrier ∧ «induces»(h) ⇒ h = g)",
		Abbrev: Abbrev{
			{Name: "induces", Text: "λσ:permutation(complex). ∀y:complex. " +
				"    y ∈ nf_integers(E).carrier ⇒ " +
				"    u(ideal_quotient_projection(nf_integers(E), W, y)) = " +
				"    ideal_quotient_projection(nf_integers(E), W, permutation_map(σ, y))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		W *Expr[Set[Complex]],
		u *Arrow[Set[Complex], Set[Complex]],
		galois, unramified, above, automorphism Fact,
	) {
		overQ := a.Conjuncts(
			a.Unfolded(galois, number_field_places.NfGaloisDef),
			"E is a number field inside ℂ",
			"Galois over the rationals")
		characteristic := a.Have(
			"E is a field of characteristic zero",
			"field_on(E) ∧ characteristic_zero(field_ring(E))",
			By(
				overQ[0],
				number_field_places.NfHostDef.At(E),
				number_field.NumberFieldFiniteOverRationals.At(E)))
		unramifiedP := a.Conjuncts(
			a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
			"p is prime",
			"every prime of E above p has ramification index one")
		F, P0, rational := a.Unpack2As[FieldOps[Complex], Set[Complex]](
			GroupPremises(overQ[0], unramifiedP[0], relative_primes.RationalPrimeFibre.At(E, p)),
			"F",
			"P₀")
		base := a.Conjuncts(
			rational,
			"E extends F",
			"F is the field of rationals",
			"P₀ is a prime of F",
			"with ramification index one",
			"of norm p",
			"the primes of E above P₀ are those above p")
		chosen := a.Have(
			"W lies above P₀",
			"W ∈ nf_fibre(F, E, P₀)",
			By(Normalized, above, base[5]))
		galoisF := a.Have(
			"E is Galois over F",
			"galois_over(E, F.carrier, E.carrier)",
			By(Normalized, overQ[1], base[1]))
		unramifiedW := a.Have(
			"W has relative ramification index one over P₀",
			"nf_rel_e(F, E, P₀, W) = 1",
			ByArith(above, unramifiedP[1].At(W), base[3], number_field_places.NfRelEDef.At(F, E, P0, W)))
		ring := a.Have(
			"the integers of E form a commutative ring",
			"comm_ring_on(nf_integers(E))",
			By(overQ[0], number_field_places.IntegersCommRing.At(E)))
		ideal := a.Have(
			"in which W is an ideal",
			"ring_ideal(nf_integers(E), W)",
			By(
				base[0],
				base[2],
				chosen,
				relative_primes.PrimeAboveContraction.At(F, E, P0, W),
				relative_primes.ExtensionSubfield.At(F, E),
				number_field_places.NonzeroPrimeIdeal.At(E, W)))
		reduction := a.Have(
			"reduction modulo W is a ring homomorphism",
			"ring_homomorphism(nf_integers(E), "+
				"    ideal_quotient_ring(nf_integers(E), W), "+
				"    ideal_quotient_projection(nf_integers(E), W))",
			By(ideal, quotient_ring.ProjectionHomomorphism.Read(ring).At(W)))
		endomorphism := a.Conjuncts(
			a.Unfolded(automorphism, ring_homomorphism.RingIsomorphismDef),
			"u is a ring endomorphism of the residue ring",
			"one to one",
			"onto")[0]
		integerClasses := a.Have(
			"u fixes the class of every integer, as every ring map does",
			"∀z:int. "+
				"    u(ideal_quotient_projection(nf_integers(E), W, integer_map(nf_integers(E), z))) = "+
				"    ideal_quotient_projection(nf_integers(E), W, integer_map(nf_integers(E), z))",
			By(
				characteristic_zero.IntegerMapNatural.Read(reduction),
				characteristic_zero.IntegerMapNatural.Read(endomorphism)))
		fixesBase := a.Have(
			"so u fixes the class of every integer of F, these being the rational integers",
			Statement{
				Binders:    "∀x:complex.",
				Hypotheses: []string{"x ∈ nf_integers(F).carrier"},
				Conclusion: "u(ideal_quotient_projection(nf_integers(E), W, x)) = " +
					"ideal_quotient_projection(nf_integers(E), W, x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				xIn := b.Assume()
				_, isInteger := b.ObtainAs[Int](
					"x, an integer of E that is rational, is a rational integer",
					"∃z:int. x = integer_map(nf_integers(E), z)",
					BySets(
						xIn,
						base[0],
						base[1],
						characteristic,
						integral_closure.RationalAlgebraicIntegers.At(E),
						number_field_places.IntegerRingProjections.At(E),
						relative_primes.ExtensionSubfield.At(F, E),
						number_field_places.HostRingOperations.At(F),
						number_field_places.IntegersSubring.At(E),
						characteristic_zero.IntegerImageDef,
						characteristic_zero.IntegerMapRestriction))
				b.Show(
					"whose class u fixes",
					By(isInteger, integerClasses))
			}))
		g, lifted := a.ObtainAs[symmetric_group.Permutation[Complex]](
			"u lifts to the decomposition group of W over F",
			"∃g:permutation(complex). g ∈ nf_stabilizer(F, E, W) ∧ «induces»(g)",
			By(
				base[0],
				base[2],
				chosen,
				galoisF,
				automorphism,
				fixesBase,
				galois_primes.GaloisPrimeAction.At(F, E, P0, W)))
		lift := a.Conjuncts(
			lifted,
			"g lies in the decomposition group of W",
			"g induces u")
		stabilizer := a.Conjuncts(
			a.Unfolded(lift[0], number_field_places.NfStabilizerDef),
			"g lies in the Galois group of E over F",
			"g fixes W")
		unique := a.Have(
			"an element of the Galois group inducing u is g",
			"∀h:permutation(complex). h ∈ nf_group(E).carrier ∧ «induces»(h) ⇒ h = g",
			Derive(func(b *Argument) {
				h := b.FixAs[symmetric_group.Permutation[Complex]]("h")
				hFacts := b.Conjuncts(
					b.Assume(),
					"h lies in the Galois group of E",
					"h induces u")
				hIn := b.Have(
					"that is, of E over F",
					"h ∈ nf_relative_group(F, E).carrier",
					By(Normalized, hFacts[0], base[1]))
				agree := b.Have(
					"h and g induce the same map from the integers of E to the residues at W",
					Statement{
						Binders:    "∀y:complex.",
						Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
						Conclusion: "ideal_quotient_projection(nf_integers(E), W, permutation_map(h, y)) = " +
							"ideal_quotient_projection(nf_integers(E), W, permutation_map(g, y))",
					},
					By(Normalized, hFacts[1], lift[1]))
				b.Show(
					"at the unramified prime W, reduction is one to one on the Galois group",
					By(
						base[0],
						base[2],
						chosen,
						galoisF,
						unramifiedW,
						hIn,
						stabilizer[0],
						agree,
						galois_primes.UnramifiedReductionInjective.At(F, E, P0, W, h, g)))
			}))
		a.Take(g)
		a.Show(
			"g lies in the Galois group, fixes W, induces u, and is the only element that does",
			By(Normalized, stabilizer[0], base[1], stabilizer[1], lift[1], unique))
	}),
})}

// UnramifiedPowerQuotient — at a prime p unramified in a number field E the
// multiples of p^L are the integers lying in the L-th power of every prime
// above p, residues modulo those powers can be prescribed independently, and
// an integer lies in the L-th power of a prime W above p exactly when a
// multiple of it by an integer outside W is a multiple of p^L. The order of p
// is one at every prime above p and zero elsewhere, so p^L has order L above
// p and zero elsewhere, and an integer of order at least L above p is p^L
// times an integer. The powers of the primes above p are pairwise comaximal,
// so the Chinese remainder theorem gives the residues. A solution t of t ≡ 1
// modulo W^L and t ≡ 0 modulo the other powers lies outside W, and t·x lies in
// every power when x lies in W^L; conversely an integer s outside W is a unit
// modulo W^L.
var UnramifiedPowerQuotient = unramifiedPowerQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnramifiedPowerQuotient",
	Key:  "prop_ed3442a98c86cf05",
	Reading: "At a prime p unramified in a number field the multiples of p^L are the " +
		"integers lying in the L-th power of every prime above p, residues modulo those " +
		"powers can be prescribed independently, and an integer lies in the L-th power " +
		"of a prime above p exactly when a multiple of it by an integer outside the " +
		"prime is divisible by p^L. Prescribing the residues needs only that p is prime.",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀p L:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_unramified(E, p)",
		},
		Conclusion: "{complex_of_real(&p ^ L) * y | y:complex | y ∈ nf_integers(E).carrier} = " +
			"⋂{ideal_pow(nf_integers(E), W, L) | W:set(complex) | W ∈ nf_above(E, p)} ∧ " +
			"(∀c:(set(complex) → complex). " +
			"    (∀W:set(complex). W ∈ nf_above(E, p) ⇒ c(W) ∈ nf_integers(E).carrier) ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ nf_integers(E).carrier ∧ " +
			"        (∀W:set(complex). W ∈ nf_above(E, p) ⇒ x - c(W) ∈ ideal_pow(nf_integers(E), W, L))) ∧ " +
			"(∀W:set(complex). ∀x:complex. " +
			"    W ∈ nf_above(E, p) ∧ x ∈ nf_integers(E).carrier ⇒ " +
			"    (x ∈ ideal_pow(nf_integers(E), W, L) ⇔ " +
			"        ∃s y:complex. " +
			"            s ∈ nf_integers(E).carrier ∧ " +
			"            s ∉ W ∧ " +
			"            y ∈ nf_integers(E).carrier ∧ " +
			"            s * x = complex_of_real(&p ^ L) * y))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		primeInteger := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p:num.",
			Hypotheses: []string{
				"nf_host(E)",
				"nat_prime(p)",
			},
			Conclusion: "complex_of_real(&p) ∈ nf_integers(E).carrier ∧ " +
				"complex_of_real(&p) ∈ E.carrier ∧ " +
				"complex_of_real(&p) ≠ E.zero",
		}, func(a *Argument, E *Expr[FieldOps[Complex]], p *Expr[Nat], host, prime Fact) {
			integral := a.Have(
				"p is an integer of E, so an element of E",
				"complex_of_real(&p) ∈ nf_integers(E).carrier ∧ complex_of_real(&p) ∈ E.carrier",
				BySets(
					host,
					number_field_places.NaturalScalarInIntegers.At(E, p),
					number_field_places.HostRingOperations.At(E)))
			a.Show(
				"and p is not zero, a prime being at least 2",
				ByArith(
					host,
					prime,
					integral,
					number_field_places.HostOperations.At(E),
					nat_prime.PrimeAtLeastTwo.At(p)))
		})
		pOrders := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p:num. ∀Q:set(complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_unramified(E, p)",
			},
			Conclusion: "(Q ∈ nf_above(E, p) ⇒ nf_order(E, Q, complex_of_real(&p)) = &1) ∧ " +
				"(Q ∉ nf_above(E, p) ⇒ nf_order(E, Q, complex_of_real(&p)) = &0)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			Q *Expr[Set[Complex]],
			host, unramified Fact,
		) {
			split := a.Conjuncts(
				a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
				"p is prime",
				"every prime above p has ramification index one")
			prime := a.TermAs[Complex]("complex_of_real(&p)")
			integral := GroupPremises(host, split[0], At(primeInteger, E, p))
			_, exponents := a.ObtainAs[Fun[Set[Complex], Nat]](
				"the orders of p are the exponents of its factorization into primes",
				"∃v:(set(complex) → num). "+
					"    (∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(E, P)) ∧ "+
					"    (∀P:set(complex). nf_order(E, P, complex_of_real(&p)) = &v(P))",
				By(host, integral, number_field_places.IntegralPrincipalFactorization.At(E, prime)))
			a.Do(SplitConjAll(
				Case(
					"above p the order of p is the ramification index e(Q) = 1",
					Derive(func(b *Argument) {
						above := b.Assume()
						place := b.Conjuncts(
							b.Have(
								"Q is a prime of E lying over p",
								"nf_prime(E, Q) ∧ nf_below(E, Q) = p",
								BySets(
									split[0],
									host,
									above,
									number_field_places.NfAboveDef.At(E, p),
									number_field_places.ResidueDegree.At(E, Q))),
							"Q is a prime",
							"p lies under Q")
						b.Show(
							"the order of p at Q is the ramification index e(Q), which is one",
							By(
								Normalized,
								host,
								split[1],
								above,
								place[0],
								place[1],
								number_field_places.RationalPrimeOrder.At(E, Q)))
					})),
				Case(
					"off the primes above p the order of p is zero",
					Derive(func(b *Argument) {
						notAbove := b.Assume()
						b.Cases(b.TermAs[Bool]("nf_prime(E, Q)"))
						b.When(
							"a prime Q not above p does not contain the integer p",
							func(c *Argument, primeQ Fact) {
								c.Show(
									"an integer outside Q has order zero there",
									BySets(
										host,
										notAbove,
										primeQ,
										integral,
										number_field_places.NfAboveDef.At(E, p),
										number_field_places.IntegralOrder.At(E, Q, prime)))
							})
						b.Otherwise(
							"off the primes the exponent of p is zero",
							func(c *Argument, notPrime Fact) {
								c.Show(
									"v(Q) = 0 when Q is no prime",
									ByArith(notPrime, exponents))
							})
					}))))
		})
		multiples := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p L:num.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_unramified(E, p)",
			},
			Conclusion: "{complex_of_real(&p ^ L) * y | y:complex | y ∈ nf_integers(E).carrier} = " +
				"⋂{ideal_pow(nf_integers(E), W, L) | W:set(complex) | W ∈ nf_above(E, p)}",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p, L *Expr[Nat],
			host, unramified Fact,
		) {
			split := a.Conjuncts(
				a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
				"p is prime",
				"every prime above p has ramification index one")
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			ring := a.Have(
				"the integers of E form a commutative ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)))
			prime := a.TermAs[Complex]("complex_of_real(&p)")
			power := a.TermAs[Complex]("complex_of_real(&p ^ L)")
			integral := GroupPremises(host, split[0], At(primeInteger, E, p))
			powerOrder := a.Have(
				"at every Q the order of p^L is L times the order of p",
				"∀Q:set(complex). "+
					"    nf_order(E, Q, complex_of_real(&p ^ L)) = &L * nf_order(E, Q, complex_of_real(&p))",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					b.Show(
						"p^L is the L-th power of p in E",
						By(
							host,
							integral,
							complex_field.OfRealPow.At(b.TermAs[Real]("&p"), L),
							number_field_places.OrderPower.At(E, Q, prime, L)))
				}))
			powerIntegral := a.Have(
				"p^L is a nonzero integer of E",
				"complex_of_real(&p ^ L) ∈ nf_integers(E).carrier ∧ complex_of_real(&p ^ L) ≠ E.zero",
				ByArith(
					split[0],
					host,
					integral,
					complex_field.OfRealPow.At(a.TermAs[Real]("&p"), L),
					number_field_places.HostOperations.At(E),
					number_field_places.IntegerRingProjections.At(E),
					nat_prime.PrimeAtLeastTwo.At(p),
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring))))
			orderOne := a.Have(
				"every prime W above p is a prime at which p has order one",
				"∀W:set(complex). W ∈ nf_above(E, p) ⇒ nf_prime(E, W) ∧ nf_order(E, W, complex_of_real(&p)) = &1",
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					b.Show(
						"W is a prime, and the ramification index one at W is the order of p",
						BySets(host, unramified, above, number_field_places.NfAboveDef.At(E, p), At(pOrders, E, p, W)))
				}))
			a.Do(Simp(Fwd(set_basic.Extension)))
			x := a.FixAs[Complex]("x")
			a.Iff()
			a.Forward(
				"a multiple y·p^L of an integer y lies in every W^L above p, as p^L does",
				func(b *Argument, given Fact) {
					y, witness := b.UnpackAs[Complex](given, "y")
					parts := b.Conjuncts(
						witness,
						"y is an integer",
						"x is p^L·y")
					powerInPowers := b.Have(
						"p^L lies in W^L for every prime W above p, its order there being L·1",
						"∀W:set(complex). W ∈ nf_above(E, p) ⇒ complex_of_real(&p ^ L) ∈ ideal_pow(nf_integers(E), W, L)",
						Derive(func(c *Argument) {
							W := c.FixAs[Set[Complex]]("W")
							above := c.Assume()
							c.Show(
								"p^L is a nonzero integer of order L at W",
								ByArith(
									host,
									powerOrder,
									GroupPremises(above, orderOne.At(W)),
									powerIntegral,
									number_field_places.PrimePowerMembership.At(E, W, L, power)))
						}))
					inEach := b.Have(
						"x = y·p^L lies in each W^L, an ideal holding p^L",
						"∀W:set(complex). W ∈ nf_above(E, p) ⇒ x ∈ ideal_pow(nf_integers(E), W, L)",
						Derive(func(c *Argument) {
							W := c.FixAs[Set[Complex]]("W")
							above := c.Assume()
							c.Show(
								"the ideal W^L holds p^L and absorbs the integer y",
								By(
									host,
									above,
									powerInPowers,
									parts[0],
									c.Have(
										"W is a prime",
										"nf_prime(E, W)",
										BySets(above, number_field_places.NfAboveDef.At(E, p))),
									c.Have(
										"x is y·p^L",
										"x = y * complex_of_real(&p ^ L)",
										ByArith(parts[1])),
									number_field_places.IntegerRingProjections.At(E),
									number_field_places.HostOperations.At(E),
									number_field_places.PrimePowerExponents.At(E, W, L),
									ring_ideal.IdealMul.At(
										integers, c.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, L)"), y, power)))
						}))
					b.Show(
						"x lies in the intersection of the W^L",
						BySets(inEach))
				})
			a.Backward(
				"an x in every W^L above p is p^L times an integer, its orders dominating those of p^L",
				func(b *Argument, given Fact) {
					inEach := b.Have(
						"x lies in W^L for every W above p",
						"∀W:set(complex). W ∈ nf_above(E, p) ⇒ x ∈ ideal_pow(nf_integers(E), W, L)",
						BySets(given))
					V, aboveV := b.ObtainAs[Set[Complex]](
						"some prime V lies above p",
						"∃V:set(complex). V ∈ nf_above(E, p)",
						BySets(host, split[0], number_field_places.PrimesAboveNonempty.At(E, p)))
					integral := b.Have(
						"x lies in V^L, so is an integer",
						"x ∈ nf_integers(E).carrier",
						BySets(
							host,
							inEach,
							aboveV,
							number_field_places.NfAboveDef.At(E, p),
							number_field_places.PrimePowerExponents.At(E, V, L),
							ring_ideal.IdealSubset.At(integers, b.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), V, L)"))))
					b.Cases(b.TermAs[Bool]("x = E.zero"))
					b.When(
						"x = 0 is p^L·0",
						func(c *Argument, zero Fact) {
							c.Show(
								"x = p^L·0, zero being an integer",
								BySets(
									comm_ring.ZeroIn.Read(ring),
									c.Have(
										"x is p^L·0",
										"x = complex_of_real(&p ^ L) * E.zero",
										ByArith(host, zero, number_field_places.HostOperations.At(E)))))
						})
					b.Otherwise(
						"a nonzero x lies in the principal ideal of p^L, its orders dominating those of p^L",
						func(c *Argument, nonzero Fact) {
							nonnegative := c.Have(
								"x, a nonzero integer, has nonnegative order at every Q",
								"∀Q:set(complex). &0 ≤ nf_order(E, Q, x)",
								Derive(func(d *Argument) {
									_, exponents := d.ObtainAs[Fun[Set[Complex], Nat]](
										"the orders of x are the exponents of its factorization",
										"∃w:(set(complex) → num). ∀Q:set(complex). nf_order(E, Q, x) = &w(Q)",
										By(host, nonzero, integral, number_field_places.IntegralPrincipalFactorization.At(E, x)))
									Q := d.FixAs[Set[Complex]]("Q")
									d.Show(
										"an exponent is a natural number",
										ByArith(exponents.At(Q)))
								}))
							dominated := c.Have(
								"p^L has order at most that of x at every Q",
								"∀Q:set(complex). nf_order(E, Q, complex_of_real(&p ^ L)) ≤ nf_order(E, Q, x)",
								Derive(func(d *Argument) {
									Q := d.FixAs[Set[Complex]]("Q")
									d.Cases(d.TermAs[Bool]("Q ∈ nf_above(E, p)"))
									d.When(
										"above p, p^L has order L, at most that of x ∈ Q^L",
										func(e *Argument, above Fact) {
											e.Show(
												"L·1 ≤ the order of x at Q",
												ByArith(
													host,
													nonzero,
													powerOrder.At(Q),
													inEach.At(Q),
													integral,
													above,
													GroupPremises(above, orderOne.At(Q)),
													number_field_places.PrimePowerMembership.At(E, Q, L, x)))
										})
									d.Otherwise(
										"off the primes above p, p^L has order L·0 = 0",
										func(e *Argument, notAbove Fact) {
											e.Show(
												"zero is at most the order of x",
												ByArith(host, unramified, notAbove, powerOrder.At(Q), nonnegative.At(Q), At(pOrders, E, p, Q)))
										})
								}))
							principal := c.TermAs[Set[Complex]]("image(E.mul(complex_of_real(&p ^ L)), nf_integers(E).carrier)")
							inPrincipal := c.Have(
								"x lies in the principal ideal of p^L, the orders deciding membership",
								"x ∈ image(E.mul(complex_of_real(&p ^ L)), nf_integers(E).carrier)",
								By(
									host,
									nonzero,
									dominated,
									integral,
									c.Have(
										"the multiples of p^L by integers form a nonzero ideal",
										"ring_ideal(nf_integers(E), image(E.mul(complex_of_real(&p ^ L)), nf_integers(E).carrier)) ∧ "+
											"image(E.mul(complex_of_real(&p ^ L)), nf_integers(E).carrier) ≠ {E.zero}",
										BySets(host, powerIntegral, number_field_places.IntegralPrincipalIdeal.At(E, power))),
									number_field_places.IdealMembershipByOrders.At(E, x, principal),
									number_field_places.NfOrderDef))
							c.Show(
								"so x = p^L·y for an integer y",
								BySets(host, inPrincipal, number_field_places.HostOperations.At(E)))
						})
				})
		})
		residues := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p L:num. ∀c:(set(complex) → complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"nat_prime(p)",
				"∀W:set(complex). W ∈ nf_above(E, p) ⇒ c(W) ∈ nf_integers(E).carrier",
			},
			Conclusion: "∃x:complex. " +
				"    x ∈ nf_integers(E).carrier ∧ " +
				"    (∀W:set(complex). W ∈ nf_above(E, p) ⇒ x - c(W) ∈ ideal_pow(nf_integers(E), W, L))",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p, L *Expr[Nat],
			c *Arrow[Set[Complex], Complex],
			host, prime, integral Fact,
		) {
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			ideals := a.Have(
				"the L-th powers of the primes above p are ideals of the integers",
				"∀W:set(complex). W ∈ nf_above(E, p) ⇒ ring_ideal(nf_integers(E), ideal_pow(nf_integers(E), W, L))",
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					b.Show(
						"the power of a prime is an ideal",
						BySets(
							host,
							above,
							number_field_places.NfAboveDef.At(E, p),
							number_field_places.PrimePowerExponents.At(E, W, L)))
				}))
			comaximal := a.Have(
				"the L-th powers of distinct primes above p are comaximal",
				Statement{
					Binders: "∀W V:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_above(E, p)",
						"V ∈ nf_above(E, p)",
						"W ≠ V",
					},
					Conclusion: "ideal_span(nf_integers(E), " +
						"    ideal_pow(nf_integers(E), W, L) ∪ ideal_pow(nf_integers(E), V, L)) = " +
						"nf_integers(E).carrier",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					V := b.FixAs[Set[Complex]]("V")
					distinct := b.Assume()
					b.Show(
						"powers of distinct primes are comaximal",
						BySets(
							host,
							distinct,
							number_field_places.NfAboveDef.At(E, p),
							number_field_places.PrimePowersComaximal.At(E, W, V, L, L)))
				}))
			solution := a.Have(
				"by the Chinese remainder theorem in the integers of E, the primes above p being finitely many",
				"∃x:complex. "+
					"    x ∈ nf_integers(E).carrier ∧ "+
					"    (∀W:set(complex). "+
					"        W ∈ nf_above(E, p) ⇒ nf_integers(E).sub(x, c(W)) ∈ ideal_pow(nf_integers(E), W, L))",
				By(
					prime,
					host,
					comaximal,
					ideals,
					integral,
					number_field_places.IntegersCommRing.At(E),
					number_field_places.PrimeDegreeSum.At(E, p),
					ideal_factorization.ChineseRemainder.At(
						integers,
						a.TermAs[Set[Set[Complex]]]("nf_above(E, p)"),
						a.TermAs[Fun[Set[Complex], Set[Complex]]]("λW:set(complex). ideal_pow(nf_integers(E), W, L)"),
						c)))
			a.Show(
				"the integers of E subtract as ℂ does",
				By(Normalized, host, solution, number_field_places.HostRestriction.At(E)))
		})
		membership := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀p L:num. ∀W:set(complex). ∀x:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_unramified(E, p)",
				"W ∈ nf_above(E, p)",
				"x ∈ nf_integers(E).carrier",
			},
			Conclusion: "x ∈ ideal_pow(nf_integers(E), W, L) ⇔ " +
				"∃s y:complex. " +
				"    s ∈ nf_integers(E).carrier ∧ " +
				"    s ∉ W ∧ " +
				"    y ∈ nf_integers(E).carrier ∧ " +
				"    s * x = complex_of_real(&p ^ L) * y",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p, L *Expr[Nat],
			W *Expr[Set[Complex]],
			x *Expr[Complex],
			host, unramified, above, integral Fact,
		) {
			integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			powerW := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, L)")
			primeW := a.Have(
				"W is a prime of E",
				"nf_prime(E, W)",
				BySets(above, number_field_places.NfAboveDef.At(E, p)))
			a.Iff()
			a.Backward(
				"s·x = p^L·y lies in every power above p, and s is a unit modulo W^L",
				func(b *Argument, given Fact) {
					s, _, witness := b.Unpack2As[Complex, Complex](given, "s", "y")
					parts := b.Conjuncts(
						witness,
						"s is an integer",
						"s lies outside W",
						"y is an integer",
						"s·x is p^L·y")
					multiple := b.Have(
						"s·x is a multiple of p^L by an integer",
						"s * x ∈ {complex_of_real(&p ^ L) * z | z:complex | z ∈ nf_integers(E).carrier}",
						BySets(parts[2], parts[3]))
					everywhere := b.Have(
						"so s·x lies in every L-th power above p",
						"s * x ∈ ⋂{ideal_pow(nf_integers(E), V, L) | V:set(complex) | V ∈ nf_above(E, p)}",
						By(host, unramified, multiple, At(multiples, E, p, L)))
					b.Show(
						"s lies outside the maximal ideal W, so cancels from s·x ∈ W^L",
						By(
							Normalized,
							host,
							primeW,
							integral,
							parts[0],
							parts[1],
							b.Have(
								"in particular s·x lies in W^L",
								"s * x ∈ ideal_pow(nf_integers(E), W, L)",
								BySets(everywhere, above)),
							number_field_places.IntegersCommRing.At(E),
							number_field_places.NonzeroPrimeMaximal.At(E, W),
							number_field_places.HostOperations.At(E),
							number_field_places.IntegerRingProjections.At(E),
							ring_ideal.MaximalPowerCancel.At(integers, W, s, x, L)))
				})
			a.Forward(
				"for x ∈ W^L a residue s ≡ 1 modulo W^L lying in the other powers makes s·x a multiple of p^L",
				func(b *Argument, inPower Fact) {
					b.Cases(b.TermAs[Bool]("L = 0"))
					b.When(
						"at L = 0 take s = 1 and y = x",
						func(c *Argument, zero Fact) {
							c.Take(c.TermAs[Complex]("complex_of_real(&1)"))
							c.Take(x)
							c.Show(
								"one is an integer outside the prime W, and 1·x = p⁰·x",
								BySets(
									host,
									above,
									integral,
									c.Have(
										"1·x is p⁰·x",
										"complex_of_real(&1) * x = complex_of_real(&p ^ L) * x",
										ByArith(zero)),
									number_field_places.NfAboveDef.At(E, p),
									number_field_places.NonzeroPrimeIdeal.At(E, W),
									ring_ideal.PrimeIdealProper.At(integers, W),
									number_field_places.IntegersCommRing.At(E),
									comm_ring.OneIn.At(integers),
									number_field_places.HostOperations.At(E)))
						})
					b.Otherwise(
						"at L ≥ 1 a solution t of t ≡ 1 modulo W^L and t ≡ 0 modulo the other powers serves as s",
						func(c *Argument, positive Fact) {
							split := c.Conjuncts(
								c.Unfolded(unramified, number_field_places.NfUnramifiedDef),
								"p is prime",
								"every prime above p has ramification index one")
							residueIntegers := c.Have(
								"the residues one and zero are integers",
								Statement{
									Binders: "∀V:set(complex).",
									Hypotheses: []string{
										"V ∈ nf_above(E, p)",
									},
									Conclusion: "COND(V = W, complex_of_real(&1), complex_of_real(&0)) ∈ nf_integers(E).carrier",
								},
								By(c.Have(
									"one and zero are integers",
									"complex_of_real(&1) ∈ nf_integers(E).carrier ∧ complex_of_real(&0) ∈ nf_integers(E).carrier",
									By(
										host,
										number_field_places.IntegersCommRing.At(E),
										comm_ring.OneIn.At(integers),
										comm_ring.ZeroIn.At(integers),
										number_field_places.HostOperations.At(E),
										number_field_places.IntegerRingProjections.At(E)))))
							t, separates := c.ObtainAs[Complex](
								"prescribe the residue one at W and zero at the other primes above p",
								"∃t:complex. "+
									"    t ∈ nf_integers(E).carrier ∧ "+
									"    (∀V:set(complex). "+
									"        V ∈ nf_above(E, p) ⇒ "+
									"        t - COND(V = W, complex_of_real(&1), complex_of_real(&0)) ∈ "+
									"        ideal_pow(nf_integers(E), V, L))",
								By(
									host,
									split[0],
									residueIntegers,
									At(
										residues,
										E,
										p,
										L,
										c.TermAs[Fun[Set[Complex], Complex]](
											"λV:set(complex). COND(V = W, complex_of_real(&1), complex_of_real(&0))"))))
							tParts := c.Conjuncts(
								separates,
								"t is an integer",
								"t has the prescribed residues")
							shifted := c.TermAs[Complex]("t - complex_of_real(&1)")
							congruent := c.Have(
								"t ≡ 1 modulo W^L",
								"t - complex_of_real(&1) ∈ ideal_pow(nf_integers(E), W, L)",
								By(above, tParts[1].At(W)))
							others := c.Have(
								"t lies in V^L for the other primes V above p",
								"∀V:set(complex). V ∈ nf_above(E, p) ∧ V ≠ W ⇒ t ∈ ideal_pow(nf_integers(E), V, L)",
								Derive(func(d *Argument) {
									V := d.FixAs[Set[Complex]]("V")
									other := d.Assume()
									d.Show(
										"there the residue is zero",
										By(
											Normalized,
											other,
											tParts[1].At(V),
											d.Have(
												"t − 0 is t",
												"t - complex_of_real(&0) = t",
												ByArith())))
								}))
							shiftedIntegral := c.Have(
								"t − 1 is an integer, lying in W^L",
								"t - complex_of_real(&1) ∈ nf_integers(E).carrier",
								BySets(
									host,
									primeW,
									congruent,
									number_field_places.PrimePowerExponents.At(E, W, L),
									ring_ideal.IdealSubset.At(integers, powerW)))
							inW := c.Have(
								"t − 1 lies in W, which holds its L-th power as L ≠ 0",
								"t - complex_of_real(&1) ∈ W",
								BySets(
									host,
									primeW,
									positive,
									congruent,
									number_field_places.IntegersCommRing.At(E),
									number_field_places.NonzeroPrimeIdeal.At(E, W),
									ring_ideal.IdealPowSubset.At(integers, W, L)))
							outside := c.Have(
								"t lies outside W: else one = t − (t − 1) would lie in W",
								"t ∉ W",
								Derive(func(d *Argument) {
									inside := d.SupposeNot()
									d.Show(
										"one would lie in the proper ideal W",
										ByArith(
											host,
											inside,
											inW,
											primeW,
											shiftedIntegral,
											number_field_places.NonzeroPrimeIdeal.At(E, W),
											number_field_places.IntegersCommRing.At(E),
											number_field_places.HostOperations.At(E),
											number_field_places.IntegerRingProjections.At(E),
											ring_ideal.PrimeIdealProper.At(integers, W),
											ring_ideal.IdealSub.At(integers, W, t, shifted)))
								}))
							everyPower := c.Have(
								"t·x lies in every L-th power above p: in W^L through x, in the others through t",
								"∀V:set(complex). V ∈ nf_above(E, p) ⇒ t * x ∈ ideal_pow(nf_integers(E), V, L)",
								Derive(func(d *Argument) {
									V := d.FixAs[Set[Complex]]("V")
									aboveV := d.Assume()
									d.Cases(d.TermAs[Bool]("V = W"))
									d.When(
										"at W the ideal W^L holds x and absorbs t",
										func(e *Argument, same Fact) {
											e.Do(same.Rw())
											e.Show(
												"t·x lies in W^L",
												By(
													host,
													primeW,
													tParts[0],
													inPower,
													number_field_places.HostOperations.At(E),
													number_field_places.IntegerRingProjections.At(E),
													number_field_places.PrimePowerExponents.At(E, W, L),
													ring_ideal.IdealMul.At(integers, powerW, t, x)))
										})
									d.Otherwise(
										"at V ≠ W the ideal V^L holds t and absorbs x",
										func(e *Argument, other Fact) {
											powerV := e.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), V, L)")
											e.Show(
												"x·t lies in V^L",
												By(
													host,
													integral,
													e.Have(
														"V is a prime and t lies in V^L",
														"nf_prime(E, V) ∧ t ∈ ideal_pow(nf_integers(E), V, L)",
														BySets(aboveV, other, others, number_field_places.NfAboveDef.At(E, p))),
													e.Have(
														"t·x is x·t",
														"t * x = x * t",
														ByArith()),
													number_field_places.HostOperations.At(E),
													number_field_places.IntegerRingProjections.At(E),
													number_field_places.PrimePowerExponents.At(E, V, L),
													ring_ideal.IdealMul.At(integers, powerV, x, t)))
										})
								}))
							multiple := c.Have(
								"so t·x is a multiple of p^L by an integer",
								"t * x ∈ {complex_of_real(&p ^ L) * z | z:complex | z ∈ nf_integers(E).carrier}",
								By(
									host,
									unramified,
									c.Have(
										"t·x lies in the intersection of the powers above p",
										"t * x ∈ ⋂{ideal_pow(nf_integers(E), V, L) | V:set(complex) | V ∈ nf_above(E, p)}",
										BySets(everyPower)),
									At(multiples, E, p, L)))
							y, quotient := c.UnpackAs[Complex](multiple, "y")
							c.Take(t)
							c.Take(y)
							c.Show(
								"s = t and y witness it",
								By(outside, tParts[0], quotient))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			p, L *Expr[Nat],
			host, unramified Fact,
		) {
			split := a.Conjuncts(
				a.Unfolded(unramified, number_field_places.NfUnramifiedDef),
				"p is prime",
				"every prime above p has ramification index one")
			a.Do(SplitConjAll(
				Case(
					"the multiples of p^L are the integers in every L-th power above p",
					By(host, unramified, At(multiples, E, p, L))),
				Case(
					"residues modulo the L-th powers above p can be prescribed at once",
					By(host, split[0], At(residues, E, p, L))),
				Case(
					"x lies in W^L exactly when s·x is a multiple of p^L for some integer s outside W",
					By(host, unramified, At(membership, E, p, L)))))
		})
	}),
})}

// PlaceFrobeniusAtPrime — in a number field E Galois over the rationals and
// unramified at p, an element of the Galois group that raises the integers of
// E to the p-th power modulo W, the integers of E that are non-units of a
// valuation ring O of the algebraic numbers above p, is the element
// place_frobenius names at O: the Frobenius element of O in E is the
// Frobenius element of the prime O cuts out of E. Such an element raises the
// integers to the p-th power modulo the non-units of O, which contain W, and
// only one element of the group does that. PlaceFrobeniusCongruence states
// this uniqueness at an integer of E that the uniqueness does not read, so
// any integer serves, and p is one.
var PlaceFrobeniusAtPrime = placeFrobeniusAtPrimeThm{family.Add(registry.ProofEntry{
	Name: "PlaceFrobeniusAtPrime",
	Key:  "prop_be13fd2566eb10fa",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O W:set(complex). ∀E:field_ops(complex). ∀φ:permutation(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"place_ideal(O) ∩ nf_integers(E).carrier = W",
			"φ ∈ nf_group(E).carrier",
			"∀x:complex. " +
				"    x ∈ nf_integers(E).carrier ⇒ permutation_map(φ, x) - monoid_pow(complex_mul, &1, x, p) ∈ W",
		},
		Conclusion: "place_frobenius(p, O, E) = φ",
	}, func(
		a *Argument,
		p *Expr[Nat],
		O, W *Expr[Set[Complex]],
		E *Expr[FieldOps[Complex]],
		φ *Expr[symmetric_group.Permutation[Complex]],
		valuation, galois, unramified, cuts, inGroup, congruence Fact,
	) {
		pInteger := a.Have(
			"p is an integer of E, as every natural number is",
			"complex_of_real(&p) ∈ nf_integers(E).carrier",
			By(
				galois,
				number_field_places.NfGaloisDef.At(E),
				number_field_places.NaturalScalarInIntegers.At(E, p)))
		modIdeal := a.Have(
			"φ raises the integers to the p-th power modulo the non-units of O, which contain W",
			Statement{
				Binders:    "∀y:complex.",
				Hypotheses: []string{"y ∈ nf_integers(E).carrier"},
				Conclusion: "permutation_map(φ, y) - monoid_pow(complex_mul, &1, y, p) ∈ place_ideal(O)",
			},
			BySets(congruence, cuts))
		a.Show(
			"and the element place_frobenius names is the only one "+
				"that does, a uniqueness stated at any integer of E, here p",
			By(
				valuation,
				galois,
				unramified,
				inGroup,
				pInteger,
				modIdeal,
				PlaceFrobeniusCongruence.At(p, O, E, a.TermAs[Complex]("complex_of_real(&p)"))))
	}),
})}
