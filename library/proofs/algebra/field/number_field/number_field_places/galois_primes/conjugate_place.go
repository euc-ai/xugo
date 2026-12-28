// conjugate_place.go — an automorphism of E over F that carries one prime of
// E above P onto another carries the place at the first onto the place at the
// second: the localization, the order and the logarithmic absolute value.

package galois_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// ConjugateOrder — a ring automorphism g of E and of its integers that
// carries a prime W of E onto a prime V carries a nonzero element x of E to a
// nonzero element of E whose order at V is the order of x at W. On a nonzero
// integer the order is read off the powers of the prime that hold it, and g
// carries the powers of W onto those of V; a nonzero element of E is a
// quotient of two nonzero integers, whose orders subtract.
var ConjugateOrder = conjugateOrderThm{family.Add(registry.ProofEntry{
	Name: "ConjugateOrder",
	Key:  "prop_6215abe20fc95878",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀W V:set(complex). ∀g:permutation(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
			"nf_prime(E, V)",
			"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
			"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
			"«primeAction»(g, W) = V",
			"x ∈ E.carrier",
			"x ≠ &0",
		},
		Conclusion: "permutation_map(g, x) ∈ E.carrier ∧ " +
			"permutation_map(g, x) ≠ &0 ∧ " +
			"nf_order(E, V, permutation_map(g, x)) = nf_order(E, W, x)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Two nonnegative integers with the same natural lower bounds are equal.
			sameBoundsSameInteger := ctx.Lemma(Statement{
				Binders: "∀u v:int.",
				Hypotheses: []string{
					"0 ≤ u",
					"0 ≤ v",
					"∀n:num. n ≤ u ⇔ n ≤ v",
				},
				Conclusion: "u = v",
			},
				func(a *Argument, u, v *Expr[Int], uNonneg, vNonneg, sameBounds Fact) {
					integerBounds := a.Have(
						"u and v have the same nonnegative lower bounds in ℤ",
						"∀i:int. 0 ≤ i ⇒ (i ≤ u ⇔ i ≤ v)",
						By(sameBounds, int_embed.ForallNonneg.At(a.TermAs[Set[Int]]("λi:int. i ≤ u ⇔ i ≤ v"))),
					)
					a.Show(
						"each of u and v is a lower bound of the other",
						ByArith(uNonneg, vNonneg, integerBounds.At(u), integerBounds.At(v)),
					)
				})
			// On a nonzero integer of E the order at W is read off the powers of
			// W that hold it, and g carries the powers of W onto those of V.
			integerOrder := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀W V:set(complex). ∀g:permutation(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_host(E)",
					"nf_prime(E, W)",
					"nf_prime(E, V)",
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"«primeAction»(g, W) = V",
					"x ∈ nf_integers(E).carrier",
					"x ≠ &0",
				},
				Conclusion: "nf_order(E, V, permutation_map(g, x)) = nf_order(E, W, x)",
			},
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					x *Expr[Complex],
					host, primeW, primeV, integerIsomorphism, carries, integral, nonzero Fact,
				) {
					integersE := a.TermAs[RingOps[Complex]]("nf_integers(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					image := a.TermAs[Complex]("permutation_map(g, x)")
					integerRing := a.Have(
						"the integers of E form a commutative ring",
						"comm_ring_on(nf_integers(E))",
						By(host, number_field_places.IntegersCommRing.At(E)),
					)
					idealW := a.Have(
						"W is an ideal of the integers of E",
						"ring_ideal(nf_integers(E), W)",
						By(host, primeW, number_field_places.NonzeroPrimeIdeal.At(E, W)),
					)
					samePowers := a.Have(
						"g(x) lies in the n-th power of V exactly when x lies in that of W",
						"∀n:num. "+
							"    permutation_map(g, x) ∈ ideal_pow(nf_integers(E), V, n) ⇔ x ∈ ideal_pow(nf_integers(E), W, n)",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Show(
								"g carries the n-th power of W onto that of V, and g⁻¹ takes g(x) back to x",
								By(
									idealW,
									integerIsomorphism,
									carries,
									symmetric_group.MapInverse.At(g, x),
									ring_homomorphism.IdealPowerImage.Read(integerRing).At(integersE, gMap, W, n),
									symmetric_group.PermutationImageMember.At(
										g,
										b.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, n)"),
										image)),
							)
						}),
					)
					integerMap := a.Have(
						"g restricts to a ring homomorphism of the integers of E",
						"ring_homomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
						By(integerIsomorphism, ring_homomorphism.RingIsomorphismDef.At(integersE, integersE, gMap)),
					)
					imageIntegral := a.Have(
						"g(x) is a nonzero integer of E",
						"permutation_map(g, x) ∈ nf_integers(E).carrier ∧ permutation_map(g, x) ≠ &0",
						By(
							host,
							nonzero,
							integral,
							integerIsomorphism,
							At(ring_homomorphism.MapIn.Read(integerMap), x),
							At(ring_homomorphism.ZeroIffImageZero.Read(integerMap), x),
							ring_homomorphism.RingIsomorphismDef.At(integersE, integersE, gMap),
							number_field_places.IntegerRingProjections.At(E),
							number_field_places.HostOperations.At(E)),
					)
					sameBounds := a.Have(
						"so the orders of g(x) at V and of x at W have the same natural lower bounds",
						"∀n:num. n ≤ nf_order(E, V, permutation_map(g, x)) ⇔ n ≤ nf_order(E, W, x)",
						a.ForEach(func(n *Expr[Nat]) Action {
							return By(
								host,
								nonzero,
								primeV,
								primeW,
								integral,
								imageIntegral,
								samePowers.At(n),
								number_field_places.PrimePowerMembership.At(E, V, n, image),
								number_field_places.PrimePowerMembership.At(E, W, n, x),
								number_field_places.HostOperations.At(E))
						}),
					)
					a.Show(
						"the orders of the nonzero integers g(x) and x are nonnegative, hence equal",
						By(
							host,
							nonzero,
							sameBounds,
							primeV,
							primeW,
							integral,
							imageIntegral,
							number_field_places.IntegralOrder.At(E, V, image),
							number_field_places.IntegralOrder.At(E, W, x),
							number_field_places.HostOperations.At(E),
							At(
								sameBoundsSameInteger,
								a.TermAs[Int]("nf_order(E, V, permutation_map(g, x))"),
								a.TermAs[Int]("nf_order(E, W, x)"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					x *Expr[Complex],
					host, primeW, primeV, fieldIsomorphism, integerIsomorphism, carries, inE, nonzero Fact,
				) {
					ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					fieldMap := a.Have(
						"g is a ring homomorphism of E",
						"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g))",
						By(fieldIsomorphism, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
					)
					numerator, denominator, cleared := a.Obtain2As[Complex, Complex](
						"x·d = a for nonzero integers a and d of E",
						"∃a d:complex. "+
							"    a ∈ nf_integers(E).carrier ∧ d ∈ nf_integers(E).carrier ∧ a ≠ &0 ∧ d ≠ &0 ∧ x * d = a",
						By(
							host,
							nonzero,
							inE,
							number_field_places.ClearDenominator.At(E, x),
							number_field_places.HostOperations.At(E)),
					)
					denominatorInE := a.Have(
						"d lies in E",
						"d ∈ E.carrier",
						BySets(host, cleared, number_field_places.HostRingOperations.At(E)),
					)
					images := a.Have(
						"g(x) and g(d) are nonzero elements of E",
						"permutation_map(g, x) ∈ E.carrier ∧ "+
							"permutation_map(g, d) ∈ E.carrier ∧ "+
							"permutation_map(g, x) ≠ &0 ∧ "+
							"permutation_map(g, d) ≠ &0",
						By(
							host,
							cleared,
							nonzero,
							denominatorInE,
							inE,
							fieldIsomorphism,
							At(ring_homomorphism.MapIn.Read(fieldMap), x),
							At(ring_homomorphism.MapIn.Read(fieldMap), denominator),
							At(ring_homomorphism.ZeroIffImageZero.Read(fieldMap), x),
							At(ring_homomorphism.ZeroIffImageZero.Read(fieldMap), denominator),
							ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap),
							number_field_places.HostRingOperations.At(E)),
					)
					imageProduct := a.Have(
						"g(x)·g(d) = g(a)",
						"permutation_map(g, x) * permutation_map(g, d) = permutation_map(g, a)",
						By(
							Normalized,
							host,
							cleared,
							inE,
							denominatorInE,
							At(ring_homomorphism.MapMul.Read(fieldMap), x, denominator),
							number_field_places.HostRingOperations.At(E)),
					)
					integerOrders := a.Have(
						"g carries the orders at W of the integers a and d to the orders at V of their images",
						"nf_order(E, V, permutation_map(g, a)) = nf_order(E, W, a) ∧ "+
							"nf_order(E, V, permutation_map(g, d)) = nf_order(E, W, d)",
						By(
							host,
							primeW,
							primeV,
							integerIsomorphism,
							carries,
							cleared,
							At(integerOrder, E, W, V, g, numerator),
							At(integerOrder, E, W, V, g, denominator)),
					)
					imageProductOrder := a.Have(
						"the order at V of g(x)·g(d) is the sum of the orders of g(x) and g(d)",
						"nf_order(E, V, permutation_map(g, x)) + nf_order(E, V, permutation_map(g, d)) = "+
							"nf_order(E, V, permutation_map(g, a))",
						By(
							host,
							images,
							imageProduct,
							number_field_places.OrderProduct.At(
								E,
								V,
								a.TermAs[Complex]("permutation_map(g, x)"),
								a.TermAs[Complex]("permutation_map(g, d)")),
							number_field_places.HostOperations.At(E)),
					)
					productOrder := a.Have(
						"the order at W of x·d is the sum of the orders of x and d",
						"nf_order(E, W, x) + nf_order(E, W, d) = nf_order(E, W, a)",
						By(
							host,
							inE,
							denominatorInE,
							nonzero,
							cleared,
							number_field_places.OrderProduct.At(E, W, x, denominator),
							number_field_places.HostOperations.At(E)),
					)
					a.Show(
						"subtract the order of the denominator from the two product orders",
						ByArith(images, productOrder, imageProductOrder, integerOrders),
					)
				})
		}),
})}

// ConjugatePlace — an automorphism g of E over F that carries a prime W of E
// above P onto the prime V carries the localization of the integers of E at W
// onto the localization at V, and a nonzero element of E to a nonzero element
// of E whose order and logarithmic absolute value at V are those of the first
// at W. The automorphism keeps orders (ConjugateOrder); the localization holds
// the elements of nonnegative order; and W and V lie over one rational prime
// with one ramification index, which scale the order to the logarithmic
// absolute value.
var ConjugatePlace = conjugatePlaceThm{family.Add(registry.ProofEntry{
	Name: "ConjugatePlace",
	Key:  "prop_89057df8dba7878d",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W V:set(complex). ∀g:permutation(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"V ∈ nf_fibre(F, E, P)",
			"g ∈ nf_relative_group(F, E).carrier",
			"«primeAction»(g, W) = V",
		},
		Conclusion: "«primeAction»(g, nf_localized(E, E, W)) = nf_localized(E, E, V) ∧ " +
			"(∀x:complex. " +
			"    x ∈ E.carrier ∧ x ≠ &0 ⇒ " +
			"    permutation_map(g, x) ∈ E.carrier ∧ " +
			"    permutation_map(g, x) ≠ &0 ∧ " +
			"    nf_order(E, V, permutation_map(g, x)) = nf_order(E, W, x) ∧ " +
			"    nf_log_abs(E, V, permutation_map(g, x)) = nf_log_abs(E, W, x))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The localization at a prime holds the elements of nonnegative order.
			localization := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀W V:set(complex). ∀g:permutation(complex).",
				Hypotheses: []string{
					"nf_host(E)",
					"nf_prime(E, W)",
					"nf_prime(E, V)",
					"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g))",
					"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
					"«primeAction»(g, W) = V",
				},
				Conclusion: "«primeAction»(g, nf_localized(E, E, W)) = nf_localized(E, E, V)",
			},
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					host, primeW, primeV, fieldIsomorphism, integerIsomorphism, carries Fact,
				) {
					ringE := a.TermAs[RingOps[Complex]]("field_ring(E)")
					gMap := a.TermAs[Fun[Complex, Complex]]("permutation_map(g)")
					fieldMap := a.Have(
						"g is a ring homomorphism of E",
						"ring_homomorphism(field_ring(E), field_ring(E), permutation_map(g))",
						By(fieldIsomorphism, ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap)),
					)
					sameMembership := a.Have(
						"an element x of E lies in the localization at W exactly when g(x) lies in that at V",
						Statement{
							Binders:    "∀x:complex.",
							Hypotheses: []string{"x ∈ E.carrier"},
							Conclusion: "permutation_map(g, x) ∈ nf_localized(E, E, V) ⇔ x ∈ nf_localized(E, E, W)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							inE := b.Assume()
							b.Cases(b.Term("x = &0"))
							b.When(
								"g fixes zero, which lies in both localizations",
								func(c *Argument, zero Fact) {
									c.Show(
										"zero is the element of E that both membership tests admit",
										By(
											Normalized,
											host,
											zero,
											inE,
											primeV,
											primeW,
											ring_homomorphism.MapZero.Read(fieldMap),
											number_field_places.HostRingOperations.At(E),
											relative_primes.LocalizationByOrder.At(E, V, x),
											relative_primes.LocalizationByOrder.At(E, W, x)),
									)
								})
							b.Otherwise(
								"g(x) is a nonzero element of E whose order at V is that of x at W",
								func(c *Argument, nonzero Fact) {
									c.Show(
										"both memberships ask for a nonnegative order",
										By(
											host,
											nonzero,
											inE,
											primeV,
											primeW,
											fieldIsomorphism,
											integerIsomorphism,
											carries,
											At(ConjugateOrder, E, W, V, g, x),
											number_field_places.HostOperations.At(E),
											relative_primes.LocalizationByOrder.At(E, V, c.TermAs[Complex]("permutation_map(g, x)")),
											relative_primes.LocalizationByOrder.At(E, W, x)),
									)
								})
						}),
					)
					onto := a.Have(
						"g maps E onto itself",
						"«primeAction»(g, E.carrier) = E.carrier",
						By(
							host,
							fieldIsomorphism,
							ring_homomorphism.RingIsomorphismDef.At(ringE, ringE, gMap),
							number_field_places.HostRingOperations.At(E)),
					)
					a.Show(
						"both localizations lie in E, which g maps onto itself",
						BySets(
							sameMembership,
							onto,
							number_field_places.NfLocalizedDef.At(E, E, W),
							number_field_places.NfLocalizedDef.At(E, E, V)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W, V *Expr[Set[Complex]],
					g *Expr[Permutation[Complex]],
					extension, basePrime, aboveW, aboveV, inGroup, carries Fact,
				) {
					base := a.TermAs[Set[Complex]]("F.carrier")
					host := a.Have(
						"E is a host whose integer image lies in F",
						"nf_host(E) ∧ integer_image(field_ring(E)) ⊆ F.carrier",
						By(extension, relative_primes.ExtensionSubfield.At(F, E)),
					)
					automorphism := a.Have(
						"g is an automorphism of E over F",
						"g ∈ field_automorphisms(E, F.carrier, E.carrier)",
						By(
							inGroup,
							number_field_places.NfRelativeGroupDef.At(F, E),
							field_automorphism.GaloisGroupCarrier.At(E, base, a.TermAs[Set[Complex]]("E.carrier"))),
					)
					isomorphisms := a.Have(
						"g is a ring automorphism of E and of its integers",
						"ring_isomorphism(field_ring(E), field_ring(E), permutation_map(g)) ∧ "+
							"ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g))",
						By(
							automorphism,
							host,
							number_field_places.IntegersSubring.At(E),
							AutomorphismOfIntegers.At(E, base, g)),
					)
					primes := a.Have(
						"W and V are primes of E",
						"nf_prime(E, W) ∧ nf_prime(E, V)",
						By(
							extension,
							basePrime,
							aboveW,
							aboveV,
							relative_primes.PrimeAboveContraction.At(F, E, P, W),
							relative_primes.PrimeAboveContraction.At(F, E, P, V)),
					)
					sameData := a.Have(
						"W and V lie over one rational prime with one ramification index",
						"nf_below(E, V) = nf_below(E, W) ∧ nf_e(E, V) = nf_e(E, W)",
						By(
							Normalized,
							extension,
							basePrime,
							aboveW,
							aboveV,
							inGroup,
							carries,
							relative_primes.CommonRationalPrime.At(F, E, P, W),
							relative_primes.CommonRationalPrime.At(F, E, P, V),
							relative_primes.RamificationProduct.At(F, E, P, W),
							relative_primes.RamificationProduct.At(F, E, P, V),
							ConjugatePrimeIndexAndDegree.At(F, E, P, W, V, g)),
					)
					localized := a.Have(
						"g carries the localization at W onto that at V",
						"«primeAction»(g, nf_localized(E, E, W)) = nf_localized(E, E, V)",
						By(host, primes, isomorphisms, carries, At(localization, E, W, V, g)),
					)
					values := a.Have(
						"g carries a nonzero x in E to a nonzero g(x) in E, and the order "+
							"and the logarithmic absolute value at W of x to those at V of g(x)",
						Statement{
							Binders: "∀x:complex.",
							Hypotheses: []string{
								"x ∈ E.carrier",
								"x ≠ &0",
							},
							Conclusion: "permutation_map(g, x) ∈ E.carrier ∧ " +
								"permutation_map(g, x) ≠ &0 ∧ " +
								"nf_order(E, V, permutation_map(g, x)) = nf_order(E, W, x) ∧ " +
								"nf_log_abs(E, V, permutation_map(g, x)) = nf_log_abs(E, W, x)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("x")
							nonzeroInE := b.Assume()
							order := b.Have(
								"g(x) is a nonzero element of E whose order at V is that of x at W",
								"permutation_map(g, x) ∈ E.carrier ∧ "+
									"permutation_map(g, x) ≠ &0 ∧ "+
									"nf_order(E, V, permutation_map(g, x)) = nf_order(E, W, x)",
								By(host, primes, isomorphisms, carries, nonzeroInE, At(ConjugateOrder, E, W, V, g, x)),
							)
							b.Show(
								"the logarithmic absolute value is the order scaled by the rational prime and the index",
								By(
									order,
									sameData,
									number_field_places.NfLogAbsDef.At(E, V, b.TermAs[Complex]("permutation_map(g, x)")),
									number_field_places.NfLogAbsDef.At(E, W, x)),
							)
						}),
					)
					a.Show(
						"the localization and the values",
						By(localized, values))
				})
		}),
})}
