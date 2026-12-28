package valuation_tilt

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// valuationRingDef is the definition of algebraic_valuation_ring(p, O) read
// apart, clause by clause.
type valuationRingDef struct {
	prime, subring, total, nonUnit Fact
}

// readValuationRingDef unfolds algebraic_valuation_ring(p, O) into its four
// clauses.
func readValuationRingDef(a *Argument, valuation Fact) valuationRingDef {
	clauses := a.Conjuncts(
		a.Unfolded(valuation, AlgebraicValuationRingDef),
		"p is prime",
		"O is a subring of the algebraic numbers",
		"O holds every nonzero algebraic number or its inverse",
		"p is not a unit of O")
	return valuationRingDef{
		prime:   clauses[0],
		subring: clauses[1],
		total:   clauses[2],
		nonUnit: clauses[3],
	}
}

// AlgebraicValuationIntegrallyClosed — a valuation ring O of the algebraic
// numbers, a subring holding every nonzero algebraic number or its inverse,
// lies in the algebraic numbers and is integrally closed in them, as a
// valuation ring of a field is in the field.
var AlgebraicValuationIntegrallyClosed = algebraicValuationIntegrallyClosedThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationIntegrallyClosed",
	Key:  "prop_bd1278e5dcfc98cd",
	Build: family.Theorem(Statement{
		Binders: "∀O:set(complex).",
		Hypotheses: []string{
			"subring(restrict_ring(complex_ring, algebraic_numbers), O)",
			"∀x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ⇒ x ∈ O ∨ complex_inv(x) ∈ O",
		},
		Conclusion: "O ⊆ algebraic_numbers ∧ " +
			"integrally_closed_in(restrict_ring(complex_ring, O), algebraic_numbers)",
	},
		func(a *Argument, O *Expr[Set[Complex]], subring, dichotomy Fact) {
			numbers := a.Conjuncts(
				AlgebraicNumbersField,
				"the algebraic numbers form a field",
				"whose ring is the ring of ℂ restricted to them")
			complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			algebraic := a.TermAs[Set[Complex]]("algebraic_numbers")
			a.Do(SplitConjAll(
				Case(
					"a subring of the algebraic numbers lies in them",
					By(
						subring,
						comm_ring.SubringSubset.At(
							a.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, algebraic_numbers)"), O),
						module_record.RestrictRingDef)),
				Case(
					"a valuation ring of the field of algebraic numbers is integrally closed in it",
					By(
						subring,
						dichotomy,
						numbers[0],
						numbers[1],
						valuation_ring.ValuationRingIntegrallyClosed.At(
							a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)"),
							O),
						module_record.RestrictRingTwice.At(complexRing, algebraic, O)))))
		}),
})}

// AlgebraicValuationIntegers — a valuation ring O of the algebraic numbers, a
// subring holding every nonzero algebraic number or its inverse, contains the
// integers of every number field K inside ℂ. O is integrally closed in the
// algebraic numbers (AlgebraicValuationIntegrallyClosed), and as a subring it
// contains ℤ; an integer of K is an algebraic number integral over ℤ, hence
// over O, hence in O.
var AlgebraicValuationIntegers = algebraicValuationIntegersThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationIntegers",
	Key:  "prop_d14aff6ab661c569",
	Build: family.Theorem(Statement{
		Binders: "∀O:set(complex). ∀K:field_ops(complex).",
		Hypotheses: []string{
			"subring(restrict_ring(complex_ring, algebraic_numbers), O)",
			"∀x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ⇒ x ∈ O ∨ complex_inv(x) ∈ O",
			"nf_host(K)",
		},
		Conclusion: "nf_integers(K).carrier ⊆ O",
	},
		func(
			a *Argument,
			O *Expr[Set[Complex]],
			K *Expr[FieldOps[Complex]],
			subring, dichotomy, host Fact,
		) {
			complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			integers := a.TermAs[Set[Complex]]("integer_image(complex_ring)")
			closed := a.Conjuncts(
				GroupPremises(subring, dichotomy, At(AlgebraicValuationIntegrallyClosed, O)),
				"O lies in the algebraic numbers",
				"and is integrally closed in them")[1]
			ringO := a.Conjuncts(
				GroupPremises(subring, dichotomy, PlaceIdealPrime.At(O)),
				"O is a commutative ring under the operations of ℂ",
				"place_ideal(O) is a prime ideal of O")
			integersIn := a.Have(
				"O contains ℤ",
				"integer_image(complex_ring) ⊆ O",
				By(
					characteristic_zero.IntegerImageRestriction.At(complexRing, O),
					characteristic_zero.IntegerMapHom.Read(ringO[0]),
					characteristic_zero.IntegerImageDef))
			a.Do(Unfold(set_basic.SubsetDef))
			x := a.FixAs[Complex]("x")
			integer := a.Assume()
			overZ := a.Have(
				"x is an algebraic number integral over ℤ",
				"x ∈ algebraic_numbers ∧ "+
					"integral_over(restrict_ring(complex_ring, integer_image(complex_ring)), x)",
				BySets(
					host,
					integer,
					AlgebraicNumbersGaloisHost,
					number_field_places.HostRingOperations.At(K),
					number_field_places.HostRestriction.At(K),
					number_field_places.IntegerRingProjections.At(K),
					integral_closure.RingOfIntegersDef,
					module_record.RestrictRingTwice.At(
						complexRing,
						a.TermAs[Set[Complex]]("K.carrier"),
						integers),
					characteristic_zero.IntegerImageRestriction.At(
						complexRing,
						a.TermAs[Set[Complex]]("K.carrier"))))
			a.Show(
				"x is integral over ℤ ⊆ O, so over O, and O is integrally closed in the algebraic numbers",
				BySets(
					overZ,
					closed,
					integersIn,
					integral_element.IntegralOverMono.At(complexRing, integers, O, x),
					integral_element.IntegrallyClosedDef,
					module_record.RestrictRingDef,
					module_record.RingCarrierDef))
		}),
})}

// PlaceIdealPrime — a valuation ring O of the algebraic numbers, a subring
// holding every nonzero algebraic number or its inverse, is a commutative ring
// under the operations of ℂ, and place_ideal(O) is a prime ideal of it:
// place_ideal(O) is the set of non-units of O, which form a prime ideal of any
// valuation ring of a field.
var PlaceIdealPrime = placeIdealPrimeThm{family.Add(registry.ProofEntry{
	Name: "PlaceIdealPrime",
	Key:  "prop_3dcd9ef13b103ab4",
	Build: family.Theorem(Statement{
		Binders: "∀O:set(complex).",
		Hypotheses: []string{
			"subring(restrict_ring(complex_ring, algebraic_numbers), O)",
			"∀x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ⇒ x ∈ O ∨ complex_inv(x) ∈ O",
		},
		Conclusion: "comm_ring_on(restrict_ring(complex_ring, O)) ∧ " +
			"prime_ideal(restrict_ring(complex_ring, O), place_ideal(O))",
	},
		func(a *Argument, O *Expr[Set[Complex]], subringO, dichotomy Fact) {
			numbers := a.Conjuncts(
				AlgebraicNumbersField,
				"the algebraic numbers form a field",
				"whose ring is the ring of ℂ restricted to them")
			complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			algebraic := a.TermAs[Set[Complex]]("algebraic_numbers")
			numberField := a.TermAs[FieldOps[Complex]]("restrict_field(complex_field_ops, algebraic_numbers)")
			subring := a.Have(
				"O is a subring of the field of algebraic numbers",
				"subring(field_ring(restrict_field(complex_field_ops, algebraic_numbers)), O)",
				By(Normalized, subringO, numbers[1]))
			nonUnits := a.Have(
				"place_ideal(O) is the set of non-units of O",
				"place_ideal(O) = "+
					"{x:complex | "+
					"    x ∈ O ∧ "+
					"    ¬ring_unit( "+
					"        restrict_ring(field_ring(restrict_field(complex_field_ops, algebraic_numbers)), O), x)}",
				BySets(subring, numbers[0], valuation_ring.SubringUnitInverse.Read(numbers[0]), PlaceIdealDef))
			ringO := a.Have(
				"O is a commutative ring under the operations of ℂ",
				"comm_ring_on(restrict_ring(complex_ring, O))",
				BySets(
					subringO,
					comm_ring.SubringOfRestrict.At(complexRing, algebraic, O),
					comm_ring.SubringRingOn.Read(complex_field.CommRingOn).At(O)))
			a.Show(
				"the non-units of the valuation ring O form a prime ideal of it",
				By(
					ringO,
					dichotomy,
					numbers[0],
					numbers[1],
					subring,
					nonUnits,
					valuation_ring.ValuationNonUnitsPrime.At(numberField, O),
					module_record.RestrictRingTwice.At(complexRing, algebraic, O)))
		}),
})}

// AlgebraicValuationRestriction — a valuation ring O of the algebraic numbers
// above p meets a number field K in the localization of its integers at the
// prime P = place_prime(O, K) above p, and on K its
// value is the order at P times log p over the ramification index: minus the
// normalized logarithmic absolute value at P. O contains the integers of K, so
// P is the trace of the prime ideal of non-units of O; the integers of K
// outside P are units of O, which gives the localization inside O, and an
// element of O of negative order would make its inverse times such a unit an
// element of P, putting the unit itself in place_ideal(O). A power x^b p^n is
// p^m times an element of O exactly when m·e ≤ b·ord(x) + n·e, so the
// exponents (m − n)/b of the supremum defining the value are bounded by
// ord(x)/e, a bound attained at b = e.
var AlgebraicValuationRestriction = algebraicValuationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationRestriction",
	Key:  "prop_3bba597418c5932d",
	Reading: "A valuation ring of the algebraic numbers above p meets a number field K in the " +
		"localization of its integers at a prime above p, and on K its value is the order at that " +
		"prime times log p over the ramification index: minus the normalized logarithmic absolute value.",
	Build: family.Sections(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_host(K)",
		},
		Conclusion: "place_prime(O, K) ∈ nf_above(K, p) ∧ " +
			"O ∩ K.carrier = nf_localized(K, K, place_prime(O, K)) ∧ " +
			"(∀x:complex. " +
			"    x ∈ K.carrier ∧ x ≠ &0 ⇒ place_value(p, O, x) = -nf_log_abs(K, place_prime(O, K), x))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			above := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
				},
				Conclusion: "nf_prime(K, place_prime(O, K)) ∧ place_prime(O, K) ∈ nf_above(K, p)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					valuation, host Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					integers := a.Have(
						"the integers of K lie in O",
						"nf_integers(K).carrier ⊆ O",
						By(clauses.subring, clauses.total, host, AlgebraicValuationIntegers.At(O, K)))
					placeO := a.Conjuncts(
						GroupPremises(clauses.subring, clauses.total, PlaceIdealPrime.At(O)),
						"O is a ring under the operations of ℂ",
						"place_ideal(O) is a prime ideal of O")
					primeO := a.Conjuncts(
						a.Unfolded(placeO[1], ring_ideal.PrimeIdealDef),
						"place_ideal(O) is an ideal of O",
						"1 does not lie in place_ideal(O)",
						"a product of members of O lies in place_ideal(O) only if a factor does")
					complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
					integersK := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
					placeIdeal := a.TermAs[Set[Complex]]("place_ideal(O)")
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					cutOut := At(PlacePrimeDef, O, K)
					subringK := a.Have(
						"the integers of K form a subring of ℂ",
						"subring(complex_ring, nf_integers(K).carrier)",
						By(
							Normalized,
							host,
							number_field_places.IntegersCommRing.At(K),
							number_field_places.HostRestriction.At(K),
							comm_ring.SubringRingOn.Read(complex_field.CommRingOn).At(integersK),
							set_order.SubsetUniv.At(integersK)))
					ideal := a.Have(
						"P, the trace of place_ideal(O) on the integers of K, is an ideal of them",
						"ring_ideal(nf_integers(K), place_prime(O, K))",
						By(
							Normalized,
							host,
							primeO[0],
							subringK,
							integers,
							cutOut,
							ring_ideal.IdealContraction.At(complexRing, integersK, O, placeIdeal),
							number_field_places.HostRestriction.At(K),
							set_algebra.InterComm.At(placeIdeal, integersK)))
					prime := a.Have(
						"P is a prime ideal of the integers of K",
						"prime_ideal(nf_integers(K), place_prime(O, K))",
						BySets(
							host,
							primeO[1],
							primeO[2],
							ideal,
							integers,
							cutOut,
							ring_ideal.PrimeIdealDef.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), P),
							number_field_places.HostOperations.At(K),
							number_field_places.IntegerRingProjections.At(K)))
					contains := a.Have(
						"p lies in P: an integer of K, in O, whose inverse is not in O",
						"complex_of_real(&p) ∈ place_prime(O, K)",
						BySets(
							host,
							clauses.nonUnit,
							integers,
							number_field_places.NaturalScalarInIntegers.At(K, p),
							number_field_places.IntegerRingProjections.At(K),
							cutOut,
							PlaceIdealDef))
					nonzero := a.Have(
						"P is not the zero ideal, since it holds p ≠ 0",
						"place_prime(O, K) ≠ {complex_of_real(&0)}",
						BySets(
							contains,
							a.Have(
								"p is not zero in ℂ",
								"complex_of_real(&p) ≠ &0",
								ByArith(clauses.prime, nat_prime.PrimeAtLeastTwo.At(p)))))
					primeK := a.Have(
						"P is a prime of K",
						"nf_prime(K, place_prime(O, K))",
						By(prime, nonzero, number_field_places.NfPrimeDef.At(K, P)))
					a.Show(
						"P, a nonzero prime of K containing p, lies above p",
						BySets(primeK, contains, number_field_places.NfAboveDef.At(K, p)))
				})
			localized := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
				},
				Conclusion: "O ∩ K.carrier = nf_localized(K, K, place_prime(O, K))",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					valuation, host Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					integers := a.Have(
						"the integers of K lie in O",
						"nf_integers(K).carrier ⊆ O",
						By(clauses.subring, clauses.total, host, AlgebraicValuationIntegers.At(O, K)))
					placeO := a.Conjuncts(
						GroupPremises(clauses.subring, clauses.total, PlaceIdealPrime.At(O)),
						"O is a ring under the operations of ℂ",
						"place_ideal(O) is a prime ideal of O")
					idealO := a.Conjuncts(
						a.Unfolded(placeO[1], ring_ideal.PrimeIdealDef),
						"place_ideal(O) is an ideal of O",
						"1 does not lie in place_ideal(O)",
						"a product of members of O lies in place_ideal(O) only if a factor does")
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					cutOut := At(PlacePrimeDef, O, K)
					primeK := a.Conjuncts(
						GroupPremises(valuation, host, At(above, p, O, K)),
						"P is a prime of K",
						"lying above p")[0]
					units := a.Have(
						"an integer of K outside P is a unit of O",
						"∀u:complex. u ∈ nf_integers(K).carrier ∧ u ∉ place_prime(O, K) ⇒ u ≠ &0 ∧ complex_inv(u) ∈ O",
						BySets(integers, cutOut, PlaceIdealDef))
					a.Do(Simp(Fwd(set_basic.Extension)))
					x := a.FixAs[Complex]("x")
					a.Iff()
					a.Backward(
						"an x with x·u an integer of K for an integer u outside P is (x·u)·u⁻¹, a product of members of O",
						func(b *Argument, local Fact) {
							membership := b.Conjuncts(
								b.Unfolded(local, number_field_places.NfLocalizedDef),
								"x lies in K",
								"x times an integer of K outside P is an integer of K")
							_, witness := b.UnpackAs[Complex](membership[1], "u")
							cleared := b.Conjuncts(
								witness,
								"u is an integer of K outside P",
								"x·u is an integer of K")
							product := b.TermAs[Complex]("x * u")
							unit := b.Have(
								"u is a unit of O",
								"u ≠ &0 ∧ complex_inv(u) ∈ O",
								BySets(units, cleared[0]))
							b.Show(
								"x = (x·u)·u⁻¹ lies in K and in O",
								BySets(
									membership[0],
									cleared[1],
									integers,
									unit,
									placeO[0],
									b.Have(
										"x is (x·u)·u⁻¹",
										"x = x * u * complex_inv(u)",
										ByArith(unit)),
									comm_ring.MulIn.At(
										b.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
										product,
										b.TermAs[Complex]("complex_inv(u)"))))
						})
					a.Forward(
						"an x of O ∩ K has nonnegative order, so lies in the localization",
						func(b *Argument, given Fact) {
							parts := b.Conjuncts(
								b.Unfolded(given, set_basic.IntersectionDef),
								"x lies in O",
								"x lies in K")
							order := b.Have(
								"x is zero or of nonnegative order at P",
								"x = &0 ∨ 0 ≤ nf_order(K, place_prime(O, K), x)",
								Derive(func(c *Argument) {
									negative := c.SupposeNot()
									inverse := c.Have(
										"x⁻¹ is a nonzero element of K, and inverting x negates its order at P",
										"complex_inv(x) ∈ K.carrier ∧ "+
											"complex_inv(x) ≠ &0 ∧ "+
											"nf_order(K, place_prime(O, K), complex_inv(x)) = -nf_order(K, place_prime(O, K), x)",
										By(
											host,
											negative,
											parts[1],
											number_field_places.HostOperations.At(K),
											number_field_places.OrderInverse.At(K, P, x)))
									inverseLocal := c.Have(
										"x⁻¹, of positive order, lies in the localization",
										"complex_inv(x) ∈ nf_localized(K, K, place_prime(O, K))",
										ByArith(
											host,
											negative,
											primeK,
											inverse,
											relative_primes.LocalizationByOrder.At(K, P, c.TermAs[Complex]("complex_inv(x)"))))
									clearing := c.Conjuncts(
										c.Unfolded(inverseLocal, number_field_places.NfLocalizedDef),
										"x⁻¹ lies in K",
										"x⁻¹ times an integer of K outside P is an integer of K")
									u, witness := c.UnpackAs[Complex](clearing[1], "u")
									cleared := c.Conjuncts(
										witness,
										"u is an integer of K outside P",
										"x⁻¹·u is an integer of K")
									unitOrder := c.Have(
										"u is a nonzero element of K of order zero at P",
										"u ∈ K.carrier ∧ u ≠ K.zero ∧ nf_order(K, place_prime(O, K), u) = 0",
										BySets(
											host,
											units,
											primeK,
											cleared[0],
											number_field_places.IntegralOrder.At(K, P, u),
											number_field_places.HostOperations.At(K),
											number_field_places.HostRingOperations.At(K),
											number_field_places.IntegerRingProjections.At(K)))
									quotient := c.TermAs[Complex]("complex_inv(x) * u")
									product := c.Have(
										"x⁻¹·u has order −ord(x) > 0 at P",
										"nf_order(K, place_prime(O, K), complex_inv(x) * u) = -nf_order(K, place_prime(O, K), x)",
										ByArith(
											host,
											inverse,
											unitOrder,
											number_field_places.HostOperations.At(K),
											number_field_places.OrderProduct.At(K, P, c.TermAs[Complex]("complex_inv(x)"), u)))
									inP := c.Have(
										"so x⁻¹·u, an integer of K of positive order, lies in P",
										"complex_inv(x) * u ∈ place_prime(O, K)",
										ByArith(
											host,
											negative,
											primeK,
											inverse,
											unitOrder,
											product,
											cleared[1],
											number_field_places.IntegralOrder.At(K, P, quotient),
											number_field_places.HostOperations.At(K),
											number_field_places.IntegerRingProjections.At(K)))
									c.Show(
										"then u = x·(x⁻¹·u) lies in the ideal place_ideal(O), though u is an integer of K outside P",
										BySets(
											idealO[0],
											parts[0],
											inP,
											cleared[0],
											cutOut,
											c.Have(
												"x·(x⁻¹·u) is u",
												"x * (complex_inv(x) * u) = u",
												ByArith(negative)),
											ring_ideal.IdealMul.At(
												c.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, O)"),
												c.TermAs[Set[Complex]]("place_ideal(O)"),
												x,
												quotient)))
								}))
							b.Show(
								"an element of K that is zero or of nonnegative order lies in the localization",
								BySets(
									host,
									primeK,
									parts[1],
									order,
									relative_primes.LocalizationByOrder.At(K, P, x),
									number_field_places.HostOperations.At(K)))
						})
				})
			ramification := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex).",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
				},
				Conclusion: "nf_below(K, place_prime(O, K)) = p ∧ " +
					"nf_order(K, place_prime(O, K), complex_of_real(&p)) = &nf_e(K, place_prime(O, K)) ∧ " +
					"0 < nf_e(K, place_prime(O, K))",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					valuation, host Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					placed := a.Conjuncts(
						GroupPremises(valuation, host, At(above, p, O, K)),
						"P is a prime of K",
						"lying above p")
					primeK := placed[0]
					below := a.Have(
						"p is the rational prime under P",
						"nf_below(K, place_prime(O, K)) = p",
						By(host, clauses.prime, primeK, placed[1], number_field_places.ResidueDegree.At(K, P)))
					a.Show(
						"so the order of p at P is the ramification index e(P), which is positive",
						By(
							Normalized,
							host,
							below,
							primeK,
							number_field_places.RationalPrimeOrder.At(K, P),
							number_field_places.FinitePlaceData.At(K, P)))
				})
			powers := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex). ∀x:complex. ∀m n b:num.",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
					"x ∈ K.carrier",
					"x ≠ &0",
				},
				Conclusion: "(∃y:complex. " +
					"    y ∈ O ∧ " +
					"    monoid_pow(complex_mul, &1, x, b) * complex_of_real(&p ^ n) = " +
					"    complex_of_real(&p ^ m) * y) ⇔ " +
					"&m * &nf_e(K, place_prime(O, K)) ≤ " +
					"&b * nf_order(K, place_prime(O, K), x) + &n * &nf_e(K, place_prime(O, K))",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					x *Expr[Complex],
					m, n, b *Expr[Nat],
					valuation, host, inK, nonzero Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					data := a.Conjuncts(
						GroupPremises(valuation, host, At(ramification, p, O, K)),
						"p is the rational prime under P",
						"the order of p at P is e(P)",
						"e(P) is positive")
					primeK := a.Conjuncts(
						GroupPremises(valuation, host, At(above, p, O, K)),
						"P is a prime of K",
						"lying above p")[0]
					criterion := a.Have(
						"an element of K lies in O exactly when it has nonnegative order at P",
						"∀y:complex. y ∈ K.carrier ∧ y ≠ &0 ⇒ (y ∈ O ⇔ 0 ≤ nf_order(K, place_prime(O, K), y))",
						Derive(func(c *Argument) {
							y := c.FixAs[Complex]("y")
							given := c.Assume()
							c.Show(
								"O ∩ K is the localization at P, read by orders",
								BySets(
									host,
									given,
									primeK,
									valuation,
									At(localized, p, O, K),
									relative_primes.LocalizationByOrder.At(K, P, y),
									number_field_places.HostOperations.At(K)))
						}))
					fieldK := a.Have(
						"K is a field",
						"field_on(K)",
						By(host, number_field_places.IntegersSubring.At(K)))
					xInK := a.Have(
						"x is a nonzero element of K",
						"x ∈ K.carrier ∧ x ≠ K.zero",
						BySets(host, inK, nonzero, number_field_places.HostOperations.At(K)))
					prime := a.TermAs[Complex]("complex_of_real(&p)")
					pInK := a.Have(
						"p is a nonzero element of K",
						"complex_of_real(&p) ∈ K.carrier ∧ complex_of_real(&p) ≠ K.zero",
						BySets(
							host,
							number_field_places.NaturalScalarInIntegers.At(K, p),
							number_field_places.HostRingOperations.At(K),
							number_field_places.HostOperations.At(K),
							a.Have(
								"p is not zero",
								"complex_of_real(&p) ≠ &0",
								ByArith(clauses.prime, nat_prime.PrimeAtLeastTwo.At(p)))))
					X := a.TermAs[Complex]("monoid_pow(complex_mul, &1, x, b)")
					N := a.TermAs[Complex]("monoid_pow(complex_mul, &1, complex_of_real(&p), n)")
					M := a.TermAs[Complex]("monoid_pow(complex_mul, &1, complex_of_real(&p), m)")
					xPower := GroupPremises(host, xInK, number_field_places.OrderPower.At(K, P, x, b))
					nPower := GroupPremises(host, pInK, number_field_places.OrderPower.At(K, P, prime, n))
					mPower := GroupPremises(host, pInK, number_field_places.OrderPower.At(K, P, prime, m))
					quotient := a.Have(
						"a y with x^b·p^n = p^m·y is a nonzero element of K, of order b·ord(x) + n·e − m·e",
						Statement{
							Binders: "∀y:complex.",
							Hypotheses: []string{
								"monoid_pow(complex_mul, &1, x, b) * complex_of_real(&p ^ n) = complex_of_real(&p ^ m) * y",
							},
							Conclusion: "y ∈ K.carrier ∧ " +
								"y ≠ &0 ∧ " +
								"nf_order(K, place_prime(O, K), y) + &m * &nf_e(K, place_prime(O, K)) = " +
								"&b * nf_order(K, place_prime(O, K), x) + &n * &nf_e(K, place_prime(O, K))",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[Complex]("y")
							equation := c.Assume()
							value := c.Have(
								"y is x^b·p^n / p^m",
								"y = "+
									"monoid_pow(complex_mul, &1, x, b) * "+
									"monoid_pow(complex_mul, &1, complex_of_real(&p), n) * "+
									"complex_inv(monoid_pow(complex_mul, &1, complex_of_real(&p), m))",
								ByArith(
									mPower,
									equation,
									number_field_places.HostOperations.At(K),
									complex_field.OfRealPow.At(c.TermAs[Real]("&p"), n),
									complex_field.OfRealPow.At(c.TermAs[Real]("&p"), m)))
							inKy := c.Have(
								"y lies in K, a field holding x^b, p^n and p^m",
								"y ∈ K.carrier",
								By(
									host,
									value,
									fieldK,
									xPower,
									nPower,
									mPower,
									number_field_places.HostOperations.At(K),
									number_field_places.HostRestriction.At(K),
									field.InvIn.At(K, M),
									field.RingOn.At(K),
									comm_ring.MulIn.At(c.TermAs[module_record.RingOps[Complex]]("field_ring(K)"), X, N),
									comm_ring.MulIn.At(
										c.TermAs[module_record.RingOps[Complex]]("field_ring(K)"),
										c.TermAs[Complex]("monoid_pow(complex_mul, &1, x, b) * "+
											"monoid_pow(complex_mul, &1, complex_of_real(&p), n)"),
										c.TermAs[Complex]("complex_inv(monoid_pow(complex_mul, &1, complex_of_real(&p), m))"))))
							nonzeroY := c.Have(
								"y is not zero, the powers not being zero",
								"y ≠ K.zero",
								ByArith(host, value, xPower, nPower, mPower, number_field_places.HostOperations.At(K)))
							sameOrder := c.Have(
								"x^b·p^n and p^m·y have one order",
								"nf_order(K, "+
									"    place_prime(O, K), "+
									"    monoid_pow(complex_mul, &1, x, b) * monoid_pow(complex_mul, &1, complex_of_real(&p), n)) = "+
									"nf_order(K, place_prime(O, K), monoid_pow(complex_mul, &1, complex_of_real(&p), m) * y)",
								By(
									equation,
									complex_field.OfRealPow.At(c.TermAs[Real]("&p"), n),
									complex_field.OfRealPow.At(c.TermAs[Real]("&p"), m)))
							c.Show(
								"the order of a product is the sum of the orders",
								ByArith(
									host,
									inKy,
									nonzeroY,
									xPower,
									nPower,
									mPower,
									sameOrder,
									data[1],
									number_field_places.HostOperations.At(K),
									number_field_places.OrderProduct.At(K, P, X, N),
									number_field_places.OrderProduct.At(K, P, M, y)))
						}))
					a.Iff()
					a.Forward(
						"a y ∈ O has nonnegative order, so m·e ≤ b·ord(x) + n·e",
						func(c *Argument, given Fact) {
							y, witness := c.UnpackAs[Complex](given, "y")
							parts := c.Conjuncts(
								witness,
								"y lies in O",
								"x^b·p^n = p^m·y")
							c.Show(
								"y is a nonzero element of K in O",
								ByArith(parts[0], parts[1], quotient.At(y), criterion.At(y)))
						})
					a.Backward(
						"the quotient x^b·p^n / p^m has nonnegative order, so lies in O",
						func(c *Argument, inequality Fact) {
							y := c.TermAs[Complex](
								"monoid_pow(complex_mul, &1, x, b) * " +
									"complex_of_real(&p ^ n) * " +
									"complex_inv(complex_of_real(&p ^ m))")
							c.Take(y)
							c.Show(
								"x^b·p^n = p^m·(x^b·p^n / p^m), which has order b·ord(x) + n·e − m·e ≥ 0",
								ByArith(
									inequality,
									quotient.At(y),
									criterion.At(y),
									c.Have(
										"x^b·p^n is p^m times the quotient",
										"monoid_pow(complex_mul, &1, x, b) * complex_of_real(&p ^ n) = "+
											"complex_of_real(&p ^ m) * "+
											"(monoid_pow(complex_mul, &1, x, b) * "+
											"    complex_of_real(&p ^ n) * "+
											"    complex_inv(complex_of_real(&p ^ m)))",
										ByArith(
											mPower,
											number_field_places.HostOperations.At(K),
											complex_field.OfRealPow.At(c.TermAs[Real]("&p"), m)))))
						})
				})
			value := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex). ∀x:complex.",
				Hypotheses: []string{
					"algebraic_valuation_ring(p, O)",
					"nf_host(K)",
					"x ∈ K.carrier",
					"x ≠ &0",
				},
				Conclusion: "place_value(p, O, x) = -nf_log_abs(K, place_prime(O, K), x)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					x *Expr[Complex],
					valuation, host, inK, nonzero Fact,
				) {
					clauses := readValuationRingDef(a, valuation)
					P := a.TermAs[Set[Complex]]("place_prime(O, K)")
					data := a.Conjuncts(
						GroupPremises(valuation, host, At(ramification, p, O, K)),
						"p is the rational prime under P",
						"the order of p at P is e(P)",
						"e(P) is positive")
					order := a.TermAs[Int]("nf_order(K, place_prime(O, K), x)")
					e := a.TermAs[Nat]("nf_e(K, place_prime(O, K))")
					logP := a.TermAs[Real]("log(&p)")
					top := a.TermAs[Real](
						"real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K))")
					positive := a.Have(
						"log p is positive, p being at least 2",
						"&0 < log(&p)",
						ByArith(
							clauses.prime,
							nat_prime.PrimeAtLeastTwo.At(p),
							real_exp_log.LogPos.At(a.TermAs[Real]("&p"))))
					S, SDef := a.LetAs[Set[Real]](
						"S",
						"{(&m - &n) / &b * log(&p) | "+
							"    m:num, "+
							"    n:num, "+
							"    b:num | "+
							"    0 < b ∧ "+
							"    (∃y:complex. "+
							"        y ∈ O ∧ "+
							"        monoid_pow(complex_mul, &1, x, b) * complex_of_real(&p ^ n) = "+
							"        complex_of_real(&p ^ m) * y)}")
					bound := a.Have(
						"every member of S is at most ord(x)·log p / e",
						Statement{
							Binders: "∀z:real.",
							Hypotheses: []string{
								"z ∈ S",
							},
							Conclusion: "z ≤ " +
								"real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Real]("z")
							member := c.Assume()
							c.Do(SDef.Rw())
							m, n, b, witness := c.Unpack3As[Nat, Nat, Nat](member, "m", "n", "b")
							parts := c.Conjuncts(
								witness,
								"b is positive",
								"x^b·p^n is p^m times a member of O",
								"z is (m − n)/b · log p")
							test := c.Have(
								"so m·e ≤ b·ord(x) + n·e",
								"&m * &nf_e(K, place_prime(O, K)) ≤ "+
									"&b * nf_order(K, place_prime(O, K), x) + &n * &nf_e(K, place_prime(O, K))",
								By(valuation, host, inK, nonzero, parts[1], At(powers, p, O, K, x, m, n, b)))
							inReals := c.Simplified(
								test,
								Fwd(real_int.LessEqBridge),
								Fwd(real_int.AddBridge),
								Fwd(real_int.MulBridge),
								Fwd(real_int.OfNumBridge))
							c.Show(
								"divide by b·e and multiply by log p > 0",
								ByArith(
									parts[0],
									parts[2],
									data[2],
									inReals,
									positive,
									real_order_ring.LessEqMulRight.At(
										c.TermAs[Real]("(&m - &n) / &b"),
										c.TermAs[Real]("real_of_int(nf_order(K, place_prime(O, K), x)) / &nf_e(K, place_prime(O, K))"),
										logP)))
						}))
					attained := a.Have(
						"ord(x)·log p / e lies in S, at b = e and m − n = ord(x)",
						"real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K)) ∈ S",
						Derive(func(c *Argument) {
							c.Do(SDef.Rw())
							c.Cases(c.TermAs[Bool]("0 ≤ nf_order(K, place_prime(O, K), x)"))
							c.When(
								"x has nonnegative order: take m = ord(x) and n = 0",
								func(d *Argument, nonnegative Fact) {
									m := d.TermAs[Nat]("num_of_int(nf_order(K, place_prime(O, K), x))")
									d.Show(
										"x^e·p^0 = p^ord(x)·y for a y in O, and ord(x)·log p / e = (ord(x) − 0)/e · log p",
										BySets(
											data[2],
											d.Have(
												"x^e is p^ord(x) times a member of O",
												"∃y:complex. "+
													"    y ∈ O ∧ "+
													"    monoid_pow(complex_mul, &1, x, nf_e(K, place_prime(O, K))) * complex_of_real(&p ^ 0) = "+
													"    complex_of_real(&p ^ num_of_int(nf_order(K, place_prime(O, K), x))) * y",
												ByArith(
													valuation,
													host,
													inK,
													nonzero,
													nonnegative,
													At(powers, p, O, K, x, m, d.TermAs[Nat]("0"), e),
													int_embed.NumOfIntSection.At(order))),
											d.Have(
												"ord(x)·log p / e is (m − 0)/e · log p",
												"real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K)) = "+
													"(&num_of_int(nf_order(K, place_prime(O, K), x)) - &0) / &nf_e(K, place_prime(O, K)) * log(&p)",
												ByArith(nonnegative, int_embed.NumOfIntSection.At(order), real_int.OfNumBridge.At(m)))))
								})
							c.Otherwise(
								"x has negative order: take m = 0 and n = −ord(x)",
								func(d *Argument, negative Fact) {
									opposite := d.TermAs[Int]("-nf_order(K, place_prime(O, K), x)")
									n := d.TermAs[Nat]("num_of_int(-nf_order(K, place_prime(O, K), x))")
									nonnegative := d.Have(
										"−ord(x) is nonnegative",
										"0 ≤ -nf_order(K, place_prime(O, K), x)",
										ByArith(negative))
									d.Show(
										"x^e·p^(−ord(x)) = p^0·y for a y in O, and ord(x)·log p / e = (0 + ord(x))/e · log p",
										BySets(
											data[2],
											d.Have(
												"x^e·p^(−ord(x)) is a member of O",
												"∃y:complex. "+
													"    y ∈ O ∧ "+
													"    monoid_pow(complex_mul, &1, x, nf_e(K, place_prime(O, K))) * "+
													"    complex_of_real(&p ^ num_of_int(-nf_order(K, place_prime(O, K), x))) = "+
													"    complex_of_real(&p ^ 0) * y",
												ByArith(
													valuation,
													host,
													inK,
													nonzero,
													nonnegative,
													At(powers, p, O, K, x, d.TermAs[Nat]("0"), n, e),
													int_embed.NumOfIntSection.At(opposite))),
											d.Have(
												"ord(x)·log p / e is (0 − (−ord(x)))/e · log p",
												"real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K)) = "+
													"(&0 - &num_of_int(-nf_order(K, place_prime(O, K), x))) / &nf_e(K, place_prime(O, K)) * log(&p)",
												ByArith(
													nonnegative,
													int_embed.NumOfIntSection.At(opposite),
													real_int.OfNumBridge.At(n),
													real_int.NegBridge.At(order)))))
								})
						}))
					supremum := a.Have(
						"S has the greatest element ord(x)·log p / e, its supremum",
						"sup(S) = real_of_int(nf_order(K, place_prime(O, K), x)) * log(&p) / &nf_e(K, place_prime(O, K))",
						By(bound, attained, real_sup_inf.SupUniqueAttained.At(S, top)))
					a.Show(
						"the value is sup S, and −nf_log_abs at P is ord(x)·log p / e since p lies under P",
						ByArith(
							SDef,
							data[0],
							supremum,
							PlaceValueDef.At(p, O, x),
							number_field_places.NfLogAbsDef.At(K, P, x)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					p *Expr[Nat],
					O *Expr[Set[Complex]],
					K *Expr[FieldOps[Complex]],
					valuation, host Fact,
				) {
					a.Do(SplitConjAll(
						Case(
							"P is a prime of K above p",
							By(valuation, host, At(above, p, O, K))),
						Case(
							"O meets K in the localization of its integers at P",
							By(valuation, host, At(localized, p, O, K))),
						Case(
							"on K the value is minus the normalized logarithmic absolute value at P",
							By(valuation, host, value))))
				})
		}),
})}

// PlaceValueOrder — on a number field K the value of a valuation ring O above
// p at a nonzero x is the order of x at the prime P = place_prime(O, K) over
// the ramification index of P, times log p. It is minus the logarithmic
// absolute value of x at P (AlgebraicValuationRestriction), which is that
// ratio times the log of the rational prime under P, and that prime is p.
var PlaceValueOrder = placeValueOrderThm{family.Add(registry.ProofEntry{
	Name: "PlaceValueOrder",
	Key:  "prop_16ec8e298d2148d4",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_host(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "place_value(p, O, x) = " +
			"real_of_int(nf_order(K, place_prime(O, K), x)) / &nf_e(K, place_prime(O, K)) * log(&p)",
	},
		func(
			a *Argument,
			p *Expr[Nat],
			O *Expr[Set[Complex]],
			K *Expr[FieldOps[Complex]],
			x *Expr[Complex],
			valuation, host, inK, nonzero Fact,
		) {
			prime := readValuationRingDef(a, valuation).prime
			place := a.Conjuncts(
				GroupPremises(valuation, host, AlgebraicValuationRestriction.At(p, O, K)),
				"the prime P that O cuts out on K lies above p",
				"O meets K in the localization of its integers at P",
				"on K the value is minus the logarithmic absolute value at P")
			P := a.TermAs[Set[Complex]]("place_prime(O, K)")
			lying := a.Conjuncts(
				a.Have(
					"P is a prime of K lying over p",
					"nf_prime(K, place_prime(O, K)) ∧ nf_below(K, place_prime(O, K)) = p",
					BySets(
						host,
						prime,
						place[0],
						number_field_places.NfAboveDef.At(K, p),
						number_field_places.ResidueDegree.At(K, P))),
				"P is a prime of K",
				"lying over p")
			a.Show(
				"minus the logarithmic absolute value at P is the order over "+
					"the ramification index times the log of the prime p under P",
				ByArith(
					inK,
					nonzero,
					lying[1],
					place[2].At(x),
					number_field_places.PositiveRamification.At(K, P),
					number_field_places.NfLogAbsDef.At(K, P, x)))
		}),
})}

// AlgebraicValuationLaws — the value of a valuation ring O of the algebraic
// numbers above p is a valuation on the nonzero algebraic numbers: it is log p
// at p, additive on products and at least the smaller value on a nonzero sum,
// and O and its ideal of non-units are the elements of nonnegative and of
// positive value. Two algebraic numbers x and y lie in one number field K, on
// which the value is minus the logarithmic absolute value at the prime P of K
// that O cuts out, and O meets K in the localization at P; the laws are those
// of the logarithmic absolute value at P, with p the rational prime under P.
var AlgebraicValuationLaws = algebraicValuationLawsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationLaws",
	Key:  "prop_939d880fee69b71f",
	Reading: "The value of a valuation ring above p is a valuation on the " +
		"nonzero algebraic numbers with value log p at p. The ring is the set " +
		"of elements of nonnegative value and its non-units have positive value.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"x ∈ algebraic_numbers",
			"y ∈ algebraic_numbers",
			"x ≠ &0",
			"y ≠ &0",
		},
		Conclusion: "place_value(p, O, complex_of_real(&p)) = log(&p) ∧ " +
			"place_value(p, O, x * y) = place_value(p, O, x) + place_value(p, O, y) ∧ " +
			"(x + y ≠ &0 ⇒ min(place_value(p, O, x), place_value(p, O, y)) ≤ place_value(p, O, x + y)) ∧ " +
			"(x ∈ O ⇔ &0 ≤ place_value(p, O, x)) ∧ " +
			"(x ∈ place_ideal(O) ⇔ &0 < place_value(p, O, x))",
	},
		func(
			a *Argument,
			p *Expr[Nat],
			O *Expr[Set[Complex]],
			x, y *Expr[Complex],
			valuation, xAlgebraic, yAlgebraic, xNonzero, yNonzero Fact,
		) {
			prime := readValuationRingDef(a, valuation).prime
			galois := a.Conjuncts(
				AlgebraicNumbersGaloisHost,
				"every host consists of algebraic numbers",
				"finitely many algebraic numbers lie in a host Galois over ℚ")
			pair := a.Have(
				"{x, y} is a finite set of algebraic numbers",
				"finite({x, y}) ∧ {x, y} ⊆ algebraic_numbers",
				BySets(
					xAlgebraic,
					yAlgebraic,
					finite_set.FiniteInsert.At(x, a.TermAs[Set[Complex]]("{y}")),
					finite_set.FiniteSing.At(y)))
			K, level := a.ObtainAs[FieldOps[Complex]](
				"x and y lie in a number field K Galois over ℚ",
				"∃K:field_ops(complex). nf_galois(K) ∧ {x, y} ⊆ K.carrier",
				By(pair, galois[1].At(a.TermAs[Set[Complex]]("{x, y}"))))
			hosted := a.Conjuncts(
				a.Have(
					"K is a number field holding x and y",
					"nf_host(K) ∧ x ∈ K.carrier ∧ y ∈ K.carrier",
					BySets(level, number_field_places.NfGaloisDef.At(K))),
				"K is a number field",
				"holding x",
				"and y")
			host, xInK, yInK := hosted[0], hosted[1], hosted[2]
			place := a.Conjuncts(
				GroupPremises(valuation, host, AlgebraicValuationRestriction.At(p, O, K)),
				"P, the trace of place_ideal(O) on the integers of K, is a prime of K above p",
				"O meets K in the localization of its integers at P",
				"on K the value is minus the logarithmic absolute value at P")
			value := place[2]
			P := a.TermAs[Set[Complex]]("place_prime(O, K)")
			lying := a.Conjuncts(
				a.Have(
					"P is a prime of K lying over p",
					"nf_prime(K, place_prime(O, K)) ∧ nf_below(K, place_prime(O, K)) = p",
					BySets(
						host,
						prime,
						place[0],
						number_field_places.NfAboveDef.At(K, p),
						number_field_places.ResidueDegree.At(K, P))),
				"P is a prime of K",
				"lying over p")
			pNonzero := a.Have(
				"p is not zero",
				"complex_of_real(&p) ≠ &0",
				ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
			pInK := a.Have(
				"p is a nonzero element of K",
				"complex_of_real(&p) ∈ K.carrier ∧ complex_of_real(&p) ≠ &0",
				BySets(
					host,
					pNonzero,
					number_field_places.NaturalScalarInIntegers.At(K, p),
					number_field_places.HostRingOperations.At(K)))
			fieldRing := a.TermAs[module_record.RingOps[Complex]]("field_ring(K)")
			closed := a.Have(
				"x·y and x + y lie in the field K",
				"x * y ∈ K.carrier ∧ x + y ∈ K.carrier",
				By(
					Normalized,
					host,
					xInK,
					yInK,
					number_field_places.IntegersSubring.At(K),
					number_field_places.HostRingOperations.At(K),
					field.RingOn.At(K),
					comm_ring.MulIn.At(fieldRing, x, y),
					comm_ring.AddIn.At(fieldRing, x, y)))
			inverse := a.Have(
				"x⁻¹ is a nonzero element of K",
				"complex_inv(x) ∈ K.carrier ∧ complex_inv(x) ≠ &0",
				By(
					Normalized,
					host,
					xInK,
					xNonzero,
					number_field_places.IntegersSubring.At(K),
					field.InvIn.At(K, x),
					number_field_places.HostRestriction.At(K),
					a.Have(
						"the inverse of a nonzero number is not zero",
						"complex_inv(x) ≠ &0",
						ByArith(xNonzero))))
			logAbs := a.Have(
				"the logarithmic absolute value at P is ultrametric on K",
				"ultrametric_log_abs(K, λz:complex. nf_log_abs(K, place_prime(O, K), z))",
				By(host, lying[0], number_field_places.NfLogAbsUltrametric.At(K, P)))
			nu := a.TermAs[Fun[Complex, Real]]("λz:complex. nf_log_abs(K, place_prime(O, K), z)")
			membership := a.Have(
				"a nonzero element of K lies in O exactly when its value is nonnegative",
				"∀z:complex. z ∈ K.carrier ∧ z ≠ &0 ⇒ (z ∈ O ⇔ &0 ≤ place_value(p, O, z))",
				Derive(func(b *Argument) {
					z := b.FixAs[Complex]("z")
					given := b.Conjuncts(
						b.Assume(),
						"z lies in K",
						"z is not zero")
					local := b.Conjuncts(
						GroupPremises(host, lying[0], given[0], given[1], At(relative_primes.FiniteLogAbsLaws, K, P, z)),
						"p has logarithmic absolute value −log p at P",
						"the localization at P holds z exactly when that of z is at most zero")[1]
					inLocal := b.Have(
						"z, an element of K, lies in O exactly when it lies in the localization at P",
						"z ∈ O ⇔ z ∈ nf_localized(K, K, place_prime(O, K))",
						BySets(place[1], given[0]))
					sign := b.Have(
						"its value is minus its logarithmic absolute value at P",
						"nf_log_abs(K, place_prime(O, K), z) ≤ &0 ⇔ &0 ≤ place_value(p, O, z)",
						ByArith(given[0], given[1], value.At(z)))
					b.Show(
						"O ∩ K is the localization at P, which holds the "+
							"elements of logarithmic absolute value at most zero",
						By(inLocal, local, sign))
				}))
			pC := a.TermAs[Complex]("complex_of_real(&p)")
			product := a.TermAs[Complex]("x * y")
			sum := a.TermAs[Complex]("x + y")
			inverseX := a.TermAs[Complex]("complex_inv(x)")
			valueX := a.TermAs[Real]("place_value(p, O, x)")
			valueY := a.TermAs[Real]("place_value(p, O, y)")
			valueSum := a.TermAs[Real]("place_value(p, O, x + y)")
			nonUnit := a.Have(
				"x, being nonzero, is a non-unit of O exactly when x ∈ O and x⁻¹ ∉ O",
				"x ∈ place_ideal(O) ⇔ x ∈ O ∧ complex_inv(x) ∉ O",
				BySets(xNonzero, PlaceIdealDef.At(O)))
			opposite := a.Have(
				"x⁻¹ has the opposite value, so x ∈ O and x⁻¹ ∉ O exactly when the value of x is positive",
				"&0 ≤ place_value(p, O, x) ∧ ¬(&0 ≤ place_value(p, O, complex_inv(x))) ⇔ &0 < place_value(p, O, x)",
				ByArith(
					xInK,
					xNonzero,
					inverse,
					a.Have(
						"the logarithmic absolute value of x⁻¹ is the negative of that of x",
						"nf_log_abs(K, place_prime(O, K), complex_inv(x)) = -nf_log_abs(K, place_prime(O, K), x)",
						By(
							host,
							xInK,
							xNonzero,
							logAbs,
							number_field_places.HostComplexArithmetic.At(K),
							ultrametric_log_abs.LogAbsInverse.At(K, nu, x))),
					value.At(x),
					value.At(inverseX)))
			a.Do(SplitConjAll(
				Case(
					"p, the rational prime under P, has value log p",
					ByArith(
						pInK,
						lying[1],
						GroupPremises(host, lying[0], pInK, At(relative_primes.FiniteLogAbsLaws, K, P, pC)),
						value.At(pC))),
				Case(
					"the value of x·y is the sum of the values",
					ByArith(
						closed,
						xInK,
						yInK,
						xNonzero,
						yNonzero,
						a.Have(
							"the logarithmic absolute value of x·y is the sum of those of x and y",
							"nf_log_abs(K, place_prime(O, K), x * y) = "+
								"nf_log_abs(K, place_prime(O, K), x) + nf_log_abs(K, place_prime(O, K), y)",
							By(
								host,
								xInK,
								yInK,
								xNonzero,
								yNonzero,
								logAbs,
								number_field_places.HostOperations.At(K),
								ultrametric_log_abs.LogAbsProduct.At(K, nu, x, y))),
						value.At(product),
						value.At(x),
						value.At(y))),
				Case(
					"a nonzero x + y has value at least that of x or that of y",
					Derive(func(b *Argument) {
						nonzero := b.Assume()
						compare := b.Have(
							"the value is minus the logarithmic absolute value, which reverses the comparisons",
							"(nf_log_abs(K, place_prime(O, K), x + y) ≤ nf_log_abs(K, place_prime(O, K), x) ⇔ "+
								"    place_value(p, O, x) ≤ place_value(p, O, x + y)) ∧ "+
								"(nf_log_abs(K, place_prime(O, K), x + y) ≤ nf_log_abs(K, place_prime(O, K), y) ⇔ "+
								"    place_value(p, O, y) ≤ place_value(p, O, x + y))",
							ByArith(nonzero, closed, xInK, yInK, xNonzero, yNonzero, value.At(sum), value.At(x), value.At(y)))
						b.Show(
							"the logarithmic absolute value of x + y is at most that of x or that of y",
							By(
								nonzero,
								b.Have(
									"the logarithmic absolute value of x + y is at most the larger of those of x and y",
									"nf_log_abs(K, place_prime(O, K), x + y) ≤ "+
										"max(nf_log_abs(K, place_prime(O, K), x), nf_log_abs(K, place_prime(O, K), y))",
									By(
										host,
										xInK,
										yInK,
										xNonzero,
										yNonzero,
										nonzero,
										logAbs,
										number_field_places.HostOperations.At(K),
										ultrametric_log_abs.LogAbsUltrametric.At(K, nu, x, y))),
								compare,
								real_sup_inf.LessEqMax.At(
									b.TermAs[Real]("nf_log_abs(K, place_prime(O, K), x)"),
									b.TermAs[Real]("nf_log_abs(K, place_prime(O, K), y)"),
									b.TermAs[Real]("nf_log_abs(K, place_prime(O, K), x + y)")),
								real_sup_inf.MinLessEq.At(valueX, valueY, valueSum)))
					})),
				Case(
					"x lies in O exactly when its value is nonnegative",
					By(xInK, xNonzero, membership.At(x))),
				Case(
					"x is a non-unit of O exactly when its value is positive, x⁻¹ having the opposite value",
					By(nonUnit, xInK, xNonzero, inverse, membership.At(x), membership.At(inverseX), opposite))))
		}),
})}

// AlgebraicValuationConjugate — two valuation rings above p that agree on a
// number field F differ, inside a finite Galois extension K of F, by an
// automorphism of K over F, which carries the trace on K of the first ring onto
// that of the second and the value of the first to the value of the second.
// The rings induce primes W₁ and W₂ of K above p. They agree on F, which is
// closed under inverses, so their non-units agree on the integers of F: W₁ and
// W₂ lie over one prime P of F, and the relative Galois group, transitive on
// the primes of K above P, holds a g carrying W₁ to W₂. Such a g carries the localization at W₁, the
// trace of the first ring, onto the localization at W₂, the trace of the
// second, and the logarithmic absolute value at W₁, minus the value of the
// first ring, to that at W₂.
var AlgebraicValuationConjugate = algebraicValuationConjugateThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationConjugate",
	Key:  "prop_b91a5da2d00fdf9e",
	Reading: "Two valuation rings above p that agree on a number field F are carried " +
		"one to the other, inside any finite Galois extension K of F, by an automorphism " +
		"of K over F, which also carries the value of the first to the value of the second.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀O₁ O₂:set(complex). ∀F K:field_ops(complex).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O₁)",
			"algebraic_valuation_ring(p, O₂)",
			"nf_extension(F, K)",
			"galois_over(K, F.carrier, K.carrier)",
			"O₁ ∩ F.carrier = O₂ ∩ F.carrier",
		},
		Conclusion: "∃g:permutation(complex). " +
			"    g ∈ nf_relative_group(F, K).carrier ∧ " +
			"    image(permutation_map(g), O₁ ∩ K.carrier) = O₂ ∩ K.carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ K.carrier ∧ x ≠ &0 ⇒ " +
			"        place_value(p, O₂, permutation_map(g, x)) = place_value(p, O₁, x))",
	}, func(
		a *Argument,
		p *Expr[Nat],
		O1, O2 *Expr[Set[Complex]],
		F, K *Expr[FieldOps[Complex]],
		ring1, ring2, extension, galois, agree Fact,
	) {
		hosts := a.Have(
			"F and K are hosts, the integers of F among those of K",
			"nf_host(F) ∧ nf_host(K) ∧ nf_integers(F).carrier ⊆ nf_integers(K).carrier",
			By(extension, relative_primes.ExtensionSubfield.At(F, K)),
		)
		W1, w1Def := a.LetAs[Set[Complex]]("W₁", "place_prime(O₁, K)")
		W2, w2Def := a.LetAs[Set[Complex]]("W₂", "place_prime(O₂, K)")
		P, pDef := a.LetAs[Set[Complex]]("P", "place_prime(O₁, F)")
		trace1 := a.Conjuncts(
			GroupPremises(ring1, hosts, AlgebraicValuationRestriction.At(p, O1, K)),
			"O₁ induces on K the prime W₁ above p",
			"O₁ meets K in the localization at W₁",
			"on K the value of O₁ is minus the logarithmic absolute value at W₁")
		trace2 := a.Conjuncts(
			GroupPremises(ring2, hosts, AlgebraicValuationRestriction.At(p, O2, K)),
			"O₂ induces on K the prime W₂ above p",
			"O₂ meets K in the localization at W₂",
			"on K the value of O₂ is minus the logarithmic absolute value at W₂")
		baseAbove := a.Have(
			"O₁ induces on F the prime P above p",
			"P ∈ nf_above(F, p)",
			By(Normalized, pDef, ring1, hosts, AlgebraicValuationRestriction.At(p, O1, F)),
		)
		inverses := a.Have(
			"F holds the inverse of each of its elements",
			"∀x:complex. x ∈ F.carrier ⇒ complex_inv(x) ∈ F.carrier",
			a.ForEach(func(x *Expr[Complex]) Action {
				return By(
					Normalized,
					hosts,
					number_field_places.IntegersSubring.At(F),
					field.InvIn.At(F, x),
					number_field_places.HostRestriction.At(F))
			}),
		)
		sameBase := a.Have(
			"O₂ induces the same prime P on F: on F the two rings, and so their non-units, agree",
			"place_prime(O₂, F) = P",
			BySets(
				pDef,
				agree,
				inverses,
				hosts,
				number_field_places.HostRingOperations.At(F),
				At(PlacePrimeDef, O1, F),
				At(PlacePrimeDef, O2, F),
				PlaceIdealDef.At(O1),
				PlaceIdealDef.At(O2)),
		)
		primesAbove := a.Have(
			"W₁ and W₂ are primes of K above p",
			"W₁ ∈ nf_above(K, p) ∧ W₂ ∈ nf_above(K, p)",
			By(Normalized, w1Def, w2Def, trace1[0], trace2[0]),
		)
		below := a.Have(
			"P lies in W₁ and in W₂: the integers of F are integers of K",
			"P ⊆ W₁ ∧ P ⊆ W₂",
			BySets(
				pDef,
				w1Def,
				w2Def,
				sameBase,
				hosts,
				At(PlacePrimeDef, O1, F),
				At(PlacePrimeDef, O1, K),
				At(PlacePrimeDef, O2, F),
				At(PlacePrimeDef, O2, K)),
		)
		fibre := a.Have(
			"P is a prime of F, and W₁ and W₂ are primes of K above it",
			"nf_prime(F, P) ∧ W₁ ∈ nf_fibre(F, K, P) ∧ W₂ ∈ nf_fibre(F, K, P)",
			BySets(
				baseAbove,
				primesAbove,
				below,
				number_field_places.NfAboveDef.At(F, p),
				number_field_places.NfAboveDef.At(K, p),
				number_field_places.NfFibreDef.At(F, K, P)),
		)
		transitive := a.Have(
			"the relative Galois group carries W₁ onto every prime of K above P",
			"image(λg:permutation(complex). image(permutation_map(g), W₁), "+
				"    nf_relative_group(F, K).carrier) = "+
				"nf_fibre(F, K, P)",
			By(extension, galois, fibre, galois_primes.GaloisPrimeAction.At(F, K, P, W1)),
		)
		g, conjugating := a.ObtainAs[symmetric_group.Permutation[Complex]](
			"an automorphism g of K over F carries W₁ to W₂",
			"∃g:permutation(complex). g ∈ nf_relative_group(F, K).carrier ∧ image(permutation_map(g), W₁) = W₂",
			By(
				transitive,
				fibre,
				set_basic.InImage.At(
					a.TermAs[Fun[symmetric_group.Permutation[Complex], Set[Complex]]](
						"λg:permutation(complex). image(permutation_map(g), W₁)"),
					a.TermAs[Set[symmetric_group.Permutation[Complex]]]("nf_relative_group(F, K).carrier"),
					W2)),
		)
		place := a.Conjuncts(
			GroupPremises(extension, fibre, conjugating, At(galois_primes.ConjugatePlace, F, K, P, W1, W2, g)),
			"g carries the localization at W₁ onto that at W₂",
			"g carries a nonzero element of K to a nonzero element of K, with "+
				"its order and logarithmic absolute value at W₁ going to those at W₂")
		a.Take(g)
		traces := a.Have(
			"g carries the trace of O₁ on K, the localization at W₁, onto that of O₂",
			"image(permutation_map(g), O₁ ∩ K.carrier) = O₂ ∩ K.carrier",
			By(w1Def, w2Def, trace1[1], trace2[1], place[0]),
		)
		values := a.Have(
			"the value of O₂ at g(x) is that of O₁ at x, both being minus logarithmic absolute values",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
					"x ≠ &0",
				},
				Conclusion: "place_value(p, O₂, permutation_map(g, x)) = place_value(p, O₁, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				nonzeroInK := b.Assume()
				b.Show(
					"read both values at the primes and compare the logarithmic absolute values",
					By(
						w1Def,
						w2Def,
						nonzeroInK,
						place[1].At(x),
						trace1[2].At(x),
						trace2[2].At(b.TermAs[Complex]("permutation_map(g, x)"))),
				)
			}),
		)
		a.Show(
			"g lies in the relative group and carries the traces and the values",
			By(conjugating, traces, values))
	}),
})}

// AlgebraicValuationFromPrimes — a choice of one prime above p in every host
// number field K, given as the traces Q ∩ K of one set Q, comes from exactly
// one valuation ring of the algebraic numbers. The ring O is the union over the
// hosts K of the localizations of their integers at Q ∩ K. Inside a host L
// holding K, the localization at Q ∩ L meets K in the one at Q ∩ K, and any two
// hosts lie in a third, so O meets every host K in the localization at Q ∩ K.
// Two elements of O then lie in one localization, a subring of ℂ, and the order
// at Q ∩ K puts a nonzero algebraic x or its inverse in O. A nonzero element of
// Q ∩ K has its inverse outside the localization at Q ∩ K: p is no unit of O,
// and the non-units of O that are integers of K are Q ∩ K. A valuation ring V
// with these traces meets every host K in the same localization
// (AlgebraicValuationRestriction), so V = O.
var AlgebraicValuationFromPrimes = algebraicValuationFromPrimesThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationFromPrimes",
	Key:  "prop_5f37b199e6e4e421",
	Reading: "A choice of one prime above p in every number field inside the complex numbers, given " +
		"as the traces Q ∩ K of one set Q, comes from exactly one valuation ring of the algebraic numbers.",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀Q:set(complex).",
		Hypotheses: []string{
			"nat_prime(p)",
			"∀K:field_ops(complex). nf_host(K) ⇒ Q ∩ K.carrier ∈ nf_above(K, p)",
		},
		Conclusion: "∃O:set(complex). " +
			"    algebraic_valuation_ring(p, O) ∧ " +
			"    (∀K:field_ops(complex). nf_host(K) ⇒ place_prime(O, K) = Q ∩ K.carrier) ∧ " +
			"    (∀V:set(complex). " +
			"        algebraic_valuation_ring(p, V) ∧ " +
			"        (∀K:field_ops(complex). nf_host(K) ⇒ place_prime(V, K) = Q ∩ K.carrier) ⇒ " +
			"        V = O)",
	},
		func(
			a *Argument,
			p *Expr[Nat],
			Q *Expr[Set[Complex]],
			prime, above Fact,
		) {
			O, ODef := a.LetAs[Set[Complex]](
				"O",
				"{x:complex | ∃K:field_ops(complex). nf_host(K) ∧ x ∈ nf_localized(K, K, Q ∩ K.carrier)}")
			complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			galois := a.Conjuncts(
				AlgebraicNumbersGaloisHost,
				"every host consists of algebraic numbers",
				"finitely many algebraic numbers lie in a host Galois over ℚ")
			primes := a.Have(
				"Q meets every host K in a prime of K that holds p",
				Statement{
					Binders:    "∀K:field_ops(complex).",
					Hypotheses: []string{"nf_host(K)"},
					Conclusion: "nf_prime(K, Q ∩ K.carrier) ∧ complex_of_real(&p) ∈ Q ∩ K.carrier",
				},
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					host := b.Assume()
					b.Show(
						"Q ∩ K lies above p",
						BySets(host, above.At(K), number_field_places.NfAboveDef.At(K, p)))
				}))
			ascend := a.Have(
				"for hosts K ⊆ L the localization at Q ∩ L meets K in the localization at Q ∩ K",
				Statement{
					Binders: "∀K L:field_ops(complex).",
					Hypotheses: []string{
						"nf_host(K)",
						"nf_host(L)",
						"K.carrier ⊆ L.carrier",
					},
					Conclusion: "nf_localized(L, L, Q ∩ L.carrier) ∩ K.carrier = nf_localized(K, K, Q ∩ K.carrier)",
				},
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					L := b.FixAs[FieldOps[Complex]]("L")
					nested := b.Assume()
					below := b.TermAs[Set[Complex]]("Q ∩ K.carrier")
					b.Show(
						"Q ∩ L is a prime of L over Q ∩ K",
						BySets(
							nested,
							primes.At(K),
							primes.At(L),
							relative_primes.LocalizationInExtension.At(K, L, below, b.TermAs[Set[Complex]]("Q ∩ L.carrier")),
							number_field_places.NfExtensionDef.At(K, L),
							number_field_places.NfFibreDef.At(K, L, below)))
				}))
			trace := a.Have(
				"O meets every host K in the localization at Q ∩ K",
				"∀K:field_ops(complex). nf_host(K) ⇒ O ∩ K.carrier = nf_localized(K, K, Q ∩ K.carrier)",
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					host := b.Assume()
					b.Do(Simp(Fwd(set_basic.Extension)))
					b.FixAs[Complex]("x")
					b.Iff()
					b.Backward(
						"an x of the localization at Q ∩ K lies in K, and in O with K as its host",
						func(c *Argument, local Fact) {
							c.Show(
								"the localization of K lies in K",
								BySets(
									host,
									ODef,
									local,
									number_field_places.NfLocalizedDef.At(K, K, c.TermAs[Set[Complex]]("Q ∩ K.carrier"))))
						})
					b.Forward(
						"an x of O in K lies in the localization at Q ∩ K₁ "+
							"of a host K₁; a host L holding K and K₁ carries both",
						func(c *Argument, given Fact) {
							K1, local := c.ObtainAs[FieldOps[Complex]](
								"x lies in the localization at Q ∩ K₁ of a host K₁",
								"∃K₁:field_ops(complex). nf_host(K₁) ∧ x ∈ nf_localized(K₁, K₁, Q ∩ K₁.carrier)",
								BySets(ODef, given))
							parts := c.Conjuncts(
								local,
								"K₁ is a host",
								"x lies in the localization at Q ∩ K₁")
							L, level := c.ObtainAs[FieldOps[Complex]](
								"K and K₁ lie in a host L",
								"∃L:field_ops(complex). nf_host(L) ∧ K.carrier ⊆ L.carrier ∧ K₁.carrier ⊆ L.carrier",
								By(
									host,
									parts[0],
									number_field_places.CommonGaloisLevel.At(K, c.TermAs[Set[FieldOps[Complex]]]("{K₁}")),
									finite_set.FiniteSing,
									set_basic.InSing,
									number_field_places.NfGaloisDef))
							c.Show(
								"x lies in the localization at Q ∩ L, which meets K in the one at Q ∩ K",
								BySets(host, given, parts[0], parts[1], level, ascend.At(K1, L), ascend.At(K, L)))
						})
				}))
			algebraic := a.Have(
				"O consists of algebraic numbers",
				"O ⊆ algebraic_numbers",
				Derive(func(b *Argument) {
					b.Do(Unfold(set_basic.SubsetDef))
					b.FixAs[Complex]("x")
					inO := b.Assume()
					K, local := b.ObtainAs[FieldOps[Complex]](
						"x lies in the localization at Q ∩ K of a host K",
						"∃K:field_ops(complex). nf_host(K) ∧ x ∈ nf_localized(K, K, Q ∩ K.carrier)",
						BySets(ODef, inO))
					b.Show(
						"the localization lies in K, whose elements are algebraic",
						BySets(
							local,
							galois[0],
							number_field_places.NfLocalizedDef.At(K, K, b.TermAs[Set[Complex]]("Q ∩ K.carrier"))))
				}))
			hosted := a.Have(
				"every algebraic number lies in a host",
				"∀x:complex. x ∈ algebraic_numbers ⇒ ∃K:field_ops(complex). nf_host(K) ∧ x ∈ K.carrier",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					inA := b.Assume()
					b.Show(
						"{x} lies in a host Galois over ℚ",
						BySets(inA, galois[1], finite_set.FiniteSing.At(x), number_field_places.NfGaloisDef))
				}))
			noInverse := a.Have(
				"no nonzero element of Q ∩ K has its inverse in O",
				"∀K:field_ops(complex). ∀x:complex. nf_host(K) ∧ x ∈ Q ∩ K.carrier ∧ x ≠ &0 ⇒ complex_inv(x) ∉ O",
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					x := b.FixAs[Complex]("x")
					given := b.Assume()
					below := b.TermAs[Set[Complex]]("Q ∩ K.carrier")
					order := b.Have(
						"x, a nonzero integer of K in the prime Q ∩ K, has order at least 1 there",
						"x ∈ K.carrier ∧ x ≠ K.zero ∧ 1 ≤ nf_order(K, Q ∩ K.carrier, x)",
						BySets(
							given,
							primes.At(K),
							number_field_places.HostOperations.At(K),
							number_field_places.NonzeroPrimeIdeal.At(K, below),
							number_field_places.PrimePowerMembership.At(K, below, b.TermAs[Nat]("1"), x),
							number_field_places.PrimeFirstPowers.At(K, below),
							number_field_places.HostRingOperations.At(K)))
					outside := b.Have(
						"x⁻¹ has the negative order −ord(x), so it is not in the localization at Q ∩ K",
						"complex_inv(x) ∉ nf_localized(K, K, Q ∩ K.carrier)",
						ByArith(
							given,
							primes.At(K),
							order,
							number_field_places.OrderInverse.At(K, below, x),
							relative_primes.LocalizationByOrder.At(K, below, b.TermAs[Complex]("complex_inv(x)"))))
					b.Show(
						"x⁻¹ lies in K, where O is the localization at Q ∩ K, which does not hold it",
						BySets(
							given,
							trace.At(K),
							outside,
							number_field_places.IntegersSubring.At(K),
							number_field_places.HostRestriction.At(K),
							number_field_places.HostOperations.At(K),
							field.InvIn.At(K, x)))
				}))
			rings := a.Have(
				"for every host K the localization at Q ∩ K is a subring of ℂ",
				"∀K:field_ops(complex). nf_host(K) ⇒ subring(complex_ring, nf_localized(K, K, Q ∩ K.carrier))",
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					host := b.Assume()
					b.Show(
						"it is a subring of K, a subfield of ℂ",
						BySets(
							host,
							primes.At(K),
							relative_primes.LocalizationSubring.At(K, b.TermAs[Set[Complex]]("Q ∩ K.carrier")),
							number_field_places.HostRestriction.At(K),
							comm_ring.SubringOfRestrict.At(
								complexRing,
								b.TermAs[Set[Complex]]("K.carrier"),
								b.TermAs[Set[Complex]]("nf_localized(K, K, Q ∩ K.carrier)")),
							complex_field.ComplexRingDef))
				}))
			subringO := a.Have(
				"O is a subring of ℂ",
				"subring(complex_ring, O)",
				Derive(func(b *Argument) {
					K0, someHost := b.ObtainAs[FieldOps[Complex]](
						"the empty set of algebraic numbers lies in a Galois host K₀",
						"∃K₀:field_ops(complex). nf_host(K₀)",
						By(galois[1], finite_set.FiniteRules, set_order.EmptySubset, number_field_places.NfGaloisDef))
					closed := b.Have(
						"sums, negatives and products of elements of O lie in O",
						"∀x y:complex. x ∈ O ∧ y ∈ O ⇒ x + y ∈ O ∧ -x ∈ O ∧ x * y ∈ O",
						Derive(func(c *Argument) {
							x := c.FixAs[Complex]("x")
							y := c.FixAs[Complex]("y")
							both := c.Assume()
							L, level := c.ObtainAs[FieldOps[Complex]](
								"x and y lie in a host L",
								"∃L:field_ops(complex). nf_host(L) ∧ x ∈ L.carrier ∧ y ∈ L.carrier",
								BySets(
									both,
									algebraic,
									galois[1],
									finite_set.FiniteInsert.At(x, c.TermAs[Set[Complex]]("{y}")),
									finite_set.FiniteSing.At(y),
									number_field_places.NfGaloisDef))
							local := c.TermAs[Set[Complex]]("nf_localized(L, L, Q ∩ L.carrier)")
							c.Show(
								"x and y lie in the localization at Q ∩ L, a subring of ℂ inside O",
								BySets(
									both,
									level,
									ODef,
									trace.At(L),
									rings.At(L),
									comm_ring.SubringAdd.At(complexRing, local, x, y),
									comm_ring.SubringNeg.At(complexRing, local, x),
									comm_ring.SubringMul.At(complexRing, local, x, y),
									complex_field.ComplexRingDef))
						}))
					local := b.TermAs[Set[Complex]]("nf_localized(K₀, K₀, Q ∩ K₀.carrier)")
					b.Show(
						"zero and one lie in the localization at Q ∩ K₀, and O is closed under the ring operations",
						BySets(
							someHost,
							closed,
							ODef,
							rings.At(K0),
							comm_ring.SubringDef.At(complexRing, O),
							comm_ring.SubringZero.At(complexRing, local),
							comm_ring.SubringOne.At(complexRing, local),
							complex_field.ComplexRingDef))
				}))
			dichotomy := a.Have(
				"every nonzero algebraic number or its inverse lies in O",
				"∀x:complex. x ∈ algebraic_numbers ∧ x ≠ &0 ⇒ x ∈ O ∨ complex_inv(x) ∈ O",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					given := b.Assume()
					K, inK := b.UnpackAs[FieldOps[Complex]](GroupPremises(given, hosted.At(x)), "K")
					parts := b.Conjuncts(
						inK,
						"K is a host",
						"x lies in K")
					below := b.TermAs[Set[Complex]]("Q ∩ K.carrier")
					local := b.Have(
						"x or x⁻¹ has nonnegative order at Q ∩ K, so lies in the localization",
						"x ∈ nf_localized(K, K, Q ∩ K.carrier) ∨ complex_inv(x) ∈ nf_localized(K, K, Q ∩ K.carrier)",
						ByArith(
							parts[0],
							parts[1],
							given,
							primes.At(K),
							number_field_places.HostOperations.At(K),
							number_field_places.OrderInverse.At(K, below, x),
							relative_primes.LocalizationByOrder.At(K, below, x),
							relative_primes.LocalizationByOrder.At(K, below, b.TermAs[Complex]("complex_inv(x)"))))
					b.Show(
						"which lies in O",
						BySets(parts[0], local, ODef))
				}))
			notUnit := a.Have(
				"p⁻¹ is not in O: it would lie in the localization at "+
					"Q ∩ K of a host K, and p is a nonzero element of Q ∩ K",
				"complex_inv(complex_of_real(&p)) ∉ O",
				BySets(
					ODef,
					primes,
					noInverse,
					a.Have(
						"p is not zero",
						"complex_of_real(&p) ≠ &0",
						ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))))
			algebraicNumbers := a.TermAs[Set[Complex]]("algebraic_numbers")
			valuation := a.Have(
				"O is a valuation ring of the algebraic numbers above p",
				"algebraic_valuation_ring(p, O)",
				By(
					prime,
					algebraic,
					subringO,
					dichotomy,
					notUnit,
					comm_ring.SubringRestrict.At(complexRing, O, algebraicNumbers),
					AlgebraicValuationRingDef.At(p, O)))
			traces := a.Have(
				"O meets the integers of every host K in Q ∩ K",
				"∀K:field_ops(complex). nf_host(K) ⇒ place_prime(O, K) = Q ∩ K.carrier",
				Derive(func(b *Argument) {
					K := b.FixAs[FieldOps[Complex]]("K")
					host := b.Assume()
					b.Do(Simp(Fwd(set_basic.Extension)))
					x := b.FixAs[Complex]("x")
					below := b.TermAs[Set[Complex]]("Q ∩ K.carrier")
					b.Show(
						"an integer of K in Q is zero or has no inverse in O; "+
							"one outside Q is a unit of the localization at Q ∩ K",
						BySets(
							host,
							noInverse.At(K, x),
							trace.At(K),
							primes.At(K),
							At(PlacePrimeDef, O, K),
							PlaceIdealDef.At(O),
							number_field_places.NonzeroPrimeIdeal.At(K, below),
							ring_ideal.IdealZero.At(b.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), below),
							number_field_places.IntegerRingProjections.At(K),
							number_field_places.HostOperations.At(K),
							number_field_places.HostRestriction.At(K),
							relative_primes.LocalizationSubring.At(K, below),
							number_field_places.HostRingOperations.At(K)))
				}))
			unique := a.Have(
				"a valuation ring above p with the same traces is O",
				Statement{
					Binders: "∀V:set(complex).",
					Hypotheses: []string{
						"algebraic_valuation_ring(p, V)",
						"∀K:field_ops(complex). nf_host(K) ⇒ place_prime(V, K) = Q ∩ K.carrier",
					},
					Conclusion: "V = O",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					parts := b.Conjuncts(
						b.Assume(),
						"V is a valuation ring above p",
						"V meets the integers of every host K in Q ∩ K")
					withinV := b.Have(
						"V consists of algebraic numbers",
						"V ⊆ algebraic_numbers",
						By(
							parts[0],
							AlgebraicValuationRingDef.At(p, V),
							comm_ring.SubringSubset.At(
								b.TermAs[module_record.RingOps[Complex]]("restrict_ring(complex_ring, algebraic_numbers)"),
								V),
							module_record.RestrictRingDef))
					agree := b.Have(
						"V and O meet every host K in the localization at Q ∩ K",
						"∀K:field_ops(complex). nf_host(K) ⇒ V ∩ K.carrier = O ∩ K.carrier",
						Derive(func(c *Argument) {
							K := c.FixAs[FieldOps[Complex]]("K")
							host := c.Assume()
							c.Show(
								"V meets K in the localization at the prime it cuts out on K, which is Q ∩ K",
								By(
									Normalized,
									host,
									parts[0],
									parts[1].At(K),
									trace.At(K),
									AlgebraicValuationRestriction.At(p, V, K)))
						}))
					b.Show(
						"an element of V or of O is algebraic, so lies in a host, where V and O agree",
						BySets(agree, withinV, algebraic, hosted))
				}))
			a.Take(O)
			a.Show(
				"O is a valuation ring above p with the traces Q ∩ K, and the only one",
				By(valuation, traces, unique))
		}),
})}

// AlgebraicValuationExists — every prime P of a number field K above p is the
// trace on the integers of K of the non-units of a valuation ring of the
// algebraic numbers above p. In the field F of algebraic numbers the integers
// of K form a subring, and P, a maximal ideal of it, does not hold 1, so
// Chevalley's extension theorem gives a valuation ring V of F that holds the
// integers of K and in which no member of P is a unit. Then p, a nonzero member
// of P, has no inverse in V, so V lies above p, and P lies in the trace of the
// non-units of V. That trace is a prime of K, a proper ideal holding the
// maximal ideal P, so it is P.
var AlgebraicValuationExists = algebraicValuationExistsThm{family.Add(registry.ProofEntry{
	Name: "AlgebraicValuationExists",
	Key:  "prop_93634fbdc8fe33d4",
	Reading: "Every prime of a number field above p is cut out by a " +
		"valuation ring of the algebraic numbers: the non-units of the " +
		"valuation ring that are integers of the field are exactly the prime.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "∃O:set(complex). algebraic_valuation_ring(p, O) ∧ place_prime(O, K) = P",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			P *Expr[Set[Complex]],
			host, prime, above Fact,
		) {
			complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
			algebraic := a.TermAs[Set[Complex]]("algebraic_numbers")
			integersK := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			ringK := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
			_, FDef := a.LetAs[FieldOps[Complex]]("F", "restrict_field(complex_field_ops, algebraic_numbers)")
			numbers := a.Conjuncts(
				a.Have(
					"the algebraic numbers form a field F under the operations of ℂ",
					"field_on(F) ∧ "+
						"field_ring(F) = restrict_ring(complex_ring, algebraic_numbers) ∧ "+
						"F.carrier = algebraic_numbers ∧ "+
						"F.zero = &0 ∧ "+
						"F.one = &1 ∧ "+
						"F.inv = complex_inv",
					By(
						Normalized,
						FDef,
						AlgebraicNumbersField,
						field.RestrictFieldDef,
						complex_field.ComplexFieldOpsDef)),
				"F is a field",
				"whose ring is the ring of ℂ restricted to the algebraic numbers",
				"whose elements are the algebraic numbers",
				"whose zero is 0",
				"whose one is 1",
				"and whose inverse is ℂ's")
			primeP := a.Conjuncts(
				a.Unfolded(above, number_field_places.NfAboveDef),
				"P is a prime of K",
				"p lies in P")
			maximal := a.Conjuncts(
				a.Unfolded(
					a.Have(
						"P, a nonzero prime of the integers of K, is a maximal ideal of them",
						"maximal_ideal(nf_integers(K), P)",
						By(host, primeP[0], number_field_places.NonzeroPrimeMaximal.At(K, P))),
					ring_ideal.MaximalIdealDef),
				"P is an ideal of the integers of K",
				"that does not hold 1",
				"and every ideal of them holding P is P or holds 1")
			inIntegers := a.Have(
				"P consists of integers of K",
				"P ⊆ nf_integers(K).carrier",
				By(maximal[0], ring_ideal.IdealSubset.At(ringK, P)))
			integers := a.Have(
				"the integers of K, a subring of ℂ inside K, form a subring of F",
				"subring(field_ring(F), nf_integers(K).carrier)",
				BySets(
					host,
					numbers[1],
					AlgebraicNumbersGaloisHost,
					number_field_places.IntegersSubring.At(K),
					number_field_places.HostRestriction.At(K),
					number_field_places.HostRingOperations.At(K),
					comm_ring.SubringOfRestrict.At(complexRing, a.TermAs[Set[Complex]]("K.carrier"), integersK),
					comm_ring.SubringRestrict.At(complexRing, integersK, algebraic),
					complex_field.ComplexRingDef))
			proper := a.Conjuncts(
				a.Have(
					"read in F, P is an ideal of the integers of K that does not hold 1",
					"ring_ideal(restrict_ring(field_ring(F), nf_integers(K).carrier), P) ∧ F.one ∉ P",
					By(
						host,
						maximal[0],
						maximal[1],
						numbers[1],
						numbers[4],
						number_field_places.HostRestriction.At(K),
						number_field_places.HostOperations.At(K),
						number_field_places.IntegerRingProjections.At(K),
						module_record.RestrictRingTwice.At(complexRing, algebraic, integersK))),
				"P is an ideal of the integers of K read inside F",
				"that does not hold the one of F")
			V, dominating := a.UnpackAs[Set[Complex]](
				GroupPremises(
					integers,
					proper[0],
					proper[1],
					valuation_ring.ValuationRingDominates.Read(numbers[0]).At(integersK, P)),
				"V")
			place := a.Conjuncts(
				dominating,
				"V is a subring of F",
				"that holds the integers of K",
				"of a nonzero algebraic number or its inverse one lies in V",
				"and no member of P is a unit of V")
			nonUnits := a.Have(
				"every member of P is a non-unit of V",
				"P ⊆ place_ideal(V)",
				Derive(func(b *Argument) {
					b.Do(Unfold(set_basic.SubsetDef))
					x := b.FixAs[Complex]("x")
					inP := b.Assume()
					b.Show(
						"x, an integer of K, lies in V and is no unit of V: it is zero or its inverse is not in V",
						BySets(
							inP,
							inIntegers,
							numbers[3],
							numbers[5],
							place[0],
							place[1],
							place[3].At(x),
							valuation_ring.SubringUnitInverse.Read(numbers[0]).At(V, x),
							PlaceIdealDef.At(V)))
				}))
			valuation := a.Have(
				"V is a valuation ring of the algebraic numbers above p: p lies in "+
					"P, so in place_ideal(V), and is not zero, so its inverse is not in V",
				"algebraic_valuation_ring(p, V)",
				BySets(
					prime,
					primeP[1],
					numbers[1],
					numbers[2],
					numbers[3],
					numbers[5],
					place[0],
					place[2],
					nonUnits,
					a.Have(
						"p is not zero in ℂ",
						"complex_of_real(&p) ≠ &0",
						ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p))),
					PlaceIdealDef.At(V),
					AlgebraicValuationRingDef.At(p, V)))
			Q := a.TermAs[Set[Complex]]("place_prime(V, K)")
			trace := a.Have(
				"the trace of place_ideal(V) on the integers of K is a prime of K",
				"prime_ideal(nf_integers(K), place_prime(V, K))",
				BySets(
					host,
					valuation,
					AlgebraicValuationRestriction.At(p, V, K),
					number_field_places.NfAboveDef.At(K, p),
					number_field_places.NfPrimeDef.At(K, Q)))
			a.Take(V)
			a.Show(
				"the trace is a proper ideal of the integers of K holding the maximal ideal P, so it is P",
				BySets(
					valuation,
					trace,
					nonUnits,
					inIntegers,
					At(PlacePrimeDef, V, K),
					maximal[2].At(Q),
					ring_ideal.PrimeIdealIdeal.At(ringK, Q),
					ring_ideal.PrimeIdealProper.At(ringK, Q)))
		}),
})}
