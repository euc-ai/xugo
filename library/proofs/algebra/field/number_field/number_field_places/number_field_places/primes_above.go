// primes_above.go — the primes above a rational prime: residue fields, the
// factorization of (p), ramification indices and residue degrees, and Σ e·f =
// d from the multiplicativity of the norm.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ResidueField — the residue ring at a nonzero prime is a finite field whose
// size is the norm of the prime.
var ResidueField = residueFieldThm{family.Add(registry.ProofEntry{
	Name: "ResidueField",
	Key:  "prop_9d6b0d24694bd22d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "field_on(ideal_quotient_field(nf_integers(K), P)) ∧ " +
			"finite(ideal_quotient_field(nf_integers(K), P).carrier) ∧ " +
			"number_ideal_norm(field_ring(K), P) = card(ideal_quotient_field(nf_integers(K), P).carrier)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], given Fact) {
			integerRingData := a.Have(
				"The host and its integers have their respective field and ring structures",
				"number_field(K) ∧ field_on(K) ∧ comm_ring_on(nf_integers(K))",
				By(given, NfHostDef.At(K), number_field.NumberFieldDef.At(K), IntegersCommRing.At(K)),
			)
			nonzeroPrime := a.Have(
				"The residue ideal is prime and differs from the zero ideal",
				"prime_ideal(nf_integers(K), P) ∧ P ≠ {K.zero}",
				By(given, NfPrimeDef.At(K, P), HostOperations.At(K)),
			)
			finitelyManyCosets := a.Have(
				"The nonzero ideal has finite additive index",
				"finite(left_cosets(nf_integers(K).add, nf_integers(K).carrier, P))",
				By(
					integerRingData,
					nonzeroPrime,
					ring_ideal.PrimeIdealIdeal.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
					ring_of_integers.NonzeroIdealFiniteIndex.At(K, P),
					NfIntegersDef.At(K),
					IntegerRingProjections.At(K),
				),
			)
			maximal := a.Have(
				"A prime of finite additive index is maximal",
				"maximal_ideal(nf_integers(K), P)",
				By(
					finitelyManyCosets,
					integerRingData,
					nonzeroPrime,
					quotient_ring.FiniteIndexPrimeMaximal.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P)),
			)
			quotientCarrier := a.Have(
				"The field quotient has the additive cosets as its carrier",
				"ideal_quotient_field(nf_integers(K), P).carrier = "+
					"left_cosets(nf_integers(K).add, nf_integers(K).carrier, P)",
				Simp(Fwd(quotient_ring.IdealQuotientFieldDef), Fwd(field.FieldCarrierDef)),
				Basic(),
			)
			normIsQuotientSize := a.Have(
				"The ideal norm counts those cosets",
				"number_ideal_norm(field_ring(K), P) = card(ideal_quotient_field(nf_integers(K), P).carrier)",
				By(
					quotientCarrier,
					ideal_norm.NumberIdealNormAsIdealIndex.At(a.TermAs[RingOps[Complex]]("field_ring(K)"), P),
					NfIntegersDef.At(K),
					quotient_ring.IdealIndexDef.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
				),
			)
			a.Show(
				"The quotient is a finite residue field",
				By(
					integerRingData,
					maximal,
					finitelyManyCosets,
					normIsQuotientSize,
					quotientCarrier,
					quotient_ring.QuotientFieldOn.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
				))

		}),
})}

// NumeralInPrime — a natural number lies in a nonzero prime exactly when it is
// zero in the residue field.
var NumeralInPrime = numeralInPrimeThm{family.Add(registry.ProofEntry{
	Name: "NumeralInPrime",
	Key:  "prop_d12c8cffd77cb3e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀q:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "complex_of_real(&q) ∈ P ⇔ " +
			"monoid_pow(field_ring(ideal_quotient_field(nf_integers(K), P)).add, " +
			"    field_ring(ideal_quotient_field(nf_integers(K), P)).zero, " +
			"    field_ring(ideal_quotient_field(nf_integers(K), P)).one, " +
			"    q) = " +
			"field_ring(ideal_quotient_field(nf_integers(K), P)).zero",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], q *Expr[Nat], given Fact) {
			idealInIntegers := a.Have(
				"The integer ring and prime meet the quotient map hypotheses",
				"comm_ring_on(nf_integers(K)) ∧ ring_ideal(nf_integers(K), P)",
				By(
					given,
					IntegersCommRing.At(K),
					NfPrimeDef.At(K, P),
					ring_ideal.PrimeIdealIdeal.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P)),
			)
			projectionKernel := a.Have(
				"The quotient projection is a ring map with kernel P",
				"ring_homomorphism(nf_integers(K), "+
					"    field_ring(ideal_quotient_field(nf_integers(K), P)), "+
					"    ideal_quotient_projection(nf_integers(K), P)) ∧ "+
					"ring_kernel(field_ring(ideal_quotient_field(nf_integers(K), P)).zero, "+
					"    nf_integers(K).carrier, "+
					"    ideal_quotient_projection(nf_integers(K), P)) = "+
					"P",
				By(
					Normalized,
					idealInIntegers,
					quotient_ring.IdealQuotientProjection.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
					quotient_ring.IdealQuotientFieldRing.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P)),
			)
			numeralInSource := a.Have(
				"The integer-ring numeral agrees with the complex numeral",
				"monoid_pow(nf_integers(K).add, nf_integers(K).zero, nf_integers(K).one, q) = complex_of_real(&q)",
				By(given, IntegerRingProjections.At(K), HostOperations.At(K), complex_field.AddPowOne.At(q)),
			)
			numeralInCarrier := a.Have(
				"That numeral belongs to the integer ring",
				"complex_of_real(&q) ∈ nf_integers(K).carrier",
				By(
					idealInIntegers,
					numeralInSource,
					characteristic_zero.IntegerMapInCarrier.At(
						a.TermAs[RingOps[Complex]]("nf_integers(K)"), a.TermAs[Int]("q")),
					characteristic_zero.IntegerMapOfNum.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), q),
				),
			)
			quotientNumeral := a.Have(
				"The quotient projection sends a numeral to the same numeral",
				"ideal_quotient_projection(nf_integers(K), P, complex_of_real(&q)) = "+
					"monoid_pow(field_ring(ideal_quotient_field(nf_integers(K), P)).add, "+
					"    field_ring(ideal_quotient_field(nf_integers(K), P)).zero, "+
					"    field_ring(ideal_quotient_field(nf_integers(K), P)).one, "+
					"    q)",
				By(
					projectionKernel,
					numeralInSource,
					ring_homomorphism.RingMapNumeral.At(
						a.TermAs[RingOps[Complex]]("nf_integers(K)"),
						a.TermAs[RingOps[Set[Complex]]]("field_ring(ideal_quotient_field(nf_integers(K), P))"),
						a.TermAs[Fun2[Complex, Complex, Bool]]("ideal_quotient_projection(nf_integers(K), P)"),
						q),
				),
			)
			a.Show(
				"The quotient is a finite residue field",
				BySets(
					quotientNumeral,
					numeralInCarrier,
					projectionKernel,
					ring_homomorphism.RingKernelDef.At(
						a.TermAs[Set[Complex]]("field_ring(ideal_quotient_field(nf_integers(K), P)).zero"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Fun2[Complex, Complex, Bool]]("ideal_quotient_projection(nf_integers(K), P)"))))

		}),
})}

func uniquePrimeCharacteristicSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_ops(complex → bool). ∀p q:num.",
		Hypotheses: []string{
			"field_on(F)",
			"ring_prime_characteristic(field_ring(F), p)",
			"ring_prime_characteristic(field_ring(F), q)",
		},
		Conclusion: "p = q",
	},
		func(a *Argument, F *Expr[FieldOps[Set[Complex]]], p, q *Expr[Nat], given Fact) {
			bothPrime := a.Have(
				"Both characteristics are prime",
				"nat_prime(p) ∧ nat_prime(q)",
				By(
					given,
					ring.PrimeCharacteristicDef.At(a.TermAs[RingOps[Set[Complex]]]("field_ring(F)"), p),
					ring.PrimeCharacteristicDef.At(a.TermAs[RingOps[Set[Complex]]]("field_ring(F)"), q)),
			)
			fieldCharacteristic := a.Have(
				"The additive order of one is p",
				"field_characteristic(F, p)",
				ByArith(
					given,
					bothPrime,
					finite_field.FieldCharacteristicDef.At(F, p),
					nat_prime.PrimeAtLeastTwo.At(p)),
			)
			fieldRingZero := a.Have(
				"The field and its associated ring have the same zero",
				"field_ring(F).zero = F.zero",
				Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingZeroDef)),
				Basic(),
			)
			secondNumeralVanishes := a.Have(
				"The numeral q maps to zero in the field",
				"integer_map(field_ring(F), q) = F.zero",
				By(
					given,
					fieldRingZero,
					ring.PrimeCharacteristicDef.At(a.TermAs[RingOps[Set[Complex]]]("field_ring(F)"), q),
					field.RingOn.At(F),
					characteristic_zero.IntegerMapOfNum.At(a.TermAs[RingOps[Set[Complex]]]("field_ring(F)"), q),
				),
			)
			divisibility := a.Have(
				"The kernel of the integer map forces p to divide q",
				"int_of_num(p) ∣ q",
				By(
					given,
					fieldCharacteristic,
					secondNumeralVanishes,
					finite_field.IntegerMapKernel.At(F, p, a.TermAs[Int]("q"))),
			)
			a.Show(
				"p divides the prime q, so p = q",
				By(
					divisibility,
					bothPrime,
					int_divides.OfNumDivides.At(p, q),
					nat_prime.PrimeDividesPrime.At(p, q),
				))

		})
}

func injectivePrimePowersSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p a b:num.",
		Hypotheses: []string{
			"nat_prime(p)",
			"p ^ a = p ^ b",
		},
		Conclusion: "a = b",
	},
		func(arg *Argument, p, a, b *Expr[Nat], given Fact) {
			arg.Show(
				"p^a = p^b with p ≥ 2 forces a = b",
				ByArith(
					given,
					nat_prime.PrimeAtLeastTwo.At(p),
					nat_order.LessThanPow.At(p, a, b),
					nat_order.LessThanPow.At(p, b, a)))

		})
}

// ResidueDegree — a nonzero prime lies above exactly one rational prime p, its
// residue degree f is positive and its norm is p^f: the residue field is finite
// of characteristic p.
var ResidueDegree = residueDegreeThm{family.Add(registry.ProofEntry{
	Name: "ResidueDegree",
	Key:  "prop_b6162f192763a36c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "nat_prime(nf_below(K, P)) ∧ " +
			"P ∈ nf_above(K, nf_below(K, P)) ∧ " +
			"(∀q:num. nat_prime(q) ∧ P ∈ nf_above(K, q) ⇒ q = nf_below(K, P)) ∧ " +
			"0 < nf_f(K, P) ∧ " +
			"number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		uniquePrimeCharacteristic := uniquePrimeCharacteristicSection(ctx)
		injectivePrimePowers := injectivePrimePowersSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			given Fact,
		) {
			quotientData := a.Have(
				"the residue field is a finite field whose size is the norm of P",
				"field_on(ideal_quotient_field(nf_integers(K), P)) ∧ "+
					"finite(ideal_quotient_field(nf_integers(K), P).carrier) ∧ "+
					"number_ideal_norm(field_ring(K), P) = card(ideal_quotient_field(nf_integers(K), P).carrier)",
				Cite(ResidueField),
			)
			characteristicCriterion := a.Have(
				"a rational prime lies below P exactly when it is the characteristic of the residue field",
				"∀q:num. "+
					"    nat_prime(q) ∧ P ∈ nf_above(K, q) ⇔ "+
					"    ring_prime_characteristic(field_ring(ideal_quotient_field(nf_integers(K), P)), q)",
				Derive(func(a *Argument) {
					q := a.FixAs[Nat]("q")
					primeFibre := a.Have(
						"P lies above q exactly when q ∈ P",
						"P ∈ nf_above(K, q) ⇔ complex_of_real(&q) ∈ P",

						BySets(given, NfAboveDef.At(K, q)))
					a.Show(
						"q ∈ P exactly when q vanishes in the residue field",
						By(
							primeFibre,
							given,
							NumeralInPrime.At(K, P, q),
							ring.PrimeCharacteristicDef.At(
								a.TermAs[RingOps[Set[Complex]]]("field_ring(ideal_quotient_field(nf_integers(K), P))"), q),
						))
				}),
			)
			a.Have(
				"some rational prime lies below P",
				"∃p:num. nat_prime(p) ∧ P ∈ nf_above(K, p)",
				By(
					quotientData,
					finite_field.FiniteFieldCharacteristic.At(
						a.TermAs[FieldOps[Set[Complex]]]("ideal_quotient_field(nf_integers(K), P)")),
					characteristicCriterion),
			)
			chosenPrimeBelow := a.Have(
				"so the chosen prime below P is prime and lies below P",
				"nat_prime(nf_below(K, P)) ∧ P ∈ nf_above(K, nf_below(K, P))",
				Unfold(NfBelowDef),
			)
			quotientCharacteristic := a.Have(
				"the prime below P is the residue characteristic",
				"ring_prime_characteristic(field_ring(ideal_quotient_field(nf_integers(K), P)), nf_below(K, P))",
				By(characteristicCriterion.At(a.TermAs[Nat]("nf_below(K, P)")), chosenPrimeBelow),
			)
			primeBelowUnique := a.Have(
				"a field has one characteristic, so the prime below P is unique",
				"∀q:num. nat_prime(q) ∧ P ∈ nf_above(K, q) ⇒ q = nf_below(K, P)",
				Derive(func(a *Argument) {
					q := a.FixAs[Nat]("q")
					below := a.Assume()
					a.Show(
						"q and the prime below P are both the residue characteristic",
						By(
							characteristicCriterion.At(q),
							quotientData,
							quotientCharacteristic,
							below,
							At(
								uniquePrimeCharacteristic,
								a.TermAs[FieldOps[Set[Complex]]]("ideal_quotient_field(nf_integers(K), P)"),
								q,
								a.TermAs[Nat]("nf_below(K, P)")),
						))
				}),
			)
			positiveResiduePower := a.Have(
				"a finite field has a positive power of its characteristic as size",
				"∃m:num. 0 < m ∧ number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ m",
				By(
					quotientData,
					quotientCharacteristic,
					finite_field.FiniteFieldSizePower.At(
						a.TermAs[FieldOps[Set[Complex]]]("ideal_quotient_field(nf_integers(K), P)"),
						a.TermAs[Nat]("nf_below(K, P)")),
				),
			)
			a.Have(
				"the norm is some power of the prime below P",
				"∃m:num. number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ m",
				By(positiveResiduePower),
			)
			chosenResiduePower := a.Have(
				"so the residue degree f is such an exponent",
				"number_ideal_norm(field_ring(K), P) = nf_below(K, P) ^ nf_f(K, P)",
				Unfold(NfFDef),
			)
			m, fieldSize := a.UnpackAs[Nat](positiveResiduePower, "m")
			identity := a.Have(
				"powers of a prime are injective in the exponent, so f = m",
				"nf_f(K, P) = m",
				By(
					Normalized,
					chosenPrimeBelow,
					fieldSize,
					chosenResiduePower,
					At(injectivePrimePowers, a.TermAs[Nat]("nf_below(K, P)"), a.TermAs[Nat]("nf_f(K, P)"), m)))
			a.Show(
				"f = m is positive",
				ByArith(primeBelowUnique, fieldSize, chosenPrimeBelow, chosenResiduePower, identity))

		})
	}),
})}

// PrimeScalarNorm — the principal ideal of a rational prime p in a host of
// degree d has norm p^d.
var PrimeScalarNorm = primeScalarNormThm{family.Add(registry.ProofEntry{
	Name: "PrimeScalarNorm",
	Key:  "prop_2d7aab2594e08c2d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "number_ideal_norm(field_ring(K), " +
			"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)) = " +
			"p ^ nf_degree(K)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], given Fact) {
			numberField := a.Have(
				"The host carries the finite extension structure of a number field",
				"number_field(K) ∧ field_on(K)",
				By(given, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			extensionData := GroupPremises(numberField, number_field.NumberFieldFiniteOverRationals.At(K))
			scalarInBothRings := GroupPremises(given, NaturalScalarInIntegers.At(K, p))
			nativeMultiplication := a.Have(
				"Host multiplication, one and zero agree with the ambient operations",
				"K.mul = complex_mul ∧ K.one = complex_of_real(&1) ∧ K.zero = complex_of_real(&0)",
				By(given, HostOperations.At(K)),
			)
			primeScalarNonzero := a.Have(
				"A rational prime is a nonzero scalar",
				"complex_of_real(&p) ≠ K.zero",
				ByArith(
					nativeMultiplication,
					given,
					complex_field.OfRealInjective.At(a.TermAs[Real]("&p"), a.TermAs[Real]("&0")),
					real_construction.OfNumEq.At(p, a.TermAs[Nat]("0")),
					nat_prime.PrimeAtLeastTwo.At(p)),
			)
			scalarFieldNorm := a.Have(
				"The field norm of a base scalar is its degree power",
				"field_norm(field_ring(K), rational_image(K), complex_of_real(&p)) = "+
					"monoid_pow(K.mul, K.one, complex_of_real(&p), nf_degree(K))",
				By(
					extensionData,
					scalarInBothRings,
					field_norm.FieldNormScalar.At(
						K, a.TermAs[Set[Complex]]("rational_image(K)"), a.TermAs[Complex]("complex_of_real(&p)")),
					NfDegreeDef.At(K),
				),
			)
			nativeScalarPower := a.Have(
				"The degree power is the complex image of the natural power",
				"monoid_pow(K.mul, K.one, complex_of_real(&p), nf_degree(K)) = &(p ^ nf_degree(K))",
				By(
					Normalized,
					nativeMultiplication,
					complex_field.OfRealPow.At(a.TermAs[Real]("&p"), a.TermAs[Nat]("nf_degree(K)")),
					real_pow.OfNumPow.At(p, a.TermAs[Nat]("nf_degree(K)"))),
			)
			rationalFieldNorm := a.Have(
				"The field norm lies in the rational image at that power",
				"field_norm(field_ring(K), rational_image(K), complex_of_real(&p)) = "+
					"rational_map(K, &(p ^ nf_degree(K)))",
				By(
					scalarFieldNorm,
					nativeScalarPower,
					given,
					RationalMapNatural.At(K, a.TermAs[Nat]("p ^ nf_degree(K)")),
				),
			)
			rationalValueInverse := a.Have(
				"Taking the rational value inverts the rational embedding",
				"∀r:real. rational(r) ⇒ rational_value(K, rational_map(K, r)) = r",
				By(extensionData, rational_image.RationalEmbedding.At(K)),
			)
			fieldNormValue := a.Have(
				"The rational value of the field norm is the natural power",
				"rational_value(K, field_norm(field_ring(K), rational_image(K), complex_of_real(&p))) = "+
					"&(p ^ nf_degree(K))",
				By(
					rationalValueInverse.At(a.TermAs[Real]("&(p ^ nf_degree(K))")),
					rationalFieldNorm,
					rational.OfNumRational.At(a.TermAs[Nat]("p ^ nf_degree(K)")),
				),
			)
			principalNormReal := a.Have(
				"The principal ideal index is the absolute value of the field norm",
				"real_of_num(number_ideal_norm(field_ring(K), "+
					"        image(K.mul(complex_of_real(real_of_num(p))), nf_integers(K).carrier))) = "+
					"real_of_num(p ^ nf_degree(K))",
				By(
					numberField,
					scalarInBothRings,
					primeScalarNonzero,
					fieldNormValue,
					IntegerRingProjections.At(K),
					ideal_norm.PrincipalIdealIndexAbsNorm.At(K, a.TermAs[Complex]("complex_of_real(&p)")),
					real_sgn_abs.AbsOfNum.At(a.TermAs[Nat]("p ^ nf_degree(K)")),
				),
			)
			a.Show(
				"Evaluate the ideal norm",
				By(
					principalNormReal,
					real_construction.OfNumEq.At(
						a.TermAs[Nat](
							"number_ideal_norm(field_ring(K), image(K.mul(complex_of_real(&p)), nf_integers(K).carrier))"),
						a.TermAs[Nat]("p ^ nf_degree(K)"))))

		}),
})}

// IntegralPrincipalIdeal — the multiples of an algebraic integer x form the
// principal ideal of x, which contains x.
var IntegralPrincipalIdeal = integralPrincipalIdealThm{family.Add(registry.ProofEntry{
	Name: "IntegralPrincipalIdeal",
	Key:  "prop_7a0aca3bdccc880c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "image(K.mul(x), nf_integers(K).carrier) = ideal_span(nf_integers(K), {x}) ∧ " +
			"ring_ideal(nf_integers(K), image(K.mul(x), nf_integers(K).carrier)) ∧ " +
			"x ∈ image(K.mul(x), nf_integers(K).carrier)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], given Fact) {
			integerRingMultiplication := a.Have(
				"The integer ring uses the host multiplication",
				"comm_ring_on(nf_integers(K)) ∧ nf_integers(K).mul = K.mul",
				By(given, IntegersCommRing.At(K), IntegerRingProjections.At(K)),
			)
			commutingMultipliers := a.Have(
				"Multiplication by the generator agrees on both sides",
				"∀y:complex. y ∈ nf_integers(K).carrier ⇒ nf_integers(K).mul(y, x) = K.mul(x, y)",
				By(
					integerRingMultiplication,
					given,
					At(comm_ring.MulCommOn.Inst[Complex](), a.TermAs[RingOps[Complex]]("nf_integers(K)"), x),
				),
			)
			singletonSpan := a.Have(
				"The ideal generated by one element consists of its multiples",
				"ideal_span(nf_integers(K), {x}) = "+
					"{z:complex | ∃y:complex. y ∈ nf_integers(K).carrier ∧ z = nf_integers(K).mul(y, x)}",
				By(
					integerRingMultiplication,
					given,
					ring_ideal.PrincipalIdealMultiples.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), x),
				),
			)
			principalImage := a.Have(
				"The image under multiplication consists of the same multiples",
				"image(K.mul(x), nf_integers(K).carrier) = "+
					"{z:complex | ∃y:complex. y ∈ nf_integers(K).carrier ∧ z = nf_integers(K).mul(y, x)}",
				BySets(commutingMultipliers),
			)
			generatorInIntegers := a.Have(
				"The singleton generator lies in the integer ring",
				"{x} ⊆ nf_integers(K).carrier",
				BySets(given),
			)
			generatorInSpan := a.Have(
				"The ideal span contains its generator",
				"x ∈ ideal_span(nf_integers(K), {x})",
				BySets(ring_ideal.SpanContains.At(
					a.TermAs[RingOps[Complex]]("nf_integers(K)"), a.TermAs[Set[Complex]]("{x}"))),
			)
			a.Show(
				"the span of {x} is an ideal containing x, and it is (x)",
				By(
					integerRingMultiplication,
					generatorInIntegers,
					singletonSpan,
					principalImage,
					generatorInSpan,
					ring_ideal.SpanIdeal.At(
						a.TermAs[RingOps[Complex]]("nf_integers(K)"), a.TermAs[Set[Complex]]("{x}")),
				))

		}),
})}

// NonzeroPrimeMaximal — a nonzero prime of the integers is maximal: its residue
// ring is a field.
var NonzeroPrimeMaximal = nonzeroPrimeMaximalThm{family.Add(registry.ProofEntry{
	Name: "NonzeroPrimeMaximal",
	Key:  "prop_fc5cf82a8a99a89f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "maximal_ideal(nf_integers(K), P)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], given Fact) {
			cosetCarrier := a.Have(
				"The quotient carrier consists of the additive cosets",
				"ideal_quotient_field(nf_integers(K), P).carrier = "+
					"left_cosets(nf_integers(K).add, nf_integers(K).carrier, P)",
				Simp(Fwd(quotient_ring.IdealQuotientFieldDef), Fwd(field.FieldCarrierDef)),
				Basic(),
			)
			finiteIndex := a.Have(
				"Those cosets form a finite set",
				"finite(left_cosets(nf_integers(K).add, nf_integers(K).carrier, P))",
				By(given, cosetCarrier, ResidueField.At(K, P)),
			)
			a.Show(
				"A prime of finite additive index is maximal",
				By(
					given,
					finiteIndex,
					IntegersCommRing.At(K),
					NfPrimeDef.At(K, P),
					quotient_ring.FiniteIndexPrimeMaximal.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
				))

		}),
})}

// ExponentProductInPrime — a nonzero prime contains a finite product of nonzero
// primes exactly when it occurs in the product: a prime containing the product
// contains a factor Q, and Q ⊆ P between maximal ideals is Q = P; conversely a
// product lies in each of its factors.
var ExponentProductInPrime = exponentProductInPrimeThm{family.Add(registry.ProofEntry{
	Name: "ExponentProductInPrime",
	Key:  "prop_65a854ca403781d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀v:(set(complex) → num). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"finite(fun_support(0, v))",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
		},
		Conclusion: "ideal_exponent_product(nf_integers(K), v) ⊆ P ⇔ v(P) ≠ 0",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		v *Arrow[Set[Complex], Nat],
		P *Expr[Set[Complex]],
		given Fact,
	) {
		primeData := a.Have(
			"the integers form a commutative ring in which P is prime",
			"comm_ring_on(nf_integers(K)) ∧ prime_ideal(nf_integers(K), P)",
			By(given, IntegersCommRing.At(K), NfPrimeDef.At(K, P)),
		)
		factorsIdeals := a.Have(
			"the factors of the product are ideals",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ ring_ideal(nf_integers(K), Q)",
			By(
				given,
				At(NfPrimeDef, K),
				At(ring_ideal.PrimeIdealIdeal.Inst[Complex](), a.TermAs[RingOps[Complex]]("nf_integers(K)"))),
		)
		a.Iff()
		a.Forward(
			"a prime containing the product occurs in it",
			func(b *Argument, contained Fact) {
				Q, factorInP := b.ObtainAs[Set[Complex]](
					"a prime containing a product contains one of its factors Q",
					"∃Q:set(complex). v(Q) ≠ 0 ∧ Q ⊆ P",
					By(
						primeData,
						given,
						factorsIdeals,
						contained,
						ideal_factorization.IdealProductSubsetPrime.At(b.TermAs[RingOps[Complex]]("nf_integers(K)"), P, v)),
					Named("Q"),
				)
				factorMaximal := b.Have(
					"Q is a nonzero prime, so maximal",
					"maximal_ideal(nf_integers(K), Q)",
					By(given, factorInP, NonzeroPrimeMaximal.At(K, Q)),
				)
				same := b.Have(
					"Q ⊆ P with Q maximal and P proper forces P = Q",
					"P = Q",
					By(
						Normalized,
						primeData,
						factorInP,
						factorMaximal,
						ring_ideal.PrimeIdealIdeal.At(b.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
						ring_ideal.PrimeIdealProper.At(b.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
						ring_ideal.MaximalIdealMaximal.At(b.TermAs[RingOps[Complex]]("nf_integers(K)"), Q, P)),
				)
				b.Show(
					"so P is the factor Q, with v(P) ≠ 0",
					By(Normalized, same, factorInP))
			})
		a.Backward(
			"a product lies in each of its factors",
			func(b *Argument, occurs Fact) {
				b.Show(
					"P is a factor of the product",
					By(
						primeData,
						given,
						factorsIdeals,
						occurs,
						ideal_factorization.IdealExponentProductInFactor.At(
							b.TermAs[RingOps[Complex]]("nf_integers(K)"), v, P)))
			})
	}),
})}

// PrimeScalarFactorization — the principal ideal of a rational prime p factors
// into nonzero primes, the primes occurring being those above p: (p) is a
// nonzero ideal of the ring of integers, so it factors as a product at some v,
// and a prime P occurs in it exactly when P contains (p), that is p ∈ P.
var PrimeScalarFactorization = primeScalarFactorizationThm{family.Add(registry.ProofEntry{
	Name: "PrimeScalarFactorization",
	Key:  "prop_5df0c05b4a56aa84",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "∃v:(set(complex) → num). " +
			"    finite(fun_support(0, v)) ∧ " +
			"    (∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(K, P)) ∧ " +
			"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = " +
			"    ideal_exponent_product(nf_integers(K), v) ∧ " +
			"    fun_support(0, v) = nf_above(K, p)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], given Fact) {
		numberField := a.Have(
			"K is a number field",
			"number_field(K) ∧ field_on(K)",
			By(given, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
		)
		primeScalar := a.Have(
			"p is a nonzero integer of K",
			"complex_of_real(&p) ∈ nf_integers(K).carrier ∧ complex_of_real(&p) ≠ K.zero",
			ByArith(
				given,
				NaturalScalarInIntegers.At(K, p),
				HostOperations.At(K),
				complex_field.OfRealInjective.At(a.TermAs[Real]("&p"), a.TermAs[Real]("&0")),
				real_construction.OfNumEq.At(p, a.TermAs[Nat]("0")),
				nat_prime.PrimeAtLeastTwo.At(p)),
		)
		principalIdeal := a.Have(
			"(p) is the ideal spanned by p, and contains p",
			"image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = "+
				"ideal_span(nf_integers(K), {complex_of_real(&p)}) ∧ "+
				"ring_ideal(nf_integers(K), image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)) ∧ "+
				"complex_of_real(&p) ∈ image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)",
			By(given, primeScalar, IntegralPrincipalIdeal.At(K, a.TermAs[Complex]("complex_of_real(&p)"))),
		)
		principalNonzero := a.Have(
			"(p) is nonzero, since it contains p",
			"image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) ≠ {K.zero}",
			BySets(primeScalar, principalIdeal),
		)
		integralIdeal := a.Have(
			"(p) is an ideal of the ring of integers",
			"ring_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), "+
				"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier))",
			By(principalIdeal, NfIntegersDef.At(K)),
		)
		v, factorization := a.ObtainAs[Fun[Set[Complex], Nat]](
			"(p) is the product of nonzero primes with exponents v",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀P:set(complex). "+
				"        v(P) ≠ 0 ⇒ "+
				"        prime_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), P) ∧ "+
				"        P ≠ {K.zero}) ∧ "+
				"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = "+
				"    ideal_exponent_product(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), v)",
			By(
				numberField,
				integralIdeal,
				principalNonzero,
				number_ideals.NumberRingFactorization.At(
					K, a.TermAs[Set[Complex]]("image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)"))),
			Named("v"),
		)
		factorsPrime := a.Have(
			"the factors are primes of K",
			"∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(K, P)",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				occurs := b.Assume()
				prime := b.Have(
					"P is a nonzero prime of the ring of integers",
					"prime_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), P) ∧ P ≠ {K.zero}",
					By(occurs, factorization))
				b.Show(
					"which is a prime of K",
					By(Normalized, given, prime, NfIntegersDef.At(K), NfPrimeDef.At(K, P), HostOperations.At(K)))
			}))
		factors := a.Have(
			"(p) is the ideal product at v of primes of K",
			"finite(fun_support(0, v)) ∧ "+
				"(∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(K, P)) ∧ "+
				"image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = "+
				"ideal_exponent_product(nf_integers(K), v)",
			By(factorization, factorsPrime, NfIntegersDef.At(K)),
		)
		sameMembers := a.Have(
			"an ideal occurs in v exactly when it lies above p",
			"∀P:set(complex). P ∈ fun_support(0, v) ⇔ P ∈ nf_above(K, p)",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				principalContainment := b.Have(
					"a prime contains (p) exactly when it contains p",
					Statement{
						Hypotheses: []string{
							"nf_prime(K, P)",
						},
						Conclusion: "image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) ⊆ P ⇔ " +
							"complex_of_real(&p) ∈ P",
					},
					Derive(func(c *Argument) {
						prime := c.Assume()
						c.Iff()
						c.Forward(
							"(p) ⊆ P gives p ∈ P",
							func(d *Argument, contained Fact) {
								d.Show(
									"p lies in (p)",
									BySets(contained, principalIdeal))
							})
						c.Backward(
							"p ∈ P gives (p) ⊆ P",
							func(d *Argument, pInP Fact) {
								singleton := d.Have(
									"{p} ⊆ P",
									"{complex_of_real(&p)} ⊆ P",
									BySets(pInP))
								d.Show(
									"(p) is the least ideal containing p",
									By(
										prime,
										singleton,
										principalIdeal,
										NfPrimeDef.At(K, P),
										ring_ideal.PrimeIdealIdeal.At(d.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
										ring_ideal.SpanLeast.At(
											d.TermAs[RingOps[Complex]]("nf_integers(K)"), d.TermAs[Set[Complex]]("{complex_of_real(&p)}"), P),
									))
							})
					}),
				)
				factorCriterion := b.Have(
					"a prime contains the product exactly when it occurs in it",
					"nf_prime(K, P) ⇒ (image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) ⊆ P ⇔ v(P) ≠ 0)",
					By(given, factors, ExponentProductInPrime.At(K, v, P)),
				)
				occursPrime := b.Have(
					"an ideal occurring in v is a prime of K",
					"v(P) ≠ 0 ⇒ nf_prime(K, P)",
					By(factors))
				above := b.Have(
					"P lies above p exactly when it is a prime containing p",
					"P ∈ nf_above(K, p) ⇔ nf_prime(K, P) ∧ complex_of_real(&p) ∈ P",
					BySets(NfAboveDef.At(K, p)),
				)
				b.Show(
					"chain the three criteria",
					By(
						above,
						occursPrime,
						factorCriterion,
						principalContainment,
						functions.InFunSupport.At(b.TermAs[Nat]("0"), v, P),
					))
			}))
		a.Take(v)
		a.Show(
			"v factors (p) over the primes above p",
			By(
				factors,
				sameMembers,
				set_basic.Extension.At(
					a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"), a.TermAs[Set[Set[Complex]]]("nf_above(K, p)"))))
	}),
})}

// RamificationExponent — in the factorization of the principal ideal of p the
// exponent of each prime above p is its ramification index, which is positive:
// the factorization read in ℤ gives the exponents of (p), and the order of p at
// P, which defines the ramification index, is the exponent there.
var RamificationExponent = ramificationExponentThm{family.Add(registry.ProofEntry{
	Name: "RamificationExponent",
	Key:  "prop_a014bcc1de643f7c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num. ∀v:(set(complex) → num). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"finite(fun_support(0, v))",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
			"image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = " +
				"ideal_exponent_product(nf_integers(K), v)",
			"fun_support(0, v) = nf_above(K, p)",
			"P ∈ nf_above(K, p)",
		},
		Conclusion: "nf_e(K, P) = v(P) ∧ 0 < nf_e(K, P)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		p *Expr[Nat],
		v *Arrow[Set[Complex], Nat],
		given Fact,
		P *Expr[Set[Complex]],
		above Fact,
	) {
		dedekind := a.Unfolded(
			a.Have(
				"the integers of K form a Dedekind subring of K",
				"field_on(K) ∧ "+
					"dedekind_subring(K, nf_integers(K).carrier) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
				By(given, IntegersDedekind.At(K))),
			ideal_factorization.DedekindSubringDef)
		principal := a.TermAs[Set[Complex]]("image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)")
		factorsMaximal := a.Have(
			"the factors of (p) are nonzero maximal ideals",
			Statement{
				Binders: "∀Q:set(complex).",
				Hypotheses: []string{
					"v(Q) ≠ 0",
				},
				Conclusion: "maximal_ideal(restrict_ring(field_ring(K), nf_integers(K).carrier), Q) ∧ Q ≠ {K.zero}",
			},
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"a nonzero prime of the integers is maximal",
					By(
						given,
						occurs,
						NonzeroPrimeMaximal.At(K, Q),
						NfPrimeDef.At(K, Q),
						HostOperations.At(K),
						IntegerRingProjections.At(K),
						IntegersSubring.At(K)))
			}),
		)
		lifted := a.Have(
			"v read in ℤ is admissible, with fractional product (p)",
			"(λI:set(complex). int_of_num(v(I))) ∈ "+
				"maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
				"fractional_exponent_product(field_ring(K), nf_integers(K).carrier, λI:set(complex). v(I)) = "+
				"image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)",
			By(
				given,
				factorsMaximal,
				dedekind,
				IntegersSubring.At(K),
				ideal_factorization.NaturalExponentLift.At(K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), v)),
		)
		realized := a.Have(
			"(p) is the product at a maximal exponent vector of the integers as the restricted ring",
			"∃w:((complex → bool) → int). "+
				"    w ∈ maximal_exponent_vectors(restrict_ring(field_ring(K), nf_integers(K).carrier)) ∧ "+
				"    fractional_exponent_product(field_ring(K), nf_integers(K).carrier, w) = "+
				"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)",
			By(lifted),
		)
		exponents := a.Have(
			"so the exponents of (p) are v read in ℤ",
			"fractional_exponents(field_ring(K), "+
				"    nf_integers(K).carrier, "+
				"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier)) = "+
				"λI:set(complex). int_of_num(v(I))",
			By(
				given,
				realized,
				lifted,
				dedekind,
				ideal_factorization.FractionalExponentsRead.At(
					K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), principal)),
		)
		prime := a.Have(
			"P is a prime of K",
			"nf_prime(K, P)",
			BySets(above, NfAboveDef.At(K, p)))
		below := a.Have(
			"the prime below P is p",
			"nf_below(K, P) = p",
			By(above, given, prime, ResidueDegree.At(K, P)))
		order := a.Have(
			"the order of p at P is v(P)",
			"nf_order(K, P, &p) = v(P)",
			By(exponents, NfOrderDef.At(K, P, a.TermAs[Complex]("complex_of_real(&p)"))),
		)
		ramification := a.Have(
			"the ramification index is the order of p at P",
			"nf_e(K, P) = v(P)",
			By(Normalized, order, below, NfEDef.At(K, P), int_embed.OfNumRetract.At(v.Apply(P))),
		)
		occurs := a.Have(
			"P occurs in v",
			"P ∈ fun_support(0, v)",
			By(Normalized, above, given))
		a.Show(
			"so the index is v(P), which is positive",
			ByArith(occurs, ramification, functions.InFunSupport.At(a.TermAs[Nat]("0"), v, P)))
	}),
})}

// PositiveRamification — a nonzero prime has positive ramification index: it
// occurs in the factorization of the prime p below it.
var PositiveRamification = positiveRamificationThm{family.Add(registry.ProofEntry{
	Name: "PositiveRamification",
	Key:  "prop_349d3fe6030bdd29",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "0 < nf_e(K, P)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		given Fact,
	) {
		primeBelowAndAbove := GroupPremises(given, ResidueDegree.At(K, P))
		v, primeScalarFactors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"(p) factors with exponents v over the primes above p",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    image(K.mul(complex_of_real(&nf_below(K, P))), nf_integers(K).carrier) = "+
				"    ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    fun_support(0, v) = nf_above(K, nf_below(K, P))",
			By(primeBelowAndAbove, given, PrimeScalarFactorization.At(K, a.TermAs[Nat]("nf_below(K, P)"))),
			Named("v"),
		)
		a.Show(
			"the ramification index of P is its positive exponent in (p)",
			By(
				primeBelowAndAbove,
				given,
				primeScalarFactors,
				RamificationExponent.At(K, a.TermAs[Nat]("nf_below(K, P)"), v, P)))
	}),
})}

// RationalPrimeOrder — the order at a nonzero prime P of the rational prime p
// below it is the ramification index e(P): p is a nonzero integer of K, so its
// order at P is nonnegative, and e(P) is that order read in ℕ.
var RationalPrimeOrder = rationalPrimeOrderThm{family.Add(registry.ProofEntry{
	Name: "RationalPrimeOrder",
	Key:  "prop_fda0c2d6682bed25",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "nf_order(K, P, &nf_below(K, P)) = &nf_e(K, P)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		given Fact,
	) {
		p := a.TermAs[Nat]("nf_below(K, P)")
		nonnegative := a.Have(
			"p is a nonzero integer of K, so of nonnegative order at P",
			"0 ≤ nf_order(K, P, &nf_below(K, P))",
			ByArith(
				given,
				FinitePlaceData.At(K, P),
				IntegralOrder.At(K, P, a.TermAs[Complex]("complex_of_real(&nf_below(K, P))")),
				NaturalScalarInIntegers.At(K, p),
				HostOperations.At(K),
				nat_prime.PrimeAtLeastTwo.At(p)))
		a.Show(
			"e(P) is that order read in ℕ",
			By(
				nonnegative,
				NfEDef.At(K, P),
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(K, P, &nf_below(K, P))"))))
	}),
})}

func restrictCommutativeMonoidSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀C D:set(A). ∀op:(A → A → A). ∀e:A.",
		Hypotheses: []string{
			"comm_monoid_on(C, op, e)",
			"D ⊆ C",
			"e ∈ D",
			"∀x y:A. x ∈ D ∧ y ∈ D ⇒ op(x, y) ∈ D",
		},
		Conclusion: "comm_monoid_on(D, op, e)",
	},
		func(a *Argument, C, D *Expr[Set[A]], op *Arrow2[A, A, A], e *Expr[A], given Fact) {
			membership := a.Have(
				"D ⊆ C, pointwise",
				"∀x:A. x ∈ D ⇒ x ∈ C",
				BySets(given))
			a.Show(
				"the laws of C hold on D, which is closed and holds e",
				By(given, membership, comm_monoid.CommMonoidOn.At(D, op, e), comm_monoid.CommMonoidOn.At(C, op, e)))

		})
}

// IntegralIdealMonoid — the nonzero ideals of the integers form a commutative
// monoid under ideal multiplication, and the norm is multiplicative on it with
// the unit ideal of norm 1.
var IntegralIdealMonoid = integralIdealMonoidThm{family.Add(registry.ProofEntry{
	Name: "IntegralIdealMonoid",
	Key:  "prop_ef6ddb89cfc9ca90",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "comm_monoid_on( " +
			"    {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}, " +
			"    ideal_mul(nf_integers(K)), " +
			"    nf_integers(K).carrier) ∧ " +
			"number_ideal_norm(field_ring(K), nf_integers(K).carrier) = 1 ∧ " +
			"(∀I J:set(complex). " +
			"    ring_ideal(nf_integers(K), I) ∧ " +
			"    I ≠ {nf_integers(K).zero} ∧ " +
			"    ring_ideal(nf_integers(K), J) ∧ " +
			"    J ≠ {nf_integers(K).zero} ⇒ " +
			"    number_ideal_norm(field_ring(K), ideal_mul(nf_integers(K), I, J)) = " +
			"    number_ideal_norm(field_ring(K), I) * number_ideal_norm(field_ring(K), J))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		restrictCommutativeMonoid := restrictCommutativeMonoidSection(ctx)
		return ctx.Theorem(headline, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			integerSubringData := a.Have(
				"K is a number field and its integers a subring, carrying the restricted ring",
				"field_on(K) ∧ "+
					"number_field(K) ∧ "+
					"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
				Cite(IntegersSubring),
			)
			integerRing := GroupPremises(host, IntegersCommRing.At(K))
			unitNonzero := a.Have(
				"the unit ideal is nonzero, since 1 ≠ 0",
				"nf_integers(K).carrier ≠ {nf_integers(K).zero}",
				BySets(
					integerSubringData,
					integerRing,
					comm_ring.OneIn.At(a.TermAs[RingOps[Complex]]("nf_integers(K)")),
					field.OneNotZeroOn.At(K),
				),
			)
			unitIdeal := a.Have(
				"the integers are an ideal of themselves",
				"ring_ideal(nf_integers(K), nf_integers(K).carrier)",
				By(integerRing, ring_ideal.CarrierIdeal.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"))),
			)
			unitNorm := a.Have(
				"the unit ideal has norm 1",
				"number_ideal_norm(field_ring(K), nf_integers(K).carrier) = 1",
				By(
					integerSubringData,
					unitIdeal,
					unitNonzero,
					ideal_norm.IdealNormPositive.At(K, a.TermAs[Set[Complex]]("nf_integers(K).carrier")),
					IntegerRingProjections.At(K),
				),
			)
			unitInNonzeroIdeals := a.Have(
				"the unit ideal is a nonzero ideal",
				"nf_integers(K).carrier ∈ "+
					"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				BySets(unitIdeal, unitNonzero),
			)
			nonzeroSubset := a.Have(
				"the nonzero ideals are ideals",
				"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}} ⊆ "+
					"{I:set(complex) | ring_ideal(nf_integers(K), I)}",
				BySets(),
			)
			closedNonzeroIdeals := a.Have(
				"a product of nonzero ideals is a nonzero ideal, with norm the product of the norms",
				Statement{
					Binders: "∀I J:set(complex).",
					Hypotheses: []string{
						"I ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
						"J ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
					},
					Conclusion: "ideal_mul(nf_integers(K), I, J) ∈ " +
						"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}} ∧ " +
						"number_ideal_norm(field_ring(K), ideal_mul(nf_integers(K), I, J)) = " +
						"number_ideal_norm(field_ring(K), I) * number_ideal_norm(field_ring(K), J)",
				},
				Derive(func(a *Argument) {
					I := a.FixAs[Set[Complex]]("I")
					J := a.FixAs[Set[Complex]]("J")
					nonzeroIdealFactors := a.Assume()
					idealFactorData := a.Have(
						"I and J are nonzero ideals",
						"ring_ideal(nf_integers(K), I) ∧ "+
							"I ≠ {nf_integers(K).zero} ∧ "+
							"ring_ideal(nf_integers(K), J) ∧ "+
							"J ≠ {nf_integers(K).zero}",
						BySets(nonzeroIdealFactors),
					)
					factorsInvertible := a.Have(
						"I and J are invertible",
						"invertible_fractional(field_ring(K), nf_integers(K).carrier, I) ∧ "+
							"invertible_fractional(field_ring(K), nf_integers(K).carrier, J)",
						By(host, idealFactorData, NonzeroIdealInvertible.At(K, I), NonzeroIdealInvertible.At(K, J)),
					)
					sameIdealMultiplication := a.Have(
						"IJ is the same product as fractional ideals",
						"ideal_mul(nf_integers(K), I, J) = fractional_mul(field_ring(K), nf_integers(K).carrier, I, J)",
						By(
							integerSubringData,
							idealFactorData,
							ideal_factorization.IntegralMulAsFractional.At(
								K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), I, J),
						),
					)
					productIntegralInvertible := a.Have(
						"IJ is an ideal, and invertible as a product of invertible ideals",
						"ring_ideal(nf_integers(K), fractional_mul(field_ring(K), nf_integers(K).carrier, I, J)) ∧ "+
							"invertible_fractional(field_ring(K), "+
							"    nf_integers(K).carrier, "+
							"    fractional_mul(field_ring(K), nf_integers(K).carrier, I, J))",
						By(
							integerSubringData,
							idealFactorData,
							factorsInvertible,
							ideal_factorization.IntegralFractionalProduct.At(
								K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), I, J),
							fractional_ideal.InvertibleProduct.At(K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), I, J),
						),
					)
					productNotZero := a.Have(
						"an invertible ideal is nonzero",
						"¬(fractional_mul(field_ring(K), nf_integers(K).carrier, I, J) ⊆ {K.zero})",
						By(
							productIntegralInvertible,
							integerSubringData,
							fractional_ideal.InvertibleFractionalNonzero.At(
								K,
								a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
								a.TermAs[Set[Complex]]("fractional_mul(field_ring(K), nf_integers(K).carrier, I, J)"))),
					)
					productInNonzeroCarrier := a.Have(
						"so IJ is a nonzero ideal",
						"ideal_mul(nf_integers(K), I, J) ∈ "+
							"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
						BySets(sameIdealMultiplication, productIntegralInvertible, productNotZero),
					)
					a.Show(
						"and the norm is multiplicative on ideals",
						By(
							sameIdealMultiplication,
							productInNonzeroCarrier,
							integerSubringData,
							idealFactorData,
							ideal_norm.IdealNormMultiplicative.At(K, I, J),
							IntegerRingProjections.At(K),
						))
				}),
			)
			idealProductNorm := a.Have(
				"the nonzero ideals are closed under multiplication",
				Statement{
					Binders: "∀I J:set(complex).",
					Hypotheses: []string{
						"I ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
						"J ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
					},
					Conclusion: "ideal_mul(nf_integers(K), I, J) ∈ " +
						"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				},
				By(closedNonzeroIdeals),
			)
			nonzeroIdealMonoid := a.Have(
				"so they form a submonoid, itself a commutative monoid",
				"comm_monoid_on({I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}, "+
					"    ideal_mul(nf_integers(K)), "+
					"    nf_integers(K).carrier)",
				By(
					integerRing,
					ring_ideal.IdealsCommMonoid.At(a.TermAs[RingOps[Complex]]("nf_integers(K)")),
					unitInNonzeroIdeals,
					nonzeroSubset,
					idealProductNorm,
					At(
						ctx.AtTypeVars(restrictCommutativeMonoid, TypeBinder.BindA[Set[Complex]]()),
						a.TermAs[Set[Set[Complex]]]("{I:set(complex) | ring_ideal(nf_integers(K), I)}"),
						a.TermAs[Set[Set[Complex]]](
							"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}"),
						a.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
			)
			normOnNonzeroIdeals := a.Have(
				"the norm is multiplicative on nonzero ideals",
				Statement{
					Binders: "∀I J:set(complex).",
					Hypotheses: []string{
						"ring_ideal(nf_integers(K), I)",
						"I ≠ {nf_integers(K).zero}",
						"ring_ideal(nf_integers(K), J)",
						"J ≠ {nf_integers(K).zero}",
					},
					Conclusion: "number_ideal_norm(field_ring(K), ideal_mul(nf_integers(K), I, J)) = " +
						"number_ideal_norm(field_ring(K), I) * number_ideal_norm(field_ring(K), J)",
				},
				Derive(func(a *Argument) {
					a.FixAs[Set[Complex]]("I")
					a.FixAs[Set[Complex]]("J")
					nonzeroIdealFactors := a.Assume()
					a.Show(
						"the product of nonzero ideals has the product norm",
						By(nonzeroIdealFactors, closedNonzeroIdeals))
				}),
			)
			a.Show(
				"the monoid, the unit norm and multiplicativity",
				By(nonzeroIdealMonoid, unitNorm, normOnNonzeroIdeals))

		})
	}),
})}

func naturalProductPowerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀p n:num. monoid_pow(λx:num. λy:num. x * y, 1, p, n) = p ^ n",
		func(a *Argument, p, n *Expr[Nat]) {
			a.Show(
				"by induction on n",
				ctx.InductStep(n,
					Case(
						"both sides are 1 at n = 0",
						Simp(Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)),
						Basic(),
					),
					Case(
						"one more factor of p on each side",
						Given(func(a *Argument, inductionHypothesis Fact) {
							a.Do(Simp(Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)))
							a.Show(
								"the induction hypothesis",
								By(Normalized, inductionHypothesis))
						}),
					),
				))

		})
}

// IdealProductNorm — the norm of a finite product of nonzero ideals is the
// product of their norms.
var IdealProductNorm = idealProductNormThm{family.Add(registry.ProofEntry{
	Name: "IdealProductNorm",
	Key:  "prop_37fc6a82ba2c3c98",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀s:set(A). ∀F:(A → set(complex)).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite(s)",
			"∀x:A. x ∈ s ⇒ ring_ideal(nf_integers(K), F(x)) ∧ F(x) ≠ {nf_integers(K).zero}",
		},
		Conclusion: "number_ideal_norm(field_ring(K), " +
			"    module_sum(ideal_mul(nf_integers(K)), nf_integers(K).carrier, s, F)) = " +
			"module_sum(λm:num. λn:num. m * n, 1, s, λx:A. number_ideal_norm(field_ring(K), F(x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		s *Expr[Set[A]],
		F *Arrow2[A, Complex, Bool],
		given Fact,
	) {
		monoidAndNorm := GroupPremises(given, IntegralIdealMonoid.At(K))
		normPreservesProduct := a.Have(
			"the norm is a monoid homomorphism on nonzero ideals",
			Statement{
				Binders: "∀I J:set(complex).",
				Hypotheses: []string{
					"I ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
					"J ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				},
				Conclusion: "number_ideal_norm(field_ring(K), ideal_mul(nf_integers(K), I, J)) = " +
					"number_ideal_norm(field_ring(K), I) * number_ideal_norm(field_ring(K), J)",
			},
			Derive(func(a *Argument) {
				a.FixAs[Set[Complex]]("I")
				a.FixAs[Set[Complex]]("J")
				nonzeroIdealFactors := a.Assume()
				a.Show(
					"the norm of IJ is the product of the norms",
					By(nonzeroIdealFactors, monoidAndNorm))
			}),
		)
		a.Show(
			"a monoid homomorphism carries finite products to finite products",
			By(
				given,
				monoidAndNorm,
				normPreservesProduct,
				finite_sum.ModuleSumMonoidHomomorphism.At(
					a.TermAs[Set[Set[Complex]]](
						"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}"),
					a.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
					a.TermAs[Op[Nat]]("λm:num. λn:num. m * n"),
					a.TermAs[Nat]("1"),
					a.TermAs[Fun[Set[Complex], Nat]]("λI:set(complex). number_ideal_norm(field_ring(K), I)"),
					s,
					F)))
	}),
})}

// IdealPowerNorm — a power of a nonzero ideal is a nonzero ideal whose norm is
// the power of the norm.
var IdealPowerNorm = idealPowerNormThm{family.Add(registry.ProofEntry{
	Name: "IdealPowerNorm",
	Key:  "prop_b6bde5532136deda",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {nf_integers(K).zero}",
		},
		Conclusion: "ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), I, n)) ∧ " +
			"ideal_pow(nf_integers(K), I, n) ≠ {nf_integers(K).zero} ∧ " +
			"number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), I, n)) = " +
			"number_ideal_norm(field_ring(K), I) ^ n",
	}, func(ctx *Script, headline string) *GoalStackNode {
		naturalProductPower := naturalProductPowerSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			I *Expr[Set[Complex]],
			n *Expr[Nat],
			given Fact,
		) {
			baseInCarrier := a.Have(
				"I is a nonzero ideal",
				"I ∈ {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				BySets(given),
			)
			nonzeroIdealMonoid := GroupPremises(given, IntegralIdealMonoid.At(K))
			powerInCarrier := a.Have(
				"so the power Iⁿ is a nonzero ideal",
				"ideal_pow(nf_integers(K), I, n) ∈ "+
					"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				By(
					nonzeroIdealMonoid,
					baseInCarrier,
					ring_ideal.IdealPowDef.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), I, n),
					comm_monoid.PowIn.At(
						a.TermAs[Set[Set[Complex]]](
							"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}"),
						a.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						I,
						n),
				),
			)
			constantProductIndices := a.Have(
				"{j | j < n} is finite with n elements",
				"finite({j:num | j < n}) ∧ card({j:num | j < n}) = n",
				By(num_segment.FiniteBelowStrict.At(n), num_segment.CardBelowStrict.At(n)),
			)
			powerAsProduct := a.Have(
				"Iⁿ is the product of n copies of I",
				"module_sum(ideal_mul(nf_integers(K)), nf_integers(K).carrier, {j:num | j < n}, λj:num. I) = "+
					"ideal_pow(nf_integers(K), I, n)",
				By(
					baseInCarrier,
					nonzeroIdealMonoid,
					constantProductIndices,
					finite_sum.ModuleSumConstant.At(
						a.TermAs[Set[Set[Complex]]](
							"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}"),
						a.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						I),
					ring_ideal.IdealPowDef.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), I, n),
				),
			)
			normOfPowerAsProduct := a.Have(
				"the norm of the product is the product of the norms",
				"number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), I, n)) = "+
					"module_sum(λm:num. λp:num. m * p, "+
					"    1, "+
					"    {j:num | j < n}, "+
					"    λj:num. number_ideal_norm(field_ring(K), I))",
				By(
					given,
					constantProductIndices,
					powerAsProduct,
					IdealProductNorm.At(
						K, a.TermAs[Set[Nat]]("{j:num | j < n}"), a.TermAs[Fun2[Nat, Complex, Bool]]("λj:num. I")),
				),
			)
			constantNormPower := a.Have(
				"n copies of N(I) multiply to N(I)ⁿ",
				"module_sum(λm:num. λp:num. m * p, "+
					"    1, "+
					"    {j:num | j < n}, "+
					"    λj:num. number_ideal_norm(field_ring(K), I)) = "+
					"number_ideal_norm(field_ring(K), I) ^ n",
				By(
					constantProductIndices,
					nat_product.CommMonoidNatMul,
					comm_monoid.CommMonoidOnUniverse.At(a.TermAs[Op[Nat]]("λm:num. λp:num. m * p"), a.TermAs[Nat]("1")),
					finite_sum.ModuleSumConstant.At(
						a.TermAs[Set[Nat]]("𝕌"),
						a.TermAs[Op[Nat]]("λm:num. λp:num. m * p"),
						a.TermAs[Nat]("1"),
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						a.TermAs[Nat]("number_ideal_norm(field_ring(K), I)")),
					At(naturalProductPower, a.TermAs[Nat]("number_ideal_norm(field_ring(K), I)"), n),
					set_basic.InUniv,
				),
			)
			a.Show(
				"so Iⁿ is a nonzero ideal of norm N(I)ⁿ",
				By(powerInCarrier, normOfPowerAsProduct, constantNormPower))

		})
	}),
})}

// IdealFactorizationNorm — the norm of a finite exponent product of nonzero
// ideals is the product of the norms raised to the exponents: the norm is
// multiplicative on nonzero ideals, and N(Iⁿ) = N(I)ⁿ.
var IdealFactorizationNorm = idealFactorizationNormThm{family.Add(registry.ProofEntry{
	Name: "IdealFactorizationNorm",
	Key:  "prop_c89f52ca8fe4ce09",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀v:(set(complex) → num).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite(fun_support(0, v))",
			"∀I:set(complex). v(I) ≠ 0 ⇒ ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}",
		},
		Conclusion: "number_ideal_norm(field_ring(K), ideal_exponent_product(nf_integers(K), v)) = " +
			"module_sum(λm:num. λn:num. m * n, " +
			"    1, " +
			"    fun_support(0, v), " +
			"    λI:set(complex). number_ideal_norm(field_ring(K), I) ^ v(I))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			v *Arrow[Set[Complex], Nat],
			given Fact,
		) {
			nonzeroIdealMonoid := GroupPremises(given, IntegralIdealMonoid.At(K))
			nonzeroIdeals := a.TermAs[Set[Set[Complex]]](
				"{I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}")
			powersInMonoid := a.Have(
				"every power I^v(I) is a nonzero ideal",
				"∀I:set(complex). "+
					"    ideal_pow(nf_integers(K), I, v(I)) ∈ "+
					"    {I:set(complex) | ring_ideal(nf_integers(K), I) ∧ I ≠ {nf_integers(K).zero}}",
				Derive(func(b *Argument) {
					I := b.FixAs[Set[Complex]]("I")
					b.Cases(b.TermAs[Bool]("v(I) = 0"))
					b.When(
						"at exponent 0 the power is the unit ideal",
						func(c *Argument, zero Fact) {
							unit := c.Have(
								"I⁰ is the integers",
								"ideal_pow(nf_integers(K), I, v(I)) = nf_integers(K).carrier",
								By(
									Normalized,
									zero,
									ring_ideal.IdealPowDef.At(c.TermAs[RingOps[Complex]]("nf_integers(K)"), I, c.TermAs[Nat]("v(I)")),
									comm_monoid.MonoidPowDef))
							c.Show(
								"the unit of the monoid is in it",
								By(
									nonzeroIdealMonoid,
									unit,
									comm_monoid.IdentityIn.At(
										nonzeroIdeals,
										c.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
										c.TermAs[Set[Complex]]("nf_integers(K).carrier"))))
						})
					b.Otherwise(
						"at a nonzero exponent I is a nonzero ideal, and so is its power",
						func(c *Argument, nonzero Fact) {
							power := c.Have(
								"I^v(I) is a nonzero ideal",
								"ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), I, v(I))) ∧ "+
									"ideal_pow(nf_integers(K), I, v(I)) ≠ {nf_integers(K).zero}",
								By(given, nonzero, IdealPowerNorm.At(K, I, c.TermAs[Nat]("v(I)"))))
							c.Show(
								"so it lies in the monoid",
								BySets(power))
						})
				}),
			)
			factorizationAsProduct := a.Have(
				"the ideal product at v is the finite product of the powers over the support",
				"ideal_exponent_product(nf_integers(K), v) = "+
					"module_sum(ideal_mul(nf_integers(K)), "+
					"    nf_integers(K).carrier, "+
					"    fun_support(0, v), "+
					"    λI:set(complex). ideal_pow(nf_integers(K), I, v(I)))",
				By(
					given,
					nonzeroIdealMonoid,
					powersInMonoid,
					ideal_factorization.IdealExponentProductDef.At(a.TermAs[RingOps[Complex]]("nf_integers(K)"), v),
					finite_sum.ModuleSumAsFold.At(
						nonzeroIdeals,
						a.TermAs[Fun3[Set[Complex], Set[Complex], Complex, Bool]]("ideal_mul(nf_integers(K))"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
						a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"),
						a.TermAs[Fun2[Set[Complex], Complex, Bool]](
							"λI:set(complex). ideal_pow(nf_integers(K), I, v(I))")),
				),
			)
			normOfFactorizationAsProduct := a.Have(
				"the norm of the product is the product of the norms of the powers",
				"number_ideal_norm(field_ring(K), ideal_exponent_product(nf_integers(K), v)) = "+
					"module_sum(λm:num. λn:num. m * n, "+
					"    1, "+
					"    fun_support(0, v), "+
					"    λI:set(complex). number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), I, v(I))))",
				By(
					given,
					factorizationAsProduct,
					powersInMonoid,
					IdealProductNorm.At(
						K,
						a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"),
						a.TermAs[Fun2[Set[Complex], Complex, Bool]]("λI:set(complex). ideal_pow(nf_integers(K), I, v(I))")),
				),
			)
			normOfFactorsAsPowers := a.Have(
				"N(I^v(I)) = N(I)^v(I) on the support",
				Statement{
					Binders: "∀I:set(complex).",
					Hypotheses: []string{
						"I ∈ fun_support(0, v)",
					},
					Conclusion: "number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), I, v(I))) = " +
						"number_ideal_norm(field_ring(K), I) ^ v(I)",
				},
				Derive(func(a *Argument) {
					I := a.FixAs[Set[Complex]]("I")
					idealInSupport := a.Assume()
					a.Show(
						"the norm of a power is the power of the norm",
						By(
							given,
							idealInSupport,
							functions.InFunSupport.At(a.TermAs[Nat]("0"), v, I),
							IdealPowerNorm.At(K, I, a.TermAs[Nat]("v(I)"))))
				}),
			)
			a.Show(
				"replace each norm of a power by the power of the norm",
				By(
					normOfFactorizationAsProduct,
					normOfFactorsAsPowers,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[Nat]]("λm:num. λn:num. m * n"),
						a.TermAs[Nat]("1"),
						a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"),
						a.TermAs[Fun[Set[Complex], Nat]](
							"λI:set(complex). number_ideal_norm(field_ring(K), ideal_pow(nf_integers(K), I, v(I)))"),
						a.TermAs[Fun[Set[Complex], Nat]]("λI:set(complex). number_ideal_norm(field_ring(K), I) ^ v(I)")),
				))

		}),
})}

func sumOfPrimePowersSection(
	ctx *Script,
	naturalProductPower *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀s:set(A). ∀p:num. ∀g:(A → num).",
		Hypotheses: []string{
			"finite(s)",
		},
		Conclusion: "module_sum(λx:num. λy:num. x * y, 1, s, λi:A. p ^ g(i)) = p ^ sum(s, g)",
	},
		func(a *Argument, s *Expr[Set[A]], p *Expr[Nat], g *Arrow[A, Nat], given Fact) {
			exponentSumProduct := a.Have(
				"p^(Σ g) is the product of the p^g(i), as monoid powers",
				"monoid_pow(λx:num. λy:num. x * y, 1, p, sum(s, g)) = "+
					"module_sum(λx:num. λy:num. x * y, 1, s, λi:A. monoid_pow(λx:num. λy:num. x * y, 1, p, g(i)))",
				By(
					given,
					nat_product.CommMonoidNatMul,
					comm_monoid.CommMonoidOnUniverse.At(a.TermAs[Op[Nat]]("λx:num. λy:num. x * y"), a.TermAs[Nat]("1")),
					finite_sum.PowNatSum.At(
						a.TermAs[Set[Nat]]("𝕌"), a.TermAs[Op[Nat]]("λx:num. λy:num. x * y"), a.TermAs[Nat]("1"), p, s, g),
					set_basic.InUniv),
			)
			a.Show(
				"so the product of the p^g(i) is p^(Σ g)",
				By(
					exponentSumProduct,
					At(naturalProductPower, p),
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[Nat]]("λx:num. λy:num. x * y"),
						a.TermAs[Nat]("1"),
						s,
						a.TermAs[Fun[A, Nat]]("λi:A. monoid_pow(λx:num. λy:num. x * y, 1, p, g(i))"),
						a.TermAs[Fun[A, Nat]]("λi:A. p ^ g(i)")),
					At(naturalProductPower, p, a.TermAs[Nat]("sum(s, g)")),
				))

		})
}

// PrimeDegreeSum — above a rational prime p there are finitely many primes and
// Σ e·f over them is the degree: compare the norm p^d of (p) with the norm of
// its factorization.
var PrimeDegreeSum = primeDegreeSumThm{family.Add(registry.ProofEntry{
	Name: "PrimeDegreeSum",
	Key:  "prop_18e3e043d5e4a1d6",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "finite(nf_above(K, p)) ∧ Σ_{P∈nf_above(K, p)} nf_e(K, P) * nf_f(K, P) = nf_degree(K)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		injectivePrimePowers := injectivePrimePowersSection(ctx)
		naturalProductPower := naturalProductPowerSection(ctx)
		sumOfPrimePowers := sumOfPrimePowersSection(ctx, naturalProductPower)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			given Fact,
		) {
			v, primeScalarFactorization := a.ObtainAs[Fun[Set[Complex], Nat]](
				"(p) factors with exponents v over the primes above p",
				"∃v:(set(complex) → num). "+
					"    finite(fun_support(0, v)) ∧ "+
					"    (∀P:set(complex). v(P) ≠ 0 ⇒ nf_prime(K, P)) ∧ "+
					"    image(K.mul(complex_of_real(&p)), nf_integers(K).carrier) = "+
					"    ideal_exponent_product(nf_integers(K), v) ∧ "+
					"    fun_support(0, v) = nf_above(K, p)",
				Cite(PrimeScalarFactorization),
				Named("v"),
			)
			finitePrimeFibre := a.Have(
				"the primes above p are the support of v, hence finitely many",
				"finite(nf_above(K, p))",
				By(Normalized, primeScalarFactorization),
			)
			exponentsAreRamification := a.Have(
				"the exponent of each prime above p is its ramification index",
				"∀P:set(complex). P ∈ nf_above(K, p) ⇒ nf_e(K, P) = v(P) ∧ 0 < nf_e(K, P)",
				By(primeScalarFactorization, given, At(RamificationExponent, K, p, v)),
			)
			integerZero := a.Have(
				"the zero of the integers is 0",
				"nf_integers(K).zero = complex_of_real(&0)",
				By(given, IntegerRingProjections.At(K), HostOperations.At(K)))
			supportNonzeroIdeals := a.Have(
				"the factors of (p) are nonzero ideals",
				"∀P:set(complex). v(P) ≠ 0 ⇒ ring_ideal(nf_integers(K), P) ∧ P ≠ {nf_integers(K).zero}",
				Derive(func(b *Argument) {
					P := b.FixAs[Set[Complex]]("P")
					inSupport := b.Assume()
					primeData := b.Have(
						"P is a prime of K, so a nonzero prime ideal",
						"prime_ideal(nf_integers(K), P) ∧ P ≠ {complex_of_real(&0)}",
						By(primeScalarFactorization, inSupport, NfPrimeDef.At(K, P)))
					b.Show(
						"a prime ideal is an ideal",
						By(
							Normalized,
							primeData,
							integerZero,
							ring_ideal.PrimeIdealIdeal.At(b.TermAs[RingOps[Complex]]("nf_integers(K)"), P),
						))
				}))

			principalNormFromFactors := a.Have(
				"N((p)) = p^d is the product of the N(P)^v(P)",
				"p ^ nf_degree(K) = "+
					"module_sum(λm:num. λn:num. m * n, "+
					"    1, "+
					"    nf_above(K, p), "+
					"    λP:set(complex). number_ideal_norm(field_ring(K), P) ^ v(P))",
				By(
					primeScalarFactorization,
					given,
					supportNonzeroIdeals,
					IdealFactorizationNorm.At(K, v),
					PrimeScalarNorm.At(K, p),
				),
			)
			primePowerContributions := a.Have(
				"each prime above p contributes N(P)^v(P) = p^(e·f)",
				Statement{
					Binders: "∀P:set(complex).",
					Hypotheses: []string{
						"P ∈ nf_above(K, p)",
					},
					Conclusion: "number_ideal_norm(field_ring(K), P) ^ v(P) = p ^ (nf_e(K, P) * nf_f(K, P))",
				},
				Derive(func(a *Argument) {
					P := a.FixAs[Set[Complex]]("P")
					primeInFibre := a.Assume()
					fibrePrime := a.Have(
						"P is a prime of K",
						"nf_prime(K, P)",
						BySets(primeInFibre, NfAboveDef.At(K, p)),
					)
					residueNorm := a.Have(
						"P lies above p and has norm p^f",
						"nf_below(K, P) = p ∧ number_ideal_norm(field_ring(K), P) = p ^ nf_f(K, P)",
						By(Normalized, primeInFibre, given, fibrePrime, ResidueDegree.At(K, P)),
					)
					a.Show(
						"(p^f)^e = p^(e·f)",
						By(
							Normalized,
							residueNorm,
							primeInFibre,
							exponentsAreRamification.At(P),
							nat_arith.PowPow.At(p, a.TermAs[Nat]("nf_f(K, P)"), a.TermAs[Nat]("nf_e(K, P)")),
							nat_arith.MulSym.At(a.TermAs[Nat]("nf_f(K, P)"), a.TermAs[Nat]("nf_e(K, P)"))))
				}),
			)
			equalPrimePowers := a.Have(
				"so p^d = p^(Σ e·f)",
				"p ^ nf_degree(K) = p ^ Σ_{P∈nf_above(K, p)} nf_e(K, P) * nf_f(K, P)",
				By(
					finitePrimeFibre,
					principalNormFromFactors,
					primePowerContributions,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[Nat]]("λm:num. λn:num. m * n"),
						a.TermAs[Nat]("1"),
						a.TermAs[Set[Set[Complex]]]("nf_above(K, p)"),
						a.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). number_ideal_norm(field_ring(K), P) ^ v(P)"),
						a.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). p ^ (nf_e(K, P) * nf_f(K, P))")),
					At(
						ctx.AtTypeVars(sumOfPrimePowers, TypeBinder.BindA[Set[Complex]]()),
						a.TermAs[Set[Set[Complex]]]("nf_above(K, p)"),
						p,
						a.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). nf_e(K, P) * nf_f(K, P)")),
				),
			)
			a.Show(
				"powers of p are injective in the exponent, so d = Σ e·f",
				By(
					given,
					finitePrimeFibre,
					equalPrimePowers,
					At(injectivePrimePowers, p,
						a.TermAs[Nat]("nf_degree(K)"),
						a.TermAs[Nat]("Σ_{P∈nf_above(K, p)} nf_e(K, P) * nf_f(K, P)")),
				))

		})
	}),
})}

// PrimesAboveNonempty — some prime of K lies above every rational prime p: the
// local degrees e·f of the primes above p sum to the degree of K, which is
// positive, while a sum over no primes is zero.
var PrimesAboveNonempty = primesAboveNonemptyThm{family.Add(registry.ProofEntry{
	Name: "PrimesAboveNonempty",
	Key:  "prop_94630ed20ba170a2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "nf_above(K, p) ≠ ∅",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], given Fact) {
		empty := a.SupposeNot()
		a.Show(
			"over no primes the sum e·f would be zero, not the positive degree",
			ByArith(
				given,
				PrimeDegreeSum.At(K, p),
				DegreePositive.At(K),
				a.Have(
					"the sum over the empty set is zero",
					"Σ_{P∈nf_above(K, p)} nf_e(K, P) * nf_f(K, P) = 0",
					By(empty, nat_sum.Clauses))))
	}),
})}
