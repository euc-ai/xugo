// host.go — the host field: it is ℂ restricted to its carrier, so its
// operations are ℂ's and its elements are algebraic numbers; its integers form
// a ring whose fraction field it is, the rationals and integers sit inside it,
// and its degree is positive.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// HostInclusion — the inclusion of a host into ℂ is a ring homomorphism: the
// host is a subfield of the complex field and a subfield inclusion is a
// homomorphism.
var HostInclusion = hostInclusionThm{family.Add(registry.ProofEntry{
	Name: "HostInclusion",
	Key:  "prop_6057e7a484dc5a77",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "ring_homomorphism(field_ring(K), field_ring(complex_field_ops), λx:complex. x)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			restrictedField := a.Have(
				"The host operations are restrictions of the complex field operations",
				"K = restrict_field(complex_field_ops, K.carrier)",
				By(host, NfHostDef.At(K)),
			)
			fieldStructure := a.Have(
				"The host operations define a field on its carrier",
				"field_on(K)",
				By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			inComplexCarrier := a.Have(
				"The host carrier is contained in the ambient complex carrier",
				"K.carrier ⊆ complex_field_ops.carrier",
				Simp(Fwd(complex_field.ComplexFieldOpsDef), Fwd(field.FieldCarrierDef), Fwd(set_order.SubsetUniv)),
				Basic(),
			)
			complexSubfield := a.Have(
				"The host carrier is a subfield of the complex numbers",
				"subfield(complex_field_ops, K.carrier)",
				By(
					Normalized,
					fieldStructure,
					restrictedField,
					inComplexCarrier,
					complex_field.FieldOn,
					field.SubfieldFieldOn.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("K.carrier"))),
			)
			a.Show(
				"the inclusion of the restricted field preserves the operations",
				By(
					Normalized,
					restrictedField,
					complexSubfield,
					complex_field.FieldOn,
					field.RestrictFieldRing.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("K.carrier")),
					ring_homomorphism.SubfieldInclusionHom.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("K.carrier"))))

		}),
})}

// HostElementsAlgebraic — every element of a number field inside ℂ is an
// algebraic number: K is a subfield of ℂ with the rationals of ℂ as its own,
// so it is a finite extension of ℚ inside ℂ, and a finite extension consists
// of algebraic elements.
var HostElementsAlgebraic = hostElementsAlgebraicThm{family.Add(registry.ProofEntry{
	Name: "HostElementsAlgebraic",
	Key:  "prop_9dec02a92670b229",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K.carrier ⊆ algebraic_numbers",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		rationals := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		hostParts := a.Conjuncts(
			a.Unfolded(host, NfHostDef),
			"K is a number field",
			"K is ℂ restricted to its carrier")
		numberField, inside := hostParts[0], hostParts[1]
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subfieldK := a.Have(
			"K is a subfield of ℂ",
			"subfield(complex_field_ops, K.carrier)",
			By(
				Normalized,
				inside,
				fieldK,
				field.SubfieldFieldOn.Read(complex_field.FieldOn).At(carrierK),
				set_order.SubsetUniv.At(carrierK)))
		sameRationals := a.Have(
			"K and ℂ have the same rationals",
			"rational_image(K) = rational_image(complex_field_ops)",
			By(
				Normalized,
				inside,
				subfieldK,
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalImageRestrict.Read(complex_field.FieldOn).At(carrierK)))
		finite := a.Have(
			"so K is a finite extension of ℚ inside ℂ",
			"finite_extension(complex_field_ops, rational_image(complex_field_ops), K.carrier)",
			By(
				Normalized,
				numberField,
				inside,
				sameRationals,
				number_field.NumberFieldFiniteOverRationals.At(K),
				field_extension.FiniteExtensionDef,
				field.RestrictFieldRecords))
		rationalsInside := a.Have(
			"ℚ is a subfield of ℂ, and it lies in K",
			"subfield(complex_field_ops, rational_image(complex_field_ops)) ∧ "+
				"rational_image(complex_field_ops) ⊆ K.carrier",
			By(
				numberField,
				sameRationals,
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn),
				number_field.NumberFieldScalars.Read(fieldK),
				field.SubfieldDef))
		a.Show(
			"a finite extension of ℚ inside ℂ consists of elements algebraic over ℚ, the algebraic numbers",
			By(
				rationalsInside,
				subfieldK,
				finite,
				algebraic_element.FiniteExtensionAlgebraicElements.Read(complex_field.FieldOn).At(
					rationals, carrierK),
				AlgebraicNumbersDef))
	}),
})}

// IntegerRingProjections — the ring of integers of a field computes with the
// field's addition, zero, multiplication and one, on the carrier of the
// integral elements: unfold the definitions.
var IntegerRingProjections = integerRingProjectionsThm{family.Add(registry.ProofEntry{
	Name: "IntegerRingProjections",
	Key:  "prop_914e04c328330561",
	Build: family.Theorem("∀F:field_ops(A). "+
		"    nf_integers(F).add = F.add ∧ "+
		"    nf_integers(F).zero = F.zero ∧ "+
		"    nf_integers(F).mul = F.mul ∧ "+
		"    nf_integers(F).one = F.one ∧ "+
		"    nf_integers(F).carrier = ring_of_integers(field_ring(F))",
		func(a *Argument, F *Expr[FieldOps[A]]) {
			a.Show(
				"unfold the integers as the restricted ring of the field ring",
				Simp(
					Fwd(NfIntegersDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingOneDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingCarrierDef)),
				Basic())
		}),
})}

// IntegersCommRing — the integers of a host form a commutative ring on their
// carrier: the integral closure of the integer image is a subring.
var IntegersCommRing = integersCommRingThm{family.Add(registry.ProofEntry{
	Name: "IntegersCommRing",
	Key:  "prop_4983ca87a166eda0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "comm_ring_on(nf_integers(K))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			numberField := a.Have(
				"The host is a field of finite degree",
				"number_field(K) ∧ field_on(K)",
				By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			a.Show(
				"The operations give a commutative ring on the carrier",
				By(
					Normalized,
					numberField,
					integral_closure.IntegralClosureSubring.At(K),
					field.RingOn.At(K),
					comm_ring.SubringRingOn.At(
						a.TermAs[RingOps[Complex]]("field_ring(K)"),
						a.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))")),
					NfIntegersDef.At(K)))

		}),
})}

// NaturalScalarInIntegers — a natural number lies in the integers and in the
// rational image of a host.
var NaturalScalarInIntegers = naturalScalarInIntegersThm{family.Add(registry.ProofEntry{
	Name: "NaturalScalarInIntegers",
	Key:  "prop_b566e0bba09561a7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "complex_of_real(&p) ∈ nf_integers(K).carrier ∧ " +
			"complex_of_real(&p) ∈ rational_image(K)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], host Fact) {
			numberField := a.Have(
				"The host has number field structure",
				"number_field(K) ∧ field_on(K)",
				By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			naturalIntegerMap := a.Have(
				"The integer map represents the complex numeral",
				"complex_of_real(&p) = integer_map(field_ring(K), p)",
				By(Normalized, host, HostOperations.At(K), real_int.OfNumBridge.At(p)),
			)
			integerImageInScalars := a.Have(
				"Both the integral closure and rational field contain the integer image",
				"integer_image(field_ring(K)) ⊆ nf_integers(K).carrier ∧ "+
					"integer_image(field_ring(K)) ⊆ rational_image(K)",
				By(
					numberField,
					integral_closure.IntegralClosureSubring.At(K),
					number_field.NumberFieldScalars.At(K),
					IntegerRingProjections.At(K),
				),
			)
			a.Show(
				"n is an integer, hence in the rational image",
				BySets(
					integerImageInScalars,
					characteristic_zero.IntegerImageDef.At(a.TermAs[RingOps[Complex]]("field_ring(K)")),
					naturalIntegerMap))

		}),
})}

// RationalMapNatural — the rational map of a host sends a natural number to
// itself.
var RationalMapNatural = rationalMapNaturalThm{family.Add(registry.ProofEntry{
	Name: "RationalMapNatural",
	Key:  "prop_4bdd43bdc3d16d51",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "rational_map(K, &p) = &p",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], p *Expr[Nat], host Fact) {
			characteristicZero := a.Have(
				"The host is a field of characteristic zero",
				"field_on(K) ∧ characteristic_zero(field_ring(K))",
				By(host, NfHostDef.At(K), number_field.NumberFieldFiniteOverRationals.At(K)),
			)
			naturalIntegerMap := a.Have(
				"The host integer map takes the usual value on the numeral",
				"complex_of_real(&p) = integer_map(field_ring(K), p)",
				By(Normalized, host, HostOperations.At(K), real_int.OfNumBridge.At(p)),
			)
			a.Show(
				"in characteristic zero the map ℤ → K sends n to n",
				By(
					Normalized,
					characteristicZero,
					naturalIntegerMap,
					rational_image.RationalEmbedding.At(K),
					real_int.OfNumBridge.At(p)))

		}),
})}

func complexIntegerMapSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀z:int. integer_map(complex_ring, z) = &real_of_int(z)",
		func(a *Argument) {
			complexRingNumerals := a.Have(
				"The complex ring uses its ambient carrier, addition and one",
				"complex_ring.carrier = 𝕌 ∧ "+
					"complex_ring.add = complex_add ∧ "+
					"complex_ring.one = complex_of_real(&1)",
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingOneDef)),
				Basic(),
			)
			canonicalIntegerMap := a.Have(
				"The ordinary complex integer embedding is additive and "+
					"keeps one, so it is the integer map, the unique such map",
				"(λz:int. &real_of_int(z)) = integer_map(complex_ring)",
				By(
					complexRingNumerals,
					set_order.SubsetUniv,
					complex_field.CommRingOn,
					characteristic_zero.IntegerMapHom.At(a.TermAs[RingOps[Complex]]("complex_ring")),
					real_int.OfNumBridge.At(a.TermAs[Nat]("1")),
					real_int.AddBridge,
					complex_field.OfRealAdd,
				),
			)
			a.Show(
				"the integer map of ℂ is the inclusion ℤ ⊂ ℂ",
				By(canonicalIntegerMap))

		})
}

// HostIntegerMap — in a host the integer z is the complex number z: the
// inclusion into ℂ carries the host's integer map to ℂ's, which is the cast.
var HostIntegerMap = hostIntegerMapThm{family.Add(registry.ProofEntry{
	Name: "HostIntegerMap",
	Key:  "prop_c5157ce96e672835",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀z:int.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "integer_map(field_ring(K), z) = &real_of_int(z)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		complexIntegerMap := complexIntegerMapSection(ctx)
		return ctx.Theorem(headline, func(a *Argument, K *Expr[FieldOps[Complex]], hostData Fact) {

			complexInclusionMap := a.Have(
				"The inclusion into the complex ring preserves the ring operations",
				"ring_homomorphism(field_ring(K), complex_ring, λx:complex. x)",
				By(hostData, HostInclusion.At(K), complex_field.ComplexFieldRing),
			)
			a.Show(
				"the inclusion commutes with the maps from the integers, "+
					"so the integer map of K is that of ℂ, the inclusion ℤ ⊂ ℂ",
				By(
					complexInclusionMap,
					At(
						characteristic_zero.IntegerMapNatural.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("field_ring(K)"),
						a.Term("complex_ring"),
						a.TermAs[Fun[Complex, Complex]]("λx:complex. x")),
					complexIntegerMap))

		})
	}),
})}

// IntegerInRationalScalars — an integer lies in the rational image of a host.
var IntegerInRationalScalars = integerInRationalScalarsThm{family.Add(registry.ProofEntry{
	Name: "IntegerInRationalScalars",
	Key:  "prop_61ed2c2df76490c4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀z:int.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "complex_of_real(real_of_int(z)) ∈ rational_image(K)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], z *Expr[Int], host Fact) {
			numberField := a.Have(
				"K is a number field",
				"number_field(K) ∧ field_on(K)",
				By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			a.Show(
				"an integer lies in the rational image",
				BySets(
					numberField,
					host,
					characteristic_zero.IntegerImageDef.At(a.TermAs[RingOps[Complex]]("field_ring(K)")),
					HostIntegerMap.At(K, z),
					number_field.NumberFieldScalars.At(K)))

		}),
})}

// IntegersSubring — the integers of a host are a subring of its field ring and
// are that ring restricted to their carrier.
var IntegersSubring = integersSubringThm{family.Add(registry.ProofEntry{
	Name: "IntegersSubring",
	Key:  "prop_af398693cd8af560",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "field_on(K) ∧ " +
			"number_field(K) ∧ " +
			"subring(field_ring(K), nf_integers(K).carrier) ∧ " +
			"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			numberField := a.Have(
				"The host has number field structure",
				"field_on(K) ∧ number_field(K)",
				By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			a.Show(
				"the integral closure is a subring of the field "+
					"ring, and the integers are that ring restricted to it",
				By(
					numberField,
					integral_closure.IntegralClosureSubring.At(K),
					NfIntegersDef.At(K),
					IntegerRingProjections.At(K)))

		}),
})}

// IntegersFractionField — a host is the fraction field of its integers.
var IntegersFractionField = integersFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "IntegersFractionField",
	Key:  "prop_f269ba2f35dde964",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "fraction_field_carrier(field_ring(K), nf_integers(K).carrier)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		a.Show(
			"a number field is the fraction field of its ring of integers",
			By(
				host,
				IntegersSubring.At(K),
				IntegerRingProjections.At(K),
				ring_of_integers.RingOfIntegersFractionField.At(K)))
	}),
})}

// HostComplexArithmetic — a host, its field ring and its ring of integers all
// compute with ℂ's operations: each is ℂ's field or ring restricted to its
// carrier, so each adds, multiplies, negates and has the zero and the one of ℂ,
// the host also subtracting and inverting as ℂ does; the integers lie in the
// host, and the integer z of the host is the complex number z (HostIntegerMap).
var HostComplexArithmetic = hostComplexArithmeticThm{family.Add(registry.ProofEntry{
	Name: "HostComplexArithmetic",
	Key:  "prop_b0133318c0101119",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K = restrict_field(complex_field_ops, K.carrier) ∧ " +
			"K.add = complex_add ∧ " +
			"K.zero = &0 ∧ " +
			"K.neg = complex_neg ∧ " +
			"K.sub = complex_sub ∧ " +
			"K.mul = complex_mul ∧ " +
			"K.one = &1 ∧ " +
			"K.inv = complex_inv ∧ " +
			"field_ring(K) = restrict_ring(complex_ring, K.carrier) ∧ " +
			"field_ring(K).carrier = K.carrier ∧ " +
			"field_ring(K).add = complex_add ∧ " +
			"field_ring(K).zero = &0 ∧ " +
			"field_ring(K).neg = complex_neg ∧ " +
			"field_ring(K).mul = complex_mul ∧ " +
			"field_ring(K).one = &1 ∧ " +
			"nf_integers(K) = restrict_ring(complex_ring, nf_integers(K).carrier) ∧ " +
			"nf_integers(K).carrier = ring_of_integers(field_ring(K)) ∧ " +
			"nf_integers(K).carrier ⊆ K.carrier ∧ " +
			"nf_integers(K).add = complex_add ∧ " +
			"nf_integers(K).zero = &0 ∧ " +
			"nf_integers(K).mul = complex_mul ∧ " +
			"nf_integers(K).one = &1 ∧ " +
			"(∀z:int. integer_map(field_ring(K), z) = &real_of_int(z))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		inside := a.Have(
			"K is ℂ restricted to its carrier",
			"K = restrict_field(complex_field_ops, K.carrier)",
			By(host, NfHostDef.At(K)))
		restricted := a.Have(
			"ℂ's field restricted to a carrier keeps ℂ's operations",
			"restrict_field(complex_field_ops, K.carrier).add = complex_add ∧ "+
				"restrict_field(complex_field_ops, K.carrier).zero = &0 ∧ "+
				"restrict_field(complex_field_ops, K.carrier).neg = complex_neg ∧ "+
				"restrict_field(complex_field_ops, K.carrier).sub = complex_sub ∧ "+
				"restrict_field(complex_field_ops, K.carrier).mul = complex_mul ∧ "+
				"restrict_field(complex_field_ops, K.carrier).one = &1 ∧ "+
				"restrict_field(complex_field_ops, K.carrier).inv = complex_inv",
			Simp(
				Fwd(complex_field.ComplexFieldOpsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldAddDef.Inst[Complex]()),
				Fwd(field.FieldZeroDef),
				Fwd(field.FieldNegDef),
				Fwd(field.FieldSubDef),
				Fwd(field.FieldMulDef),
				Fwd(field.FieldOneDef),
				Fwd(field.FieldInvDef)),
			Basic())
		operations := a.Have(
			"so K computes with ℂ's operations",
			"K.add = complex_add ∧ "+
				"K.zero = &0 ∧ "+
				"K.neg = complex_neg ∧ "+
				"K.sub = complex_sub ∧ "+
				"K.mul = complex_mul ∧ "+
				"K.one = &1 ∧ "+
				"K.inv = complex_inv",
			By(Normalized, inside, restricted))
		fieldRing := a.Have(
			"the field ring of K has the operations and the carrier of K",
			"field_ring(K).add = K.add ∧ "+
				"field_ring(K).mul = K.mul ∧ "+
				"field_ring(K).neg = K.neg ∧ "+
				"field_ring(K).one = K.one ∧ "+
				"field_ring(K).zero = K.zero ∧ "+
				"field_ring(K).carrier = K.carrier",
			Simp(
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingAddDef),
				Fwd(module_record.RingMulDef),
				Fwd(module_record.RingNegDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef),
				Fwd(module_record.RingCarrierDef)),
			Basic())
		ringK := a.Have(
			"the ring of K is the ring of ℂ restricted to K",
			"field_ring(K) = restrict_ring(complex_ring, K.carrier)",
			By(inside, field.RestrictFieldRing.At(C, carrierK), complex_field.ComplexFieldRing))
		integers := a.Have(
			"the integers are a subring of the ring of K, restricted to them",
			"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
			By(host, IntegersSubring.At(K)))
		integersInK := a.Have(
			"so the integers lie in K",
			"nf_integers(K).carrier ⊆ K.carrier",
			By(
				integers,
				fieldRing,
				comm_ring.SubringSubset.At(
					a.TermAs[RingOps[Complex]]("field_ring(K)"),
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"))))
		integerRing := a.Have(
			"the integers are ℂ's ring restricted to them, a restriction of a restriction",
			"nf_integers(K) = restrict_ring(complex_ring, nf_integers(K).carrier)",
			By(
				Normalized,
				ringK,
				integers,
				integersInK,
				module_record.RestrictRingTwice.At(
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
					carrierK,
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"))))
		ringArithmetic := a.Have(
			"the field ring has K's carrier and K's operations, which are ℂ's",
			"field_ring(K).carrier = K.carrier ∧ "+
				"field_ring(K).add = complex_add ∧ "+
				"field_ring(K).zero = &0 ∧ "+
				"field_ring(K).neg = complex_neg ∧ "+
				"field_ring(K).mul = complex_mul ∧ "+
				"field_ring(K).one = &1",
			By(fieldRing, operations))
		integerArithmetic := a.Have(
			"and so do the integers, on the integral elements",
			"nf_integers(K).carrier = ring_of_integers(field_ring(K)) ∧ "+
				"nf_integers(K).add = complex_add ∧ "+
				"nf_integers(K).zero = &0 ∧ "+
				"nf_integers(K).mul = complex_mul ∧ "+
				"nf_integers(K).one = &1",
			By(operations, IntegerRingProjections.At(K)))
		integerMap := a.Have(
			"the integer z of K is the complex number z",
			"∀z:int. integer_map(field_ring(K), z) = &real_of_int(z)",
			By(host, HostIntegerMap))
		a.Show(
			"K, its field ring and its integers compute with ℂ's operations",
			By(
				inside,
				operations,
				ringK,
				ringArithmetic,
				integerRing,
				integersInK,
				integerArithmetic,
				integerMap))
	}),
})}

// HostRingOperations — the field ring of a host computes as ℂ does: it has
// ℂ's addition, multiplication and negation, the host's one and its zero,
// which is 0, and the host's carrier, which holds the integers. It is the
// field ring's part of HostComplexArithmetic.
var HostRingOperations = hostRingOperationsThm{family.Add(registry.ProofEntry{
	Name: "HostRingOperations",
	Key:  "prop_213470daf0933de8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "field_ring(K).add = complex_add ∧ " +
			"field_ring(K).mul = complex_mul ∧ " +
			"field_ring(K).neg = complex_neg ∧ " +
			"field_ring(K).one = K.one ∧ " +
			"field_ring(K).zero = K.zero ∧ " +
			"field_ring(K).zero = &0 ∧ " +
			"field_ring(K).carrier = K.carrier ∧ " +
			"nf_integers(K).carrier ⊆ K.carrier",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			a.Show(
				"the field ring of K computes with ℂ's operations",
				By(host, HostComplexArithmetic.At(K)))
		}),
})}

// HostOperations — a host number field computes with the arithmetic of ℂ: its
// operations are those of ℂ, and the integer z of the field is the complex
// number z. It is the host's own part of HostComplexArithmetic.
var HostOperations = hostOperationsThm{family.Add(registry.ProofEntry{
	Name: "HostOperations",
	Key:  "prop_a9ee65d4b80d4f3d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K.add = complex_add ∧ " +
			"K.zero = &0 ∧ " +
			"K.neg = complex_neg ∧ " +
			"K.mul = complex_mul ∧ " +
			"K.one = &1 ∧ " +
			"(∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z)))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		a.Show(
			"K computes with ℂ's operations, and its integer z is the complex number z",
			By(host, HostComplexArithmetic.At(K)))
	}),
})}

// HostRestriction — a host is ℂ restricted to its carrier: it inverts and
// subtracts as ℂ does, and its field ring and its ring of integers are ℂ's ring
// restricted to their carriers. It is the restrictions HostComplexArithmetic
// states, with the inverse and the subtraction.
var HostRestriction = hostRestrictionThm{family.Add(registry.ProofEntry{
	Name: "HostRestriction",
	Key:  "prop_e9dfcff181e2ab79",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K = restrict_field(complex_field_ops, K.carrier) ∧ " +
			"K.inv = complex_inv ∧ " +
			"K.sub = complex_sub ∧ " +
			"field_ring(K) = restrict_ring(complex_ring, K.carrier) ∧ " +
			"nf_integers(K) = restrict_ring(complex_ring, nf_integers(K).carrier)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		a.Show(
			"K, its field ring and its integers are ℂ's restricted to their carriers",
			By(host, HostComplexArithmetic.At(K)))
	}),
})}

// HostIntegralBasis — a number field inside ℂ has an integral basis of
// [K:ℚ] elements: its ring of integers is a free integer module with a
// finite basis of [K:ℚ] elements, and that basis listed in order is the
// integral basis.
var HostIntegralBasis = hostIntegralBasisThm{family.Add(registry.ProofEntry{
	Name: "HostIntegralBasis",
	Key:  "prop_62c5908c3a742fc9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		a.Show(
			"𝒪 has a finite integer basis of [K:ℚ] elements, and listed in order it is an integral basis",
			By(
				numberField,
				ring_of_integers.RingOfIntegersFreeRankN.Read(fieldK),
				linear_independence.FiniteBasisIndexed,
				ring_of_integers.IntegralBasisDef,
				NfDegreeDef))
	}),
})}

// DegreePositive — a host has positive degree: it is a finite extension of its
// rational subfield, and a finite extension has positive degree.
var DegreePositive = degreePositiveThm{family.Add(registry.ProofEntry{
	Name: "DegreePositive",
	Key:  "prop_dc2ab641b91690db",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "0 < nf_degree(K)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		extension := a.Have(
			"K is finite over its rational subfield",
			"field_on(K) ∧ subfield(K, rational_image(K)) ∧ finite_extension(K, rational_image(K), K.carrier)",
			By(host, NfHostDef.At(K), number_field.NumberFieldFiniteOverRationals.At(K)),
		)
		q := a.TermAs[Set[Complex]]("rational_image(K)")
		carrier := a.TermAs[Set[Complex]]("K.carrier")
		fullField := a.Have(
			"read K as the top field of the extension",
			"subfield(K, K.carrier) ∧ rational_image(K) ⊆ K.carrier",
			By(extension, field.CarrierSubfield.At(K), field.SubfieldSubset.At(K, q)),
		)
		a.Show(
			"the degree of a finite field extension is positive",
			By(
				Normalized,
				extension,
				fullField,
				NfDegreeDef.At(K),
				field_extension.ExtensionDegreePositive.At(K, q, carrier)))
	}),
})}
