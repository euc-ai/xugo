// host.go — the host field: its operations are ℂ's, its integers form a ring,
// and the rationals and integers sit inside it.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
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

// HostRationalExtension — a number field is a field of characteristic zero
// whose rational image is a subfield over which it is finite: read the number
// field as a finite extension at its own carrier, and its rational image as one
// of its scalar fields.
var HostRationalExtension = hostRationalExtensionThm{family.Add(registry.ProofEntry{
	Name: "HostRationalExtension",
	Key:  "prop_2b50f89ef3b85a81",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A).",
		Hypotheses: []string{
			"number_field(F)",
		},
		Conclusion: "field_on(F) ∧ " +
			"characteristic_zero(field_ring(F)) ∧ " +
			"subfield(F, rational_image(F)) ∧ " +
			"finite_extension(F, rational_image(F), F.carrier)",
	},
		func(a *Argument, F *Expr[FieldOps[A]], numberField Fact) {
			a.Show(
				"a number field is finite over its rational image, which is a subfield",
				By(numberField, NumberFieldRationalExtension.At(F), number_field.NumberFieldScalars.At(F)))
		}),
})}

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
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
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
					At(
						field.SubfieldFieldOn.Inst[Complex](),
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
					At(
						field.RestrictFieldRing.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("K.carrier")),
					At(
						ring_homomorphism.SubfieldInclusionHom.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("K.carrier"))))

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

// HostComplexOperations — the operations of a host are ℂ's: addition, zero,
// multiplication and one restrict from the complex field.
var HostComplexOperations = hostComplexOperationsThm{family.Add(registry.ProofEntry{
	Name: "HostComplexOperations",
	Key:  "prop_2c0e36ae6fe6b436",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K.add = complex_add ∧ K.zero = &0 ∧ K.mul = complex_mul ∧ K.one = &1",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			restrictedField := a.Have(
				"Express the host as a restriction of the complex field",
				"K = restrict_field(complex_field_ops, K.carrier)",
				By(host, NfHostDef.At(K)),
			)
			restrictedOperations := a.Have(
				"The restriction retains complex addition, multiplication, zero and one",
				"restrict_field(complex_field_ops, K.carrier).add = complex_add ∧ "+
					"restrict_field(complex_field_ops, K.carrier).zero = &0 ∧ "+
					"restrict_field(complex_field_ops, K.carrier).mul = complex_mul ∧ "+
					"restrict_field(complex_field_ops, K.carrier).one = &1",
				Simp(
					Fwd(complex_field.ComplexFieldOpsDef),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldAddDef.Inst[Complex]()),
					Fwd(field.FieldZeroDef),
					Fwd(field.FieldMulDef),
					Fwd(field.FieldOneDef)),
				Basic(),
			)
			a.Show(
				"the restricted field carries ℂ's operations",
				By(Normalized, restrictedField, restrictedOperations))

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
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
			)
			integralSubring := a.Have(
				"The integral closure of the integer image is a subring",
				"subring(field_ring(K), ring_of_integers(field_ring(K)))",
				By(numberField, At(integral_closure.IntegralClosureSubring.Inst[Complex](), K)),
			)
			a.Show(
				"The operations give a commutative ring on the carrier",
				By(
					Normalized,
					integralSubring,
					numberField,
					At(field.RingOn.Inst[Complex](), K),
					At(
						comm_ring.SubringRingOn.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))")),
					At(NfIntegersDef.Inst[Complex](), K)))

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
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
			)
			fieldRingNumerals := a.Have(
				"The associated ring inherits addition, zero and one",
				"field_ring(K).add = K.add ∧ field_ring(K).zero = K.zero ∧ field_ring(K).one = K.one",
				Simp(
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingOneDef)),
				Basic(),
			)
			naturalIntegerMap := a.Have(
				"The integer map represents the complex numeral",
				"complex_of_real(&p) = integer_map(field_ring(K), p)",
				By(
					Normalized,
					host,
					numberField,
					fieldRingNumerals,
					HostComplexOperations.At(K),
					At(field.RingOn.Inst[Complex](), K),
					At(characteristic_zero.IntegerMapOfNum.Inst[Complex](), a.Term("field_ring(K)"), p),
					At(complex_field.AddPowOne, p)),
			)
			inIntegerImage := a.Have(
				"The numeral belongs to the image of the integers",
				"integer_map(field_ring(K), p) ∈ integer_image(field_ring(K))",
				BySets(At(characteristic_zero.IntegerImageDef.Inst[Complex](), a.Term("field_ring(K)"))),
			)
			integerImageInScalars := a.Have(
				"Both the integral closure and rational field contain the integer image",
				"integer_image(field_ring(K)) ⊆ nf_integers(K).carrier ∧ "+
					"integer_image(field_ring(K)) ⊆ rational_image(K)",
				By(
					numberField,
					At(integral_closure.IntegralClosureSubring.Inst[Complex](), K),
					At(number_field.NumberFieldScalars.Inst[Complex](), K),
					IntegerRingProjections.At(K),
				),
			)
			a.Show(
				"n is an integer, hence in the rational image",
				BySets(integerImageInScalars, inIntegerImage, naturalIntegerMap))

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
			fieldRingNumerals := a.Have(
				"the field ring of K has the addition, zero and one of K",
				"field_ring(K).add = K.add ∧ field_ring(K).zero = K.zero ∧ field_ring(K).one = K.one",
				Simp(
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingOneDef)),
				Basic(),
			)
			characteristicZero := a.Have(
				"The host is a field of characteristic zero",
				"field_on(K) ∧ characteristic_zero(field_ring(K))",
				By(host, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			naturalIntegerMap := a.Have(
				"The host integer map takes the usual value on the numeral",
				"complex_of_real(&p) = integer_map(field_ring(K), p)",
				By(
					Normalized,
					host,
					characteristicZero,
					fieldRingNumerals,
					HostComplexOperations.At(K),
					At(field.RingOn.Inst[Complex](), K),
					At(characteristic_zero.IntegerMapOfNum.Inst[Complex](), a.Term("field_ring(K)"), p),
					At(complex_field.AddPowOne, p)),
			)
			a.Show(
				"in characteristic zero the map ℤ → K sends n to n",
				By(
					Normalized,
					characteristicZero,
					naturalIntegerMap,
					At(rational_image.RationalEmbedding.Inst[Complex](), K),
					At(real_int.OfNumBridge, p)))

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
			integerMapUnique := a.Have(
				"An additive map on the integers that preserves one is unique",
				Statement{
					Binders: "∀g:(int → complex).",
					Hypotheses: []string{
						"image(g, 𝕌) ⊆ complex_ring.carrier",
						"g(1) = complex_ring.one",
						"∀m n:int. g(m + n) = complex_ring.add(g(m), g(n))",
					},
					Conclusion: "g = integer_map(complex_ring)",
				},
				By(
					complex_field.CommRingOn,
					At(characteristic_zero.IntegerMapHom.Inst[Complex](), a.Term("complex_ring"))),
			)
			complexMapRange := a.Have(
				"The canonical integer embedding takes values in the complex carrier",
				"image(λz:int. complex_of_real(real_of_int(z)), 𝕌) ⊆ complex_ring.carrier",
				By(complexRingNumerals, set_order.SubsetUniv),
			)
			canonicalIntegerMap := a.Have(
				"The ordinary complex integer embedding is the integer map",
				"(λz:int. &real_of_int(z)) = integer_map(complex_ring)",
				By(
					complexRingNumerals,
					complexMapRange,
					integerMapUnique.At(a.TermAs[Fun[Int, Complex]]("λz:int. complex_of_real(real_of_int(z))")),
					At(real_int.OfNumBridge, a.TermAs[Nat]("1")),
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
			naturalIntegerMap := a.Have(
				"The inclusion commutes with the maps from the integers",
				"∀z:int. integer_map(field_ring(K), z) = integer_map(complex_ring, z)",
				By(
					complexInclusionMap,
					At(
						characteristic_zero.IntegerMapNatural.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("field_ring(K)"),
						a.Term("complex_ring"),
						a.TermAs[Fun[Complex, Complex]]("λx:complex. x")),
				),
			)
			a.Show(
				"the integer map of K is that of ℂ, the inclusion ℤ ⊂ ℂ",
				By(naturalIntegerMap, complexIntegerMap))

		})
	}),
})}

// FieldRingProjections — the field ring of a host adds and multiplies as ℂ
// does, has zero 0 and the host's carrier, and contains the integers.
var FieldRingProjections = fieldRingProjectionsThm{family.Add(registry.ProofEntry{
	Name: "FieldRingProjections",
	Key:  "prop_6da690e742311c7f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "field_ring(K).add = complex_add ∧ " +
			"field_ring(K).zero = &0 ∧ " +
			"field_ring(K).mul = complex_mul ∧ " +
			"field_ring(K).carrier = K.carrier ∧ " +
			"nf_integers(K).carrier ⊆ K.carrier",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			fieldRingOperations := a.Have(
				"The associated ring retains the host operations and carrier",
				"field_ring(K).add = K.add ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).mul = K.mul ∧ "+
					"field_ring(K).carrier = K.carrier",
				Simp(
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingCarrierDef)),
				Basic(),
			)
			numberField := a.Have(
				"K is a number field",
				"number_field(K) ∧ field_on(K)",
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
			)
			integerClosureInField := a.Have(
				"The integral closure lies in the field ring carrier",
				"ring_of_integers(field_ring(K)) ⊆ field_ring(K).carrier",
				By(
					numberField,
					At(integral_closure.IntegralClosureSubring.Inst[Complex](), K),
					At(
						comm_ring.SubringSubset.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))"))),
			)
			a.Show(
				"the field ring of K computes as ℂ does, with the integers inside",
				By(
					fieldRingOperations,
					integerClosureInField,
					host,
					HostComplexOperations.At(K),
					IntegerRingProjections.At(K),
				))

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
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
			)
			inIntegerImage := a.Have(
				"The integer map takes its values in the integer image",
				"integer_map(field_ring(K), z) ∈ integer_image(field_ring(K))",
				BySets(At(characteristic_zero.IntegerImageDef.Inst[Complex](), a.Term("field_ring(K)"))),
			)
			a.Show(
				"an integer lies in the rational image",
				BySets(
					numberField,
					host,
					inIntegerImage,
					HostIntegerMap.At(K, z),
					At(number_field.NumberFieldScalars.Inst[Complex](), K)))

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
				By(host, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
			)
			integerClosureSubring := a.Have(
				"The integral closure of the integer image is a subring",
				"subring(field_ring(K), ring_of_integers(field_ring(K)))",
				By(numberField, At(integral_closure.IntegralClosureSubring.Inst[Complex](), K)),
			)
			a.Show(
				"K is a number field",
				By(
					numberField,
					integerClosureSubring,
					At(NfIntegersDef.Inst[Complex](), K),
					IntegerRingProjections.At(K),
				))

		}),
})}

// HostRingOperations — the field ring of a host has ℂ's addition,
// multiplication and negation and the host's one, zero and carrier.
var HostRingOperations = hostRingOperationsThm{family.Add(registry.ProofEntry{
	Name: "HostRingOperations",
	Key:  "prop_2a167cd82eb6355",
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
			"field_ring(K).carrier = K.carrier",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			restrictedField := a.Have(
				"The host consists of the restriction of the complex operations to its carrier",
				"K = restrict_field(complex_field_ops, K.carrier)",
				By(host, NfHostDef.At(K)),
			)
			restrictedOperations := a.Have(
				"The restriction retains natural complex arithmetic and the specified carrier",
				"field_ring(restrict_field(complex_field_ops, K.carrier)).add = complex_add ∧ "+
					"field_ring(restrict_field(complex_field_ops, K.carrier)).mul = complex_mul ∧ "+
					"field_ring(restrict_field(complex_field_ops, K.carrier)).neg = complex_neg ∧ "+
					"field_ring(restrict_field(complex_field_ops, K.carrier)).one = "+
					"restrict_field(complex_field_ops, K.carrier).one ∧ "+
					"field_ring(restrict_field(complex_field_ops, K.carrier)).zero = "+
					"restrict_field(complex_field_ops, K.carrier).zero ∧ "+
					"field_ring(restrict_field(complex_field_ops, K.carrier)).carrier = "+
					"restrict_field(complex_field_ops, K.carrier).carrier",
				Simp(
					Fwd(complex_field.ComplexFieldOpsDef),
					Fwd(field.FieldRingDef),
					Fwd(field.RestrictFieldDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingNegDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingOneDef),
					Fwd(module_record.RingCarrierDef)),
				Basic(),
			)
			a.Show(
				"the restricted field carries ℂ's operations",
				By(Normalized, restrictedField, restrictedOperations))

		}),
})}

// HostOperations — a host number field computes with the arithmetic of ℂ: its
// operations are those of ℂ, and the integer z of the field is the complex
// number z. The host is ℂ's field restricted to its carrier; an integer is ±n
// for a natural number n, and n is the sum of n ones.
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
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		restriction := a.Have(
			"the host is ℂ's field restricted to its carrier",
			"K = restrict_field(complex_field_ops, K.carrier)",
			By(host, NfHostDef))
		negation := a.Have(
			"the restriction keeps ℂ's negation",
			"restrict_field(complex_field_ops, K.carrier).neg = complex_neg",
			Simp(Fwd(complex_field.ComplexFieldOpsDef), Fwd(field.RestrictFieldDef), Fwd(field.FieldNegDef)),
			Basic())
		operations := a.Have(
			"so its operations are those of ℂ, negation with the four of HostComplexOperations",
			"K.add = complex_add ∧ K.zero = &0 ∧ K.neg = complex_neg ∧ K.mul = complex_mul ∧ K.one = &1",
			By(Normalized, restriction, negation, host, HostComplexOperations.At(K)))
		ring := field.RingOn.Read(fieldK)
		integers := a.Have(
			"the integer z of the field is the complex number z",
			"∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z))",
			Derive(func(b *Argument) {
				z := b.FixAs[Int]("z")
				n, sign := b.UnpackAs[Nat](real_int.RepresentativeIsPlusMinusNat.At(z), "n")
				nInt := b.TermAs[Int]("int_of_num(n)")
				b.Cases(b.TermAs[Bool]("real_of_int(z) = &n"))
				b.When(
					"z is the natural number n, the sum of n ones",
					func(c *Argument, positive Fact) {
						value := c.Have(
							"z is n",
							"z = int_of_num(n)",
							By(Normalized, positive, real_int.RepresentativeInjective.At(z, nInt), real_int.OfNumBridge.At(n)))
						c.Show(
							"the sum of n ones in ℂ is n",
							By(
								Normalized,
								value,
								positive,
								operations,
								characteristic_zero.IntegerMapOfNum.Read(ring).At(n),
								field.FieldRingDef,
								complex_field.AddPowOne.At(n)))
					})
				b.Otherwise(
					"z is −n, the negative of the sum of n ones",
					func(c *Argument, notPositive Fact) {
						negative := c.Have(
							"z is −n in ℝ",
							"real_of_int(z) = -&n",
							By(sign, notPositive))
						minusN := c.TermAs[Int]("-int_of_num(n)")
						value := c.Have(
							"z is −n",
							"z = -int_of_num(n)",
							By(
								Normalized,
								negative,
								real_int.RepresentativeInjective.At(z, minusN),
								real_int.NegBridge.At(nInt),
								real_int.OfNumBridge.At(n)))
						c.Show(
							"the negative of the sum of n ones in ℂ is −n",
							By(
								Normalized,
								value,
								negative,
								operations,
								characteristic_zero.IntegerMapNegOfNum.Read(ring).At(n),
								field.FieldRingDef,
								complex_field.AddPowOne.At(n),
								complex_field.OfRealNeg.At(c.TermAs[Real]("&n"))))
					})
			}))
		a.Show(
			"these are the assertions",
			By(operations, integers))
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
