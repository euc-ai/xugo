package modular_base

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ModularBaseRing: the scalar ring of the modular base is the ring of ℂ restricted to the rational numbers.
var ModularBaseRing = modularBaseRingThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseRing",
	Key:  "prop_e02baf55094e0db3",
	Build: family.Theorem("field_ring(modular_base) = "+
		"restrict_ring(complex_ring, rational_image(complex_field_ops))",
		func(a *Argument) {
			a.Show(
				"the ring of a restricted field is the restricted ring",
				By(
					ModularBaseDef,
					field.RestrictFieldRing.At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
					complex_field.ComplexFieldRing),
			)
		}),
})}

// ModularBaseField: the modular base is a field of characteristic zero, the rationals inside ℂ, whose ring and
// field share one carrier, whose integers are those of ℂ and whose inverse is the inverse of ℂ.
var ModularBaseField = modularBaseFieldThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseField",
	Key:  "prop_5a3153552b3ba41c",
	Build: family.Theorem("field_on(modular_base) ∧ "+
		"characteristic_zero(field_ring(modular_base)) ∧ "+
		"field_ring(modular_base).carrier = modular_base.carrier ∧ "+
		"(∀z:int. integer_map(field_ring(modular_base), z) = integer_map(complex_ring, z)) ∧ "+
		"modular_base.inv = complex_field_ops.inv",
		func(a *Argument) {
			complexOps := a.TermAs[FieldOps[Complex]]("complex_field_ops")
			rationals := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
			subfield := a.Have(
				"the rationals form a subfield of ℂ",
				"subfield(complex_field_ops, rational_image(complex_field_ops))",
				By(
					rational_image.RationalEmbedding.At(complexOps),
					complex_field.FieldOn,
					complex_field.ComplexFieldCharacteristicZero),
			)
			isField := a.Have(
				"so the modular base is a field",
				"field_on(modular_base)",
				By(
					subfield,
					ModularBaseDef,
					field.SubfieldFieldOn.At(complexOps, rationals),
					complex_field.FieldOn),
			)
			carrier := a.Have(
				"its ring and its field have one carrier",
				"field_ring(modular_base).carrier = modular_base.carrier",
				By(field.FieldRingDef.At(a.TermAs[FieldOps[Complex]]("modular_base"))),
			)
			inverse := a.Have(
				"restriction keeps the inverse of ℂ",
				"modular_base.inv = complex_field_ops.inv",
				By(ModularBaseDef, field.RestrictFieldDef.At(complexOps, rationals), field.FieldInvDef),
			)
			characteristic := a.Have(
				"a subring of ℂ has characteristic zero",
				"characteristic_zero(field_ring(modular_base))",
				Simp(Fwd(ModularBaseRing), Fwd(ring.CharacteristicZeroDef), Fwd(module_record.RestrictRingDef)),
				By(
					complex_field.ComplexCharacteristicZero,
					At(ring.CharacteristicZeroDef.Inst[Complex](), a.Term("complex_ring")),
					complex_field.ComplexRingDef),
			)
			integers := a.Have(
				"a subring of ℂ maps the integers as ℂ does",
				"∀z:int. integer_map(field_ring(modular_base), z) = integer_map(complex_ring, z)",
				Simp(
					Fwd(ModularBaseRing),
					Fwd(characteristic_zero.IntegerMapDef),
					Fwd(module_record.RestrictRingDef)),
				Basic(),
			)
			a.Show(
				"the modular base, read as a field inside ℂ",
				By(isField, characteristic, carrier, integers, inverse),
			)
		}),
})}

// ModularBaseEmbedding: the carrier of the modular base is the rational image of ℂ, and the inclusion into ℂ,
// padded by zero off the carrier, is a field embedding of the modular base.
var ModularBaseEmbedding = modularBaseEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseEmbedding",
	Key:  "prop_39dc1a6cf6f57b85",
	Build: family.Theorem("modular_base.carrier = rational_image(complex_field_ops) ∧ "+
		"(λz:complex. COND(z ∈ modular_base.carrier, z, &0)) ∈ nf_embeddings(modular_base)",
		func(a *Argument) {
			a.Do(
				SplitConj(
					Case(
						"the carrier of the modular base is the rational image",
						Simp(Fwd(ModularBaseDef)),
						Basic(),
					),
					Case(
						"the inclusion padded by zero is an embedding",
						Derive(func(b *Argument) {
							complexOps := b.TermAs[FieldOps[Complex]]("complex_field_ops")
							rationals := b.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
							complexRing := b.TermAs[module_record.RingOps[Complex]]("complex_ring")
							subring := b.Have(
								"the rationals form a subring of ℂ",
								"subring(complex_ring, rational_image(complex_field_ops))",
								By(
									rational_image.RationalEmbedding.At(complexOps),
									complex_field.FieldOn,
									complex_field.ComplexFieldCharacteristicZero,
									field.SubfieldSubring.At(complexOps, rationals),
									complex_field.ComplexFieldRing),
							)
							identity := b.Have(
								"the identity of ℂ is a ring homomorphism",
								"ring_homomorphism(complex_ring, complex_ring, λz:complex. z)",
								By(ring_homomorphism.RingHomIdentity.At(complexRing), complex_field.CommRingOn),
							)
							restricted := b.Have(
								"so is its restriction to the modular base",
								"ring_homomorphism(field_ring(modular_base), complex_ring, λz:complex. z)",
								By(
									Normalized,
									ModularBaseRing,
									subring,
									identity,
									At(
										ring_homomorphism.RingHomRestrictSource.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
										complexRing,
										complexRing,
										b.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
										rationals)),
							)
							carrier := b.Have(
								"the ring and the field of the modular base have one carrier",
								"field_ring(modular_base).carrier = modular_base.carrier",
								By(field.FieldRingDef.At(b.TermAs[FieldOps[Complex]]("modular_base"))),
							)
							onCarrier := b.Have(
								"on the carrier the padded inclusion is the identity",
								Statement{
									Binders: "∀z:complex.",
									Hypotheses: []string{
										"z ∈ field_ring(modular_base).carrier",
									},
									Conclusion: "(λz:complex. COND(z ∈ modular_base.carrier, z, &0))(z) = z",
								},
								By(carrier),
							)
							padded := b.Have(
								"so it is a ring homomorphism",
								"ring_homomorphism(field_ring(modular_base), "+
									"    complex_ring, "+
									"    λz:complex. COND(z ∈ modular_base.carrier, z, &0))",
								By(
									restricted,
									onCarrier,
									At(
										ring_homomorphism.RingHomCongruence.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
										b.Term("field_ring(modular_base)"),
										complexRing,
										b.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
										b.TermAs[Fun[Complex, Complex]]("λz:complex. COND(z ∈ modular_base.carrier, z, &0)"))),
							)
							offCarrier := b.Have(
								"off the carrier it is zero",
								Statement{
									Binders: "∀z:complex.",
									Hypotheses: []string{
										"z ∉ modular_base.carrier",
									},
									Conclusion: "(λz:complex. COND(z ∈ modular_base.carrier, z, &0))(z) = &0",
								},
								Derive(func(c *Argument) {
									c.FixAs[Complex]("z")
									outside := c.Assume()
									c.Show(
										"the padding takes the value zero",
										By(outside))
								}),
							)
							b.Show(
								"a ring homomorphism vanishing off the carrier is an embedding",
								BySets(
									padded,
									offCarrier,
									number_field_places.NfEmbeddingsDef.At(b.TermAs[FieldOps[Complex]]("modular_base"))),
							)
						}),
					),
				),
			)
		}),
})}

// ModularBaseRational: the modular base is its own field of rational numbers.
var ModularBaseRational = modularBaseRationalThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseRational",
	Key:  "prop_a78fd508c5b9afcd",
	Build: family.Theorem("rational_image(modular_base) = modular_base.carrier",
		func(a *Argument) {
			base := a.Conjuncts(
				ModularBaseField,
				"the modular base is a field",
				"of characteristic zero",
				"its ring and field share a carrier",
				"its integers are those of ℂ",
				"its inverse is that of ℂ")
			modularOps := a.TermAs[FieldOps[Complex]]("modular_base")
			complexOps := a.TermAs[FieldOps[Complex]]("complex_field_ops")
			sameMaps := a.Have(
				"the modular base and ℂ send each rational number to the same element",
				"∀u:real. rational(u) ⇒ rational_map(modular_base, u) = rational_map(complex_field_ops, u)",
				Derive(func(b *Argument) {
					u := b.FixAs[Real]("u")
					isRational := b.Assume()
					m, d, fraction := b.Obtain2As[Int, Nat](
						"u is a fraction m / d of an integer by a positive natural number",
						"∃m:int. ∃d:num. 0 < d ∧ u = real_of_int(m) / &d",
						By(isRational, rational.RationalIntegerFraction.At(u)),
						Named("m", "d"),
					)
					parts := b.Conjuncts(
						fraction,
						"0 < d",
						"u = m / d")
					b.Show(
						"both fields map m / d to the quotient of the images of m and d",
						By(
							Normalized,
							parts[0],
							parts[1],
							base[0],
							base[1],
							base[4],
							base[3].At(m),
							base[3].At(b.TermAs[Int]("d")),
							complex_field.ComplexFieldRing,
							complex_field.FieldOn,
							complex_field.ComplexFieldCharacteristicZero,
							rational_image.RationalMapFraction.At(modularOps, m, d),
							rational_image.RationalMapFraction.At(complexOps, m, d)),
					)
				}),
			)
			rationals := a.Have(
				"so the two rational images coincide",
				"rational_image(modular_base) = rational_image(complex_field_ops)",
				BySets(
					Normalized,
					sameMaps,
					rational_image.RationalImageDef.At(modularOps),
					rational_image.RationalImageDef.At(complexOps)),
			)
			a.Show(
				"and the second is the carrier of the modular base",
				By(ModularBaseEmbedding, rationals),
			)
		}),
})}

// ModularBaseIntegers: the algebraic integers of the modular base are the rational integers, as ℤ is
// integrally closed in ℚ.
var ModularBaseIntegers = modularBaseIntegersThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseIntegers",
	Key:  "prop_15353c9d465c10ba",
	Build: family.Theorem(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"z ∈ ring_of_integers(field_ring(modular_base))",
		},
		Conclusion: "∃m:int. z = integer_map(complex_ring, m)",
	},
		func(a *Argument, z *Expr[Complex], algebraicInteger Fact) {
			base := a.Conjuncts(
				ModularBaseField,
				"the modular base is a field",
				"of characteristic zero",
				"its ring and field share a carrier",
				"its integers are those of ℂ",
				"its inverse is that of ℂ")
			modularOps := a.TermAs[FieldOps[Complex]]("modular_base")
			integerImage := a.TermAs[Set[Complex]]("integer_image(field_ring(modular_base))")
			subfield := a.Have(
				"the rationals of the modular base form a subfield",
				"subfield(modular_base, rational_image(modular_base))",
				By(base[0], base[1], rational_image.RationalEmbedding.At(modularOps)),
			)
			lattice := a.Conjuncts(
				a.Have(
					"the integers of the modular base form a principal "+
						"ideal domain with the rationals as fraction field",
					"integer_image(field_ring(modular_base)) ⊆ rational_image(modular_base) ∧ "+
						"subring(field_ring(modular_base), integer_image(field_ring(modular_base))) ∧ "+
						"principal_ideal_domain( "+
						"    restrict_ring(field_ring(modular_base), integer_image(field_ring(modular_base)))) ∧ "+
						"fraction_field_carrier(restrict_ring(field_ring(modular_base), rational_image(modular_base)), "+
						"    integer_image(field_ring(modular_base)))",
					By(base[0], base[1], int_lattice.IntegerRationalImagesStructure.At(modularOps)),
				),
				"the integers lie in the rationals",
				"the integers form a subring",
				"the integers form a principal ideal domain",
				"the rationals are the fraction field of the integers")
			closed := a.Have(
				"a principal ideal domain is integrally closed in its fraction field",
				"integrally_closed_in( "+
					"    restrict_ring(field_ring(modular_base), integer_image(field_ring(modular_base))), "+
					"    rational_image(modular_base))",
				By(
					base[0],
					subfield,
					lattice[1],
					lattice[2],
					lattice[3],
					principal_ideal_domain.PrincipalIdealDomainIntegrallyClosed.At(
						modularOps, integerImage, a.TermAs[Set[Complex]]("rational_image(modular_base)"))),
			)
			closedness := a.Unfolded(closed, integral_element.IntegrallyClosedDef)
			integral := a.Unfolded(algebraicInteger, integral_closure.RingOfIntegersDef)
			rationalZ := a.Have(
				"z is a rational number integral over the integers",
				"z ∈ rational_image(modular_base) ∧ "+
					"integral_over(restrict_ring(field_ring(modular_base), integer_image(field_ring(modular_base))), "+
					"    z)",
				BySets(ModularBaseRational, integral),
			)
			integer := a.Have(
				"so z is an integer of the modular base",
				"z ∈ integer_image(field_ring(modular_base))",
				By(rationalZ, closedness.At(z)),
			)
			m, image := a.ObtainAs[Int](
				"the image of an integer m",
				"∃m:int. z = integer_map(field_ring(modular_base), m)",
				BySets(
					integer,
					At(characteristic_zero.IntegerImageDef.Inst[Complex](), a.Term("field_ring(modular_base)"))),
				Named("m"),
			)
			a.Take(m)
			a.Show(
				"the modular base maps m as ℂ does",
				By(Normalized, image, base[3].At(m)))
		}),
})}

// ModularBaseNaturals: every natural number lies in the modular base.
var ModularBaseNaturals = modularBaseNaturalsThm{family.Add(registry.ProofEntry{
	Name: "ModularBaseNaturals",
	Key:  "prop_6af8f5790b18dca9",
	Build: family.Theorem("∀n:num. complex_of_real(&n) ∈ modular_base.carrier",
		func(a *Argument, n *Expr[Nat]) {
			base := a.Conjuncts(
				ModularBaseField,
				"the modular base is a field",
				"of characteristic zero",
				"its ring and field share a carrier",
				"its integers are those of ℂ",
				"its inverse is that of ℂ")
			ring := a.Have(
				"the scalar ring of the modular base is a commutative ring",
				"comm_ring_on(field_ring(modular_base))",
				By(base[0], field.RingOn.At(a.TermAs[FieldOps[Complex]]("modular_base"))),
			)
			natural := a.Have(
				"the modular base maps the integer n to n",
				"integer_map(field_ring(modular_base), n) = &n",
				By(
					Normalized,
					base[3].At(a.TermAs[Int]("n")),
					ComplexIntegerMap.At(a.TermAs[Int]("n")),
					real_int.OfNumBridge.At(n)),
			)
			a.Show(
				"the image of an integer lies in the carrier",
				By(
					Normalized,
					ring,
					base[2],
					natural,
					characteristic_zero.IntegerMapInCarrier.At(
						a.TermAs[module_record.RingOps[Complex]]("field_ring(modular_base)"), a.TermAs[Int]("n"))),
			)
		}),
})}

// ModularPowerOn: the powers of a site tensor over the modular base are site tensors over it, since the
// modular base multiplies site tensors as ℂ does.
var ModularPowerOn = modularPowerOnThm{family.Add(registry.ProofEntry{
	Name: "ModularPowerOn",
	Key:  "prop_d1f211c73f71d539",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀X:site_tensor(complex, B). ∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, X)",
		},
		Conclusion: "site_tensor_on(field_ring(modular_base), S, modular_power(X, n))",
	},
		func(a *Argument, S *Expr[Set[B]], X *Expr[SiteTensor[Complex, B]], n *Expr[Nat], onX Fact) {
			ring := a.Have(
				"the scalar ring of the modular base is a commutative ring",
				"comm_ring_on(field_ring(modular_base))",
				By(ModularBaseField, field.RingOn.At(a.TermAs[FieldOps[Complex]]("modular_base"))),
			)
			products := a.Have(
				"the modular base and ℂ have one tensor product of site tensors",
				"∀V W:site_tensor(complex, B). "+
					"    site_product(field_ring(modular_base), V, W) = site_product(complex_ring, V, W)",
				Simp(Fwd(ModularBaseRing), Fwd(site_tensor.SiteProductDef), Fwd(module_record.RestrictRingDef)),
				Basic(),
			)
			unit := a.Have(
				"and one unit",
				"site_unit⟨A:complex, B:B⟩(field_ring(modular_base)) = site_unit(complex_ring)",
				Simp(Fwd(ModularBaseRing), Fwd(site_tensor.SiteUnitDef), Fwd(module_record.RestrictRingDef)),
				Basic(),
			)
			product := a.Have(
				"so one product operation",
				"site_product⟨A:complex, B:B⟩(field_ring(modular_base)) = site_product(complex_ring)",
				By(products),
			)
			a.Show(
				"a power of a site tensor over a commutative ring is one",
				By(
					Normalized,
					ring,
					onX,
					product,
					unit,
					At(ModularPowerDef.Inst[B](), X, n),
					At(
						site_tensor.PowerOn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
						a.Term("field_ring(modular_base)"),
						S,
						X,
						n)),
			)
		}),
})}

// ModularPowerSucc: the (n + 1)-st power of a site tensor is the tensor times its n-th power.
var ModularPowerSucc = modularPowerSuccThm{family.Add(registry.ProofEntry{
	Name: "ModularPowerSucc",
	Key:  "prop_ade0f5c9aa095958",
	Build: family.Theorem("∀V:site_tensor(complex, B). ∀n:num. "+
		"    modular_power(V, suc(n)) = site_product(complex_ring, V, modular_power(V, n))",
		func(a *Argument, V *Expr[SiteTensor[Complex, B]], n *Expr[Nat]) {
			a.Do(
				Simp(Fwd(ModularPowerDef), Fwd(comm_monoid.MonoidPowDef)),
				Basic(),
			)
		}),
})}
