// coordinates.go — coordinates in an integral basis: an algebraic integer is
// the integer combination of the basis with its coordinates, and an embedding
// expands the same way; an integer combination is linear in its coefficients,
// the combinations of an integral basis are algebraic integers, and a
// combination of an integral basis determines its coefficients.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateExpansion — an algebraic integer is the integer combination of an
// integral basis with its coordinates as coefficients, and its coordinates
// vanish past the degree.
var CoordinateExpansion = coordinateExpansionThm{family.Add(registry.ProofEntry{
	Name: "CoordinateExpansion",
	Key:  "prop_c3f1f33a18315e84",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "x = nf_combination(b, nf_degree(K), nf_coordinates(K, b, x)) ∧ " +
			"(∀j:num. nf_degree(K) ≤ j ⇒ nf_coordinates(K, b, x, j) = 0)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			x *Expr[Complex],
			given Fact,
		) {
			numberField := a.Have(
				"K is a number field",
				"number_field(K) ∧ field_on(K)",
				By(given, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
			)
			integralBasisData := a.Have(
				"The integral basis is an indexed module basis over the integer image",
				"module_on(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
					"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))) ∧ "+
					"indexed_module_basis(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
					"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
					"    nf_degree(K), "+
					"    b)",
				By(
					numberField,
					given,
					ring_of_integers.RingOfIntegersIntegerModule.At(K),
					At(
						ring_of_integers.IntegralBasisDef.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Nat]("nf_degree(K)"),
						b)),
			)
			integerModuleOperations := a.Have(
				"The restricted regular module reads the host operations",
				"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).add = K.add ∧ "+
					"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).zero = K.zero ∧ "+
					"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).smul = K.mul ∧ "+
					"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).carrier = "+
					"ring_of_integers(field_ring(K)) ∧ "+
					"restrict_ring(field_ring(K), integer_image(field_ring(K))).carrier = integer_image(field_ring(K))",
				Simp(
					Fwd(module_record.RestrictModuleDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.RestrictRingDef.Inst[Complex]()),
					Fwd(module_record.RegularModuleDef.Inst[Complex]()),
					Fwd(field.FieldRingDef),
					Fwd(module_record.RingCarrierDef.Inst[Complex]()),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModSmulDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.ModCarrierDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef)),
				Basic(),
			)
			elementInModule := a.Have(
				"The integer x lies in the integral module carrier",
				"x ∈ restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).carrier",
				By(given, integerModuleOperations, IntegerRingProjections.At(K)),
			)
			basisImage := a.Have(
				"Identify the indexed basis image with the set of basis vectors",
				"image(b, {j:num | j < nf_degree(K)}) = {b(j):complex | j:num | j < nf_degree(K)}",
				BySets(),
			)
			finiteBasis := a.Have(
				"The set of basis vectors is a finite module basis",
				"finite(image(b, {j:num | j < nf_degree(K)})) ∧ "+
					"module_basis(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
					"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
					"    image(b, {j:num | j < nf_degree(K)}))",
				By(
					integralBasisData,
					basisImage,
					At(
						linear_independence.IndexedBasisImage.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
						a.Term("restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
						a.TermAs[Nat]("nf_degree(K)"),
						b),
				),
			)
			coefficientsInIntegerImage := a.Have(
				"Each basis coefficient lies in the scalar integer image",
				Statement{
					Binders: "∀e:complex.",
					Hypotheses: []string{
						"e ∈ image(b, {j:num | j < nf_degree(K)})",
					},
					Conclusion: "module_basis_coordinates( " +
						"    restrict_ring(field_ring(K), integer_image(field_ring(K))), " +
						"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), " +
						"    image(b, {j:num | j < nf_degree(K)}), " +
						"    x, " +
						"    e) ∈ " +
						"restrict_ring(field_ring(K), integer_image(field_ring(K))).carrier",
				},
				By(
					integralBasisData,
					finiteBasis,
					elementInModule,
					At(
						module_dimension.BasisCoordinatesSpec.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
						a.Term("restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
						a.TermAs[Set[Complex]]("image(b, {j:num | j < nf_degree(K)})"),
						x)),
			)
			indexedExpansion := a.Have(
				"Write x as its indexed module basis expansion",
				"x = "+
					"module_sum(restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).add, "+
					"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).zero, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. "+
					"        restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).smul( "+
					"            module_basis_coordinates( "+
					"                restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
					"                restrict_module(regular_module(field_ring(K)), "+
					"                    ring_of_integers(field_ring(K))), "+
					"                image(b, {j:num | j < nf_degree(K)}), "+
					"                x, "+
					"                b(j)), "+
					"            b(j)))",
				By(
					elementInModule,
					integralBasisData,
					At(
						module_dimension.IndexedBasisExpansion.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
						a.Term("restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
						a.TermAs[Nat]("nf_degree(K)"),
						b,
						x),
				),
			)
			a.Show(
				"read the module coefficients as integers",
				Derive(func(l *Argument) {
					coordinates, coordinatesDef := l.LetAs[Fun[Nat, Int]](
						"c", "λj:num. "+
							"    COND(j < nf_degree(K), "+
							"        integer_value(field_ring(K), "+
							"            module_basis_coordinates( "+
							"                restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
							"                restrict_module(regular_module(field_ring(K)), "+
							"                    ring_of_integers(field_ring(K))), "+
							"                image(b, {j:num | j < nf_degree(K)}), "+
							"                x, "+
							"                b(j))), "+
							"        0)")

					moduleNativeOperations := l.Have(
						"The integral module sum and scalar multiplication use the ambient operations",
						"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).add = "+
							"complex_add ∧ "+
							"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).zero = "+
							"complex_of_real(&0) ∧ "+
							"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).smul = "+
							"complex_mul",
						By(given, integerModuleOperations, HostOperations.At(K)),
					)
					coefficientIdentification := l.Have(
						"At an active index the integer coordinate is the module basis coefficient",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < nf_degree(K)}",
							},
							Conclusion: "complex_of_real(real_of_int(c(j))) = " +
								"module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), " +
								"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), " +
								"    image(b, {j:num | j < nf_degree(K)}), " +
								"    x, " +
								"    b(j))",
						},
						Derive(func(l *Argument) {
							l.FixAs[Nat]("j")
							basisIndex := l.Assume()
							coefficientInScalars := l.Have(
								"the module coefficient of b(j) lies in the integer image",
								"module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
									"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
									"    image(b, {j:num | j < nf_degree(K)}), "+
									"    x, "+
									"    b(j)) ∈ "+
									"integer_image(field_ring(K))",
								Derive(func(l *Argument) {
									basisVector := l.Have(
										"b(j) is a basis vector",
										"b(j) ∈ image(b, {j:num | j < nf_degree(K)})",
										BySets(basisIndex))
									l.Show(
										"coefficients of the integral module lie in the integer image",
										By(basisVector, coefficientsInIntegerImage.At(l.TermAs[Complex]("b(j)")), integerModuleOperations))
								}),
							)
							l.Show(
								"c(j) is the integer whose image is that coefficient: an "+
									"integer-image element read as an integer and back is itself",
								By(
									coordinatesDef,
									basisIndex,
									coefficientInScalars,
									given,
									HostIntegerMap.At(K, l.TermAs[Int]("c(j)")),
									At(
										characteristic_zero.IntegerValueRightInverse.Inst[Complex](),
										l.Term("field_ring(K)"),
										l.TermAs[Complex](
											"module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
												"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
												"    image(b, {j:num | j < nf_degree(K)}), "+
												"    x, "+
												"    b(j))")),
								))
						}),
					)
					summandIdentification := l.Have(
						"The two coefficient descriptions give equal basis summands",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < nf_degree(K)}",
							},
							Conclusion: "complex_of_real(real_of_int(c(j))) * b(j) = " +
								"module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), " +
								"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), " +
								"    image(b, {j:num | j < nf_degree(K)}), " +
								"    x, " +
								"    b(j)) * " +
								"b(j)",
						},
						By(coefficientIdentification),
					)
					integerExpansion := l.Have(
						"Substitute the integral coordinates in the expansion of x",
						"x = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {j:num | j < nf_degree(K)}, "+
							"    λj:num. complex_of_real(real_of_int(c(j))) * b(j))",
						By(
							summandIdentification,
							indexedExpansion,
							moduleNativeOperations,
							finite_sum.ModuleSumCongruence.At(
								l.TermAs[Op[Complex]]("complex_add"),
								l.TermAs[Complex]("complex_of_real(&0)"),
								l.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
								l.TermAs[Fun[Nat, Complex]]("λj:num. complex_of_real(real_of_int(c(j))) * b(j)"),
								l.TermAs[Fun[Nat, Complex]](
									"λj:num. "+
										"    module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
										"        restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
										"        image(b, {j:num | j < nf_degree(K)}), "+
										"        x, "+
										"        b(j)) * "+
										"    b(j)")),
						),
					)
					zeroPadding := l.Have(
						"The chosen coordinates vanish outside the basis range",
						"∀j:num. nf_degree(K) ≤ j ⇒ c(j) = 0",
						Derive(func(l *Argument) {
							l.FixAs[Nat]("j")
							bound := l.Assume()
							l.Show(
								"an index at or above the degree is outside the basis range, "+
									"where the chosen coordinates vanish by their definition",
								ByArith(bound, coordinatesDef))
						}),
					)
					l.Have(
						"some integer sequence, zero past the degree, expands x in the basis",
						"∃a:(num → int). "+
							"    x = "+
							"    module_sum(complex_add, "+
							"        &0, "+
							"        {j:num | j < nf_degree(K)}, "+
							"        λj:num. complex_of_real(real_of_int(a(j))) * b(j)) ∧ "+
							"    (∀j:num. nf_degree(K) ≤ j ⇒ a(j) = 0)",
						Witness(coordinates),
						By(zeroPadding, integerExpansion),
					)
					l.Show(
						"the combination with the coordinates of x is such a sum, "+
							"and the coordinates of x are the chosen such sequence",
						Unfold(NfCombinationDef),
						Unfold(NfCoordinatesDef))

				}))

		}),
})}

// CoordinateInjective — distinct algebraic integers have distinct coordinate
// sequences: each is recovered from its coordinates.
var CoordinateInjective = coordinateInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CoordinateInjective",
	Key:  "prop_8f20029a0365f762",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "injective_on(nf_integers(K).carrier, nf_coordinates(K, b))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], b *Arrow[Nat, Complex], given Fact) {
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			x := a.FixAs[Complex]("x")
			y := a.FixAs[Complex]("y")
			equalCoordinates := a.Assume()

			expansionX := a.Have(
				"Expand x by its integral coordinates",
				"x = nf_combination(b, nf_degree(K), nf_coordinates(K, b, x))",
				By(given, equalCoordinates, CoordinateExpansion.At(K, b, x)),
			)
			expansionY := a.Have(
				"Expand y by its integral coordinates",
				"y = nf_combination(b, nf_degree(K), nf_coordinates(K, b, y))",
				By(given, equalCoordinates, CoordinateExpansion.At(K, b, y)),
			)
			a.Show(
				"equal coordinates give equal expansions",
				By(equalCoordinates, expansionX, expansionY))

		}),
})}

// BasisInField — the members of an integral basis lie in the host.
var BasisInField = basisInFieldThm{family.Add(registry.ProofEntry{
	Name: "BasisInField",
	Key:  "prop_14467cff819345b0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀i:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"i < nf_degree(K)",
		},
		Conclusion: "b(i) ∈ K.carrier",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], b *Arrow[Nat, Complex], i *Expr[Nat], given Fact) {
			integralModuleCarrier := a.Have(
				"The integral module has the ring of integers as carrier",
				"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).carrier = "+
					"ring_of_integers(field_ring(K))",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			basisVectorIntegral := a.Have(
				"b(i) is an algebraic integer",
				"b(i) ∈ ring_of_integers(field_ring(K))",
				By(
					given,
					integralModuleCarrier,
					At(
						ring_of_integers.IntegralBasisDef.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Nat]("nf_degree(K)"),
						b),
					At(
						linear_independence.IndexedBasisInCarrier.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
						a.Term("restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
						a.TermAs[Nat]("nf_degree(K)"),
						b,
						i),
				),
			)
			integersInField := a.Have(
				"The ring of integers is contained in the host field",
				"ring_of_integers(field_ring(K)) ⊆ K.carrier",
				By(given, HostRingOperations.At(K), IntegerRingProjections.At(K)),
			)
			a.Show(
				"so it lies in the host",
				BySets(basisVectorIntegral, integersInField))

		}),
})}

// EmbedBasisExpansion — an embedding sends an algebraic integer to the integer
// combination of the embedded basis with its coordinates as coefficients.
var EmbedBasisExpansion = embedBasisExpansionThm{family.Add(registry.ProofEntry{
	Name: "EmbedBasisExpansion",
	Key:  "prop_f6a2cebc985953bd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x:complex. ∀u:(complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
			"u ∈ nf_embeddings(K)",
		},
		Conclusion: "u(x) = nf_combination(λj:num. u(b(j)), nf_degree(K), nf_coordinates(K, b, x))",
	},
		Opening(Unfold(NfCombinationDef), func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			x *Expr[Complex],
			u *Arrow[Complex, Complex],
			given Fact,
		) {
			embeddingData := a.Have(
				"The embedding preserves the ring operations and fixes the ordinary integers",
				"ring_homomorphism(field_ring(K), complex_ring, u) ∧ "+
					"(∀z:int. "+
					"    complex_of_real(real_of_int(z)) ∈ rational_image(K) ∧ "+
					"    u(complex_of_real(real_of_int(z))) = complex_of_real(real_of_int(z)))",
				By(given, EmbeddingsFixIntegers.At(K, u)),
			)
			nativeHostRing := a.Have(
				"The associated host ring uses native complex arithmetic",
				"field_ring(K).add = complex_add ∧ "+
					"field_ring(K).zero = complex_of_real(&0) ∧ "+
					"field_ring(K).mul = complex_mul ∧ "+
					"field_ring(K).carrier = K.carrier",
				By(given, HostRingOperations.At(K)),
			)
			rationalSubfield := a.Have(
				"The rational scalars form a subfield of the host",
				"field_on(K) ∧ subfield(K, rational_image(K))",
				By(given, NfHostDef.At(K), number_field.NumberFieldFiniteOverRationals.At(K)),
			)
			integralExpansion := a.Have(
				"Expand the integer in its integral basis",
				"x = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))",
				By(
					given,
					CoordinateExpansion.At(K, b, x),
					NfCombinationDef.At(
						b, a.TermAs[Nat]("nf_degree(K)"), a.TermAs[Fun[Nat, Int]]("nf_coordinates(K, b, x)"))),
			)
			factorsInCarrier := a.Have(
				"At each active index both factors lie in the host carrier",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) ∈ field_ring(K).carrier ∧ " +
						"b(j) ∈ field_ring(K).carrier",
				},
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					basisIndex := a.Assume()
					basisVectorInField := a.Have(
						"b(j) lies in the host",
						"b(j) ∈ K.carrier",
						By(basisIndex, given, BasisInField.At(K, b, j)),
					)
					a.Show(
						"the integer coefficient is a rational scalar, and the rational image lies in the host",
						BySets(
							embeddingData,
							rationalSubfield,
							field.SubfieldSubset.At(K, a.TermAs[Set[Complex]]("rational_image(K)")),
							basisVectorInField))
				}),
			)
			summandsInCarrier := a.Have(
				"The expansion summands lie in the host carrier",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j) ∈ " +
						"field_ring(K).carrier",
				},
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					basisIndex := a.Assume()
					a.Show(
						"the host is closed under multiplication",
						By(
							Normalized,
							basisIndex,
							factorsInCarrier.At(j),
							nativeHostRing,
							rationalSubfield,
							field.RingOn.At(K),
							At(
								comm_ring.MulIn.Inst[Complex](),
								a.Term("field_ring(K)"),
								a.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								a.TermAs[Complex]("b(j)"))))
				}),
			)
			nativeComplexRing := a.Have(
				"The complex ring uses the ambient arithmetic",
				"complex_ring.add = complex_add ∧ "+
					"complex_ring.zero = complex_of_real(&0) ∧ "+
					"complex_ring.mul = complex_mul",
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef)),
				Basic(),
			)
			embeddingOfSum := a.Have(
				"Apply the embedding to each basis summand",
				"u(x) = "+
					"module_sum(complex_ring.add, "+
					"    complex_ring.zero, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. u(complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)))",
				By(
					integralExpansion,
					embeddingData,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_degree(K)")),
					nativeHostRing,
					summandsInCarrier,
					At(
						ring_homomorphism.MapSum.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
						a.Term("field_ring(K)"),
						a.Term("complex_ring"),
						u,
						a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)")),
				),
			)
			embeddedSummands := a.Have(
				"The embedding fixes each coefficient and maps the vector",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "u(complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)) = " +
						"complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))",
				},
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					basisIndex := a.Assume()
					a.Show(
						"u is multiplicative and fixes the integer coefficient",
						By(
							Normalized,
							basisIndex,
							factorsInCarrier.At(j),
							nativeComplexRing,
							nativeHostRing,
							embeddingData,
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.Term("field_ring(K)"),
								a.Term("complex_ring"),
								u,
								a.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								a.TermAs[Complex]("b(j)"))))
				}),
			)
			a.Show(
				"the two sums agree term by term",
				By(
					embeddingOfSum,
					nativeComplexRing,
					embeddedSummands,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[Complex]]("complex_add"),
						a.TermAs[Complex]("complex_of_real(&0)"),
						a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. u(complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))")),
				))

		})),
})}

// IntegerCombinationLinear — an integer combination of complex numbers is
// linear in its coefficients: where f is g plus z times k below n, the
// combination with coefficients f is the one with g plus z times the one with
// k, since each term splits so and the constant z comes out of a sum.
var IntegerCombinationLinear = integerCombinationLinearThm{family.Add(registry.ProofEntry{
	Name: "IntegerCombinationLinear",
	Key:  "prop_d768c3039c2ab148",
	Build: family.Theorem(Statement{
		Binders: "∀b:(num → complex). ∀n:num. ∀f g k:(num → int). ∀z:int.",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ f(j) = g(j) + z * k(j)",
		},
		Conclusion: "nf_combination(b, n, f) = " +
			"nf_combination(b, n, g) + &real_of_int(z) * nf_combination(b, n, k)",
	}, func(
		arg *Argument,
		b *Arrow[Nat, Complex],
		n *Expr[Nat],
		f, g, k *Arrow[Nat, Int],
		z *Expr[Int],
		split Fact,
	) {
		termwise := arg.Have(
			"each term splits as its coefficient does",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "&real_of_int(f(j)) * b(j) = " +
					"&real_of_int(g(j)) * b(j) + &real_of_int(z) * (&real_of_int(k(j)) * b(j))",
			},
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				below := d.Assume()
				d.Show(
					"the integer identity f(j) = g(j) + z·k(j), read in ℂ",
					ByArith(
						below,
						split.At(j),
						real_int.AddBridge.At(g.Apply(j), d.TermAs[Int]("z * k(j)")),
						real_int.MulBridge.At(z, k.Apply(j)),
						complex_field.OfRealAdd.At(
							d.TermAs[Real]("real_of_int(g(j))"), d.TermAs[Real]("real_of_int(z) * real_of_int(k(j))")),
						complex_field.OfRealMul.At(d.TermAs[Real]("real_of_int(z)"), d.TermAs[Real]("real_of_int(k(j))"))))
			}))
		arg.Show(
			"so the sum of the terms splits, the constant z coming out of the second part",
			Unfold(NfCombinationDef),
			ByModuleSum(complex_field.CommRingOn, num_segment.FiniteBelowStrict.At(n), termwise))
	}),
})}

// IntegerCombinationIntegral — an integer combination of an integral basis is
// an algebraic integer: each term is the product of an integer of ℤ and a
// member of the basis, both algebraic integers, and the algebraic integers
// are closed under the sum.
var IntegerCombinationIntegral = integerCombinationIntegralThm{family.Add(registry.ProofEntry{
	Name: "IntegerCombinationIntegral",
	Key:  "prop_7a98967673021495",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀a:(num → int).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "nf_combination(b, nf_degree(K), a) ∈ nf_integers(K).carrier",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		b *Arrow[Nat, Complex],
		a *Arrow[Nat, Int],
		host, integral Fact,
	) {
		integers := arg.Have(
			"the integers of ℤ are algebraic integers of K",
			"∀z:int. complex_of_real(real_of_int(z)) ∈ nf_integers(K).carrier",
			BySets(
				host,
				NfHostDef.At(K),
				number_field.NumberFieldDef.At(K),
				integral_closure.IntegralClosureSubring.At(K),
				characteristic_zero.IntegerImageDef.At(arg.TermAs[RingOps[Complex]]("field_ring(K)")),
				HostComplexArithmetic.At(K)))
		basisIn := arg.Have(
			"so are the members of the basis",
			"∀i:num. i < nf_degree(K) ⇒ b(i) ∈ nf_integers(K).carrier",
			By(
				integral,
				ring_of_integers.IntegralBasisDef.At(
					arg.TermAs[RingOps[Complex]]("field_ring(K)"), arg.TermAs[Nat]("nf_degree(K)"), b),
				At(
					linear_independence.IndexedBasisInCarrier,
					arg.TermAs[RingOps[Complex]]("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
					arg.TermAs[module_record.ModuleOps[Complex, Complex]](
						"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
					arg.TermAs[Nat]("nf_degree(K)"),
					b),
				module_record.RestrictModuleFields.At(
					arg.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))"),
					arg.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))")),
				IntegerRingProjections.At(K)))
		ring := arg.Have(
			"the algebraic integers of K form a commutative ring",
			"comm_ring_on(nf_integers(K))",
			By(host, IntegersCommRing.At(K)))
		terms := arg.Have(
			"each term is a product of two algebraic integers",
			"∀i:num. i ∈ {i:num | i < nf_degree(K)} ⇒ &real_of_int(a(i)) * b(i) ∈ nf_integers(K).carrier",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				below := d.Assume()
				d.Show(
					"the ring of integers is closed under the product",
					By(
						Normalized,
						host,
						below,
						integers.At(a.Apply(i)),
						basisIn.At(i),
						HostComplexArithmetic.At(K),
						comm_ring.MulIn.Read(ring).AsFact().At(
							d.TermAs[Complex]("complex_of_real(real_of_int(a(i)))"), b.Apply(i))))
			}))
		sums := arg.Have(
			"and the sum of ℂ adds algebraic integers among themselves",
			"comm_monoid_on(nf_integers(K).carrier, complex_add, &0)",
			By(Normalized, host, HostComplexArithmetic.At(K), comm_ring.AddMonoidOn.Read(ring)))
		arg.Show(
			"so the finite sum of the terms is an algebraic integer",
			Unfold(NfCombinationDef),
			ByModuleSum(sums, terms, num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nf_degree(K)"))))
	}),
})}

// IntegerCombinationUnique — the integer coefficients of a combination of an
// integral basis are unique: two combinations that agree have the same
// coefficient at every index below the degree. Their difference is the
// combination with the differences of the coefficients (IntegerCombinationLinear),
// which vanishes, and the basis is independent over the integer scalars
// (IndexedBasisCombination).
var IntegerCombinationUnique = integerCombinationUniqueThm{family.Add(registry.ProofEntry{
	Name: "IntegerCombinationUnique",
	Key:  "prop_b08ac3831f5e47a0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀a c:(num → int). ∀j:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"nf_combination(b, nf_degree(K), a) = nf_combination(b, nf_degree(K), c)",
			"j < nf_degree(K)",
		},
		Conclusion: "a(j) = c(j)",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "lattice", Text: "restrict_module(regular_module(field_ring(K)), " +
				"    ring_of_integers(field_ring(K)))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		b *Arrow[Nat, Complex],
		a, c *Arrow[Nat, Int],
		j *Expr[Nat],
		host, integral, same, below Fact,
	) {
		basis := arg.Have(
			"the integral basis is an indexed basis of the algebraic integers over the integer scalars",
			"module_on(«scalars», «lattice») ∧ indexed_module_basis(«scalars», «lattice», nf_degree(K), b)",
			By(
				host,
				integral,
				NfHostDef.At(K),
				number_field.NumberFieldDef.At(K),
				ring_of_integers.RingOfIntegersIntegerModule.At(K),
				ring_of_integers.IntegralBasisDef.At(
					arg.TermAs[RingOps[Complex]]("field_ring(K)"), arg.TermAs[Nat]("nf_degree(K)"), b)))
		combinations := arg.Conjuncts(
			GroupPremises(
				basis,
				module_dimension.IndexedBasisCombination.At(
					arg.TermAs[RingOps[Complex]]("«scalars»"),
					arg.TermAs[module_record.ModuleOps[Complex, Complex]]("«lattice»"),
					arg.TermAs[Nat]("nf_degree(K)"),
					b)),
			"every algebraic integer of K is a combination of the basis",
			"and only zero coefficients combine to zero")
		independent := combinations[1]
		integers := arg.Have(
			"an integer z of ℤ is the integer scalar z of K",
			"∀z:int. complex_of_real(real_of_int(z)) ∈ integer_image(field_ring(K))",
			BySets(
				host,
				characteristic_zero.IntegerImageDef.At(arg.TermAs[RingOps[Complex]]("field_ring(K)")),
				HostOperations.At(K)))
		split := arg.Have(
			"a is a − c plus once c",
			"∀i:num. i < nf_degree(K) ⇒ a(i) = (a(i) - c(i)) + 1 * c(i)",
			ByArith())
		difference := arg.Have(
			"so the differences of the coefficients combine to zero",
			"nf_combination(b, nf_degree(K), λi:num. a(i) - c(i)) = &0",
			ByArith(
				split,
				same,
				At(
					IntegerCombinationLinear,
					b,
					arg.TermAs[Nat]("nf_degree(K)"),
					a,
					arg.TermAs[Fun[Nat, Int]]("λi:num. a(i) - c(i)"),
					c,
					arg.TermAs[Int]("1")),
				real_int.OfNumBridge.At(arg.TermAs[Nat]("1"))))
		zeroSum := arg.Unfolded(difference, NfCombinationDef)
		vanishes := arg.Have(
			"by independence the j-th difference is zero",
			"complex_of_real(real_of_int(a(j) - c(j))) = &0",
			By(
				host,
				integers,
				zeroSum,
				below,
				HostOperations.At(K),
				independent.At(arg.TermAs[Fun[Nat, Complex]]("λi:num. complex_of_real(real_of_int(a(i) - c(i)))"))))
		arg.Show(
			"so the two coefficients agree",
			ByArith(
				vanishes,
				complex_field.OfRealInjective.At(
					arg.TermAs[Real]("real_of_int(a(j) - c(j))"), arg.TermAs[Real]("&0")),
				real_int.SubBridge.At(a.Apply(j), c.Apply(j)),
				real_int.RepresentativeInjective.At(a.Apply(j), c.Apply(j))))
	}),
})}
