// coordinates.go — coordinates in an integral basis: an algebraic integer is
// the integer combination of the basis with its coordinates, and an embedding
// expands the same way.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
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
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateExpansion — an algebraic integer is the integer combination of an
// integral basis with its coordinates as coefficients, and its coordinates
// vanish past the degree.
var CoordinateExpansion = coordinateExpansionThm{family.Add(registry.ProofEntry{
	Name: "CoordinateExpansion",
	Key:  "prop_7ca35a3d3feb701c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "x = " +
			"module_sum(complex_add, " +
			"    &0, " +
			"    {j:num | j < nf_degree(K)}, " +
			"    λj:num. &real_of_int(nf_coordinates(K, b, x, j)) * b(j)) ∧ " +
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
				By(given, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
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
					At(ring_of_integers.RingOfIntegersIntegerModule.Inst[Complex](), K),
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

					hostIntegerEmbedding := l.Have(
						"The host integer map is the canonical complex integer embedding",
						"∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z))",
						By(given, At(HostIntegerMap, K)),
					)
					moduleNativeOperations := l.Have(
						"The integral module sum and scalar multiplication use the ambient operations",
						"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).add = "+
							"complex_add ∧ "+
							"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).zero = "+
							"complex_of_real(&0) ∧ "+
							"restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))).smul = "+
							"complex_mul",
						By(given, integerModuleOperations, HostComplexOperations.At(K)),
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
							activeIndex := l.Have(
								"j is below the degree",
								"j < nf_degree(K)",
								BySets(basisIndex),
							)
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
							chosenCoordinate := l.Have(
								"the j-th coordinate is the integer whose image is that coefficient",
								"c(j) = "+
									"integer_value(field_ring(K), "+
									"    module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
									"        restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
									"        image(b, {j:num | j < nf_degree(K)}), "+
									"        x, "+
									"        b(j)))",
								By(coordinatesDef, activeIndex),
							)
							l.Show(
								"reading an integer-image element as an integer and back is the identity",
								By(
									chosenCoordinate,
									coefficientInScalars,
									hostIntegerEmbedding.At(l.TermAs[Int]("c(j)")),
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
					nativeBasisExpansion := l.Have(
						"the module expansion, read with ℂ's operations",
						"x = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {j:num | j < nf_degree(K)}, "+
							"    λj:num. "+
							"        module_basis_coordinates(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
							"            restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
							"            image(b, {j:num | j < nf_degree(K)}), "+
							"            x, "+
							"            b(j)) * "+
							"        b(j))",
						By(indexedExpansion, moduleNativeOperations),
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
							nativeBasisExpansion,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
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
							inactive := l.Have(
								"an index at or above the degree is outside the basis range",
								"¬(j < nf_degree(K))",
								ByArith(bound))
							l.Show(
								"the chosen coordinates vanish there by their definition",
								By(inactive, coordinatesDef))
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
						"the coordinates of x are the chosen such sequence",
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
				"x = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))",
				By(given, equalCoordinates, CoordinateExpansion.At(K, b, x)),
			)
			expansionY := a.Have(
				"Expand y by its integral coordinates",
				"y = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, y, j))) * b(j))",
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
				By(given, FieldRingProjections.At(K), IntegerRingProjections.At(K)),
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
	Key:  "prop_2212e4ea92cac519",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x:complex. ∀u:(complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
			"u ∈ nf_embeddings(K)",
		},
		Conclusion: "u(x) = " +
			"module_sum(complex_add, " +
			"    &0, " +
			"    {j:num | j < nf_degree(K)}, " +
			"    λj:num. &real_of_int(nf_coordinates(K, b, x, j)) * u(b(j)))",
	},
		func(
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
				By(given, FieldRingProjections.At(K)),
			)
			rationalSubfield := a.Have(
				"The rational scalars form a subfield of the host",
				"field_on(K) ∧ subfield(K, rational_image(K))",
				By(given, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			rationalInField := a.Have(
				"The rational scalars lie in the host carrier",
				"rational_image(K) ⊆ K.carrier",
				By(
					rationalSubfield,
					At(field.SubfieldSubset.Inst[Complex](), K, a.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			integralExpansion := a.Have(
				"Expand the integer in its integral basis",
				"x = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))",
				By(given, CoordinateExpansion.At(K, b, x)),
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

					activeIndex := a.Have(
						"j is below the degree",
						"j < nf_degree(K)",
						BySets(basisIndex))
					basisVectorInField := a.Have(
						"b(j) lies in the host",
						"b(j) ∈ K.carrier",
						By(activeIndex, given, BasisInField.At(K, b, j)),
					)
					coordinateRational := a.Have(
						"the integer coefficient is a rational scalar",
						"complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) ∈ rational_image(K)",
						By(embeddingData),
					)
					a.Show(
						"the rational image lies in the host",
						BySets(coordinateRational, rationalInField, basisVectorInField))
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
							At(field.RingOn.Inst[Complex](), K),
							At(
								comm_ring.MulIn.Inst[Complex](),
								a.Term("field_ring(K)"),
								a.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								a.TermAs[Complex]("b(j)"))))
				}),
			)
			finiteIndices := a.Have(
				"The basis index set is finite",
				"finite({j:num | j < nf_degree(K)})",
				By(At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("nf_degree(K)"))),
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
					finiteIndices,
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
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
						a.TermAs[Op[Complex]]("complex_add"),
						a.TermAs[Complex]("complex_of_real(&0)"),
						a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. u(complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))")),
				))

		}),
})}
