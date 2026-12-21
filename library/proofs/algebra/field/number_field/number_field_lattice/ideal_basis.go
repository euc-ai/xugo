package number_field_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerDenominator — an invertible fractional ideal I of the host number
// field has a positive integer multiple m·I that is a nonzero ideal of 𝒪. Some
// nonzero d ∈ 𝒪 carries I into 𝒪; the principal ideal d𝒪 has finite index, so
// it holds a positive integer m = d·x with x ∈ 𝒪, and then m·I = x·(dI) lies in
// 𝒪.
var IntegerDenominator = integerDenominatorThm{family.Add(registry.ProofEntry{
	Name: "IntegerDenominator",
	Key:  "prop_cb11c545a66c704f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "∃m:num. " +
			"    0 < m ∧ " +
			"    ring_ideal(nf_integers(K), image(K.mul(integer_map(field_ring(K), m)), I)) ∧ " +
			"    image(K.mul(integer_map(field_ring(K), m)), I) ≠ {K.zero}",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertibleI Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.Have(
			"the integers of the host are its ring of integers 𝒪",
			"nf_integers(K).carrier = «O»",
			By(number_field_places.NfIntegersDef))
		O := a.TermAs[Set[Complex]]("«O»")
		invI := a.Have(
			"I is an invertible fractional ideal of 𝒪",
			"invertible_fractional(field_ring(K), «O», I)",
			By(invertibleI, integers))
		subringO := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integersInField := a.Have(
			"𝒪 lies in K",
			"«O» ⊆ K.carrier",
			By(subringO, comm_ring.SubringSubset, field.FieldRingDef))
		bounded := a.Have(
			"I is bounded",
			"bounded_fractional(field_ring(K), «O», I)",
			By(numberField, invI, number_ideals.NumberFractionalIdeals.Read(fieldK).At(I)))
		boundedParts := a.Conjuncts(
			a.Unfolded(bounded, integral_element.BoundedFractionalDef),
			"I is an 𝒪-submodule of K",
			"I is not zero",
			"some nonzero d ∈ 𝒪 carries I into 𝒪")
		submoduleI := boundedParts[0]
		d, denominator := a.UnpackAs[Complex](boundedParts[2], "d")
		dParts := a.Conjuncts(
			denominator,
			"d lies in 𝒪",
			"d is not zero",
			"dI lies in 𝒪")
		dInField := a.Have(
			"d lies in K",
			"d ∈ K.carrier",
			BySets(integersInField, dParts[0]))
		dm := a.MemberOf[on.Any](d, dInField)

		dO := a.TermAs[Set[Complex]]("image(K.mul(d), «O»)")
		principalInside := a.Have(
			"d𝒪 lies in 𝒪",
			"image(K.mul(d), «O») ⊆ «O»",
			BySets(subringO, dParts[0], comm_ring.SubringMul, field.FieldRingDef))
		principalSubmodule := a.Have(
			"d𝒪 is an 𝒪-submodule of K",
			"submodule(restrict_ring(field_ring(K), «O»), regular_module(field_ring(K)), image(K.mul(d), «O»))",
			By(
				subringO,
				fractional_ideal.SubringSubmodule.Read(fieldK).At(O, O),
				fractional_ideal.ScaleSubmodule.Read(fieldK).At(O, O, dm),
				set_order.SubsetRefl))
		principalNonzero := a.Have(
			"d𝒪 is invertible, so it is not zero",
			"image(K.mul(d), «O») ≠ {K.zero}",
			By(
				subringO,
				dParts[1],
				integersInField,
				fractional_ideal.InvertibleScale.Read(fieldK).At(O, O, dm),
				fractional_ideal.InvertibleFractionalNonzero.Read(fieldK).At(O, dO),
				set_order.SubsetRefl))
		principalIdeal := a.Have(
			"so d𝒪 is a nonzero ideal of 𝒪",
			"ring_ideal(restrict_ring(field_ring(K), «O»), image(K.mul(d), «O»))",
			By(
				subringO,
				principalSubmodule,
				principalInside,
				fractional_ideal.IntegralIdealFractional.Read(fieldK).At(O, dO)))
		integerParts := a.Conjuncts(
			GroupPremises(
				numberField,
				principalIdeal,
				principalNonzero,
				ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(dO)),
			"d𝒪 has finite index in 𝒪",
			"a positive integer lies in d𝒪")
		m, integer := a.UnpackAs[Nat](integerParts[1], "m")
		mParts := a.Conjuncts(
			integer,
			"m is positive",
			"m lies in d𝒪",
			"m𝒪 lies in d𝒪")
		x, factor := a.UnpackAs[Complex](
			a.Simplified(
				mParts[1],
				Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()))),
			"x")
		factorParts := a.Conjuncts(
			factor,
			"m = d·x",
			"x lies in 𝒪")
		xInField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(integersInField, factorParts[1]))
		xm := a.MemberOf[on.Any](x, xInField)
		IInField := a.Have(
			"I lies in K",
			"I ⊆ K.carrier",
			By(invI, fractional_ideal.InvertibleFractionalInField.At(K, O, I)))

		regroup := a.Have(
			"m·I is x·(dI)",
			"image(K.mul(integer_map(field_ring(K), m)), I) = image(K.mul(x), image(K.mul(d), I))",
			By(
				factorParts[0],
				comm_ring.MulCommOn.Read(field.RingOn.Read(fieldK)).At(dm, xm),
				fractional_ideal.ScaleScale.Read(fieldK).At(I, dm, xm),
				IInField))
		inside := a.Have(
			"so m·I lies in 𝒪",
			"image(K.mul(integer_map(field_ring(K), m)), I) ⊆ «O»",
			BySets(regroup, dParts[2], factorParts[1], subringO, comm_ring.SubringMul, field.FieldRingDef))
		characteristic := a.Have(
			"K has characteristic zero",
			"characteristic_zero(field_ring(K))",
			By(numberField, number_field.NumberFieldDef))
		ring := field.RingOn.Read(fieldK)
		mInField := a.Have(
			"m is a nonzero element of K",
			"integer_map(field_ring(K), m) ∈ K.carrier ∧ integer_map(field_ring(K), m) ≠ K.zero",
			By(
				characteristic,
				mParts[0],
				characteristic_zero.IntegerMapInCarrier.Read(ring),
				characteristic_zero.IntegerMapPositiveNonzero.Read(ring).At(m),
				field.FieldRingDef))
		mNonzero := a.Conjuncts(
			mInField,
			"m lies in K",
			"m is not zero")
		mm := a.MemberOf[on.Any](a.TermAs[Complex]("integer_map(field_ring(K), m)"), mNonzero[0])
		mI := a.TermAs[Set[Complex]]("image(K.mul(integer_map(field_ring(K), m)), I)")
		idealMI := a.Have(
			"an 𝒪-submodule of K inside 𝒪, m·I is an ideal of 𝒪",
			"ring_ideal(nf_integers(K), image(K.mul(integer_map(field_ring(K), m)), I))",
			By(
				subringO,
				submoduleI,
				inside,
				fractional_ideal.ScaleSubmodule.Read(fieldK).At(O, I, mm),
				fractional_ideal.IntegralIdealFractional.Read(fieldK).At(O, mI),
				number_field_places.NfIntegersDef))
		nonzeroMI := a.Have(
			"invertible with I, m·I is not zero",
			"image(K.mul(integer_map(field_ring(K), m)), I) ≠ {K.zero}",
			By(
				subringO,
				IInField,
				invI,
				mNonzero[1],
				fractional_ideal.InvertibleScale.Read(fieldK).At(O, I, mm),
				fractional_ideal.InvertibleFractionalNonzero.Read(fieldK).At(O, mI),
				set_order.SubsetRefl))
		a.Take(m)
		a.Show(
			"m is the integer sought",
			By(mParts[0], idealMI, nonzeroMI))
	}),
})}

// IntegralIdealLattice — a nonzero ideal J of 𝒪 in the host number field is a
// full integer lattice with an integer basis of [K:ℚ] elements. J has finite
// index in 𝒪, whose integer basis E has [K:ℚ] elements; read over ℤ itself, a
// submodule of finite index in a free module has a basis F as large as E. F
// spans J, so J is a lattice, and over ℚ it spans a subspace of K of dimension
// [K:ℚ], which is K.
var IntegralIdealLattice = integralIdealLatticeThm{family.Add(registry.ProofEntry{
	Name: "IntegralIdealLattice",
	Key:  "prop_765d731488059498",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀J:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), J)",
			"J ≠ {K.zero}",
		},
		Conclusion: "full_integer_lattice(K, J) ∧ " +
			"(∃f:(num → complex). indexed_module_basis(«ℤ», restrict_module(«V», J), nf_degree(K), f))",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "ℚ", Text: "restrict_ring(field_ring(K), rational_image(K))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "Oint", Text: "scalar_restriction(integer_map(field_ring(K)), restrict_module(«V», «O»))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], J *Expr[Set[Complex]], host, ideal, nonzero Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		O := a.TermAs[Set[Complex]]("«O»")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		Z := a.TermAs[module_record.RingOps[Complex]]("«ℤ»")
		QR := a.TermAs[module_record.RingOps[Complex]]("«ℚ»")
		OJ := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(field_ring(K), «O»)")
		V := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
		VO := a.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», «O»)")
		VJ := a.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», J)")
		Oint := a.TermAs[module_record.ModuleOps[Int, Complex]]("«Oint»")
		ring := a.TermAs[module_record.RingOps[Complex]]("field_ring(K)")
		integers := a.TermAs[Set[Complex]]("integer_image(field_ring(K))")

		idealO := a.Have(
			"J is an ideal of 𝒪",
			"ring_ideal(restrict_ring(field_ring(K), «O»), J)",
			By(ideal, number_field_places.NfIntegersDef))
		closure := a.Conjuncts(
			GroupPremises(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)),
			"𝒪 is a subring of K",
			"𝒪 holds the integer image")
		subringO, integersInO := closure[0], closure[1]
		scalars := a.Conjuncts(
			a.Have(
				"K has characteristic zero, contains ℚ, and is an "+
					"integer module and a finite-dimensional rational space",
				"characteristic_zero(field_ring(K)) ∧ "+
					"subfield(K, rational_image(K)) ∧ "+
					"module_on(«ℤ», «V») ∧ "+
					"module_on(«ℚ», «V») ∧ "+
					"finite_dimensional(«ℚ», «V»)",
				By(numberField, number_field.NumberFieldScalars.Read(fieldK), number_field.NumberFieldDef)),
			"K has characteristic zero",
			"ℚ is a subfield of K",
			"K is an integer module",
			"K is a rational space",
			"K has finite rational dimension")
		characteristic, subfieldQ, moduleZ, moduleQ, finiteQ :=
			scalars[0], scalars[1], scalars[2], scalars[3], scalars[4]
		lattice := a.Conjuncts(
			GroupPremises(numberField, ring_of_integers.RingOfIntegersFreeRankN.Read(fieldK)),
			"𝒪 is a full integer lattice",
			"𝒪 has a finite integer basis of [K:ℚ] elements")
		E, basisFacts := a.UnpackAs[Set[Complex]](lattice[1], "E")
		basisO := a.Conjuncts(
			basisFacts,
			"E is finite",
			"E is an integer basis of 𝒪",
			"E is a rational basis of K",
			"E has [K:ℚ] elements")

		submoduleO := a.Have(
			"𝒪 is an integer submodule of K",
			"submodule(«ℤ», «V», «O»)",
			By(subringO, integersInO, fractional_ideal.SubringSubmodule.Read(fieldK).At(integers, O)))
		moduleO := a.Have(
			"so 𝒪 is an integer module",
			"module_on(«ℤ», restrict_module(«V», «O»))",
			By(moduleZ, submoduleO, submodule.SubmoduleModuleOn))
		idealParts := a.Conjuncts(
			a.Have(
				"an ideal of 𝒪 is an 𝒪-submodule of K inside 𝒪",
				"submodule(restrict_ring(field_ring(K), «O»), «V», J) ∧ J ⊆ «O»",
				By(subringO, idealO, fractional_ideal.IntegralIdealFractional.Read(fieldK).At(O, J))),
			"J is an 𝒪-submodule of K",
			"J lies in 𝒪")
		submoduleJ := a.Have(
			"J is an integer submodule of K",
			"submodule(«ℤ», «V», J)",
			By(
				idealParts[0],
				integersInO,
				submodule.SubmoduleRestrictScalars.At(OJ, V, J, Z),
				module_record.RestrictRingDef))
		submoduleJO := a.Have(
			"and of 𝒪",
			"submodule(«ℤ», restrict_module(«V», «O»), J)",
			By(submoduleJ, idealParts[1], submodule.SubmoduleRestrict))
		overIntegers := a.Conjuncts(
			a.Have(
				"read over ℤ itself, 𝒪 is a module with basis E and J a submodule",
				"module_on(int_ring, «Oint») ∧ module_basis(int_ring, «Oint», E) ∧ submodule(int_ring, «Oint», J)",
				By(
					characteristic,
					moduleO,
					basisO[1],
					submoduleJO,
					field.RingOn.Read(fieldK),
					int_lattice.IntegerScalarRestriction.At(ring, VO))),
			"𝒪 is an integer module",
			"E is a basis of it",
			"J is a submodule of it")
		finiteIndex := a.Have(
			"J has finite index in 𝒪",
			"finite(left_cosets(K.add, «O», J))",
			By(numberField, idealO, nonzero, ring_of_integers.NonzeroIdealFiniteIndex.Read(fieldK).At(J)))
		F, fullRank := a.ObtainAs[Set[Complex]](
			"so J has an integer basis F as large as E",
			"∃F:set(complex). "+
				"    finite(F) ∧ module_basis(int_ring, restrict_module(«Oint», J), F) ∧ card(F) = card(E)",
			By(
				overIntegers[0],
				basisO[0],
				overIntegers[1],
				overIntegers[2],
				finiteIndex,
				int_lattice.FullRankIffFiniteIndex.At(Oint, E, J),
				module_record.ScalarRestrictionDef))
		basisJ := a.Conjuncts(
			fullRank,
			"F is finite",
			"F is a basis of J over ℤ",
			"F has as many elements as E")
		moduleJ := a.Have(
			"J is an integer module",
			"module_on(«ℤ», restrict_module(«V», J))",
			By(moduleZ, submoduleJ, submodule.SubmoduleModuleOn))
		sameModule := a.Have(
			"J read over ℤ is J read over the integer image",
			"restrict_module(«Oint», J) = "+
				"scalar_restriction(integer_map(field_ring(K)), restrict_module(«V», J))",
			Simp(Fwd(module_record.ScalarRestrictionDef), Fwd(module_record.RestrictModuleDef)),
			Refl())
		integerBasis := a.Have(
			"so F is an integer basis of J",
			"module_basis(«ℤ», restrict_module(«V», J), F)",
			By(
				characteristic,
				moduleJ,
				basisJ[1],
				sameModule,
				field.RingOn.Read(fieldK),
				int_lattice.IntegerScalarRestriction.At(ring, VJ)))
		size := a.Have(
			"F has [K:ℚ] elements",
			"card(F) = nf_degree(K)",
			By(basisJ[2], basisO[3], number_field_places.NfDegreeDef))

		integerLattice := a.Have(
			"spanned by the finite F, J is an integer lattice",
			"integer_lattice(field_ring(K), J)",
			By(
				submoduleJ,
				basisJ[0],
				integerBasis,
				int_lattice.IntegerLatticeDef,
				principal_ideal_domain.FinitelyGeneratedDef,
				linear_independence.BasisInCarrier,
				linear_independence.ModuleBasisDef))
		W := a.TermAs[Set[Complex]]("module_span(«ℚ», «V», J)")
		spanDimension := a.Have(
			"over ℚ, F is a basis of the span of J",
			"module_dim(«ℚ», restrict_module(«V», module_span(«ℚ», «V», J))) = card(F)",
			By(
				characteristic,
				integerLattice,
				basisJ[0],
				integerBasis,
				int_lattice.IntegerBasisRationalSpan.Read(fieldK).At(J, F)))
		JInField := a.Have(
			"J lies in K",
			"J ⊆ K.carrier",
			By(submoduleJ, submodule.SubmoduleSubset, module_record.RegularModuleDef))
		spanSubspace := a.Have(
			"the span of J is a rational subspace of K",
			"submodule(«ℚ», «V», module_span(«ℚ», «V», J))",
			By(moduleQ, JInField, submodule.SpanSubmodule.At(QR, V, J), module_record.RegularModuleDef))
		rationalField := a.Have(
			"ℚ is a field of scalars",
			"ring_subfield(«ℚ», K.inv, «ℚ».carrier)",
			By(subfieldQ, field.SubfieldRingSubfield.Read(fieldK).At(Q, Q), module_record.RestrictRingDef))
		fieldDimension := a.Have(
			"K has rational dimension [K:ℚ]",
			"module_dim(«ℚ», «V») = nf_degree(K)",
			By(
				number_field_places.NfDegreeDef,
				field_extension.ExtensionDegreeDef,
				module_record.RestrictModuleCarrier,
				module_record.RegularModuleDef,
				field.FieldRingDef))
		spanAll := a.Have(
			"a subspace of full dimension is K itself",
			"module_span(«ℚ», «V», J) = K.carrier",
			By(
				moduleQ,
				rationalField,
				finiteQ,
				spanSubspace,
				spanDimension,
				fieldDimension,
				size,
				module_dimension.SubmoduleDimEq.At(QR, V, a.TermAs[Fun[Complex, Complex]]("K.inv"), W),
				module_record.RegularModuleDef,
				field.FieldRingDef))
		full := a.Have(
			"so J is a full integer lattice",
			"full_integer_lattice(K, J)",
			By(integerLattice, spanAll, int_lattice.FullIntegerLatticeDef))
		indexed := a.Have(
			"listed in order, F is a basis of [K:ℚ] elements",
			"∃f:(num → complex). indexed_module_basis(«ℤ», restrict_module(«V», J), nf_degree(K), f)",
			By(Normalized, basisJ[0], integerBasis, size, linear_independence.FiniteBasisIndexed.At(Z, VJ, F)))
		a.Show(
			"these are the two assertions",
			By(full, indexed))
	}),
})}

// ScaledIndexedBasis — multiplying an integer submodule M of the host number
// field by a nonzero c carries an integer basis of M to an integer basis of cM.
// Multiplication by c is integer-linear and one-to-one on K, so it is an
// isomorphism of M onto cM, and an isomorphism carries a basis to a basis.
var ScaledIndexedBasis = scaledIndexedBasisThm{family.Add(registry.ProofEntry{
	Name: "ScaledIndexedBasis",
	Key:  "prop_3134c27936afacd5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀M:set(complex). ∀c:complex. ∀n:num. ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"submodule(«ℤ», «V», M)",
			"c ∈ K.carrier",
			"c ≠ K.zero",
			"indexed_module_basis(«ℤ», restrict_module(«V», M), n, b)",
		},
		Conclusion: "indexed_module_basis(«ℤ», " +
			"    restrict_module(«V», image(K.mul(c), M)), " +
			"    n, " +
			"    λj:num. K.mul(c, b(j)))",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		M *Expr[Set[Complex]],
		c *Expr[Complex],
		n *Expr[Nat],
		b *Arrow[Nat, Complex],
		host, submoduleM, cIn, cNonzero, basis Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integerSubring := a.Have(
			"the integer image is a subring of K",
			"subring(field_ring(K), integer_image(field_ring(K)))",
			By(
				numberField,
				number_field.NumberFieldScalars.Read(fieldK),
				int_lattice.IntegerRationalImagesStructure.Read(fieldK)))
		integersInField := a.Have(
			"the integer image lies in K",
			"integer_image(field_ring(K)) ⊆ K.carrier",
			By(integerSubring, comm_ring.SubringSubset, field.FieldRingDef))
		Z := a.TermAs[module_record.RingOps[Complex]]("«ℤ»")
		V := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
		VM := a.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», M)")
		VcM := a.TermAs[module_record.ModuleOps[Complex, Complex]](
			"restrict_module(«V», image(K.mul(c), M))")
		scale := a.TermAs[Fun[Complex, Complex]]("K.mul(c)")
		carrier := a.TermAs[Set[Complex]]("K.carrier")

		linear := a.Have(
			"multiplication by c is integer-linear on K",
			"module_homomorphism(«ℤ», «V», «V», K.mul(c))",
			By(
				integerSubring,
				integersInField,
				cIn,
				module.RegularModuleOn.Read(field.RingOn.Read(fieldK)),
				module_homomorphism.ScalingLinearOverSubring.At(
					a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"),
					carrier,
					a.TermAs[Set[Complex]]("integer_image(field_ring(K))"),
					V,
					c),
				module_record.RestrictRingCarrier,
				module_record.RegularModuleDef,
				field.FieldRingDef))
		MInField := a.Have(
			"M lies in K",
			"M ⊆ K.carrier",
			By(submoduleM, submodule.SubmoduleSubset, module_record.RegularModuleDef, field.FieldRingDef))
		cm := a.MemberOf[on.Any](c, cIn)
		oneToOne := a.Have(
			"multiplication by the nonzero c is one-to-one on M",
			"injective_on(M, K.mul(c))",
			By(
				cNonzero,
				MInField,
				field.MulBijective.Read(fieldK).At(cm),
				functions.InjectiveOnSubset.At(scale, M, carrier)))
		linearOnM := a.Have(
			"so it is integer-linear on M",
			"module_homomorphism(«ℤ», restrict_module(«V», M), «V», K.mul(c))",
			By(linear, submoduleM, module_homomorphism.HomRestrictSource.At(Z, V, V, scale, M)))
		isomorphism := a.Have(
			"an isomorphism of M onto cM",
			"module_isomorphism(«ℤ», "+
				"    restrict_module(«V», M), "+
				"    restrict_module(«V», image(K.mul(c), M)), "+
				"    K.mul(c))",
			By(
				linearOnM,
				oneToOne,
				module_record.RestrictModuleFields,
				module_homomorphism.IsomorphismOntoImage.At(Z, VM, V, scale)))
		a.Show(
			"which carries the basis b of M to the basis c·b of cM",
			By(
				isomorphism,
				basis,
				linear_independence.IndexedBasisTransport.At(Z, VM, VcM, scale, n, b),
				functions.ComposeApply))
	}),
})}

// IdealIntegerBasis — an invertible fractional ideal I of the host number field
// has an integer basis b of [K:ℚ] elements, all in K. A positive integer m makes
// mI a nonzero ideal of 𝒪, which has an integer basis of [K:ℚ] elements, and
// multiplication by m⁻¹ carries that basis back to a basis of I.
var IdealIntegerBasis = idealIntegerBasisThm{family.Add(registry.ProofEntry{
	Name: "IdealIntegerBasis",
	Key:  "prop_9016699cd873f984",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "∃b:(num → complex). " +
			"    indexed_module_basis(«ℤ», restrict_module(«V», I), nf_degree(K), b) ∧ " +
			"    (∀j:num. j < nf_degree(K) ⇒ b(j) ∈ K.carrier)",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertibleI Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.Have(
			"the integers of the host are its ring of integers 𝒪",
			"nf_integers(K).carrier = «O»",
			By(number_field_places.NfIntegersDef))
		O := a.TermAs[Set[Complex]]("«O»")
		OJ := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(field_ring(K), «O»)")
		Z := a.TermAs[module_record.RingOps[Complex]]("«ℤ»")
		V := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
		VI := a.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», I)")
		degree := a.TermAs[Nat]("nf_degree(K)")

		m, denominator := a.UnpackAs[Nat](
			GroupPremises(host, invertibleI, At(IntegerDenominator, K, I)),
			"m")
		denominatorParts := a.Conjuncts(
			denominator,
			"m is positive",
			"mI is an ideal of 𝒪",
			"mI is not zero")
		mI := a.TermAs[Set[Complex]]("image(K.mul(integer_map(field_ring(K), m)), I)")
		lattice := a.Conjuncts(
			GroupPremises(host, denominatorParts[1], denominatorParts[2], At(IntegralIdealLattice, K, mI)),
			"mI is a full integer lattice",
			"mI has an integer basis of [K:ℚ] elements")
		f, basisMI := a.UnpackAs[Fun[Nat, Complex]](lattice[1], "f")

		subringO := a.Have(
			"𝒪 is a subring of K holding the integer image",
			"subring(field_ring(K), «O») ∧ integer_image(field_ring(K)) ⊆ «O»",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		moduleMI := a.Have(
			"mI is an 𝒪-submodule of K",
			"submodule(restrict_ring(field_ring(K), «O»), «V», image(K.mul(integer_map(field_ring(K), m)), I))",
			By(
				subringO,
				denominatorParts[1],
				number_field_places.NfIntegersDef,
				fractional_ideal.IntegralIdealFractional.Read(fieldK).At(O, mI)))
		submoduleMI := a.Have(
			"so mI is an integer submodule of K",
			"submodule(«ℤ», «V», image(K.mul(integer_map(field_ring(K), m)), I))",
			By(
				moduleMI,
				subringO,
				submodule.SubmoduleRestrictScalars.At(OJ, V, mI, Z),
				module_record.RestrictRingDef))
		characteristic := a.Have(
			"K has characteristic zero",
			"characteristic_zero(field_ring(K))",
			By(numberField, number_field.NumberFieldDef))
		ring := field.RingOn.Read(fieldK)
		mIn := a.Conjuncts(
			a.Have(
				"m is a nonzero element of K",
				"integer_map(field_ring(K), m) ∈ K.carrier ∧ integer_map(field_ring(K), m) ≠ K.zero",
				By(
					characteristic,
					denominatorParts[0],
					characteristic_zero.IntegerMapInCarrier.Read(ring),
					characteristic_zero.IntegerMapPositiveNonzero.Read(ring).At(m),
					field.FieldRingDef)),
			"m lies in K",
			"m is not zero")
		mm := a.MemberOf[on.Any](a.TermAs[Complex]("integer_map(field_ring(K), m)"), mIn[0])
		inverse := field.InvIn.Read(fieldK).At(mm)
		inverseNonzero := a.Have(
			"so m⁻¹ is a nonzero element of K",
			"K.inv(integer_map(field_ring(K), m)) ≠ K.zero",
			By(mIn[1], field.InvEqZeroOn.Read(fieldK).At(mm)))
		scaledBack := a.Have(
			"multiplying by m⁻¹ carries the basis f of mI to a basis of m⁻¹·mI",
			"indexed_module_basis(«ℤ», "+
				"    restrict_module(«V», "+
				"        image(K.mul(K.inv(integer_map(field_ring(K), m))), "+
				"            image(K.mul(integer_map(field_ring(K), m)), I))), "+
				"    nf_degree(K), "+
				"    λj:num. K.mul(K.inv(integer_map(field_ring(K), m)), f(j)))",
			By(
				host,
				submoduleMI,
				inverse,
				inverseNonzero,
				basisMI,
				At(ScaledIndexedBasis, K, mI, inverse, degree, f)))
		invI := a.Have(
			"I is an invertible fractional ideal of 𝒪",
			"invertible_fractional(field_ring(K), «O», I)",
			By(invertibleI, integers))
		IInField := a.Have(
			"I lies in K",
			"I ⊆ K.carrier",
			By(invI, fractional_ideal.InvertibleFractionalInField.At(K, O, I)))
		cancel := a.Have(
			"and m⁻¹·mI is I",
			"image(K.mul(K.inv(integer_map(field_ring(K), m))), "+
				"    image(K.mul(integer_map(field_ring(K), m)), I)) = "+
				"I",
			By(mIn[1], IInField, fractional_ideal.ScaleCancel.Read(fieldK).At(I, mm)))
		basisI := a.Have(
			"so m⁻¹·f is an integer basis of I",
			"indexed_module_basis(«ℤ», "+
				"    restrict_module(«V», I), "+
				"    nf_degree(K), "+
				"    λj:num. K.mul(K.inv(integer_map(field_ring(K), m)), f(j)))",
			By(Normalized, scaledBack, cancel))
		b := a.TermAs[Fun[Nat, Complex]]("λj:num. K.mul(K.inv(integer_map(field_ring(K), m)), f(j))")
		a.Take(b)
		inField := a.Have(
			"each element of the basis lies in I, hence in K",
			"∀j:num. j < nf_degree(K) ⇒ K.mul(K.inv(integer_map(field_ring(K), m)), f(j)) ∈ K.carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				below := c.Assume()
				c.Show(
					"a basis element lies in the module",
					BySets(below, IInField, linear_independence.IndexedBasisInCarrier.At(Z, VI, degree, b, j), basisI))
			}))
		a.Show(
			"m⁻¹·f is the basis",
			By(basisI, inField))
	}),
})}

// IdealBasisDiscriminant — the discriminant of an integer basis b of an
// invertible fractional ideal I of the host number field has absolute value
// N(I)²·|d_K|. A positive integer m makes mI a nonzero ideal of 𝒪, with integer
// basis m·b; the discriminant of m·b is [𝒪:mI]²·d_K and is also m²ⁿ times that
// of b, while N(I) = [𝒪:mI]/mⁿ.
var IdealBasisDiscriminant = idealBasisDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "IdealBasisDiscriminant",
	Key:  "prop_8a84f17c580694f0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"indexed_module_basis(«ℤ», restrict_module(«V», I), nf_degree(K), b)",
		},
		Conclusion: "|basis_discriminant(K, nf_degree(K), b)| = " +
			"fractional_ideal_norm(K, I) ^ 2 * nf_discriminant(K)",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		b *Arrow[Nat, Complex],
		host, invertibleI, basis Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.Have(
			"the integers of the host are its ring of integers 𝒪",
			"nf_integers(K).carrier = «O»",
			By(number_field_places.NfIntegersDef))
		O := a.TermAs[Set[Complex]]("«O»")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		Z := a.TermAs[module_record.RingOps[Complex]]("«ℤ»")
		OJ := a.TermAs[module_record.RingOps[Complex]]("restrict_ring(field_ring(K), «O»)")
		V := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
		VI := a.TermAs[module_record.ModuleOps[Complex, Complex]]("restrict_module(«V», I)")
		degree := a.TermAs[Nat]("nf_degree(K)")
		ring := field.RingOn.Read(fieldK)

		invI := a.Have(
			"I is an invertible fractional ideal of 𝒪",
			"invertible_fractional(field_ring(K), «O», I)",
			By(invertibleI, integers))
		closure := a.Conjuncts(
			GroupPremises(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)),
			"𝒪 is a subring of K",
			"𝒪 holds the integer image")
		subringO, integersInO := closure[0], closure[1]
		scalars := a.Conjuncts(
			a.Have(
				"K has characteristic zero and contains ℚ, which holds the integer image",
				"characteristic_zero(field_ring(K)) ∧ "+
					"subfield(K, rational_image(K)) ∧ "+
					"integer_image(field_ring(K)) ⊆ rational_image(K)",
				By(numberField, number_field.NumberFieldScalars.Read(fieldK))),
			"K has characteristic zero",
			"ℚ is a subfield of K",
			"ℚ holds the integer image")
		characteristic, subfieldQ, integersInQ := scalars[0], scalars[1], scalars[2]

		m, denominator := a.UnpackAs[Nat](
			GroupPremises(host, invertibleI, At(IntegerDenominator, K, I)),
			"m")
		denominatorParts := a.Conjuncts(
			denominator,
			"m is positive",
			"mI is an ideal of 𝒪",
			"mI is not zero")
		positive := denominatorParts[0]
		c := a.TermAs[Complex]("integer_map(field_ring(K), m)")
		mI := a.TermAs[Set[Complex]]("image(K.mul(integer_map(field_ring(K), m)), I)")
		mb := a.TermAs[Fun[Nat, Complex]]("λj:num. K.mul(integer_map(field_ring(K), m), b(j))")
		fullMI := a.Conjuncts(
			GroupPremises(host, denominatorParts[1], denominatorParts[2], At(IntegralIdealLattice, K, mI)),
			"mI is a full integer lattice",
			"mI has an integer basis of [K:ℚ] elements")[0]

		integerM := a.Have(
			"m lies in the integer image",
			"integer_map(field_ring(K), m) ∈ integer_image(field_ring(K))",
			By(
				characteristic_zero.IntegerImageDef,
				set_image.FunInImage.At(
					a.TermAs[Fun[Int, Complex]]("integer_map(field_ring(K))"),
					a.TermAs[Set[Int]]("𝕌"),
					a.TermAs[Int]("int_of_num(m)")),
				set_basic.InUniv))
		mFacts := a.Conjuncts(
			a.Have(
				"m is a nonzero rational integer of K",
				"integer_map(field_ring(K), m) ∈ «O» ∧ "+
					"integer_map(field_ring(K), m) ∈ rational_image(K) ∧ "+
					"integer_map(field_ring(K), m) ∈ K.carrier ∧ "+
					"integer_map(field_ring(K), m) ≠ K.zero",
				BySets(
					integerM,
					integersInO,
					integersInQ,
					characteristic,
					positive,
					characteristic_zero.IntegerMapInCarrier.Read(ring),
					characteristic_zero.IntegerMapPositiveNonzero.Read(ring).At(m))),
			"m lies in 𝒪",
			"m is rational",
			"m lies in K",
			"m is not zero")
		cInO, cRational, cInField, cNonzero := mFacts[0], mFacts[1], mFacts[2], mFacts[3]

		submoduleI := a.Conjuncts(
			a.Unfolded(invI, fractional_ideal.InvertibleFractionalDef),
			"I is an 𝒪-submodule of K",
			"I times its inverse is 𝒪")[0]
		integerSubmoduleI := a.Have(
			"so I is an integer submodule of K",
			"submodule(«ℤ», «V», I)",
			By(
				submoduleI,
				integersInO,
				submodule.SubmoduleRestrictScalars.At(OJ, V, I, Z),
				module_record.RestrictRingDef))
		IInField := a.Have(
			"I lies in K",
			"I ⊆ K.carrier",
			By(invI, fractional_ideal.InvertibleFractionalInField.At(K, O, I)))
		scaled := a.Have(
			"m·b is an integer basis of mI",
			"indexed_module_basis(«ℤ», "+
				"    restrict_module(«V», image(K.mul(integer_map(field_ring(K), m)), I)), "+
				"    nf_degree(K), "+
				"    λj:num. K.mul(integer_map(field_ring(K), m), b(j)))",
			By(host, integerSubmoduleI, cInField, cNonzero, basis, At(ScaledIndexedBasis, K, I, c, degree, b)))
		insideO := a.Conjuncts(
			a.Have(
				"mI is an 𝒪-submodule inside 𝒪",
				"submodule(restrict_ring(field_ring(K), «O»), "+
					"    «V», "+
					"    image(K.mul(integer_map(field_ring(K), m)), I)) ∧ "+
					"image(K.mul(integer_map(field_ring(K), m)), I) ⊆ «O»",
				By(
					subringO,
					denominatorParts[1],
					fractional_ideal.IntegralIdealFractional.Read(fieldK).At(O, mI),
					number_field_places.NfIntegersDef)),
			"mI is an 𝒪-submodule of K",
			"mI lies in 𝒪")[1]

		indexSquare := a.Conjuncts(
			GroupPremises(
				numberField,
				fullMI,
				insideO,
				scaled,
				discriminant.DiscriminantIndexSquare.Read(fieldK).At(mI, degree, mb)),
			"mI has finite index in 𝒪",
			"the discriminant of m·b is [𝒪:mI]²·d_K")[1]
		r, rDef := a.LetAs[Nat](
			"r", "card(left_cosets(K.add, «O», image(K.mul(integer_map(field_ring(K), m)), I)))")
		bInField := a.Have(
			"the basis b lies in K",
			"∀i:num. i < nf_degree(K) ⇒ b(i) ∈ K.carrier",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				below := d.Assume()
				d.Show(
					"a basis element lies in I",
					BySets(below, IInField, linear_independence.IndexedBasisInCarrier.At(Z, VI, degree, b, i), basis))
			}))
		scaling := a.Have(
			"and it is m²ⁿ times the discriminant of b",
			"basis_discriminant(K, nf_degree(K), λj:num. K.mul(integer_map(field_ring(K), m), b(j))) = "+
				"K.mul(monoid_pow(K.mul, K.one, integer_map(field_ring(K), m), 2 * nf_degree(K)), "+
				"    basis_discriminant(K, nf_degree(K), b))",
			By(host, cRational, bInField, At(ScaledBasisDiscriminant, K, degree, b, c)))

		arithmetic := a.Conjuncts(
			GroupPremises(host, At(number_field_places.HostOperations, K)),
			"K adds as ℂ does",
			"K's zero is 0",
			"K negates as ℂ does",
			"K multiplies as ℂ does",
			"K's one is 1",
			"the integer z of K is the complex number z")
		mInt := a.TermAs[Int]("int_of_num(m)")
		dK := a.TermAs[Int]("integer_field_discriminant(K)")
		mComplex := a.Have(
			"m is the complex number m",
			"integer_map(field_ring(K), m) = complex_of_real(&m)",
			By(Normalized, arithmetic[5], real_int.OfNumBridge.At(m)))
		discriminantComplex := a.Have(
			"[𝒪:mI]²·d_K is that complex number",
			"integer_map(field_ring(K), &(r ^ 2) * integer_field_discriminant(K)) = "+
				"complex_of_real(&(r ^ 2) * real_of_int(integer_field_discriminant(K)))",
			By(
				arithmetic[5],
				real_int.MulBridge.At(
					a.TermAs[Int](
						"&(r ^ 2)"),
					dK),
				real_int.OfNumBridge.At(a.TermAs[Nat](
					"r ^ 2"))))
		complexEquation := a.Have(
			"in ℂ: m²ⁿ·disc(b) = [𝒪:mI]²·d_K",
			"complex_of_real(&m ^ (2 * nf_degree(K))) * basis_discriminant(K, nf_degree(K), b) = "+
				"complex_of_real(&(r ^ 2) * real_of_int(integer_field_discriminant(K)))",
			By(
				arithmetic[3],
				arithmetic[4],
				mComplex,
				discriminantComplex,
				indexSquare,
				scaling,
				complex_field.OfRealPow.At(a.TermAs[Real]("&m"), a.TermAs[Nat]("2 * nf_degree(K)"))))
		squarePower := a.Have(
			"m²ⁿ is the square of mⁿ",
			"&m ^ (2 * nf_degree(K)) = (&m ^ nf_degree(K)) ^ 2",
			By(
				real_pow.PowPow.At(a.TermAs[Real]("&m"), degree, a.TermAs[Nat]("2")),
				nat_arith.MulSym.At(degree, a.TermAs[Nat]("2"))))
		absolute := a.Have(
			"taking absolute values: (mⁿ)²·|disc(b)| = [𝒪:mI]²·|d_K|",
			"(&m ^ nf_degree(K)) ^ 2 * |basis_discriminant(K, nf_degree(K), b)| = "+
				"&(r ^ 2) * nf_discriminant(K)",
			ByArith(
				complexEquation,
				squarePower,
				NfDiscriminantDef.At(K),
				complex_abs.AbsMul.At(
					a.TermAs[Complex]("complex_of_real(&m ^ (2 * nf_degree(K)))"),
					a.TermAs[Complex]("basis_discriminant(K, nf_degree(K), b)")),
				complex_abs.AbsOfReal.At(a.TermAs[Real]("&m ^ (2 * nf_degree(K))")),
				complex_abs.AbsOfReal.At(
					a.TermAs[Real](
						"&(r ^ 2) * real_of_int(integer_field_discriminant(K))"))))

		finite := a.Have(
			"K is a finite extension of ℚ",
			"finite_extension(K, rational_image(K), K.carrier)",
			By(numberField, number_field.NumberFieldFiniteOverRationals.At(K)))
		fieldNorm := a.Have(
			"the norm of the rational m is mⁿ",
			"field_norm(field_ring(K), rational_image(K), integer_map(field_ring(K), m)) = "+
				"integer_map(field_ring(K), int_of_num(m) ^ nf_degree(K))",
			By(
				subfieldQ,
				finite,
				cRational,
				field_norm.FieldNormScalar.Read(fieldK).At(Q, c),
				number_field_places.NfDegreeDef,
				characteristic_zero.IntegerMapPow.Read(ring).At(mInt, degree),
				field.FieldRingDef))
		integerPower := a.TermAs[Int]("int_of_num(m) ^ nf_degree(K)")
		rationalPower := a.Have(
			"mⁿ is rational",
			"rational(real_of_int(int_of_num(m) ^ nf_degree(K)))",
			By(
				real_int.RepresentativeIsInteger.At(integerPower),
				rational.IntegerRational.At(a.TermAs[Real]("real_of_int(int_of_num(m) ^ nf_degree(K))"))))
		normValue := a.Have(
			"so |N(m)| is mⁿ",
			"rational_value(K, integer_map(field_ring(K), int_of_num(m) ^ nf_degree(K))) = "+
				"real_of_int(int_of_num(m) ^ nf_degree(K))",
			By(
				characteristic,
				rationalPower,
				rational_image.RationalEmbedding.Read(fieldK),
				rational_image.RationalValueDef))
		boundedI := a.Have(
			"I is bounded",
			"bounded_fractional(field_ring(K), «O», I)",
			By(numberField, invI, number_ideals.NumberFractionalIdeals.Read(fieldK).At(I)))
		normI := a.Have(
			"N(I) is [𝒪:mI] over |N(m)|",
			"fractional_ideal_norm(K, I) = "+
				"&number_ideal_norm(field_ring(K), image(K.mul(integer_map(field_ring(K), m)), I)) / "+
				"|rational_value(K, field_norm(field_ring(K), rational_image(K), integer_map(field_ring(K), m)))|",
			By(
				numberField,
				boundedI,
				cInO,
				cNonzero,
				insideO,
				ideal_norm.FractionalNormExtension.Read(fieldK).At(I, I)))
		mPositive := a.Have(
			"mⁿ is positive",
			"&0 < &m ^ nf_degree(K)",
			ByArith(positive, real_pow.PowPos.At(a.TermAs[Real]("&m"), degree)))
		normQuotient := a.Have(
			"so N(I) = [𝒪:mI]/mⁿ",
			"fractional_ideal_norm(K, I) = &r / &m ^ nf_degree(K)",
			ByArith(
				normI,
				fieldNorm,
				normValue,
				mPositive,
				rDef,
				ideal_norm.IdealNormDef.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"), mI),
				real_int.PowBridge.At(mInt, degree),
				real_int.OfNumBridge.At(m)))
		M, _ := a.LetAs[Real]("M", "&m ^ nf_degree(K)")
		a.LetAs[Real]("N", "fractional_ideal_norm(K, I)")
		a.Show(
			"so |disc(b)| = ([𝒪:mI]/mⁿ)²·|d_K| = N(I)²·|d_K|",
			ByArith(
				absolute,
				mPositive,
				normQuotient,
				real_pow.DivPow.At(
					a.TermAs[Real]("&r"),
					M,
					a.TermAs[Nat]("2")),
				real_pow.OfNumPow.At(
					r,
					a.TermAs[Nat]("2"))))
	}),
})}
