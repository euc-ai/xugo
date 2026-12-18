// ramification.go — the discriminant controls ramification in a number field:
// an element of the codifferent outside 𝒪 of prime order modulo 𝒪 makes the
// prime divide d_K, an algebraic integer whose square lies in p𝒪 has trace
// divisible by p, and these turn p ∈ P² for a maximal ideal P into p | d_K.

package different

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CodifferentPrimeTorsion — an element t of the codifferent 𝒪* of a number
// field outside 𝒪 with p·t in 𝒪, p prime, makes p divide the discriminant
// d_K. The class of t in the finite group 𝒪*/𝒪 has order p, and the order of
// that group is |d_K|.
var CodifferentPrimeTorsion = codifferentPrimeTorsionThm{family.Add(registry.ProofEntry{
	Name: "CodifferentPrimeTorsion",
	Key:  "prop_fcb60289a0c3e06f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀p:num. ∀t:A.",
		Hypotheses: []string{
			"number_field(L)",
			"nat_prime(p)",
			"t ∈ «D»",
			"t ∉ «O»",
			"integer_map(field_ring(L), &p) * t ∈ «O»",
		},
		Conclusion: "&p ∣ integer_field_discriminant(L)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "D", Text: "trace_dual(L, rational_image(L), «O», integer_image(field_ring(L)))"},
			{Name: "G", Text: "module_additive_group(regular_module(field_ring(L)))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		p *Expr[Nat],
		t *Expr[A],
		numberField, prime, dual, outside, multiple Fact,
	) {
		O := a.TermAs[Set[A]]("«O»")
		D := a.TermAs[Set[A]]("«D»")
		d := a.TermAs[Int]("integer_field_discriminant(L)")
		ring := field.RingOn.Read(L)

		index := a.Conjuncts(
			a.Have(
				"𝒪 has finite index |d_K| in 𝒪*",
				"finite(left_cosets(L.add, «D», «O»)) ∧ "+
					"card(left_cosets(L.add, «D», «O»)) = num_of_int(|integer_field_discriminant(L)|)",
				By(numberField, CodifferentIndexDiscriminant.Read(L))),
			"the index is finite",
			"the index is |d_K|")
		structure := a.Conjuncts(
			a.Have(
				"𝒪* is a fractional ideal containing 𝒪",
				"bounded_fractional(field_ring(L), «O», «D») ∧ «O» ⊆ «D»",
				By(numberField, CodifferentStructure.Read(L))),
			"𝒪* is a fractional ideal",
			"𝒪 lies in 𝒪*")
		subring := a.Have(
			"the algebraic integers form a subring of L",
			"subring(field_ring(L), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		subgroups := a.Conjuncts(
			a.Have(
				"both are subgroups of the additive group of L",
				"subgroup(«G», «D») ∧ subgroup(«G», «O»)",
				By(
					structure[0],
					subring,
					integral_element.BoundedFractionalDef,
					fractional_ideal.SubringSubmodule.Read(L).At(O, O),
					set_order.SubsetRefl,
					submodule.SubmoduleSubgroup)),
			"𝒪* is an additive subgroup",
			"𝒪 is an additive subgroup")
		abelian := a.Have(
			"the additive group of L is abelian",
			"abelian_group_on(«G»)",
			By(module.AddAbelianGroupOn.Read(module.RegularModuleOn.Read(ring))))
		operations := a.Have(
			"its operation is the addition of L",
			"«G».mul = L.add ∧ «G».one = L.zero",
			By(module_record.RegularModuleDef, field.FieldRingDef))
		inL := a.Have(
			"t lies in L",
			"t ∈ L.carrier",
			BySets(dual, trace_dual.TraceDualDef))
		copies := a.Have(
			"the n-fold sum of t is n·t",
			"∀n:num. monoid_pow(L.add, L.zero, t, n) = integer_map(field_ring(L), &n) * t",
			Derive(func(b *Argument) {
				b.Induct("n")
				b.Base(
					"no copies of t sum to zero, and 0·t is zero",
					ByArith(L, inL, comm_monoid.MonoidPowDef, characteristic_zero.IntegerMapHom.Read(ring)))
				b.Step(
					"one more copy of t adds t, and n + 1 maps to 1 plus the image of n",
					func(c *Argument, copiesN Fact) {
						successor := c.Have(
							"n + 1 maps to 1 plus the image of n",
							"integer_map(field_ring(L), &suc(n)) = L.one + integer_map(field_ring(L), &n)",
							Simp(Fwd(characteristic_zero.IntegerMapOfNum.Read(ring)), Fwd(comm_monoid.MonoidPowDef)),
							Refl())
						image := c.Have(
							"the image of n lies in L",
							"integer_map(field_ring(L), &n) ∈ L.carrier",
							BySets(characteristic_zero.IntegerMapHom.Read(ring), field.FieldRingDef))
						c.Show(
							"t + n·t = (1 + n)·t",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							successor.Rw(),
							copiesN.Rw(),
							ByArith(L, inL, image))
					})
			}))
		divides := a.Have(
			"the class of t in 𝒪*/𝒪 has order p, so p divides the index",
			"p ∣ card(left_cosets(L.add, «D», «O»))",
			By(
				subgroups[0],
				subgroups[1],
				structure[1],
				index[0],
				prime,
				dual,
				outside,
				multiple,
				copies.At(p),
				operations,
				group_isomorphism.PrimeOrderDividesIndex.Read(abelian).At(D, O, t, p)))
		a.Show(
			"that is, p divides |d_K| and so d_K",
			By(
				divides,
				index[1],
				int_divides.OfNumDivides.At(p, a.TermAs[Nat]("num_of_int(|integer_field_discriminant(L)|)")),
				int_embed.NumOfIntSection.At(a.TermAs[Int]("|integer_field_discriminant(L)|")),
				int_ring.AbsNonneg.At(d),
				int_divides.AbsDividend.At(a.TermAs[Int]("int_of_num(p)"), d)))
	}),
})}

// SquareZeroTraceDivisible — an algebraic integer y of a number field whose
// square lies in p𝒪, p prime, has trace divisible by p. Embed the rationals of
// L into ℂ; the image of the trace is the sum of the conjugates f(y) over the
// embeddings of L extending it. Each conjugate lies in the ring 𝔸 of complex
// numbers integral over ℤ, and its p-th power in p𝔸, so the p-th power of the
// trace does too. The trace being an integer m, mᵖ/p is a rational element of
// 𝔸, hence an integer k; then p, prime, divides m.
var SquareZeroTraceDivisible = squareZeroTraceDivisibleThm{family.Add(registry.ProofEntry{
	Name: "SquareZeroTraceDivisible",
	Key:  "prop_356c8cd7f9e20316",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀p:num. ∀y z:A.",
		Hypotheses: []string{
			"number_field(L)",
			"nat_prime(p)",
			"y ∈ «O»",
			"z ∈ «O»",
			"y * y = integer_map(field_ring(L), &p) * z",
		},
		Conclusion: "∃m:int. field_trace(L, rational_image(L), y) = integer_map(field_ring(L), &p * m)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "ℤ", Text: "integer_image(field_ring(complex_field_ops))"},
			{Name: "𝔸", Text: "integral_closure(restrict_ring(field_ring(complex_field_ops), «ℤ»), " +
				"    complex_field_ops.carrier)"},
			{Name: "p𝔸", Text: "image(complex_mul(complex_of_real(&p)), «𝔸»)"},
			{Name: "base", Text: "λx:A. complex_of_real(rational_value(L, x))"},
			{Name: "overQ", Text: "separable_embeddings(L, complex_field_ops, rational_image(L), «base»)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		p *Expr[Nat],
		y, z *Expr[A],
		numberField, prime, yInteger, zInteger, square Fact,
	) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		Q := a.TermAs[Set[A]]("rational_image(L)")
		ZL := a.TermAs[Set[A]]("integer_image(field_ring(L))")
		C := a.TermAs[FieldOps[complex_field.Complex]]("complex_field_ops")
		Zc := a.TermAs[Set[complex_field.Complex]]("«ℤ»")
		Qc := a.TermAs[Set[complex_field.Complex]]("rational_image(complex_field_ops)")
		base := a.TermAs[Fun[A, complex_field.Complex]]("«base»")
		multiples := a.TermAs[Set[complex_field.Complex]]("«p𝔸»")
		pC := a.TermAs[complex_field.Complex]("complex_of_real(&p)")
		one := a.TermAs[complex_field.Complex]("complex_of_real(&1)")
		two := a.TermAs[Nat]("2")
		complexRing := field.RingOn.Read(complex_field.FieldOn)

		scalars := a.Conjuncts(
			a.Have(
				"L has characteristic zero and contains ℚ, and ℤ is a subring inside ℚ",
				"characteristic_zero(field_ring(L)) ∧ "+
					"subfield(L, rational_image(L)) ∧ "+
					"integer_image(field_ring(L)) ⊆ rational_image(L) ∧ "+
					"subring(field_ring(L), integer_image(field_ring(L)))",
				By(
					numberField,
					number_field.NumberFieldScalars.Read(L),
					int_lattice.IntegerRationalImagesStructure.Read(L))),
			"L has characteristic zero",
			"ℚ is a subfield of L",
			"ℤ lies in ℚ",
			"ℤ is a subring of L")
		finite := a.Have(
			"L is finite over its rational image",
			"finite_extension(L, rational_image(L), L.carrier)",
			Simp(
				Fwd(field_extension.FiniteExtensionDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldRingDef)),
			By(
				numberField,
				number_field.NumberFieldDef.At(fieldL),
				module_record.RegularModuleDef,
				field.FieldRingDef))
		embedding := a.Have(
			"the rational value is a ring homomorphism on the rationals "+
				"of L, and so is its composite with ℝ ⊆ ℂ, the base embedding",
			"ring_homomorphism(restrict_ring(field_ring(L), rational_image(L)), "+
				"    field_ring(complex_field_ops), "+
				"    «base»)",
			By(
				Normalized,
				scalars[0],
				rational_image.RationalValueRingHomomorphism.Read(L),
				complex_field.OfRealRingHomomorphism,
				complex_field.ComplexFieldRing,
				At(
					ring_homomorphism.RingHomCompose.Inst(
						TypeBinder.BindA[A](), TypeBinder.BindB[Real](), TypeBinder.BindC[complex_field.Complex]()),
					a.Term("restrict_ring(field_ring(L), rational_image(L))"),
					a.Term("real_ring"),
					a.Term("complex_ring"),
					a.TermAs[Fun[A, Real]]("rational_value(L)"),
					a.TermAs[Fun[Real, complex_field.Complex]]("complex_of_real"))))

		integersSubring := a.Have(
			"the algebraic integers form a subring of L",
			"subring(field_ring(L), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		members := a.Conjuncts(
			a.Have(
				"y and z lie in L",
				"y ∈ L.carrier ∧ z ∈ L.carrier",
				BySets(yInteger, zInteger, integersSubring, comm_ring.SubringSubset, field.FieldRingDef)),
			"y lies in L",
			"z lies in L")
		traceParts := a.Conjuncts(
			a.Have(
				"ℂ being algebraically closed, the base image of the trace of y is the sum of its conjugates",
				"finite(«overQ») ∧ "+
					"«base»(field_trace(L, rational_image(L), y)) = "+
					"module_sum(complex_add, complex_of_real(&0), «overQ», λf:(A → complex). f(y))",
				By(
					scalars[0],
					L,
					members[0],
					scalars[1],
					finite,
					embedding,
					complex_field.FieldOn,
					complex_polynomial.AlgebraicallyClosed,
					At(algebraic_closure.AlgebraicallyClosedFieldOnIff.Inst[complex_field.Complex](), C),
					separable_trace_norm.TraceNormEmbeddings.At(fieldL, C, Q, base, y),
					separable_trace_norm.EmbeddingFibres.At(fieldL, C, Q, base),
					complex_field.ComplexFieldOpsDef)),
			"there are finitely many embeddings extending the base",
			"the base image of the trace is the sum of the conjugates")

		complexScalars := a.Conjuncts(
			a.Have(
				"in ℂ, ℤ is a principal ideal domain inside ℚ, with ℚ its field of fractions",
				"«ℤ» ⊆ rational_image(complex_field_ops) ∧ "+
					"subring(field_ring(complex_field_ops), «ℤ») ∧ "+
					"principal_ideal_domain(restrict_ring(field_ring(complex_field_ops), «ℤ»)) ∧ "+
					"fraction_field_carrier( "+
					"    restrict_ring(field_ring(complex_field_ops), rational_image(complex_field_ops)), «ℤ»)",
				By(
					complex_field.ComplexFieldCharacteristicZero,
					int_lattice.IntegerRationalImagesStructure.Read(complex_field.FieldOn))),
			"ℤ lies in ℚ",
			"ℤ is a subring of ℂ",
			"ℤ is a principal ideal domain",
			"ℚ is its field of fractions")
		complexRationals := a.Have(
			"ℚ is a subfield of ℂ",
			"subfield(complex_field_ops, rational_image(complex_field_ops))",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn)))
		algebraic := a.Conjuncts(
			a.Have(
				"the complex numbers integral over ℤ form a subring 𝔸 of ℂ containing ℤ",
				"subring(field_ring(complex_field_ops), «𝔸») ∧ «ℤ» ⊆ «𝔸»",
				By(complexScalars[1], integral_element.IntegralElementsSubring.Read(complex_field.FieldOn).At(Zc))),
			"𝔸 is a subring of ℂ",
			"ℤ lies in 𝔸")
		algebraicRing := a.Have(
			"𝔸 is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(complex_field_ops), «𝔸»))",
			By(algebraic[0], comm_ring.SubringRingOn.Read(complexRing)))

		integerMap := a.Conjuncts(
			characteristic_zero.IntegerMapHom.Read(complex_field.CommRingOn),
			"the integer map takes ℤ into ℂ",
			"it takes 0 to 0",
			"it takes 1 to 1",
			"it keeps sums and products",
			"it keeps negatives",
			"and it is the only additive map taking 1 to 1")
		complexIntegers := a.Have(
			"an integer k of ℂ is the real k: k ↦ k is additive and takes 1 to 1",
			"∀k:int. integer_map(field_ring(complex_field_ops), k) = complex_of_real(real_of_int(k))",
			By(
				integerMap[5].At(
					a.TermAs[Fun[Int, complex_field.Complex]]("λk:int. complex_of_real(real_of_int(k))")),
				complex_field.ComplexFieldRing,
				real_int.AddBridge,
				real_int.OfNumBridge.At(a.TermAs[Nat]("1")),
				complex_field.OfRealAdd,
				set_order.SubsetUniv))
		rationalIntegers := a.Have(
			"integers are rational",
			"∀k:int. rational(real_of_int(k))",
			By(real_int.RepresentativeIsInteger, rational.IntegerRational))
		integerValues := a.Have(
			"the base embedding sends the integer k of L to the integer k of ℂ",
			"∀k:int. «base»(integer_map(field_ring(L), k)) = integer_map(field_ring(complex_field_ops), k)",
			By(scalars[0], rational_image.RationalEmbedding.Read(L), rationalIntegers, complexIntegers))
		integersRational := a.Have(
			"the integers of L are rational",
			"∀k:int. integer_map(field_ring(L), k) ∈ rational_image(L)",
			BySets(scalars[2], characteristic_zero.IntegerImageDef))
		pValue := a.Have(
			"the integer p of ℂ is the complex number p",
			"integer_map(field_ring(complex_field_ops), &p) = complex_of_real(&p)",
			By(Normalized, complexIntegers, real_int.OfNumBridge.At(p)))
		pInteger := a.Have(
			"so p lies in 𝔸",
			"complex_of_real(&p) ∈ «𝔸»",
			BySets(pValue, algebraic[1], characteristic_zero.IntegerImageDef.Inst[complex_field.Complex]()))
		multiplesInside := a.Have(
			"p𝔸 lies in 𝔸",
			"«p𝔸» ⊆ «𝔸»",
			BySets(pInteger, algebraic[0], comm_ring.SubringMul, complex_field.ComplexFieldRing))
		algebraicIntegers := a.TermAs[Set[complex_field.Complex]]("«𝔸»")
		ideal := a.Have(
			"p𝔸 is an ideal of 𝔸",
			"ring_ideal(restrict_ring(field_ring(complex_field_ops), «𝔸»), «p𝔸»)",
			By(
				pInteger,
				algebraic[0],
				multiplesInside,
				set_basic.InUniv.At(pC),
				set_order.SubsetRefl.At(algebraicIntegers),
				complex_field.ComplexFieldOpsDef,
				At(
					fractional_ideal.SubringSubmodule.Read(complex_field.FieldOn),
					algebraicIntegers,
					algebraicIntegers),
				At(
					fractional_ideal.ScaleSubmodule.Read(complex_field.FieldOn),
					algebraicIntegers,
					algebraicIntegers,
					pC),
				fractional_ideal.IntegralIdealFractional.Read(complex_field.FieldOn).At(
					algebraicIntegers, multiples)))
		unit := a.Have(
			"1 lies in 𝔸, and p·1 = p",
			"complex_of_real(&1) ∈ «𝔸» ∧ complex_of_real(&p) * complex_of_real(&1) = complex_of_real(&p)",
			ByArith(algebraic[0], comm_ring.SubringOne, complex_field.ComplexFieldOpsDef, field.FieldRingDef))
		numeral := a.Have(
			"p·1 in 𝔸 is p, a multiple of p",
			"monoid_pow(restrict_ring(field_ring(complex_field_ops), «𝔸»).add, "+
				"    restrict_ring(field_ring(complex_field_ops), «𝔸»).zero, "+
				"    restrict_ring(field_ring(complex_field_ops), «𝔸»).one, "+
				"    p) ∈ "+
				"«p𝔸»",
			BySets(unit, complex_field.AddPowOne.At(p), complex_field.ComplexFieldRing))

		conjugates := a.Have(
			"each conjugate f(y) lies in 𝔸, its p-th power in p𝔸",
			Statement{
				Binders:    "∀f:(A → complex).",
				Hypotheses: []string{"f ∈ «overQ»"},
				Conclusion: "f(y) ∈ «𝔸» ∧ monoid_pow(complex_mul, complex_of_real(&1), f(y), p) ∈ «p𝔸»",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, complex_field.Complex]]("f")
				embeddingF := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(separable_trace_norm.SeparableEmbeddingsDef)),
					"f is a ring homomorphism of L into ℂ",
					"f extends the base",
					"f vanishes off L")
				integersF := b.Have(
					"so f sends the integer k of L to the integer k of ℂ",
					"∀k:int. f(integer_map(field_ring(L), k)) = integer_map(field_ring(complex_field_ops), k)",
					By(Normalized, embeddingF[1], integerValues, integersRational))
				fixesIntegers := b.Have(
					"and carries the integers of L onto those of ℂ",
					"image(f, integer_image(field_ring(L))) = «ℤ»",
					BySets(
						integersF,
						characteristic_zero.IntegerImageDef,
						characteristic_zero.IntegerImageDef.Inst[complex_field.Complex]()))
				integral := b.Have(
					"y and z are integral over ℤ",
					"integral_over(restrict_ring(field_ring(L), integer_image(field_ring(L))), y) ∧ "+
						"integral_over(restrict_ring(field_ring(L), integer_image(field_ring(L))), z)",
					BySets(yInteger, zInteger, integral_closure.RingOfIntegersDef))
				integersInL := b.Have(
					"ℤ lies in L",
					"integer_image(field_ring(L)) ⊆ L.carrier",
					By(scalars[3], comm_ring.SubringSubset, field.FieldRingDef))
				conjugateIntegral := b.Have(
					"an embedding keeps integrality over ℤ",
					"integral_over(restrict_ring(field_ring(complex_field_ops), «ℤ»), f(y)) ∧ "+
						"integral_over(restrict_ring(field_ring(complex_field_ops), «ℤ»), f(z))",
					By(
						embeddingF[0],
						fixesIntegers,
						integral,
						members[0],
						members[1],
						integersInL,
						L,
						complex_field.FieldOn,
						At(algebraic_closure.FieldEmbeddingIntegral, fieldL, C, f, ZL, y),
						At(algebraic_closure.FieldEmbeddingIntegral, fieldL, C, f, ZL, z)))
				images := b.Have(
					"so f(y) and f(z) lie in 𝔸",
					"f(y) ∈ «𝔸» ∧ f(z) ∈ «𝔸»",
					BySets(conjugateIntegral, integral_element.IntegralClosureDef, complex_field.ComplexFieldOpsDef))
				pL := b.TermAs[A]("integer_map(field_ring(L), &p)")
				pInL := b.Have(
					"the integer p of L lies in L, and f sends it to p",
					"integer_map(field_ring(L), &p) ∈ L.carrier ∧ "+
						"f(integer_map(field_ring(L), &p)) = complex_of_real(&p)",
					BySets(integersRational, scalars[1], field.SubfieldSubset, integersF, pValue))
				squareImage := b.Have(
					"f carries y² = p·z to f(y)² = p·f(z)",
					"f(y) * f(y) = complex_of_real(&p) * f(z)",
					By(
						square,
						members[0],
						members[1],
						pInL,
						At(ring_homomorphism.MapMul.Read(embeddingF[0]), y, y),
						At(ring_homomorphism.MapMul.Read(embeddingF[0]), pL, z),
						field.FieldRingDef))
				pSplit := b.Have(
					"p is at least 2",
					"p = 2 + (p - 2)",
					ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
				fy := b.TermAs[complex_field.Complex]("f(y)")
				rest := b.TermAs[complex_field.Complex]("monoid_pow(complex_mul, complex_of_real(&1), f(y), p - 2)")
				powerSplit := b.Have(
					"so f(y)ᵖ is f(y)² times f(y)ᵖ⁻²",
					"monoid_pow(complex_mul, complex_of_real(&1), f(y), p) = "+
						"monoid_pow(complex_mul, complex_of_real(&1), f(y), 2) * "+
						"monoid_pow(complex_mul, complex_of_real(&1), f(y), p - 2)",
					By(
						pSplit,
						complex_field.MulMonoid,
						comm_monoid.PowAdd.At(
							b.TermAs[Op[complex_field.Complex]]("complex_mul"),
							one,
							fy,
							two,
							b.TermAs[Nat]("p - 2"))))
				power := b.Have(
					"that is, p times f(z)·f(y)ᵖ⁻²",
					"monoid_pow(complex_mul, complex_of_real(&1), f(y), p) = "+
						"complex_of_real(&p) * (f(z) * monoid_pow(complex_mul, complex_of_real(&1), f(y), p - 2))",
					ByArith(
						powerSplit,
						Scaled(rest, squareImage),
						complex_field.MulMonoid,
						Scaled(rest, comm_monoid.PowTwo.At(b.TermAs[Op[complex_field.Complex]]("complex_mul"), one, fy))))
				cofactor := b.Have(
					"and f(z)·f(y)ᵖ⁻² lies in 𝔸",
					"f(z) * monoid_pow(complex_mul, complex_of_real(&1), f(y), p - 2) ∈ «𝔸»",
					By(
						images,
						algebraic[0],
						comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(algebraicRing)),
						comm_ring.SubringMul,
						complex_field.ComplexFieldRing))
				b.Show(
					"so f(y)ᵖ lies in p𝔸",
					BySets(images, cofactor, power))
			}))

		tracePower := a.Have(
			"modulo p𝔸 the p-th power of a sum is the sum of the p-th powers, "+
				"so the p-th power of the base image of the trace lies in p𝔸",
			"monoid_pow(complex_mul, complex_of_real(&1), «base»(field_trace(L, rational_image(L), y)), p) ∈ "+
				"«p𝔸»",
			By(
				ideal,
				prime,
				numeral,
				traceParts[0],
				conjugates,
				traceParts[1],
				finite_field.SumPrimePowerInIdeal.Read(algebraicRing).At(
					multiples,
					p,
					a.TermAs[Set[Fun[A, complex_field.Complex]]]("«overQ»"),
					a.TermAs[Fun[Fun[A, complex_field.Complex], complex_field.Complex]]("λf:(A → complex). f(y)"))))
		traceInteger := a.Have(
			"the trace of an algebraic integer is an integer",
			"field_trace(L, rational_image(L), y) ∈ integer_image(field_ring(L))",
			By(numberField, yInteger, ring_of_integers.IntegralTraceInInt.Read(L)))
		m, traceIsM := a.ObtainAs[Int](
			"call it m",
			"∃m:int. field_trace(L, rational_image(L), y) = integer_map(field_ring(L), m)",
			BySets(traceInteger, characteristic_zero.IntegerImageDef))
		mC := a.TermAs[complex_field.Complex]("integer_map(field_ring(complex_field_ops), m)")
		baseTrace := a.Have(
			"the base embedding sends the trace to the integer m of ℂ",
			"«base»(field_trace(L, rational_image(L), y)) = integer_map(field_ring(complex_field_ops), m)",
			By(Normalized, traceIsM, integerValues.At(m)))

		T, TDef := a.LetAs[complex_field.Complex](
			"T",
			"monoid_pow(complex_mul, complex_of_real(&1), integer_map(field_ring(complex_field_ops), m), p)")
		_, bParts := a.ObtainAs[complex_field.Complex](
			"so T = p·b for some b in 𝔸",
			"∃b:complex. b ∈ «𝔸» ∧ T = complex_of_real(&p) * b",
			BySets(tracePower, baseTrace, TDef))
		bFacts := a.Conjuncts(
			bParts,
			"b lies in 𝔸",
			"T = p·b")
		nonzero := a.Have(
			"p is not zero",
			"complex_of_real(&p) ≠ complex_of_real(&0)",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		quotient := a.Have(
			"so b = T/p",
			"b = T / complex_of_real(&p)",
			ByArith(bFacts[1], nonzero))
		mRational := a.Have(
			"the integer m of ℂ is rational",
			"integer_map(field_ring(complex_field_ops), m) ∈ rational_image(complex_field_ops)",
			BySets(complexScalars[0], characteristic_zero.IntegerImageDef.Inst[complex_field.Complex]()))
		pRational := a.Have(
			"so is p",
			"complex_of_real(&p) ∈ rational_image(complex_field_ops)",
			BySets(
				pValue,
				complexScalars[0],
				characteristic_zero.IntegerImageDef.Inst[complex_field.Complex]()))
		bRational := a.Have(
			"so b, a quotient of rationals, is rational",
			"b ∈ rational_image(complex_field_ops)",
			By(
				Normalized,
				quotient,
				TDef,
				mRational,
				pRational,
				complexRationals,
				complex_field.ComplexFieldOpsDef,
				At(field.SubfieldPowerIn.Read(complex_field.FieldOn), Qc, mC, p),
				At(field.SubfieldDiv.Read(complex_field.FieldOn), Qc, T, pC)))
		closed := a.Have(
			"ℤ, a principal ideal domain with field of fractions ℚ, is integrally closed in ℚ",
			"integrally_closed_in(restrict_ring(field_ring(complex_field_ops), «ℤ»), "+
				"    rational_image(complex_field_ops))",
			By(
				complexScalars[1],
				complexScalars[2],
				complexRationals,
				complexScalars[3],
				principal_ideal_domain.PrincipalIdealDomainIntegrallyClosed.Read(complex_field.FieldOn).At(Zc, Qc)))
		bIntegral := a.Have(
			"b, in 𝔸, is integral over ℤ",
			"integral_over(restrict_ring(field_ring(complex_field_ops), «ℤ»), b)",
			BySets(bFacts[0], integral_element.IntegralClosureDef))
		_, bIsK := a.ObtainAs[Int](
			"so b is an integer k",
			"∃k:int. b = integer_map(field_ring(complex_field_ops), k)",
			BySets(
				bIntegral,
				bRational,
				closed,
				integral_element.IntegrallyClosedDef,
				characteristic_zero.IntegerImageDef.Inst[complex_field.Complex]()))

		mapped := a.Have(
			"mᵖ and p·k have one image in ℂ",
			"integer_map(field_ring(complex_field_ops), m ^ p) = "+
				"integer_map(field_ring(complex_field_ops), &p * k)",
			By(
				TDef,
				bFacts[1],
				bIsK,
				pValue,
				At(characteristic_zero.IntegerMapPow.Read(complexRing), m, p),
				characteristic_zero.IntegerMapHom.Read(complexRing),
				complex_field.ComplexFieldOpsDef,
				field.FieldRingDef))
		powerEquation := a.Have(
			"so mᵖ = p·k, the integer map of ℂ being one-to-one",
			"m ^ p = &p * k",
			By(
				mapped,
				complex_field.ComplexFieldCharacteristicZero,
				complexRing,
				characteristic_zero.IntegerMapInjective.At(
					a.TermAs[characteristic_zero.RingOps[complex_field.Complex]]("field_ring(complex_field_ops)")),
				functions.InjectiveOnDef,
				set_basic.InUniv))
		primeIdeal := a.Have(
			"pℤ is a prime ideal",
			"prime_ideal(int_ring, image(λn:int. p * n, 𝕌))",
			By(
				prime,
				finite_field.IntegerPrimeIdealMaximal.At(p),
				finite_field.IntegerPrincipalIdeal.At(p),
				ring_ideal.MaximalIsPrime.Read(int_ring.CommRingOn)))
		powerIn := a.Have(
			"containing mᵖ",
			"monoid_pow(int_ring.mul, int_ring.one, m, p) ∈ image(λn:int. p * n, 𝕌)",
			BySets(powerEquation, int_pow.IntPowDef, int_ring.IntRingDef))
		multiple := a.Have(
			"so it contains m",
			"m ∈ image(λn:int. p * n, 𝕌)",
			By(
				primeIdeal,
				powerIn,
				int_ring.IntegerRingCarrierUniversal.At(m),
				At(
					ring_ideal.PrimeIdealPow.Read(int_ring.CommRingOn),
					a.TermAs[Set[Int]]("image(λn:int. p * n, 𝕌)"),
					m,
					p)))
		a.Show(
			"m = p·m′ for an integer m′",
			BySets(multiple, traceIsM))
	}),
})}

// RamifiedInverseElement — when p lies in P², P a maximal ideal of the ring of
// integers 𝒪 of a number field, there is an element t of the field outside 𝒪
// with t·P ⊆ 𝒪 and p·t ∈ P. P is a nonzero maximal ideal of finite index, so
// its inverse P⁻¹ strictly contains 𝒪; take t in P⁻¹ outside 𝒪. The elements
// y with y·t in P form a fractional ideal containing every product of two
// elements of P, so all of P², and p with them.
var RamifiedInverseElement = ramifiedInverseElementThm{family.Add(registry.ProofEntry{
	Name: "RamifiedInverseElement",
	Key:  "prop_7de079bb77ac14a4",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀p:num. ∀P:set(A).",
		Hypotheses: []string{
			"number_field(L)",
			"nat_prime(p)",
			"maximal_ideal(«R», P)",
			"integer_map(field_ring(L), &p) ∈ ideal_pow(«R», P, 2)",
		},
		Conclusion: "∃t:A. " +
			"    t ∈ L.carrier ∧ " +
			"    t ∉ «O» ∧ " +
			"    integer_map(field_ring(L), &p) * t ∈ P ∧ " +
			"    (∀w:A. w ∈ P ⇒ t * w ∈ «O»)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "R", Text: "restrict_ring(field_ring(L), «O»)"},
			{Name: "inverse", Text: "fractional_inverse(field_ring(L), «O», P)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		p *Expr[Nat],
		P *Expr[Set[A]],
		numberField, prime, maximal, pSquare Fact,
	) {
		O := a.TermAs[Set[A]]("«O»")
		R := a.TermAs[module_record.RingOps[A]]("«R»")
		ring := field.RingOn.Read(L)

		subring := a.Have(
			"the algebraic integers form a subring 𝒪 of L",
			"subring(field_ring(L), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		ringO := a.Have(
			"𝒪 is a commutative ring",
			"comm_ring_on(«R»)",
			By(subring, comm_ring.SubringRingOn.Read(ring)))
		integersInL := a.Have(
			"𝒪 lies in L",
			"«O» ⊆ L.carrier",
			By(subring, comm_ring.SubringSubset, field.FieldRingDef))
		ideal := a.Have(
			"P is an ideal of 𝒪",
			"ring_ideal(«R», P)",
			By(maximal, ring_ideal.MaximalIdealIdeal))

		inside := a.Have(
			"P lies in 𝒪",
			"P ⊆ «O»",
			By(ideal, ring_ideal.IdealSubset))
		timesO := a.Have(
			"P·𝒪 = P",
			"ideal_mul(«R», P, «O») = P",
			By(
				inside,
				ideal,
				ring_ideal.IdealMulOne.Read(ringO).At(P),
				ring_ideal.IdealMulComm.Read(ringO).At(P, O),
				set_order.SubsetRefl.At(O)))
		numerals := a.Have(
			"1 and 2 are successors",
			"suc(0) = 1 ∧ suc(1) = 2",
			ByArith())
		firstPower := a.Have(
			"so P¹ = P",
			"ideal_pow(«R», P, 1) = P",
			By(
				timesO,
				numerals,
				ring_ideal.IdealPowSuc.At(R, P, a.TermAs[Nat]("0")),
				ring_ideal.IdealPowZero.At(R, P)))
		square := a.Have(
			"and P² = P·P",
			"ideal_pow(«R», P, 2) = ideal_mul(«R», P, P)",
			By(Normalized, firstPower, numerals, ring_ideal.IdealPowSuc.At(R, P, a.TermAs[Nat]("1"))))
		pInP := a.Have(
			"P·P lies in P, so p lies in P",
			"integer_map(field_ring(L), &p) ∈ P",
			BySets(pSquare, square, ideal, ring_ideal.IdealMulSubsetInter.Read(ringO).At(P, P)))
		positive := a.Have(
			"p is positive",
			"0 < p",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		pNonzero := a.Have(
			"so p is not zero in L, which has characteristic zero",
			"integer_map(field_ring(L), &p) ≠ L.zero",
			By(
				numberField,
				number_field.NumberFieldScalars.Read(L),
				positive,
				characteristic_zero.IntegerMapPositiveNonzero.Read(ring).At(p),
				field.FieldRingDef))
		nonzeroP := a.Have(
			"so P is not zero",
			"P ≠ {L.zero}",
			BySets(pInP, pNonzero))
		finiteQuotients := a.Have(
			"every nonzero ideal of 𝒪 has finite index",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ finite(left_cosets(L.add, «O», H))",
			By(numberField, ring_of_integers.NonzeroIdealFiniteIndex.Read(L)))
		strict := a.Conjuncts(
			a.Have(
				"so the inverse P⁻¹ of the nonzero maximal P strictly contains 𝒪",
				"«O» ⊆ «inverse» ∧ «O» ≠ «inverse»",
				By(
					subring,
					finiteQuotients,
					maximal,
					nonzeroP,
					ideal_factorization.MaximalInverseStrict.Read(L).At(O, P))),
			"𝒪 lies in P⁻¹",
			"P⁻¹ is not 𝒪")
		_, tParts := a.ObtainAs[A](
			"take t in P⁻¹ outside 𝒪",
			"∃t:A. t ∈ «inverse» ∧ t ∉ «O»",
			BySets(strict[0], strict[1]))
		tFacts := a.Conjuncts(
			tParts,
			"t lies in P⁻¹",
			"t lies outside 𝒪")
		inverse := a.Have(
			"so t lies in L and carries P into 𝒪",
			"t ∈ L.carrier ∧ (∀w:A. w ∈ P ⇒ t * w ∈ «O»)",
			BySets(a.Simplified(tFacts[0], Fwd(fractional_ideal.FractionalInverseDef))))
		asFractional := a.Have(
			"the product of ideals of 𝒪 is their fractional product",
			"ideal_mul(«R», P, P) = fractional_mul(field_ring(L), «O», P, P)",
			By(subring, ideal, ideal_factorization.IntegralMulAsFractional.Read(L).At(O, P, P)))

		X, XDef := a.LetAs[Set[A]](
			"X", "{y:A | y ∈ L.carrier ∧ (∀n:A. n ∈ {t} ⇒ y * n ∈ P)}")
		fractionalP := a.Have(
			"P is a fractional ideal",
			"submodule(«R», regular_module(field_ring(L)), P)",
			By(subring, ideal, fractional_ideal.IntegralIdealFractional.Read(L).At(O, P)))
		singleton := a.Have(
			"{t} lies in L",
			"{t} ⊆ L.carrier",
			BySets(inverse))
		fractionalX := a.Have(
			"the elements y of L with y·t in P form a fractional ideal X",
			"submodule(«R», regular_module(field_ring(L)), X)",
			By(
				XDef,
				integersInL,
				fractionalP,
				singleton,
				fractional_ideal.ColonSubmodule.Read(L).At(O, P, a.TermAs[Set[A]]("{t}"))))
		products := a.Have(
			"X contains every product of two elements of P",
			"∀x y:A. x ∈ P ∧ y ∈ P ⇒ x * y ∈ X",
			Derive(func(c *Argument) {
				x := c.FixAs[A]("x")
				y := c.FixAs[A]("y")
				inP := c.Conjuncts(
					c.Assume(),
					"x lies in P",
					"y lies in P")
				integral := c.Have(
					"t·y, y and x lie in 𝒪",
					"t * y ∈ «O» ∧ y ∈ «O» ∧ x ∈ «O»",
					BySets(inverse, inP[1], inP[0], ideal, ring_ideal.IdealSubset))
				absorbed := c.Have(
					"so the ideal P holds t·y·x and x·y",
					"t * y * x ∈ P ∧ x * y ∈ P",
					By(integral, inP[0], inP[1], ideal, ring_ideal.RingIdealDef, field.FieldRingDef))
				inL := c.Have(
					"x, y and t lie in L",
					"x ∈ L.carrier ∧ y ∈ L.carrier ∧ t ∈ L.carrier",
					BySets(integral, integersInL, inverse))
				commute := c.Have(
					"and x·y·t = t·y·x",
					"x * y * t = t * y * x",
					ByArith(L, inL))
				c.Show(
					"so x·y lies in X",
					BySets(XDef, absorbed, commute, ideal, integersInL, ring_ideal.IdealSubset))
				_, _ = x, y
			}))
		squareInX := a.Have(
			"so X contains P²",
			"fractional_mul(field_ring(L), «O», P, P) ⊆ X",
			By(fractionalX, products, fractional_ideal.FractionalMulLeast.Read(L).At(O, P, P, X)))
		multiple := a.Have(
			"in particular p, so p·t lies in P",
			"integer_map(field_ring(L), &p) * t ∈ P",
			BySets(pSquare, square, asFractional, squareInX, XDef))
		a.Show(
			"t is the element sought",
			BySets(inverse, tFacts[1], multiple))
	}),
})}

// RamifiedDividesDiscriminant — if p lies in P², P a maximal ideal of the ring
// of integers 𝒪 of a number field, then p divides d_K. Take t outside 𝒪 with
// t·P ⊆ 𝒪 and p·t ∈ P. For b in 𝒪, y = b·p·t lies in P and y² = p·(t·b·y) with
// t·b·y in 𝒪, so p divides Tr(y) = p·Tr(t·b): Tr(t·b) is an integer. So t lies
// in the codifferent outside 𝒪, with p·t in 𝒪, and p divides d_K.
var RamifiedDividesDiscriminant = ramifiedDividesDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "RamifiedDividesDiscriminant",
	Key:  "prop_617803c36a7a8e5a",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀p:num. ∀P:set(A).",
		Hypotheses: []string{
			"number_field(L)",
			"nat_prime(p)",
			"maximal_ideal(«R», P)",
			"integer_map(field_ring(L), &p) ∈ ideal_pow(«R», P, 2)",
		},
		Conclusion: "&p ∣ integer_field_discriminant(L)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "R", Text: "restrict_ring(field_ring(L), «O»)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		p *Expr[Nat],
		P *Expr[Set[A]],
		numberField, prime, maximal, pSquare Fact,
	) {
		R := a.TermAs[module_record.RingOps[A]]("«R»")
		Q := a.TermAs[Set[A]]("rational_image(L)")
		pL := a.TermAs[A]("integer_map(field_ring(L), &p)")
		ring := field.RingOn.Read(L)

		t, tParts := a.ObtainAs[A](
			"take t in L outside 𝒪 with t·P ⊆ 𝒪 and p·t ∈ P",
			"∃t:A. "+
				"    t ∈ L.carrier ∧ "+
				"    t ∉ «O» ∧ "+
				"    integer_map(field_ring(L), &p) * t ∈ P ∧ "+
				"    (∀w:A. w ∈ P ⇒ t * w ∈ «O»)",
			By(numberField, prime, maximal, pSquare, RamifiedInverseElement.Read(L).At(p, P)))
		tFacts := a.Conjuncts(
			tParts,
			"t lies in L",
			"t lies outside 𝒪",
			"p·t lies in P",
			"t carries P into 𝒪")

		ideal := a.Have(
			"P is an ideal of 𝒪",
			"ring_ideal(«R», P)",
			By(maximal, ring_ideal.MaximalIdealIdeal))
		subring := a.Have(
			"the algebraic integers form a subring 𝒪 of L",
			"subring(field_ring(L), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		scalars := a.Conjuncts(
			a.Have(
				"L has characteristic zero, contains ℚ, and ℤ lies in ℚ",
				"characteristic_zero(field_ring(L)) ∧ "+
					"subfield(L, rational_image(L)) ∧ "+
					"integer_image(field_ring(L)) ⊆ rational_image(L)",
				By(numberField, number_field.NumberFieldScalars.Read(L))),
			"L has characteristic zero",
			"ℚ is a subfield of L",
			"ℤ lies in ℚ")
		finite := a.Have(
			"L is finite over its rational image",
			"finite_extension(L, rational_image(L), L.carrier)",
			Simp(
				Fwd(field_extension.FiniteExtensionDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldRingDef)),
			By(
				numberField,
				number_field.NumberFieldDef.At(a.TermAs[FieldOps[A]]("L")),
				module_record.RegularModuleDef,
				field.FieldRingDef))
		positive := a.Have(
			"p is positive",
			"0 < p",
			ByArith(prime, nat_prime.PrimeAtLeastTwo.At(p)))
		pRational := a.Have(
			"p is rational",
			"integer_map(field_ring(L), &p) ∈ rational_image(L)",
			BySets(scalars[2], characteristic_zero.IntegerImageDef))
		pInL := a.Have(
			"so p lies in L",
			"integer_map(field_ring(L), &p) ∈ L.carrier",
			BySets(pRational, scalars[1], field.SubfieldSubset))
		pNonzero := a.Have(
			"and p is not zero in L, which has characteristic zero",
			"integer_map(field_ring(L), &p) ≠ L.zero",
			By(
				scalars[0],
				positive,
				characteristic_zero.IntegerMapPositiveNonzero.Read(ring).At(p),
				field.FieldRingDef))
		linear := a.Have(
			"the trace is ℚ-linear",
			"module_homomorphism(restrict_ring(field_ring(L), rational_image(L)), "+
				"    regular_module(field_ring(L)), "+
				"    restrict_module(regular_module(field_ring(L)), rational_image(L)), "+
				"    λz:A. field_trace(L, rational_image(L), z))",
			By(scalars[1], finite, field_trace.FieldTraceLinear.Read(L).At(Q)))

		integralTraces := a.Have(
			"Tr(t·b) is an integer for every b in 𝒪",
			"∀b:A. b ∈ «O» ⇒ field_trace(L, rational_image(L), t * b) ∈ integer_image(field_ring(L))",
			Derive(func(c *Argument) {
				b := c.FixAs[A]("b")
				integral := c.Assume()
				y := c.TermAs[A]("b * (integer_map(field_ring(L), &p) * t)")
				inP := c.Have(
					"y = b·p·t lies in P, and so does b·y",
					"b * (integer_map(field_ring(L), &p) * t) ∈ P ∧ b * (b * (integer_map(field_ring(L), &p) * t)) ∈ P",
					By(
						integral,
						tFacts[2],
						ideal,
						ring_ideal.IdealMul.At(R, P, b, c.TermAs[A]("integer_map(field_ring(L), &p) * t")),
						ring_ideal.IdealMul.At(R, P, b, y)))
				integers := c.Have(
					"so y and t·b·y are algebraic integers",
					"t * (b * (b * (integer_map(field_ring(L), &p) * t))) ∈ «O» ∧ "+
						"b * (integer_map(field_ring(L), &p) * t) ∈ «O»",
					BySets(tFacts[3], inP, ideal, ring_ideal.IdealSubset))
				inL := c.Have(
					"b lies in L",
					"b ∈ L.carrier",
					BySets(integral, subring, comm_ring.SubringSubset, field.FieldRingDef))
				square := c.Have(
					"and y² = p·(t·b·y)",
					"(b * (integer_map(field_ring(L), &p) * t)) * (b * (integer_map(field_ring(L), &p) * t)) = "+
						"integer_map(field_ring(L), &p) * (t * (b * (b * (integer_map(field_ring(L), &p) * t))))",
					ByArith(L, inL, pInL, tFacts[0]))
				_, divisible := c.ObtainAs[Int](
					"so p divides the trace of y",
					"∃m:int. "+
						"    field_trace(L, rational_image(L), b * (integer_map(field_ring(L), &p) * t)) = "+
						"    integer_map(field_ring(L), &p * m)",
					By(
						numberField,
						prime,
						integers,
						square,
						SquareZeroTraceDivisible.Read(L).At(p,
							y,
							c.TermAs[A]("t * (b * (b * (integer_map(field_ring(L), &p) * t)))"))))
				tbInL := c.Have(
					"t·b lies in L",
					"t * b ∈ L.carrier",
					By(tFacts[0], inL, comm_ring.MulIn.Read(ring), field.FieldRingDef))
				reorder := c.Have(
					"y is p times t·b",
					"b * (integer_map(field_ring(L), &p) * t) = integer_map(field_ring(L), &p) * (t * b)",
					ByArith(L, inL, pInL, tFacts[0]))
				scaled := c.Have(
					"the trace of y is p times the trace of t·b",
					"field_trace(L, rational_image(L), b * (integer_map(field_ring(L), &p) * t)) = "+
						"integer_map(field_ring(L), &p) * field_trace(L, rational_image(L), t * b)",
					By(
						reorder,
						tbInL,
						pRational,
						At(module_homomorphism.HomSmul.Read(linear), pL, c.TermAs[A]("t * b")),
						module_record.RegularModuleDef))
				multiple := c.Have(
					"and p·m maps to p times m",
					"integer_map(field_ring(L), &p * m) = "+
						"integer_map(field_ring(L), &p) * integer_map(field_ring(L), m)",
					By(characteristic_zero.IntegerMapHom.Read(ring), field.FieldRingDef))
				times := c.Have(
					"so p·Tr(t·b) = p·m",
					"integer_map(field_ring(L), &p) * field_trace(L, rational_image(L), t * b) = "+
						"integer_map(field_ring(L), &p) * integer_map(field_ring(L), m)",
					By(divisible, scaled, multiple))
				values := c.Have(
					"Tr(t·b), a rational, and m lie in L",
					"field_trace(L, rational_image(L), t * b) ∈ L.carrier ∧ integer_map(field_ring(L), m) ∈ L.carrier",
					BySets(
						tbInL,
						At(module_homomorphism.HomIn.Read(linear), c.TermAs[A]("t * b")),
						scalars[1],
						field.SubfieldSubset,
						characteristic_zero.IntegerMapHom.Read(ring),
						module_record.RegularModuleDef,
						module_record.RestrictModuleDef,
						field.FieldRingDef))
				cancelled := c.Have(
					"and, p being nonzero, Tr(t·b) = m",
					"field_trace(L, rational_image(L), t * b) = integer_map(field_ring(L), m)",
					ByArith(L, times, pInL, pNonzero, values))
				c.Show(
					"an integer",
					BySets(cancelled, characteristic_zero.IntegerImageDef))
			}))
		dual := a.Have(
			"so t lies in the codifferent 𝒪*",
			"t ∈ trace_dual(L, rational_image(L), «O», integer_image(field_ring(L)))",
			BySets(tFacts[0], integralTraces, trace_dual.TraceDualDef))
		pT := a.Have(
			"p·t, in P, lies in 𝒪",
			"integer_map(field_ring(L), &p) * t ∈ «O»",
			BySets(tFacts[2], ideal, ring_ideal.IdealSubset))
		a.Show(
			"the class of t has order p in 𝒪*/𝒪",
			By(numberField, prime, dual, tFacts[1], pT, CodifferentPrimeTorsion.Read(L).At(p, t)))
	}),
})}
