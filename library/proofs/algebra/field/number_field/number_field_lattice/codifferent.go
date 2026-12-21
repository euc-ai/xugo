// codifferent.go — trace duality on the fractional ideals of a number field:
// the dual of an invertible ideal is the codifferent times its inverse, the
// trace-dual basis of an ideal's integer basis lies in its dual, and 𝒪 has
// index |d_K| in the codifferent.

package number_field_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_class_group"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceIdealDual — the trace dual of an invertible fractional ideal I of a
// number field is the codifferent times I⁻¹, so it is invertible, dualizing
// twice returns I, and duality carries the ideal class of I onto that of its
// dual. The codifferent 𝒪* is invertible, and testing the trace against an
// invertible J is testing it against 𝒪 through J⁻¹, so the dual of J is
// 𝒪*·J⁻¹; the rest is the group law of invertible fractional ideals, a
// principal factor c𝒪 of J turning into the principal factor c⁻¹𝒪 of its dual.
var TraceIdealDual = traceIdealDualThm{family.Add(registry.ProofEntry{
	Name: "TraceIdealDual",
	Key:  "prop_8276ba057c8d4767",
	Reading: "For each invertible fractional ideal I, its trace dual is invertible " +
		"and equals 𝒪_K* I⁻¹. Trace duality induces an involution on ideal classes.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "invertible_fractional(field_ring(K), nf_integers(K).carrier, «dual»(I)) ∧ " +
			"«dual»(I) = " +
			"fractional_mul(field_ring(K), " +
			"    nf_integers(K).carrier, " +
			"    «dual»(nf_integers(K).carrier), " +
			"    fractional_inverse(field_ring(K), nf_integers(K).carrier, I)) ∧ " +
			"«dual»(«dual»(I)) = I ∧ " +
			"(∀J:set(complex). " +
			"    J ∈ ideal_class(field_ring(K), nf_integers(K).carrier, I) ⇒ " +
			"    «dual»(J) ∈ ideal_class(field_ring(K), nf_integers(K).carrier, «dual»(I)))",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "mul", Text: "fractional_mul(field_ring(K), «O»)"},
			{Name: "inv", Text: "fractional_inverse(field_ring(K), «O»)"},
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
			Simp(Fwd(number_field_places.NfIntegersDef)),
			Refl())
		invI := a.Have(
			"I is an invertible fractional ideal of 𝒪",
			"invertible_fractional(field_ring(K), «O», I)",
			By(invertibleI, integers))
		O := a.TermAs[Set[Complex]]("«O»")
		D := a.TermAs[Set[Complex]]("«D»")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		Z := a.TermAs[Set[Complex]]("integer_image(field_ring(K))")

		subringO := a.Have(
			"𝒪 is a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		scalars := a.Have(
			"the rational image is a subfield containing the integer image, itself a subring",
			"subfield(K, rational_image(K)) ∧ "+
				"integer_image(field_ring(K)) ⊆ rational_image(K) ∧ "+
				"subring(field_ring(K), integer_image(field_ring(K)))",
			By(
				numberField,
				number_field.NumberFieldScalars.Read(fieldK),
				int_lattice.IntegerRationalImagesStructure.Read(fieldK)))
		finite := a.Have(
			"K is a finite extension of its rational image",
			"finite_extension(K, rational_image(K), K.carrier)",
			By(numberField, number_field.NumberFieldFiniteOverRationals.At(K)))
		integerLattice := a.Have(
			"the integer image is an integer submodule of the rational image",
			"submodule(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
				"    restrict_module(regular_module(field_ring(K)), rational_image(K)), "+
				"    integer_image(field_ring(K)))",
			By(
				scalars,
				submodule.SubmoduleRestrict,
				set_order.SubsetRefl.At(Z),
				fractional_ideal.SubringSubmodule.Read(fieldK).At(Z, Z)))
		codifferent := a.Have(
			"the codifferent 𝒪* is invertible",
			"invertible_fractional(field_ring(K), «O», «D»)",
			By(numberField, different.CodifferentStructure.Read(fieldK)))
		dualFormula := a.Have(
			"the trace dual of an invertible J is 𝒪*·J⁻¹",
			"∀J:set(complex). invertible_fractional(field_ring(K), «O», J) ⇒ «dual»(J) = «mul»(«D», «inv»(J))",
			Derive(func(b *Argument) {
				J := b.FixAs[Set[Complex]]("J")
				invertibleJ := b.Assume()
				inverseJ := b.TermAs[Set[Complex]]("«inv»(J)")
				traceDualO := b.TermAs[Set[Complex]](
					"trace_dual(K, rational_image(K), «O», integer_image(field_ring(K)))")
				b.Show(
					"testing the trace against J is testing it against 𝒪 through J⁻¹",
					By(
						subringO,
						scalars,
						finite,
						integerLattice,
						invertibleJ,
						trace_dual.TraceDualTestIdealInvertible.Read(fieldK).At(Q, Z, O, J, Z),
						fractional_ideal.FractionalMulComm.Read(fieldK).At(O, inverseJ, traceDualO),
						fractional_ideal.FractionalInverseSubset.Read(fieldK).At(O, J),
						codifferent,
						fractional_ideal.InvertibleFractionalInField.At(K, O, D)))
			}))

		inverseI := a.TermAs[Set[Complex]]("«inv»(I)")
		dualI := a.Have(
			"the trace dual of I is 𝒪*·I⁻¹",
			"«dual»(I) = «mul»(«D», «inv»(I))",
			By(invI, dualFormula.At(I)))
		dualParts := a.Conjuncts(
			a.Have(
				"as a product of invertible ideals, 𝒪*·I⁻¹ is invertible, with inverse 𝒪*⁻¹·I",
				"invertible_fractional(field_ring(K), «O», «dual»(I)) ∧ «inv»(«dual»(I)) = «mul»(«inv»(«D»), I)",
				By(
					subringO,
					invI,
					codifferent,
					dualI,
					fractional_ideal.InvertibleProduct.Read(fieldK).At(O, D, inverseI),
					fractional_ideal.InvertibleInverse.Read(fieldK).At(O, I))),
			"the dual of I is invertible",
			"its inverse is 𝒪*⁻¹·I")
		dualInvertible, dualInverse := dualParts[0], dualParts[1]

		codifferentProduct := a.Conjuncts(
			a.Unfolded(codifferent, fractional_ideal.InvertibleFractionalDef),
			"𝒪* is a fractional ideal",
			"𝒪* times its inverse is 𝒪")[1]
		fractionalI := a.Conjuncts(
			a.Unfolded(invI, fractional_ideal.InvertibleFractionalDef),
			"I is a fractional ideal",
			"I times its inverse is 𝒪")[0]
		inverseD := a.TermAs[Set[Complex]]("«inv»(«D»)")
		bidual := a.Have(
			"dualizing twice returns I",
			"«dual»(«dual»(I)) = I",
			CalcEq(
				Leg(
					a.TermAs[Set[Complex]]("«mul»(«D», «inv»(«dual»(I)))"),
					"the dual of the invertible «dual»(I) is 𝒪* times its inverse",
					By(dualInvertible, dualFormula.At(a.TermAs[Set[Complex]]("«dual»(I)")))),
				Leg(
					a.TermAs[Set[Complex]]("«mul»(«D», «mul»(«inv»(«D»), I))"),
					"that inverse is 𝒪*⁻¹·I",
					dualInverse.Rw()),
				Leg(
					a.TermAs[Set[Complex]]("«mul»(«mul»(«D», «inv»(«D»)), I)"),
					"regroup the product",
					By(
						subringO,
						codifferent,
						invI,
						fractional_ideal.InvertibleFractionalInField.At(K, O, D),
						fractional_ideal.InvertibleFractionalInField.At(K, O, I),
						fractional_ideal.FractionalInverseSubset.Read(fieldK).At(O, D),
						fractional_ideal.FractionalMulAssoc.Read(fieldK).At(O, D, inverseD, I))),
				Leg(
					a.TermAs[Set[Complex]]("«mul»(«O», I)"),
					"𝒪* times its inverse is 𝒪",
					codifferentProduct.Rw()),
				FinalLeg(
					"𝒪 is the unit of the product",
					By(subringO, fractionalI, fractional_ideal.FractionalMulOne.Read(fieldK).At(O, I))),
			))

		classes := a.Have(
			"duality carries the class of I onto the class of its dual",
			Statement{
				Binders: "∀J:set(complex).",
				Hypotheses: []string{
					"J ∈ ideal_class(field_ring(K), «O», I)",
				},
				Conclusion: "«dual»(J) ∈ ideal_class(field_ring(K), «O», «dual»(I))",
			},
			Derive(func(b *Argument) {
				J := b.FixAs[Set[Complex]]("J")
				inClass := b.Assume()
				cosetMember := b.Unfolded(b.Unfolded(inClass, ideal_class_group.IdealClassDef), group.LeftCosetDef)
				factorExists := b.Simplified(
					cosetMember,
					Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Set[Complex]]())))
				P, factor := b.UnpackAs[Set[Complex]](factorExists, "P")
				factorParts := b.Conjuncts(
					factor,
					"J is I times P",
					"P is principal")
				scalarExists := b.Simplified(
					b.Unfolded(factorParts[1], ideal_class_group.PrincipalFractionalIdealsDef),
					Fwd(set_image.SimpleImageGen),
					Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Set[Complex]]())))
				c, scalar := b.UnpackAs[Complex](scalarExists, "c")
				scalarParts := b.Conjuncts(
					scalar,
					"P is c𝒪",
					"c is a nonzero element of K")
				principalP := scalarParts[0]
				cParts := b.Conjuncts(
					scalarParts[1],
					"c lies in K",
					"c is nonzero")
				cm, cNonzero := b.MemberOf[on.Any](c, cParts[0]), cParts[1]
				integersInField := b.Have(
					"𝒪 lies in K",
					"«O» ⊆ K.carrier",
					By(
						subringO,
						fractional_ideal.InvertibleFractionalInField.At(K, O, O),
						fractional_ideal.SubringInvertible.Read(fieldK).At(O)))
				invertibleP := b.Have(
					"the principal ideal c𝒪 is invertible",
					"invertible_fractional(field_ring(K), «O», P)",
					By(
						subringO,
						integersInField,
						principalP,
						cNonzero,
						fractional_ideal.InvertibleScale.Read(fieldK).At(O, O, cm)))
				inverseP := b.Have(
					"the inverse of c𝒪 is c⁻¹𝒪",
					"«inv»(P) = image(K.mul(K.inv(c)), «O»)",
					By(
						subringO,
						integersInField,
						principalP,
						cNonzero,
						fractional_ideal.FractionalInverseScale.Read(fieldK).At(O, O, cm),
						fractional_ideal.SubringInvertible.Read(fieldK).At(O)))
				product := b.Conjuncts(
					GroupPremises(
						subringO, invI, invertibleP, fractional_ideal.InvertibleProduct.Read(fieldK).At(O, I, P)),
					"I·P is invertible",
					"the inverse of I·P is I⁻¹·P⁻¹")
				inverseOfP := b.TermAs[Set[Complex]]("«inv»(P)")
				dualJ := b.Have(
					"the dual of J is the dual of I times P⁻¹",
					"«dual»(J) = «mul»(«dual»(I), «inv»(P))",
					CalcEq(
						Leg(
							b.TermAs[Set[Complex]]("«mul»(«D», «inv»(J))"),
							"the dual of the invertible J",
							By(factorParts[0], product[0], dualFormula.At(J))),
						Leg(
							b.TermAs[Set[Complex]]("«mul»(«D», «mul»(«inv»(I), «inv»(P)))"),
							"the inverse of J = I·P is I⁻¹·P⁻¹",
							By(factorParts[0], product[1])),
						Leg(
							b.TermAs[Set[Complex]]("«mul»(«mul»(«D», «inv»(I)), «inv»(P))"),
							"regroup the product",
							By(
								subringO,
								codifferent,
								fractional_ideal.InvertibleFractionalInField.At(K, O, D),
								fractional_ideal.FractionalInverseSubset.Read(fieldK).At(O, I),
								fractional_ideal.FractionalInverseSubset.Read(fieldK).At(O, P),
								fractional_ideal.FractionalMulAssoc.Read(fieldK).At(O, D, inverseI, inverseOfP))),
						FinalLeg(
							"𝒪*·I⁻¹ is the dual of I",
							By(dualI)),
					))
				principalInverse := b.Have(
					"P⁻¹ = c⁻¹𝒪 is principal",
					"«inv»(P) ∈ principal_fractional_ideals(field_ring(K), «O»)",
					inverseP.Rw(),
					Unfold(ideal_class_group.PrincipalFractionalIdealsDef),
					Simp(Fwd(set_image.SimpleImageGen)),
					By(
						cNonzero,
						field.InvIn.Read(fieldK).At(cm),
						field.InvEqZeroOn.Read(fieldK).At(cm),
						set_image.FunInImage.At(
							b.TermAs[Fun[Complex, Set[Complex]]]("λa:complex. image(K.mul(a), «O»)"),
							b.TermAs[Set[Complex]]("{a:complex | a ∈ K.carrier ∧ a ≠ K.zero}"),
							b.TermAs[Complex]("K.inv(c)"))))
				b.Show(
					"the dual of J lies in the coset of the dual of I by the principal P⁻¹",
					Simp(Fwd(ideal_class_group.IdealClassDef), Fwd(group.LeftCosetDef)),
					By(
						dualJ,
						principalInverse,
						set_image.FunInImage.At(
							b.TermAs[Fun[Set[Complex], Set[Complex]]]("«mul»(«dual»(I))"),
							b.TermAs[Set[Set[Complex]]]("principal_fractional_ideals(field_ring(K), «O»)"),
							inverseOfP)))
			}))

		a.Show(
			"read at 𝒪 = nf_integers(K).carrier, these are the four assertions",
			integers.Rw(),
			By(dualInvertible, dualI, bidual, classes))
	}),
})}

// TraceDeterminant — for an integral basis b of the host number field K, the
// discriminant of b is the integer discriminant d_K read in K, the absolute
// discriminant |d_K| is positive, and it is the index of 𝒪_K in its trace dual
// 𝒪_K*. On the host, nf_integers is 𝒪_K, so the three facts are the discriminant and different chapters' theorems over 𝒪_K,
// with |d_K| read alike as a natural number, an integer and a real.
var TraceDeterminant = traceDeterminantThm{family.Add(registry.ProofEntry{
	Name: "TraceDeterminant",
	Key:  "prop_571b361acb2b46a",
	Reading: "The integral trace matrix is nonsingular with basis-independent " +
		"determinant, and [𝒪_K*:𝒪_K] equals the absolute discriminant.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "basis_discriminant(K, nf_degree(K), b) = " +
			"integer_map(field_ring(K), integer_field_discriminant(K)) ∧ " +
			"&0 < nf_discriminant(K) ∧ " +
			"real_of_num(card(«cosets»)) = nf_discriminant(K)",
		Abbrev: Abbrev{
			{Name: "cosets", Text: "left_cosets(K.add, " +
				"    trace_dual(K, rational_image(K), nf_integers(K).carrier, integer_image(field_ring(K))), " +
				"    nf_integers(K).carrier)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], b *Arrow[Nat, Complex], host, basis Fact) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		discriminantParts := a.Conjuncts(
			a.Have(
				"the discriminant of an integral basis is the integer discriminant d_K, which is nonzero",
				"integer_field_discriminant(K) ≠ 0 ∧ "+
					"basis_discriminant(K, nf_degree(K), b) = "+
					"integer_map(field_ring(K), integer_field_discriminant(K))",
				By(numberField, basis, discriminant.IntegralBasisDiscriminantIndependent.Read(fieldK))),
			"d_K is nonzero",
			"the discriminant of b is d_K")
		nonzero, basisDiscriminant := discriminantParts[0], discriminantParts[1]
		d := a.TermAs[Int]("integer_field_discriminant(K)")
		positive := a.Have(
			"d_K stays nonzero in ℝ, so its absolute value is positive",
			"&0 < nf_discriminant(K)",
			ByArith(
				nonzero,
				NfDiscriminantDef.At(K),
				real_int.RepresentativeInjective.At(d, a.TermAs[Int]("0")),
				real_int.OfNumBridge.At(a.TermAs[Nat]("0"))))

		index := a.Have(
			"𝒪 has index |d_K| in the codifferent 𝒪*",
			"card(«cosets») = num_of_int(|integer_field_discriminant(K)|)",
			By(
				numberField,
				number_field_places.NfIntegersDef,
				different.CodifferentIndexDiscriminant.Read(fieldK)))
		absD := a.TermAs[Int]("|integer_field_discriminant(K)|")
		indexInReals := a.Have(
			"read in ℝ, the index is the absolute discriminant",
			"real_of_num(card(«cosets»)) = nf_discriminant(K)",
			ByArith(
				index,
				NfDiscriminantDef.At(K),
				real_int.AbsBridge.At(d),
				real_int.OfNumBridge.At(a.TermAs[Nat]("num_of_int(|integer_field_discriminant(K)|)")),
				int_embed.NumOfIntSection.At(absD)))

		a.Show(
			"these are the three assertions",
			By(basisDiscriminant, positive, indexInReals))
	}),
})}

// IdealDualBasis — an integer basis b of an invertible fractional ideal I of
// the host number field has a trace-dual basis d inside the trace dual of I:
// Tr(b_i·d_j) is 1 when i = j and 0 otherwise. The [K:ℚ] elements of b are
// independent over ℤ, hence over ℚ, so they are a rational basis of K. The
// trace form of K is nondegenerate, so that basis has a trace-dual basis
// (TraceDualIndexedBasis) inside the trace dual of the integer span of b,
// which is I.
var IdealDualBasis = idealDualBasisThm{family.Add(registry.ProofEntry{
	Name: "IdealDualBasis",
	Key:  "prop_7cd389e58b9b712d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"indexed_module_basis(«ℤ», restrict_module(«V», I), nf_degree(K), b)",
		},
		Conclusion: "∃d:(num → complex). " +
			"    (∀j:num. j < nf_degree(K) ⇒ d(j) ∈ «dual»(I)) ∧ " +
			"    (∀i j:num. " +
			"        i < nf_degree(K) ∧ j < nf_degree(K) ⇒ " +
			"        field_trace(K, rational_image(K), b(i) * d(j)) = COND(i = j, K.one, K.zero))",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "ℚ", Text: "restrict_ring(field_ring(K), rational_image(K))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "E", Text: "{b(i) | i:num | i < nf_degree(K)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		b *Arrow[Nat, Complex],
		host, invertibleI, basis Fact,
	) {
		Z := a.TermAs[RingOps[Complex]]("«ℤ»")
		QR := a.TermAs[RingOps[Complex]]("«ℚ»")
		V := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«V»")
		E := a.TermAs[Set[Complex]]("«E»")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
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
		images := a.Have(
			"the integer image is a subring inside ℚ",
			"integer_image(field_ring(K)) ⊆ rational_image(K) ∧ "+
				"subring(field_ring(K), integer_image(field_ring(K)))",
			By(characteristic, int_lattice.IntegerRationalImagesStructure.Read(fieldK)))
		basisE := a.Have(
			"the [K:ℚ] elements E of b are an integer basis of I",
			"finite(«E») ∧ card(«E») = nf_degree(K) ∧ module_basis(«ℤ», restrict_module(«V», I), «E»)",
			By(basis, linear_independence.IndexedBasisImage))

		submoduleI := a.Have(
			"I is an integer submodule of K, its scalars being integers of K",
			"submodule(«ℤ», «V», I)",
			By(
				invertibleI,
				a.Have(
					"the integer image lies in the integers of K",
					"integer_image(field_ring(K)) ⊆ ring_of_integers(field_ring(K))",
					By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK))),
				fractional_ideal.InvertibleFractionalDef,
				submodule.SubmoduleRestrictScalars.At(
					a.TermAs[RingOps[Complex]]("restrict_ring(field_ring(K), nf_integers(K).carrier)"), V, I, Z),
				module_record.RestrictRingDef,
				number_field_places.NfIntegersDef))
		spanning := a.Conjuncts(
			a.Have(
				"so E is independent over ℤ in K and spans I",
				"module_independent(«ℤ», «V», «E») ∧ module_span(«ℤ», «V», «E») = I",
				By(moduleZ, submoduleI, basisE, linear_independence.BasisRestrict.At(Z, V, I, E))),
			"E is independent over ℤ",
			"E spans I over ℤ")
		independentZ, spanE := spanning[0], spanning[1]
		independentQ := a.Have(
			"E lies in K, so it is independent over ℚ too",
			"module_independent(«ℚ», «V», «E»)",
			By(
				characteristic,
				a.Have(
					"E lies in K",
					"«E» ⊆ K.carrier",
					By(
						independentZ,
						linear_independence.IndependentInCarrier,
						module_record.RegularModuleDef,
						field.FieldRingDef)),
				independentZ,
				int_lattice.IntegerRationalIndependence.Read(fieldK)))
		rationalBasis := a.Have(
			"[K:ℚ] independent elements of K are a rational basis of K",
			"module_basis(«ℚ», «V», «E»)",
			By(
				moduleQ,
				a.Have(
					"ℚ is a field of scalars",
					"ring_subfield(«ℚ», K.inv, «ℚ».carrier)",
					By(subfieldQ, field.SubfieldRingSubfield.Read(fieldK).At(Q, Q), module_record.RestrictRingDef)),
				finiteQ,
				independentQ,
				a.Have(
					"E has as many elements as the rational dimension [K:ℚ] of K",
					"has_size(«E», module_dim(«ℚ», «V»))",
					By(
						basisE,
						a.Have(
							"K has rational dimension [K:ℚ]",
							"module_dim(«ℚ», «V») = nf_degree(K)",
							By(
								number_field_places.NfDegreeDef,
								field_extension.ExtensionDegreeDef,
								module_record.RestrictModuleCarrier,
								module_record.RegularModuleDef,
								field.FieldRingDef)),
						cardinality.HasSizeDef)),
				module_dimension.IndependentFullBasis.At(QR, V, a.TermAs[Fun[Complex, Complex]]("K.inv"), E)))
		nondegenerate := a.Have(
			"the trace form of K over ℚ is nondegenerate",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
					"x ≠ K.zero",
				},
				Conclusion: "∃y:complex. y ∈ K.carrier ∧ field_trace(K, rational_image(K), K.mul(x, y)) ≠ K.zero",
			},
			By(
				characteristic,
				subfieldQ,
				a.Have(
					"K is a finite extension of ℚ",
					"finite_extension(K, rational_image(K), K.carrier)",
					By(numberField, number_field.NumberFieldFiniteOverRationals.At(K))),
				field_trace.CharZeroTraceNondegenerate.Read(fieldK).At(Q)))

		indexedQ := a.Have(
			"listed by b without repetition, E is an indexed rational basis of K",
			"indexed_module_basis(«ℚ», «V», nf_degree(K), b)",
			By(rationalBasis, basis, linear_independence.IndexedModuleBasisDef))
		d, dualBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(
				subfieldQ,
				images,
				indexedQ,
				nondegenerate,
				trace_dual.TraceDualIndexedBasis.Read(fieldK).At(
					Q,
					a.TermAs[Set[Complex]]("integer_image(field_ring(K))"),
					a.TermAs[Nat]("nf_degree(K)"),
					b)),
			"d")
		dual := a.Conjuncts(
			dualBasis,
			"each d_j lies in the trace dual of the integer span of E",
			"Tr(b_i·d_j) is 1 when i = j and 0 otherwise",
			"d is an integer basis of that trace dual")
		a.Take(d)
		a.Show(
			"E spans I, and K multiplies as ℂ does",
			By(spanE, dual[0], dual[1], host, number_field_places.HostOperations.At(K)))
	}),
})}
