package different

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// CodifferentNorm — the norm of the codifferent 𝒪* of a number field times
// the absolute discriminant |d_K| is 1. The inverse of 𝒪* is the different
// 𝔇, an integral ideal of norm |d_K|; the norm of an integral ideal is its
// index, read off the denominator 1, and the norm of an inverse is the
// reciprocal of the norm.
var CodifferentNorm = codifferentNormThm{family.Add(registry.ProofEntry{
	Name: "CodifferentNorm",
	Key:  "prop_95fafb2611e8d83b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A).",
		Hypotheses: []string{
			"number_field(L)",
		},
		Conclusion: "fractional_ideal_norm(L, «D») * |real_of_int(integer_field_discriminant(L))| = &1",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "D", Text: "trace_dual(L, rational_image(L), «O», integer_image(field_ring(L)))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], numberField Fact) {
		O := a.TermAs[Set[A]]("«O»")
		D := a.TermAs[Set[A]]("«D»")
		different := a.TermAs[Set[A]]("number_different(L)")
		one := a.TermAs[A]("L.one")

		subringO := a.Have(
			"𝒪 is a subring of L containing the integer image",
			"subring(field_ring(L), «O») ∧ integer_image(field_ring(L)) ⊆ «O»",
			By(numberField, integral_closure.IntegralClosureSubring.Read(L)))
		codifferent := a.Have(
			"𝒪* is a bounded invertible fractional ideal over 𝒪, and the different is a nonzero ideal of 𝒪",
			"bounded_fractional(field_ring(L), «O», «D») ∧ "+
				"«O» ⊆ «D» ∧ "+
				"invertible_fractional(field_ring(L), «O», «D») ∧ "+
				"ring_ideal(restrict_ring(field_ring(L), «O»), number_different(L)) ∧ "+
				"number_different(L) ≠ {L.zero}",
			By(numberField, CodifferentStructure.Read(L)))
		differentInverse := a.Have(
			"the different is the inverse of 𝒪*",
			"number_different(L) = fractional_inverse(field_ring(L), «O», «D»)",
			Simp(Fwd(DifferentDef)),
			Basic())
		differentInvertible := a.Have(
			"so the different is invertible",
			"invertible_fractional(field_ring(L), «O», number_different(L))",
			By(subringO, codifferent, differentInverse, fractional_ideal.InvertibleInverse.Read(L).At(O, D)))
		differentBounded := a.Have(
			"and bounded",
			"bounded_fractional(field_ring(L), «O», number_different(L))",
			By(numberField, differentInvertible, number_ideals.NumberFractionalIdeals.Read(L).At(different)))
		inverseNorm := a.Have(
			"𝒪* has positive norm, and its inverse the reciprocal norm",
			"&0 < fractional_ideal_norm(L, «D») ∧ "+
				"fractional_ideal_norm(L, number_different(L)) = &1 / fractional_ideal_norm(L, «D»)",
			By(numberField, codifferent, differentInverse, ideal_norm.FractionalNormExtension.Read(L).At(D, D)))

		unit := a.Have(
			"1 is a nonzero algebraic integer",
			"L.one ∈ «O» ∧ «O» ⊆ L.carrier ∧ L.one ≠ L.zero",
			By(
				subringO,
				comm_ring.SubringOne,
				comm_ring.SubringSubset,
				field.OneNotZeroOn.Read(L),
				field.FieldRingDef))
		unitNorm := a.Have(
			"1 has norm 1, as the index of 1·𝒪 = 𝒪 in 𝒪",
			"|rational_value(L, field_norm(field_ring(L), rational_image(L), L.one))| = &1",
			By(
				numberField,
				unit,
				codifferent,
				ideal_norm.PrincipalIdealIndexAbsNorm.Read(L).At(one),
				ideal_norm.IdealNormPositive.Read(L).At(different),
				fractional_ideal.ScaleOne.Read(L).At(O)))
		integral := a.Have(
			"the different lies in 𝒪, and 1 scales it to itself",
			"number_different(L) ⊆ «O» ∧ image(L.mul(L.one), number_different(L)) = number_different(L)",
			By(
				subringO,
				codifferent,
				unit,
				fractional_ideal.IntegralIdealFractional.Read(L).At(O, different),
				fractional_ideal.ScaleOne.Read(L).At(different),
				set_order.SubsetTrans.At(different, O, a.TermAs[Set[A]]("L.carrier"))))
		scaled := a.Have(
			"with the denominator 1, the norm of the different is the index of 1·𝔇 over |N(1)|",
			"fractional_ideal_norm(L, number_different(L)) = "+
				"&number_ideal_norm(field_ring(L), image(L.mul(L.one), number_different(L))) / "+
				"|rational_value(L, field_norm(field_ring(L), rational_image(L), L.one))|",
			By(
				numberField,
				differentBounded,
				unit,
				integral,
				ideal_norm.FractionalNormExtension.Read(L).At(different, different)))
		differentNorm := a.Have(
			"the different has index |d_K| in 𝒪",
			"number_ideal_norm(field_ring(L), number_different(L)) = "+
				"num_of_int(int_abs(integer_field_discriminant(L)))",
			By(numberField, DifferentNormDiscriminant.Read(L)))

		d := a.TermAs[Int]("integer_field_discriminant(L)")
		absD := a.TermAs[Int]("int_abs(integer_field_discriminant(L))")
		differentValue := a.Have(
			"so the different has norm |d_K|",
			"fractional_ideal_norm(L, number_different(L)) = |real_of_int(integer_field_discriminant(L))|",
			ByArith(
				unitNorm,
				integral,
				scaled,
				differentNorm,
				real_int.AbsBridge.At(d),
				real_int.OfNumBridge.At(a.TermAs[Nat]("num_of_int(int_abs(integer_field_discriminant(L)))")),
				int_embed.NumOfIntSection.At(absD)))
		a.Show(
			"and the norm of 𝒪* is its reciprocal",
			ByArith(inverseNorm, differentValue))
	}),
})}
