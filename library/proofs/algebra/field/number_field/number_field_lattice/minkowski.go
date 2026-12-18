package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/different"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/registry"
)

// VolumeReciprocal — an invertible fractional ideal I of the host number field
// has positive covolume √|d_K|·N(I), and the covolumes of I and of its trace
// dual multiply to 1. The dual is 𝒪*·I⁻¹, so the product of the covolumes is
// |d_K|·N(I)·N(𝒪*)·N(I)⁻¹ = |d_K|·N(𝒪*), which is 1.
var VolumeReciprocal = volumeReciprocalThm{family.Add(registry.ProofEntry{
	Name: "VolumeReciprocal",
	Key:  "prop_44be3e2effcd854",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "&0 < nf_volume(K, I) ∧ nf_volume(K, I) * nf_volume(K, «dual»(I)) = &1",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "inv", Text: "fractional_inverse(field_ring(K), «O»)"},
			{Name: "root", Text: "real_sqrt(nf_discriminant(K))"},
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
		D := a.TermAs[Set[Complex]]("«D»")
		inverseI := a.TermAs[Set[Complex]]("«inv»(I)")
		x := a.TermAs[Real]("nf_discriminant(K)")

		invI := a.Have(
			"I is an invertible fractional ideal of 𝒪",
			"invertible_fractional(field_ring(K), «O», I)",
			By(invertibleI, integers))
		subringO := a.Have(
			"𝒪 is a subring of K containing the integer image",
			"subring(field_ring(K), «O») ∧ integer_image(field_ring(K)) ⊆ «O»",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		boundedI := a.Have(
			"I is bounded",
			"bounded_fractional(field_ring(K), «O», I)",
			By(numberField, invI, number_ideals.NumberFractionalIdeals.Read(fieldK).At(I)))
		boundedInverse := a.Have(
			"so is its inverse",
			"bounded_fractional(field_ring(K), «O», «inv»(I))",
			By(
				numberField,
				subringO,
				invI,
				fractional_ideal.InvertibleInverse.Read(fieldK).At(O, I),
				number_ideals.NumberFractionalIdeals.Read(fieldK).At(inverseI)))
		boundedD := a.Have(
			"and so is the codifferent 𝒪*",
			"bounded_fractional(field_ring(K), «O», «D»)",
			By(numberField, different.CodifferentStructure.Read(fieldK)))
		dual := a.Have(
			"the trace dual of I is 𝒪*·I⁻¹",
			"«dual»(I) = fractional_mul(field_ring(K), «O», «D», «inv»(I))",
			By(host, invertibleI, integers, TraceIdealDual.At(K, I)))
		productNorm := a.Have(
			"the norm is multiplicative",
			"fractional_ideal_norm(K, fractional_mul(field_ring(K), «O», «D», «inv»(I))) = "+
				"fractional_ideal_norm(K, «D») * fractional_ideal_norm(K, «inv»(I))",
			By(
				numberField,
				boundedD,
				boundedInverse,
				ideal_norm.FractionalNormExtension.Read(fieldK).At(D, inverseI)))
		normI := a.Have(
			"I has positive norm, and I⁻¹ the reciprocal norm",
			"&0 < fractional_ideal_norm(K, I) ∧ "+
				"fractional_ideal_norm(K, «inv»(I)) = &1 / fractional_ideal_norm(K, I)",
			By(numberField, boundedI, ideal_norm.FractionalNormExtension.Read(fieldK).At(I, I)))
		normD := a.Have(
			"𝒪* has positive norm",
			"&0 < fractional_ideal_norm(K, «D»)",
			By(numberField, boundedD, ideal_norm.FractionalNormExtension.Read(fieldK).At(D, D)))
		codifferentNorm := a.Have(
			"the codifferent has norm 1/|d_K|",
			"fractional_ideal_norm(K, «D») * nf_discriminant(K) = &1",
			By(numberField, different.CodifferentNorm.Read(fieldK), NfDiscriminantDef.At(K)))
		discriminantPositive := a.Have(
			"so |d_K| = 1/N(𝒪*) is positive",
			"&0 < nf_discriminant(K)",
			ByArith(normD, codifferentNorm))
		root := a.Have(
			"√|d_K| is positive, and its square is |d_K|",
			"&0 < «root» ∧ «root» * «root» = nf_discriminant(K)",
			ByArith(discriminantPositive, real_sqrt.SqrtPos.At(x), real_sqrt.SqrtPowTwo.At(x)))
		positive := a.Have(
			"the covolume √|d_K|·N(I) is positive",
			"&0 < nf_volume(K, I)",
			ByArith(root, normI, NfVolumeDef.At(K, I)))
		dualNorm := a.Have(
			"N(I)·N(I*) = N(𝒪*)",
			"fractional_ideal_norm(K, I) * fractional_ideal_norm(K, «dual»(I)) = fractional_ideal_norm(K, «D»)",
			ByArith(normI, dual, productNorm))
		reciprocal := a.Have(
			"the covolumes of I and its dual multiply to 1",
			"nf_volume(K, I) * nf_volume(K, «dual»(I)) = &1",
			CalcEq(
				Leg(
					a.TermAs[Real](
						"«root» * fractional_ideal_norm(K, I) * («root» * fractional_ideal_norm(K, «dual»(I)))"),
					"each covolume is √|d_K| times the norm",
					Simp(Fwd(NfVolumeDef)),
					Refl()),
				Leg(
					a.TermAs[Real](
						"«root» * «root» * (fractional_ideal_norm(K, I) * fractional_ideal_norm(K, «dual»(I)))"),
					"regroup the product",
					ByArith()),
				Leg(
					a.TermAs[Real]("«root» * «root» * fractional_ideal_norm(K, «D»)"),
					"N(I)·N(I*) = N(𝒪*)",
					dualNorm.Rw()),
				FinalLeg(
					"|d_K|·N(𝒪*) = 1",
					ByArith(root, codifferentNorm)),
			))
		a.Show(
			"these are the two assertions",
			By(positive, reciprocal))
	}),
})}

// MinkowskiLattice — an invertible fractional ideal I of the host number field
// is a full lattice under the embeddings: its covolume √|d_K|·N(I) is positive,
// the covolume of its trace dual is the reciprocal, and I has an integer basis b
// whose embedding matrix (u_i(b_j)) has |det| equal to the covolume for every
// list u of the embeddings. The square of that determinant is the discriminant of
// b, whose absolute value is N(I)²·|d_K|; |det| and √|d_K|·N(I) are then two
// nonnegative square roots of one number.
var MinkowskiLattice = minkowskiLatticeThm{family.Add(registry.ProofEntry{
	Name: "MinkowskiLattice",
	Key:  "prop_114657e0c49d79c",
	Reading: "An invertible fractional ideal I has positive covolume nf_volume(K, I), its " +
		"trace dual has the reciprocal covolume, and I has an integer basis b with |det(u_i(b_j))| " +
		"= nf_volume(K, I) over the complex embedding matrix, for every listing u of the embeddings.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
		},
		Conclusion: "&0 < nf_volume(K, I) ∧ " +
			"nf_volume(K, I) * nf_volume(K, «dual»(I)) = &1 ∧ " +
			"(∃b:(num → complex). " +
			"    indexed_module_basis(«ℤ», restrict_module(«V», I), nf_degree(K), b) ∧ " +
			"    (∀u:(num → complex → complex). " +
			"        image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K) ⇒ " +
			"        |determinant(complex_ring, nf_degree(K), λi:num. λj:num. u(i, b(j)))| = nf_volume(K, I)))",
		Abbrev: Abbrev{
			{Name: "ℤ", Text: "restrict_ring(field_ring(K), integer_image(field_ring(K)))"},
			{Name: "V", Text: "regular_module(field_ring(K))"},
			{Name: "P", Text: "λi:num. λj:num. u(i, b(j))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, invertibleI Fact) {
		covolume := a.Have(
			"I has positive covolume, and the covolumes of I and of its dual multiply to 1",
			"&0 < nf_volume(K, I) ∧ nf_volume(K, I) * nf_volume(K, «dual»(I)) = &1",
			By(host, invertibleI, VolumeReciprocal.At(K, I)))
		b, basis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, invertibleI, IdealIntegerBasis.At(K, I)),
			"b")
		basisParts := a.Conjuncts(
			basis,
			"b is an integer basis of I",
			"its elements lie in K")
		discriminantNonneg := a.Have(
			"|d_K| is nonnegative",
			"&0 ≤ nf_discriminant(K)",
			ByArith(NfDiscriminantDef.At(K)))
		determinant := a.Have(
			"for every list u of the embeddings of K, |det(u_i(b_j))| is the covolume of I",
			Statement{
				Binders: "∀u:(num → complex → complex).",
				Hypotheses: []string{
					"image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K)",
				},
				Conclusion: "|determinant(complex_ring, nf_degree(K), λi:num. λj:num. u(i, b(j)))| = " +
					"nf_volume(K, I)",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Fun2[Nat, Complex, Complex]]("u")
				enumerates := c.Assume()
				det := c.TermAs[Complex]("determinant(complex_ring, nf_degree(K), «P»)")
				square := c.Have(
					"the square of det(u_i(b_j)) is the discriminant of b",
					"determinant(complex_ring, nf_degree(K), «P») * determinant(complex_ring, nf_degree(K), «P») = "+
						"basis_discriminant(K, nf_degree(K), b)",
					By(host, basisParts[1], enumerates, number_field_places.EmbeddingDeterminant.At(K, b, u)))
				absolute := c.Have(
					"so |det(u_i(b_j))|² = N(I)²·|d_K|",
					"|determinant(complex_ring, nf_degree(K), «P»)| * "+
						"|determinant(complex_ring, nf_degree(K), «P»)| = "+
						"fractional_ideal_norm(K, I) ^ 2 * nf_discriminant(K)",
					By(
						host,
						invertibleI,
						basisParts[0],
						square,
						IdealBasisDiscriminant.At(K, I, b),
						complex_abs.AbsMul.At(det, det)))
				x := c.TermAs[Real]("fractional_ideal_norm(K, I) ^ 2 * nf_discriminant(K)")
				c.Show(
					"|det(u_i(b_j))| and √|d_K|·N(I) are nonnegative square roots of N(I)²·|d_K|",
					ByArith(
						absolute,
						covolume,
						discriminantNonneg,
						complex_abs.AbsNonneg.At(det),
						real_sqrt.SqrtUnique.At(x, c.TermAs[Real]("|determinant(complex_ring, nf_degree(K), «P»)|")),
						real_sqrt.SqrtUnique.At(
							x,
							c.TermAs[Real]("real_sqrt(nf_discriminant(K)) * fractional_ideal_norm(K, I)")),
						NfVolumeDef.At(K, I),
						Scaled(
							c.TermAs[Real]("fractional_ideal_norm(K, I) ^ 2"),
							real_sqrt.SqrtPowTwo.At(c.TermAs[Real]("nf_discriminant(K)")))))
			}))
		a.Show(
			"b is the basis the third assertion asks for",
			By(covolume, basisParts[0], determinant))
	}),
})}
