// place_logs.go — the logarithm of the absolute value at an embedding: finite
// at every nonzero element of the field, and additive over products.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

// EmbeddingAbsPositive — an embedding of the host field into ℂ does not vanish
// at a nonzero element: u(x)·u(x⁻¹) = u(1) = 1.
var EmbeddingAbsPositive = embeddingAbsPositiveThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingAbsPositive",
	Key:  "prop_567558efbdf9e366",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "&0 < |u(x)|",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		host, embedding, inField, nonzero Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		inverse := a.Have(
			"x has an inverse in K",
			"K.inv(x) ∈ K.carrier ∧ x * K.inv(x) = &1",
			By(
				Normalized,
				host,
				nonzero,
				inField,
				At(field.InvIn.Read(fieldK), x),
				At(field.MulRightInverseOn.Read(fieldK), x),
				number_field_places.HostOperations.At(K)))
		homomorphism := a.Have(
			"an embedding is a ring homomorphism into ℂ",
			"ring_homomorphism(field_ring(K), complex_ring, u)",
			BySets(embedding, number_field_places.NfEmbeddingsDef))
		product := a.Have(
			"u(x) u(x⁻¹) = u(1) = 1",
			"u(x) * u(K.inv(x)) = &1",
			By(
				host,
				inField,
				inverse,
				homomorphism,
				ring_homomorphism.RingHomomorphism,
				field.FieldRingDef,
				complex_field.ComplexRingDef,
				number_field_places.HostOperations))
		value := a.Have(
			"so u(x) ≠ 0",
			"u(x) ≠ &0",
			ByArith(product))
		a.Show(
			"a nonzero complex number has positive absolute value",
			By(value, complex_abs.AbsPosIffNonzero.At(u.Apply(x))))
	}),
})}

// PlaceLogMul — at an embedding u, log|u(·)| turns a product of nonzero
// elements of the host field into a sum: u is multiplicative, and so are the
// absolute value and, on positive reals, the logarithm.
var PlaceLogMul = placeLogMulThm{family.Add(registry.ProofEntry{
	Name: "PlaceLogMul",
	Key:  "prop_4fed6b0c39d338c9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
			"y ∈ K.carrier",
			"y ≠ &0",
		},
		Conclusion: "log(|u(x * y)|) = log(|u(x)|) + log(|u(y)|)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x, y *Expr[Complex],
		host, embedding, xInField, xNonzero, yInField, yNonzero Fact,
	) {
		product := a.Have(
			"u(xy) = u(x) u(y)",
			"u(x * y) = u(x) * u(y)",
			By(host, embedding, xInField, yInField, number_field_places.EmbeddingMultiplicative.At(K, u, x, y)))
		a.Show(
			"|u(x) u(y)| = |u(x)| |u(y)|, both positive",
			By(
				product,
				complex_abs.AbsMul.At(u.Apply(x), u.Apply(y)),
				EmbeddingAbsPositive.At(K, u, x),
				EmbeddingAbsPositive.At(K, u, y),
				host,
				embedding,
				xInField,
				xNonzero,
				yInField,
				yNonzero,
				real_exp_log.LogMul.At(a.TermAs[Real]("|u(x)|"), a.TermAs[Real]("|u(y)|"))))
	}),
})}
