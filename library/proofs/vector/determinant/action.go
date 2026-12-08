// action.go — over a field, a matrix P acts onto once P·Q has a nonzero
// determinant for some Q.

package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// MatrixRightInverseOnto — over a field on the whole type, an m × n matrix
// P acts onto when, for some n × m matrix Q, the product P·Q has a nonzero
// determinant: P·Q then has an inverse Z on the right, and P takes
// Q·(Z·y) to ((P·Q)·Z)·y, which is y.
var MatrixRightInverseOnto = matrixRightInverseOntoThm{family.Add(registry.ProofEntry{
	Name: "MatrixRightInverseOnto",
	Key:  "prop_2fcf2fc62c394e59",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀n m:num. ∀P Q:(num → num → A). ∀y:(num → A).",
		Hypotheses: []string{
			"L.carrier = 𝕌",
			"matrix⟨m, n⟩(P)",
			"matrix⟨n, m⟩(Q)",
			"determinant(field_ring(L), m, matrix_mul(n, P, Q)) ≠ L.zero",
			"vec⟨m⟩(y)",
		},
		Conclusion: "∃x:(num → A). vec⟨n⟩(x) ∧ matrix_act⟨n⟩(P, x) = y",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		whole Fact,
		n, m *Expr[Nat],
		P, Q *Arrow2[Nat, Nat, A],
		shapeP, shapeQ, nonsingular Fact,
		y *Arrow[Nat, A],
		target Fact,
	) {
		ring := a.Have(
			"on the whole type the field's ring is a commutative ring, where the laws of matrices hold",
			"comm_ring(field_ring(L))",
			By(
				whole,
				field.RingOn.Read(L),
				comm_ring.CommRingOnUniverse,
				module_record.RestrictRingDef,
				field.FieldRingDef))
		product := a.TermAs[Fun2[Nat, Nat, A]]("matrix_mul(n, P, Q)")
		square := a.Have(
			"P·Q is m × m with its entries in the whole type, a square matrix over the field's ring",
			"matrix_over(field_ring(L), m, matrix_mul(n, P, Q))",
			Simp(Fwd(field.FieldRingDef), Fwd(matrix.MatrixOverDef)),
			By(whole, shapeP, shapeQ, At(matrix.MatrixMulMatrix.Read(ring), m, n, m, P, Q), set_basic.InUniv))
		Z, inverse := a.ObtainAs[Fun2[Nat, Nat, A]](
			"its determinant being nonzero, P·Q has an inverse Z",
			"∃Z:(num → num → A). "+
				"    matrix_product(field_ring(L), m, matrix_mul(n, P, Q), Z) = matrix_identity(field_ring(L), m)",
			By(nonsingular, square, At(DeterminantZeroIffDependent.Read(L), m, product)))
		rightInverse := a.Have(
			"on the whole type the field's product of matrices is matrix_mul, so (P·Q)·Z is the identity",
			"matrix_mul(m, matrix_mul(n, P, Q), Z) = matrix_identity(field_ring(L), m)",
			By(whole, inverse, matrix.MatrixProductAgrees.Read(field.RingOn.Read(L)), field.FieldRingDef))
		// Z inverts P·Q on the right, so Q·(Z·y) is a preimage of y under P.
		preimage := a.TermAs[Fun[Nat, A]]("matrix_act⟨m⟩(Z, y)")
		a.Take(a.TermAs[Fun[Nat, A]]("matrix_act⟨m⟩(Q, matrix_act⟨m⟩(Z, y))"))
		isVector := a.Have(
			"Q, an n × m matrix, takes Z·y to an n-vector",
			"vec⟨n⟩(matrix_act⟨m⟩(Q, matrix_act⟨m⟩(Z, y)))",
			By(shapeQ, matrix.MatrixActVec.Read(ring), field.FieldRingDef))
		image := a.Have(
			"P takes Q·(Z·y) to ((P·Q)·Z)·y, the identity applied to y",
			"matrix_act⟨n⟩(P, matrix_act⟨m⟩(Q, matrix_act⟨m⟩(Z, y))) = y",
			CalcEq(
				Leg(
					a.TermAs[Fun[Nat, A]]("matrix_act⟨m⟩(matrix_mul(n, P, Q), matrix_act⟨m⟩(Z, y))"),
					"acting by Q and then by P is acting by P·Q",
					By(At(matrix.MatrixActAssoc.Read(ring), n, m, P, Q, preimage), field.FieldRingDef)),
				Leg(
					a.TermAs[Fun[Nat, A]]("matrix_act⟨m⟩(matrix_mul(m, matrix_mul(n, P, Q), Z), y)"),
					"acting by Z and then by P·Q is acting by (P·Q)·Z",
					By(At(matrix.MatrixActAssoc.Read(ring), m, m, product, Z, y), field.FieldRingDef)),
				Leg(
					a.TermAs[Fun[Nat, A]]("matrix_act⟨m⟩(matrix_identity(field_ring(L), m), y)"),
					"(P·Q)·Z is the identity",
					rightInverse.Rw()),
				FinalLeg(
					"the identity fixes the m-vector y",
					By(matrix.MatrixActIdentity.Read(ring).At(proof.InhabitFrom(y, target)), field.FieldRingDef))))
		a.Show(
			"Q·(Z·y) is an n-vector that P takes to y",
			By(isVector, image))
	}),
})}
