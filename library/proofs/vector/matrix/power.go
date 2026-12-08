// power.go — the powers of a square matrix over a ring.
//
// `matrix_pow(R, n, P, m)` is the m-th power of P under the carrier
// ring's product: the zeroth power is the identity, whatever P is, and
// each further power multiplies by P on the left. Over a commutative ring
// a power of a matrix over the ring stays one, and the exponents behave
// as a monoid's do: multiplying two powers adds their exponents, and a
// power of a power multiplies them. Matrices congruent modulo c have
// congruent powers.

package matrix

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// MatrixPowDef — The m-th power of an n by n matrix under the matrix product.
var MatrixPowDef = matrixPowDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixPowDef",
	Key:   "prop_3297f28a6427cd90",
	Deps:  []registry.EntryLike{MatrixProductDef, MatrixIdentityDef},
	Const: "matrix_pow",
	Type:  "ring_ops(A) → num → (num → num → A) → num → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). ∀m:num. " +
			"    matrix_pow(R, n, P, m) = monoid_pow(matrix_product(R, n), matrix_identity(R, n), P, m)",
	},
	Reading: "The power at 0 is the n by n identity matrix, " +
		"whatever P is, and each further power multiplies by P on the left.",
})}

// MatrixPowerEquations — The zeroth power is the identity and each successor multiplies by the matrix on the left.
var MatrixPowerEquations = matrixPowerEquationsThm{family.Add(registry.ProofEntry{
	Name: "MatrixPowerEquations",
	Key:  "prop_1d128850c4190fa9",
	Build: family.Theorem("∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). "+
		"    matrix_pow(R, n, P, 0) = matrix_identity(R, n) ∧ "+
		"    (∀d:num. matrix_pow(R, n, P, suc(d)) = matrix_product(R, n, P, matrix_pow(R, n, P, d)))",
		func(a *Argument, R *Expr[RingOps[A]], n *Expr[Nat], P *Arrow2[Nat, Nat, A]) {
			a.Do(
				Simp(Fwd(MatrixPowDef), Fwd(comm_monoid.MonoidPowDef)),
				Basic(),
			)
		}),
})}

// MatrixPowerOver — A power stays in the matrix carrier by closure under multiplication.
var MatrixPowerOver = matrixPowerOverThm{family.Add(registry.ProofEntry{
	Name: "MatrixPowerOver",
	Key:  "prop_43ca07f2f2a583dd",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀m:num.",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "matrix_over(R, n, matrix_pow(R, n, P, m))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		m *Expr[Nat],
		over Fact,
	) {
		a.Induct(m)
		a.Base(
			"the identity lies over the ring",
			func(b *Argument) {
				b.Show(
					"the zeroth power is the identity",
					Simp(Fwd(MatrixPowDef), Fwd(comm_monoid.MonoidPowDef)),
					By(MatrixIdentityOver.Read(R).At(n)))
			})
		a.Step(
			"multiply by another copy of the matrix",
			func(b *Argument, ih Fact) {
				b.Show(
					"the next power is a product of matrices over the ring",
					By(
						over,
						ih,
						MatrixProductOver.Read(R).At(n, P, b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, m)")),
						MatrixPowerEquations.At(b.TermAs[RingOps[A]]("R"), n, P)))
			})
	}),
})}

// MatrixPowerAdd — Multiplying powers of one matrix adds their exponents.
var MatrixPowerAdd = matrixPowerAddThm{family.Add(registry.ProofEntry{
	Name: "MatrixPowerAdd",
	Key:  "prop_ffa06101b9863ac7",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀r m:num.",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "matrix_pow(R, n, P, r + m) = " +
			"matrix_product(R, n, matrix_pow(R, n, P, r), matrix_pow(R, n, P, m))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		r, m *Expr[Nat],
		over Fact,
	) {
		equ := MatrixPowerEquations.At(a.TermAs[RingOps[A]]("R"), n, P)
		pm := a.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, m)")
		a.Induct(r)
		a.Base(
			"an exponent of zero contributes the identity",
			func(b *Argument) {
				b.Show(
					"the identity fixes the second power",
					Simp(Fwd(nat_arith.Add)),
					By(
						Normalized,
						over,
						equ,
						MatrixPowerOver.Read(R).At(n, P, m),
						MatrixProductLeftIdentity.Read(R).At(n, pm)))
			})
		a.Step(
			"associate the extra factor with the first power",
			func(b *Argument, ih Fact) {
				pr := b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, r)")
				b.Show(
					"the recursion and associativity give the successor equation",
					Simp(Fwd(nat_arith.Add)),
					By(
						ih,
						over,
						equ,
						MatrixPowerOver.Read(R).At(n, P, m),
						MatrixPowerOver.Read(R).At(n, P, r),
						MatrixProductAssociative.Read(R).At(n, P, pr, pm)))
			})
	}),
})}

// MatrixPowerMultiply — Taking the m-th power of the r-th power multiplies their exponents.
var MatrixPowerMultiply = matrixPowerMultiplyThm{family.Add(registry.ProofEntry{
	Name: "MatrixPowerMultiply",
	Key:  "prop_104df5656f1853ef",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀r m:num.",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "matrix_pow(R, n, matrix_pow(R, n, P, r), m) = matrix_pow(R, n, P, r * m)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		r, m *Expr[Nat],
		over Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		step := MatrixPowerEquations.At(ops, n, a.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, r)"))
		a.Induct(m)
		a.Base(
			"at exponent zero both powers are the identity",
			func(b *Argument) {
				b.Show(
					"the zero power is independent of its base",
					By(nat_arith.MulZero, MatrixPowerEquations.At(ops, n, P), step))
			})
		a.Step(
			"each extra copy adds r to the exponent",
			func(b *Argument, ih Fact) {
				b.Show(
					"the sum of exponents is r times the successor",
					By(
						ih,
						over,
						nat_arith.MulSuc.At(r, m),
						step,
						MatrixPowerAdd.Read(R).At(n, P, r, b.TermAs[Nat]("r * m"))))
			})
	}),
})}

// MatrixPowerCongruent — congruent matrices have congruent powers: when
// P ≡ Q modulo c entry by entry, Pᵐ ≡ Qᵐ. The zeroth powers are both the
// identity, and each further power multiplies the congruence of the powers
// before it by P ≡ Q, as the product respects congruence in both factors.
var MatrixPowerCongruent = matrixPowerCongruentThm{family.Add(registry.ProofEntry{
	Name: "MatrixPowerCongruent",
	Key:  "prop_778bbbf852c99979",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P Q:(num → num → A). ∀m i j:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"matrix_over(R, d, P)",
			"matrix_over(R, d, Q)",
			"∀u v:num. ∃z:A. z ∈ R.carrier ∧ P(u, v) = Q(u, v) + c * z",
		},
		Conclusion: "∃z:A. " +
			"    z ∈ R.carrier ∧ matrix_pow(R, d, P, m, i, j) = matrix_pow(R, d, Q, m, i, j) + c * z",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		P, Q *Arrow2[Nat, Nat, A],
		scalar, overP, overQ, congruent Fact,
	) {
		a.Induct("m")
		a.Base(
			"the zeroth powers are both the identity",
			func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				identity := b.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)")
				b.Take(b.TermAs[A]("R.zero"))
				b.Show(
					"an entry of the identity is itself plus c times zero",
					SplitConjAll(
						Case(
							"zero lies in the ring",
							By(comm_ring.ZeroIn.Read(R))),
						Case(
							"adding c times zero changes nothing",
							Simp(Fwd(MatrixPowerEquations)),
							ByArith(
								R,
								scalar,
								comm_ring.ZeroIn.Read(R),
								MatrixIdentityOver.Read(R).At(d),
								MatrixOverEntries.Read(R).At(d, identity)))))
			})
		a.Step(
			"multiply the congruence of the powers by that of the matrices",
			func(b *Argument, ih Fact) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				m := b.TermAs[Nat]("m")
				powerP := b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, d, P, m)")
				powerQ := b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, d, Q, m)")
				entries := b.Have(
					"the matrices and their m-th powers have their entries in the ring",
					"∀u v:num. "+
						"    P(u, v) ∈ R.carrier ∧ "+
						"    Q(u, v) ∈ R.carrier ∧ "+
						"    matrix_pow(R, d, P, m, u, v) ∈ R.carrier ∧ "+
						"    matrix_pow(R, d, Q, m, u, v) ∈ R.carrier",
					By(
						overP,
						overQ,
						MatrixPowerOver.Read(R).At(d, P, m),
						MatrixPowerOver.Read(R).At(d, Q, m),
						MatrixOverEntries.Read(R).At(d, P),
						MatrixOverEntries.Read(R).At(d, Q),
						MatrixOverEntries.Read(R).At(d, powerP),
						MatrixOverEntries.Read(R).At(d, powerQ)))
				b.Show(
					"the next powers are the products by P and by Q",
					Simp(Fwd(MatrixPowerEquations)),
					By(
						congruent,
						ih,
						entries,
						MatrixProductCongruent.Read(R).At(d, b.MemberOf[on.R](c, scalar), P, Q, powerP, powerQ, i, j)))
			})
	}),
})}
