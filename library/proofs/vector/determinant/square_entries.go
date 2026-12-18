// square_entries.go — the determinant of size n reads a matrix only on its
// n × n square, and an array cut off to zero outside that square is a matrix
// over the ring.

package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// DeterminantSquareAgree — the determinant of size n reads a matrix only on
// the n × n square: two matrices with the same entries there have the same
// determinant. A permutation of the indices below n keeps every index below
// n, so each term of the Leibniz sum takes its entries from the square, and
// the two sums agree term by term.
var DeterminantSquareAgree = determinantSquareAgreeThm{family.Add(registry.ProofEntry{
	Name: "DeterminantSquareAgree",
	Key:  "prop_82794c1a7f42ef11",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀n:num. ∀P Q:(num → num → A).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ P(i, j) = Q(i, j)",
		},
		Conclusion: "determinant(R, n, P) = determinant(R, n, Q)",
	}, func(a *Argument, R *Expr[RingOps[A]], n *Expr[Nat], P, Q *Arrow2[Nat, Nat, A], agree Fact) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		products := a.Have(
			"along each permutation of the indices below n, P and Q have the same product of entries",
			Statement{
				Binders: "∀p:permutation(num).",
				Hypotheses: []string{
					"p ∈ symmetric_group({i:num | i < n})",
				},
				Conclusion: "module_sum(R.mul, R.one, {i:num | i < n}, λi:num. P(i, permutation_map(p, i))) = " +
					"module_sum(R.mul, R.one, {i:num | i < n}, λi:num. Q(i, permutation_map(p, i)))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[Nat]]("p")
				permutes := b.Assume()
				b.Show(
					"the permutation keeps every index below n, where P and Q agree",
					By(
						agree,
						permutes,
						finite_sum.ModuleSumCongruence,
						At(symmetric_group.SymmetricGroupMapsInto, indices, p)))
			}))
		a.Show(
			"so the two Leibniz sums agree term by term",
			Simp(Fwd(DeterminantDef)),
			By(products, finite_sum.ModuleSumCongruence))
	}),
})}

// MatrixOverTruncation — an array whose entries in the n×n block lie in R
// becomes a matrix over R once it is cut off to zero outside that block.
var MatrixOverTruncation = matrixOverTruncationThm{family.Add(registry.ProofEntry{
	Name: "MatrixOverTruncation",
	Key:  "prop_57d583121a1a5b41",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀F:(num → num → A).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ F(i, j) ∈ R.carrier",
		},
		Conclusion: "matrix_over(R, n, λi j:num. COND(i < n ∧ j < n, F(i, j), R.zero))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		F *Arrow2[Nat, Nat, A],
		entries Fact,
	) {
		a.Show(
			"inside the block the entries are F's, and outside they are zero",
			Simp(Fwd(matrix.MatrixOverEntries.Read(R))),
			By(entries, comm_ring.ZeroIn.Read(R), nat_order.NotLessThan))
	}),
})}
