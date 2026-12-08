package determinant

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerMatrixNonsingularLift — Every square integer matrix is congruent modulo a positive integer to a matrix of nonzero determinant.
var IntegerMatrixNonsingularLift = integerMatrixNonsingularLiftThm{family.Add(registry.ProofEntry{
	Name: "IntegerMatrixNonsingularLift", Key: "prop_2bc94a8fddfbe0b8",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀m:int. ∀A:(num → num → int).",
		Hypotheses: []string{"0 < m", "matrix_over(int_ring,n,A)"},
		Conclusion: "∃B:(num → num → int). " +
			"    matrix_over(int_ring,n,B) ∧ " +
			"    determinant(int_ring,n,B)≠0 ∧ " +
			"    (∀i j:num. ∃z:int. B(i,j)=A(i,j)+m*z)",
	}, func(a *Argument, n *Expr[Nat], m *Expr[Int], A *Arrow2[Nat, Nat, Int], given Fact) {
		Z := a.TermAs[RingOps[Int]]("int_ring")
		I, iDef := a.LetAs[Fun2[Nat, Nat, Int]]("I", "matrix_identity(int_ring,n)")
		B, bDef := a.LetAs[Fun2[Nat, Nat, Int]]("B", "λi:num. λj:num. I(i,j)+(m+1)*(A(i,j)-I(i,j))")
		a.Take(B)
		ring := a.Have(
			"the integers form a commutative ring",
			"comm_ring_on(int_ring)",
			By(int_real_lift.CommRingOn))
		identity := a.Have(
			"the identity has the prescribed matrix dimensions",
			"matrix_over(int_ring,n,I)",
			By(iDef, ring, matrix.MatrixIdentityOver.At(Z, n)))
		zeros := a.Have(
			"the input and identity vanish outside the square",
			"∀i j:num. n≤i ∨ n≤j ⇒ A(i,j)=0 ∧ I(i,j)=0",
			By(
				Normalized,
				given,
				identity,
				ring,
				matrix.MatrixOverEntries.At(Z, n, A),
				matrix.MatrixOverEntries.At(Z, n, I),
				int_real_lift.IntRingDef))
		outside := a.Have(
			"the new matrix also vanishes outside the square",
			"∀i j:num. n≤i ∨ n≤j ⇒ B(i,j)=0",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				off := b.Assume()
				both := b.Have(
					"both entries at these indices vanish",
					"A(i,j)=0 ∧ I(i,j)=0",
					By(Normalized, off, At(zeros, i, j)))
				b.Show(
					"the defining combination of zero entries is zero",
					ByArith(bDef, both))
			}))
		over := a.Have(
			"all entries are integers and the matrix has size n",
			"matrix_over(int_ring,n,B)",
			BySets(
				outside,
				ring,
				matrix.MatrixOverEntries.At(Z, n, B),
				int_real_lift.IntegerRingCarrierUniversal,
				int_real_lift.IntRingDef))
		identCong := a.Have(
			"the matrix is the identity modulo one more than the modulus",
			"∀i j:num. ∃z:int. z∈int_ring.carrier ∧ B(i,j)=int_ring.add(I(i,j),int_ring.mul(m+1,z))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Take(b.TermAs[Int]("A(i,j)-I(i,j)"))
				b.Show(
					"the entry difference supplies the coefficient",
					BySets(bDef, int_real_lift.IntegerRingCarrierUniversal, int_real_lift.IntRingDef))
			}))
		modulus := a.TermAs[Int]("m+1")
		inside := a.Have(
			"the second modulus belongs to the integer ring",
			"m+1∈int_ring.carrier",
			BySets(int_real_lift.IntegerRingCarrierUniversal))
		_, cong := a.ObtainAs[Int](
			"determinants preserve the entrywise congruence",
			"∃w:int. "+
				"    w∈int_ring.carrier ∧ "+
				"    determinant(int_ring,n,B)=int_ring.add(determinant(int_ring,n,I),int_ring.mul(m+1,w))",
			By(
				Normalized,
				identCong,
				over,
				identity,
				ring,
				inside,
				DeterminantCongruent.At(Z, n, modulus, B, I)))
		det := a.Have(
			"the determinant is one modulo the second modulus",
			"determinant(int_ring,n,B)=1+(m+1)*w",
			By(Normalized, cong, iDef, ring, DeterminantIdentity.At(Z, n), int_real_lift.IntRingDef))
		nonzero := a.Have(
			"one plus a multiple of the second modulus cannot be zero",
			"determinant(int_ring,n,B)≠0",
			Derive(func(b *Argument) {
				b.Cases(b.Term("0≤w"))
				b.When(
					"a nonnegative multiple makes the determinant positive",
					func(c *Argument, sign Fact) {
						c.Show(
							"the determinant is at least one",
							ByArith(det, given, sign))
					})
				b.Otherwise(
					"a negative multiple subtracts at least two",
					func(c *Argument, sign Fact) {
						c.Show(
							"the determinant is strictly negative",
							ByArith(det, given, sign))
					})
			}))
		residue := a.Have(
			"the new matrix has the original residue at every entry",
			"∀i j:num. ∃z:int. B(i,j)=A(i,j)+m*z",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Take(b.TermAs[Int]("A(i,j)-I(i,j)"))
				b.Show(
					"expanding the entry gives the original residue",
					ByArith(bDef))
			}))
		a.Show(
			"the integral lift is nonsingular and has the prescribed residues",
			By(Normalized, over, nonzero, residue))
	}),
})}
