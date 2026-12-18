package determinant

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MatrixKernelDeterminantNonzero — a real square matrix with trivial kernel
// has nonzero determinant: its action on n-vectors is the column map on the
// coordinate module over ℝ, and over a field a matrix whose column map has
// trivial kernel is nonsingular.
var MatrixKernelDeterminantNonzero = matrixKernelDeterminantNonzeroThm{family.Add(registry.ProofEntry{
	Name: "MatrixKernelDeterminantNonzero",
	Key:  "prop_286a54962b459545",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P:(num → num → real).",
		Hypotheses: []string{
			"matrix⟨n, n⟩(real_of_num(0), P)",
			"∀v:(num → real). " +
				"    vec⟨n⟩(real_of_num(0), v) ∧ matrix_act⟨n⟩(real_add, real_mul, P, v) = «zero vector» ⇒ " +
				"    v = «zero vector»",
		},
		Conclusion: "determinant(real_ring, n, P) ≠ &0",
		Abbrev: Abbrev{
			{Name: "zero vector", Text: "λi:num. real_of_num(0)"},
			{Name: "indices", Text: "{i:num | i < n}"},
			{Name: "space", Text: "free_module_record(real_ring, «indices»)"},
			{Name: "coordinate map", Text: "λw:(num → real). λr:num. " +
				"    module_sum(real_ring.add, real_ring.zero, «indices», λk:num. P(r, k) * w(k))"},
		},
	}, func(a *Argument, n *Expr[Nat], P *Mat[Real, DimN, DimN], square, trivialKernel Fact) {
		R := a.TermAs[module_record.RingOps[Real]]("real_ring")
		indices := a.TermAs[Set[Nat]]("«indices»")

		reals := a.Have(
			"all real numbers lie in the scalar ring",
			"real_ring.carrier = 𝕌",
			Simp(Fwd(real_ring.RealRingDef), Fwd(module_record.RingCarrierDef)),
			Refl())
		overP := a.Have(
			"P, padded with zeros, has its entries in the whole real carrier",
			"matrix_over(real_ring, n, P)",
			By(
				reals,
				square,
				matrix.MatrixOverDef.At(R, P),
				real_ring.RealRingDef,
				module_record.RingZeroDef,
				set_basic.InUniv))
		coordinates := a.Have(
			"the coordinate module consists of vectors that vanish from n onward",
			"∀v:(num → real). vec⟨n⟩(real_of_num(0), v) ⇔ v ∈ «space».carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("v")
				b.Show(
					"both membership predicates prescribe the same zero padding",
					Simp(
						Fwd(real_ring.RealRingDef),
						Fwd(vec_space.VecDef.Inst[Real]()),
						Fwd(matrix.CoordinateVectorMember.Inst[Real]()),
						Fwd(module_record.RingCarrierDef),
						Fwd(module_record.RingZeroDef),
						Fwd(set_basic.InUniv.Inst[Real]())),
					Basic())
			}))
		zero := a.Have(
			"the zero of the coordinate module is the constant zero vector",
			"«space».zero = «zero vector»",
			Simp(
				Fwd(real_ring.RealRingDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(module_record.ModZeroDef.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(module_record.RingZeroDef),
				Fwd(function_module.FunZeroDef)),
			Refl())
		action := a.Have(
			"the column map is the coordinate action of P",
			"«coordinate map» = matrix_act⟨n⟩(real_add, real_mul, P)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, Real]]("w")
				b.FixAs[Nat]("r")
				summand := b.TermAs[Fun[Nat, Real]]("λk:num. P(r, k) * w(k)")
				b.Show(
					"the row sum in the module is the real dot product",
					Simp(
						Fwd(real_ring.RealRingDef),
						Fwd(matrix.MatrixActDef),
						Fwd(module_record.RingAddDef),
						Fwd(module_record.RingZeroDef),
						Fwd(dot.DotDef),
						Rev(real_sum.RealSumDef)),
					By(num_segment.FiniteBelowStrict.At(n), real_sum.RealModuleSum.At(summand, indices)))
			}))
		zeroKernel := a.Have(
			"the column map has trivial kernel in the coordinate module",
			"∀v:(num → real). v ∈ «space».carrier ∧ «coordinate map»(v) = «space».zero ⇒ v = «space».zero",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				inKernel := b.Assume()
				b.Show(
					"the assumed kernel condition for P applies to v",
					By(coordinates.At(v), trivialKernel.At(v), action, zero, inKernel))
			}))
		a.Show(
			"over the real field, a matrix whose column map has trivial kernel is nonsingular",
			By(
				overP,
				zeroKernel,
				real_field.RealFieldRing,
				real_field.RealFieldOpsDef,
				ColumnMapKernelNonsingular.Read(real_field.FieldOn).At(n, P)))
	}),
})}

// DiagonalDominanceNonsingular — a real n × n matrix within R of c times the
// identity, entry by entry, with n·R < c, has nonzero determinant: if Pv = 0,
// each row writes c·v(j) as the combination of v with the deviations from
// c·I, so |c|·|v(j)| ≤ R·Σ|v(k)|, and summing over the rows gives
// |c|·Σ|v(k)| ≤ n·R·Σ|v(k)|, which forces v = 0 below n; a matrix whose rows
// kill no nonzero vector is nonsingular.
var DiagonalDominanceNonsingular = diagonalDominanceNonsingularThm{family.Add(registry.ProofEntry{
	Name: "DiagonalDominanceNonsingular",
	Key:  "prop_1b56c1b12af50548",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀P:(num → num → real). ∀c R:real.",
		Hypotheses: []string{
			"∀i k:num. i < n ∧ k < n ⇒ |P(i, k) - COND(i = k, c, &0)| ≤ R",
			"&n * R < c",
		},
		Conclusion: "determinant(real_ring, n, P) ≠ &0",
	}, func(ctx *Script, headline string) *GoalStackNode {
		kernel := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀P:(num → num → real). ∀c R:real. ∀v:num → real.",
			Hypotheses: []string{
				"∀i k:num. i < n ∧ k < n ⇒ |P(i, k) - COND(i = k, c, &0)| ≤ R",
				"&n * R < c",
				"∀i:num. i < n ⇒ Σ_{k<n} P(i, k) * v(k) = &0",
			},
			Conclusion: "Σ_{k<n} |v(k)| = &0",
		}, func(
			a *Argument,
			n *Expr[Nat],
			P *Expr[Fun2[Nat, Nat, Real]],
			c, R *Expr[Real],
			v *Expr[Fun[Nat, Real]],
			near, gap, kills Fact,
		) {
			below := a.TermAs[Set[Nat]]("{k:num | k < n}")
			row := a.Have(
				"each row isolates c·v(j) against the deviations from c·I",
				"∀j:num. j < n ⇒ c * v(j) = Σ_{k<n} (COND(j = k, c, &0) - P(j, k)) * v(k)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					jBelow := b.Assume()
					pointwise := b.Have(
						"termwise",
						"∀k:num. (COND(j = k, c, &0) - P(j, k)) * v(k) = COND(k = j, c * v(j), &0) - P(j, k) * v(k)",
						StripQuant(),
						ByArith())
					delta := b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = j, c * v(j), &0)")
					b.Show(
						"the delta sum is c·v(j) and the row of P sums to zero",
						ByArith(
							pointwise,
							kills.At(j),
							jBelow,
							real_sum.CongruenceEverywhere.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λk:num. (COND(j = k, c, &0) - P(j, k)) * v(k)"),
								b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = j, c * v(j), &0) - P(j, k) * v(k)")),
							real_sum.Sub.At(below, delta, b.TermAs[Fun[Nat, Real]]("λk:num. P(j, k) * v(k)")),
							real_sum.Delta.At(b.TermAs[Real]("c * v(j)"), below, j),
							num_segment.FiniteBelowStrict.At(n)))
				}))
			rowBound := a.Have(
				"so |c·v(j)| ≤ R·Σ|v(k)|",
				"∀j:num. j < n ⇒ |c * v(j)| ≤ R * Σ_{k<n} |v(k)|",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					jBelow := b.Assume()
					termwise := b.Have(
						"each deviation is at most R",
						"∀k:num. k ∈ {k:num | k < n} ⇒ |(COND(j = k, c, &0) - P(j, k)) * v(k)| ≤ R * |v(k)|",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							kIn := d.Assume()
							deviation := d.TermAs[Real]("COND(j = k, c, &0) - P(j, k)")
							vk := d.TermAs[Real]("|v(k)|")
							d.Show(
								"a product of absolute values",
								ByArith(
									near.At(j, k),
									jBelow,
									kIn,
									real_sgn_abs.AbsMul.At(deviation, d.TermAs[Real]("v(k)")),
									real_order_ring.LessEqMul2.At(d.TermAs[Real]("|COND(j = k, c, &0) - P(j, k)|"), R, vk, vk),
									real_sgn_abs.AbsNonneg))
						}))
					dominated := b.Have(
						"so the row is at most Σ R·|v(k)|",
						"|Σ_{k<n} (COND(j = k, c, &0) - P(j, k)) * v(k)| ≤ Σ_{k<n} R * |v(k)|",
						By(
							termwise,
							real_sum.Dominated.At(
								below,
								b.TermAs[Fun[Nat, Real]]("λk:num. (COND(j = k, c, &0) - P(j, k)) * v(k)"),
								b.TermAs[Fun[Nat, Real]]("λk:num. R * |v(k)|")),
							num_segment.FiniteBelowStrict))
					b.Show(
						"R comes out of the sum",
						ByArith(
							row.At(j),
							jBelow,
							dominated,
							real_sum.ScalarLeft.At(R, b.TermAs[Fun[Nat, Real]]("λk:num. |v(k)|"), below)))
				}))
			summed := a.Have(
				"summing over the rows",
				"Σ_{j<n} |c * v(j)| ≤ Σ_{j<n} R * Σ_{k<n} |v(k)|",
				By(
					rowBound,
					real_sum.Monotone.At(
						below,
						a.TermAs[Fun[Nat, Real]]("λj:num. |c * v(j)|"),
						a.TermAs[Fun[Nat, Real]]("λj:num. R * Σ_{k<n} |v(k)|")),
					num_segment.FiniteBelowStrict))
			factored := a.Have(
				"the left side is |c|·Σ|v(k)|",
				"Σ_{j<n} |c * v(j)| = |c| * Σ_{k<n} |v(k)|",
				By(
					real_sum.CongruenceEverywhere.At(
						below,
						a.TermAs[Fun[Nat, Real]]("λj:num. |c * v(j)|"),
						a.TermAs[Fun[Nat, Real]]("λj:num. |c| * |v(j)|")),
					real_sgn_abs.AbsMul,
					real_sum.ScalarLeft.At(a.TermAs[Real]("|c|"), a.TermAs[Fun[Nat, Real]]("λk:num. |v(k)|"), below)))
			nonnegative := a.Have(
				"Σ|v(k)| ≥ 0",
				"&0 ≤ Σ_{k<n} |v(k)|",
				By(real_sum.Nonneg.At(below, a.TermAs[Fun[Nat, Real]]("λk:num. |v(k)|")), real_sgn_abs.AbsNonneg))
			a.Show(
				"|c|·Σ|v(k)| ≤ n·R·Σ|v(k)| with n·R < c ≤ |c| forces Σ|v(k)| = 0",
				ByArith(
					factored,
					nonnegative,
					summed,
					gap,
					real_sum.ConstBelow.At(n, a.TermAs[Real]("R * Σ_{k<n} |v(k)|"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			P *Expr[Fun2[Nat, Nat, Real]],
			c, R *Expr[Real],
			near, gap Fact,
		) {
			below := a.TermAs[Set[Nat]]("{k:num | k < n}")
			trivialRows := a.Have(
				"the rows of P kill no nonzero vector",
				"∀v:num → real. (∀i:num. i < n ⇒ Σ_{k<n} P(i, k) * v(k) = &0) ⇒ ∀k:num. k < n ⇒ v(k) = &0",
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					kills := b.Assume()
					total := b.Have(
						"so Σ|v(k)| = 0",
						"Σ_{k<n} |v(k)| = &0",
						By(At(kernel, n, P, c, R, v), near, gap, kills))
					l := b.FixAs[Nat]("l")
					lBelow := b.Assume()
					zeroAbs := b.Have(
						"so |v(l)| = 0",
						"|v(l)| = &0",
						By(
							lBelow,
							total,
							real_sum.NonnegEqZero.At(below, b.TermAs[Fun[Nat, Real]]("λk:num. |v(k)|"), l),
							real_sgn_abs.AbsNonneg,
							num_segment.FiniteBelowStrict))
					b.Show(
						"and v(l) = 0",
						ByArith(zeroAbs))
				}))
			a.Show(
				"a matrix whose rows kill no nonzero vector is nonsingular",
				By(trivialRows, TrivialKernelNonsingular.At(n, P)))
		})
	}),
})}

// TrivialKernelNonsingular — a real n × n matrix whose rows kill no nonzero
// vector, as sums below n, has nonzero determinant: cut to n × n it is a
// square matrix with the same determinant and the same trivial kernel.
var TrivialKernelNonsingular = trivialKernelNonsingularThm{family.Add(registry.ProofEntry{
	Name: "TrivialKernelNonsingular",
	Key:  "prop_3a8b912e87fcc065",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P:(num → num → real).",
		Hypotheses: []string{
			"∀v:num → real. (∀i:num. i < n ⇒ Σ_{k<n} P(i, k) * v(k) = &0) ⇒ ∀k:num. k < n ⇒ v(k) = &0",
		},
		Conclusion: "determinant(real_ring, n, P) ≠ &0",
	}, func(a *Argument, n *Expr[Nat], P *Expr[Fun2[Nat, Nat, Real]], trivialRows Fact) {
		below := a.TermAs[Set[Nat]]("{k:num | k < n}")
		A, aDef := a.LetAs[Fun2[Nat, Nat, Real]]("A", "λi:num. λk:num. COND(i < n ∧ k < n, P(i, k), &0)")
		square := a.Have(
			"A, P cut to n × n, is an n × n matrix",
			"matrix⟨n, n⟩(real_of_num(0), A)",
			By(
				aDef,
				MatrixOverTruncation.Read(real_ring.CommRingOn).At(n, P),
				matrix.MatrixOverDef,
				real_ring.RealRingDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef,
				set_basic.InUniv))
		trivial := a.Have(
			"A has trivial kernel",
			Statement{
				Binders: "∀v:num → real.",
				Hypotheses: []string{
					"vec⟨n⟩(real_of_num(0), v)",
					"matrix_act⟨n⟩(real_add, real_mul, A, v) = (λi:num. real_of_num(0))",
				},
				Conclusion: "v = (λi:num. real_of_num(0))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				given := b.Conjuncts(
					b.Assume(),
					"v is an n-vector",
					"Av = 0")
				rows := b.Have(
					"every row of P kills v",
					"∀i:num. i < n ⇒ Σ_{k<n} P(i, k) * v(k) = &0",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						iBelow := d.Assume()
						viaA := d.Have(
							"the i-th coordinate of Av",
							"Σ_{k<n} A(i, k) * v(k) = &0",
							By(
								given[1],
								At(matrix.MatrixActDef,
									d.TermAs[Fun2[Real, Real, Real]]("real_add"),
									d.TermAs[Fun2[Real, Real, Real]]("real_mul"),
									n,
									A,
									v,
									i),
								At(euclidean.DotIsSum, n, d.TermAs[Fun[Nat, Real]]("A(i)"), v)))
						d.Show(
							"A agrees with P in row i",
							By(
								iBelow,
								aDef,
								viaA,
								real_sum.Congruence.At(
									below,
									d.TermAs[Fun[Nat, Real]]("λk:num. A(i, k) * v(k)"),
									d.TermAs[Fun[Nat, Real]]("λk:num. P(i, k) * v(k)"))))
					}))
				vanish := b.Have(
					"so v vanishes below n",
					"∀k:num. k < n ⇒ v(k) = &0",
					By(trivialRows.At(v), rows))
				b.Show(
					"each coordinate of v vanishes",
					Funext(),
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						d.Cases(d.Term("i < n"))
						d.When(
							"below n by the trivial kernel of P",
							func(e *Argument, lt Fact) {
								e.Show(
									"v(i) = 0",
									By(lt, vanish.At(i)))
							})
						d.Otherwise(
							"from n on v is padded with zeros",
							func(e *Argument, notLt Fact) {
								e.Show(
									"v is an n-vector",
									By(notLt, given[0], vec_space.VecDef, nat_order.NotLessThan))
							})
					}))
			}))
		a.Show(
			"a matrix with trivial kernel is nonsingular",
			By(
				trivial,
				aDef,
				square,
				At(MatrixKernelDeterminantNonzero, n, A),
				DeterminantSquareAgree.At(a.TermAs[RingOps[Real]]("real_ring"), n, P, A)))
	}),
})}

// RealMatrixInverse — a real n × n matrix of nonzero determinant has a
// two-sided inverse, written with sums below n: cut to n × n it is a matrix
// over the real field with the same determinant, so its cofactor inverse
// inverts it on either side.
var RealMatrixInverse = realMatrixInverseThm{family.Add(registry.ProofEntry{
	Name: "RealMatrixInverse",
	Key:  "prop_231f50e4ea37e462",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀P:(num → num → real).",
		Hypotheses: []string{"determinant(real_ring, n, P) ≠ &0"},
		Conclusion: "∃Q:(num → num → real). " +
			"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} P(i, k) * Q(k, j) = COND(i = j, &1, &0)) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} Q(i, k) * P(k, j) = COND(i = j, &1, &0))",
	}, func(a *Argument, n *Expr[Nat], P *Expr[Fun2[Nat, Nat, Real]], nonsingular Fact) {
		realRing := a.TermAs[RingOps[Real]]("real_ring")
		A, aDef := a.LetAs[Fun2[Nat, Nat, Real]]("A", "λi:num. λj:num. COND(i < n ∧ j < n, P(i, j), &0)")
		square := a.Have(
			"A, P cut to n × n, is a matrix over the reals",
			"matrix_over(real_ring, n, A)",
			By(
				aDef,
				MatrixOverTruncation.Read(real_ring.CommRingOn).At(n, P),
				real_ring.RealRingDef,
				module_record.RingZeroDef,
				module_record.RingCarrierDef,
				set_basic.InUniv))
		nonsingularA := a.Have(
			"det A = det P ≠ 0",
			"determinant(real_ring, n, A) ≠ &0",
			By(nonsingular, aDef, DeterminantSquareAgree.At(realRing, n, A, P)))
		inField := a.Have(
			"read in the real field",
			"matrix_over(field_ring(real_field_ops), n, A) ∧ "+
				"determinant(field_ring(real_field_ops), n, A) ≠ real_field_ops.zero",
			By(Normalized, nonsingularA, square, real_field.RealFieldRing, real_field.RealFieldOpsDef))
		C := a.TermAs[Fun2[Nat, Nat, Real]]("matrix_inverse(real_field_ops, n, A)")
		inverse := a.Conjuncts(
			a.Have(
				"A has the cofactor inverse C on either side",
				"matrix_product(real_ring, n, A, matrix_inverse(real_field_ops, n, A)) = "+
					"matrix_identity(real_ring, n) ∧ "+
					"matrix_product(real_ring, n, matrix_inverse(real_field_ops, n, A), A) = "+
					"matrix_identity(real_ring, n)",
				By(inField, MatrixInverse.Read(real_field.FieldOn).At(n, A), real_field.RealFieldRing)),
			"AC = I",
			"CA = I")
		entries := a.Have(
			"the entries of a product with A are sums below n",
			"∀Q:num → num → real. ∀i j:num. "+
				"    matrix_product(real_ring, n, Q, A, i, j) = Σ_{k<n} Q(i, k) * A(k, j) ∧ "+
				"    matrix_product(real_ring, n, A, Q, i, j) = Σ_{k<n} A(i, k) * Q(k, j)",
			StripQuant(),
			Simp(Fwd(matrix.MatrixProductDef), Fwd(real_ring.RealRingDef)),
			By(real_sum.RealModuleSum, num_segment.FiniteBelowStrict.At(n)))
		a.Show(
			"C is the inverse of P below n",
			Witness(C),
			Derive(func(b *Argument) {
				right := b.Have(
					"PC = I below n",
					Statement{
						Binders:    "∀i j:num.",
						Hypotheses: []string{"i < n", "j < n"},
						Conclusion: "Σ_{k<n} P(i, k) * matrix_inverse(real_field_ops, n, A, k, j) = COND(i = j, &1, &0)",
					},
					Derive(func(c *Argument) {
						i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
						below := c.Assume()
						same := c.Have(
							"A agrees with P in row i",
							"Σ_{k<n} A(i, k) * matrix_inverse(real_field_ops, n, A, k, j) = "+
								"Σ_{k<n} P(i, k) * matrix_inverse(real_field_ops, n, A, k, j)",
							By(
								aDef,
								below,
								real_sum.Congruence.At(
									c.TermAs[Set[Nat]]("{k:num | k < n}"),
									c.TermAs[Fun[Nat, Real]]("λk:num. A(i, k) * matrix_inverse(real_field_ops, n, A, k, j)"),
									c.TermAs[Fun[Nat, Real]]("λk:num. P(i, k) * matrix_inverse(real_field_ops, n, A, k, j)"))))
						c.Show(
							"the entry of AC = I",
							By(entries.At(C, i, j), same, below, inverse[0], matrix.MatrixIdentityDef, real_ring.RealRingDef))
					}))
				left := b.Have(
					"CP = I below n",
					Statement{
						Binders:    "∀i j:num.",
						Hypotheses: []string{"i < n", "j < n"},
						Conclusion: "Σ_{k<n} matrix_inverse(real_field_ops, n, A, i, k) * P(k, j) = COND(i = j, &1, &0)",
					},
					Derive(func(c *Argument) {
						i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
						below := c.Assume()
						same := c.Have(
							"A agrees with P in column j",
							"Σ_{k<n} matrix_inverse(real_field_ops, n, A, i, k) * A(k, j) = "+
								"Σ_{k<n} matrix_inverse(real_field_ops, n, A, i, k) * P(k, j)",
							By(
								aDef,
								below,
								real_sum.Congruence.At(
									c.TermAs[Set[Nat]]("{k:num | k < n}"),
									c.TermAs[Fun[Nat, Real]]("λk:num. matrix_inverse(real_field_ops, n, A, i, k) * A(k, j)"),
									c.TermAs[Fun[Nat, Real]]("λk:num. matrix_inverse(real_field_ops, n, A, i, k) * P(k, j)"))))
						c.Show(
							"the entry of CA = I",
							By(entries.At(C, i, j), same, below, inverse[1], matrix.MatrixIdentityDef, real_ring.RealRingDef))
					}))
				b.Show(
					"both sides",
					By(right, left))
			}))
	}),
})}

// LeftInverseRecoversVector — a left inverse undoes a real n × n matrix on
// vectors: when QP = I below n, applying P to v and then Q gives v back below
// n, Σ_i Q(l, i)·Σ_k P(i, k)·v(k) = Σ_k (QP)(l, k)·v(k) = v(l).
var LeftInverseRecoversVector = leftInverseRecoversVectorThm{family.Add(registry.ProofEntry{
	Name: "LeftInverseRecoversVector",
	Key:  "prop_ae9a85c6ef3a6b82",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P Q:(num → num → real). ∀v:num → real. ∀l:num.",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} Q(i, k) * P(k, j) = COND(i = j, &1, &0)",
			"l < n",
		},
		Conclusion: "Σ_{i<n} Q(l, i) * Σ_{k<n} P(i, k) * v(k) = v(l)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Expr[Fun2[Nat, Nat, Real]],
		v *Expr[Fun[Nat, Real]],
		l *Expr[Nat],
		left, lBelow Fact,
	) {
		below := a.TermAs[Set[Nat]]("{k:num | k < n}")
		swapped := a.Have(
			"exchange the two sums",
			"Σ_{i<n} Q(l, i) * Σ_{k<n} P(i, k) * v(k) = Σ_{k<n} Σ_{i<n} Q(l, i) * (P(i, k) * v(k))",
			By(
				real_sum.CongruenceEverywhere.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * Σ_{k<n} P(i, k) * v(k)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. Σ_{k<n} Q(l, i) * (P(i, k) * v(k))")),
				real_sum.ScalarLeft,
				real_sum.Swap.At(
					below, below, a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λk:num. Q(l, i) * (P(i, k) * v(k))")),
				num_segment.FiniteBelowStrict))
		collapsed := a.Have(
			"QP = I leaves v(k) at k = l alone",
			"∀k:num. k < n ⇒ Σ_{i<n} Q(l, i) * (P(i, k) * v(k)) = COND(k = l, v(l), &0)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				kBelow := c.Assume()
				regrouped := c.Have(
					"regroup each term",
					"∀i:num. Q(l, i) * (P(i, k) * v(k)) = Q(l, i) * P(i, k) * v(k)",
					StripQuant(),
					ByArith())
				factored := c.Have(
					"v(k) factors out of the sum",
					"Σ_{i<n} Q(l, i) * (P(i, k) * v(k)) = (Σ_{i<n} Q(l, i) * P(i, k)) * v(k)",
					By(
						regrouped,
						real_sum.CongruenceEverywhere.At(
							below,
							c.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * (P(i, k) * v(k))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * P(i, k) * v(k)")),
						real_sum.ScalarRight.At(
							c.TermAs[Real]("v(k)"), c.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * P(i, k)"), below)))
				c.Show(
					"the entry (l, k) of QP",
					ByArith(left.At(a.TermAs[Nat]("l"), k), lBelow, kBelow, factored))
			}))
		delta := a.Have(
			"so the double sum is a sum of a Kronecker delta",
			"Σ_{i<n} Q(l, i) * Σ_{k<n} P(i, k) * v(k) = Σ_{k<n} COND(k = l, v(l), &0)",
			By(
				collapsed,
				swapped,
				real_sum.Congruence.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λk:num. Σ_{i<n} Q(l, i) * (P(i, k) * v(k))"),
					a.TermAs[Fun[Nat, Real]]("λk:num. COND(k = l, v(l), &0)"))))
		a.Show(
			"which picks out v(l)",
			By(delta, lBelow, real_sum.Delta.At(a.TermAs[Real]("v(l)"), below, a.TermAs[Nat]("l"))))
	}),
})}

// NonsingularTrivialKernel — the rows of a real n × n matrix of nonzero
// determinant kill no nonzero vector: with Q its inverse,
// v(l) = Σ_j (QP)(l, j)·v(j) = Σ_i Q(l, i)·Σ_j P(i, j)·v(j) = 0.
var NonsingularTrivialKernel = nonsingularTrivialKernelThm{family.Add(registry.ProofEntry{
	Name: "NonsingularTrivialKernel",
	Key:  "prop_e80f0506a7bac5af",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P:(num → num → real). ∀v:num → real. ∀l:num.",
		Hypotheses: []string{
			"determinant(real_ring, n, P) ≠ &0",
			"∀i:num. i < n ⇒ Σ_{k<n} P(i, k) * v(k) = &0",
			"l < n",
		},
		Conclusion: "v(l) = &0",
	}, func(
		a *Argument,
		n *Expr[Nat],
		P *Expr[Fun2[Nat, Nat, Real]],
		v *Expr[Fun[Nat, Real]],
		l *Expr[Nat],
		nonsingular, kills, lBelow Fact,
	) {
		below := a.TermAs[Set[Nat]]("{k:num | k < n}")
		Q, inverted := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"P has a two-sided inverse Q",
			"∃Q:num → num → real. "+
				"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} P(i, k) * Q(k, j) = COND(i = j, &1, &0)) ∧ "+
				"    (∀i j:num. i < n ∧ j < n ⇒ Σ_{k<n} Q(i, k) * P(k, j) = COND(i = j, &1, &0))",
			By(At(RealMatrixInverse, n, P), nonsingular))
		left := a.Conjuncts(
			inverted,
			"PQ = I",
			"QP = I")[1]
		zero := a.Have(
			"Q applied to the vanishing rows gives zero",
			"Σ_{i<n} Q(l, i) * Σ_{k<n} P(i, k) * v(k) = &0",
			By(
				kills,
				real_sum.EqZero.At(below, a.TermAs[Fun[Nat, Real]]("λi:num. Q(l, i) * Σ_{k<n} P(i, k) * v(k)")),
				real_ring.MulRightZero))
		a.Show(
			"Q undoes P, so v(l) is Q applied to the vanishing rows, 0",
			By(zero, LeftInverseRecoversVector.At(n, P, Q, v, l), left, lBelow))
	}),
})}

// DualColumns — when det M ≠ 0 and the rows of N are dual to the rows of
// M, Σ_m M(i, m)N(j, m) = δ_{ij}, the columns are dual too. Cut to n × n, M is a
// matrix A over the reals and the transpose of N a matrix B with AB = I;
// det A = det M ≠ 0 makes A invertible, so B = (A⁻¹A)B = A⁻¹(AB) = A⁻¹ is
// also a left inverse, and the entries of BA = I are the forms of the
// columns.
var DualColumns = dualColumnsThm{family.Add(registry.ProofEntry{
	Name: "DualColumns",
	Key:  "prop_c38d8976278494a9",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀k l:num.",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ Σ_{m<n} M(i, m) * N(j, m) = COND(i = j, &1, &0)",
			"k < n",
			"l < n",
		},
		Conclusion: "Σ_{m<n} M(m, k) * N(m, l) = COND(k = l, &1, &0)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		M, N *Expr[Fun2[Nat, Nat, Real]],
		k, l *Expr[Nat],
		nonsingular, dual, kBelow, lBelow Fact,
	) {
		A, ADef := a.LetAs[Fun2[Nat, Nat, Real]]("A", "λi:num. λj:num. COND(i < n ∧ j < n, M(i, j), &0)")
		B, BDef := a.LetAs[Fun2[Nat, Nat, Real]]("B", "λi:num. λj:num. COND(i < n ∧ j < n, N(j, i), &0)")
		square := a.Have(
			"M and the transpose of N cut to n × n are matrices over the reals",
			"matrix_over(real_ring, n, A) ∧ matrix_over(real_ring, n, B)",
			ADef.Rw(),
			BDef.Rw(),
			Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		matrices := a.Conjuncts(
			square,
			"A is an n × n real matrix",
			"so is B")
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		nonsingularA := a.Have(
			"A agrees with M on the n × n block, so det A = det M ≠ 0",
			"determinant(real_ring, n, A) ≠ &0",
			By(nonsingular, ADef, DeterminantSquareAgree.At(realRing, n, A, M)))
		C, CDef := a.LetAs[Fun2[Nat, Nat, Real]]("C", "matrix_inverse(real_field_ops, n, A)")
		inverse := a.Conjuncts(
			a.Have(
				"so A has the inverse C on either side",
				"matrix_over(real_ring, n, C) ∧ "+
					"matrix_product(real_ring, n, A, C) = matrix_identity(real_ring, n) ∧ "+
					"matrix_product(real_ring, n, C, A) = matrix_identity(real_ring, n)",
				By(
					CDef,
					a.Have(
						"read in the real field",
						"matrix_over(field_ring(real_field_ops), n, A) ∧ "+
							"determinant(field_ring(real_field_ops), n, A) ≠ real_field_ops.zero",
						By(Normalized, nonsingularA, matrices[0], real_field.RealFieldRing, real_field.RealFieldOpsDef)),
					MatrixInverse.Read(real_field.FieldOn).At(n, A),
					real_field.RealFieldRing)),
			"C is an n × n real matrix",
			"AC = I",
			"CA = I")
		rightInverse := a.Have(
			"AB = I: its entries are the forms ⟨M(i), N(j)⟩ inside the block and 0 outside",
			"matrix_mul(real_add, real_mul, n, A, B) = matrix_identity(real_ring, n)",
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.Do(
					ADef.Rw(),
					BDef.Rw(),
					Simp(
						Fwd(matrix.MatrixMulDef),
						Fwd(euclidean.DotIsSum),
						Fwd(matrix.MatrixIdentityDef),
						Fwd(matrix.TransposeDef),
						Fwd(real_ring.RealRingDef)))
				summand := b.TermAs[Fun[Nat, Real]](
					"λm:num. COND(i < n ∧ m < n, M(i, m), &0) * COND(m < n ∧ j < n, N(j, m), &0)")
				below := b.TermAs[Set[Nat]]("{m:num | m < n}")
				b.Cases(b.Term("i < n ∧ j < n"))
				b.When(
					"inside the block the entry is ⟨M(i), N(j)⟩ = δ_{ij}",
					func(c *Argument, inside Fact) {
						pointwise := c.Have(
							"below n each term is M(i, m)N(j, m)",
							Statement{
								Binders: "∀m:num.",
								Hypotheses: []string{
									"m ∈ {m:num | m < n}",
								},
								Conclusion: "COND(i < n ∧ m < n, M(i, m), &0) * COND(m < n ∧ j < n, N(j, m), &0) = " +
									"M(i, m) * N(j, m)",
							},
							ByArith(inside))
						c.Show(
							"the rows of M and N are dual",
							ByArith(
								pointwise,
								inside,
								dual.At(i, j),
								real_sum.Congruence.At(below, summand, c.TermAs[Fun[Nat, Real]]("λm:num. M(i, m) * N(j, m)"))))
					})
				b.Otherwise(
					"outside the block every term and the entry of I are 0",
					func(c *Argument, outside Fact) {
						zero := c.Have(
							"each term vanishes",
							Statement{
								Binders: "∀m:num.",
								Hypotheses: []string{
									"m ∈ {m:num | m < n}",
								},
								Conclusion: "COND(i < n ∧ m < n, M(i, m), &0) * COND(m < n ∧ j < n, N(j, m), &0) = &0",
							},
							ByArith(outside))
						c.Show(
							"a sum of zeros",
							ByArith(outside, zero, real_sum.EqZero.At(below, summand)))
					})
			}))
		leftInverse := a.Have(
			"B = (CA)B = C(AB) = C, so BA = CA = I",
			"matrix_product(real_ring, n, B, A) = matrix_identity(real_ring, n)",
			By(
				Normalized,
				rightInverse,
				inverse[0],
				inverse[2],
				matrices[0],
				matrices[1],
				real_ring.RealRingDef,
				matrix.MatrixProductAgrees.Read(real_ring.CommRingOn).At(n, A, B),
				matrix.MatrixProductLeftIdentity.Read(real_ring.CommRingOn).At(n, B),
				matrix.MatrixProductRightIdentity.Read(real_ring.CommRingOn).At(n, C),
				matrix.MatrixProductAssociative.Read(real_ring.CommRingOn).At(n, C, A, B)))
		entry := a.Have(
			"the (l, k) entry of BA is δ_{lk}",
			"matrix_mul(real_add, real_mul, n, B, A, l, k) = COND(l = k, &1, &0)",
			By(
				lBelow,
				leftInverse,
				real_ring.RealRingDef,
				matrix.MatrixProductAgrees.Read(real_ring.CommRingOn).At(n, B, A),
				matrix.MatrixIdentityDef))
		columns := a.Have(
			"below n the terms of that entry are M(m, k)N(m, l)",
			Statement{
				Binders: "∀m:num.",
				Hypotheses: []string{
					"m ∈ {m:num | m < n}",
				},
				Conclusion: "COND(l < n ∧ m < n, N(m, l), &0) * COND(m < n ∧ k < n, M(m, k), &0) = " +
					"M(m, k) * N(m, l)",
			},
			ByArith(kBelow, lBelow))
		form := a.Have(
			"and that entry is the form of column k of M against column l of N",
			"matrix_mul(real_add, real_mul, n, B, A, l, k) = Σ_{m<n} M(m, k) * N(m, l)",
			ADef.Rw(),
			BDef.Rw(),
			Simp(Fwd(matrix.MatrixMulDef), Fwd(euclidean.DotIsSum), Fwd(matrix.TransposeDef)),
			By(
				columns,
				real_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{m:num | m < n}"),
					a.TermAs[Fun[Nat, Real]](
						"λm:num. COND(l < n ∧ m < n, N(m, l), &0) * COND(m < n ∧ k < n, M(m, k), &0)"),
					a.TermAs[Fun[Nat, Real]]("λm:num. M(m, k) * N(m, l)"))))
		a.Show(
			"δ_{lk} = δ_{kl}",
			ByArith(entry, form))
	}),
})}
