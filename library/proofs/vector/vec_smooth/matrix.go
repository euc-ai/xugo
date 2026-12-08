// Smooth matrix operations are read entry by entry on a fixed finite block.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothDeterminant — the determinant of a smooth family of square
// matrices is smooth. Enumerate the permutations in the Leibniz sum
// and apply smoothness of finite sums and products to its signed terms.
var SmoothDeterminant = smoothDeterminantThm{family.Add(registry.ProofEntry{
	Name: "SmoothDeterminant",
	Key:  "prop_bcd548067a1ec33d",
	Build: family.Theorem(Statement{
		Binders: "∀d n:num. ∀U:set(num → real). ∀P:((num → real) → num → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(d)",
			"∀r s:num. r < n ∧ s < n ⇒ vec_smooth_on⟨d⟩(U, λx:(num → real). P(x, r, s))",
		},
		Conclusion: "vec_smooth_on⟨d⟩(U, λx:(num → real). determinant(real_ring, n, P(x)))",
		Abbrev: Abbrev{
			{Name: "leibnizTerm", Text: "λp:permutation(num). λx:(num → real). " +
				"    COND(permutation_even(n, p), &1, -&1) * " +
				"    module_sum(real_mul, &1, {j:num | j < n}, λj:num. P(x, j, permutation_map(p, j)))"},
			{Name: "entryProduct", Text: "λx:(num → real). Π_{j<n} P(x, j, permutation_map(p, j))"},
		},
	}, func(
		a *Argument,
		d, n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		P *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Real]],
		openU, entries Fact,
	) {
		type point = Fun[Nat, Real]
		type permutation = symmetric_group.Permutation[Nat]
		T, rows := a.LetAs[Set[Nat]]("T", "{i:num | i < n}")
		S, permutations := a.LetAs[Set[permutation]]("S", "symmetric_group(T)")
		finiteT := a.Have(
			"the range of rows is finite",
			"finite(T)",
			By(rows, num_segment.FiniteBelowStrict.At(n)))
		finiteS := a.Have(
			"there are finitely many permutations of those rows",
			"finite(S)",
			By(Normalized, permutations, finiteT, symmetric_group.SymmetricGroupFinite.At(T)))
		e, enumeration := a.ObtainAs[Fun[Nat, permutation]](
			"enumerate the permutations without repetition",
			"∃e:(num → permutation(num)). "+
				"    (∀i:num. i < card(S) ⇒ e(i) ∈ S) ∧ "+
				"    (∀p:permutation(num). p ∈ S ⇒ ∃i:num. i < card(S) ∧ e(i) = p) ∧ "+
				"    injective_on({i:num | i < card(S)}, e)",
			By(finiteS, num_segment.FiniteEnumeration.At(S)),
			Named("e"))
		image := a.Have(
			"the indices below the cardinality enumerate exactly S",
			"image(e, {i:num | i < card(S)}) = S",
			BySets(enumeration))
		_, terms := a.LetAs[Fun2[permutation, point, Real]]("g", "«leibnizTerm»")
		expansion := a.Have(
			"the determinant is the real sum of its Leibniz terms",
			"∀x:(num → real). determinant(real_ring, n, P(x)) = Σ_{p∈S} g(p, x)",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.Show(
					"the additive module fold over S is the ordinary real sum",
					Simp(Fwd(determinant.DeterminantDef), Fwd(real_ring.RealRingDef)),
					terms.Rw(),
					By(
						finiteS,
						permutations,
						rows,
						real_sum.RealModuleSum.At(
							b.TermAs[Fun[permutation, Real]]("λp:permutation(num). «leibnizTerm»(p, x)"), S)))
			}))
		reindexed := a.Have(
			"the sum over S is the sum over its enumeration",
			"∀x:(num → real). Σ_{p∈S} g(p, x) = Σ_{i<card(S)} g(e(i), x)",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.Show(
					"reindex by the injective enumeration",
					By(
						enumeration,
						image,
						real_sum.Image.At(
							b.TermAs[Set[Nat]]("{i:num | i < card(S)}"),
							e,
							b.TermAs[Fun[permutation, Real]]("λp:permutation(num). g(p, x)")),
						functions.ComposeApply))
			}))
		smoothTerm := a.Have(
			"each signed Leibniz term is smooth",
			"∀p:permutation(num). p ∈ S ⇒ vec_smooth_on⟨d⟩(U, g(p))",
			Derive(func(b *Argument) {
				p := b.FixAs[permutation]("p")
				inS := b.Assume()
				factors := b.Have(
					"all entries in the product are active entries of the matrix",
					"∀j:num. j < n ⇒ vec_smooth_on⟨d⟩(U, λx:(num → real). P(x, j, permutation_map(p, j)))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						active := c.Assume()
						column := c.Have(
							"a permutation of the active rows preserves their range",
							"permutation_map(p, j) < n",
							BySets(rows, permutations, inS, active, symmetric_group.SymmetricGroupMapsInto.At(T, p, j)))
						c.Show(
							"the entry at these two indices is smooth",
							By(column, active, entries.At(j, c.TermAs[Nat]("permutation_map(p, j)"))))
					}))
				sign := b.Have(
					"the sign is a constant function of the point",
					"vec_smooth_on⟨d⟩(U, λx:(num → real). COND(permutation_even(n, p), &1, -&1))",
					By(
						openU,
						euclidean_topology.OpenSubsetSpace.At(d, U),
						SmoothConst.At(d, U, b.TermAs[Real]("COND(permutation_even(n, p), &1, -&1)"))))
				product := b.Have(
					"the finite product of smooth entries is smooth",
					"vec_smooth_on⟨d⟩(U, «entryProduct»)",
					By(
						openU,
						factors,
						SmoothProduct.At(
							d,
							U,
							n,
							b.TermAs[Fun2[Nat, point, Real]]("λj:num. λx:(num → real). P(x, j, permutation_map(p, j))"))))
				asProduct := b.Have(
					"the multiplicative module fold is the ordinary real product",
					"g(p) = λx:(num → real). COND(permutation_even(n, p), &1, -&1) * «entryProduct»(x)",
					terms.Rw(),
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						c.Show(
							"both folds use real multiplication and have identity one",
							Simp(Fwd(real_product.RealProductDef)),
							By(
								num_segment.FiniteBelowStrict.At(n),
								At(
									finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid),
									c.TermAs[Set[Nat]]("{j:num | j < n}"),
									c.TermAs[Fun[Nat, Real]]("λj:num. P(x, j, permutation_map(p, j))"))))
					}))
				b.Show(
					"the signed product is smooth",
					asProduct.Rw(),
					By(
						openU,
						sign,
						product,
						SmoothMul.At(
							d,
							U,
							b.TermAs[Fun[point, Real]]("λx:(num → real). COND(permutation_even(n, p), &1, -&1)"),
							b.TermAs[Fun[point, Real]]("«entryProduct»"))))
			}))
		listed := a.Conjuncts(
			enumeration,
			"each listed permutation belongs to S",
			"the list reaches all of S",
			"the list has no repetitions")[0]
		smoothListed := a.Have(
			"every term in the enumerated sum is smooth",
			"∀i:num. i < card(S) ⇒ vec_smooth_on⟨d⟩(U, g(e(i)))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"apply smoothness to the listed permutation",
					By(below, listed.At(i), smoothTerm.At(b.TermAs[permutation]("e(i)"))))
			}))
		determinantSum := a.Have(
			"the determinant function is the enumerated real sum",
			"(λx:(num → real). determinant(real_ring, n, P(x))) = (λx:(num → real). Σ_{i<card(S)} g(e(i), x))",
			By(expansion, reindexed))
		a.Show(
			"the finite sum is smooth",
			determinantSum.Rw(),
			By(
				openU,
				smoothListed,
				SmoothSum.At(
					d,
					U,
					a.TermAs[Nat]("card(S)"),
					a.TermAs[Fun2[Nat, point, Real]]("λi:num. λx:(num → real). g(e(i), x)"))))
	}),
})}

// SmoothAdjugate — the adjugate of a smooth matrix family is smooth
// entrywise. An active cofactor is the determinant after replacing one
// column by a fixed vector, which preserves smoothness of the entries.
var SmoothAdjugate = smoothAdjugateThm{family.Add(registry.ProofEntry{
	Name: "SmoothAdjugate",
	Key:  "prop_5581c109b0a6dcb6",
	Reading: "Only the active entries of P matter. For either output " +
		"index outside the n-square, the adjugate entry is identically zero.",
	Build: family.Theorem(Statement{
		Binders: "∀d n i j:num. ∀U:set(num → real). ∀P:((num → real) → num → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(d)",
			"∀r s:num. r < n ∧ s < n ⇒ vec_smooth_on⟨d⟩(U, λx:(num → real). P(x, r, s))",
		},
		Conclusion: "vec_smooth_on⟨d⟩(U, λx:(num → real). matrix_adjugate(real_ring, n, P(x), i, j))",
		Abbrev: Abbrev{
			{Name: "replaced", Text: "λx:(num → real). " +
				"    matrix_replace_column(real_ring, n, P(x), i, λk:num. matrix_identity(real_ring, n, k, j))"},
		},
	}, func(
		a *Argument,
		d, n *Expr[Nat],
		i, j *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		P *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Real]],
		openU, entries Fact,
	) {
		a.Assuming(
			a.Term("i < n ∧ j < n"),
			"an entry outside the active square is constant zero",
			Simp(Fwd(determinant.AdjugateDef), Fwd(real_ring.RealRingDef)),
			By(openU, euclidean_topology.OpenSubsetSpace.At(d, U), SmoothConst.At(d, U, a.TermAs[Real]("&0"))))
		a.Do(Simp(Fwd(determinant.AdjugateDef)))
		smoothEntries := a.Have(
			"replacing the column by the fixed basis vector preserves entrywise smoothness",
			"∀r c:num. r < n ∧ c < n ⇒ vec_smooth_on⟨d⟩(U, λx:(num → real). «replaced»(x, r, c))",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				c := b.FixAs[Nat]("c")
				active := b.Assume()
				b.Cases(b.Term("c = i"))
				b.When(
					"an entry in the replacement column is a constant coordinate of the basis vector",
					func(b *Argument, _ Fact) {
						b.Show(
							"the basis coordinate is a smooth constant",
							Simp(Fwd(matrix.ColumnReplaceDef)),
							By(
								openU,
								euclidean_topology.OpenSubsetSpace.At(d, U),
								SmoothConst.At(d, U, b.TermAs[Real]("matrix_identity(real_ring, n, r, j)"))))
					})
				b.Otherwise(
					"every other column keeps its smooth entries",
					func(b *Argument, _ Fact) {
						b.Show(
							"apply smoothness of the original entry",
							Simp(Fwd(matrix.ColumnReplaceDef)),
							By(active, entries.At(r, c)))
					})
			}))
		a.Show(
			"the active cofactor is the determinant of this smooth family",
			By(
				openU,
				smoothEntries,
				SmoothDeterminant.At(d, n, U, a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]]("«replaced»"))))
	}),
})}

// SmoothMatrixInverse — where the determinant never vanishes, the
// cofactor formula for the inverse matrix has smooth entries. Each
// active entry multiplies a smooth cofactor by the smooth reciprocal
// of the determinant.
var SmoothMatrixInverse = smoothMatrixInverseThm{family.Add(registry.ProofEntry{
	Name: "SmoothMatrixInverse",
	Key:  "prop_8e4515cc797f047c",
	Build: family.Theorem(Statement{
		Binders: "∀d n i j:num. ∀U:set(num → real). ∀P:((num → real) → num → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(d)",
			"∀r s:num. r < n ∧ s < n ⇒ vec_smooth_on⟨d⟩(U, λx:(num → real). P(x, r, s))",
			"∀x:(num → real). x ∈ U ⇒ determinant(real_ring, n, P(x)) ≠ &0",
		},
		Conclusion: "vec_smooth_on⟨d⟩(U, λx:(num → real). matrix_inverse(real_field_ops, n, P(x), i, j))",
		Abbrev: Abbrev{
			{Name: "detFamily", Text: "λx:(num → real). determinant(real_ring, n, P(x))"},
			{Name: "adjEntry", Text: "λx:(num → real). matrix_adjugate(real_ring, n, P(x), i, j)"},
		},
	}, func(
		a *Argument,
		d, n, i, j *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		P *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Real]],
		openU, entries, nonzero Fact,
	) {
		type scalar = Fun[Fun[Nat, Real], Real]
		a.Assuming(
			a.Term("i < n ∧ j < n"),
			"an entry outside the active square is constant zero",
			Simp(Fwd(determinant.MatrixInverseDef), Fwd(real_field.RealFieldOpsDef)),
			By(openU, euclidean_topology.OpenSubsetSpace.At(d, U), SmoothConst.At(d, U, a.TermAs[Real]("&0"))))
		a.Do(Simp(Fwd(determinant.MatrixInverseDef), Fwd(real_field.RealFieldRing)))
		detSmooth := a.Have(
			"the determinant is smooth",
			"vec_smooth_on⟨d⟩(U, «detFamily»)",
			By(openU, entries, SmoothDeterminant.At(d, n, U, P)))
		reciprocal := a.Have(
			"the determinant has no zeros on U, so its reciprocal is smooth",
			"vec_smooth_on⟨d⟩(U, λx:(num → real). &1 / «detFamily»(x))",
			By(openU, detSmooth, nonzero, SmoothReciprocal.At(d, U, a.TermAs[scalar]("«detFamily»"))))
		adjugate := a.Have(
			"the adjugate entry is smooth",
			"vec_smooth_on⟨d⟩(U, «adjEntry»)",
			By(openU, entries, SmoothAdjugate.At(d, n, i, j, U, P)))
		inverseDeterminant := a.Simplified(
			reciprocal,
			Fwd(real_field.RealDivDef),
			Fwd(real_construction.MulLeftId))
		a.Show(
			"each active inverse entry is the product of these two smooth functions",
			By(
				openU,
				inverseDeterminant,
				adjugate,
				SmoothMul.At(
					d,
					U,
					a.TermAs[scalar]("λx:(num → real). real_inv(«detFamily»(x))"),
					a.TermAs[scalar]("«adjEntry»"))))
	}),
})}
