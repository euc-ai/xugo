// matrix.go — smooth families of square matrices, read entry by entry on
// a fixed finite block: the determinant, the adjugate and the inverse of a
// family with smooth entries have smooth entries, and a determinant is
// differentiated one column at a time.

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
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothDeterminant — the determinant of a smooth family of square
// matrices is smooth: it is the sum, over the finitely many permutations of
// the rows, of the Leibniz terms, each a constant sign times a finite
// product of smooth entries, and a sum of smooth functions over a finite set
// is smooth (SmoothSetSum).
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
		g, terms := a.LetAs[Fun2[permutation, point, Real]]("g", "«leibnizTerm»")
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
		determinantSum := a.Have(
			"the determinant function is the sum of the Leibniz terms over S",
			"(λx:(num → real). determinant(real_ring, n, P(x))) = (λx:(num → real). Σ_{p∈S} g(p, x))",
			By(expansion))
		a.Show(
			"a sum of smooth functions over the finite set S is smooth",
			determinantSum.Rw(),
			By(openU, finiteS, smoothTerm, SmoothSetSum.At(d, U, S, g)))
	}),
})}

// PartialDerivativeDeterminant — a determinant is differentiated one
// column at a time: its partial derivative is the sum over the columns of
// the determinants with that column differentiated. The Leibniz term at a
// permutation p is a sign times the product of the entries N(y, m, p(m)),
// one from each row; the product rule differentiates it one row at a
// time, and differentiating row m is differentiating column p(m), so the
// terms, read over the columns l = p(m), are the Leibniz terms at p of the
// matrices whose column l is D's and whose other columns are N(x)'s.
// Summing over the permutations and exchanging the two finite sums gives
// the formula.
var PartialDerivativeDeterminant = partialDerivativeDeterminantThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeDeterminant",
	Key:  "prop_68c387ffd6b69b62",
	Reading: "Only the k×k block of N(y) is read, and only its entries need partial " +
		"derivatives at x; at k = 0 the determinant is the constant 1 and the sum is empty.",
	Build: family.Theorem(Statement{
		Binders: "∀k r:num. " +
			"∀N:((num → real) → num → num → real). " +
			"∀D:(num → num → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < k ∧ j < k ⇒ partial_derivative_at(λy:(num → real). N(y, i, j), r, x, D(i, j))",
		},
		Conclusion: "partial_derivative_at(λy:(num → real). determinant(real_ring, k, N(y)), " +
			"    r, " +
			"    x, " +
			"    Σ_{l<k} determinant(real_ring, k, λi:num. λj:num. COND(j = l, D(i, j), N(x, i, j))))",
		Abbrev: Abbrev{
			{Name: "sign", Text: "λp:permutation(num). COND(permutation_even(k, p), &1, -&1)"},
			{Name: "leibnizTerm", Text: "λp:permutation(num). λy:(num → real). " +
				"    «sign»(p) * Π_{j<k} N(y, j, permutation_map(p, j))"},
			{Name: "rowDifferentiated", Text: "λp:permutation(num). λm:num. " +
				"    Π_{j<k} COND(j = m, D(j, permutation_map(p, j)), N(x, j, permutation_map(p, j)))"},
			{Name: "columnDifferentiated", Text: "λp:permutation(num). λl:num. " +
				"    Π_{j<k} COND(permutation_map(p, j) = l, D(j, permutation_map(p, j)), N(x, j, permutation_map(p, j)))"},
		},
	}, func(
		a *Argument,
		k, r *Expr[Nat],
		N *Expr[Fun3[Fun[Nat, Real], Nat, Nat, Real]],
		D *Expr[Fun2[Nat, Nat, Real]],
		x *Expr[Fun[Nat, Real]],
		entries Fact,
	) {
		type point = Fun[Nat, Real]
		type permutation = symmetric_group.Permutation[Nat]
		rows := a.TermAs[Set[Nat]]("{i:num | i < k}")
		S, permutations := a.LetAs[Set[permutation]]("S", "symmetric_group({i:num | i < k})")
		finiteS := a.Have(
			"there are finitely many permutations of the k rows",
			"finite(S)",
			By(
				permutations,
				num_segment.FiniteBelowStrict.At(k),
				symmetric_group.SymmetricGroupFinite.At(rows)))
		expansion := a.Have(
			"a determinant of order k is the sum of its Leibniz terms over the permutations",
			"∀M:(num → num → real). "+
				"    determinant(real_ring, k, M) = Σ_{p∈S} «sign»(p) * Π_{j<k} M(j, permutation_map(p, j))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Real]]("M")
				products := b.Have(
					"the multiplicative fold of the chosen entries is their real product",
					"∀p:permutation(num). "+
						"    module_sum(real_mul, &1, {i:num | i < k}, λi:num. M(i, permutation_map(p, i))) = "+
						"    Π_{i<k} M(i, permutation_map(p, i))",
					Derive(func(c *Argument) {
						c.FixAs[permutation]("p")
						c.Show(
							"real_product is the iterated real multiplication",
							Simp(Fwd(real_product.RealProductDef)),
							By(
								num_segment.FiniteBelowStrict.At(k),
								At(
									finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid),
									rows,
									c.TermAs[Fun[Nat, Real]]("λi:num. M(i, permutation_map(p, i))"))))
					}))
				term := b.TermAs[Fun[permutation, Real]](
					"λp:permutation(num). «sign»(p) * Π_{i<k} M(i, permutation_map(p, i))")
				b.Show(
					"the additive fold over S is the real sum",
					Simp(Fwd(determinant.DeterminantDef), Fwd(real_ring.RealRingDef), Fwd(products)),
					By(finiteS, permutations, real_sum.RealModuleSum.At(term, S)))
			}))
		termDerivative := a.Have(
			"each Leibniz term of N(y) is differentiated one row at a time, read column by column",
			Statement{
				Binders:    "∀p:permutation(num).",
				Hypotheses: []string{"p ∈ S"},
				Conclusion: "partial_derivative_at(«leibnizTerm»(p), " +
					"    r, " +
					"    x, " +
					"    «sign»(p) * Σ_{l<k} «columnDifferentiated»(p, l))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[permutation]("p")
				inS := b.Assume()
				mapP := b.TermAs[Fun[Nat, Nat]]("permutation_map(p)")
				inside := b.Have(
					"p keeps the rows below k below k",
					"∀j:num. j < k ⇒ permutation_map(p, j) < k",
					BySets(permutations, inS, At(symmetric_group.SymmetricGroupMapsInto.Inst[Nat](), rows, p)))
				factors := b.Have(
					"so each chosen entry has its partial derivative at x",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < k"},
						Conclusion: "partial_derivative_at(λy:(num → real). N(y, j, permutation_map(p, j)), " +
							"    r, " +
							"    x, " +
							"    D(j, permutation_map(p, j)))",
					},
					By(entries, inside))
				product := b.Have(
					"the product rule differentiates their product one row at a time",
					"partial_derivative_at(λy:(num → real). Π_{j<k} N(y, j, permutation_map(p, j)), "+
						"    r, "+
						"    x, "+
						"    Σ_{m<k} «rowDifferentiated»(p, m))",
					By(
						factors,
						PartialDerivativeProduct.At(
							k,
							b.TermAs[Fun2[Nat, point, Real]]("λj:num. λy:(num → real). N(y, j, permutation_map(p, j))"),
							b.TermAs[Fun[Nat, Real]]("λj:num. D(j, permutation_map(p, j))"),
							r,
							x)))
				oneToOne := b.Have(
					"p is one to one",
					"∀j m:num. permutation_map(p, j) = permutation_map(p, m) ⇔ j = m",
					By(symmetric_group.MapBijective.At(p), functions.InjectiveOnDef, set_basic.InUniv))
				onto := b.Have(
					"and carries the rows below k onto the columns below k",
					"image(permutation_map(p), {i:num | i < k}) = {i:num | i < k}",
					By(permutations, inS, symmetric_group.SymmetricGroupMapsOnto.At(rows, p)))
				injective := b.Have(
					"one to one on them in particular",
					"injective_on({i:num | i < k}, permutation_map(p))",
					By(
						symmetric_group.MapBijective.At(p),
						functions.InjectiveOnSubset.At(mapP, rows, b.TermAs[Set[Nat]]("𝕌")),
						set_order.SubsetUniv))
				reindexed := b.Have(
					"so a sum over the columns l is the sum over the rows m at l = p(m)",
					"Σ_{l<k} «columnDifferentiated»(p, l) = Σ_{m<k} «columnDifferentiated»(p, permutation_map(p, m))",
					By(
						onto,
						injective,
						real_sum.Image.At(rows, mapP, b.TermAs[Fun[Nat, Real]]("«columnDifferentiated»(p)")),
						functions.ComposeApply))
				columns := b.Have(
					"differentiating row m is differentiating column p(m)",
					"Σ_{m<k} «rowDifferentiated»(p, m) = Σ_{l<k} «columnDifferentiated»(p, l)",
					Simp(Fwd(reindexed), Fwd(oneToOne)),
					Refl())
				b.Show(
					"so the Leibniz term's derivative is the sign times that of the product",
					By(
						product,
						columns,
						PartialDerivativeScale.At(
							b.TermAs[Fun[point, Real]]("λy:(num → real). Π_{j<k} N(y, j, permutation_map(p, j))"),
							r,
							x,
							b.TermAs[Real]("«sign»(p)"),
							b.TermAs[Real]("Σ_{m<k} «rowDifferentiated»(p, m)"))))
			}))
		columnSum := a.Have(
			"the determinants with one column differentiated add up to the same "+
				"terms, the sums over the columns and over the permutations exchanged",
			"Σ_{l<k} determinant(real_ring, k, λi:num. λj:num. COND(j = l, D(i, j), N(x, i, j))) = "+
				"Σ_{p∈S} «sign»(p) * Σ_{l<k} «columnDifferentiated»(p, l)",
			Simp(Fwd(expansion), Fwd(real_sum.ScalarLeft)),
			By(
				finiteS,
				num_segment.FiniteBelowStrict,
				real_sum.Swap.At(
					rows,
					S,
					a.TermAs[Fun2[Nat, permutation, Real]](
						"λl:num. λp:permutation(num). «sign»(p) * «columnDifferentiated»(p, l)"))))
		determinantSum := a.Have(
			"the determinant of N(y) is the sum of its Leibniz terms",
			"(λy:(num → real). determinant(real_ring, k, N(y))) = "+
				"(λy:(num → real). Σ_{p∈S} «leibnizTerm»(p, y))",
			Simp(Fwd(expansion)),
			Refl())
		a.Show(
			"the derivative of the sum is the sum of the derivatives of its terms",
			determinantSum.Rw(),
			By(
				finiteS,
				termDerivative,
				columnSum,
				At(
					PartialDerivativeSetSum,
					S,
					a.TermAs[Fun2[permutation, point, Real]](
						"λp:permutation(num). λy:(num → real). «leibnizTerm»(p, y)"),
					a.TermAs[Fun[permutation, Real]](
						"λp:permutation(num). «sign»(p) * Σ_{l<k} «columnDifferentiated»(p, l)"),
					r,
					x)))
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
