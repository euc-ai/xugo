package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// AdjugateOver — the cofactor construction stays over the carrier ring.
var AdjugateOver = adjugateOverThm{family.Add(registry.ProofEntry{
	Name: "AdjugateOver",
	Key:  "prop_43f96df2610a9068",
	Build: family.Theorem(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{"matrix_over(c, n, P)"},
		Conclusion: "matrix_over(c, n, matrix_adjugate(c, n, P))",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		over Fact,
	) {
		ring := a.TermAs[RingOps[A]]("c")
		a.Show(
			"check the entries of the adjugate and its zero padding",
			Simp(Fwd(matrix.MatrixOverEntries.Read(c)), Fwd(AdjugateDef)),
			SplitConj(
				Case(
					"every cofactor lies in the ring",
					Derive(func(b *Argument) {
						i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
						b.Cases(b.Term("i < n ∧ j < n"))
						b.When(
							"inside the square, the cofactor is a replacement determinant",
							func(d *Argument, inside Fact) {
								basis := d.VecAs[A, DimN]("delta_at(c.zero, c.one, j)")
								indices := d.TermAs[Set[Nat]]("{k:num | k < n}")
								replaced := d.Have(
									"replacing column i by basis column j gives a matrix over the ring",
									"matrix_over(c, n, matrix_replace_column(c, n, P, i, λr:num. matrix_identity(c, n, r, j)))",
									By(
										inside,
										over,
										matrix.MatrixIdentityColumn.At(ring, n, j),
										free_module.DeltaAtIn.Read(c).At(indices, j),
										matrix.ReplaceColumnMatrixOver.At(ring, n, P, i, basis)))
								d.Show(
									"its determinant lies in the carrier",
									By(
										inside,
										replaced,
										DeterminantInCarrier.Read(c).At(
											n,
											d.MatAs[A, DimN, DimN]("matrix_replace_column(c, n, P, i, λr:num. matrix_identity(c, n, r, j))"))))
							})
						b.Otherwise(
							"outside the square, the entry is zero",
							func(d *Argument, outside Fact) {
								d.Show(
									"zero lies in the ring",
									By(outside, comm_ring.ZeroIn.Read(c)))
							})
					})),
				Case(
					"an index past the square forces the zero branch",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.FixAs[Nat]("j")
						past := b.Assume()
						b.Show(
							"the defining guard fails",
							By(past, nat_order.NotLessThan))
					}))))
	}),
})}

// DeterminantReplaceColumnExpansion — the determinant of P with column j
// replaced by a vector v is linear in v: it sums the coordinates of v against
// the cofactors of P along column j. Multilinearity expands the replaced
// column over the unit vectors, and putting a unit vector into column j
// erases v, so each term is a coordinate of v times its cofactor.
var DeterminantReplaceColumnExpansion = determinantReplaceColumnExpansionThm{family.Add(registry.ProofEntry{
	Name: "DeterminantReplaceColumnExpansion",
	Key:  "prop_212212f461aed8a1",
	Build: family.Theorem(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀j:num. ∀v:(num → A).",
		Hypotheses: []string{"matrix_over(c, n, P)", "j < n", "∀r:num. v(r) ∈ c.carrier"},
		Conclusion: "determinant(c, n, «replacement») = " +
			"module_sum(c.add, c.zero, «indices», λk:num. v(k) * matrix_adjugate(c, n, P, j, k))",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{r:num | r < n}"},
			{Name: "replacement", Text: "matrix_replace_column(c, n, P, j, v)"},
			{Name: "unitColumn", Text: "λk:num. λr:num. matrix_identity(c, n, r, k)"},
		},
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		j *Expr[Nat],
		v *Arrow[Nat, A],
		given Fact,
	) {
		entries := a.Have(
			"the entries of the original matrix belong to the ring",
			"∀r k:num. P(r, k) ∈ c.carrier",
			By(given, matrix.MatrixOverEntries.Read(c).At(n, P)))
		over := a.Have(
			"the replacement is a matrix over the ring",
			"matrix_over(c,n,«replacement»)",
			Simp(Fwd(matrix.MatrixOverEntries.Read(c)), Fwd(matrix.ColumnReplaceDef)),
			By(comm_ring.ZeroIn.Read(c), given, entries, nat_order.NotLessThan))
		multilinear := a.Have(
			"the determinant is multilinear in its columns",
			"column_multilinear(c,n,determinant(c,n))",
			By(DeterminantColumnMultilinear.Read(c).At(n)))
		expansion := a.Have(
			"expand along the replaced column",
			"determinant(c, n, «replacement») = "+
				"module_sum(c.add, "+
				"    c.zero, "+
				"    «indices», "+
				"    λk:num. "+
				"        «replacement»(k, j) * "+
				"        determinant(c, n, matrix_replace_column(c, n, «replacement», j, «unitColumn»(k))))",
			By(
				over,
				multilinear,
				given,
				MultilinearColumnExpansion.Read(c).At(
					n,
					a.TermAs[Fun[Fun2[Nat, Nat, A], A]]("determinant(c,n)"),
					a.TermAs[Fun2[Nat, Nat, A]]("«replacement»"),
					j)))
		overwrite := a.Have(
			"putting in a unit vector erases the first replacement",
			"∀k:num. "+
				"    matrix_replace_column(c, n, «replacement», j, «unitColumn»(k)) = "+
				"    matrix_replace_column(c, n, P, j, «unitColumn»(k))",
			Funext(),
			Simp(Fwd(matrix.ColumnReplaceDef)),
			By(nat_order.NotLessThan))
		terms := a.Have(
			"each term is a replacement entry times its cofactor",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k ∈ «indices»"},
				Conclusion: "«replacement»(k,j) * " +
					"determinant(c,n,matrix_replace_column(c,n,«replacement»,j,«unitColumn»(k))) = " +
					"v(k) * matrix_adjugate(c,n,P,j,k)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				inSet := b.Assume()
				bounds := b.Have(
					"the row and column lie in the active square",
					"k < n ∧ j < n",
					BySets(given, inSet))
				entry := b.Have(
					"the replacement entry is the chosen vector coordinate",
					"«replacement»(k,j) = v(k)",
					Simp(Fwd(matrix.ColumnReplaceDef)),
					By(bounds))
				b.Show(
					"the adjugate entry is the determinant with this unit column",
					Simp(Fwd(AdjugateDef)),
					By(bounds, entry, overwrite.At(k)))
			}))
		a.Show(
			"substitute these cofactors into the column expansion",
			By(
				terms,
				expansion,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("c.add"),
					a.TermAs[A]("c.zero"),
					a.TermAs[Set[Nat]]("«indices»"),
					a.TermAs[Fun[Nat, A]](
						"λk:num. "+
							"    «replacement»(k, j) * "+
							"    determinant(c, n, matrix_replace_column(c, n, «replacement», j, «unitColumn»(k)))"),
					a.TermAs[Fun[Nat, A]]("λk:num. v(k) * matrix_adjugate(c, n, P, j, k)"))))
	}),
})}

// AdjugateIdentity — multiplying a matrix by its adjugate on either side
// gives its determinant times the identity. Column expansion gives the
// entries of adj(P)P. Transposing the cofactor formula gives P adj(P).
var AdjugateIdentity = adjugateIdentityThm{family.Add(registry.ProofEntry{
	Name: "AdjugateIdentity",
	Key:  "prop_3add676881481641",
	Build: family.Sections(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{"matrix_over(c, n, P)"},
		Conclusion: "matrix_product(c, n, P, matrix_adjugate(c, n, P)) = " +
			"(λi:num. λj:num. c.mul(determinant(c, n, P), matrix_identity(c, n, i, j))) ∧ " +
			"matrix_product(c, n, matrix_adjugate(c, n, P), P) = " +
			"(λi:num. λj:num. c.mul(determinant(c, n, P), matrix_identity(c, n, i, j)))",
		Abbrev: Abbrev{
			{Name: "e", Text: "λk:num. λr:num. matrix_identity(c, n, r, k)"},
			{Name: "B", Text: "matrix_replace_column(c, n, P, i, transpose(P, j))"},
			{Name: "C", Text: "matrix_replace_column(c, n, P, j, «e»(i))"},
			{Name: "T", Text: "matrix_replace_column(c, n, transpose(P), i, «e»(j))"},
			{Name: "rows", Text: "{r:num | r < n}"},
			{Name: "perms", Text: "symmetric_group(«rows»)"},
			{Name: "product", Text: "λM:(num → num → A). λp:permutation(num). " +
				"    module_sum(c.mul, c.one, «rows», λr:num. M(r, permutation_map(p, r)))"},
		},
	}, adjugateProducts),
})}

// adjugateTimesMatrixEntry expands the determinant after replacing column
// i by column j. On the diagonal this restores P. Off it the two columns agree.
func adjugateTimesMatrixEntry(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀i j:num.",
		Hypotheses: []string{"matrix_over(c, n, P)", "i < n", "j < n"},
		Conclusion: "matrix_product(c, n, matrix_adjugate(c, n, P), P, i, j) = " +
			"determinant(c, n, P) * matrix_identity(c, n, i, j)",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		i, j *Expr[Nat],
		given Fact,
	) {
		ring := a.TermAs[RingOps[A]]("c")
		rows := a.TermAs[Set[Nat]]("«rows»")
		B := a.MatAs[A, DimN, DimN]("«B»")
		columnJ := a.VecAs[A, DimN]("transpose(P, j)")
		column := a.Have(
			"column j of P belongs to the coordinate module",
			"transpose(P, j) ∈ free_module_record(c, «rows»).carrier",
			Simp(Fwd(matrix.CoordinateVectorMember), Fwd(matrix.TransposeDef)),
			By(given, matrix.MatrixOverEntries.Read(c).At(n, P)))
		overB := a.Have(
			"replacing column i by this column keeps B over the ring",
			"matrix_over(c, n, «B»)",
			By(given, column, matrix.ReplaceColumnMatrixOver.At(ring, n, P, i, columnJ)))
		entries := a.Have(
			"the entries of P belong to the ring",
			"∀r s:num. P(r, s) ∈ c.carrier",
			By(given, matrix.MatrixOverEntries.Read(c).At(n, P)))
		terms := a.Have(
			"the expansion terms are those of the matrix product",
			"∀k:num. "+
				"    transpose(P, j, k) * matrix_adjugate(c, n, P, i, k) = "+
				"    matrix_adjugate(c, n, P, i, k) * P(k, j)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				in := b.Have(
					"the cofactor belongs to the ring",
					"matrix_adjugate(c, n, P, i, k) ∈ c.carrier",
					By(
						given,
						AdjugateOver.Read(c).At(n, P),
						matrix.MatrixOverEntries.Read(c).At(n, b.MatAs[A, DimN, DimN]("matrix_adjugate(c, n, P)"))))
				b.Show(
					"commute the coefficient with the cofactor",
					ByArith(c, in, entries.At(k, j), matrix.TransposeDef.At(P, j, k)))
			}))
		product := a.Have(
			"expanding B along column i gives the entry of adj(P) times P",
			"determinant(c, n, «B») = matrix_product(c, n, matrix_adjugate(c, n, P), P, i, j)",
			Simp(Fwd(matrix.MatrixProductDef)),
			By(
				given,
				entries,
				matrix.TransposeDef,
				terms,
				DeterminantReplaceColumnExpansion.Read(c).At(n, P, i, columnJ),
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("c.add"),
					a.TermAs[A]("c.zero"),
					rows,
					a.TermAs[Fun[Nat, A]]("λk:num. transpose(P, j, k) * matrix_adjugate(c, n, P, i, k)"),
					a.TermAs[Fun[Nat, A]]("λk:num. matrix_adjugate(c, n, P, i, k) * P(k, j)"))))
		detIn := a.Have(
			"the determinant of P belongs to the ring",
			"determinant(c, n, P) ∈ c.carrier",
			By(given, DeterminantInCarrier.Read(c).At(n, P)))
		a.Cases(a.Term("i = j"))
		a.When(
			"a diagonal entry selects the original column",
			func(b *Argument, same Fact) {
				restored := b.Have(
					"replacing a column by itself restores P",
					"«B» = P",
					Funext(),
					Simp(Fwd(matrix.ColumnReplaceDef), Fwd(matrix.TransposeDef)),
					By(same, given, matrix.MatrixOverEntries.Read(c).At(n, P), nat_order.NotLessThan))
				b.Show(
					"the diagonal entry is the determinant",
					Simp(Fwd(matrix.MatrixIdentityDef)),
					ByArith(c, given, same, restored, product, detIn))
			})
		a.Otherwise(
			"an off-diagonal entry copies a different column",
			func(b *Argument, distinct Fact) {
				equal := b.Have(
					"columns i and j of B coincide",
					"transpose(«B», i) = transpose(«B», j)",
					Funext(),
					Simp(Fwd(matrix.TransposeDef), Fwd(matrix.ColumnReplaceDef)),
					By(given, distinct))
				zero := b.Have(
					"a determinant with duplicate columns vanishes",
					"determinant(c, n, «B») = c.zero",
					By(given, distinct, equal, overB, DeterminantEqualColumns.Read(c).At(n, B, i, j)))
				b.Show(
					"the off-diagonal entry is zero",
					Simp(Fwd(matrix.MatrixIdentityDef)),
					ByArith(c, given, distinct, zero, product, detIn))
			})
	})
}

// adjugateTransposeEntry compares the Leibniz products after replacing
// column j by e_i and after replacing row i by e_j. A permutation taking
// i to j chooses the same entries. Every other permutation picks a zero in each matrix.
func adjugateTransposeEntry(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{Binders: "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). ∀i j:num.",
		Hypotheses: []string{"matrix_over(c, n, P)", "i < n", "j < n"},
		Conclusion: "matrix_adjugate(c, n, transpose(P), i, j) = matrix_adjugate(c, n, P, j, i)",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		i, j *Expr[Nat],
		given Fact,
	) {
		ring := a.TermAs[RingOps[A]]("c")
		rows := a.TermAs[Set[Nat]]("«rows»")
		perms := a.TermAs[Set[Permutation[Nat]]]("«perms»")
		tr := a.MatAs[A, DimN, DimN]("transpose(P)")
		C := a.MatAs[A, DimN, DimN]("«C»")
		T := a.MatAs[A, DimN, DimN]("«T»")
		overTr := a.Have(
			"transposition preserves entries and padding",
			"matrix_over(c, n, transpose(P))",
			Simp(Fwd(matrix.MatrixOverEntries.Read(c)), Fwd(matrix.TransposeDef)),
			By(given, matrix.MatrixOverEntries.Read(c).At(n, P)))
		overC := a.Have(
			"replacing column j of P by basis column i gives a matrix over the ring",
			"matrix_over(c, n, «C»)",
			By(
				given,
				matrix.MatrixIdentityColumn.At(ring, n, i),
				free_module.DeltaAtIn.Read(c).At(rows, i),
				matrix.ReplaceColumnMatrixOver.At(ring, n, P, j, a.VecAs[A, DimN]("delta_at(c.zero, c.one, i)"))))
		overT := a.Have(
			"replacing column i of the transpose by basis column j also stays over the ring",
			"matrix_over(c, n, «T»)",
			By(
				given,
				overTr,
				matrix.MatrixIdentityColumn.At(ring, n, j),
				free_module.DeltaAtIn.Read(c).At(rows, j),
				matrix.ReplaceColumnMatrixOver.At(ring, n, tr, i, a.VecAs[A, DimN]("delta_at(c.zero, c.one, j)"))))
		entriesT := a.Have(
			"the entries of the row replacement lie in the ring",
			"∀r s:num. transpose(«T», r, s) ∈ c.carrier",
			Simp(Fwd(matrix.TransposeDef)),
			Derive(func(b *Argument) {
				read := b.Have(
					"the unfolding also opened the transpose of P inside "+
						"T, so read it there as P with its indices interchanged",
					"transpose(P) = (λr:num. λs:num. P(s, r))",
					Funext(),
					By(matrix.TransposeDef))
				b.Show(
					"read the entries of T in reverse order",
					By(overT, read, matrix.MatrixOverEntries.Read(c).At(n, T)))
			}))
		entriesC := a.Have(
			"the entries of the column replacement lie in the ring",
			"∀r s:num. «C»(r, s) ∈ c.carrier",
			By(overC, matrix.MatrixOverEntries.Read(c).At(n, C)))
		products := a.Have(
			"each permutation gives the same unsigned Leibniz product",
			"∀p:permutation(num). p ∈ «perms» ⇒ «product»(«C», p) = «product»(transpose(«T»), p)",
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[Nat]]("p")
				supported := b.Assume()
				into := b.Have(
					"p takes each active row to an active column",
					"∀r:num. r < n ⇒ permutation_map(p, r) < n",
					By(supported, At(symmetric_group.SymmetricGroupMapsInto.Inst[Nat](), rows, p)))
				cFactors := b.TermAs[Fun[Nat, A]]("λr:num. «C»(r, permutation_map(p, r))")
				tFactors := b.TermAs[Fun[Nat, A]]("λr:num. transpose(«T», r, permutation_map(p, r))")
				b.Cases(b.Term("permutation_map(p, i) = j"))
				b.When(
					"p selects column j in row i",
					func(d *Argument, hit Fact) {
						agree := d.Have(
							"p chooses the same entry in both matrices at every row",
							"∀r:num. r < n ⇒ «C»(r, permutation_map(p, r)) = transpose(«T», r, permutation_map(p, r))",
							Derive(func(f *Argument) {
								r := f.FixAs[Nat]("r")
								below := f.Assume()
								unique := f.Have(
									"i is the unique row mapped to j",
									"permutation_map(p, r) = j ⇔ r = i",
									By(Normalized, hit, symmetric_group.MapInverse.At(p, r), symmetric_group.MapInverse.At(p, i)))
								f.Show(
									"both entries are one at i and the original entry elsewhere",
									Simp(Fwd(matrix.ColumnReplaceDef), Fwd(matrix.TransposeDef), Fwd(matrix.MatrixIdentityDef)),
									By(Normalized, given, below, into.At(r), unique, hit))
							}))
						d.Show(
							"multiply the equal factors",
							By(
								agree,
								finite_sum.ModuleSumCongruence.At(
									d.TermAs[Op[A]]("c.mul"), d.TermAs[A]("c.one"), rows, cFactors, tFactors)))
					})
				b.Otherwise(
					"p selects a different column in row i",
					func(d *Argument, miss Fact) {
						inverse := d.TermAs[Permutation[Nat]]("permutation_inverse(p)")
						row := d.TermAs[Nat]("permutation_map(permutation_inverse(p), j)")
						invIn := d.Have(
							"the inverse permutation also preserves the coordinate set",
							"permutation_inverse(p) ∈ «perms»",
							By(supported, group.SubgroupInv, symmetric_group.SymmetricGroupSubgroup.At(rows)))
						below := d.Have(
							"the preimage of j is an active row",
							"permutation_map(permutation_inverse(p), j) < n",
							By(invIn, given, symmetric_group.SymmetricGroupMapsInto.At(rows, inverse, j)))
						image := d.Have(
							"p maps this row to j",
							"permutation_map(p, permutation_map(permutation_inverse(p), j)) = j",
							By(symmetric_group.MapInverseRight.At(p, j)))
						zeroColumn := d.Have(
							"column j supplies a zero at the preimage of j",
							"«C»(permutation_map(permutation_inverse(p), j), "+
								"    permutation_map(p, permutation_map(permutation_inverse(p), j))) = "+
								"c.zero",
							Simp(Fwd(matrix.ColumnReplaceDef), Fwd(matrix.MatrixIdentityDef)),
							By(given, below, image, miss))
						zeroRow := d.Have(
							"row i supplies a zero in the column p chose",
							"transpose(«T», i, permutation_map(p, i)) = c.zero",
							Simp(Fwd(matrix.TransposeDef), Fwd(matrix.ColumnReplaceDef), Fwd(matrix.MatrixIdentityDef)),
							By(miss))
						monoid := comm_ring.MulMonoidOn.Read(c)
						finite := num_segment.FiniteBelowStrict.At(n)
						absorbs := comm_ring.MulLeftZeroOn.Read(c)
						zero := d.TermAs[A]("c.zero")
						cZero := d.Have(
							"the Leibniz product of the column replacement vanishes",
							"«product»(«C», p) = c.zero",
							By(
								zeroColumn,
								below,
								entriesC,
								finite,
								absorbs,
								finite_sum.ModuleSumAbsorbing.Read(monoid).At(rows, row, zero, cFactors)))
						tZero := d.Have(
							"the Leibniz product of the row replacement vanishes",
							"«product»(transpose(«T»), p) = c.zero",
							By(
								zeroRow,
								given,
								entriesT,
								finite,
								absorbs,
								finite_sum.ModuleSumAbsorbing.Read(monoid).At(rows, i, zero, tFactors)))
						d.Show(
							"both products are zero",
							By(cZero, tZero))
					})
			}))
		dets := a.Have(
			"the signed sums of the equal products agree",
			"determinant(c, n, «C») = determinant(c, n, transpose(«T»))",
			Simp(Fwd(DeterminantDef)),
			By(
				products,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("c.add"),
					a.TermAs[A]("c.zero"),
					perms,
					a.TermAs[Fun[Permutation[Nat], A]]("λp:permutation(num). «sign»(p) * «product»(«C», p)"),
					a.TermAs[Fun[Permutation[Nat], A]](
						"λp:permutation(num). «sign»(p) * «product»(transpose(«T»), p)"))))
		a.Show(
			"transpose T back to read the two cofactors",
			Simp(Fwd(AdjugateDef)),
			By(given, overT, dets, DeterminantTranspose.Read(c).At(n, T)))
	})
}

func adjugateProducts(ctx *Script, headline string) *GoalStackNode {
	rightEntry := adjugateTimesMatrixEntry(ctx)
	transposeEntry := adjugateTransposeEntry(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		over Fact,
	) {
		ring := a.TermAs[RingOps[A]]("c")
		adj := a.MatAs[A, DimN, DimN]("matrix_adjugate(c, n, P)")
		tr := a.MatAs[A, DimN, DimN]("transpose(P)")
		rows := a.TermAs[Set[Nat]]("«rows»")
		overAdj := a.Have(
			"the adjugate is a matrix over the ring",
			"matrix_over(c, n, matrix_adjugate(c, n, P))",
			By(over, AdjugateOver.Read(c).At(n, P)))
		overTr := a.Have(
			"the transpose is a matrix over the ring",
			"matrix_over(c, n, transpose(P))",
			Simp(Fwd(matrix.MatrixOverEntries.Read(c)), Fwd(matrix.TransposeDef)),
			By(over, matrix.MatrixOverEntries.Read(c).At(n, P)))
		rightPadding := a.Have(
			"adj(P) times P vanishes outside the square",
			"∀i j:num. ¬(i < n ∧ j < n) ⇒ matrix_product(c, n, matrix_adjugate(c, n, P), P, i, j) = c.zero",
			By(
				over,
				overAdj,
				matrix.MatrixProductOver.Read(c).At(n, adj, P),
				matrix.MatrixOverEntries.Read(c).At(
					n, a.MatAs[A, DimN, DimN]("matrix_product(c, n, matrix_adjugate(c, n, P), P)")),
				nat_order.NotLessThan))
		leftPadding := a.Have(
			"P times adj(P) vanishes outside the square",
			"∀i j:num. ¬(i < n ∧ j < n) ⇒ matrix_product(c, n, P, matrix_adjugate(c, n, P), i, j) = c.zero",
			By(
				over,
				overAdj,
				matrix.MatrixProductOver.Read(c).At(n, P, adj),
				matrix.MatrixOverEntries.Read(c).At(
					n, a.MatAs[A, DimN, DimN]("matrix_product(c, n, P, matrix_adjugate(c, n, P))")),
				nat_order.NotLessThan))
		padding := a.Have(
			"the scaled identity has the same zero padding",
			"∀i j:num. ¬(i < n ∧ j < n) ⇒ c.mul(determinant(c, n, P), matrix_identity(c, n, i, j)) = c.zero",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				outside := b.Assume()
				b.Show(
					"the determinant multiplies a zero entry",
					Simp(Fwd(matrix.MatrixIdentityDef)),
					By(over, outside, DeterminantInCarrier.Read(c).At(n, P), comm_ring.MulRightZeroOn.Read(c)))
			}))
		a.Show(
			"compare both products entry by entry",
			SplitConj(
				Case(
					"P times its adjugate",
					Derive(func(b *Argument) {
						b.Do(Funext())
						i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
						b.Cases(b.Term("i < n ∧ j < n"))
						b.When(
							"transpose the column expansion inside the square",
							func(d *Argument, inside Fact) {
								value := d.Have(
									"the column expansion for the transpose gives the reversed entry",
									"matrix_product(c, n, matrix_adjugate(c, n, transpose(P)), transpose(P), j, i) = "+
										"c.mul(determinant(c, n, transpose(P)), matrix_identity(c, n, j, i))",
									By(c, overTr, inside, At(ctx.AtTypeVars(rightEntry, TypeBinder.BindA[A]()), ring, n, tr, j, i)))
								terms := d.Have(
									"the summands of the transposed product agree with those of P times adj(P)",
									Statement{
										Binders:    "∀k:num.",
										Hypotheses: []string{"k < n"},
										Conclusion: "c.mul(P(i, k), matrix_adjugate(c, n, P, k, j)) = " +
											"c.mul(matrix_adjugate(c, n, transpose(P), j, k), transpose(P, k, i))",
									},
									Derive(func(f *Argument) {
										k := f.FixAs[Nat]("k")
										below := f.Assume()
										cofactor := f.Have(
											"the transposed cofactor is the original cofactor with indices reversed",
											"matrix_adjugate(c, n, transpose(P), j, k) = matrix_adjugate(c, n, P, k, j)",
											By(
												c,
												over,
												inside,
												below,
												At(ctx.AtTypeVars(transposeEntry, TypeBinder.BindA[A]()), ring, n, P, j, k)))
										f.Show(
											"commute the two factors in the ring",
											ByArith(
												c,
												cofactor,
												over,
												overAdj,
												matrix.TransposeDef.At(P, k, i),
												matrix.MatrixOverEntries.Read(c).At(n, P),
												matrix.MatrixOverEntries.Read(c).At(n, adj)))
									}))
								product := d.Have(
									"sum the matching product entries",
									"matrix_product(c, n, P, matrix_adjugate(c, n, P), i, j) = "+
										"matrix_product(c, n, matrix_adjugate(c, n, transpose(P)), transpose(P), j, i)",
									Simp(Fwd(matrix.MatrixProductDef)),
									By(
										terms,
										finite_sum.ModuleSumCongruence.At(
											d.TermAs[Op[A]]("c.add"),
											d.TermAs[A]("c.zero"),
											rows,
											d.TermAs[Fun[Nat, A]]("λk:num. c.mul(P(i, k), matrix_adjugate(c, n, P, k, j))"),
											d.TermAs[Fun[Nat, A]](
												"λk:num. c.mul(matrix_adjugate(c, n, transpose(P), j, k), transpose(P, k, i))"))))
								d.Show(
									"the determinant and identity are invariant under transposition",
									By(
										over,
										inside,
										value,
										product,
										DeterminantTranspose.Read(c).At(n, P),
										matrix.MatrixIdentityDef.At(ring, n, i, j),
										matrix.MatrixIdentityDef.At(ring, n, j, i)))
							})
						b.Otherwise(
							"outside the square both entries vanish",
							func(d *Argument, outside Fact) {
								d.Show(
									"use the common zero padding",
									By(leftPadding.At(i, j), padding.At(i, j), outside))
							})
					})),
				Case(
					"the adjugate times P",
					Derive(func(b *Argument) {
						b.Do(Funext())
						i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
						b.Cases(b.Term("i < n ∧ j < n"))
						b.When(
							"inside the square use column expansion",
							func(d *Argument, inside Fact) {
								d.Show(
									"the replacement determinant gives this entry",
									By(c, over, inside, At(ctx.AtTypeVars(rightEntry, TypeBinder.BindA[A]()), ring, n, P, i, j)))
							})
						b.Otherwise(
							"outside the square both entries vanish",
							func(d *Argument, outside Fact) {
								d.Show(
									"use the common zero padding",
									By(rightPadding.At(i, j), padding.At(i, j), outside))
							})
					}))))
	})
}

// MatrixInverse — the cofactor formula is a two-sided inverse when det ≠ 0.
var MatrixInverse = matrixInverseThm{family.Add(registry.ProofEntry{
	Name: "MatrixInverse",
	Key:  "prop_137e299fce13504c",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(field_ring(L), n, P)",
			"determinant(field_ring(L), n, P) ≠ L.zero",
		},
		Conclusion: "matrix_over(field_ring(L), n, matrix_inverse(L, n, P)) ∧ " +
			"matrix_product(field_ring(L), n, P, matrix_inverse(L, n, P)) = " +
			"matrix_identity(field_ring(L), n) ∧ " +
			"matrix_product(field_ring(L), n, matrix_inverse(L, n, P), P) = matrix_identity(field_ring(L), n)",
	}, matrixInverse),
})}

// matrixInverse checks the cofactor formula against the adjugate identity:
// it is d⁻¹ adj(P) for d the determinant, d⁻¹ comes out of either product
// with P, and what is left is d⁻¹ (d I) = I.
func matrixInverse(ctx *Script, headline string) *GoalStackNode {
	scaling := matrixProductScaling(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		L field.FieldFact[on.L],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"P is a matrix over the field ring",
			"the determinant of P is nonzero")
		ring := field.RingOn.Read(L)
		adj := a.MatAs[A, DimN, DimN]("matrix_adjugate(field_ring(L), n, P)")
		identity := a.MatAs[A, DimN, DimN]("matrix_identity(field_ring(L), n)")
		reciprocal := a.TermAs[A]("L.inv(determinant(field_ring(L), n, P))")
		dIn := a.Have(
			"the determinant lies in the field",
			"determinant(field_ring(L), n, P) ∈ L.carrier",
			By(parts[0], DeterminantInCarrier.Read(ring).At(n, P)))
		invIn := a.Have(
			"so does its reciprocal",
			"L.inv(determinant(field_ring(L), n, P)) ∈ L.carrier",
			By(dIn, field.InvIn.Read(L)))
		adjOver := a.Have(
			"the adjugate is a matrix over the field ring",
			"matrix_over(field_ring(L), n, matrix_adjugate(field_ring(L), n, P))",
			By(parts[0], AdjugateOver.Read(ring).At(n, P)))
		scaled := a.Have(
			"the cofactor formula is the adjugate scaled by the reciprocal of the determinant",
			"matrix_inverse(L, n, P) = "+
				"(λi:num. λj:num. "+
				"    L.inv(determinant(field_ring(L), n, P)) * matrix_adjugate(field_ring(L), n, P, i, j))",
			Funext(),
			Simp(Fwd(MatrixInverseDef)),
			By(
				invIn,
				adjOver,
				matrix.MatrixOverEntries.Read(ring).At(n, adj),
				comm_ring.MulRightZeroOn.Read(ring),
				nat_order.NotLessThan))
		entries := a.Have(
			"entry by entry, P adj(P) and adj(P) P are d times the identity",
			"∀i j:num. "+
				"    matrix_product(field_ring(L), n, P, matrix_adjugate(field_ring(L), n, P), i, j) = "+
				"    field_ring(L).mul(determinant(field_ring(L), n, P), "+
				"        matrix_identity(field_ring(L), n, i, j)) ∧ "+
				"    matrix_product(field_ring(L), n, matrix_adjugate(field_ring(L), n, P), P, i, j) = "+
				"    field_ring(L).mul(determinant(field_ring(L), n, P), matrix_identity(field_ring(L), n, i, j))",
			By(parts[0], AdjugateIdentity.Read(ring).At(n, P)))
		cancel := a.Have(
			"the reciprocal of d cancels d at each entry of the identity",
			"∀i j:num. "+
				"    L.inv(determinant(field_ring(L), n, P)) * "+
				"    field_ring(L).mul(determinant(field_ring(L), n, P), "+
				"        matrix_identity(field_ring(L), n, i, j)) = "+
				"    matrix_identity(field_ring(L), n, i, j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				entry := b.Have(
					"the entry of the identity lies in the field",
					"matrix_identity(field_ring(L), n, i, j) ∈ L.carrier",
					By(matrix.MatrixIdentityOver.Read(ring).At(n), matrix.MatrixOverEntries.Read(ring).At(n, identity)))
				b.Show(
					"d is a nonzero element of the field",
					ByArith(L, parts[1], dIn, entry))
			}))
		// at each entry, d⁻¹ comes out of the product, the adjugate identity
		// leaves d times the identity, and d⁻¹ cancels d
		inverts := func(b *Argument) {
			b.Do(Funext())
			i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
			b.Show(
				"the entry is d⁻¹ (d I) = I",
				By(
					parts[0],
					adjOver,
					invIn,
					entries.At(i, j),
					cancel.At(i, j),
					At(Read(scaling, ring), n, P, adj, reciprocal, i, j)))
		}
		a.Do(scaled.Rw())
		a.Show(
			"d⁻¹ adj(P) is a matrix over the field ring and inverts P on both sides",
			SplitConjAll(
				Case(
					"its entries lie in the field and vanish outside the square",
					Simp(Fwd(matrix.MatrixOverEntries.Read(ring))),
					By(
						invIn,
						adjOver,
						matrix.MatrixOverEntries.Read(ring).At(n, adj),
						comm_ring.MulIn.Read(ring),
						comm_ring.MulRightZeroOn.Read(ring))),
				Case(
					"P times it is the identity",
					Derive(inverts)),
				Case(
					"it times P is the identity",
					Derive(inverts))))
	})
}

// matrixProductScaling takes a scalar out of a matrix product: scaling Q by
// x scales each entry of P Q and of Q P by x, x coming out of the entry's
// finite sum.
func matrixProductScaling(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A). ∀x:A. ∀i j:num.",
		Hypotheses: []string{"matrix_over(c, n, P)", "matrix_over(c, n, Q)", "x ∈ c.carrier"},
		Conclusion: "matrix_product(c, n, P, λr:num. λs:num. x * Q(r, s), i, j) = " +
			"x * matrix_product(c, n, P, Q, i, j) ∧ " +
			"matrix_product(c, n, λr:num. λs:num. x * Q(r, s), P, i, j) = x * matrix_product(c, n, Q, P, i, j)",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P, Q *Mat[A, DimN, DimN],
		x *Expr[A],
		i, j *Expr[Nat],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"P is a matrix over c",
			"so is Q",
			"x lies in c")
		xIn := a.MemberOf[on.C](x, parts[2])
		rows := a.TermAs[Set[Nat]]("{k:num | k < n}")
		pull := ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(c))
		entries := a.Have(
			"the entries of P and Q lie in c",
			"∀r s:num. P(r, s) ∈ c.carrier ∧ Q(r, s) ∈ c.carrier",
			By(given, matrix.MatrixOverEntries.Read(c).At(n, P), matrix.MatrixOverEntries.Read(c).At(n, Q)))
		terms := a.Have(
			"so do the terms of the two products",
			"∀k:num. P(i, k) * Q(k, j) ∈ c.carrier ∧ Q(i, k) * P(k, j) ∈ c.carrier",
			By(entries, comm_ring.MulIn.Read(c)))
		regroup := a.Have(
			"x moves to the front of each term",
			"∀k:num. "+
				"    P(i, k) * (x * Q(k, j)) = x * (P(i, k) * Q(k, j)) ∧ "+
				"    x * Q(i, k) * P(k, j) = x * (Q(i, k) * P(k, j))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"the product associates and commutes",
					ByArith(c, parts[2], entries.At(i, k), entries.At(k, j)))
			}))
		a.Do(Simp(Fwd(matrix.MatrixProductDef)))
		a.Show(
			"x comes out of each finite sum",
			SplitConj(
				Case(
					"scaling the right factor",
					By(
						regroup,
						terms,
						num_segment.FiniteBelowStrict.At(n),
						pull.At(rows, xIn, a.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)")))),
				Case(
					"scaling the left factor",
					By(
						regroup,
						terms,
						num_segment.FiniteBelowStrict.At(n),
						pull.At(rows, xIn, a.TermAs[Fun[Nat, A]]("λk:num. Q(i, k) * P(k, j)"))))))
	})
}

// SimilarTraceDeterminant — over a field, square matrices P and D intertwined
// by a nonsingular V, P·V = V·D, have one trace and one determinant: D is
// V⁻¹·(P·V), the trace does not see the order of the two factors V⁻¹ and
// P·V, and a change of basis keeps the determinant.
var SimilarTraceDeterminant = similarTraceDeterminantThm{family.Add(registry.ProofEntry{
	Name: "SimilarTraceDeterminant",
	Key:  "prop_eefe770e7006829",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀n:num. ∀P V D:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(field_ring(F), n, P)",
			"matrix_over(field_ring(F), n, V)",
			"matrix_over(field_ring(F), n, D)",
			"determinant(field_ring(F), n, V) ≠ F.zero",
			"matrix_product(field_ring(F), n, P, V) = matrix_product(field_ring(F), n, V, D)",
		},
		Conclusion: "matrix_trace(field_ring(F), n, P) = matrix_trace(field_ring(F), n, D) ∧ " +
			"determinant(field_ring(F), n, P) = determinant(field_ring(F), n, D)",
	},
		func(a *Argument, F field.FieldFact[on.F], n *Expr[Nat], P, V, D *Arrow2[Nat, Nat, A], h Fact) {
			ring := a.TermAs[RingOps[A]]("field_ring(F)")
			inverseOfV := a.TermAs[Fun2[Nat, Nat, A]]("matrix_inverse(F, n, V)")
			productPV := a.TermAs[Fun2[Nat, Nat, A]]("matrix_product(field_ring(F), n, P, V)")
			fieldRing := field.RingOn.Read(F)
			inverse := a.Have(
				"V has a two-sided inverse",
				"matrix_over(field_ring(F), n, matrix_inverse(F, n, V)) ∧ "+
					"matrix_product(field_ring(F), n, V, matrix_inverse(F, n, V)) = "+
					"matrix_identity(field_ring(F), n) ∧ "+
					"matrix_product(field_ring(F), n, matrix_inverse(F, n, V), V) = matrix_identity(field_ring(F), n)",
				By(h, MatrixInverse.Read(F).At(n, V)),
			)
			conjugated := a.Have(
				"conjugating P by V gives D",
				"matrix_product(field_ring(F), "+
					"    n, "+
					"    matrix_inverse(F, n, V), "+
					"    matrix_product(field_ring(F), n, P, V)) = "+
					"D",
				By(
					h,
					inverse,
					fieldRing,
					matrix.MatrixProductAssociative.At(ring, n, inverseOfV, V, D),
					matrix.MatrixProductLeftIdentity.At(ring, n, D)),
			)
			restored := a.Have(
				"multiplying P V by the inverse on the right gives back P",
				"matrix_product(field_ring(F), "+
					"    n, "+
					"    matrix_product(field_ring(F), n, P, V), "+
					"    matrix_inverse(F, n, V)) = "+
					"P",
				By(
					h,
					inverse,
					fieldRing,
					matrix.MatrixProductAssociative.At(ring, n, P, V, inverseOfV),
					matrix.MatrixProductRightIdentity.At(ring, n, P)),
			)
			cyclic := a.Have(
				"the trace does not see the order of the two factors",
				"matrix_trace(field_ring(F), "+
					"    n, "+
					"    matrix_product(field_ring(F), "+
					"        n, "+
					"        matrix_inverse(F, n, V), "+
					"        matrix_product(field_ring(F), n, P, V))) = "+
					"matrix_trace(field_ring(F), "+
					"    n, "+
					"    matrix_product(field_ring(F), "+
					"        n, "+
					"        matrix_product(field_ring(F), n, P, V), "+
					"        matrix_inverse(F, n, V)))",
				By(
					fieldRing,
					h,
					inverse,
					matrix.MatrixProductOver.At(ring, n, P, V),
					matrix.MatrixTraceProductCommute.At(ring, n, inverseOfV, productPV)),
			)
			trace := a.Have(
				"P and D have one trace",
				"matrix_trace(field_ring(F), n, P) = matrix_trace(field_ring(F), n, D)",
				conjugated.RwRev(),
				cyclic.Rw(),
				By(Normalized, restored),
			)
			a.Show(
				"a change of basis keeps the determinant",
				By(
					Normalized,
					trace,
					conjugated,
					fieldRing,
					h,
					inverse,
					DeterminantChangeBasis.At(ring, n, P, inverseOfV, V)),
			)
		}),
})}
