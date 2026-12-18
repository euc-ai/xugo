package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// MaximalAdmissibleExtension — inside a finite set U, an admissible set B
// extends to an admissible set between B and U of largest size among all such
// sets: their sizes are bounded by the size of U, so a largest one exists.
var MaximalAdmissibleExtension = maximalAdmissibleExtensionThm{family.Add(registry.ProofEntry{
	Name: "MaximalAdmissibleExtension",
	Key:  "prop_181b25075c7667b2",
	Build: family.Theorem(Statement{
		Binders: "∀U B:set(A). ∀P:(set(A) → bool).",
		Hypotheses: []string{
			"finite(U)",
			"B ⊆ U",
			"P(B)",
		},
		Conclusion: "∃M:set(A). " +
			"    B ⊆ M ∧ M ⊆ U ∧ P(M) ∧ (∀S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ⇒ card(S) ≤ card(M))",
	},
		func(a *Argument, U, B *Expr[Set[A]], P *Arrow[Set[A], Bool], finite, inside, admissible Fact) {
			possible := a.Have(
				"the starting set has an admissible size",
				"∃n:num. ∃S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ∧ card(S) = n",
				Witness(a.TermAs[Nat]("card(B)")),
				Witness(B),
				By(inside, admissible, At(set_order.SubsetRefl.Inst[A](), B)))
			bounded := a.Have(
				"the size of U bounds every admissible size",
				"∃L:num. ∀n:num. (∃S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ∧ card(S) = n) ⇒ n ≤ L",
				Witness(a.TermAs[Nat]("card(U)")),
				Derive(func(b *Argument) {
					b.Fix("n")
					occurs := b.Assume()
					S, subset := b.Unpack(occurs, "S")
					b.Show(
						"a subset of the finite set U is no larger than U",
						By(Normalized, finite, subset, At(cardinality.CardSubset.Inst[A](), S, U)))
				}))
			_, maximum := a.Obtain(
				"choose the largest admissible size",
				"∃m:num. "+
					"    (∃S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ∧ card(S) = m) ∧ "+
					"    (∀n:num. (∃S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ∧ card(S) = n) ⇒ n ≤ m)",
				By(
					possible,
					bounded,
					At(nat_order.MaximumExists,
						a.TermAs[Set[Nat]]("λn:num. ∃S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ∧ card(S) = n"))))
			largest := a.Conjuncts(
				maximum,
				"an admissible set has the largest size",
				"the largest size bounds every admissible size")
			M, chosen := a.Unpack(largest[0], "M")
			maximal := a.Have(
				"the chosen set is at least as large as every admissible set",
				"∀S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ⇒ card(S) ≤ card(M)",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[A]]("S")
					admissibleS := b.Assume()
					size := b.Have(
						"the size of S is admissible",
						"∃T:set(A). B ⊆ T ∧ T ⊆ U ∧ P(T) ∧ card(T) = card(S)",
						Witness(S),
						By(admissibleS))
					b.Show(
						"the largest size bounds it",
						By(chosen, size, At(largest[1], b.TermAs[Nat]("card(S)"))))
				}))
			a.Take(M)
			a.Show(
				"the chosen set is the extension",
				By(chosen, maximal))
		}),
})}

// MaximalAdmissibleInsert — a largest admissible set M between B and a finite
// set U contains every point x of U whose insertion keeps M admissible: were x
// outside M, inserting it would give an admissible set between B and U one
// element larger than M.
var MaximalAdmissibleInsert = maximalAdmissibleInsertThm{family.Add(registry.ProofEntry{
	Name: "MaximalAdmissibleInsert",
	Key:  "prop_12d99f488ce04f5",
	Build: family.Theorem(Statement{
		Binders: "∀U B M:set(A). ∀P:(set(A) → bool). ∀x:A.",
		Hypotheses: []string{
			"finite(U)",
			"B ⊆ M",
			"M ⊆ U",
			"∀S:set(A). B ⊆ S ∧ S ⊆ U ∧ P(S) ⇒ card(S) ≤ card(M)",
			"x ∈ U",
			"P(insert(x, M))",
		},
		Conclusion: "x ∈ M",
	},
		func(
			a *Argument,
			U, B, M *Expr[Set[A]],
			P *Arrow[Set[A], Bool],
			x *Expr[A],
			finite, fromB, inU, largest, xInU, enlarged Fact,
		) {
			outside := a.SupposeNot()
			finiteM := a.Have(
				"M is finite as a subset of U",
				"finite(M)",
				By(finite, inU, At(finite_set.FiniteSubset.Inst[A](), M, U)))
			grows := a.Have(
				"inserting the point outside M adds one element",
				"card(insert(x, M)) = suc(card(M))",
				By(finiteM, outside, At(cardinality.InsertCountsOneMore.Inst[A](), M, x)))
			between := a.Have(
				"the enlarged set lies between B and U",
				"B ⊆ insert(x, M) ∧ insert(x, M) ⊆ U",
				BySets(fromB, inU, xInU))
			a.Show(
				"the enlarged admissible set would be larger than the largest one",
				ByArith(At(largest, a.TermAs[Set[A]]("insert(x, M)")), between, enlarged, grows))
		}),
})}

// MaximalNoncrossingExtension — a noncrossing set B of chords of the N-gon
// extends to a noncrossing set M of chords to which no chord can be added: a
// noncrossing extension of largest size exists inside the finite grid of
// chords, and a missing chord that crossed no chord of it could be inserted
// keeping it noncrossing, so it would belong to it already.
var MaximalNoncrossingExtension = maximalNoncrossingExtensionThm{family.Add(registry.ProofEntry{
	Name: "MaximalNoncrossingExtension",
	Key:  "prop_8ca0df2b0aeca4ec",
	Build: family.Sections(Statement{
		Binders: "∀N:num. ∀B:set(prod(num, num)).",
		Hypotheses: []string{
			"B ⊆ set_cross({i:num | i < N}, {i:num | i < N})",
			"∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ B ∧ (j, l) ∈ B)",
		},
		Conclusion: "∃M:set(prod(num, num)). " +
			"    B ⊆ M ∧ " +
			"    (∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ M ∧ (j, l) ∈ M)) ∧ " +
			"    (∀a b:num. " +
			"        a < b ∧ b < N ∧ (a, b) ∉ M ⇒ " +
			"        ∃x y:num. x < y ∧ y < N ∧ (x, y) ∈ M ∧ (x < a ∧ a < y ∧ y < b ∨ (a < x ∧ x < b ∧ b < y)))",
	}, maximalNoncrossingExtensionSections),
})}

func maximalNoncrossingExtensionSections(ctx *Script, headline string) *GoalStackNode {
	// A chord that crosses no chord of a noncrossing set may be added to it.
	insertChord := ctx.Lemma(Statement{
		Binders: "∀N:num. ∀T:set(prod(num, num)). ∀a b i j k l:num.",
		Hypotheses: []string{
			"∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ T ∧ (j, l) ∈ T)",
			"∀x y:num. x < y ∧ y < N ∧ (x, y) ∈ T ⇒ ¬(x < a ∧ a < y ∧ y < b ∨ (a < x ∧ x < b ∧ b < y))",
			"i < j",
			"j < k",
			"k < l",
			"l < N",
		},
		Conclusion: "¬((i, k) ∈ insert((a, b), T) ∧ (j, l) ∈ insert((a, b), T))",
	},
		func(
			arg *Argument,
			N *Expr[Nat],
			T *Expr[Set[Prod[Nat, Nat]]],
			a, b, i, j, k, l *Expr[Nat],
			noncrossing, uncrossed, ij, jk, kl, lN Fact,
		) {
			crossing := arg.SupposeNot()
			both := arg.Have(
				"both chords lie in the enlarged set",
				"(i, k) ∈ insert((a, b), T) ∧ (j, l) ∈ insert((a, b), T)",
				By(crossing))
			first := arg.Have(
				"the chord (i, k) is the new chord or an old one",
				"i = a ∧ k = b ∨ (i, k) ∈ T",
				By(
					both,
					At(
						set_basic.InInsert.Inst[Prod[Nat, Nat]](),
						T,
						arg.TermAs[Prod[Nat, Nat]]("(a, b)"),
						arg.TermAs[Prod[Nat, Nat]]("(i, k)")),
					At(pairs.PairEq.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), i, k, a, b)))
			second := arg.Have(
				"the chord (j, l) is the new chord or an old one",
				"j = a ∧ l = b ∨ (j, l) ∈ T",
				By(
					both,
					At(
						set_basic.InInsert.Inst[Prod[Nat, Nat]](),
						T,
						arg.TermAs[Prod[Nat, Nat]]("(a, b)"),
						arg.TermAs[Prod[Nat, Nat]]("(j, l)")),
					At(pairs.PairEq.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), j, l, a, b)))
			arg.Show(
				"two old chords do not cross, and the new chord crosses no old one",
				ByArith(
					At(noncrossing, i, j, k, l),
					At(uncrossed, i, k),
					At(uncrossed, j, l),
					ij,
					jk,
					kl,
					lN,
					first,
					second))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		N *Expr[Nat],
		B *Expr[Set[Prod[Nat, Nat]]],
		inGrid, noncrossing Fact,
	) {
		finiteGrid := a.Have(
			"the grid of chords is finite",
			"finite(set_cross({i:num | i < N}, {i:num | i < N}))",
			By(
				At(num_segment.FiniteBelowStrict, N),
				At(
					finite_set.FiniteProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
					a.TermAs[Set[Nat]]("{i:num | i < N}"),
					a.TermAs[Set[Nat]]("{i:num | i < N}"))))
		M, extension := a.Obtain(
			"extend B to a noncrossing set of chords of largest size",
			"∃M:set(prod(num, num)). "+
				"    B ⊆ M ∧ "+
				"    M ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ "+
				"    (∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ M ∧ (j, l) ∈ M)) ∧ "+
				"    (∀S:set(prod(num, num)). "+
				"        B ⊆ S ∧ "+
				"        S ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ "+
				"        (∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ S ∧ (j, l) ∈ S)) ⇒ "+
				"        card(S) ≤ card(M))",
			By(
				finiteGrid,
				inGrid,
				noncrossing,
				At(
					ctx.AtTypeVars(ctx.Dep(MaximalAdmissibleExtension), TypeBinder.BindA[Prod[Nat, Nat]]()),
					a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})"),
					B,
					a.TermAs[Set[Set[Prod[Nat, Nat]]]](
						"λS:set(prod(num, num)). ∀i j k l:num. "+
							"    i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ S ∧ (j, l) ∈ S)"))))
		parts := a.Conjuncts(
			extension,
			"B lies in M",
			"M lies in the grid",
			"M is noncrossing",
			"M is at least as large as every noncrossing extension of B in the grid")
		a.Take(M)
		a.Show(
			"no chord can be added to M",
			SplitConj(
				Case(
					"M contains B and is noncrossing",
					By(extension)),
				Case(
					"every chord missing from M crosses a chord of M",
					Derive(func(b *Argument) {
						start := b.FixAs[Nat]("a")
						end := b.FixAs[Nat]("b")
						chord := b.Conjuncts(
							b.Assume(),
							"the chord is increasing",
							"the chord lies below N",
							"the chord is missing from M")
						b.Show(
							"a missing chord that crossed no chord of M could be added",
							Derive(func(c *Argument) {
								noCrossing := c.SupposeNot()
								uncrossed := c.Have(
									"no chord of M crosses (a, b)",
									"∀x y:num. x < y ∧ y < N ∧ (x, y) ∈ M ⇒ ¬(x < a ∧ a < y ∧ y < b ∨ (a < x ∧ x < b ∧ b < y))",
									By(noCrossing))
								startBelow := c.Have(
									"the start of the chord lies below N",
									"a < N",
									ByArith(chord[0], chord[1]))
								endpoints := c.Have(
									"both ends are vertices of the N-gon",
									"a ∈ {i:num | i < N} ∧ b ∈ {i:num | i < N}",
									BySets(startBelow, chord[1]))
								inGridAB := c.Have(
									"(a, b) is a chord of the grid",
									"(a, b) ∈ set_cross({i:num | i < N}, {i:num | i < N})",
									By(
										endpoints,
										At(
											set_product.InCross.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
											c.TermAs[Set[Nat]]("{i:num | i < N}"),
											c.TermAs[Set[Nat]]("{i:num | i < N}"),
											start,
											end)))
								stillNoncrossing := c.Have(
									"adding (a, b) to M keeps it noncrossing",
									Statement{
										Binders: "∀i j k l:num.",
										Hypotheses: []string{
											"i < j",
											"j < k",
											"k < l",
											"l < N",
										},
										Conclusion: "¬((i, k) ∈ insert((a, b), M) ∧ (j, l) ∈ insert((a, b), M))",
									},
									By(parts[2], uncrossed, At(insertChord, N, M, start, end)))
								inM := c.Have(
									"so the largest extension M already contains (a, b)",
									"(a, b) ∈ M",
									By(
										finiteGrid,
										parts[0],
										parts[1],
										parts[3],
										inGridAB,
										stillNoncrossing,
										At(
											ctx.AtTypeVars(ctx.Dep(MaximalAdmissibleInsert), TypeBinder.BindA[Prod[Nat, Nat]]()),
											c.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})"),
											B,
											M,
											c.TermAs[Set[Set[Prod[Nat, Nat]]]](
												"λS:set(prod(num, num)). ∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ S ∧ (j, l) ∈ S)"),
											c.TermAs[Prod[Nat, Nat]]("(a, b)"))))
								c.Show(
									"but (a, b) is missing from M",
									By(chord[2], inM))
							}))
					}))))
	})
}

// TriangulationApex — in a noncrossing set of chords of the N-gon that holds
// its sides and to which no chord can be added, every chord (a, b) that is not
// a side has an apex: a vertex c strictly between a and b joined to both. Take
// for c the last vertex inside the chord joined to a; a chord crossing (c, b)
// would cross (a, b), (a, c), or end at a later vertex joined to a.
var TriangulationApex = triangulationApexThm{family.Add(registry.ProofEntry{
	Name: "TriangulationApex",
	Key:  "prop_90759a7959c73b45",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. ∀E:(num → num → bool). ∀a b:num.",
		Hypotheses: []string{
			"∀i:num. i + 1 < N ⇒ E(i, i + 1)",
			"∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬(E(i, k) ∧ E(j, l))",
			"∀i j:num. " +
				"    i < j ∧ j < N ∧ ¬E(i, j) ⇒ " +
				"    ∃x y:num. x < y ∧ y < N ∧ E(x, y) ∧ (x < i ∧ i < y ∧ y < j ∨ (i < x ∧ x < j ∧ j < y))",
			"a + 1 < b",
			"b < N",
			"E(a, b)",
		},
		Conclusion: "∃c:num. a < c ∧ c < b ∧ E(a, c) ∧ E(c, b)",
	},
		func(
			arg *Argument,
			N *Expr[Nat],
			E *Arrow2[Nat, Nat, Bool],
			a, b *Expr[Nat],
			sides, noncrossing, maximal, long, bBelow, chord Fact,
		) {
			nextVertex := arg.Have(
				"the vertex after a lies in the N-gon",
				"a + 1 < N",
				ByArith(long, bBelow))
			joined := arg.Have(
				"some vertex inside the chord is joined to a",
				"∃j:num. a < j ∧ j < b ∧ E(a, j)",
				Witness(arg.TermAs[Nat]("a + 1")),
				ByArith(At(sides, a), long, nextVertex))
			bounded := arg.Have(
				"the vertices inside the chord lie below b",
				"∃B:num. ∀j:num. a < j ∧ j < b ∧ E(a, j) ⇒ j ≤ B",
				Witness(b),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					inside := c.Assume()
					c.Show(
						"a vertex before b is at most b",
						ByArith(inside))
				}))
			c, last := arg.Obtain(
				"take the last vertex inside the chord joined to a",
				"∃c:num. a < c ∧ c < b ∧ E(a, c) ∧ (∀j:num. a < j ∧ j < b ∧ E(a, j) ⇒ j ≤ c)",
				By(
					joined,
					bounded,
					At(nat_order.MaximumExists, arg.TermAs[Set[Nat]]("λj:num. a < j ∧ j < b ∧ E(a, j)"))))
			apex := arg.Conjuncts(
				last,
				"c lies after a",
				"c lies before b",
				"c is joined to a",
				"no later vertex inside the chord is joined to a")
			arg.Take(c)
			arg.Show(
				"c is an apex of the chord",
				SplitConj(
					Case(
						"c lies inside the chord and is joined to a",
						By(last)),
					Case(
						"c is joined to b",
						Derive(func(d *Argument) {
							missing := d.SupposeNot()
							_, _, crossing := d.Obtain2(
								"otherwise a chord of the set crosses (c, b)",
								"∃x y:num. x < y ∧ y < N ∧ E(x, y) ∧ (x < c ∧ c < y ∧ y < b ∨ (c < x ∧ x < b ∧ b < y))",
								ByArith(At(maximal, c, b), last, bBelow, missing))
							chordXY := d.Conjuncts(
								crossing,
								"x lies before y",
								"y lies below N",
								"x is joined to y",
								"(x, y) crosses (c, b)")
							d.Show(
								"the crossing chord would cross (a, b) or (a, c), or end at a later vertex joined to a",
								ByArith(
									At(noncrossing, d.Term("x"), a, d.Term("y"), b),
									At(noncrossing, a, d.Term("x"), c, d.Term("y")),
									At(noncrossing, a, d.Term("x"), b, d.Term("y")),
									At(apex[3], d.Term("y")),
									chord,
									apex[2],
									chordXY[2],
									apex[0],
									bBelow,
									apex[1],
									chordXY[0],
									chordXY[1],
									chordXY[3]))
						}))))
		}),
})}
