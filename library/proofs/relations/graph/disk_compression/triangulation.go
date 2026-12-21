package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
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
// extends to a noncrossing set M of chords of the N-gon to which no chord can
// be added: a noncrossing extension of largest size exists inside the finite
// grid of chords, and a missing chord that crossed no chord of it could be
// inserted keeping it noncrossing, so it would belong to it already.
var MaximalNoncrossingExtension = maximalNoncrossingExtensionThm{family.Add(registry.ProofEntry{
	Name: "MaximalNoncrossingExtension",
	Key:  "prop_d7ebe2e70c172167",
	Build: family.Sections(Statement{
		Binders: "∀N:num. ∀B:set(prod(num, num)).",
		Hypotheses: []string{
			"B ⊆ set_cross({i:num | i < N}, {i:num | i < N})",
			"∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ B ∧ (j, l) ∈ B)",
		},
		Conclusion: "∃M:set(prod(num, num)). " +
			"    B ⊆ M ∧ " +
			"    M ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ " +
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
		M, extension := a.UnpackAs[Set[Prod[Nat, Nat]]](
			GroupPremises(
				finiteGrid,
				inGrid,
				noncrossing,
				At(
					MaximalAdmissibleExtension.Inst[Prod[Nat, Nat]](),
					a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})"),
					B,
					a.TermAs[Set[Set[Prod[Nat, Nat]]]](
						"λS:set(prod(num, num)). ∀i j k l:num. "+
							"    i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ S ∧ (j, l) ∈ S)"))),
			"M")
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
					"M contains B, lies in the grid and is noncrossing",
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
											MaximalAdmissibleInsert.Inst[Prod[Nat, Nat]](),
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

// PaddedTriangulation — a straight N-gon padded with a vertex N, whose chords
// have width 0, has a finite triangulation M holding the closing chord (0, N)
// and every thick chord, with a pivot for each chord of M that is not a side:
// the pivot lies strictly inside the chord, is joined to both its ends, and
// splits the chords of M inside it into the chord itself and the chords
// inside its two halves. The padded polygon is straight, so its thick chords
// and sides extend to a maximal noncrossing set of chords, in which every
// chord that is not a side has an apex; that set lies among the finitely many
// vertex pairs, and two noncrossing chords sharing an apex separate the
// chords inside the chord they span.
var PaddedTriangulation = paddedTriangulationThm{family.Add(registry.ProofEntry{
	Name: "PaddedTriangulation",
	Key:  "prop_65fe7710cde84d48",
	Build: family.Sections(Statement{
		Binders: "∀N k:num. ∀u:(prod(num, num) → num).",
		Hypotheses: []string{
			"0 < N",
			"0 < k",
			"polygon_straight(N, k, u)",
		},
		Conclusion: "∃M:set(prod(num, num)). ∃p:(prod(num, num) → num). " +
			"    finite(M) ∧ " +
			"    (0, N) ∈ M ∧ " +
			"    (∀a b:num. a < b ∧ b < N ∧ k ≤ u((a, b)) ⇒ (a, b) ∈ M) ∧ " +
			"    (∀a b:num. " +
			"        a + 1 < b ∧ b ≤ N ∧ (a, b) ∈ M ⇒ " +
			"        a < p((a, b)) ∧ " +
			"        p((a, b)) < b ∧ " +
			"        (a, p((a, b))) ∈ M ∧ " +
			"        (p((a, b)), b) ∈ M ∧ " +
			"        {q:prod(num, num) | q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b} = " +
			"        insert((a, b), " +
			"            {q:prod(num, num) | q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ p((a, b))} ∪ " +
			"            {q:prod(num, num) | q ∈ M ∧ p((a, b)) ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b}))",
		Abbrev: Abbrev{
			{Name: "padded widths", Text: "λedge:prod(num, num). COND(snd(edge) < N, u(edge), 0)"},
			{Name: "grid", Text: "set_cross({i:num | i < N + 1}, {i:num | i < N + 1})"},
		},
	}, paddedTriangulationSections),
})}

func paddedTriangulationSections(ctx *Script, headline string) *GoalStackNode {
	// Extend the thick chords and the sides to a triangulation: a maximal
	// noncrossing set of chords of the N-gon, in which every chord that is not
	// a side has an apex.
	extendNoncrossingChordSet := ctx.Lemma(Statement{
		Binders: "∀N k:num. ∀u:(prod(num, num) → num).",
		Hypotheses: []string{
			"polygon_straight(N, k, u)",
		},
		Conclusion: "∃M:set(prod(num, num)). " +
			"    (∀a b:num. " +
			"        a < b ∧ b < N ∧ (k ≤ u((a, b)) ∨ b = a + 1 ∨ (a = 0 ∧ b + 1 = N)) ⇒ (a, b) ∈ M) ∧ " +
			"    M ⊆ set_cross({i:num | i < N}, {i:num | i < N}) ∧ " +
			"    (∀i j k l:num. i < j ∧ j < k ∧ k < l ∧ l < N ⇒ ¬((i, k) ∈ M ∧ (j, l) ∈ M)) ∧ " +
			"    (∀a b:num. a + 1 < b ∧ b < N ∧ (a, b) ∈ M ⇒ ∃c:num. a < c ∧ c < b ∧ (a, c) ∈ M ∧ (c, b) ∈ M)",
		Abbrev: Abbrev{
			{Name: "required chords", Text: "{q:prod(num, num) | " +
				"    fst(q) < snd(q) ∧ " +
				"    snd(q) < N ∧ " +
				"    (k ≤ u(q) ∨ snd(q) = fst(q) + 1 ∨ (fst(q) = 0 ∧ snd(q) + 1 = N))}"},
		},
	},
		func(a *Argument, N, k *Expr[Nat], u *Arrow[Prod[Nat, Nat], Nat], straight Fact) {
			inGrid := a.Have(
				"a thick chord or a side joins two vertices of the N-gon",
				"«required chords» ⊆ set_cross({i:num | i < N}, {i:num | i < N})",
				Unfold(set_basic.SubsetDef),
				Derive(func(b *Argument) {
					chord := b.Fix("chord")
					required := b.Assume()
					ends := b.Have(
						"the chord increases and ends below N",
						"fst(chord) < snd(chord) ∧ snd(chord) < N",
						BySets(required))
					startBelow := b.Have(
						"its start lies below N",
						"fst(chord) < N",
						ByArith(ends))
					vertices := b.Have(
						"both ends are vertices",
						"fst(chord) ∈ {i:num | i < N} ∧ snd(chord) ∈ {i:num | i < N}",
						BySets(ends, startBelow))
					b.Show(
						"a pair of vertices lies in the grid",
						By(
							vertices,
							At(
								set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								b.TermAs[Set[Nat]]("{i:num | i < N}"),
								b.TermAs[Set[Nat]]("{i:num | i < N}"),
								chord)))
				}))
			noncrossing := a.Have(
				"no two thick chords or sides cross",
				Statement{
					Binders: "∀i j m l:num.",
					Hypotheses: []string{
						"i < j",
						"j < m",
						"m < l",
						"l < N",
					},
					Conclusion: "¬((i, m) ∈ «required chords» ∧ (j, l) ∈ «required chords»)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					m := b.FixAs[Nat]("m")
					l := b.FixAs[Nat]("l")
					ordered := b.Assume()
					crossing := b.SupposeNot()
					left := b.Have(
						"the first chord is thick or is a side",
						"k ≤ u((i, m)) ∨ m = i + 1 ∨ (i = 0 ∧ m + 1 = N)",
						BySets(
							crossing,
							At(pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), i, m),
							At(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), i, m)))
					right := b.Have(
						"the second chord is thick or is a side",
						"k ≤ u((j, l)) ∨ l = j + 1 ∨ (j = 0 ∧ l + 1 = N)",
						BySets(
							crossing,
							At(pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), j, l),
							At(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), j, l)))
					thin := b.Have(
						"the crossing rule makes one of two crossing chords thin",
						"∀a b c d:num. a < b ∧ b < c ∧ c < d ∧ d < N ⇒ u((a, c)) < k ∨ u((b, d)) < k",
						By(straight, At(PolygonStraightDef, N, k, u)))
					b.Show(
						"sides do not cross, so the two chords would be crossing thick chords",
						ByArith(At(thin, i, j, m, l), ordered, left, right))
				}))
			M, extension := a.UnpackAs[Set[Prod[Nat, Nat]]](
				GroupPremises(
					inGrid,
					noncrossing,
					At(MaximalNoncrossingExtension, N, a.TermAs[Set[Prod[Nat, Nat]]]("«required chords»"))),
				"M")
			parts := a.Conjuncts(
				extension,
				"M holds the thick chords and the sides",
				"M lies in the grid",
				"M is noncrossing",
				"no chord can be added to M")
			required := a.Have(
				"every thick chord and every side is in M",
				"∀a b:num. a < b ∧ b < N ∧ (k ≤ u((a, b)) ∨ b = a + 1 ∨ (a = 0 ∧ b + 1 = N)) ⇒ (a, b) ∈ M",
				Derive(func(b *Argument) {
					start := b.FixAs[Nat]("a")
					end := b.FixAs[Nat]("b")
					chord := b.Assume()
					isRequired := b.Have(
						"(a, b) is a thick chord or a side",
						"(a, b) ∈ «required chords»",
						BySets(
							chord,
							At(pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end),
							At(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end)))
					b.Show(
						"M holds it",
						BySets(isRequired, parts[0]))
				}))
			sides := a.Have(
				"in particular M holds every side",
				"∀i:num. i + 1 < N ⇒ (i, i + 1) ∈ M",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"a side is required",
						ByArith(At(required, i, b.Term("i + 1")), below))
				}))
			apexes := a.Have(
				"every chord of M that is not a side has an apex in M",
				"∀a b:num. a + 1 < b ∧ b < N ∧ (a, b) ∈ M ⇒ ∃c:num. a < c ∧ c < b ∧ (a, c) ∈ M ∧ (c, b) ∈ M",
				Derive(func(b *Argument) {
					start := b.FixAs[Nat]("a")
					end := b.FixAs[Nat]("b")
					chord := b.Assume()
					b.Show(
						"M is a maximal noncrossing set holding the sides",
						By(
							sides,
							parts[2],
							parts[3],
							chord,
							At(
								TriangulationApex,
								N,
								b.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λj:num. (i, j) ∈ M"),
								start,
								end)))
				}))
			a.Take(M)
			a.Show(
				"M holds the thick chords and the sides, lies in the grid and is a triangulation",
				By(required, parts[1], parts[2], apexes))
		})

	// A chord inside the interval [a, b] of a noncrossing set holding (a, c)
	// and (c, b) lies on one side of the pivot c, unless it is (a, b) itself.
	separatedChordSides := ctx.Lemma(Statement{
		Binders: "∀N:num. ∀M:set(prod(num, num)). ∀a b c i j:num.",
		Hypotheses: []string{
			"∀r t u v:num. r < t ∧ t < u ∧ u < v ∧ v < N ⇒ ¬((r, u) ∈ M ∧ (t, v) ∈ M)",
			"a < c",
			"c < b",
			"b < N",
			"(a, c) ∈ M",
			"(c, b) ∈ M",
			"a ≤ i",
			"i < j",
			"j ≤ b",
			"(i, j) ∈ M",
		},
		Conclusion: "j ≤ c ∨ c ≤ i ∨ (i = a ∧ j = b)",
	},
		func(
			arg *Argument,
			N *Expr[Nat],
			M *Expr[Set[Prod[Nat, Nat]]],
			a, b, c, i, j *Expr[Nat],
			noncrossing, ac, cb, bN, leftChord, rightChord, ai, ij, jb, chord Fact,
		) {
			arg.Show(
				"a chord straddling c inside [a, b] would cross (a, c) or (c, b)",
				ByArith(
					ac,
					bN,
					cb,
					ij,
					ai,
					jb,
					leftChord,
					rightChord,
					chord,
					At(noncrossing, a, i, c, j),
					At(noncrossing, i, c, j, b)))
		})

	// Read the pivot and its two child intervals from the completed
	// triangulation: choose an apex for every chord that is not a side.
	chooseIntervalPivots := ctx.Lemma(Statement{
		Binders: "∀N:num. ∀M:set(prod(num, num)).",
		Hypotheses: []string{
			"∀a b:num. a + 1 < b ∧ b < N ∧ (a, b) ∈ M ⇒ ∃c:num. a < c ∧ c < b ∧ (a, c) ∈ M ∧ (c, b) ∈ M",
		},
		Conclusion: "∃p:(prod(num, num) → num). ∀a b:num. " +
			"    a + 1 < b ∧ b < N ∧ (a, b) ∈ M ⇒ " +
			"    a < p((a, b)) ∧ p((a, b)) < b ∧ (a, p((a, b))) ∈ M ∧ (p((a, b)), b) ∈ M",
		Abbrev: Abbrev{
			{Name: "long chords", Text: "{q:prod(num, num) | fst(q) + 1 < snd(q) ∧ snd(q) < N ∧ q ∈ M}"},
		},
	},
		func(a *Argument, N *Expr[Nat], M *Expr[Set[Prod[Nat, Nat]]], apexes Fact) {
			each := a.Have(
				"every chord of M that is not a side has an apex",
				Statement{
					Binders: "∀q:prod(num, num).",
					Hypotheses: []string{
						"q ∈ «long chords»",
					},
					Conclusion: "∃c:num. fst(q) < c ∧ c < snd(q) ∧ (fst(q), c) ∈ M ∧ (c, snd(q)) ∈ M",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Prod[Nat, Nat]]("q")
					long := b.Assume()
					chord := b.Have(
						"q is the chord between its two ends",
						"fst(q) + 1 < snd(q) ∧ snd(q) < N ∧ (fst(q), snd(q)) ∈ M",
						BySets(long, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), q)))
					b.Show(
						"it has an apex",
						By(At(apexes, b.Term("fst(q)"), b.Term("snd(q)")), chord))
				}))
			p, pivots := a.Obtain(
				"choose an apex for every such chord",
				"∃p:(prod(num, num) → num). ∀q:prod(num, num). "+
					"    q ∈ «long chords» ⇒ fst(q) < p(q) ∧ p(q) < snd(q) ∧ (fst(q), p(q)) ∈ M ∧ (p(q), snd(q)) ∈ M",
				By(
					each,
					At(
						functions.ChooseOn.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
						a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]](
							"λq:prod(num, num). λc:num. fst(q) < c ∧ c < snd(q) ∧ (fst(q), c) ∈ M ∧ (c, snd(q)) ∈ M"),
						a.TermAs[Set[Prod[Nat, Nat]]]("«long chords»"))))
			a.Take(p)
			start := a.FixAs[Nat]("a")
			end := a.FixAs[Nat]("b")
			long := a.Assume()
			chord := a.Have(
				"(a, b) is a chord of M that is not a side",
				"(a, b) ∈ «long chords»",
				BySets(
					long,
					At(pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end),
					At(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end)))
			a.Show(
				"its chosen apex is the pivot",
				By(
					At(pivots, a.Term("(a, b)")),
					chord,
					At(pairs.Fst.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end),
					At(pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), start, end)))
		})

	// The chords of the triangulation inside [a, b] are (a, b) itself and the
	// chords inside the two child intervals [a, c] and [c, b].
	partitionTriangulationAtPivot := ctx.Lemma(Statement{
		Binders: "∀N:num. ∀M:set(prod(num, num)). ∀a c b:num.",
		Hypotheses: []string{
			"∀r t u v:num. r < t ∧ t < u ∧ u < v ∧ v < N ⇒ ¬((r, u) ∈ M ∧ (t, v) ∈ M)",
			"a < c",
			"c < b",
			"b < N",
			"(a, b) ∈ M",
			"(a, c) ∈ M",
			"(c, b) ∈ M",
		},
		Conclusion: "«chords from a to b» = insert((a, b), «chords from a to c» ∪ «chords from c to b»)",
		Abbrev: Abbrev{
			{Name: "chords from a to b", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b}"},
			{Name: "chords from a to c", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ c}"},
			{Name: "chords from c to b", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ c ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b}"},
		},
	},
		func(
			arg *Argument,
			N *Expr[Nat],
			M *Expr[Set[Prod[Nat, Nat]]],
			a, c, b *Expr[Nat],
			noncrossing, ac, cb, bN, chordAB, chordAC, chordCB Fact,
		) {
			members := arg.Have(
				"a chord lies in [a, b] exactly when it is (a, b) or lies in [a, c] or in [c, b]",
				"∀q:prod(num, num). "+
					"    q ∈ «chords from a to b» ⇔ q ∈ insert((a, b), «chords from a to c» ∪ «chords from c to b»)",
				Derive(func(d *Argument) {
					d.FixAs[Prod[Nat, Nat]]("q")
					d.Iff()
					d.Forward(
						"a chord inside [a, b] is (a, b) or lies on one side of c",
						func(e *Argument, inside Fact) {
							chord := e.Have(
								"q is a chord of M inside [a, b]",
								"q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b",
								BySets(inside))
							pair := e.Have(
								"q is the pair of its ends",
								"q = (fst(q), snd(q))",
								By(pairs.PairEta))
							ends := e.Have(
								"the pair of its ends is a chord of M",
								"(fst(q), snd(q)) ∈ M",
								By(Normalized, pair, chord))
							side := e.Have(
								"it lies on one side of c unless it is (a, b)",
								"snd(q) ≤ c ∨ c ≤ fst(q) ∨ (fst(q) = a ∧ snd(q) = b)",
								By(
									ends,
									chord,
									noncrossing,
									ac,
									cb,
									bN,
									chordAC,
									chordCB,
									At(
										separatedChordSides,
										N,
										M,
										a,
										b,
										c,
										e.TermAs[Nat]("fst(q)"),
										e.TermAs[Nat]("snd(q)"))))
							cases := e.Have(
								"so q is (a, b) or a chord of a child interval",
								"q = (a, b) ∨ "+
									"(q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ c) ∨ "+
									"(q ∈ M ∧ c ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b)",
								By(Normalized, pair, chord, side))
							e.Show(
								"so q lies in the union",
								BySets(cases))
						})
					d.Backward(
						"(a, b) and the chords of the child intervals lie in [a, b]",
						func(e *Argument, inUnion Fact) {
							cases := e.Have(
								"q is (a, b) or a chord of a child interval",
								"q = (a, b) ∨ "+
									"(q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ c) ∨ "+
									"(q ∈ M ∧ c ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b)",
								BySets(inUnion))
							chord := e.Have(
								"q is a chord of M inside [a, b]",
								"q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b",
								Derive(func(f *Argument) {
									f.Cases(f.TermAs[Bool]("q = (a, b)"))
									f.When(
										"(a, b) is a chord of M spanning [a, b]",
										func(g *Argument, isAB Fact) {
											endsAB := g.Have(
												"its ends are a and b",
												"fst(q) = a ∧ snd(q) = b",
												By(Normalized, isAB, pairs.Fst, pairs.Snd))
											inM := g.Have(
												"it is a chord of M",
												"q ∈ M",
												By(Normalized, isAB, chordAB))
											g.Show(
												"and a lies before b",
												ByArith(endsAB, inM, ac, cb))
										})
									f.Otherwise(
										"a chord of a child interval lies inside [a, b]",
										func(g *Argument, notAB Fact) {
											g.Show(
												"the child intervals lie inside [a, b]",
												ByArith(notAB, ac, cb, cases))
										})
								}))
							e.Show(
								"so q lies in [a, b]",
								BySets(chord))
						})
				}))
			arg.Show(
				"sets with the same members are equal",
				By(
					members,
					At(
						set_basic.Extension.Inst[Prod[Nat, Nat]](),
						arg.TermAs[Set[Prod[Nat, Nat]]]("«chords from a to b»"),
						arg.TermAs[Set[Prod[Nat, Nat]]]("insert((a, b), «chords from a to c» ∪ «chords from c to b»)"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		N, k *Expr[Nat],
		u *Arrow[Prod[Nat, Nat], Nat],
		positiveN, positiveK, straight Fact,
	) {
		top := a.TermAs[Nat]("N + 1")
		vertices := a.TermAs[Set[Nat]]("{i:num | i < N + 1}")
		grid := a.TermAs[Set[Prod[Nat, Nat]]]("«grid»")
		crossings := a.Unfolded(straight, PolygonStraightDef)
		padded := a.Have(
			"the polygon padded with a vertex N, whose chords have width 0, is straight",
			"polygon_straight(N + 1, k, «padded widths»)",
			Unfold(PolygonStraightDef),
			Derive(func(b *Argument) {
				first := b.FixAs[Nat]("a")
				second := b.FixAs[Nat]("b")
				third := b.FixAs[Nat]("c")
				last := b.FixAs[Nat]("d")
				ordered := b.Assume()
				b.Cases(b.TermAs[Bool]("d < N"))
				b.When(
					"when d < N the four vertices are vertices of the straight polygon",
					func(c *Argument, inside Fact) {
						c.Show(
							"so one of the two crossing chords is thin",
							ByArith(
								crossings.At(first, second, third, last),
								inside,
								ordered,
								pairs.Fst.At(first, third),
								pairs.Snd.At(first, third),
								pairs.Fst.At(second, last),
								pairs.Snd.At(second, last)))
					})
				b.Otherwise(
					"when d = N the chord (b, d) ends at the padding vertex",
					func(c *Argument, padding Fact) {
						c.Show(
							"so its width is 0, below k",
							ByArith(
								padding,
								positiveK,
								ordered,
								pairs.Fst.At(first, third),
								pairs.Snd.At(first, third),
								pairs.Fst.At(second, last),
								pairs.Snd.At(second, last)))
					})
			}))
		M, triangulated := a.UnpackAs[Set[Prod[Nat, Nat]]](
			GroupPremises(
				padded,
				At(extendNoncrossingChordSet, top, k, a.TermAs[Fun[Prod[Nat, Nat], Nat]]("«padded widths»"))),
			"M")
		triangulation := a.Conjuncts(
			triangulated,
			"M holds the thick chords and the sides of the padded polygon",
			"M lies in the grid of the padded polygon",
			"no two chords of M cross",
			"every chord of M that is not a side has an apex")
		required, inGrid, noncrossing, apexes :=
			triangulation[0], triangulation[1], triangulation[2], triangulation[3]
		p, pivots := a.UnpackAs[Fun[Prod[Nat, Nat], Nat]](
			GroupPremises(apexes, At(chooseIntervalPivots, top, M)),
			"p")
		a.Show(
			"M, with the pivots p, is the padded triangulation",
			Witness(M),
			Witness(p),
			SplitConjAll(
				Case(
					"M is finite",
					Derive(func(c *Argument) {
						finiteGrid := c.Have(
							"the vertex pairs of the padded polygon are finitely many",
							"finite(«grid»)",
							By(num_segment.FiniteBelowStrict.At(top), finite_set.FiniteProduct.At(vertices, vertices)))
						c.Show(
							"so is M, which lies among them",
							By(finiteGrid, inGrid, finite_set.FiniteSubset.At(M, grid)))
					})),
				Case(
					"(0, N) is the closing side of the padded polygon, so it is in M",
					ByArith(positiveN, required)),
				Case(
					"every thick chord is in M",
					Derive(func(c *Argument) {
						start := c.FixAs[Nat]("a")
						end := c.FixAs[Nat]("b")
						thick := c.Assume()
						paddedThick := c.Have(
							"(a, b) is a thick chord of the padded polygon too",
							"a < b ∧ b < N + 1 ∧ (k ≤ «padded widths»((a, b)) ∨ b = a + 1 ∨ (a = 0 ∧ b + 1 = N + 1))",
							ByArith(thick, pairs.Fst.At(start, end), pairs.Snd.At(start, end)))
						c.Show(
							"so it is in M",
							By(required.At(start, end), paddedThick))
					})),
				Case(
					"the pivot of a chord that is not a side splits its chords",
					Derive(func(c *Argument) {
						start := c.FixAs[Nat]("a")
						end := c.FixAs[Nat]("b")
						long := c.Assume()
						pivotOf := c.TermAs[Nat]("p((a, b))")
						chord := c.Have(
							"(a, b) is a chord of M ending at a vertex of the padded polygon",
							"(a, b) ∈ M ∧ b < N + 1",
							SplitConj(
								Case(
									"(a, b) is a chord of M",
									BySets(long)),
								Case(
									"b is a vertex of the padded polygon",
									ByArith(long))))
						pivot := c.Have(
							"its pivot lies strictly inside it, and both halves are chords of M",
							"a < p((a, b)) ∧ p((a, b)) < b ∧ (a, p((a, b))) ∈ M ∧ (p((a, b)), b) ∈ M",
							By(pivots.At(start, end), chord, long))
						c.Show(
							"so the pivot splits the chords inside (a, b) into (a, b) and the chords inside its two halves",
							By(pivot, chord, noncrossing, At(partitionTriangulationAtPivot, top, M, start, pivotOf, end)))
					}))))
	})
}

// ChildIntervalChordsDisjoint — for a vertex c strictly between a and b, the
// chord (a, b) lies in neither child interval [a, c] nor [c, b], and no chord
// lies in both: a chord inside [a, c] ends by c, a chord inside [c, b] starts
// from c, and (a, b) does neither.
var ChildIntervalChordsDisjoint = childIntervalChordsDisjointThm{family.Add(registry.ProofEntry{
	Name: "ChildIntervalChordsDisjoint",
	Key:  "prop_dc67942049e862da",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(prod(num, num)). ∀a c b:num.",
		Hypotheses: []string{
			"a < c",
			"c < b",
		},
		Conclusion: "(a, b) ∉ «chords from a to c» ∧ " +
			"(a, b) ∉ «chords from c to b» ∧ " +
			"«chords from a to c» ∩ «chords from c to b» = ∅",
		Abbrev: Abbrev{
			{Name: "chords from a to c", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ c}"},
			{Name: "chords from c to b", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ c ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b}"},
		},
	}, func(arg *Argument, M *Expr[Set[Prod[Nat, Nat]]], a, c, b *Expr[Nat], ac, cb Fact) {
		arg.Show(
			"the child intervals split [a, b] at c",
			SplitConjAll(
				Case(
					"(a, b) is too long for the left child",
					Derive(func(d *Argument) {
						pastC := d.Have(
							"(a, b) does not end by c",
							"¬((a, b) ∈ M ∧ a ≤ fst((a, b)) ∧ fst((a, b)) < snd((a, b)) ∧ snd((a, b)) ≤ c)",
							ByArith(ac, cb, pairs.Fst, pairs.Snd))
						d.Show(
							"so it is not a chord of [a, c]",
							BySets(pastC))
					})),
				Case(
					"(a, b) is too long for the right child",
					Derive(func(d *Argument) {
						beforeC := d.Have(
							"(a, b) does not start from c",
							"¬((a, b) ∈ M ∧ c ≤ fst((a, b)) ∧ fst((a, b)) < snd((a, b)) ∧ snd((a, b)) ≤ b)",
							ByArith(ac, cb, pairs.Fst, pairs.Snd))
						d.Show(
							"so it is not a chord of [c, b]",
							BySets(beforeC))
					})),
				Case(
					"the two child intervals share no chord",
					Derive(func(d *Argument) {
						apart := d.Have(
							"no chord lies in both child intervals",
							"∀q:prod(num, num). q ∉ «chords from a to c» ∩ «chords from c to b»",
							Derive(func(e *Argument) {
								e.FixAs[Prod[Nat, Nat]]("q")
								impossible := e.Have(
									"a chord cannot end by c and start from c",
									"¬(fst(q) < snd(q) ∧ snd(q) ≤ c ∧ c ≤ fst(q))",
									ByArith())
								e.Show(
									"so q lies in at most one child",
									BySets(impossible))
							}))
						d.Show(
							"an intersection with no members is empty",
							BySets(apart))
					}))))
	}),
})}

// SideIntervalChords — a side (a, a + 1) of a set M of chords is the only
// chord of M inside its own interval: a chord inside [a, a + 1] has the ends
// a and a + 1.
var SideIntervalChords = sideIntervalChordsThm{family.Add(registry.ProofEntry{
	Name: "SideIntervalChords",
	Key:  "prop_42e148b0e422bc56",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(prod(num, num)). ∀a b:num.",
		Hypotheses: []string{
			"a + 1 = b",
			"(a, b) ∈ M",
		},
		Conclusion: "«chords from a to b» = {(a, b)}",
		Abbrev: Abbrev{
			{Name: "chords from a to b", Text: "{q:prod(num, num) | " +
				"    q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b}"},
		},
	}, func(arg *Argument, M *Expr[Set[Prod[Nat, Nat]]], a, b *Expr[Nat], adjacent, side Fact) {
		members := arg.Have(
			"a chord lies in [a, a + 1] exactly when it is (a, a + 1)",
			"∀q:prod(num, num). q ∈ «chords from a to b» ⇔ q = (a, b)",
			Derive(func(d *Argument) {
				q := d.FixAs[Prod[Nat, Nat]]("q")
				d.Iff()
				d.Forward(
					"a chord inside [a, a + 1] has ends a and a + 1",
					func(e *Argument, inside Fact) {
						chord := e.Have(
							"q is a chord of M inside [a, b]",
							"q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b",
							BySets(inside))
						ends := e.Have(
							"its ends are a and b",
							"fst(q) = a ∧ snd(q) = b",
							ByArith(chord, adjacent))
						e.Show(
							"so it is (a, b)",
							By(Normalized, ends, At(pairs.PairEta.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()), q)))
					})
				d.Backward(
					"(a, b) is a chord of M inside [a, b]",
					func(e *Argument, isAB Fact) {
						ends := e.Have(
							"its ends are a and b",
							"fst(q) = a ∧ snd(q) = b",
							By(Normalized, isAB, pairs.Fst, pairs.Snd))
						inM := e.Have(
							"it is a chord of M",
							"q ∈ M",
							By(Normalized, isAB, side))
						chord := e.Have(
							"it lies inside [a, b]",
							"q ∈ M ∧ a ≤ fst(q) ∧ fst(q) < snd(q) ∧ snd(q) ≤ b",
							ByArith(inM, ends, adjacent))
						e.Show(
							"so q lies in [a, b]",
							BySets(chord))
					})
			}))
		arg.Show(
			"the chords inside [a, a + 1] form the singleton",
			BySets(members))
	}),
})}
