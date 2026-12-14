// simplex.go — the standard simplex as a set of points. It is convex, and Δ⁰
// is the one point e₀. The coface carries (n + 1)-vectors to (n + 2)-vectors
// and Δⁿ into Δⁿ⁺¹; the i-th codegeneracy, for i ≤ n, carries (n + 2)-vectors
// to (n + 1)-vectors and Δⁿ⁺¹ into Δⁿ. A zero inserted, or two neighbouring
// coordinates merged, leaves the sum of the coordinates as it was, and before
// the place of the zero or of the merged coordinates each partial sum as it
// was. A partial sum of the coordinates of a point of Δⁿ lies in [0, 1]. For i
// ≤ n + 1 the image of the i-th coface is the face where coordinate i
// vanishes.

package euclidean_simplex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// point is the Go type of a point of the spaces the standard simplices lie
// in: a real sequence.
type point = Fun[Nat, Real]

// SimplexConvex — the standard simplex is convex: each coordinate of a
// weighted average of two of its points is the same average of their
// coordinates, so past n it vanishes, up to n it is nonnegative, and the
// coordinates sum to the same average of 1 and 1.
var SimplexConvex = simplexConvexThm{family.Add(registry.ProofEntry{
	Name: "SimplexConvex",
	Key:  "prop_a4dc95998e3212dc",
	Reading: "convex(·) is defined on every set of sequences, " +
		"so no dimension enters the statement; Δ⁰ is one point.",
	Build: family.Theorem("∀n:num. convex(euclidean_simplex(n))", func(a *Argument, n *Expr[Nat]) {
		a.Do(Unfold(convex.ConvexDef))
		x := a.FixAs[point]("x")
		y := a.FixAs[point]("y")
		c := a.FixAs[Real]("c")
		d := a.FixAs[Real]("d")
		given := a.Conjuncts(
			a.Assume(),
			"x is a point of Δⁿ",
			"so is y",
			"the weight c is nonnegative",
			"so is d",
			"the weights total 1")
		xPoint := a.Conjuncts(
			a.Unfolded(given[0], EuclideanSimplexDef),
			"x has n + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		yPoint := a.Conjuncts(
			a.Unfolded(given[1], EuclideanSimplexDef),
			"y has n + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		xPadding := a.Unfolded(xPoint[0], vec_space.VecDef)
		yPadding := a.Unfolded(yPoint[0], vec_space.VecDef)
		coordinate := a.Have(
			"each coordinate of the average is the average of the coordinates",
			"∀k:num. (c • x + d • y)(k) = c * x(k) + d * y(k)",
			By(vec_space.VecAddDef, vec_space.VecScalarMulDef))
		vector := a.Have(
			"past n the average vanishes",
			"vec⟨n + 1⟩(c • x + d • y)",
			Derive(func(b *Argument) {
				b.Do(Unfold(vec_space.VecDef))
				k := b.FixAs[Nat]("k")
				past := b.Assume()
				b.Show(
					"for x and y vanish there",
					ByArith(past, coordinate.At(k), xPadding.At(k), yPadding.At(k)))
			}))
		nonnegative := a.Have(
			"up to n the average is nonnegative",
			"∀k:num. k ≤ n ⇒ &0 ≤ (c • x + d • y)(k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				upTo := b.Assume()
				b.Show(
					"nonnegative weights of nonnegative coordinates",
					ByArith(upTo, given[2], given[3], coordinate.At(k), xPoint[1].At(k), yPoint[1].At(k)))
			}))
		spread := a.Have(
			"its sum is the sum of the averaged coordinates",
			"Σ_{k<n + 1} (c • x + d • y)(k) = Σ_{k<n + 1} (c * x(k) + d * y(k))",
			By(coordinate))
		places := a.TermAs[Set[Nat]]("{k:num | k < n + 1}")
		weighted := a.Have(
			"a sum of weighted coordinates is the weighted sum of the coordinate sums",
			"Σ_{k<n + 1} (c * x(k) + d * y(k)) = c * Σ_{k<n + 1} x(k) + d * Σ_{k<n + 1} y(k)",
			ByArith(
				real_sum.Add.At(a.TermAs[point]("λk:num. c * x(k)"), a.TermAs[point]("λk:num. d * y(k)"), places),
				real_sum.ScalarLeft.At(c, x, places),
				real_sum.ScalarLeft.At(d, y, places),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("n + 1"))))
		total := a.Have(
			"which is c times x's sum plus d times y's, each sum 1 and c + d = 1",
			"Σ_{k<n + 1} (c • x + d • y)(k) = &1",
			ByArith(spread, weighted, given[4], xPoint[2], yPoint[2]))
		a.Show(
			"the average meets the three conditions of Δⁿ",
			Unfold(EuclideanSimplexDef),
			By(vector, nonnegative, total))
	}),
})}

// SimplexZeroPoint — the standard 0-simplex is the one point e₀: a point
// of Δ⁰ has its coordinates past 0 zero and its coordinate 0 the whole sum,
// 1, and e₀ is such a point.
var SimplexZeroPoint = simplexZeroPointThm{family.Add(registry.ProofEntry{
	Name: "SimplexZeroPoint",
	Key:  "prop_6978f3bea520b5f5",
	Build: family.Theorem("euclidean_simplex(0) = {basis_vector(0)}", func(a *Argument) {
		a.Do(Simp(Fwd(set_basic.Extension), Fwd(set_basic.InSing)))
		a.FixAs[point]("t")
		a.Iff()
		a.Forward(
			"a point of Δ⁰ has its coordinates past 0 zero and its coordinate 0 the whole sum, 1",
			func(b *Argument, inSimplex Fact) {
				coordinates := b.Conjuncts(
					b.Unfolded(inSimplex, EuclideanSimplexDef),
					"t is a vector of ℝ¹",
					"its coordinate 0 is nonnegative",
					"its coordinates sum to 1")
				beyond := b.Unfolded(coordinates[0], vec_space.VecDef)
				// The sum runs below 0 + 1: read as suc(0), BelowClauses
				// opens it to its one term, t(0).
				sumIsFirst := b.Simplified(coordinates[2], Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses))
				b.Show(
					"t agrees with e₀ at every coordinate",
					Funext(),
					Simp(Fwd(vec_space.BasisVectorDef)),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.Term("i = 0"))
						c.When(
							"at 0 both are 1",
							func(d *Argument, atZero Fact) {
								d.Show(
									"the coordinate 0 of t is 1",
									ByArith(atZero, sumIsFirst))
							})
						c.Otherwise(
							"past 0 both are 0",
							func(d *Argument, pastZero Fact) {
								d.Show(
									"t vanishes past its first coordinate",
									ByArith(pastZero, beyond.At(i)))
							})
					}))
			})
		a.Backward(
			"e₀ is a vector of ℝ¹ whose one nonzero coordinate is 1",
			func(b *Argument, isVertex Fact) {
				// As above, 0 + 1 read as suc(0) lets BelowClauses open the
				// sum of the coordinates to its one term.
				b.Show(
					"its coordinates are nonnegative and sum to 1",
					isVertex.Rw(),
					Simp(
						Fwd(EuclideanSimplexDef),
						Fwd(vec_space.VecDef),
						Fwd(vec_space.BasisVectorDef),
						Rev(nat_arith.Add1),
						Fwd(real_sum.BelowClauses)),
					ByArith())
			})
	}),
})}

// VertexInSimplex — each vertex of the standard simplex is a point of it:
// the i-th basis vector, for i up to n, has n + 1 coordinates, each 0 or 1,
// and the one at i is the only one that is not 0.
var VertexInSimplex = vertexInSimplexThm{family.Add(registry.ProofEntry{
	Name: "VertexInSimplex",
	Key:  "prop_6c7df288c76d1336",
	Build: family.Theorem(Statement{
		Binders:    "∀n i:num.",
		Hypotheses: []string{"i ≤ n"},
		Conclusion: "basis_vector(i) ∈ euclidean_simplex(n)",
	}, func(a *Argument, n, i *Expr[Nat], below Fact) {
		total := a.Have(
			"its coordinates below n + 1 total 1, the one at i being the only one that is not 0",
			"Σ_{j<n + 1} basis_vector(i, j) = &1",
			Simp(Fwd(vec_space.BasisVectorDef), Fwd(real_sum.Delta)),
			ByArith(below))
		a.Show(
			"it has n + 1 coordinates, each 0 or 1, and they total 1",
			Unfold(EuclideanSimplexDef),
			ByArith(
				below,
				total,
				vec_space.VecBasisVector.At(
					a.TermAs[Real]("&0"),
					a.TermAs[Real]("&1"),
					a.TermAs[Nat]("n + 1"),
					i),
				vec_space.BasisVectorDef))
	}),
})}

// CofaceSum — a zero inserted at a place among the first n + 1 leaves their
// sum the sum of the first n coordinates: by induction on n, the new top
// place holds t's last coordinate moved up, or, when it is the place of the
// zero, the zero over t's own coordinates.
var CofaceSum = cofaceSumThm{family.Add(registry.ProofEntry{
	Name: "CofaceSum",
	Key:  "prop_32f8544f40182290",
	Build: family.Theorem(Statement{
		Binders: "∀i:num. ∀t:(num → real). ∀n:num.",
		Hypotheses: []string{
			"i ≤ n",
		},
		Conclusion: "Σ_{k<n + 1} euclidean_coface(i, t, k) = Σ_{k<n} t(k)",
	}, func(a *Argument, i *Expr[Nat], t *Arrow[Nat, Real]) {
		coface := a.TermAs[point]("euclidean_coface(i, t)")
		a.Induct("n")
		a.Base(
			"at n = 0 the one place is 0 and holds the zero",
			func(b *Argument) {
				atZero := b.Assume()
				b.Show(
					"reading 0 + 1 as suc(0), where BelowClauses opens the sums, both are 0",
					Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses), Fwd(EuclideanCofaceDef)),
					ByArith(atZero))
			})
		a.Step(
			"one place more on top",
			func(b *Argument, ih Fact) {
				inRange := b.Assume()
				b.Cases(b.TermAs[Bool]("i ≤ n"))
				b.When(
					"the zero lies below the new top place",
					func(c *Argument, below Fact) {
						top := c.Have(
							"the new top place holds t(n), moved up one place",
							"euclidean_coface(i, t, suc(n)) = t(n)",
							Simp(Fwd(EuclideanCofaceDef)),
							ByArith(below))
						c.Show(
							"each sum gains its top term, and the two agree",
							ByArith(ih, below, top, real_sum.BelowClauses.At(coface), real_sum.BelowClauses.At(t)))
					})
				b.Otherwise(
					"the zero is inserted at the new top place",
					func(c *Argument, above Fact) {
						agree := c.Have(
							"below the zero the coface is t",
							"∀k:num. k < suc(n) ⇒ euclidean_coface(i, t, k) = t(k)",
							ByArith(above, EuclideanCofaceDef))
						lower := c.Have(
							"so their sums below the top place agree",
							"Σ_{k<suc(n)} euclidean_coface(i, t, k) = Σ_{k<suc(n)} t(k)",
							By(agree, real_sum.Congruence))
						zero := c.Have(
							"the top place holds the zero",
							"euclidean_coface(i, t, suc(n)) = &0",
							ByArith(above, inRange, EuclideanCofaceDef))
						c.Show(
							"the coface's sum gains only that zero",
							ByArith(lower, zero, real_sum.BelowClauses.At(coface)))
					})
			})
	}),
})}

// CodegeneracySum — merging the places i and i + 1 of t, for i ≤ n, leaves
// the sum of t's first n + 2 coordinates the sum of the codegeneracy's first
// n + 1: by induction on n, the new top place holds t's coordinate one place
// further on, or, when it is the merged place, the two coordinates it merges,
// below which the codegeneracy is t.
var CodegeneracySum = codegeneracySumThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracySum",
	Key:  "prop_dac9f58584e8c400",
	Build: family.Theorem(Statement{
		Binders: "∀i:num. ∀t:(num → real). ∀n:num.",
		Hypotheses: []string{
			"i ≤ n",
		},
		Conclusion: "Σ_{k<n + 1} euclidean_codegeneracy(i, t, k) = Σ_{k<n + 2} t(k)",
	}, func(a *Argument, i *Expr[Nat], t *Arrow[Nat, Real]) {
		codegeneracy := a.TermAs[point]("euclidean_codegeneracy(i, t)")
		a.Induct("n")
		a.Base(
			"at n = 0 the one place is 0 and holds t(0) + t(1)",
			func(b *Argument) {
				atZero := b.Assume()
				b.Show(
					"reading 0 + 1 as suc(0) and 0 + 2 as suc(suc(0)), "+
						"where BelowClauses opens the sums, both are t(0) + t(1)",
					Simp(
						Fwd(nat_arith.Two),
						Fwd(nat_arith.OneIsSucZero),
						Fwd(nat_arith.AddClauses),
						Fwd(real_sum.BelowClauses),
						Fwd(EuclideanCodegeneracyDef)),
					ByArith(atZero))
			})
		a.Step(
			"one place more on top",
			func(b *Argument, ih Fact) {
				inRange := b.Assume()
				b.Cases(b.TermAs[Bool]("i ≤ n"))
				b.When(
					"the merged place lies below the new top place",
					func(c *Argument, below Fact) {
						top := c.Have(
							"the new top place holds t's next coordinate, moved down one place",
							"euclidean_codegeneracy(i, t, suc(n)) = t(suc(n) + 1)",
							Simp(Fwd(EuclideanCodegeneracyDef)),
							ByArith(below))
						c.Show(
							"each sum gains its top term, and the two agree",
							ByArith(ih, below, top, real_sum.BelowClauses.At(codegeneracy), real_sum.BelowClauses.At(t)))
					})
				b.Otherwise(
					"the merged place is the new top place",
					func(c *Argument, above Fact) {
						agree := c.Have(
							"below the merged place the codegeneracy is t",
							"∀k:num. k < suc(n) ⇒ euclidean_codegeneracy(i, t, k) = t(k)",
							ByArith(above, EuclideanCodegeneracyDef))
						lower := c.Have(
							"so their sums below the top place agree",
							"Σ_{k<suc(n)} euclidean_codegeneracy(i, t, k) = Σ_{k<suc(n)} t(k)",
							By(agree, real_sum.Congruence))
						merged := c.Have(
							"the top place holds the two coordinates it merges",
							"euclidean_codegeneracy(i, t, suc(n)) = t(suc(n)) + t(suc(n) + 1)",
							ByArith(above, inRange, EuclideanCodegeneracyDef))
						c.Show(
							"the codegeneracy's sum gains both of them at once",
							ByArith(lower, merged, real_sum.BelowClauses.At(codegeneracy), real_sum.BelowClauses.At(t)))
					})
			})
	}),
})}

// CofaceSumBelow — before the place of its zero the coface is t, so for
// p ≤ i the coface and t have the same sum over the first p places.
var CofaceSumBelow = cofaceSumBelowThm{family.Add(registry.ProofEntry{
	Name: "CofaceSumBelow",
	Key:  "prop_991cb0f53bea538c",
	Build: family.Theorem(Statement{
		Binders:    "∀i:num. ∀t:(num → real). ∀p:num.",
		Hypotheses: []string{"p ≤ i"},
		Conclusion: "Σ_{k<p} euclidean_coface(i, t, k) = Σ_{k<p} t(k)",
	}, func(a *Argument, i *Expr[Nat], t *Arrow[Nat, Real], p *Expr[Nat], below Fact) {
		agree := a.Have(
			"before p the coface is t",
			"∀k:num. k < p ⇒ euclidean_coface(i, t, k) = t(k)",
			ByArith(below, EuclideanCofaceDef))
		a.Show(
			"so are the sums of the first p places",
			By(agree, real_sum.Congruence))
	}),
})}

// CodegeneracySumBelow — before the places it merges the codegeneracy is t,
// so for p ≤ i the codegeneracy and t have the same sum over the first p
// places.
var CodegeneracySumBelow = codegeneracySumBelowThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracySumBelow",
	Key:  "prop_2559e35fcd4c07a9",
	Build: family.Theorem(Statement{
		Binders:    "∀i:num. ∀t:(num → real). ∀p:num.",
		Hypotheses: []string{"p ≤ i"},
		Conclusion: "Σ_{k<p} euclidean_codegeneracy(i, t, k) = Σ_{k<p} t(k)",
	}, func(a *Argument, i *Expr[Nat], t *Arrow[Nat, Real], p *Expr[Nat], below Fact) {
		agree := a.Have(
			"before p the codegeneracy is t",
			"∀k:num. k < p ⇒ euclidean_codegeneracy(i, t, k) = t(k)",
			ByArith(below, EuclideanCodegeneracyDef))
		a.Show(
			"so are the sums of the first p places",
			By(agree, real_sum.Congruence))
	}),
})}

// CofaceVec — the coface carries (n + 1)-vectors to (n + 2)-vectors: past
// n + 1 its coordinate is the inserted 0 or a coordinate of t past n.
var CofaceVec = cofaceVecThm{family.Add(registry.ProofEntry{
	Name: "CofaceVec",
	Key:  "prop_28e7d9977c90cecd",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num. ∀t:(num → real).",
		Hypotheses: []string{
			"vec⟨n + 1⟩(t)",
		},
		Conclusion: "vec⟨n + 2⟩(euclidean_coface(i, t))",
	}, func(a *Argument, n, i *Expr[Nat], t *Arrow[Nat, Real], vector Fact) {
		padding := a.Unfolded(vector, vec_space.VecDef)
		a.Do(Unfold(vec_space.VecDef))
		k := a.FixAs[Nat]("k")
		past := a.Assume()
		a.Show(
			"the coordinate is 0, t(k) or t(k − 1), and t vanishes at k and at k − 1",
			Simp(Fwd(EuclideanCofaceDef)),
			ByArith(past, padding.At(k), padding.At(a.TermAs[Nat]("k - 1"))))
	}),
})}

// CofaceSimplex — every coface carries Δⁿ into Δⁿ⁺¹: up to n + 1 each
// coordinate of the coface is the inserted 0 or a coordinate of t, so it is
// nonnegative; and its sum is t's, by CofaceSum where the zero falls among
// the first n + 2 places, and past them because there the coface is t,
// whose coordinate n + 1 is 0.
var CofaceSimplex = cofaceSimplexThm{family.Add(registry.ProofEntry{
	Name: "CofaceSimplex",
	Key:  "prop_d6e205f5157eb4a",
	Reading: "No bound on i: past n + 1 the coface inserts its zero in the " +
		"padding and leaves t, already a point of Δⁿ⁺¹ with last coordinate 0.",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num. ∀t:(num → real).",
		Hypotheses: []string{
			"t ∈ euclidean_simplex(n)",
		},
		Conclusion: "euclidean_coface(i, t) ∈ euclidean_simplex(n + 1)",
	}, func(a *Argument, n, i *Expr[Nat], t *Arrow[Nat, Real], inSimplex Fact) {
		tPoint := a.Conjuncts(
			a.Unfolded(inSimplex, EuclideanSimplexDef),
			"t has n + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		padding := a.Unfolded(tPoint[0], vec_space.VecDef)
		top := a.TermAs[Nat]("n + 1")
		nonnegative := a.Have(
			"up to n + 1 the coface is nonnegative",
			"∀k:num. k ≤ n + 1 ⇒ &0 ≤ euclidean_coface(i, t, k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				upTo := b.Assume()
				before := b.TermAs[Nat]("k - 1")
				b.Cases(b.TermAs[Bool]("k ≤ n"))
				b.When(
					"up to n the coordinate is t(k), the zero or t(k − 1)",
					func(c *Argument, within Fact) {
						c.Show(
							"each of them nonnegative",
							Simp(Fwd(EuclideanCofaceDef)),
							ByArith(within, tPoint[1].At(k), tPoint[1].At(before)))
					})
				b.Otherwise(
					"at n + 1 the coordinate is t(n + 1), the zero or t(n)",
					func(c *Argument, last Fact) {
						c.Show(
							"t(n + 1) vanishes and t(n) is nonnegative",
							Simp(Fwd(EuclideanCofaceDef)),
							ByArith(last, upTo, padding.At(k), tPoint[1].At(before)))
					})
			}))
		total := a.Have(
			"the coface sums to 1",
			"Σ_{k<n + 2} euclidean_coface(i, t, k) = &1",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("i ≤ n + 1"))
				b.When(
					"the zero falls among the first n + 2 places",
					func(c *Argument, within Fact) {
						c.Show(
							"the sum is t's",
							ByArith(within, tPoint[2], CofaceSum.At(i, t, top)))
					})
				b.Otherwise(
					"the zero falls past them",
					func(c *Argument, past Fact) {
						agree := c.Have(
							"on the first n + 2 places the coface is t",
							"∀k:num. k < n + 2 ⇒ euclidean_coface(i, t, k) = t(k)",
							ByArith(past, EuclideanCofaceDef))
						same := c.Have(
							"so the two sums agree",
							"Σ_{k<n + 2} euclidean_coface(i, t, k) = Σ_{k<n + 2} t(k)",
							By(agree, real_sum.Congruence))
						c.Show(
							"and t's sum over n + 2 places adds t(n + 1) = 0 to its sum over n + 1",
							ByArith(same, tPoint[2], padding.At(top), real_sum.BelowClauses.At(t)))
					})
			}))
		a.Show(
			"the coface meets the three conditions of Δⁿ⁺¹",
			Unfold(EuclideanSimplexDef),
			ByArith(CofaceVec.At(n, i, t), tPoint[0], nonnegative, total))
	}),
})}

// CofaceImage — the image of Δⁿ under the i-th coface, i ≤ n + 1, is the
// face of Δⁿ⁺¹ where coordinate i vanishes.
var CofaceImage = cofaceImageThm{family.Add(registry.ProofEntry{
	Name: "CofaceImage",
	Key:  "prop_c9504ebbf5f66c14",
	Reading: "i ≤ n + 1 is load-bearing: past it the left side is Δⁿ " +
		"while the right side is all of Δⁿ⁺¹, e_(n+1) lying only in the second.",
	Deps: []registry.EntryLike{
		CofaceSimplex,
		EuclideanSimplexDef,
		EuclideanCofaceDef,
		EuclideanCodegeneracyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀n i:num.",
		Hypotheses: []string{
			"i ≤ n + 1",
		},
		Conclusion: "image(euclidean_coface(i), euclidean_simplex(n)) = " +
			"{t:(num → real) | t ∈ euclidean_simplex(n + 1) ∧ t(i) = &0}",
	},
		"one inclusion is CofaceSimplex, the inserted coordinate being 0; a point "+
			"of the face is the coface of itself with coordinate i deleted, which is "+
			"a point of Δⁿ, the deleted coordinate contributing nothing to the sum"),
})}

// CodegeneracyVec — for i ≤ n the i-th codegeneracy carries (n + 2)-vectors
// to (n + 1)-vectors: past n, which is past i, its coordinate is a
// coordinate of t past n + 1.
var CodegeneracyVec = codegeneracyVecThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracyVec",
	Key:  "prop_4435152070c72122",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num. ∀t:(num → real).",
		Hypotheses: []string{
			"i ≤ n",
			"vec⟨n + 2⟩(t)",
		},
		Conclusion: "vec⟨n + 1⟩(euclidean_codegeneracy(i, t))",
	}, func(a *Argument, n, i *Expr[Nat], t *Arrow[Nat, Real], atMostN, vector Fact) {
		padding := a.Unfolded(vector, vec_space.VecDef)
		a.Do(Unfold(vec_space.VecDef))
		a.FixAs[Nat]("k")
		past := a.Assume()
		a.Show(
			"past the merged place the coordinate is t(k + 1)",
			Simp(Fwd(EuclideanCodegeneracyDef)),
			ByArith(past, atMostN, padding.At(a.TermAs[Nat]("k + 1"))))
	}),
})}

// CodegeneracySimplex — the i-th codegeneracy, i ≤ n, carries Δⁿ⁺¹ into Δⁿ:
// up to n each of its coordinates is a coordinate of t up to n + 1, or the
// sum of the two it merges, so it is nonnegative; and its sum is t's, by
// CodegeneracySum.
var CodegeneracySimplex = codegeneracySimplexThm{family.Add(registry.ProofEntry{
	Name: "CodegeneracySimplex",
	Key:  "prop_4cb6e83109cede81",
	Reading: "i ≤ n is load-bearing: euclidean_codegeneracy(n " +
		"+ 1) sends e_(n+1) to itself, not a point of Δⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n i:num. ∀t:(num → real).",
		Hypotheses: []string{
			"i ≤ n",
			"t ∈ euclidean_simplex(n + 1)",
		},
		Conclusion: "euclidean_codegeneracy(i, t) ∈ euclidean_simplex(n)",
	}, func(a *Argument, n, i *Expr[Nat], t *Arrow[Nat, Real], atMostN, inSimplex Fact) {
		tPoint := a.Conjuncts(
			a.Unfolded(inSimplex, EuclideanSimplexDef),
			"t has n + 2 coordinates",
			"they are nonnegative",
			"they sum to 1")
		nonnegative := a.Have(
			"up to n the codegeneracy is nonnegative",
			"∀k:num. k ≤ n ⇒ &0 ≤ euclidean_codegeneracy(i, t, k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				upTo := b.Assume()
				b.Show(
					"the coordinate is t(k), t(i) + t(i + 1) or t(k + 1), all at places up to n + 1",
					Simp(Fwd(EuclideanCodegeneracyDef)),
					ByArith(
						upTo,
						atMostN,
						tPoint[1].At(k),
						tPoint[1].At(i),
						tPoint[1].At(b.TermAs[Nat]("i + 1")),
						tPoint[1].At(b.TermAs[Nat]("k + 1"))))
			}))
		total := a.Have(
			"the codegeneracy sums to 1",
			"Σ_{k<n + 1} euclidean_codegeneracy(i, t, k) = &1",
			ByArith(atMostN, tPoint[2], CodegeneracySum.At(i, t, n)))
		a.Show(
			"the codegeneracy meets the three conditions of Δⁿ",
			Unfold(EuclideanSimplexDef),
			ByArith(CodegeneracyVec.At(n, i, t), atMostN, tPoint[0], nonnegative, total))
	}),
})}

// SimplexPartialSum — the coordinates of a point of Δⁿ over its first p
// places, p ≤ n + 1, sum to a number between 0 and 1: they are nonnegative,
// and the places left out hold nonnegative coordinates too, so the partial
// sum is at most the whole sum, which is 1.
var SimplexPartialSum = simplexPartialSumThm{family.Add(registry.ProofEntry{
	Name: "SimplexPartialSum",
	Key:  "prop_617a3496036dd3a7",
	Build: family.Theorem(Statement{
		Binders: "∀n p:num. ∀t:(num → real).",
		Hypotheses: []string{
			"t ∈ euclidean_simplex(n)",
			"p ≤ n + 1",
		},
		Conclusion: "&0 ≤ Σ_{k<p} t(k) ∧ Σ_{k<p} t(k) ≤ &1",
	}, func(a *Argument, n, p *Expr[Nat], t *Arrow[Nat, Real], inSimplex, within Fact) {
		tPoint := a.Conjuncts(
			a.Unfolded(inSimplex, EuclideanSimplexDef),
			"t has n + 1 coordinates",
			"they are nonnegative",
			"they sum to 1")
		nonnegative := a.Have(
			"the coordinates before place n + 1 are nonnegative",
			"∀k:num. k < n + 1 ⇒ &0 ≤ t(k)",
			ByArith(tPoint[1]))
		inside := a.Have(
			"the first p places are among the first n + 1",
			"{k:num | k < p} ⊆ {k:num | k < n + 1}",
			ByArith(within, set_basic.SubsetDef))
		between := a.Have(
			"the places between hold nonnegative coordinates",
			"∀k:num. k ∈ {k:num | k < n + 1} ∖ {k:num | k < p} ⇒ &0 ≤ t(k)",
			BySets(nonnegative))
		part := a.Have(
			"so the partial sum is at most the whole sum",
			"Σ_{k<p} t(k) ≤ Σ_{k<n + 1} t(k)",
			By(between, inside, real_sum.Subset, num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("n + 1"))))
		a.Show(
			"a sum of nonnegative terms, at most the whole sum 1",
			ByArith(nonnegative, within, real_sum.Nonneg, tPoint[2], part))
	}),
})}
