// symmetry.go — the reduced simplex is symmetric under its coordinate moves,
// and so is the integral over it. Integrating the first coordinate innermost
// reads the integral over ℝᵏ⁺¹ as the line's Lebesgue integral over t of the
// integrand at (t, y) (FirstCoordinateInnermost); a k-vector y with t prepended
// lies in the simplex exactly when y does and t ∈ [0, R − Σ y] (ConsInSimplex).
// Exchanging two adjacent coordinates keeps the sum of the coordinates
// (AdjacentSwapSum), so it keeps the simplex (SwapInSimplex) and a function
// bounded and uniformly continuous there (SwapBoundedUniform); moving the first
// coordinate to place j + 1 is moving it to place j and then exchanging places
// j and j + 1 (MoveCoordinateStep), so moving it keeps the simplex too
// (PutInSimplex). Replacing the first coordinate by R − Σ x reflects each
// segment of first coordinates (real_integral.IntegralReflection,
// lebesgue_riemann.LebesgueIntegralCutOff), so it keeps the integral
// (FlipInvariance). Exchanging two adjacent coordinates keeps the integral:
// integrated out at parameters q (AdjacentSwapOut), the exchange of the last
// two coordinates integrated is Fubini on the triangle (TriangleSymmetry), and
// with no parameter left the integral over the first m coordinates is the
// integral over the simplex (IntegrateOutEverything, SwapInvariance). Moving
// the first coordinate to place p is a run of such exchanges (PutInvariance).
//
// Fubini on the triangle is one-variable calculus. A function bounded and
// uniformly continuous on the triangle is continuous along its rows and its
// diagonals (TriangleSlices), and stays uniformly continuous with its first
// coordinate integrated out (SliceIntegralUniform, a continuous function having
// its integral over every interval inside:
// real_integral.SubintervalHasIntegral). The integral over the triangle of size
// r, as a function of r, has short increments that are the integral along the
// hypotenuse times the length, so the integral over the triangle is the
// integral of those along the levels s + t = r
// (real_integral.IncrementIntegral, real_integral.IntegralOverPoint,
// TriangleLevels); for the transpose the level integrals are the same ones
// reflected.

package simplex_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstCoordinateInnermost — the integral over ℝᵏ⁺¹ integrates the first
// coordinate innermost: it is the integral over ℝᵏ of the line's Lebesgue
// integral over t of the integrand at (t, y). This is the split of ℝ¹⁺ᵏ into
// its first coordinate and the rest (vec_integral.IntegralSplit), the integral
// over ℝ¹ being the Lebesgue integral at the point (t), which joined to y is
// (t, y).
var FirstCoordinateInnermost = firstCoordinateInnermostThm{family.Add(registry.ProofEntry{
	Name: "FirstCoordinateInnermost",
	Key:  "prop_e494f7e1c7369321",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀g:((num → real) → real).",
		Conclusion: "vec_integral⟨k + 1⟩(g) = " +
			"vec_integral⟨k⟩(λy:(num → real). lebesgue_integral(λt:real. g(«cons»(t, y))))",
	}, func(a *Argument, k *Expr[Nat], g *Arrow[Fun[Nat, Real], Real]) {
		line := a.Have(
			"over ℝ¹ the integral is the line's Lebesgue integral at the point (t)",
			"∀h:((num → real) → real). "+
				"    vec_integral⟨1⟩(h) = lebesgue_integral(λt:real. h(λi:num. COND(i = 0, t, vec_zero(i))))",
			Simp(Fwd(nat_arith.OneIsSucZero), Fwd(vec_integral.VecIntegralDef)),
			Basic())
		joined := a.Have(
			"the point (t) joined to y is (t, y)",
			"∀y:(num → real). ∀t:real. "+
				"    (λi:num. COND(i < 1, COND(i = 0, t, vec_zero(i)), y(i - 1))) = «cons»(t, y)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				b.FixAs[Real]("t")
				b.Show(
					"coordinatewise",
					Funext(),
					ByArith(vec_space.VecZeroDef))
			}))
		inner := a.Have(
			"so the integral over the first coordinate, at y, is the line's Lebesgue integral of g at (t, y)",
			"∀y:(num → real). "+
				"    vec_integral⟨1⟩(λx:(num → real). g(λi:num. COND(i < 1, x(i), y(i - 1)))) = "+
				"    lebesgue_integral(λt:real. g(«cons»(t, y)))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				b.Show(
					"the point joined to y",
					Simp(Fwd(line), Fwd(joined)),
					Basic())
			}))
		a.Show(
			"split ℝ¹⁺ᵏ into its first coordinate and the rest",
			By(
				inner,
				vec_integral.IntegralSplit.At(a.TermAs[Nat]("1"), k, g),
				nat_arith.AddSym.At(a.TermAs[Nat]("1"), k)))
	}),
})}

// ConsInSimplex — a k-vector q with t prepended lies in the reduced simplex
// of size R in ℝᵏ⁺¹ exactly when q lies in the one of size R in ℝᵏ and t ∈
// [0, R − Σ q]: the coordinates of (t, q) are t and those of q, and they sum
// to t + Σ q (PrependSum).
var ConsInSimplex = consInSimplexThm{family.Add(registry.ProofEntry{
	Name: "ConsInSimplex",
	Key:  "prop_cdd30e5e9323d2a6",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀R:real. ∀q:(num → real). ∀t:real.",
		Hypotheses: []string{
			"vec⟨k⟩(q)",
		},
		Conclusion: "«cons»(t, q) ∈ «Δ»(k + 1, R) ⇔ q ∈ «Δ»(k, R) ∧ &0 ≤ t ∧ t ≤ R - Σ_{j<k} q(j)",
	}, func(
		a *Argument,
		k *Expr[Nat],
		R *Expr[Real],
		q *Expr[Fun[Nat, Real]],
		t *Expr[Real],
		isVec Fact,
	) {
		a.Iff()
		a.Forward(
			"a point (t, q) of the simplex has q in the simplex and t ∈ [0, R − Σ q]",
			func(b *Argument, inside Fact) {
				parts := b.Conjuncts(
					inside,
					"(t, q) is a (k + 1)-vector",
					"its coordinates are nonnegative",
					"they sum to at most R")
				nonnegative := b.Have(
					"the coordinates of q are nonnegative",
					"∀i:num. i < k ⇒ &0 ≤ q(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"q(i) is the coordinate i + 1 of (t, q)",
							ByArith(below, parts[1].At(c.TermAs[Nat]("i + 1"))))
					}))
				b.Show(
					"t is the first coordinate, and t + Σ q ≤ R",
					ByArith(isVec, nonnegative, parts[1].At(b.TermAs[Nat]("0")), parts[2], At(PrependSum, k, t, q)))
			})
		a.Backward(
			"for q in the simplex and t ∈ [0, R − Σ q] the point (t, q) lies in the simplex",
			func(b *Argument, given Fact) {
				b.Show(
					"prepend t to q",
					By(given, At(PrependInSimplex, k, R, q, t)))
			})
	}),
})}

// MoveCoordinateStep — moving the first coordinate to place j + 1 is moving it
// to place j and then exchanging places j and j + 1.
var MoveCoordinateStep = moveCoordinateStepThm{family.Add(registry.ProofEntry{
	Name: "MoveCoordinateStep",
	Key:  "prop_d25b24d2d007a45e",
	Build: family.Theorem(Statement{
		Binders:    "∀j:num. ∀x:(num → real).",
		Conclusion: "«put»(j + 1, x) = «swap»(j, «put»(j, x))",
	}, func(a *Argument, j *Expr[Nat], x *Expr[Fun[Nat, Real]]) {
		a.Show(
			"coordinatewise, by cases on the place",
			Funext(),
			ByArith())
	}),
})}

// AdjacentSwapSum — exchanging two adjacent coordinates below m keeps the sum
// of the coordinates below m: by induction on m, a term past the pair being
// the same on both sides, and the sum up to the pair being the same sum in
// another order.
var AdjacentSwapSum = adjacentSwapSumThm{family.Add(registry.ProofEntry{
	Name: "AdjacentSwapSum",
	Key:  "prop_898d5cf294685dba",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀x:(num → real).",
		Hypotheses: []string{
			"p + 1 < m",
		},
		Conclusion: "Σ_{r<m} «swap»(p, x, r) = Σ_{r<m} x(r)",
	}, func(a *Argument, m *Expr[Nat]) {
		a.Induct(m)
		a.Base(
			"no pair lies below 0",
			func(b *Argument) {
				b.FixAs[Nat]("p")
				b.FixAs[Fun[Nat, Real]]("x")
				b.Show(
					"p + 1 < 0 is false",
					ByArith(b.Assume()))
			})
		a.Step(
			"one more term below m + 1",
			func(b *Argument, ih Fact) {
				p := b.FixAs[Nat]("p")
				x := b.FixAs[Fun[Nat, Real]]("x")
				within := b.Assume()
				b.Cases(b.Term("p + 1 < m"))
				b.When(
					"the new term lies past the pair, where the exchange changes nothing",
					func(c *Argument, below Fact) {
						c.Show(
							"the sums below m agree, and so do the terms at m",
							Simp(Fwd(real_sum.BelowClauses)),
							ByArith(below, ih.At(p, x)))
					})
				b.Otherwise(
					"the new term is the second of the pair, m being p + 1",
					func(c *Argument, last Fact) {
						top := c.Have(
							"m is p + 1",
							"m = suc(p)",
							ByArith(within, last))
						lower := c.Have(
							"below p the exchange changes nothing",
							"∀r:num. r ∈ {i:num | i < p} ⇒ «swap»(p, x, r) = x(r)",
							ByArith())
						earlier := c.Have(
							"so the sums below p agree",
							"Σ_{r<p} «swap»(p, x, r) = Σ_{r<p} x(r)",
							By(
								lower,
								real_sum.Congruence.At(
									c.TermAs[Set[Nat]]("{i:num | i < p}"),
									c.TermAs[Fun[Nat, Real]]("λr:num. «swap»(p, x, r)"),
									c.TermAs[Fun[Nat, Real]]("λr:num. x(r)"))))
						c.Show(
							"the pair adds the same two terms in the other order",
							top.Rw(),
							Simp(Fwd(real_sum.BelowClauses)),
							ByArith(earlier))
					})
			})
	}),
})}

// SwapInSimplex — exchanging two adjacent coordinates below m keeps a point
// in the reduced simplex of size R in ℝᵐ: the exchanged point is an
// m-vector with the same coordinates, which sum to the same total
// (AdjacentSwapSum).
var SwapInSimplex = swapInSimplexThm{family.Add(registry.ProofEntry{
	Name: "SwapInSimplex",
	Key:  "prop_eb7f4da67e8b7b7d",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀R:real. ∀x:(num → real).",
		Hypotheses: []string{
			"p + 1 < m",
			"x ∈ «Δ»(m, R)",
		},
		Conclusion: "«swap»(p, x) ∈ «Δ»(m, R)",
	}, func(
		a *Argument,
		m, p *Expr[Nat],
		R *Expr[Real],
		x *Expr[Fun[Nat, Real]],
		within, inside Fact,
	) {
		parts := a.Conjuncts(
			inside,
			"x is an m-vector",
			"its coordinates are nonnegative",
			"they sum to at most R")
		vanish := a.Unfolded(parts[0], vec_space.VecDef)
		padded := a.Have(
			"the exchanged point vanishes from m on, the pair lying below m",
			"vec⟨m⟩(«swap»(p, x))",
			Simp(Fwd(vec_space.VecDef)),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"there it reads x",
					ByArith(within, past, vanish.At(i)))
			}))
		nonnegative := a.Have(
			"its coordinates are coordinates of x",
			"∀i:num. i < m ⇒ &0 ≤ «swap»(p, x, i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"each is x at i, p or p + 1",
					ByArith(within, below, parts[1].At(i), parts[1].At(p), parts[1].At(b.TermAs[Nat]("p + 1"))))
			}))
		a.Show(
			"and they sum to Σ x ≤ R",
			ByArith(padded, nonnegative, parts[2], At(AdjacentSwapSum, m, p, x), within))
	}),
})}

// PutInSimplex — moving the first coordinate to place j < m keeps a point in
// the reduced simplex of size R in ℝᵐ: by induction on j, moving it nowhere
// is the identity, and moving it one place further is an exchange of two
// adjacent coordinates (MoveCoordinateStep, SwapInSimplex).
var PutInSimplex = putInSimplexThm{family.Add(registry.ProofEntry{
	Name: "PutInSimplex",
	Key:  "prop_811f50448d7a3a59",
	Build: family.Theorem(Statement{
		Binders: "∀j m:num. ∀R:real. ∀x:(num → real).",
		Hypotheses: []string{
			"j < m",
			"x ∈ «Δ»(m, R)",
		},
		Conclusion: "«put»(j, x) ∈ «Δ»(m, R)",
	}, func(a *Argument, j *Expr[Nat]) {
		a.Induct(j)
		a.Base(
			"moving the first coordinate to place 0 leaves the point as it is",
			func(b *Argument) {
				b.FixAs[Nat]("m")
				b.FixAs[Real]("R")
				b.FixAs[Fun[Nat, Real]]("x")
				given := b.Conjuncts(
					b.Assume(),
					"0 < m",
					"x lies in the simplex")
				unmoved := b.Have(
					"the moved point is x",
					"«put»(0, x) = x",
					Funext(),
					ByArith())
				b.Show(
					"x lies in the simplex",
					By(given[1], unmoved))
			})
		a.Step(
			"moving it one place further exchanges places j and j + 1",
			func(b *Argument, ih Fact) {
				m := b.FixAs[Nat]("m")
				R := b.FixAs[Real]("R")
				x := b.FixAs[Fun[Nat, Real]]("x")
				given := b.Conjuncts(
					b.Assume(),
					"place j + 1 lies below m",
					"x lies in the simplex")
				within := b.Have(
					"j + 1 < m",
					"j + 1 < m",
					ByArith(given[0]))
				below := b.Have(
					"so does place j",
					"j < m",
					ByArith(given[0]))
				moved := b.Have(
					"x with its first coordinate at place j lies in the simplex",
					"«put»(j, x) ∈ «Δ»(m, R)",
					By(below, given[1], ih.At(m, R, x)))
				j := b.TermAs[Nat]("j")
				swapped := b.Have(
					"exchanging places j and j + 1 keeps it there",
					"«swap»(j, «put»(j, x)) ∈ «Δ»(m, R)",
					By(within, moved, At(SwapInSimplex, m, j, R, b.TermAs[Fun[Nat, Real]]("«put»(j, x)"))))
				b.Show(
					"which is moving the first coordinate to place j + 1",
					Simp(Fwd(nat_arith.Add1)),
					Simp(Fwd(MoveCoordinateStep)),
					By(swapped))
			})
	}),
})}

// SwapBoundedUniform — exchanging two adjacent coordinates below m keeps a
// function bounded and uniformly continuous on the reduced simplex: the
// exchange keeps the simplex (SwapInSimplex), so the same bound serves, and
// it keeps two points within δ coordinatewise, so the same δ serves.
var SwapBoundedUniform = swapBoundedUniformThm{family.Add(registry.ProofEntry{
	Name: "SwapBoundedUniform",
	Key:  "prop_f07fd781e47f69b0",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"p + 1 < m",
			"«bounded»(m, R, G)",
			"«uniform»(m, R, G)",
		},
		Conclusion: "«bounded»(m, R, λx:(num → real). G(«swap»(p, x))) ∧ " +
			"«uniform»(m, R, λx:(num → real). G(«swap»(p, x)))",
	}, func(
		a *Argument,
		m, p *Expr[Nat],
		R *Expr[Real],
		G *Arrow[Fun[Nat, Real], Real],
		within, bounded, uniformly Fact,
	) {
		type point = Fun[Nat, Real]
		boundedSwap := a.Have(
			"G after the exchange is bounded by G's bound",
			"«bounded»(m, R, λx:(num → real). G(«swap»(p, x)))",
			Derive(func(b *Argument) {
				B, bound := b.UnpackAs[Real](bounded, "B")
				b.Take(B)
				y := b.FixAs[point]("y")
				inside := b.Assume()
				b.Show(
					"the exchanged point lies in the simplex",
					By(within, inside, At(SwapInSimplex, m, p, R, y), bound.At(b.TermAs[point]("«swap»(p, y)"))))
			}))
		uniformSwap := a.Have(
			"and uniformly continuous with G's δ",
			"«uniform»(m, R, λx:(num → real). G(«swap»(p, x)))",
			Derive(func(b *Argument) {
				ε := b.FixAs[Real]("ε")
				positive := b.Assume()
				d, near := b.UnpackAs[Real](GroupPremises(positive, uniformly.At(ε)), "δ")
				parts := b.Conjuncts(
					near,
					"δ is positive",
					"within δ, G moves by less than ε")
				b.Take(d)
				close := b.Have(
					"within δ, G after the exchange moves by less than ε",
					Statement{
						Binders: "∀y z:(num → real).",
						Hypotheses: []string{
							"y ∈ «Δ»(m, R)",
							"z ∈ «Δ»(m, R)",
							"∀j:num. j < m ⇒ |y(j) - z(j)| < δ",
						},
						Conclusion: "|G(«swap»(p, y)) - G(«swap»(p, z))| < ε",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[point]("y")
						z := c.FixAs[point]("z")
						given := c.Conjuncts(
							c.Assume(),
							"y lies in the simplex",
							"so does z",
							"they are within δ")
						exchanged := c.Have(
							"the exchanged points are within δ too, having the same coordinates",
							"∀j:num. j < m ⇒ |«swap»(p, y, j) - «swap»(p, z, j)| < δ",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								below := e.Assume()
								e.Show(
									"each is a coordinate of y and z at j, p or p + 1",
									ByArith(within, below, given[2].At(j), given[2].At(p), given[2].At(e.TermAs[Nat]("p + 1"))))
							}))
						c.Show(
							"G moves by less than ε between the exchanged points",
							By(
								within,
								given[0],
								given[1],
								exchanged,
								At(SwapInSimplex, m, p, R, y),
								At(SwapInSimplex, m, p, R, z),
								parts[1].At(c.TermAs[point]("«swap»(p, y)"), c.TermAs[point]("«swap»(p, z)"))))
					}))
				b.Show(
					"δ serves",
					By(parts[0], close))
			}))
		a.Show(
			"both",
			By(boundedSwap, uniformSwap))
	}),
})}

// FlipInvariance — replacing the first coordinate x₀ by R − Σ x does not
// change the integral over the reduced simplex of size R in ℝᵏ⁺¹ of a
// function bounded and uniformly continuous there. Integrating the first
// coordinate innermost (FirstCoordinateInnermost), at a k-vector y of the
// simplex the replacement reflects the segment [0, R − Σ y] of first
// coordinates (reflectedSlice), and off the simplex both integrands vanish.
var FlipInvariance = flipInvarianceThm{family.Add(registry.ProofEntry{
	Name: "FlipInvariance",
	Key:  "prop_1f34c2e906074662",
	Build: family.Sections(Statement{
		Binders: "∀k:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"«bounded»(k + 1, R, G)",
			"«uniform»(k + 1, R, G)",
		},
		Conclusion: "«∫Δ»(k + 1, R, λx:(num → real). G(«flip»(k + 1, R, x))) = «∫Δ»(k + 1, R, G)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		slices := reflectedSlice(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			k *Expr[Nat],
			R *Expr[Real],
			G *Arrow[Fun[Nat, Real], Real],
			bounded, uniformly Fact,
		) {
			type point = Fun[Nat, Real]
			segments := a.Conjuncts(
				GroupPremises(bounded, uniformly, At(FirstCoordinateIntegral, k, R, G)),
				"G is continuous along each segment of first coordinates",
				"its integral over the segment is bounded",
				"and uniformly continuous")
			a.Show(
				"integrate the first coordinate innermost, slice by slice",
				By(
					segments[0],
					At(slices, k, R, G),
					At(
						FirstCoordinateInnermost,
						k,
						a.TermAs[Fun[point, Real]]("λx:(num → real). COND(x ∈ «Δ»(k + 1, R), G(«flip»(k + 1, R, x)), &0)")),
					At(
						FirstCoordinateInnermost,
						k,
						a.TermAs[Fun[point, Real]]("λx:(num → real). COND(x ∈ «Δ»(k + 1, R), G(x), &0)")),
					vec_integral.IntegralCongruence.At(
						k,
						a.TermAs[Fun[point, Real]]("λy:(num → real). "+
							"    lebesgue_integral( "+
							"        λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«flip»(k + 1, R, «cons»(t, y))), &0))"),
						a.TermAs[Fun[point, Real]]("λy:(num → real). "+
							"    lebesgue_integral(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«cons»(t, y)), &0))"))))
		})
	}),
})}

// reflectedSlice — at a k-vector y, replacing the first coordinate by R − Σ x
// does not change the integral over the first coordinate: in the simplex the
// point (t, y) lies in it for t ∈ [0, R − Σ y], where the replacement is the
// reflection t ↦ (R − Σ y) − t (PrependSum, real_integral.IntegralReflection);
// off it no point (t, y) does.
func reflectedSlice(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀k:num. ∀R:real. ∀G:((num → real) → real). ∀y:(num → real).",
		Hypotheses: []string{
			"∀q:(num → real). " +
				"    q ∈ «Δ»(k, R) ⇒ real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. G(«cons»(t, q)))",
			"vec⟨k⟩(y)",
		},
		Conclusion: "lebesgue_integral( " +
			"    λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«flip»(k + 1, R, «cons»(t, y))), &0)) = " +
			"lebesgue_integral(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«cons»(t, y)), &0))",
	}, func(
		a *Argument,
		k *Expr[Nat],
		R *Expr[Real],
		G *Arrow[Fun[Nat, Real], Real],
		y *Expr[Fun[Nat, Real]],
		along, isVec Fact,
	) {
		a.Cases(a.Term("y ∈ «Δ»(k, R)"))
		a.When(
			"in the simplex the replacement reflects the segment [0, R − Σ y]",
			func(b *Argument, inside Fact) {
				top := b.TermAs[Real]("R - Σ_{i<k} y(i)")
				slice := b.TermAs[Fun[Real, Real]]("λt:real. G(«cons»(t, y))")
				nonnegative := b.Have(
					"the segment has nonnegative length",
					"&0 ≤ R - Σ_{i<k} y(i)",
					ByArith(inside))
				continuity := b.Have(
					"G is continuous along it",
					"real_continuous_on(⟦&0, R - Σ_{i<k} y(i)⟧, λt:real. G(«cons»(t, y)))",
					By(inside, along.At(y)))
				reflection := b.Conjuncts(
					GroupPremises(nonnegative, continuity, At(real_integral.IntegralReflection, slice, top)),
					"the reflected slice is continuous on the segment",
					"and has the same integral")
				flipped := b.Have(
					"the replacement takes (t, y) to ((R − Σ y) − t, y), the coordinates of (t, y) summing to t + Σ y",
					"∀t:real. «flip»(k + 1, R, «cons»(t, y)) = «cons»(R - Σ_{i<k} y(i) - t, y)",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"coordinatewise",
							Funext(),
							ByArith(At(PrependSum, k, t, y)))
					}))
				reflectedIntegrand := b.Have(
					"the replaced integrand is the reflected slice on the segment and 0 off it",
					"(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«flip»(k + 1, R, «cons»(t, y))), &0)) = "+
						"(λt:real. COND(&0 ≤ t ∧ t ≤ R - Σ_{i<k} y(i), G(«cons»(R - Σ_{i<k} y(i) - t, y)), &0))",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies in the simplex exactly for t on the segment",
							By(isVec, inside, At(ConsInSimplex, k, R, y, t), flipped.At(t)))
					}))
				plainIntegrand := b.Have(
					"the integrand is the slice on the segment and 0 off it",
					"(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«cons»(t, y)), &0)) = "+
						"(λt:real. COND(&0 ≤ t ∧ t ≤ R - Σ_{i<k} y(i), G(«cons»(t, y)), &0))",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies in the simplex exactly for t on the segment",
							By(isVec, inside, At(ConsInSimplex, k, R, y, t)))
					}))
				b.Show(
					"both are the integral of the slice over the segment",
					reflectedIntegrand.Rw(),
					plainIntegrand.Rw(),
					By(
						nonnegative,
						continuity,
						reflection[0],
						reflection[1],
						At(
							lebesgue_riemann.LebesgueIntegralCutOff,
							b.TermAs[Fun[Real, Real]]("λt:real. G(«cons»(R - Σ_{i<k} y(i) - t, y))"),
							top),
						At(lebesgue_riemann.LebesgueIntegralCutOff, slice, top)))
			})
		a.Otherwise(
			"off the simplex no point (t, y) lies in the simplex in ℝᵏ⁺¹",
			func(b *Argument, outside Fact) {
				flippedVanishes := b.Have(
					"so the replaced integrand vanishes",
					"(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«flip»(k + 1, R, «cons»(t, y))), &0)) = "+
						"(λt:real. &0)",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies outside",
							By(isVec, outside, At(ConsInSimplex, k, R, y, t)))
					}))
				plainVanishes := b.Have(
					"and so does the integrand",
					"(λt:real. COND(«cons»(t, y) ∈ «Δ»(k + 1, R), G(«cons»(t, y)), &0)) = (λt:real. &0)",
					Funext(),
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						c.Show(
							"(t, y) lies outside",
							By(isVec, outside, At(ConsInSimplex, k, R, y, t)))
					}))
				b.Show(
					"both integrals are of 0",
					By(flippedVanishes, plainVanishes))
			})
	})
}

// TriangleSlices — a function uniformly continuous on the triangle s, t ≥ 0,
// s + t ≤ b is continuous along its rows s ↦ h(s, t), on [0, b − t], and along
// its diagonals t ↦ h(r − t, t), on [0, r]: two points of a row or a diagonal
// within δ of each other are points of the triangle within δ in each
// coordinate.
var TriangleSlices = triangleSlicesThm{family.Add(registry.ProofEntry{
	Name: "TriangleSlices",
	Key:  "prop_ebd467e009c21b9d",
	Build: family.Theorem(Statement{
		Binders: "∀b:real. ∀h:(real → real → real).",
		Hypotheses: []string{
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀s t u v:real. " +
				"            &0 ≤ s ∧ " +
				"            &0 ≤ t ∧ " +
				"            s + t ≤ b ∧ " +
				"            &0 ≤ u ∧ " +
				"            &0 ≤ v ∧ " +
				"            u + v ≤ b ∧ " +
				"            |s - u| < δ ∧ " +
				"            |t - v| < δ ⇒ " +
				"            |h(s, t) - h(u, v)| < ε)",
		},
		Conclusion: "(∀t:real. &0 ≤ t ∧ t ≤ b ⇒ real_continuous_on(⟦&0, b - t⟧, λs:real. h(s, t))) ∧ " +
			"(∀r:real. &0 ≤ r ∧ r ≤ b ⇒ real_continuous_on(⟦&0, r⟧, λt:real. h(r - t, t)))",
	}, func(arg *Argument, b *Expr[Real], h *Arrow2[Real, Real, Real], uniform Fact) {
		zero := arg.TermAs[Real]("&0")
		rows := arg.Have(
			"along a row the points (x, t) and (c, t) differ in s alone",
			"∀t:real. &0 ≤ t ∧ t ≤ b ⇒ real_continuous_on(⟦&0, b - t⟧, λs:real. h(s, t))",
			Derive(func(p *Argument) {
				t := p.FixAs[Real]("t")
				row := p.Conjuncts(
					p.Assume(),
					"t is nonnegative",
					"and at most b")
				p.Show(
					"the δ of uniform continuity serves at every point of the row",
					Unfold(real_continuous.RealContinuousOnDef),
					Derive(func(q *Argument) {
						c := q.FixAs[Real]("c")
						cIn := q.Assume()
						ε := q.FixAs[Real]("ε")
						positive := q.Assume()
						d, close := q.UnpackAs[Real](GroupPremises(positive, uniform.At(ε)), "δ")
						parts := q.Conjuncts(
							close,
							"δ is positive",
							"within δ in each coordinate h moves by less than ε")
						q.Take(d)
						within := q.Have(
							"within δ of c on the row, h moves by less than ε",
							"∀x:real. x ∈ ⟦&0, b - t⟧ ∧ |x - c| < δ ⇒ |h(x, t) - h(c, t)| < ε",
							Derive(func(w *Argument) {
								x := w.FixAs[Real]("x")
								given := w.Assume()
								w.Show(
									"(x, t) and (c, t) lie in the triangle",
									ByArith(
										given,
										cIn,
										row[0],
										row[1],
										parts[1].At(x, t, c, t),
										real_topology.ClosedIntervalMembership.At(x, zero, w.TermAs[Real]("b - t")),
										real_topology.ClosedIntervalMembership.At(c, zero, w.TermAs[Real]("b - t"))))
							}))
						q.Show(
							"δ serves",
							By(parts[0], within))
					}))
			}))
		diagonals := arg.Have(
			"along a diagonal the points (r − x, x) and (r − c, c) differ by |x − c| in each coordinate",
			"∀r:real. &0 ≤ r ∧ r ≤ b ⇒ real_continuous_on(⟦&0, r⟧, λt:real. h(r - t, t))",
			Derive(func(p *Argument) {
				r := p.FixAs[Real]("r")
				diagonal := p.Conjuncts(
					p.Assume(),
					"r is nonnegative",
					"and at most b")
				p.Show(
					"the δ of uniform continuity serves at every point of the diagonal",
					Unfold(real_continuous.RealContinuousOnDef),
					Derive(func(q *Argument) {
						c := q.FixAs[Real]("c")
						cIn := q.Assume()
						ε := q.FixAs[Real]("ε")
						positive := q.Assume()
						d, close := q.UnpackAs[Real](GroupPremises(positive, uniform.At(ε)), "δ")
						parts := q.Conjuncts(
							close,
							"δ is positive",
							"within δ in each coordinate h moves by less than ε")
						q.Take(d)
						within := q.Have(
							"within δ of c on the diagonal, h moves by less than ε",
							"∀x:real. x ∈ ⟦&0, r⟧ ∧ |x - c| < δ ⇒ |h(r - x, x) - h(r - c, c)| < ε",
							Derive(func(w *Argument) {
								x := w.FixAs[Real]("x")
								given := w.Assume()
								w.Show(
									"(r − x, x) and (r − c, c) lie in the triangle",
									ByArith(
										given,
										cIn,
										diagonal[0],
										diagonal[1],
										parts[1].At(w.TermAs[Real]("r - x"), x, w.TermAs[Real]("r - c"), c),
										real_topology.ClosedIntervalMembership.At(x, zero, r),
										real_topology.ClosedIntervalMembership.At(c, zero, r)))
							}))
						q.Show(
							"δ serves",
							By(parts[0], within))
					}))
			}))
		arg.Show(
			"both",
			By(rows, diagonals))
	}),
})}

// SliceIntegralUniform — integrating out the first coordinate of a function
// bounded and uniformly continuous on the triangle s, t ≥ 0, s + t ≤ b keeps it
// uniformly continuous there: (s, t) ↦ ∫_0^s h(x, t) dx. For s ≤ u, the
// integral up to u of the row at v is the one up to s plus the strip from s to
// u, at most B·(u − s) for |h| ≤ B; and over [0, s] the rows at t and v are
// within η of each other, so their integrals are within η·s ≤ η·b.
var SliceIntegralUniform = sliceIntegralUniformThm{family.Add(registry.ProofEntry{
	Name: "SliceIntegralUniform",
	Key:  "prop_3f2c976751fc98ba",
	Build: family.Theorem(Statement{
		Binders: "∀b:real. ∀h:(real → real → real). ∀ε:real.",
		Hypotheses: []string{
			"&0 ≤ b",
			"∃B:real. ∀s t:real. &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ⇒ |h(s, t)| ≤ B",
			"∀η:real. " +
				"    &0 < η ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀s t u v:real. " +
				"            &0 ≤ s ∧ " +
				"            &0 ≤ t ∧ " +
				"            s + t ≤ b ∧ " +
				"            &0 ≤ u ∧ " +
				"            &0 ≤ v ∧ " +
				"            u + v ≤ b ∧ " +
				"            |s - u| < δ ∧ " +
				"            |t - v| < δ ⇒ " +
				"            |h(s, t) - h(u, v)| < η)",
			"&0 < ε",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀s t u v:real. " +
			"        &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ∧ &0 ≤ u ∧ &0 ≤ v ∧ u + v ≤ b ∧ |s - u| < δ ∧ |t - v| < δ ⇒ " +
			"        |real_integral(λx:real. h(x, t), &0, s) - real_integral(λx:real. h(x, v), &0, u)| < ε)",
	}, func(
		arg *Argument,
		b *Expr[Real],
		h *Arrow2[Real, Real, Real],
		nonnegative, bounded, uniform Fact,
		ε *Expr[Real],
		positive Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		B, bound := arg.UnpackAs[Real](bounded, "B")
		boundNonneg := arg.Have(
			"B is nonnegative, bounding |h(0, 0)|",
			"&0 ≤ B",
			ByArith(nonnegative, bound.At(zero, zero)))
		rows := arg.Have(
			"each row of h is continuous",
			"∀t:real. &0 ≤ t ∧ t ≤ b ⇒ real_continuous_on(⟦&0, b - t⟧, λs:real. h(s, t))",
			By(uniform, At(TriangleSlices, b, h)))
		η := arg.TermAs[Real]("ε / (&2 * b + &2)")
		ηPositive := arg.Have(
			"η = ε/(2b + 2) is positive",
			"&0 < ε / (&2 * b + &2)",
			ByArith(nonnegative, positive))
		_, close := arg.UnpackAs[Real](GroupPremises(ηPositive, uniform.At(η)), "d")
		parts := arg.Conjuncts(
			close,
			"d is positive",
			"within d in each coordinate h moves by less than η")
		ordered := arg.Have(
			"for y ≤ z the integrals differ by the strip from y to z and the change of row over [0, y]",
			Statement{
				Binders: "∀y t z v:real.",
				Hypotheses: []string{
					"&0 ≤ y",
					"&0 ≤ t",
					"y + t ≤ b",
					"&0 ≤ z",
					"&0 ≤ v",
					"z + v ≤ b",
					"y ≤ z",
					"z - y < ε / (&2 * B + &2)",
					"|t - v| < d",
				},
				Conclusion: "|real_integral(λx:real. h(x, v), &0, z) - real_integral(λx:real. h(x, t), &0, y)| < ε",
			},
			Derive(func(p *Argument) {
				y := p.FixAs[Real]("y")
				t := p.FixAs[Real]("t")
				z := p.FixAs[Real]("z")
				v := p.FixAs[Real]("v")
				given := p.Assume()
				rowT := p.TermAs[Fun[Real, Real]]("λx:real. h(x, t)")
				rowV := p.TermAs[Fun[Real, Real]]("λx:real. h(x, v)")
				lengthV := p.TermAs[Real]("b - v")
				split := p.Have(
					"up to z the row at v integrates to its integral up to y and over the strip from y to z",
					"real_integral(λx:real. h(x, v), &0, y) + real_integral(λx:real. h(x, v), y, z) = "+
						"real_integral(λx:real. h(x, v), &0, z)",
					ByArith(given, rows.At(v), real_integral.IntegralAdditive.At(rowV, zero, lengthV, zero, y, z)))
				onStrip := p.Have(
					"on the strip the row is bounded by B",
					"∀x:real. y ≤ x ∧ x ≤ z ⇒ |h(x, v)| ≤ B",
					Derive(func(q *Argument) {
						x := q.FixAs[Real]("x")
						within := q.Assume()
						q.Show(
							"(x, v) lies in the triangle",
							ByArith(within, given, bound.At(x, v)))
					}))
				stripIntegrable := p.Have(
					"the row at v has its integral over the strip",
					"real_has_integral(λx:real. h(x, v), y, z, real_integral(λx:real. h(x, v), y, z))",
					ByArith(given, rows.At(v), At(real_integral.SubintervalHasIntegral, rowV, zero, lengthV, y, z)))
				strip := p.Have(
					"so the strip contributes at most B·(z − y)",
					"|real_integral(λx:real. h(x, v), y, z)| ≤ B * (z - y)",
					By(
						onStrip,
						stripIntegrable,
						real_integral.HasIntegralBound.At(
							rowV, y, z, p.TermAs[Real]("real_integral(λx:real. h(x, v), y, z)"), B)))
				rowsClose := p.Have(
					"over [0, y] the rows at t and v are within η",
					"∀x:real. &0 ≤ x ∧ x ≤ y ⇒ |h(x, v) - h(x, t)| ≤ ε / (&2 * b + &2)",
					Derive(func(q *Argument) {
						x := q.FixAs[Real]("x")
						within := q.Assume()
						q.Show(
							"(x, v) and (x, t) lie in the triangle, within d in each coordinate",
							ByArith(within, given, parts[0], parts[1].At(x, v, x, t)))
					}))
				integrable := p.Have(
					"both rows have their integrals over [0, y]",
					"real_has_integral(λx:real. h(x, v), &0, y, real_integral(λx:real. h(x, v), &0, y)) ∧ "+
						"real_has_integral(λx:real. h(x, t), &0, y, real_integral(λx:real. h(x, t), &0, y))",
					ByArith(
						given,
						rows.At(v),
						rows.At(t),
						At(real_integral.SubintervalHasIntegral, rowV, zero, lengthV, zero, y),
						At(real_integral.SubintervalHasIntegral, rowT, zero, p.TermAs[Real]("b - t"), zero, y)))
				integralsClose := p.Have(
					"so their integrals over [0, y] are within η·y",
					"|real_integral(λx:real. h(x, v), &0, y) - real_integral(λx:real. h(x, t), &0, y)| ≤ "+
						"ε / (&2 * b + &2) * (y - &0)",
					By(
						rowsClose,
						integrable,
						real_integral.HasIntegralSub.At(
							rowV,
							rowT,
							zero,
							y,
							p.TermAs[Real]("real_integral(λx:real. h(x, v), &0, y)"),
							p.TermAs[Real]("real_integral(λx:real. h(x, t), &0, y)")),
						real_integral.HasIntegralBound.At(
							p.TermAs[Fun[Real, Real]]("λx:real. h(x, v) - h(x, t)"),
							zero,
							y,
							p.TermAs[Real]("real_integral(λx:real. h(x, v), &0, y) - real_integral(λx:real. h(x, t), &0, y)"),
							η)))
				stripSmall := p.Have(
					"the strip is short: B·(z − y) < ε/2",
					"B * (z - y) < ε / &2",
					ByArith(boundNonneg, positive, given))
				changeSmall := p.Have(
					"and η·y ≤ η·b < ε/2",
					"ε / (&2 * b + &2) * (y - &0) < ε / &2",
					ByArith(nonnegative, positive, given))
				p.Show(
					"ε/2 + ε/2",
					ByArith(split, integralsClose, strip, stripSmall, changeSmall))
			}))
		arg.Take(arg.TermAs[Real]("min(d, ε / (&2 * B + &2))"))
		within := arg.Have(
			"within that radius, whichever of s and u is smaller",
			Statement{
				Binders: "∀s t u v:real.",
				Hypotheses: []string{
					"&0 ≤ s",
					"&0 ≤ t",
					"s + t ≤ b",
					"&0 ≤ u",
					"&0 ≤ v",
					"u + v ≤ b",
					"|s - u| < min(d, ε / (&2 * B + &2))",
					"|t - v| < min(d, ε / (&2 * B + &2))",
				},
				Conclusion: "|real_integral(λx:real. h(x, t), &0, s) - real_integral(λx:real. h(x, v), &0, u)| < ε",
			},
			Derive(func(p *Argument) {
				s := p.FixAs[Real]("s")
				t := p.FixAs[Real]("t")
				u := p.FixAs[Real]("u")
				v := p.FixAs[Real]("v")
				given := p.Assume()
				p.Show(
					"the estimate from the smaller of s and u",
					ByArith(given, ordered.At(s, t, u, v), ordered.At(u, v, s, t)))
			}))
		arg.Show(
			"the radius is positive and serves",
			ByArith(within, boundNonneg, parts[0], positive))
	}),
})}

// TriangleLevels — the integral over the triangle s, t ≥ 0, s + t ≤ b of a
// function h bounded and uniformly continuous there is the integral over
// r ∈ [0, b] of its integrals along the levels s + t = r: with A(r) the
// integral over the triangle of size r and C(r) the one along its hypotenuse,
// each short increment of A is C at any point between times the length, up to
// η times it (triangleIncrement), so A(b) − A(0) is the integral of C
// (real_integral.IncrementIntegral), A(0) being an integral over a point.
var TriangleLevels = triangleLevelsThm{family.Add(registry.ProofEntry{
	Name: "TriangleLevels",
	Key:  "prop_779c3573f32ae0cb",
	Build: family.Sections(Statement{
		Binders: "∀b:real. ∀h:(real → real → real).",
		Hypotheses: []string{
			"&0 ≤ b",
			"∃B:real. ∀s t:real. &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ⇒ |h(s, t)| ≤ B",
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀s t u v:real. " +
				"            &0 ≤ s ∧ " +
				"            &0 ≤ t ∧ " +
				"            s + t ≤ b ∧ " +
				"            &0 ≤ u ∧ " +
				"            &0 ≤ v ∧ " +
				"            u + v ≤ b ∧ " +
				"            |s - u| < δ ∧ " +
				"            |t - v| < δ ⇒ " +
				"            |h(s, t) - h(u, v)| < ε)",
		},
		Conclusion: "real_has_integral(λr:real. real_integral(«diagonal»(h, r), &0, r), " +
			"    &0, " +
			"    b, " +
			"    real_integral(«inner»(h, b), &0, b))",
		Abbrev: Abbrev{
			{Name: "inner", Text: "λh:(real → real → real). λr t:real. " +
				"    real_integral(λs:real. h(s, t), &0, r - t)"},
			{Name: "diagonal", Text: "λh:(real → real → real). λr t:real. h(r - t, t)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		increment := triangleIncrement(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			b *Expr[Real],
			h *Arrow2[Real, Real, Real],
			nonnegative, bounded, uniform Fact,
		) {
			zero := a.TermAs[Real]("&0")
			increments := a.Have(
				"each short increment of the triangle integral is the "+
					"hypotenuse integral times the length, up to η times it",
				Statement{
					Binders: "∀η:real.",
					Hypotheses: []string{
						"&0 < η",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    (∀x c y:real. " +
						"        &0 ≤ x ∧ x ≤ c ∧ c ≤ y ∧ y ≤ b ∧ y - x < δ ⇒ " +
						"        |real_integral(«inner»(h, y), &0, y) - " +
						"            real_integral(«inner»(h, x), &0, x) - " +
						"            real_integral(«diagonal»(h, c), &0, c) * (y - x)| ≤ " +
						"        η * (y - x))",
				},
				a.ForEach(func(η *Expr[Real]) Action {
					return By(nonnegative, bounded, uniform, At(increment, b, h, η))
				}))
			levels := a.Have(
				"so the hypotenuse integrals integrate to the triangle integral at b less the one at 0",
				"real_has_integral(λr:real. real_integral(«diagonal»(h, r), &0, r), "+
					"    &0, "+
					"    b, "+
					"    real_integral(«inner»(h, b), &0, b) - real_integral(«inner»(h, &0), &0, &0))",
				By(
					nonnegative,
					increments,
					At(
						real_integral.IncrementIntegral,
						a.TermAs[Fun[Real, Real]]("λr:real. real_integral(«inner»(h, r), &0, r)"),
						a.TermAs[Fun[Real, Real]]("λr:real. real_integral(«diagonal»(h, r), &0, r)"),
						zero,
						b)))
			a.Show(
				"the triangle of size 0 is a point",
				ByArith(
					levels,
					At(real_integral.IntegralOverPoint, a.TermAs[Fun[Real, Real]]("«inner»(h, &0)"), zero)))
		})
	}),
})}

// triangleIncrement — for 0 ≤ x ≤ c ≤ y ≤ b close enough, the triangle
// integral A(y) is A(x) plus (y − x)·C(c) up to η·(y − x). A(y) is the
// integral over [0, x] of the inner integrals up to y − t plus the one over
// [x, y], at most B·(y − x)² by the bound; over [0, x] the inner integrals up
// to y − t exceed those up to x − t by the integral over [x − t, y − t], which
// is h(c − t, t)·(y − x) up to η₁·(y − x) by uniform continuity; and C(c) is
// the integral of h(c − t, t) over [0, x] plus a piece over [x, c] at most
// B·(c − x).
func triangleIncrement(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀b:real. ∀h:(real → real → real). ∀η:real.",
		Hypotheses: []string{
			"&0 ≤ b",
			"∃B:real. ∀s t:real. &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ⇒ |h(s, t)| ≤ B",
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀s t u v:real. " +
				"            &0 ≤ s ∧ " +
				"            &0 ≤ t ∧ " +
				"            s + t ≤ b ∧ " +
				"            &0 ≤ u ∧ " +
				"            &0 ≤ v ∧ " +
				"            u + v ≤ b ∧ " +
				"            |s - u| < δ ∧ " +
				"            |t - v| < δ ⇒ " +
				"            |h(s, t) - h(u, v)| < ε)",
			"&0 < η",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀x c y:real. " +
			"        &0 ≤ x ∧ x ≤ c ∧ c ≤ y ∧ y ≤ b ∧ y - x < δ ⇒ " +
			"        |real_integral(«inner»(h, y), &0, y) - " +
			"            real_integral(«inner»(h, x), &0, x) - " +
			"            real_integral(«diagonal»(h, c), &0, c) * (y - x)| ≤ " +
			"        η * (y - x))",
	}, func(
		arg *Argument,
		b *Expr[Real],
		h *Arrow2[Real, Real, Real],
		nonnegative, bounded, uniform Fact,
		η *Expr[Real],
		positive Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		slices := arg.Conjuncts(
			GroupPremises(uniform, At(TriangleSlices, b, h)),
			"each row s ↦ h(s, t) is continuous",
			"each diagonal t ↦ h(r − t, t) is continuous")
		integratedOut := arg.Have(
			"h integrated out, (s, t) ↦ ∫_0^s h(x, t) dx, is uniformly continuous on the triangle",
			Statement{
				Binders: "∀ε:real.",
				Hypotheses: []string{
					"&0 < ε",
				},
				Conclusion: "∃δ:real. " +
					"    &0 < δ ∧ " +
					"    (∀s t u v:real. " +
					"        &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ∧ &0 ≤ u ∧ &0 ≤ v ∧ u + v ≤ b ∧ |s - u| < δ ∧ |t - v| < δ ⇒ " +
					"        |real_integral(λx:real. h(x, t), &0, s) - real_integral(λx:real. h(x, v), &0, u)| < ε)",
			},
			arg.ForEach(func(ε *Expr[Real]) Action {
				return By(nonnegative, bounded, uniform, At(SliceIntegralUniform, b, h, ε))
			}))
		inner := arg.Have(
			"so its diagonals, the inner integrals t ↦ ∫_0^(r − t) h(s, t) ds, are continuous",
			"∀r:real. &0 ≤ r ∧ r ≤ b ⇒ real_continuous_on(⟦&0, r⟧, «inner»(h, r))",
			By(
				integratedOut,
				At(
					TriangleSlices,
					b,
					arg.TermAs[Fun2[Real, Real, Real]]("λs t:real. real_integral(λx:real. h(x, t), &0, s)"))))
		B, bound := arg.UnpackAs[Real](bounded, "B")
		boundNonneg := arg.Have(
			"B is nonnegative, bounding |h(0, 0)|",
			"&0 ≤ B",
			ByArith(nonnegative, bound.At(zero, zero)))
		η1 := arg.TermAs[Real]("η / (&2 * b + &2)")
		η1Positive := arg.Have(
			"η₁ = η/(2b + 2) is positive",
			"&0 < η / (&2 * b + &2)",
			ByArith(nonnegative, positive))
		_, close := arg.UnpackAs[Real](GroupPremises(η1Positive, uniform.At(η1)), "d")
		parts := arg.Conjuncts(
			close,
			"d is positive",
			"within d in each coordinate h moves by less than η₁")
		arg.Take(arg.TermAs[Real]("min(d, η / (&4 * B + &4))"))
		within := arg.Have(
			"closer than d and than η/(4B + 4), the increment is (y "+
				"− x) times the hypotenuse integral at c, up to η·(y − x)",
			Statement{
				Binders: "∀x c y:real.",
				Hypotheses: []string{
					"&0 ≤ x",
					"x ≤ c",
					"c ≤ y",
					"y ≤ b",
					"y - x < min(d, η / (&4 * B + &4))",
				},
				Conclusion: "|real_integral(«inner»(h, y), &0, y) - " +
					"    real_integral(«inner»(h, x), &0, x) - " +
					"    real_integral(«diagonal»(h, c), &0, c) * (y - x)| ≤ " +
					"η * (y - x)",
			},
			Derive(func(p *Argument) {
				x := p.FixAs[Real]("x")
				c := p.FixAs[Real]("c")
				y := p.FixAs[Real]("y")
				given := p.Assume()
				innerY := p.TermAs[Fun[Real, Real]]("«inner»(h, y)")
				innerX := p.TermAs[Fun[Real, Real]]("«inner»(h, x)")
				diagonalC := p.TermAs[Fun[Real, Real]]("«diagonal»(h, c)")
				split := p.Have(
					"the triangle integral at y splits at x",
					"real_integral(«inner»(h, y), &0, x) + real_integral(«inner»(h, y), x, y) = "+
						"real_integral(«inner»(h, y), &0, y)",
					ByArith(given, inner.At(y), real_integral.IntegralAdditive.At(innerY, zero, y, zero, x, y)))
				innerSmall := p.Have(
					"for t ∈ [x, y] the inner integral up to y − t is at most B·(y − x)",
					"∀t:real. x ≤ t ∧ t ≤ y ⇒ |real_integral(λs:real. h(s, t), &0, y - t)| ≤ B * (y - x)",
					Derive(func(q *Argument) {
						t := q.FixAs[Real]("t")
						within := q.Assume()
						row := q.TermAs[Fun[Real, Real]]("λs:real. h(s, t)")
						top := q.TermAs[Real]("y - t")
						onRow := q.Have(
							"on [0, y − t] the row at t is bounded by B",
							"∀s:real. &0 ≤ s ∧ s ≤ y - t ⇒ |h(s, t)| ≤ B",
							Derive(func(w *Argument) {
								s := w.FixAs[Real]("s")
								on := w.Assume()
								w.Show(
									"(s, t) lies in the triangle",
									ByArith(on, within, given, bound.At(s, t)))
							}))
						rowIntegrable := q.Have(
							"the row has its integral over [0, y − t]",
							"real_has_integral(λs:real. h(s, t), &0, y - t, real_integral(λs:real. h(s, t), &0, y - t))",
							ByArith(
								within,
								given,
								slices[0].At(t),
								At(real_integral.SubintervalHasIntegral, row, zero, q.TermAs[Real]("b - t"), zero, top)))
						rowBound := q.Have(
							"so the inner integral is at most B·(y − t)",
							"|real_integral(λs:real. h(s, t), &0, y - t)| ≤ B * (y - t - &0)",
							By(
								onRow,
								rowIntegrable,
								real_integral.HasIntegralBound.At(
									row,
									zero,
									top,
									q.TermAs[Real]("real_integral(λs:real. h(s, t), &0, y - t)"),
									B)))
						q.Show(
							"and y − t ≤ y − x",
							ByArith(rowBound, within, boundNonneg))
					}))
				corner := p.TermAs[Real]("real_integral(«inner»(h, y), x, y)")
				cornerIntegrable := p.Have(
					"the inner integrals up to y − t have their integral over [x, y]",
					"real_has_integral(«inner»(h, y), x, y, real_integral(«inner»(h, y), x, y))",
					ByArith(given, inner.At(y), At(real_integral.SubintervalHasIntegral, innerY, zero, y, x, y)))
				cornerSmall := p.Have(
					"so the corner over [x, y] is at most B·(y − x)²",
					"|real_integral(«inner»(h, y), x, y)| ≤ B * (y - x) * (y - x)",
					By(
						innerSmall,
						cornerIntegrable,
						real_integral.HasIntegralBound.At(innerY, x, y, corner, p.TermAs[Real]("B * (y - x)"))))
				strips := p.Have(
					"for t ∈ [0, x] the inner integral grows from x − "+
						"t to y − t by h(c − t, t)·(y − x), up to η₁·(y − x)",
					Statement{
						Binders: "∀t:real.",
						Hypotheses: []string{
							"&0 ≤ t",
							"t ≤ x",
						},
						Conclusion: "|real_integral(λs:real. h(s, t), &0, y - t) - " +
							"    real_integral(λs:real. h(s, t), &0, x - t) - " +
							"    (y - x) * h(c - t, t)| ≤ " +
							"η / (&2 * b + &2) * (y - x)",
					},
					Derive(func(q *Argument) {
						t := q.FixAs[Real]("t")
						within := q.Assume()
						row := q.TermAs[Fun[Real, Real]]("λs:real. h(s, t)")
						lower := q.TermAs[Real]("x - t")
						upper := q.TermAs[Real]("y - t")
						grow := q.Have(
							"the row's integral up to y − t is the one up to x − t plus the strip [x − t, y − t]",
							"real_integral(λs:real. h(s, t), &0, x - t) + real_integral(λs:real. h(s, t), x - t, y - t) = "+
								"real_integral(λs:real. h(s, t), &0, y - t)",
							ByArith(
								within,
								given,
								slices[0].At(t),
								real_integral.IntegralAdditive.At(row, zero, q.TermAs[Real]("b - t"), zero, lower, upper)))
						nearCorner := q.Have(
							"on that strip h is within η₁ of h(c − t, t), s being within y − x < d of c − t",
							"∀s:real. x - t ≤ s ∧ s ≤ y - t ⇒ |h(s, t) - h(c - t, t)| ≤ η / (&2 * b + &2)",
							Derive(func(w *Argument) {
								s := w.FixAs[Real]("s")
								on := w.Assume()
								w.Show(
									"(s, t) and (c − t, t) lie in the triangle",
									ByArith(on, within, given, parts[1].At(s, t, w.TermAs[Real]("c - t"), t)))
							}))
						stripIntegrable := q.Have(
							"the row has its integral over the strip",
							"real_has_integral(λs:real. h(s, t), x - t, y - t, real_integral(λs:real. h(s, t), x - t, y - t))",
							ByArith(
								within,
								given,
								slices[0].At(t),
								At(real_integral.SubintervalHasIntegral, row, zero, q.TermAs[Real]("b - t"), lower, upper)))
						nearConstant := q.Have(
							"so the strip integral is h(c − t, t) times its length up to η₁ times it",
							"|real_integral(λs:real. h(s, t), x - t, y - t) - h(c - t, t) * (y - t - (x - t))| ≤ "+
								"η / (&2 * b + &2) * (y - t - (x - t))",
							By(
								nearCorner,
								stripIntegrable,
								real_integral.HasIntegralNearConstant.At(
									row,
									lower,
									upper,
									q.TermAs[Real]("real_integral(λs:real. h(s, t), x - t, y - t)"),
									q.TermAs[Real]("h(c - t, t)"),
									η1)))
						q.Show(
							"the strip is the growth",
							ByArith(nearConstant, grow))
					}))
				startIntegrable := p.Have(
					"over [0, x] the inner integrals up to y − t and up "+
						"to x − t, and the diagonal at c, have their integrals",
					"real_has_integral(«inner»(h, y), &0, x, real_integral(«inner»(h, y), &0, x)) ∧ "+
						"real_has_integral(«inner»(h, x), &0, x, real_integral(«inner»(h, x), &0, x)) ∧ "+
						"real_has_integral(«diagonal»(h, c), &0, x, real_integral(«diagonal»(h, c), &0, x))",
					ByArith(
						given,
						inner.At(y),
						inner.At(x),
						slices[1].At(c),
						At(real_integral.SubintervalHasIntegral, innerY, zero, y, zero, x),
						At(real_integral.SubintervalHasIntegral, innerX, zero, x, zero, x),
						At(real_integral.SubintervalHasIntegral, diagonalC, zero, c, zero, x)))
				integrals := p.Conjuncts(
					startIntegrable,
					"the inner integrals up to y − t over [0, x]",
					"the inner integrals up to x − t over [0, x]",
					"the diagonal at c over [0, x]")
				startY := p.TermAs[Real]("real_integral(«inner»(h, y), &0, x)")
				startX := p.TermAs[Real]("real_integral(«inner»(h, x), &0, x)")
				startC := p.TermAs[Real]("real_integral(«diagonal»(h, c), &0, x)")
				growth := p.Have(
					"the difference of the inner integrals has its integral over [0, x]",
					"real_has_integral(λt:real. "+
						"        real_integral(λs:real. h(s, t), &0, y - t) - "+
						"        real_integral(λs:real. h(s, t), &0, x - t), "+
						"    &0, "+
						"    x, "+
						"    real_integral(«inner»(h, y), &0, x) - real_integral(«inner»(h, x), &0, x))",
					By(
						integrals[0],
						integrals[1],
						real_integral.HasIntegralSub.At(innerY, innerX, zero, x, startY, startX)))
				deviation := p.TermAs[Fun[Real, Real]]("λt:real. " +
					"    real_integral(λs:real. h(s, t), &0, y - t) - " +
					"    real_integral(λs:real. h(s, t), &0, x - t) - " +
					"    (y - x) * h(c - t, t)")
				deviationIntegrable := p.Have(
					"and so has its deviation from (y − x)·h(c − t, t)",
					"real_has_integral(λt:real. "+
						"        real_integral(λs:real. h(s, t), &0, y - t) - "+
						"        real_integral(λs:real. h(s, t), &0, x - t) - "+
						"        (y - x) * h(c - t, t), "+
						"    &0, "+
						"    x, "+
						"    real_integral(«inner»(h, y), &0, x) - "+
						"    real_integral(«inner»(h, x), &0, x) - "+
						"    (y - x) * real_integral(«diagonal»(h, c), &0, x))",
					By(
						growth,
						integrals[2],
						real_integral.HasIntegralScale.At(diagonalC, zero, x, startC, p.TermAs[Real]("y - x")),
						real_integral.HasIntegralSub.At(
							p.TermAs[Fun[Real, Real]]("λt:real. "+
								"    real_integral(λs:real. h(s, t), &0, y - t) - real_integral(λs:real. h(s, t), &0, x - t)"),
							p.TermAs[Fun[Real, Real]]("λt:real. (y - x) * h(c - t, t)"),
							zero,
							x,
							p.TermAs[Real]("real_integral(«inner»(h, y), &0, x) - real_integral(«inner»(h, x), &0, x)"),
							p.TermAs[Real]("(y - x) * real_integral(«diagonal»(h, c), &0, x)"))))
				bulk := p.Have(
					"so over [0, x] the growth is (y − x)·∫_0^x h(c − t, t) dt up to η₁·(y − x)·x",
					"|real_integral(«inner»(h, y), &0, x) - "+
						"    real_integral(«inner»(h, x), &0, x) - "+
						"    (y - x) * real_integral(«diagonal»(h, c), &0, x)| ≤ "+
						"η / (&2 * b + &2) * (y - x) * (x - &0)",
					By(
						strips,
						deviationIntegrable,
						real_integral.HasIntegralBound.At(
							deviation,
							zero,
							x,
							p.TermAs[Real]("real_integral(«inner»(h, y), &0, x) - "+
								"real_integral(«inner»(h, x), &0, x) - "+
								"(y - x) * real_integral(«diagonal»(h, c), &0, x)"),
							p.TermAs[Real]("η / (&2 * b + &2) * (y - x)"))))
				hypotenuse := p.Have(
					"the hypotenuse integral at c splits at x",
					"real_integral(«diagonal»(h, c), &0, x) + real_integral(«diagonal»(h, c), x, c) = "+
						"real_integral(«diagonal»(h, c), &0, c)",
					ByArith(given, slices[1].At(c), real_integral.IntegralAdditive.At(diagonalC, zero, c, zero, x, c)))
				onTail := p.Have(
					"on [x, c] the diagonal at c is bounded by B",
					"∀t:real. x ≤ t ∧ t ≤ c ⇒ |h(c - t, t)| ≤ B",
					Derive(func(q *Argument) {
						t := q.FixAs[Real]("t")
						on := q.Assume()
						q.Show(
							"(c − t, t) lies in the triangle",
							ByArith(on, given, bound.At(q.TermAs[Real]("c - t"), t)))
					}))
				tail := p.TermAs[Real]("real_integral(«diagonal»(h, c), x, c)")
				tailIntegrable := p.Have(
					"the diagonal at c has its integral over [x, c]",
					"real_has_integral(«diagonal»(h, c), x, c, real_integral(«diagonal»(h, c), x, c))",
					ByArith(given, slices[1].At(c), At(real_integral.SubintervalHasIntegral, diagonalC, zero, c, x, c)))
				tailBound := p.Have(
					"so the piece over [x, c] is at most B·(c − x)",
					"|real_integral(«diagonal»(h, c), x, c)| ≤ B * (c - x)",
					By(onTail, tailIntegrable, real_integral.HasIntegralBound.At(diagonalC, x, c, tail, B)))
				tailWithin := p.Have(
					"which is at most B·(y − x)",
					"|real_integral(«diagonal»(h, c), x, c)| ≤ B * (y - x)",
					ByArith(tailBound, boundNonneg, given))
				tailScaled := p.Have(
					"(y − x) times it is at most B·(y − x)²",
					"|(y - x) * real_integral(«diagonal»(h, c), x, c)| ≤ B * (y - x) * (y - x)",
					ByArith(
						given,
						tailWithin,
						real_order_ring.LessEqMulLeft.At(
							p.TermAs[Real]("y - x"),
							p.TermAs[Real]("|real_integral(«diagonal»(h, c), x, c)|"),
							p.TermAs[Real]("B * (y - x)"))))
				identity := p.Have(
					"the increment is the corner, plus the deviation "+
						"over [0, x], less (y − x) times the piece over [x, c]",
					"real_integral(«inner»(h, y), &0, y) - "+
						"real_integral(«inner»(h, x), &0, x) - "+
						"real_integral(«diagonal»(h, c), &0, c) * (y - x) = "+
						"real_integral(«inner»(h, y), x, y) + "+
						"(real_integral(«inner»(h, y), &0, x) - "+
						"    real_integral(«inner»(h, x), &0, x) - "+
						"    (y - x) * real_integral(«diagonal»(h, c), &0, x)) - "+
						"(y - x) * real_integral(«diagonal»(h, c), x, c)",
					ByArith(split, Scaled(p.TermAs[Real]("y - x"), hypotenuse)))
				triangle := p.Have(
					"the triangle inequality on the three terms",
					"|real_integral(«inner»(h, y), x, y) + "+
						"    (real_integral(«inner»(h, y), &0, x) - "+
						"        real_integral(«inner»(h, x), &0, x) - "+
						"        (y - x) * real_integral(«diagonal»(h, c), &0, x)) - "+
						"    (y - x) * real_integral(«diagonal»(h, c), x, c)| ≤ "+
						"|real_integral(«inner»(h, y), x, y)| + "+
						"|real_integral(«inner»(h, y), &0, x) - "+
						"    real_integral(«inner»(h, x), &0, x) - "+
						"    (y - x) * real_integral(«diagonal»(h, c), &0, x)| + "+
						"|(y - x) * real_integral(«diagonal»(h, c), x, c)|",
					ByArith())
				cornerTerm := p.Have(
					"B·(y − x) ≤ η/4, the step being shorter than η/(4B + 4)",
					"B * (y - x) ≤ η / &4",
					ByArith(boundNonneg, positive, given))
				squareSmall := p.Have(
					"so B·(y − x)² ≤ η/4·(y − x)",
					"B * (y - x) * (y - x) ≤ η / &4 * (y - x)",
					ByArith(
						cornerTerm,
						given,
						real_order_ring.LessEqMulRight.At(
							p.TermAs[Real]("B * (y - x)"), p.TermAs[Real]("η / &4"), p.TermAs[Real]("y - x"))))
				spanTerm := p.Have(
					"η₁·x ≤ η₁·b < η/2",
					"η / (&2 * b + &2) * x ≤ η / &2",
					ByArith(nonnegative, positive, given))
				bulkSmall := p.Have(
					"so η₁·(y − x)·x ≤ η/2·(y − x)",
					"η / (&2 * b + &2) * (y - x) * (x - &0) ≤ η / &2 * (y - x)",
					ByArith(
						spanTerm,
						given,
						real_order_ring.LessEqMulRight.At(
							p.TermAs[Real]("η / (&2 * b + &2) * x"),
							p.TermAs[Real]("η / &2"),
							p.TermAs[Real]("y - x"))))
				p.Show(
					"η/4 + η/2 + η/4",
					identity.Rw(),
					ByArith(triangle, cornerSmall, bulk, tailScaled, squareSmall, bulkSmall))
			}))
		arg.Show(
			"the radius is positive and serves",
			ByArith(within, boundNonneg, parts[0], positive))
	})
}

// TriangleSymmetry — Fubini's theorem on the triangle s, t ≥ 0, s + t ≤ b: for
// h bounded and uniformly continuous there, integrating s innermost or t
// innermost gives the same iterated integral. Both are integrals of their level
// integrals (TriangleLevels), the second for the transpose h(t, s); its level
// integral ∫_0^r h(t, r − t) dt is ∫_0^r h(r − t, t) dt by reflecting [0, r]
// (real_integral.IntegralReflection), so the two integrate one function over
// [0, b].
var TriangleSymmetry = triangleSymmetryThm{family.Add(registry.ProofEntry{
	Name: "TriangleSymmetry",
	Key:  "prop_985ff00ec6b8aa2d",
	Build: family.Theorem(Statement{
		Binders: "∀b:real. ∀h:(real → real → real).",
		Hypotheses: []string{
			"&0 ≤ b",
			"∃B:real. ∀s t:real. &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ⇒ |h(s, t)| ≤ B",
			"∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃δ:real. " +
				"        &0 < δ ∧ " +
				"        (∀s t u v:real. " +
				"            &0 ≤ s ∧ " +
				"            &0 ≤ t ∧ " +
				"            s + t ≤ b ∧ " +
				"            &0 ≤ u ∧ " +
				"            &0 ≤ v ∧ " +
				"            u + v ≤ b ∧ " +
				"            |s - u| < δ ∧ " +
				"            |t - v| < δ ⇒ " +
				"            |h(s, t) - h(u, v)| < ε)",
		},
		Conclusion: "real_integral(λt:real. real_integral(λs:real. h(s, t), &0, b - t), &0, b) = " +
			"real_integral(λs:real. real_integral(λt:real. h(s, t), &0, b - s), &0, b)",
	}, func(
		arg *Argument,
		b *Expr[Real],
		h *Arrow2[Real, Real, Real],
		nonnegative, bounded, uniform Fact,
	) {
		zero := arg.TermAs[Real]("&0")
		transpose := arg.TermAs[Fun2[Real, Real, Real]]("λs t:real. h(t, s)")
		transposeBounded := arg.Have(
			"the transpose h(t, s) is bounded on the triangle by the same B",
			"∃B:real. ∀s t:real. &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ⇒ |h(t, s)| ≤ B",
			Derive(func(p *Argument) {
				B, bound := p.UnpackAs[Real](bounded, "B")
				p.Take(B)
				s := p.FixAs[Real]("s")
				t := p.FixAs[Real]("t")
				inside := p.Assume()
				p.Show(
					"(t, s) lies in the triangle",
					ByArith(inside, bound.At(t, s)))
			}))
		transposeUniform := arg.Have(
			"and uniformly continuous there with the same δ",
			Statement{
				Binders: "∀ε:real.",
				Hypotheses: []string{
					"&0 < ε",
				},
				Conclusion: "∃δ:real. " +
					"    &0 < δ ∧ " +
					"    (∀s t u v:real. " +
					"        &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ b ∧ &0 ≤ u ∧ &0 ≤ v ∧ u + v ≤ b ∧ |s - u| < δ ∧ |t - v| < δ ⇒ " +
					"        |h(t, s) - h(v, u)| < ε)",
			},
			Derive(func(p *Argument) {
				ε := p.FixAs[Real]("ε")
				positive := p.Assume()
				d, close := p.UnpackAs[Real](GroupPremises(positive, uniform.At(ε)), "δ")
				parts := p.Conjuncts(
					close,
					"δ is positive",
					"within δ in each coordinate h moves by less than ε")
				p.Take(d)
				within := p.Have(
					"exchanging the coordinates exchanges the two distances",
					Statement{
						Binders: "∀s t u v:real.",
						Hypotheses: []string{
							"&0 ≤ s",
							"&0 ≤ t",
							"s + t ≤ b",
							"&0 ≤ u",
							"&0 ≤ v",
							"u + v ≤ b",
							"|s - u| < δ",
							"|t - v| < δ",
						},
						Conclusion: "|h(t, s) - h(v, u)| < ε",
					},
					Derive(func(q *Argument) {
						s := q.FixAs[Real]("s")
						t := q.FixAs[Real]("t")
						u := q.FixAs[Real]("u")
						v := q.FixAs[Real]("v")
						given := q.Assume()
						q.Show(
							"(t, s) and (v, u) lie in the triangle",
							ByArith(given, parts[1].At(t, s, v, u)))
					}))
				p.Show(
					"δ serves",
					By(parts[0], within))
			}))
		reflection := arg.Have(
			"the transpose's level integral is h's, reflected",
			Statement{
				Binders: "∀r:real.",
				Hypotheses: []string{
					"&0 ≤ r",
					"r ≤ b",
				},
				Conclusion: "real_integral(λt:real. h(t, r - t), &0, r) = " +
					"real_integral(λt:real. h(r - t, t), &0, r)",
			},
			Derive(func(p *Argument) {
				r := p.FixAs[Real]("r")
				level := p.Assume()
				diagonal := p.TermAs[Fun[Real, Real]]("λt:real. h(t, r - t)")
				continuous := p.Have(
					"t ↦ h(t, r − t) is continuous on [0, r], a diagonal of the transpose",
					"real_continuous_on(⟦&0, r⟧, λt:real. h(t, r - t))",
					By(level, transposeUniform, At(TriangleSlices, b, transpose)))
				reflected := p.Have(
					"reflecting [0, r] turns it into t ↦ h(r − t, r − (r − t))",
					"real_integral(λt:real. h(r - t, r - (r - t)), &0, r) = real_integral(λt:real. h(t, r - t), &0, r)",
					By(level, continuous, At(real_integral.IntegralReflection, diagonal, r)))
				agree := p.Have(
					"and r − (r − t) is t",
					"∀x:real. min(&0, r) ≤ x ∧ x ≤ max(&0, r) ⇒ h(r - x, r - (r - x)) = h(r - x, x)",
					ByArith())
				p.Show(
					"so the two level integrals agree",
					By(
						agree,
						reflected,
						real_integral.IntegralCongruence.At(
							p.TermAs[Fun[Real, Real]]("λt:real. h(r - t, r - (r - t))"),
							p.TermAs[Fun[Real, Real]]("λt:real. h(r - t, t)"),
							zero,
							r)))
			}))
		levels := arg.Have(
			"integrating s innermost is integrating the level integrals of h",
			"real_has_integral(λr:real. real_integral(λt:real. h(r - t, t), &0, r), "+
				"    &0, "+
				"    b, "+
				"    real_integral(λt:real. real_integral(λs:real. h(s, t), &0, b - t), &0, b))",
			By(nonnegative, bounded, uniform, At(TriangleLevels, b, h)))
		transposeLevels := arg.Have(
			"integrating t innermost is integrating the level integrals of the transpose",
			"real_has_integral(λr:real. real_integral(λt:real. h(t, r - t), &0, r), "+
				"    &0, "+
				"    b, "+
				"    real_integral(λs:real. real_integral(λt:real. h(s, t), &0, b - s), &0, b))",
			By(nonnegative, transposeBounded, transposeUniform, At(TriangleLevels, b, transpose)))
		diagonals := arg.TermAs[Fun[Real, Real]]("λr:real. real_integral(λt:real. h(r - t, t), &0, r)")
		tInnermost := arg.TermAs[Real](
			"real_integral(λs:real. real_integral(λt:real. h(s, t), &0, b - s), &0, b)")
		arg.Show(
			"one function has one integral over [0, b]",
			By(
				reflection,
				levels,
				transposeLevels,
				real_integral.HasIntegralCongruence.At(
					arg.TermAs[Fun[Real, Real]]("λr:real. real_integral(λt:real. h(t, r - t), &0, r)"),
					diagonals,
					zero,
					b,
					tInnermost),
				real_integral.HasIntegralUnique.At(
					diagonals,
					zero,
					b,
					arg.TermAs[Real]("real_integral(λt:real. real_integral(λs:real. h(s, t), &0, b - t), &0, b)"),
					tInnermost)))
	}),
})}

// IntegrateOutEverything — integrating out every coordinate, with no
// parameter left, is the integral over the reduced simplex: joined to the zero
// vector an m-vector is itself, and the empty sum is 0.
var IntegrateOutEverything = integrateOutEverythingThm{family.Add(registry.ProofEntry{
	Name: "IntegrateOutEverything",
	Key:  "prop_5a7cf2368d57e219",
	Build: family.Theorem(Statement{
		Binders:    "∀m:num. ∀R:real. ∀g:((num → real) → real).",
		Conclusion: "«Ψ»(g, m, 0, vec_zero) = «∫Δ»(m, R, g)",
		Abbrev: Abbrev{
			{Name: "Ψ", Text: "λg:((num → real) → real). λn l:num. λp:(num → real). " +
				"    «∫Δ»(n, R - Σ_{j<l} p(j), λx:(num → real). g(«join»(n, x, p)))"},
		},
	}, func(a *Argument, m *Expr[Nat], R *Expr[Real], g *Arrow[Fun[Nat, Real], Real]) {
		joined := a.Have(
			"joined to the zero vector, an m-vector is itself",
			"∀x:(num → real). vec⟨m⟩(x) ⇒ «join»(m, x, vec_zero) = x",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				vanishes := b.Unfolded(b.Assume(), vec_space.VecDef)
				b.Show(
					"below m the join reads x, and from m on both vanish",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"coordinatewise",
							ByArith(vanishes.At(i), vec_space.VecZeroDef))
					}))
			}))
		agree := a.Have(
			"the two integrands agree at every m-vector",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"vec⟨m⟩(x)",
				},
				Conclusion: "COND(x ∈ «Δ»(m, R - Σ_{j<0} vec_zero(j)), g(«join»(m, x, vec_zero)), &0) = " +
					"COND(x ∈ «Δ»(m, R), g(x), &0)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				isVec := b.Assume()
				b.Show(
					"the join is x, and the empty sum is 0",
					GroupPremises(isVec, joined.At(x)).Rw(),
					Simp(Fwd(real_sum.BelowClauses), Fwd(real_ring.SubRightZero)),
					Refl())
			}))
		a.Show(
			"so the integrals agree",
			By(agree, vec_integral.IntegralCongruence))
	}),
})}

// AdjacentSwapOut — exchanging the coordinates p and p + 1 of a function
// bounded and uniformly continuous on the reduced simplex of size R in ℝⁿ⁺ᵏ
// does not change the integral over the first n coordinates, p + 2 ≤ n, at
// any parameters q in the simplex in ℝᵏ. By induction on n, for every k at
// once: integrating out n + 1 coordinates at q integrates over t ∈ [0, R − Σ q]
// the integral over the first n at (t, q) (IntegrateOutStep), where the
// hypothesis at k + 1 applies when p + 2 ≤ n; when n = p + 1 the two
// coordinates p, p + 1 are the last two integrated, and their exchange is
// Fubini on the triangle (swapOnTriangle).
var AdjacentSwapOut = adjacentSwapOutThm{family.Add(registry.ProofEntry{
	Name: "AdjacentSwapOut",
	Key:  "prop_3f0efb2a0e87bd0d",
	Build: family.Sections(Statement{
		Binders: "∀n p k:num. ∀R:real. ∀G:((num → real) → real). ∀q:(num → real).",
		Hypotheses: []string{
			"p + 2 ≤ n",
			"«bounded»(n + k, R, G)",
			"«uniform»(n + k, R, G)",
			"q ∈ «Δ»(k, R)",
		},
		Conclusion: "«Ψ»(λx:(num → real). G(«swap»(p, x)), n, k, q) = «Ψ»(G, n, k, q)",
		Abbrev: Abbrev{
			{Name: "Ψ", Text: "λg:((num → real) → real). λn l:num. λp:(num → real). " +
				"    «∫Δ»(n, R - Σ_{j<l} p(j), λx:(num → real). g(«join»(n, x, p)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nested := nestedTwice(ctx)
		tame := triangleTame(ctx)
		triangle := swapOnTriangle(ctx, nested, tame)
		return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat]) {
			a.Induct(n)
			a.Base(
				"no pair of coordinates is integrated out over ℝ⁰",
				func(b *Argument) {
					b.FixAs[Nat]("p")
					b.FixAs[Nat]("k")
					b.FixAs[Real]("R")
					b.FixAs[Fun[Fun[Nat, Real], Real]]("G")
					b.FixAs[Fun[Nat, Real]]("q")
					given := b.Conjuncts(
						b.Assume(),
						"p + 2 ≤ 0",
						"G is bounded",
						"and uniformly continuous",
						"q lies in the simplex")
					b.Show(
						"p + 2 ≤ 0 is false",
						ByArith(given[0]))
				})
			a.Step(
				"integrating out n + 1 coordinates at q integrates over t those integrating out n at (t, q)",
				func(b *Argument, ih Fact) {
					type point = Fun[Nat, Real]
					p := b.FixAs[Nat]("p")
					k := b.FixAs[Nat]("k")
					R := b.FixAs[Real]("R")
					G := b.FixAs[Fun[point, Real]]("G")
					q := b.FixAs[point]("q")
					regroup := b.Have(
						"n + 1 + k is n + (k + 1)",
						"suc(n) + k = n + (k + 1)",
						ByArith())
					given := b.Conjuncts(
						b.Simplified(b.Assume(), Fwd(regroup)),
						"the pair lies below n + 1",
						"G is bounded on the simplex in ℝⁿ⁺ᵏ⁺¹",
						"and uniformly continuous there",
						"q lies in the simplex in ℝᵏ")
					next := b.TermAs[Nat]("k + 1")
					zero := b.TermAs[Real]("&0")
					top := b.TermAs[Real]("R - Σ_{j<k} q(j)")
					swapped := b.TermAs[Fun[point, Real]]("λx:(num → real). G(«swap»(p, x))")
					below := b.Have(
						"the pair lies below n + k + 1",
						"p + 1 < n + (k + 1)",
						ByArith(given[0]))
					swappedTame := b.Conjuncts(
						GroupPremises(
							below, given[1], given[2], At(SwapBoundedUniform, b.TermAs[Nat]("n + (k + 1)"), p, R, G)),
						"G after the exchange is bounded",
						"and uniformly continuous")
					continuousG := b.Have(
						"integrating out n coordinates of G at (t, q) is continuous in t",
						"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, λt:real. «Ψ»(G, n, k + 1, «cons»(t, q)))",
						By(
							given[3],
							given[1],
							given[2],
							At(IntegrateOut, n, next, R, G),
							At(FirstCoordinateIntegral, k, R, b.TermAs[Fun[point, Real]]("«Ψ»(G, n, k + 1)"))))
					continuousSwapped := b.Have(
						"and so is that of G after the exchange",
						"real_continuous_on(⟦&0, R - Σ_{j<k} q(j)⟧, "+
							"    λt:real. «Ψ»(λx:(num → real). G(«swap»(p, x)), n, k + 1, «cons»(t, q)))",
						By(
							given[3],
							swappedTame[0],
							swappedTame[1],
							At(IntegrateOut, n, next, R, swapped),
							At(
								FirstCoordinateIntegral,
								k,
								R,
								b.TermAs[Fun[point, Real]]("«Ψ»(λx:(num → real). G(«swap»(p, x)), n, k + 1)"))))
					outerG := b.Have(
						"for G, the integral over t of the integral over the first n coordinates",
						"«Ψ»(G, n + 1, k, q) = "+
							"real_integral(λt:real. «Ψ»(G, n, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))",
						By(given[3], continuousG, At(IntegrateOutStep, n, k, R, G, q)))
					outerSwapped := b.Have(
						"and for G after the exchange",
						"«Ψ»(λx:(num → real). G(«swap»(p, x)), n + 1, k, q) = "+
							"real_integral(λt:real. «Ψ»(λx:(num → real). G(«swap»(p, x)), n, k + 1, «cons»(t, q)), "+
							"    &0, "+
							"    R - Σ_{j<k} q(j))",
						By(given[3], continuousSwapped, At(IntegrateOutStep, n, k, R, swapped, q)))
					b.Cases(b.Term("p + 2 ≤ n"))
					b.When(
						"the pair lies among the first n coordinates: the hypothesis at k + 1, slice by slice",
						func(c *Argument, inner Fact) {
							slices := c.Have(
								"for t ∈ [0, R − Σ q] the exchange does not change the integral at (t, q)",
								Statement{
									Binders: "∀t:real.",
									Hypotheses: []string{
										"min(&0, R - Σ_{j<k} q(j)) ≤ t",
										"t ≤ max(&0, R - Σ_{j<k} q(j))",
									},
									Conclusion: "«Ψ»(λx:(num → real). G(«swap»(p, x)), n, k + 1, «cons»(t, q)) = " +
										"«Ψ»(G, n, k + 1, «cons»(t, q))",
								},
								Derive(func(d *Argument) {
									t := d.FixAs[Real]("t")
									within := d.Assume()
									nonnegative := d.Have(
										"R − Σ q is nonnegative",
										"&0 ≤ R - Σ_{j<k} q(j)",
										ByArith(
											given[3],
											real_sum.Nonneg.At(
												d.TermAs[Set[Nat]]("{j:num | j < k}"),
												d.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
									inside := d.Have(
										"(t, q) lies in the simplex in ℝᵏ⁺¹",
										"«cons»(t, q) ∈ «Δ»(k + 1, R)",
										ByArith(within, nonnegative, given[3], At(PrependInSimplex, k, R, q, t)))
									d.Show(
										"the hypothesis at (t, q)",
										By(inner, given[1], given[2], inside, ih.At(p, next, R, G, d.TermAs[point]("«cons»(t, q)"))))
								}))
							c.Show(
								"so the integrals over t agree",
								Simp(Fwd(nat_arith.Add1)),
								By(
									outerG,
									outerSwapped,
									slices,
									real_integral.IntegralCongruence.At(
										c.TermAs[Fun[Real, Real]]("λt:real. «Ψ»(λx:(num → real). G(«swap»(p, x)), n, k + 1, «cons»(t, q))"),
										c.TermAs[Fun[Real, Real]]("λt:real. «Ψ»(G, n, k + 1, «cons»(t, q))"),
										zero,
										top)))
						})
					b.Otherwise(
						"the pair is the last two coordinates integrated out, n being p + 1",
						func(c *Argument, last Fact) {
							pair := c.Have(
								"n is p + 1",
								"n = p + 1",
								ByArith(given[0], last))
							c.Do(Simp(Fwd(nat_arith.Add1)), pair.Rw())
							regrouped := c.Have(
								"p + 1 + (k + 1) is p + (k + 2)",
								"p + 1 + (k + 1) = p + (k + 1 + 1)",
								ByArith())
							c.Show(
								"the exchange of the last two is Fubini on the triangle",
								By(
									outerG,
									outerSwapped,
									c.Simplified(given[1], Fwd(regrouped)),
									c.Simplified(given[2], Fwd(regrouped)),
									given[3],
									At(triangle, p, k, R, G, q)))
						})
				})
		})
	}),
})}

// nestedTwice — integrating out p + 1 coordinates at (t, q) and then
// integrating over t is the iterated integral over the triangle of the
// function integrating out the first p coordinates at (s, t, q): each step is
// IntegrateOutStep, its integrand continuous by IntegrateOut and
// FirstCoordinateIntegral, and the size R − Σ (t, q) of the inner simplex is
// R − Σ q − t (PrependSum).
func nestedTwice(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p k:num. ∀R:real. ∀F:((num → real) → real). ∀q:(num → real).",
		Hypotheses: []string{
			"«bounded»(p + (k + 1 + 1), R, F)",
			"«uniform»(p + (k + 1 + 1), R, F)",
			"q ∈ «Δ»(k, R)",
		},
		Conclusion: "real_integral(λt:real. «Ψ»(F, p + 1, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j)) = " +
			"real_integral(λt:real. " +
			"        real_integral(λs:real. «Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))), " +
			"            &0, " +
			"            R - Σ_{j<k} q(j) - t), " +
			"    &0, " +
			"    R - Σ_{j<k} q(j))",
	}, func(
		a *Argument,
		p, k *Expr[Nat],
		R *Expr[Real],
		F *Arrow[Fun[Nat, Real], Real],
		q *Expr[Fun[Nat, Real]],
		bounded, uniformly, inside Fact,
	) {
		type point = Fun[Nat, Real]
		next := a.TermAs[Nat]("k + 1")
		zero := a.TermAs[Real]("&0")
		top := a.TermAs[Real]("R - Σ_{j<k} q(j)")
		inner := a.Conjuncts(
			GroupPremises(bounded, uniformly, At(IntegrateOut, p, a.TermAs[Nat]("k + 1 + 1"), R, F)),
			"integrating out the first p coordinates is bounded on the simplex in ℝᵏ⁺²",
			"and uniformly continuous there")
		slices := a.Have(
			"for t ∈ [0, R − Σ q], integrating out p + 1 coordinates "+
				"at (t, q) integrates over s the first p at (s, t, q)",
			Statement{
				Binders: "∀t:real.",
				Hypotheses: []string{
					"min(&0, R - Σ_{j<k} q(j)) ≤ t",
					"t ≤ max(&0, R - Σ_{j<k} q(j))",
				},
				Conclusion: "«Ψ»(F, p + 1, k + 1, «cons»(t, q)) = " +
					"real_integral(λs:real. «Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))), &0, R - Σ_{j<k} q(j) - t)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				within := b.Assume()
				nonnegative := b.Have(
					"R − Σ q is nonnegative",
					"&0 ≤ R - Σ_{j<k} q(j)",
					ByArith(
						inside,
						real_sum.Nonneg.At(
							b.TermAs[Set[Nat]]("{j:num | j < k}"), b.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
				consIn := b.Have(
					"(t, q) lies in the simplex in ℝᵏ⁺¹",
					"«cons»(t, q) ∈ «Δ»(k + 1, R)",
					ByArith(within, nonnegative, inside, At(PrependInSimplex, k, R, q, t)))
				size := b.Have(
					"the inner simplex has size R − Σ q − t",
					"R - Σ_{j<k + 1} «cons»(t, q, j) = R - Σ_{j<k} q(j) - t",
					ByArith(At(PrependSum, k, t, q)))
				cons := b.TermAs[point]("«cons»(t, q)")
				continuity := b.Have(
					"integrating out the first p coordinates at (s, t, q) is continuous in s",
					"real_continuous_on(⟦&0, R - Σ_{j<k + 1} «cons»(t, q, j)⟧, "+
						"    λs:real. «Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))))",
					By(
						consIn,
						inner[0],
						inner[1],
						At(FirstCoordinateIntegral, next, R, b.TermAs[Fun[point, Real]]("«Ψ»(F, p, k + 1 + 1)"))))
				b.Show(
					"the step of integrating out at (t, q)",
					By(consIn, continuity, size, At(IntegrateOutStep, p, next, R, F, cons)))
			}))
		a.Show(
			"so the integrals over t agree",
			By(
				slices,
				real_integral.IntegralCongruence.At(
					a.TermAs[Fun[Real, Real]]("λt:real. «Ψ»(F, p + 1, k + 1, «cons»(t, q))"),
					a.TermAs[Fun[Real, Real]]("λt:real. "+
						"    real_integral(λs:real. «Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))), "+
						"        &0, "+
						"        R - Σ_{j<k} q(j) - t)"),
					zero,
					top)))
	})
}

// triangleTame — the function integrating out the first p coordinates at
// (s, t, q) is bounded and uniformly continuous on the triangle s, t ≥ 0,
// s + t ≤ R − Σ q: there (s, t, q) lies in the simplex in ℝᵏ⁺² (PrependInSimplex
// twice), where that function is bounded and uniformly continuous
// (IntegrateOut), and two such points are within δ coordinatewise when s, t
// are.
func triangleTame(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p k:num. ∀R:real. ∀F:((num → real) → real). ∀q:(num → real).",
		Hypotheses: []string{
			"«bounded»(p + (k + 1 + 1), R, F)",
			"«uniform»(p + (k + 1 + 1), R, F)",
			"q ∈ «Δ»(k, R)",
		},
		Conclusion: "(∃B:real. ∀s t:real. " +
			"    &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ R - Σ_{j<k} q(j) ⇒ " +
			"    |«Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q)))| ≤ B) ∧ " +
			"(∀ε:real. " +
			"    &0 < ε ⇒ " +
			"    ∃δ:real. " +
			"        &0 < δ ∧ " +
			"        (∀s t u v:real. " +
			"            &0 ≤ s ∧ " +
			"            &0 ≤ t ∧ " +
			"            s + t ≤ R - Σ_{j<k} q(j) ∧ " +
			"            &0 ≤ u ∧ " +
			"            &0 ≤ v ∧ " +
			"            u + v ≤ R - Σ_{j<k} q(j) ∧ " +
			"            |s - u| < δ ∧ " +
			"            |t - v| < δ ⇒ " +
			"            |«Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))) - " +
			"                «Ψ»(F, p, k + 1 + 1, «cons»(u, «cons»(v, q)))| < " +
			"            ε))",
	}, func(
		a *Argument,
		p, k *Expr[Nat],
		R *Expr[Real],
		F *Arrow[Fun[Nat, Real], Real],
		q *Expr[Fun[Nat, Real]],
		bounded, uniformly, inside Fact,
	) {
		type point = Fun[Nat, Real]
		next := a.TermAs[Nat]("k + 1")
		inner := a.Conjuncts(
			GroupPremises(bounded, uniformly, At(IntegrateOut, p, a.TermAs[Nat]("k + 1 + 1"), R, F)),
			"integrating out the first p coordinates is bounded on the simplex in ℝᵏ⁺²",
			"and uniformly continuous there")
		onTriangle := a.Have(
			"a point of the triangle, followed by q, lies in the simplex in ℝᵏ⁺²",
			Statement{
				Binders: "∀s t:real.",
				Hypotheses: []string{
					"&0 ≤ s",
					"&0 ≤ t",
					"s + t ≤ R - Σ_{j<k} q(j)",
				},
				Conclusion: "«cons»(s, «cons»(t, q)) ∈ «Δ»(k + 1 + 1, R)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				t := b.FixAs[Real]("t")
				given := b.Assume()
				first := b.Have(
					"(t, q) lies in the simplex in ℝᵏ⁺¹",
					"«cons»(t, q) ∈ «Δ»(k + 1, R)",
					ByArith(given, inside, At(PrependInSimplex, k, R, q, t)))
				b.Show(
					"and so does (s, t, q), the coordinates of (t, q) summing to t + Σ q",
					ByArith(
						given,
						first,
						At(PrependSum, k, t, q),
						At(PrependInSimplex, next, R, b.TermAs[point]("«cons»(t, q)"), s)))
			}))
		boundedHere := a.Have(
			"it is bounded on the triangle by its bound on the simplex",
			"∃B:real. ∀s t:real. "+
				"    &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ R - Σ_{j<k} q(j) ⇒ "+
				"    |«Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q)))| ≤ B",
			Derive(func(b *Argument) {
				B, bound := b.UnpackAs[Real](inner[0], "B")
				b.Take(B)
				s := b.FixAs[Real]("s")
				t := b.FixAs[Real]("t")
				given := b.Assume()
				b.Show(
					"(s, t, q) lies in the simplex",
					By(given, onTriangle.At(s, t), bound.At(b.TermAs[point]("«cons»(s, «cons»(t, q))"))))
			}))
		uniformHere := a.Have(
			"and uniformly continuous there with its δ on the simplex",
			Statement{
				Binders: "∀ε:real.",
				Hypotheses: []string{
					"&0 < ε",
				},
				Conclusion: "∃δ:real. " +
					"    &0 < δ ∧ " +
					"    (∀s t u v:real. " +
					"        &0 ≤ s ∧ " +
					"        &0 ≤ t ∧ " +
					"        s + t ≤ R - Σ_{j<k} q(j) ∧ " +
					"        &0 ≤ u ∧ " +
					"        &0 ≤ v ∧ " +
					"        u + v ≤ R - Σ_{j<k} q(j) ∧ " +
					"        |s - u| < δ ∧ " +
					"        |t - v| < δ ⇒ " +
					"        |«Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))) - " +
					"            «Ψ»(F, p, k + 1 + 1, «cons»(u, «cons»(v, q)))| < " +
					"        ε)",
			},
			Derive(func(b *Argument) {
				ε := b.FixAs[Real]("ε")
				positive := b.Assume()
				d, near := b.UnpackAs[Real](GroupPremises(positive, inner[1].At(ε)), "δ")
				parts := b.Conjuncts(
					near,
					"δ is positive",
					"within δ the function moves by less than ε")
				b.Take(d)
				within := b.Have(
					"within δ on the triangle it moves by less than ε",
					Statement{
						Binders: "∀s t u v:real.",
						Hypotheses: []string{
							"&0 ≤ s",
							"&0 ≤ t",
							"s + t ≤ R - Σ_{j<k} q(j)",
							"&0 ≤ u",
							"&0 ≤ v",
							"u + v ≤ R - Σ_{j<k} q(j)",
							"|s - u| < δ",
							"|t - v| < δ",
						},
						Conclusion: "|«Ψ»(F, p, k + 1 + 1, «cons»(s, «cons»(t, q))) - " +
							"    «Ψ»(F, p, k + 1 + 1, «cons»(u, «cons»(v, q)))| < " +
							"ε",
					},
					Derive(func(c *Argument) {
						s := c.FixAs[Real]("s")
						t := c.FixAs[Real]("t")
						u := c.FixAs[Real]("u")
						v := c.FixAs[Real]("v")
						given := c.Conjuncts(
							c.Assume(),
							"s is nonnegative",
							"so is t",
							"(s, t) lies in the triangle",
							"u is nonnegative",
							"so is v",
							"(u, v) lies in the triangle",
							"s and u are within δ",
							"t and v are within δ")
						close := c.Have(
							"(s, t, q) and (u, v, q) are within δ coordinatewise",
							"∀j:num. j < k + 1 + 1 ⇒ |«cons»(s, «cons»(t, q), j) - «cons»(u, «cons»(v, q), j)| < δ",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("j")
								e.Assume()
								e.Show(
									"the first two coordinates are s, t and u, v, the rest those of q",
									ByArith(parts[0], given[6], given[7]))
							}))
						c.Show(
							"both points lie in the simplex",
							By(
								given[0],
								given[1],
								given[2],
								given[3],
								given[4],
								given[5],
								close,
								onTriangle.At(s, t),
								onTriangle.At(u, v),
								parts[1].At(
									c.TermAs[point]("«cons»(s, «cons»(t, q))"), c.TermAs[point]("«cons»(u, «cons»(v, q))"))))
					}))
				b.Show(
					"δ serves",
					By(parts[0], within))
			}))
		a.Show(
			"both",
			By(boundedHere, uniformHere))
	})
}

// swapOnTriangle — when p, p + 1 are the last two coordinates integrated
// out, exchanging them does not change the integral over t: both sides are
// iterated integrals over the triangle (nestedTwice), the exchange turns the
// integrand at (s, t, q) into the one at (t, s, q), and Fubini on the
// triangle (TriangleSymmetry) exchanges the order back.
func swapOnTriangle(ctx *Script, nested, tame *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p k:num. ∀R:real. ∀G:((num → real) → real). ∀q:(num → real).",
		Hypotheses: []string{
			"«bounded»(p + (k + 1 + 1), R, G)",
			"«uniform»(p + (k + 1 + 1), R, G)",
			"q ∈ «Δ»(k, R)",
		},
		Conclusion: "real_integral( " +
			"    λt:real. «Ψ»(λx:(num → real). G(«swap»(p, x)), p + 1, k + 1, «cons»(t, q)), " +
			"    &0, " +
			"    R - Σ_{j<k} q(j)) = " +
			"real_integral(λt:real. «Ψ»(G, p + 1, k + 1, «cons»(t, q)), &0, R - Σ_{j<k} q(j))",
	}, func(
		a *Argument,
		p, k *Expr[Nat],
		R *Expr[Real],
		G *Arrow[Fun[Nat, Real], Real],
		q *Expr[Fun[Nat, Real]],
		bounded, uniformly, inside Fact,
	) {
		type point = Fun[Nat, Real]
		m := a.TermAs[Nat]("p + (k + 1 + 1)")
		swapped := a.TermAs[Fun[point, Real]]("λx:(num → real). G(«swap»(p, x))")
		below := a.Have(
			"the pair lies below p + k + 2",
			"p + 1 < p + (k + 1 + 1)",
			ByArith())
		swappedTame := a.Conjuncts(
			GroupPremises(below, bounded, uniformly, At(SwapBoundedUniform, m, p, R, G)),
			"G after the exchange is bounded",
			"and uniformly continuous")
		exchanged := a.Have(
			"after the exchange, the integrand at (s, t, q) is the one at (t, s, q)",
			"∀s t:real. "+
				"    «Ψ»(λx:(num → real). G(«swap»(p, x)), p, k + 1 + 1, «cons»(s, «cons»(t, q))) = "+
				"    «Ψ»(G, p, k + 1 + 1, «cons»(t, «cons»(s, q)))",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				t := b.FixAs[Real]("t")
				joined := b.Have(
					"exchanging places p and p + 1 of x joined to (s, t, q) joins x to (t, s, q)",
					"∀x:(num → real). "+
						"    «swap»(p, «join»(p, x, «cons»(s, «cons»(t, q)))) = «join»(p, x, «cons»(t, «cons»(s, q)))",
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						c.Show(
							"coordinatewise, by cases on the place",
							Funext(),
							ByArith())
					}))
				sums := b.Have(
					"(s, t, q) and (t, s, q) have the same sum",
					"Σ_{j<k + 1 + 1} «cons»(s, «cons»(t, q), j) = Σ_{j<k + 1 + 1} «cons»(t, «cons»(s, q), j)",
					ByArith(
						At(PrependSum, b.TermAs[Nat]("k + 1"), s, b.TermAs[point]("«cons»(t, q)")),
						At(PrependSum, k, t, q),
						At(PrependSum, b.TermAs[Nat]("k + 1"), t, b.TermAs[point]("«cons»(s, q)")),
						At(PrependSum, k, s, q)))
				b.Show(
					"the same integrand over a simplex of the same size",
					Simp(Fwd(joined), Fwd(sums)),
					Basic())
			}))
		nonnegative := a.Have(
			"R − Σ q is nonnegative",
			"&0 ≤ R - Σ_{j<k} q(j)",
			ByArith(
				inside,
				real_sum.Nonneg.At(
					a.TermAs[Set[Nat]]("{j:num | j < k}"), a.TermAs[Fun[Nat, Real]]("λj:num. q(j)"))))
		turned := a.Have(
			"so after the exchange the iterated integral has s and t exchanged in the integrand",
			"real_integral(λt:real. "+
				"        real_integral(λs:real. "+
				"                «Ψ»(λx:(num → real). G(«swap»(p, x)), p, k + 1 + 1, «cons»(s, «cons»(t, q))), "+
				"            &0, "+
				"            R - Σ_{j<k} q(j) - t), "+
				"    &0, "+
				"    R - Σ_{j<k} q(j)) = "+
				"real_integral(λt:real. "+
				"        real_integral(λs:real. «Ψ»(G, p, k + 1 + 1, «cons»(t, «cons»(s, q))), "+
				"            &0, "+
				"            R - Σ_{j<k} q(j) - t), "+
				"    &0, "+
				"    R - Σ_{j<k} q(j))",
			Simp(Fwd(exchanged)),
			Basic())
		fubini := a.Have(
			"which Fubini on the triangle exchanges back",
			"real_integral(λt:real. "+
				"        real_integral(λs:real. «Ψ»(G, p, k + 1 + 1, «cons»(t, «cons»(s, q))), "+
				"            &0, "+
				"            R - Σ_{j<k} q(j) - t), "+
				"    &0, "+
				"    R - Σ_{j<k} q(j)) = "+
				"real_integral(λt:real. "+
				"        real_integral(λs:real. «Ψ»(G, p, k + 1 + 1, «cons»(s, «cons»(t, q))), "+
				"            &0, "+
				"            R - Σ_{j<k} q(j) - t), "+
				"    &0, "+
				"    R - Σ_{j<k} q(j))",
			By(
				nonnegative,
				bounded,
				uniformly,
				inside,
				At(tame, p, k, R, G, q),
				At(
					TriangleSymmetry,
					a.TermAs[Real]("R - Σ_{j<k} q(j)"),
					a.TermAs[Fun2[Real, Real, Real]]("λs t:real. «Ψ»(G, p, k + 1 + 1, «cons»(s, «cons»(t, q)))"))))
		a.Show(
			"both sides are iterated integrals over the triangle",
			By(
				swappedTame[0],
				swappedTame[1],
				bounded,
				uniformly,
				inside,
				At(nested, p, k, R, swapped, q),
				At(nested, p, k, R, G, q),
				turned,
				fubini))
	})
}

// SwapInvariance — exchanging two adjacent coordinates p, p + 1 below m does
// not change the integral over the reduced simplex of size R ≥ 0 of a function
// bounded and uniformly continuous there: the integral is integrating out
// every coordinate at the zero vector (IntegrateOutEverything), where the
// exchange changes nothing (AdjacentSwapOut).
var SwapInvariance = swapInvarianceThm{family.Add(registry.ProofEntry{
	Name: "SwapInvariance",
	Key:  "prop_eebbbec8bf9f95b7",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"p + 2 ≤ m",
			"&0 ≤ R",
			"«bounded»(m, R, G)",
			"«uniform»(m, R, G)",
		},
		Conclusion: "«∫Δ»(m, R, λx:(num → real). G(«swap»(p, x))) = «∫Δ»(m, R, G)",
	}, func(
		a *Argument,
		m, p *Expr[Nat],
		R *Expr[Real],
		G *Arrow[Fun[Nat, Real], Real],
		within, nonnegative, bounded, uniformly Fact,
	) {
		type point = Fun[Nat, Real]
		zero := a.TermAs[Nat]("0")
		origin := a.TermAs[point]("vec_zero")
		originIn := a.Have(
			"the zero vector is the one point of the simplex of size R ≥ 0 in ℝ⁰",
			"vec_zero ∈ «Δ»(0, R)",
			ByArith(
				nonnegative,
				real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. vec_zero(i)")),
				vec_space.VecZero.At(a.TermAs[Real]("&0"), zero)))
		padded := a.Have(
			"with no parameter the dimension is m",
			"m + 0 = m",
			ByArith())
		boundedPadded := a.Have(
			"G is bounded on the simplex in ℝᵐ⁺⁰",
			"«bounded»(m + 0, R, G)",
			Simp(Fwd(padded)),
			By(bounded))
		uniformPadded := a.Have(
			"and uniformly continuous there",
			"«uniform»(m + 0, R, G)",
			Simp(Fwd(padded)),
			By(uniformly))
		a.Show(
			"integrating out every coordinate at the zero vector",
			By(
				within,
				originIn,
				boundedPadded,
				uniformPadded,
				At(AdjacentSwapOut, m, p, zero, R, G, origin),
				At(IntegrateOutEverything, m, R, a.TermAs[Fun[point, Real]]("λx:(num → real). G(«swap»(p, x))")),
				At(IntegrateOutEverything, m, R, G)))
	}),
})}

// PutInvariance — moving the first coordinate to place p < m does not change
// the integral over the reduced simplex of size R ≥ 0 of a function bounded
// and uniformly continuous there: by induction on j, for every such function
// at once, moving it one place further is exchanging places j and j + 1 after
// moving it to place j (MoveCoordinateStep), so the hypothesis at the
// exchanged function (SwapBoundedUniform) and the invariance under the
// exchange (SwapInvariance) give the step.
var PutInvariance = putInvarianceThm{family.Add(registry.ProofEntry{
	Name: "PutInvariance",
	Key:  "prop_d7277248b006bc6",
	Build: family.Theorem(Statement{
		Binders: "∀p m:num. ∀R:real. ∀G:((num → real) → real).",
		Hypotheses: []string{
			"p < m",
			"&0 ≤ R",
			"«bounded»(m, R, G)",
			"«uniform»(m, R, G)",
		},
		Conclusion: "«∫Δ»(m, R, λx:(num → real). G(«put»(p, x))) = «∫Δ»(m, R, G)",
	}, func(a *Argument, p *Expr[Nat]) {
		type point = Fun[Nat, Real]
		a.Induct(p)
		a.Base(
			"moving the first coordinate to place 0 leaves every point as it is",
			func(b *Argument) {
				b.FixAs[Nat]("m")
				b.FixAs[Real]("R")
				b.FixAs[Fun[point, Real]]("G")
				b.Assume()
				unmoved := b.Have(
					"each point is unmoved",
					"∀x:(num → real). «put»(0, x) = x",
					Derive(func(c *Argument) {
						c.FixAs[point]("x")
						c.Show(
							"coordinatewise",
							Funext(),
							ByArith())
					}))
				b.Show(
					"so the integrands agree",
					Simp(Fwd(unmoved)),
					Basic())
			})
		a.Step(
			"moving it one place further is exchanging places p and p + 1 after moving it to place p",
			func(b *Argument, ih Fact) {
				m := b.FixAs[Nat]("m")
				R := b.FixAs[Real]("R")
				G := b.FixAs[Fun[point, Real]]("G")
				given := b.Conjuncts(
					b.Assume(),
					"place p + 1 lies below m",
					"R is nonnegative",
					"G is bounded on the simplex",
					"and uniformly continuous there")
				p := b.TermAs[Nat]("p")
				exchanged := b.TermAs[Fun[point, Real]]("λx:(num → real). G(«swap»(p, x))")
				pairBelow := b.Have(
					"places p and p + 1 lie below m",
					"p + 1 < m",
					ByArith(given[0]))
				below := b.Have(
					"so does place p",
					"p < m",
					ByArith(given[0]))
				fits := b.Have(
					"the pair fits below m",
					"p + 2 ≤ m",
					ByArith(given[0]))
				tame := b.Conjuncts(
					GroupPremises(pairBelow, given[2], given[3], At(SwapBoundedUniform, m, p, R, G)),
					"G after the exchange is bounded",
					"and uniformly continuous")
				b.Show(
					"the hypothesis at G after the exchange, then the invariance under the exchange",
					Simp(Fwd(nat_arith.Add1)),
					Simp(Fwd(MoveCoordinateStep)),
					By(
						below,
						fits,
						given[1],
						given[2],
						given[3],
						tame[0],
						tame[1],
						ih.At(m, R, exchanged),
						At(SwapInvariance, m, p, R, G)))
			})
	}),
})}
