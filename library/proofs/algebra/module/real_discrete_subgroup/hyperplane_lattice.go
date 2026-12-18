// hyperplane_lattice.go — a discrete subgroup of a weighted hyperplane of ℝⁿ
// that comes within R of every point of the hyperplane has a basis of n − 1
// vectors which, with the diagonal 𝟙, span ℝⁿ.

package real_discrete_subgroup

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// HyperplaneLatticeBasis — let L be a subgroup of ℝⁿ, n ≥ 1, lying in the
// hyperplane Σ m(i)·x(i) = 0 of positive weights, finite in every box, and
// coming within R of every point of the hyperplane. Then L has vectors
// v(0), …, v(n − 2) such that every point of L is an integer combination of
// them, and the matrix of the v(j) completed by the column 𝟙 is nonsingular.
// Dropping the last coordinate maps L injectively onto a discrete subgroup of
// ℝⁿ⁻¹ that is relatively dense there, which has a basis (DiscreteLatticeBasis);
// the last coordinate of a point of L is fixed by the others through the
// hyperplane, so the basis lifts. A vector c with M·c = 0 has, weighted and
// summed over the rows, c(n − 1)·Σ m = 0; the rest of c is then killed by the
// nonsingular basis matrix.
var HyperplaneLatticeBasis = hyperplaneLatticeBasisThm{family.Add(registry.ProofEntry{
	Name: "HyperplaneLatticeBasis",
	Key:  "prop_d6b145dbe97bc684",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀m:(num → real). ∀L:set(num → real). ∀R:real.",
		Hypotheses: []string{
			"0 < n",
			"∀i:num. i < n ⇒ &0 < m(i)",
			"real_discrete_subgroup(n, L)",
			"∀x:num → real. x ∈ L ⇒ Σ_{i<n} m(i) * x(i) = &0",
			"∀y:num → real. " +
				"    Σ_{i<n} m(i) * y(i) = &0 ⇒ ∃x:num → real. x ∈ L ∧ (∀i:num. i < n ⇒ |x(i) - y(i)| ≤ R)",
		},
		Conclusion: "∃v:(num → num → real). " +
			"    (∀j:num. j < n - 1 ⇒ v(j) ∈ L) ∧ " +
			"    determinant(real_ring, n, λi j:num. COND(j < n - 1, v(j, i), &1)) ≠ &0 ∧ " +
			"    (∀x:num → real. " +
			"        x ∈ L ⇒ ∃k:(num → int). ∀i:num. i < n ⇒ x(i) = Σ_{j<n - 1} real_of_int(k(j)) * v(j, i))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "{p:num → real | " +
				"    ∃x:num → real. x ∈ L ∧ (∀i:num. p(i) = COND(i < n - 1, x(i), &0))}"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		m *Expr[Fun[Nat, Real]],
		L *Expr[Set[Fun[Nat, Real]]],
		R *Expr[Real],
		positive, weights, subgroup, hyperplane, dense Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(subgroup, RealDiscreteSubgroupDef),
			"0 lies in L",
			"L holds the difference of any two of its points",
			"the points of L vanish from n on",
			"a box holds finitely many points of L")
		zero, differences, discrete := parts[0], parts[1], parts[3]
		weighted := a.Have(
			"weighting the rows of a combination of columns is combining the weighted columns",
			"∀N:num. ∀c:(num → real). ∀v:(num → num → real). "+
				"    Σ_{i<n} m(i) * Σ_{j<N} c(j) * v(j, i) = Σ_{j<N} c(j) * Σ_{i<n} m(i) * v(j, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("N")
				b.FixAs[Fun[Nat, Real]]("c")
				b.FixAs[Fun2[Nat, Nat, Real]]("v")
				rows := b.TermAs[Set[Nat]]("{i:num | i < n}")
				columns := b.TermAs[Set[Nat]]("{j:num | j < N}")
				inner := b.Have(
					"m(i) enters each inner sum",
					"Σ_{i<n} m(i) * Σ_{j<N} c(j) * v(j, i) = Σ_{i<n} Σ_{j<N} m(i) * (c(j) * v(j, i))",
					By(
						real_sum.CongruenceEverywhere.At(
							rows,
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * Σ_{j<N} c(j) * v(j, i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{j<N} m(i) * (c(j) * v(j, i))")),
						real_sum.ScalarLeft))
				swapped := b.Have(
					"exchange the two sums",
					"Σ_{i<n} Σ_{j<N} m(i) * (c(j) * v(j, i)) = Σ_{j<N} Σ_{i<n} m(i) * (c(j) * v(j, i))",
					By(
						real_sum.Swap.At(
							rows, columns, b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. m(i) * (c(j) * v(j, i))")),
						num_segment.FiniteBelowStrict))
				regrouped := b.Have(
					"regroup each term",
					"∀j i:num. m(i) * (c(j) * v(j, i)) = c(j) * (m(i) * v(j, i))",
					StripQuant(),
					ByArith())
				outer := b.Have(
					"c(j) comes out of each inner sum",
					"Σ_{j<N} Σ_{i<n} m(i) * (c(j) * v(j, i)) = Σ_{j<N} c(j) * Σ_{i<n} m(i) * v(j, i)",
					By(regrouped, real_sum.CongruenceEverywhere, real_sum.ScalarLeft))
				b.Show(
					"chain the three",
					ByArith(inner, swapped, outer))
			}))
		r := a.TermAs[Nat]("n - 1")
		succ := a.Have(
			"n is one more than n − 1",
			"n = suc(n - 1)",
			ByArith(positive))
		lastBelow := a.Have(
			"n − 1 is an index",
			"n - 1 < n",
			ByArith(positive))
		first := a.TermAs[Set[Nat]]("{i:num | i < n - 1}")
		lastWeight := a.Have(
			"the last weight is positive",
			"&0 < m(n - 1)",
			ByArith(GroupPremises(lastBelow, weights.At(r))))
		split := a.Have(
			"a sum below n is the sum below n - 1 and the last term",
			"∀f:num → real. Σ_{i<n} f(i) = Σ_{i<n - 1} f(i) + f(n - 1)",
			By(succ, real_sum.BelowClauses))
		last := a.Have(
			"on L the last coordinate is fixed by the others",
			"∀x:num → real. x ∈ L ⇒ m(n - 1) * x(n - 1) = -(Σ_{i<n - 1} m(i) * x(i))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				in := b.Assume()
				b.Show(
					"the weighted sum is the sum below n - 1 plus the last term",
					ByArith(
						GroupPremises(in, hyperplane.At(x)),
						split.At(b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * x(i)"))))
			}))
		zeroR := a.Have(
			"0 is the cut of 0",
			"(λi:num. real_of_num(0)) ∈ «cut»",
			BySets(zero))
		cutForm := a.Have(
			"a point of «cut» is the cut of a point of L",
			"∀p:num → real. p ∈ «cut» ⇒ ∃x:num → real. x ∈ L ∧ (∀i:num. p(i) = COND(i < n - 1, x(i), &0))",
			BySets())
		cutIn := a.Have(
			"the cut of a point of L lies in «cut»",
			"∀x:num → real. x ∈ L ⇒ (λi:num. COND(i < n - 1, x(i), &0)) ∈ «cut»",
			BySets())
		differencesR := a.Have(
			"the cut of a difference is the difference of the cuts",
			"∀p q:num → real. p ∈ «cut» ∧ q ∈ «cut» ⇒ (λi:num. p(i) - q(i)) ∈ «cut»",
			Derive(func(b *Argument) {
				p := b.FixAs[Fun[Nat, Real]]("p")
				q := b.FixAs[Fun[Nat, Real]]("q")
				both := b.Conjuncts(
					b.Assume(),
					"p is a cut",
					"q is a cut")
				x, px := b.UnpackAs[Fun[Nat, Real]](GroupPremises(both[0], cutForm.At(p)), "x")
				y, qy := b.UnpackAs[Fun[Nat, Real]](GroupPremises(both[1], cutForm.At(q)), "y")
				xParts := b.Conjuncts(
					px,
					"x lies in L",
					"p is its cut")
				yParts := b.Conjuncts(
					qy,
					"y lies in L",
					"q is its cut")
				cut := b.Have(
					"p − q is the cut of x − y",
					"∀i:num. p(i) - q(i) = COND(i < n - 1, x(i) - y(i), &0)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"coordinate by coordinate",
							ByArith(xParts[1].At(i), yParts[1].At(i)))
					}))
				b.Show(
					"x − y lies in L",
					BySets(cut, GroupPremises(xParts[0], yParts[0], differences.At(x, y))))
			}))
		supportR := a.Have(
			"a cut vanishes from n - 1 on",
			"∀p:num → real. ∀i:num. p ∈ «cut» ∧ n - 1 ≤ i ⇒ p(i) = &0",
			Derive(func(b *Argument) {
				p := b.FixAs[Fun[Nat, Real]]("p")
				i := b.FixAs[Nat]("i")
				given := b.Conjuncts(
					b.Assume(),
					"p is a cut",
					"i is at least n - 1")
				_, px := b.UnpackAs[Fun[Nat, Real]](GroupPremises(given[0], cutForm.At(p)), "x")
				b.Show(
					"the cut is 0 from n - 1 on",
					ByArith(
						given[1],
						b.Conjuncts(
							px,
							"x lies in L",
							"p is its cut")[1].At(i)))
			}))
		discreteR := a.Have(
			"a box holds finitely many cuts",
			"∀ρ:real. finite({p:num → real | p ∈ «cut» ∧ (∀i:num. i < n - 1 ⇒ |p(i)| ≤ ρ)})",
			Derive(func(b *Argument) {
				ρ := b.FixAs[Real]("ρ")
				bound := b.TermAs[Real]("|ρ| + (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1)")
				finiteBox := b.Have(
					"the points of L in the box of side bound are finitely many",
					"finite({x:num → real | "+
						"        x ∈ L ∧ (∀i:num. i < n ⇒ |x(i)| ≤ |ρ| + (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1))})",
					By(discrete.At(bound)))
				images := b.Have(
					"so are their cuts",
					"finite(image(λx:num → real. λi:num. COND(i < n - 1, x(i), &0), "+
						"        {x:num → real | "+
						"            x ∈ L ∧ (∀i:num. i < n ⇒ |x(i)| ≤ |ρ| + (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1))}))",
					By(finiteBox, finite_set.FiniteImage))
				weightSum := b.Have(
					"the weighted bound is nonnegative",
					"&0 ≤ Σ_{i<n - 1} m(i) * |ρ|",
					By(
						real_sum.Nonneg,
						num_segment.FiniteBelowStrict,
						b.Have(
							"each term is nonnegative",
							"∀i:num. i ∈ {i:num | i < n - 1} ⇒ &0 ≤ m(i) * |ρ|",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								in := c.Assume()
								c.Show(
									"a positive weight times |ρ|",
									ByArith(
										in,
										succ,
										GroupPremises(c.Have(
											"i < n",
											"i < n",
											ByArith(in, succ)), weights.At(i)),
										real_sgn_abs.AbsNonneg.At(ρ)))
							}))))
				inside := b.Have(
					"a cut in the box is the cut of a point of L in the larger box",
					"{p:num → real | p ∈ «cut» ∧ (∀i:num. i < n - 1 ⇒ |p(i)| ≤ ρ)} ⊆ "+
						"image(λx:num → real. λi:num. COND(i < n - 1, x(i), &0), "+
						"    {x:num → real | "+
						"        x ∈ L ∧ (∀i:num. i < n ⇒ |x(i)| ≤ |ρ| + (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1))})",
					Unfold(set_basic.SubsetDef),
					Derive(func(c *Argument) {
						p := c.FixAs[Fun[Nat, Real]]("p")
						given := c.Conjuncts(
							c.Have(
								"p is a cut in the box",
								"p ∈ «cut» ∧ (∀i:num. i < n - 1 ⇒ |p(i)| ≤ ρ)",
								BySets(c.Assume())),
							"p is a cut",
							"p lies in the box")
						x, px := c.UnpackAs[Fun[Nat, Real]](GroupPremises(given[0], cutForm.At(p)), "x")
						xParts := c.Conjuncts(
							px,
							"x lies in L",
							"p is its cut")
						lower := c.Have(
							"below n - 1 the coordinates of x are those of p",
							"∀i:num. i < n - 1 ⇒ |x(i)| ≤ |ρ|",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"|x(i)| = |p(i)| ≤ ρ",
									ByArith(below, xParts[1].At(i), given[1].At(i)))
							}))
						dominated := c.Have(
							"the weighted sum below n - 1 is at most Σ m(i)|ρ|",
							"|Σ_{i<n - 1} m(i) * x(i)| ≤ Σ_{i<n - 1} m(i) * |ρ|",
							By(
								real_sum.Dominated.At(
									first,
									c.TermAs[Fun[Nat, Real]]("λi:num. m(i) * x(i)"),
									c.TermAs[Fun[Nat, Real]]("λi:num. m(i) * |ρ|")),
								num_segment.FiniteBelowStrict,
								c.Have(
									"termwise",
									"∀i:num. i ∈ {i:num | i < n - 1} ⇒ |m(i) * x(i)| ≤ m(i) * |ρ|",
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										in := d.Assume()
										below := d.Have(
											"i < n - 1",
											"i < n - 1",
											BySets(in))
										d.Show(
											"|m(i) x(i)| = m(i)|x(i)| ≤ m(i)|ρ|",
											ByArith(
												lower.At(i),
												below,
												GroupPremises(d.Have(
													"i < n",
													"i < n",
													ByArith(below, succ)), weights.At(i)),
												real_sgn_abs.AbsMul.At(d.TermAs[Real]("m(i)"), d.TermAs[Real]("x(i)"))))
									}))))
						top := c.Have(
							"the last coordinate of x is at most Σ m(i)|ρ| / m(n - 1)",
							"|x(n - 1)| ≤ (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1)",
							ByArith(
								GroupPremises(xParts[0], last.At(x)),
								dominated,
								lastWeight,
								real_sgn_abs.AbsMul.At(c.TermAs[Real]("m(n - 1)"), c.TermAs[Real]("x(n - 1)")),
								real_sgn_abs.AbsEven.At(c.TermAs[Real]("Σ_{i<n - 1} m(i) * x(i)"))))
						inBox := c.Have(
							"so x lies in the larger box",
							"∀i:num. i < n ⇒ |x(i)| ≤ |ρ| + (Σ_{i<n - 1} m(i) * |ρ|) / m(n - 1)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Cases(d.Term("i < n - 1"))
								d.When(
									"below n - 1",
									func(e *Argument, lt Fact) {
										e.Show(
											"|x(i)| ≤ |ρ|",
											ByArith(lower.At(i), lt, weightSum, lastWeight))
									})
								d.Otherwise(
									"the last coordinate",
									func(e *Argument, notLt Fact) {
										e.Show(
											"i = n - 1",
											ByArith(below, notLt, succ, top, real_sgn_abs.AbsNonneg.At(ρ)))
									})
							}))
						equal := c.Have(
							"p is the cut of x",
							"p = (λi:num. COND(i < n - 1, x(i), &0))",
							Funext(),
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								d.Show(
									"coordinate by coordinate",
									By(xParts[1].At(i)))
							}))
						c.Show(
							"p is the cut of a point of the larger box",
							BySets(equal, xParts[0], inBox))
					}))
				b.Show(
					"a subset of a finite set is finite",
					By(images, inside, finite_set.FiniteSubset))
			}))
		denseR := a.Have(
			"every point of ℝⁿ⁻¹ is within R of a cut",
			"∀y:num → real. ∃p:num → real. p ∈ «cut» ∧ (∀i:num. i < n - 1 ⇒ |p(i) - y(i)| ≤ R)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				z, zDef := b.LetAs[Fun[Nat, Real]](
					"z", "λi:num. COND(i < n - 1, y(i), -(Σ_{k<n - 1} m(k) * y(k)) / m(n - 1))")
				lower := b.Have(
					"below n − 1 the weighted sum of z is that of y",
					"Σ_{i<n - 1} m(i) * z(i) = Σ_{i<n - 1} m(i) * y(i)",
					By(
						zDef,
						real_sum.Congruence.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * z(i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * y(i)"))))
				top := b.Have(
					"the last coordinate of z balances the rest",
					"m(n - 1) * z(n - 1) = -(Σ_{i<n - 1} m(i) * y(i))",
					ByArith(zDef, lastWeight))
				balanced := b.Have(
					"so z lies in the hyperplane",
					"Σ_{i<n} m(i) * z(i) = &0",
					ByArith(split.At(b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * z(i)")), lower, top))
				x, near := b.UnpackAs[Fun[Nat, Real]](GroupPremises(balanced, dense.At(z)), "x")
				nearParts := b.Conjuncts(
					near,
					"x lies in L",
					"x is within R of z")
				b.Take(b.Term("λi:num. COND(i < n - 1, x(i), &0)"))
				close := b.Have(
					"below n − 1 the cut of x is within R of y",
					"∀i:num. i < n - 1 ⇒ |COND(i < n - 1, x(i), &0) - y(i)| ≤ R",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"z agrees with y there",
							ByArith(
								below,
								zDef,
								GroupPremises(c.Have(
									"i < n",
									"i < n",
									ByArith(below, succ)), nearParts[1].At(i))))
					}))
				b.Show(
					"the cut of x",
					By(GroupPremises(nearParts[0], cutIn.At(x)), close))
			}))
		cutSubgroup := a.Have(
			"so the cuts form a discrete subgroup of ℝⁿ⁻¹",
			"real_discrete_subgroup(n - 1, «cut»)",
			By(zeroR, differencesR, supportR, discreteR, RealDiscreteSubgroupDef))
		_, basis := a.UnpackAs[Fun2[Nat, Nat, Real]](
			GroupPremises(
				cutSubgroup,
				denseR,
				DiscreteLatticeBasis.At(r, a.TermAs[Set[Fun[Nat, Real]]]("«cut»"), R)),
			"w")
		basisParts := a.Conjuncts(
			basis,
			"the w(j) are cuts",
			"their matrix is nonsingular",
			"every cut is an integer combination of them")
		liftable := a.Have(
			"each w(j) is the cut of a point of L",
			"∀j:num. j < n - 1 ⇒ ∃x:num → real. x ∈ L ∧ (∀i:num. w(j, i) = COND(i < n - 1, x(i), &0))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"w(j) is a cut",
					By(GroupPremises(
						GroupPremises(below, basisParts[0].At(j)), cutForm.At(b.TermAs[Fun[Nat, Real]]("w(j)")))))
			}))
		_, lifted := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"choose such a point v(j) for every j",
			"∃v:num → num → real. ∀j:num. "+
				"    j < n - 1 ⇒ v(j) ∈ L ∧ (∀i:num. w(j, i) = COND(i < n - 1, v(j, i), &0))",
			By(liftable))
		v := a.TermAs[Fun2[Nat, Nat, Real]]("v")
		a.Take(v)
		inL := a.Have(
			"the v(j) lie in L",
			"∀j:num. j < n - 1 ⇒ v(j) ∈ L",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"v(j) was chosen in L",
					By(GroupPremises(below, lifted.At(j))))
			}))
		agree := a.Have(
			"below n − 1 the coordinates of w(j) are those of v(j)",
			"∀j i:num. j < n - 1 ∧ i < n - 1 ⇒ w(j, i) = v(j, i)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[Nat]("i")
				both := b.Conjuncts(
					b.Assume(),
					"j < n − 1",
					"i < n − 1")
				b.Show(
					"v(j) cut at n − 1",
					By(both[1], GroupPremises(both[0], lifted.At(j))))
			}))
		balancedV := a.Have(
			"the v(j) lie in the hyperplane",
			"∀j:num. j < n - 1 ⇒ Σ_{i<n} m(i) * v(j, i) = &0",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"v(j) lies in L",
					By(GroupPremises(
						GroupPremises(below, lifted.At(j)), hyperplane.At(b.TermAs[Fun[Nat, Real]]("v(j)")))))
			}))
		represent := a.Have(
			"every point of L is an integer combination of the v(j)",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ L",
				},
				Conclusion: "∃k:(num → int). ∀i:num. i < n ⇒ x(i) = Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				in := b.Assume()
				cutX := b.TermAs[Fun[Nat, Real]]("λi:num. COND(i < n - 1, x(i), &0)")
				k, combination := b.UnpackAs[Fun[Nat, Int]](
					GroupPremises(
						b.Have(
							"the cut of x lies in «cut»",
							"(λi:num. COND(i < n - 1, x(i), &0)) ∈ «cut»",
							By(in, cutIn.At(x))),
						basisParts[2].At(cutX)),
					"k")
				b.Take(k)
				lower := b.Have(
					"below n − 1, x is the combination of the v(j)",
					"∀i:num. i < n - 1 ⇒ x(i) = Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						same := c.Have(
							"there the coordinates of the w(j) are those of the v(j)",
							"Σ_{j<n - 1} real_of_int(k(j)) * w(j, i) = Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)",
							By(
								real_sum.Congruence.At(
									first,
									c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * w(j, i)"),
									c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * v(j, i)")),
								agree,
								below))
						c.Show(
							"the cut of x is the combination of the w(j)",
							ByArith(GroupPremises(below, combination.At(i)), below, same))
					}))
				balancedComb := b.Have(
					"the combination lies in the hyperplane",
					"Σ_{i<n} m(i) * Σ_{j<n - 1} real_of_int(k(j)) * v(j, i) = &0",
					ByArith(
						weighted.At(r, b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))"), v),
						b.Have(
							"each v(j) is weighted to 0",
							"Σ_{j<n - 1} real_of_int(k(j)) * Σ_{i<n} m(i) * v(j, i) = &0",
							By(
								real_sum.EqZero.At(
									first, b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j)) * Σ_{i<n} m(i) * v(j, i)")),
								balancedV,
								real_ring.MulRightZero))))
				lowerSums := b.Have(
					"below n − 1 the weighted sums of x and of the combination agree",
					"Σ_{i<n - 1} m(i) * x(i) = Σ_{i<n - 1} m(i) * Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)",
					By(
						real_sum.Congruence.At(
							first,
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * x(i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)")),
						lower))
				top := b.Have(
					"so the last coordinates agree, both being fixed by the hyperplane",
					"x(n - 1) = Σ_{j<n - 1} real_of_int(k(j)) * v(j, n - 1)",
					ByArith(
						split.At(b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * x(i)")),
						split.At(b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * Σ_{j<n - 1} real_of_int(k(j)) * v(j, i)")),
						GroupPremises(in, hyperplane.At(x)),
						balancedComb,
						lowerSums,
						lastWeight))
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Cases(b.Term("i < n - 1"))
				b.When(
					"below n − 1",
					func(c *Argument, lt Fact) {
						c.Show(
							"x is the combination there",
							By(lt, lower))
					})
				b.Otherwise(
					"the last coordinate",
					func(c *Argument, notLt Fact) {
						last := c.Have(
							"i is n − 1",
							"i = n - 1",
							ByArith(below, notLt))
						c.Show(
							"x is the combination there",
							By(last, top))
					})
			}))
		kernel := a.Have(
			"the matrix M of the v(j) and 𝟙 has trivial kernel",
			Statement{
				Binders:    "∀c:num → real.",
				Hypotheses: []string{"∀i:num. i < n ⇒ Σ_{l<n} COND(l < n - 1, v(l, i), &1) * c(l) = &0"},
				Conclusion: "∀l:num. l < n ⇒ c(l) = &0",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Fun[Nat, Real]]("c")
				rows := b.Assume()
				notLast := b.Have(
					"the last column is 𝟙",
					"¬(n - 1 < n - 1)",
					ByArith(positive))
				rowsSplit := b.Have(
					"each row is Σ c(l)·v(l, i) below n − 1 plus c(n − 1)",
					"∀i:num. i < n ⇒ Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1) = &0",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						columns := d.Have(
							"below n − 1 the entries are those of the v(l)",
							"Σ_{l<n - 1} COND(l < n - 1, v(l, i), &1) * c(l) = Σ_{l<n - 1} c(l) * v(l, i)",
							By(
								real_sum.Congruence.At(
									first,
									d.TermAs[Fun[Nat, Real]]("λl:num. COND(l < n - 1, v(l, i), &1) * c(l)"),
									d.TermAs[Fun[Nat, Real]]("λl:num. c(l) * v(l, i)")),
								d.Have(
									"termwise",
									"∀l:num. l ∈ {i:num | i < n - 1} ⇒ COND(l < n - 1, v(l, i), &1) * c(l) = c(l) * v(l, i)",
									Derive(func(e *Argument) {
										e.FixAs[Nat]("l")
										lt := e.Have(
											"l < n − 1",
											"l < n - 1",
											BySets(e.Assume()))
										e.Show(
											"l < n - 1, so the entry is v(l, i)",
											ByArith(lt, positive))
									}))))
						d.Show(
							"the last term is c(n − 1)",
							ByArith(
								GroupPremises(below, rows.At(i)),
								split.At(d.TermAs[Fun[Nat, Real]]("λl:num. COND(l < n - 1, v(l, i), &1) * c(l)")),
								columns,
								notLast))
					}))
				all := b.TermAs[Set[Nat]]("{i:num | i < n}")
				weightedRows := b.Have(
					"weighted and summed, the rows give 0",
					"Σ_{i<n} m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1)) = &0",
					By(
						real_sum.EqZero.At(
							all, b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1))")),
						b.Have(
							"termwise",
							"∀i:num. i ∈ {i:num | i < n} ⇒ m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1)) = &0",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								lt := d.Have(
									"i < n",
									"i < n",
									BySets(d.Assume()))
								d.Show(
									"the row vanishes",
									ByArith(GroupPremises(lt, rowsSplit.At(i))))
							}))))
				expanded := b.Have(
					"which is Σ m(i) Σ c(l) v(l, i) plus c(n − 1) Σ m(i)",
					"Σ_{i<n} m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1)) = "+
						"Σ_{i<n} m(i) * Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1) * Σ_{i<n} m(i)",
					By(
						b.Have(
							"termwise",
							"∀i:num. "+
								"    m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1)) = "+
								"    m(i) * Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1) * m(i)",
							StripQuant(),
							ByArith()),
						real_sum.CongruenceEverywhere.At(
							all,
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * (Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * Σ_{l<n - 1} c(l) * v(l, i) + c(n - 1) * m(i)")),
						real_sum.Add.At(
							b.TermAs[Fun[Nat, Real]]("λi:num. m(i) * Σ_{l<n - 1} c(l) * v(l, i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. c(n - 1) * m(i)"),
							all),
						real_sum.ScalarLeft.At(b.TermAs[Real]("c(n - 1)"), m, all),
						num_segment.FiniteBelowStrict))
				columnsZero := b.Have(
					"the v(l) lie in the hyperplane, so the first part is 0",
					"Σ_{i<n} m(i) * Σ_{l<n - 1} c(l) * v(l, i) = &0",
					ByArith(
						weighted.At(r, c, v),
						b.Have(
							"each v(l) is weighted to 0",
							"Σ_{l<n - 1} c(l) * Σ_{i<n} m(i) * v(l, i) = &0",
							By(
								real_sum.EqZero.At(first, b.TermAs[Fun[Nat, Real]]("λl:num. c(l) * Σ_{i<n} m(i) * v(l, i)")),
								balancedV,
								real_ring.MulRightZero))))
				total := b.Have(
					"the weights have a positive total",
					"&0 < Σ_{i<n} m(i)",
					By(
						real_sum.Positive.At(all, m, r),
						num_segment.FiniteBelowStrict,
						lastBelow,
						lastWeight,
						b.Have(
							"the weights are nonnegative",
							"∀i:num. i ∈ {i:num | i < n} ⇒ &0 ≤ m(i)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								lt := d.Have(
									"i < n",
									"i < n",
									BySets(d.Assume()))
								d.Show(
									"a positive weight",
									ByArith(GroupPremises(lt, weights.At(i))))
							}))))
				lastZero := b.Have(
					"so c(n − 1) = 0",
					"c(n - 1) = &0",
					ByArith(weightedRows, expanded, columnsZero, total))
				lowerKill := b.Have(
					"below n − 1 the rows of the w(l) kill c",
					"∀i:num. i < n - 1 ⇒ Σ_{l<n - 1} w(l, i) * c(l) = &0",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						same := d.Have(
							"there the w(l) are the v(l)",
							"Σ_{l<n - 1} w(l, i) * c(l) = Σ_{l<n - 1} c(l) * v(l, i)",
							By(
								real_sum.Congruence.At(
									first,
									d.TermAs[Fun[Nat, Real]]("λl:num. w(l, i) * c(l)"),
									d.TermAs[Fun[Nat, Real]]("λl:num. c(l) * v(l, i)")),
								d.Have(
									"termwise",
									"∀l:num. l ∈ {i:num | i < n - 1} ⇒ w(l, i) * c(l) = c(l) * v(l, i)",
									Derive(func(e *Argument) {
										l := e.FixAs[Nat]("l")
										lt := e.Have(
											"l < n − 1",
											"l < n - 1",
											BySets(e.Assume()))
										e.Show(
											"w(l, i) = v(l, i)",
											ByArith(Scaled(e.TermAs[Real]("c(l)"), GroupPremises(lt, below, agree.At(l, i)))))
									}))))
						d.Show(
							"the row of M with c(n − 1) = 0",
							ByArith(
								same,
								lastZero,
								GroupPremises(d.Have(
									"i < n",
									"i < n",
									ByArith(below, succ)), rowsSplit.At(i))))
					}))
				lowerZero := b.Have(
					"so c vanishes below n − 1, the w(l) being independent",
					"∀l:num. l < n - 1 ⇒ c(l) = &0",
					By(
						At(
							determinant.NonsingularTrivialKernel,
							r,
							b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. w(l, i)"),
							c),
						basisParts[1],
						lowerKill))
				b.FixAs[Nat]("l")
				below := b.Assume()
				b.Cases(b.Term("l < n - 1"))
				b.When(
					"below n − 1",
					func(d *Argument, lt Fact) {
						d.Show(
							"c(l) = 0",
							By(lt, lowerZero))
					})
				b.Otherwise(
					"the last coordinate",
					func(d *Argument, notLt Fact) {
						d.Show(
							"c(n − 1) = 0",
							By(
								d.Have(
									"l is n − 1",
									"l = n - 1",
									ByArith(below, notLt)),
								lastZero))
					})
			}))
		nonsingular := a.Have(
			"so M is nonsingular",
			"determinant(real_ring, n, λi j:num. COND(j < n - 1, v(j, i), &1)) ≠ &0",
			By(
				At(
					determinant.TrivialKernelNonsingular,
					n,
					a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. COND(j < n - 1, v(j, i), &1)")),
				kernel))
		a.Show(
			"the v(j), with 𝟙, are the basis",
			By(inL, nonsingular, represent))
	}),
})}
