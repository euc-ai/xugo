// discrete_lattice.go — a discrete subgroup of ℝʳ holding r vectors of
// nonzero determinant, or coming within R of every point, has a basis over
// the integers of r vectors of nonzero determinant; on the way, linear
// coordinates dual to r of its vectors give a basis triangular in them.

package real_discrete_subgroup

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateTriangularBasis — a subgroup of the real sequences with linear
// coordinates dual to r of its vectors, separating it on the first r entries,
// and finitely many of its vectors with coordinates in [0, 1], has r vectors
// generating it over the integers, triangular in the coordinates with positive
// diagonal: b(k) has the least positive k-th coordinate among the vectors the
// coordinates above k kill, which are finitely many up to the integer
// translates of the u(j) below k, and every such vector is an integer multiple
// of b(k) plus one killed from k on, so an induction on k expands it.
var CoordinateTriangularBasis = coordinateTriangularBasisThm{family.Add(registry.ProofEntry{
	Name: "CoordinateTriangularBasis",
	Key:  "prop_e0040f5f3f2b6b47",
	Build: family.Sections(Statement{
		Binders: "∀r:num. ∀L:set(num → real). ∀u:(num → num → real). ∀φ:(num → (num → real) → real).",
		Hypotheses: []string{
			"(λi:num. real_of_num(0)) ∈ L",
			"∀x y:num → real. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - y(i)) ∈ L",
			"∀j:num. j < r ⇒ u(j) ∈ L",
			"∀k:num. ∀x y:num → real. ∀a:real. φ(k, λi:num. x(i) - a * y(i)) = φ(k, x) - a * φ(k, y)",
			"∀k j:num. k < r ∧ j < r ⇒ φ(k, u(j)) = COND(k = j, &1, &0)",
			"∀x:num → real. x ∈ L ∧ (∀k:num. k < r ⇒ φ(k, x) = &0) ⇒ ∀i:num. i < r ⇒ x(i) = &0",
			"finite({x:num → real | x ∈ L ∧ (∀k:num. k < r ⇒ &0 ≤ φ(k, x) ∧ φ(k, x) ≤ &1)})",
		},
		Conclusion: "∃b:(num → num → real). " +
			"    (∀j:num. j < r ⇒ b(j) ∈ L) ∧ " +
			"    (∀x:num → real. " +
			"        x ∈ L ⇒ ∃c:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<r} real_of_int(c(j)) * b(j, i)) ∧ " +
			"    (∀i j:num. j < i ∧ i < r ⇒ φ(i, b(j)) = &0) ∧ " +
			"    (∀i:num. i < r ⇒ &0 < φ(i, b(i)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		integerMultiples := ctx.Lemma(Statement{
			Binders: "∀L:set(num → real). ∀v w:num → real. ∀t:int.",
			Hypotheses: []string{
				"(λi:num. real_of_num(0)) ∈ L",
				"∀x y:num → real. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - y(i)) ∈ L",
				"v ∈ L",
				"w ∈ L",
			},
			Conclusion: "(λi:num. v(i) - real_of_int(t) * w(i)) ∈ L",
		}, func(
			a *Argument,
			L *Expr[Set[Fun[Nat, Real]]],
			v, w *Expr[Fun[Nat, Real]],
			t *Expr[Int],
			zero, differences, vIn, wIn Fact,
		) {
			natural := a.Have(
				"v minus or plus a natural multiple of w lies in L",
				"∀n:num. (λi:num. v(i) - &n * w(i)) ∈ L ∧ (λi:num. v(i) + &n * w(i)) ∈ L",
				Derive(func(b *Argument) {
					b.Induct("n")
					b.Base(
						"at n = 0 both are v",
						Simp(Fwd(real_ring.MulLeftZero), Fwd(real_ring.SubRightZero), Fwd(real_ring.AddRightId)),
						By(vIn))
					b.Step(
						"one more copy of w is subtracted, or the difference 0 − w is",
						func(c *Argument, ih Fact) {
							less := c.Have(
								"v − (n + 1)·w is v − n·w minus w",
								"(λi:num. v(i) - &suc(n) * w(i)) = (λi:num. (v(i) - &n * w(i)) - w(i))",
								Funext(),
								StripQuant(),
								ByArith())
							more := c.Have(
								"v + (n + 1)·w is v + n·w minus 0 − w",
								"(λi:num. v(i) + &suc(n) * w(i)) = (λi:num. (v(i) + &n * w(i)) - (&0 - w(i)))",
								Funext(),
								StripQuant(),
								ByArith())
							c.Show(
								"L is closed under differences",
								By(
									ih,
									less,
									more,
									wIn,
									zero,
									differences.At(c.TermAs[Fun[Nat, Real]]("λi:num. v(i) - &n * w(i)"), w),
									differences.At(
										c.TermAs[Fun[Nat, Real]]("λi:num. v(i) + &n * w(i)"),
										c.TermAs[Fun[Nat, Real]]("λi:num. &0 - w(i)")),
									differences.At(c.TermAs[Fun[Nat, Real]]("λi:num. real_of_num(0)"), w)))
						})
				}))
			n, sign := a.ObtainAs[Nat](
				"t is a natural number or its negative",
				"∃n:num. real_of_int(t) = &n ∨ real_of_int(t) = -&n",
				By(real_int.RepresentativeIsPlusMinusNat))
			a.Cases(a.Term("real_of_int(t) = &n"))
			a.When(
				"for t = n it is v − n·w",
				func(b *Argument, positive Fact) {
					b.Show(
						"the natural case",
						By(Normalized, positive, natural.At(n)))
				})
			a.Otherwise(
				"for t = −n it is v + n·w",
				func(b *Argument, notPositive Fact) {
					negative := b.Have(
						"so t is −n",
						"real_of_int(t) = -&n",
						By(sign, notPositive))
					same := b.Have(
						"v − t·w is v + n·w",
						"(λi:num. v(i) - real_of_int(t) * w(i)) = (λi:num. v(i) + &n * w(i))",
						Funext(),
						Derive(func(c *Argument) {
							c.Fix("i")
							c.Show(
								"scale t = −n by w(i)",
								ByArith(Scaled(c.TermAs[Real]("w(i)"), negative)))
						}))
					b.Show(
						"the negative case",
						By(same, natural.At(n)))
				})
		})
		integerPart := ctx.Lemma("∀z:real. ∃t:int. real_of_int(t) ≤ z ∧ z < real_of_int(t) + &1",
			func(a *Argument, z *Expr[Real]) {
				a.Show(
					"an integer real is the image of an integer",
					By(rational.IntegerPart.At(z), real_int.IntOfRealMembership))
			})
		reduce := ctx.Lemma(Statement{
			Binders: "∀r:num. " +
				"∀L:set(num → real). " +
				"∀u:(num → num → real). " +
				"∀φ:(num → (num → real) → real). " +
				"∀m:num. " +
				"∀x:num → real.",
			Hypotheses: []string{
				"∀x y:num → real. ∀t:int. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - real_of_int(t) * y(i)) ∈ L",
				"∀j:num. j < r ⇒ u(j) ∈ L",
				"∀k:num. ∀x y:num → real. ∀a:real. φ(k, λi:num. x(i) - a * y(i)) = φ(k, x) - a * φ(k, y)",
				"∀k j:num. k < r ∧ j < r ⇒ φ(k, u(j)) = COND(k = j, &1, &0)",
				"m ≤ r",
				"x ∈ L",
			},
			Conclusion: "∃y:num → real. " +
				"    y ∈ L ∧ " +
				"    (∀i:num. i < m ⇒ &0 ≤ φ(i, y) ∧ φ(i, y) < &1) ∧ " +
				"    (∀i:num. m ≤ i ∧ i < r ⇒ φ(i, y) = φ(i, x))",
		}, func(
			a *Argument,
			r *Expr[Nat],
			L *Expr[Set[Fun[Nat, Real]]],
			u *Expr[Fun2[Nat, Nat, Real]],
			φ *Expr[Fun2[Nat, Fun[Nat, Real], Real]],
			multiples, reference, linear, dual Fact,
		) {
			a.Induct("m")
			a.Base(
				"below 0 nothing is asked: x itself",
				func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					given := b.Assume()
					b.Show(
						"x reduces itself",
						Witness(x),
						By(given, nat_order.LessThanZeroClause))
				})
			a.Step(
				"subtract the integer part of the m-th coordinate times u(m)",
				func(b *Argument, ih Fact) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"m + 1 ≤ r",
						"x ∈ L")
					mLe := b.Have(
						"so m ≤ r",
						"m ≤ r",
						ByArith(given[0]))
					mBelow := b.Have(
						"and m < r",
						"m < r",
						ByArith(given[0]))
					y, reduced := b.ObtainAs[Fun[Nat, Real]](
						"reduce the coordinates below m first",
						"∃y:num → real. "+
							"    y ∈ L ∧ "+
							"    (∀i:num. i < m ⇒ &0 ≤ φ(i, y) ∧ φ(i, y) < &1) ∧ "+
							"    (∀i:num. m ≤ i ∧ i < r ⇒ φ(i, y) = φ(i, x))",
						By(ih.At(x), mLe, given[1]))
					yParts := b.Conjuncts(
						reduced,
						"y ∈ L",
						"its coordinates below m lie in [0, 1)",
						"its coordinates from m on are those of x")
					t, floor := b.ObtainAs[Int](
						"t is the integer part of φ(m, y)",
						"∃t:int. real_of_int(t) ≤ φ(m, y) ∧ φ(m, y) < real_of_int(t) + &1",
						By(At(integerPart, b.TermAs[Real]("φ(m, y)"))))
					um := b.TermAs[Fun[Nat, Real]]("u(m)")
					change := b.Have(
						"subtracting t·u(m) lowers the m-th coordinate by t and keeps the others",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < r"},
							Conclusion: "φ(i, λj:num. y(j) - real_of_int(t) * u(m, j)) = " +
								"φ(i, y) - real_of_int(t) * COND(i = m, &1, &0)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							iBelow := c.Assume()
							c.Show(
								"φ(i) is linear and dual to u",
								ByArith(
									linear.At(i, y, um, b.TermAs[Real]("real_of_int(t)")),
									dual.At(i, b.TermAs[Nat]("m")),
									iBelow,
									mBelow))
						}))
					inL := b.Have(
						"y − t·u(m) lies in L",
						"(λi:num. y(i) - real_of_int(t) * u(m, i)) ∈ L",
						By(multiples.At(y, um, t), reference.At(b.TermAs[Nat]("m")), mBelow, yParts[0]))
					low := b.Have(
						"its coordinates below m + 1 lie in [0, 1)",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < suc(m)"},
							Conclusion: "&0 ≤ φ(i, λj:num. y(j) - real_of_int(t) * u(m, j)) ∧ " +
								"φ(i, λj:num. y(j) - real_of_int(t) * u(m, j)) < &1",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							iBelow := c.Assume()
							iR := c.Have(
								"so i lies below r",
								"i < r",
								ByArith(iBelow, given[0]))
							c.Cases(c.Term("i < m"))
							c.When(
								"below m the coordinate is unchanged",
								func(d *Argument, lt Fact) {
									d.Show(
										"it was already in [0, 1)",
										ByArith(lt, yParts[1].At(i), change.At(i), iR))
								})
							c.Otherwise(
								"at m the integer part is removed",
								func(d *Argument, notLt Fact) {
									d.Show(
										"φ(m, y) − t lies in [0, 1)",
										ByArith(notLt, iBelow, iR, change.At(i), floor))
								})
						}))
					high := b.Have(
						"its coordinates from m + 1 on are those of x",
						"∀i:num. suc(m) ≤ i ∧ i < r ⇒ φ(i, λj:num. y(j) - real_of_int(t) * u(m, j)) = φ(i, x)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							above := c.Assume()
							c.Show(
								"they are those of y",
								ByArith(above, change.At(i), yParts[2].At(i)))
						}))
					b.Show(
						"y − t·u(m) is the reduction below m + 1",
						Witness(b.TermAs[Fun[Nat, Real]]("λi:num. y(i) - real_of_int(t) * u(m, i)")),
						By(inL, low, high))
				})
		})
		span := ctx.Lemma(Statement{
			Binders: "∀r:num. " +
				"∀L:set(num → real). " +
				"∀φ:(num → (num → real) → real). " +
				"∀b:(num → num → real). " +
				"∀k:num. " +
				"∀x:num → real.",
			Hypotheses: []string{
				"∀x y:num → real. ∀t:int. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - real_of_int(t) * y(i)) ∈ L",
				"∀k:num. ∀x y:num → real. ∀a:real. φ(k, λi:num. x(i) - a * y(i)) = φ(k, x) - a * φ(k, y)",
				"∀x:num → real. x ∈ L ∧ (∀k:num. k < r ⇒ φ(k, x) = &0) ⇒ ∀i:num. i < r ⇒ x(i) = &0",
				"∀j:num. j < r ⇒ b(j) ∈ L ∧ (∀i:num. j < i ∧ i < r ⇒ φ(i, b(j)) = &0)",
				"∀p:num. ∀y:num → real. " +
					"    p < r ∧ y ∈ L ∧ (∀i:num. p < i ∧ i < r ⇒ φ(i, y) = &0) ⇒ " +
					"    ∃t:int. φ(p, λi:num. y(i) - real_of_int(t) * b(p, i)) = &0",
				"k ≤ r",
				"x ∈ L",
				"∀i:num. k ≤ i ∧ i < r ⇒ φ(i, x) = &0",
			},
			Conclusion: "∃c:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<k} real_of_int(c(j)) * b(j, i)",
		}, func(
			a *Argument,
			r *Expr[Nat],
			L *Expr[Set[Fun[Nat, Real]]],
			φ *Expr[Fun2[Nat, Fun[Nat, Real], Real]],
			b *Expr[Fun2[Nat, Nat, Real]],
			multiples, linear, separating, members, divisible Fact,
		) {
			a.Induct("k")
			a.Base(
				"a vector all of whose coordinates vanish is zero, the empty combination",
				func(s *Argument) {
					x := s.FixAs[Fun[Nat, Real]]("x")
					given := s.Assume()
					s.Show(
						"take the zero coefficients",
						Witness(s.TermAs[Fun[Nat, Int]]("λj:num. int_of_num(0)")),
						By(given, separating.At(x), nat_order.ZeroLessEq, real_sum.BelowClauses))
				})
			a.Step(
				"remove the right multiple of b(k) and combine the rest",
				func(s *Argument, ih Fact) {
					x := s.FixAs[Fun[Nat, Real]]("x")
					given := s.Conjuncts(
						s.Assume(),
						"k + 1 ≤ r",
						"x ∈ L",
						"the coordinates of x from k + 1 on vanish")
					k := s.TermAs[Nat]("k")
					kLe := s.Have(
						"so k ≤ r",
						"k ≤ r",
						ByArith(given[0]))
					kBelow := s.Have(
						"and k < r",
						"k < r",
						ByArith(given[0]))
					above := s.Have(
						"the coordinates of x above k vanish",
						"∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							over := c.Assume()
							from := c.Have(
								"so i ≥ k + 1",
								"suc(k) ≤ i",
								ByArith(over))
							c.Show(
								"they are coordinates from k + 1 on",
								By(given[2].At(i), from, over))
						}))
					t, divides := s.ObtainAs[Int](
						"some integer multiple of b(k) removes the k-th coordinate of x",
						"∃t:int. φ(k, λi:num. x(i) - real_of_int(t) * b(k, i)) = &0",
						By(divisible.At(k, x), kBelow, given[1], above))
					bk := s.Conjuncts(
						GroupPremises(kBelow, members.At(k)),
						"b(k) ∈ L",
						"the coordinates of b(k) above k vanish")
					bkTerm := s.TermAs[Fun[Nat, Real]]("b(k)")
					tReal := s.TermAs[Real]("real_of_int(t)")
					inL := s.Have(
						"x − t·b(k) lies in L",
						"(λi:num. x(i) - real_of_int(t) * b(k, i)) ∈ L",
						By(multiples.At(x, bkTerm, t), given[1], bk[0]))
					vanish := s.Have(
						"its coordinates from k on vanish",
						"∀i:num. k ≤ i ∧ i < r ⇒ φ(i, λj:num. x(j) - real_of_int(t) * b(k, j)) = &0",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							from := c.Assume()
							c.Cases(c.Term("k < i"))
							c.When(
								"above k both x and b(k) have vanishing coordinates",
								func(d *Argument, over Fact) {
									d.Show(
										"φ(i) is linear",
										ByArith(linear.At(i, x, bkTerm, tReal), bk[1].At(i), above.At(i), over, from))
								})
							c.Otherwise(
								"at k the multiple was chosen to remove it",
								func(d *Argument, notOver Fact) {
									same := d.Have(
										"i is k",
										"i = k",
										ByArith(notOver, from))
									d.Show(
										"by the choice of t",
										By(same, divides))
								})
						}))
					_, rest := s.ObtainAs[Fun[Nat, Int]](
						"by induction x − t·b(k) is an integer combination of b(0), …, b(k − 1)",
						"∃e:num → int. ∀i:num. "+
							"    i < r ⇒ x(i) - real_of_int(t) * b(k, i) = Σ_{j<k} real_of_int(e(j)) * b(j, i)",
						By(ih.At(s.TermAs[Fun[Nat, Real]]("λi:num. x(i) - real_of_int(t) * b(k, i)")), kLe, inL, vanish))
					s.Show(
						"x is the combination with t at k",
						Witness(s.TermAs[Fun[Nat, Int]]("λj:num. COND(j = k, t, e(j))")),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							iBelow := c.Assume()
							summand := c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(COND(j = k, t, e(j))) * b(j, i)")
							earlier := c.Have(
								"below k the coefficients are those of e",
								"Σ_{j<k} real_of_int(COND(j = k, t, e(j))) * b(j, i) = Σ_{j<k} real_of_int(e(j)) * b(j, i)",
								By(
									real_sum.Congruence.At(
										c.TermAs[Set[Nat]]("{j:num | j < k}"),
										summand,
										c.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(e(j)) * b(j, i)")),
									nat_order.LessThanIrrefl))
							c.Show(
								"the sum below k + 1 adds the term at k",
								ByArith(rest.At(i), earlier, iBelow, real_sum.BelowClauses.At(summand)))
						}))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			r *Expr[Nat],
			L *Expr[Set[Fun[Nat, Real]]],
			u *Expr[Fun2[Nat, Nat, Real]],
			φ *Expr[Fun2[Nat, Fun[Nat, Real], Real]],
			zero, differences, reference, linear, dual, separating, box Fact,
		) {
			multiples := a.Have(
				"L is closed under subtracting integer multiples",
				"∀x y:num → real. ∀t:int. x ∈ L ∧ y ∈ L ⇒ (λi:num. x(i) - real_of_int(t) * y(i)) ∈ L",
				By(integerMultiples, zero, differences))
			least := a.Have(
				"for each k < r some vector of L killed by the coordinates "+
					"above k has the least k-th coordinate in (0, 1]",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < r"},
					Conclusion: "∃b:num → real. " +
						"    b ∈ L ∧ " +
						"    (∀i:num. k < i ∧ i < r ⇒ φ(i, b) = &0) ∧ " +
						"    &0 < φ(k, b) ∧ " +
						"    φ(k, b) ≤ &1 ∧ " +
						"    (∀x:num → real. " +
						"        x ∈ L ∧ (∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0) ∧ &0 < φ(k, x) ∧ φ(k, x) ≤ &1 ⇒ " +
						"        φ(k, b) ≤ φ(k, x))",
				},
				Derive(func(s *Argument) {
					k := s.FixAs[Nat]("k")
					kBelow := s.Assume()
					kLe := s.Have(
						"so k ≤ r",
						"k ≤ r",
						ByArith(kBelow))
					reduced := s.Have(
						"each candidate has a copy in the unit box with the same k-th coordinate",
						Statement{
							Binders: "∀x:num → real.",
							Hypotheses: []string{
								"x ∈ L",
								"∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0",
								"&0 < φ(k, x)",
								"φ(k, x) ≤ &1",
							},
							Conclusion: "∃y:num → real. " +
								"    y ∈ L ∧ (∀i:num. i < r ⇒ &0 ≤ φ(i, y) ∧ φ(i, y) ≤ &1) ∧ φ(k, y) = φ(k, x)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							candidate := c.Conjuncts(
								c.Assume(),
								"x ∈ L",
								"its coordinates above k vanish",
								"its k-th coordinate is positive",
								"and at most 1")
							y, copied := c.ObtainAs[Fun[Nat, Real]](
								"reduce the coordinates of x below k",
								"∃y:num → real. "+
									"    y ∈ L ∧ "+
									"    (∀i:num. i < k ⇒ &0 ≤ φ(i, y) ∧ φ(i, y) < &1) ∧ "+
									"    (∀i:num. k ≤ i ∧ i < r ⇒ φ(i, y) = φ(i, x))",
								By(At(reduce, r, L, u, φ, k, x), multiples, reference, linear, dual, kLe, candidate[0]))
							yParts := c.Conjuncts(
								copied,
								"y ∈ L",
								"its coordinates below k lie in [0, 1)",
								"its coordinates from k on are those of x")
							bounded := c.Have(
								"all coordinates of y lie in [0, 1]",
								"∀i:num. i < r ⇒ &0 ≤ φ(i, y) ∧ φ(i, y) ≤ &1",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									iBelow := d.Assume()
									d.Cases(d.Term("i < k"))
									d.When(
										"below k by the reduction",
										func(e *Argument, lt Fact) {
											e.Show(
												"in [0, 1)",
												ByArith(lt, yParts[1].At(i)))
										})
									d.Otherwise(
										"from k on they are those of x",
										func(e *Argument, notLt Fact) {
											from := e.Have(
												"k ≤ i",
												"k ≤ i",
												ByArith(notLt))
											same := e.Have(
												"φ(i, y) = φ(i, x)",
												"φ(i, y) = φ(i, x)",
												By(yParts[2].At(i), from, iBelow))
											e.Cases(e.Term("k < i"))
											e.When(
												"above k they vanish",
												func(f *Argument, over Fact) {
													f.Show(
														"0 lies in [0, 1]",
														ByArith(same, candidate[1].At(i), over, iBelow))
												})
											e.Otherwise(
												"at k it is φ(k, x)",
												func(f *Argument, notOver Fact) {
													f.Show(
														"φ(k, x) lies in (0, 1]",
														ByArith(same, notOver, from, candidate[2], candidate[3]))
												})
										})
								}))
							c.Show(
								"y is the copy",
								Witness(y),
								By(yParts[0], bounded, yParts[2].At(k), nat_order.LessEqRefl, kBelow))
						}))
					V, vDef := s.LetAs[Set[Real]](
						"V",
						"{φ(k, x) | "+
							"    x:num → real | "+
							"    x ∈ L ∧ (∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0) ∧ &0 < φ(k, x) ∧ φ(k, x) ≤ &1}")
					inBox := s.Have(
						"V lies in the values of φ(k) on the unit box",
						"V ⊆ "+
							"image(λy:num → real. φ(k, y), "+
							"    {x:num → real | x ∈ L ∧ (∀k:num. k < r ⇒ &0 ≤ φ(k, x) ∧ φ(k, x) ≤ &1)})",
						BySets(vDef, reduced))
					finiteV := s.Have(
						"so V is finite",
						"finite(V)",
						By(box, inBox, finite_set.FiniteSubset, finite_set.FiniteImage))
					ukAbove := s.Have(
						"the coordinates of u(k) above k vanish",
						"∀i:num. k < i ∧ i < r ⇒ φ(i, u(k)) = &0",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							over := c.Assume()
							c.Show(
								"u is dual to φ",
								ByArith(dual.At(i, k), over, kBelow))
						}))
					ukUnit := s.Have(
						"the k-th coordinate of u(k) is 1, in (0, 1]",
						"&0 < φ(k, u(k)) ∧ φ(k, u(k)) ≤ &1",
						ByArith(dual.At(k, k), kBelow))
					candidate := s.Have(
						"u(k) is a candidate",
						"u(k) ∈ L ∧ (∀i:num. k < i ∧ i < r ⇒ φ(i, u(k)) = &0) ∧ &0 < φ(k, u(k)) ∧ φ(k, u(k)) ≤ &1",
						By(reference.At(k), kBelow, ukAbove, ukUnit))
					occupied := s.Have(
						"so V is not empty",
						"V ≠ ∅",
						BySets(vDef, candidate))
					attained := s.Conjuncts(
						GroupPremises(finiteV, occupied, real_sup_inf.InfFiniteAttained.At(V)),
						"the least member inf V lies in V",
						"and lies below every member")
					_, chosen := s.ObtainAs[Fun[Nat, Real]](
						"inf V is the k-th coordinate of a candidate b",
						"∃b:num → real. "+
							"    b ∈ L ∧ "+
							"    (∀i:num. k < i ∧ i < r ⇒ φ(i, b) = &0) ∧ "+
							"    &0 < φ(k, b) ∧ "+
							"    φ(k, b) ≤ &1 ∧ "+
							"    inf(V) = φ(k, b)",
						BySets(vDef, attained[0]))
					minimal := s.Have(
						"no candidate has a smaller k-th coordinate",
						Statement{
							Binders: "∀x:num → real.",
							Hypotheses: []string{
								"x ∈ L",
								"∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0",
								"&0 < φ(k, x)",
								"φ(k, x) ≤ &1",
							},
							Conclusion: "φ(k, b) ≤ φ(k, x)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							candidate := c.Assume()
							member := c.Have(
								"φ(k, x) lies in V",
								"φ(k, x) ∈ V",
								BySets(vDef, candidate))
							c.Show(
								"inf V lies below it",
								By(Normalized, attained[1].At(c.TermAs[Real]("φ(k, x)")), member, chosen))
						}))
					s.Show(
						"b is the least candidate",
						Witness(s.TermAs[Fun[Nat, Real]]("b")),
						By(chosen, minimal))
				}))
			_, picked := a.ObtainAs[Fun2[Nat, Nat, Real]](
				"choose such a vector b(k) for every k < r",
				"∃b:num → num → real. ∀k:num. "+
					"    k < r ⇒ "+
					"    b(k) ∈ L ∧ "+
					"    (∀i:num. k < i ∧ i < r ⇒ φ(i, b(k)) = &0) ∧ "+
					"    &0 < φ(k, b(k)) ∧ "+
					"    φ(k, b(k)) ≤ &1 ∧ "+
					"    (∀x:num → real. "+
					"        x ∈ L ∧ (∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0) ∧ &0 < φ(k, x) ∧ φ(k, x) ≤ &1 ⇒ "+
					"        φ(k, b(k)) ≤ φ(k, x))",
				By(least))
			divisible := a.Have(
				"the k-th coordinate of a vector killed above k is an integer multiple of that of b(k)",
				Statement{
					Binders: "∀k:num. ∀x:num → real.",
					Hypotheses: []string{
						"k < r",
						"x ∈ L",
						"∀i:num. k < i ∧ i < r ⇒ φ(i, x) = &0",
					},
					Conclusion: "∃t:int. φ(k, λi:num. x(i) - real_of_int(t) * b(k, i)) = &0",
				},
				Derive(func(s *Argument) {
					k := s.FixAs[Nat]("k")
					x := s.FixAs[Fun[Nat, Real]]("x")
					given := s.Conjuncts(
						s.Assume(),
						"k < r",
						"x ∈ L",
						"the coordinates of x above k vanish")
					bk := s.Conjuncts(
						GroupPremises(given[0], picked.At(k)),
						"b(k) ∈ L",
						"the coordinates of b(k) above k vanish",
						"its k-th coordinate is positive",
						"and at most 1",
						"and least among the candidates")
					t, floor := s.ObtainAs[Int](
						"t is the integer part of φ(k, x) / φ(k, b(k))",
						"∃t:int. real_of_int(t) ≤ φ(k, x) / φ(k, b(k)) ∧ φ(k, x) / φ(k, b(k)) < real_of_int(t) + &1",
						By(At(integerPart, s.TermAs[Real]("φ(k, x) / φ(k, b(k))"))))
					bkTerm := s.TermAs[Fun[Nat, Real]]("b(k)")
					tReal := s.TermAs[Real]("real_of_int(t)")
					remainder := s.Have(
						"the remainder φ(k, x − t·b(k)) lies in [0, φ(k, b(k)))",
						"&0 ≤ φ(k, λi:num. x(i) - real_of_int(t) * b(k, i)) ∧ "+
							"φ(k, λi:num. x(i) - real_of_int(t) * b(k, i)) < φ(k, b(k))",
						ByArith(linear.At(k, x, bkTerm, tReal), bk[2], floor))
					inL := s.Have(
						"x − t·b(k) lies in L",
						"(λi:num. x(i) - real_of_int(t) * b(k, i)) ∈ L",
						By(multiples.At(x, bkTerm, t), given[1], bk[0]))
					above := s.Have(
						"its coordinates above k vanish",
						"∀i:num. k < i ∧ i < r ⇒ φ(i, λj:num. x(j) - real_of_int(t) * b(k, j)) = &0",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							over := c.Assume()
							c.Show(
								"φ(i) is linear",
								ByArith(linear.At(i, x, bkTerm, tReal), bk[1].At(i), given[2].At(i), over))
						}))
					s.Show(
						"a positive remainder would be a candidate below b(k)",
						Witness(t),
						ByArith(
							remainder,
							bk[3],
							GroupPremises(
								inL, above, bk[4].At(s.TermAs[Fun[Nat, Real]]("λi:num. x(i) - real_of_int(t) * b(k, i)")))))
				}))
			members := a.Have(
				"each b(j) lies in L and its coordinates above j vanish",
				"∀j:num. j < r ⇒ b(j) ∈ L ∧ (∀i:num. j < i ∧ i < r ⇒ φ(i, b(j)) = &0)",
				By(picked))
			spanned := a.Have(
				"every vector of L is an integer combination of b(0), …, b(r − 1)",
				Statement{
					Binders:    "∀x:num → real.",
					Hypotheses: []string{"x ∈ L"},
					Conclusion: "∃c:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<r} real_of_int(c(j)) * b(j, i)",
				},
				Derive(func(s *Argument) {
					x := s.FixAs[Fun[Nat, Real]]("x")
					xIn := s.Assume()
					b := s.TermAs[Fun2[Nat, Nat, Real]]("b")
					vacuous := s.Have(
						"no coordinate from r on is asked to vanish",
						"∀i:num. r ≤ i ∧ i < r ⇒ φ(i, x) = &0",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"r ≤ i < r is impossible",
								ByArith(c.Assume()))
						}))
					s.Show(
						"induct up to r",
						By(
							At(span, r, L, φ, b, r, x),
							multiples,
							linear,
							separating,
							members,
							divisible,
							xIn,
							vacuous,
							nat_order.LessEqRefl))
				}))
			inL := a.Have(
				"each b(j) lies in L",
				"∀j:num. j < r ⇒ b(j) ∈ L",
				By(members))
			triangular := a.Have(
				"the coordinates of the b(j) are triangular",
				"∀i j:num. j < i ∧ i < r ⇒ φ(i, b(j)) = &0",
				Derive(func(s *Argument) {
					s.FixAs[Nat]("i")
					j := s.FixAs[Nat]("j")
					order := s.Assume()
					jBelow := s.Have(
						"so j lies below r",
						"j < r",
						ByArith(order))
					s.Show(
						"b(j) is killed by the coordinates above j",
						By(members.At(j), jBelow, order))
				}))
			positive := a.Have(
				"with positive diagonal",
				"∀i:num. i < r ⇒ &0 < φ(i, b(i))",
				By(picked))
			a.Show(
				"b is the basis",
				Witness(a.TermAs[Fun2[Nat, Nat, Real]]("b")),
				By(inL, spanned, triangular, positive))
		})
	}),
})}

// DiscreteFullRankBasis — a discrete subgroup of ℝʳ with r vectors of nonzero
// determinant has a basis of r vectors of nonzero
// determinant: the inverse Q of the matrix of the u(j) gives coordinates
// Σ Q(k, i)·x(i) dual to them, which separate the subgroup and keep the
// vectors with coordinates in [0, 1] in a box, so CoordinateTriangularBasis
// applies; each u(j) is an integer combination of the basis, so the matrix of
// the u(j) is that of the basis times an integer matrix, and the determinant
// of the product is the product of the determinants.
var DiscreteFullRankBasis = discreteFullRankBasisThm{family.Add(registry.ProofEntry{
	Name: "DiscreteFullRankBasis",
	Key:  "prop_2c1e0176f734d01a",
	Build: family.Theorem(Statement{
		Binders: "∀r:num. ∀L:set(num → real). ∀u:(num → num → real).",
		Hypotheses: []string{
			"real_discrete_subgroup(r, L)",
			"∀j:num. j < r ⇒ u(j) ∈ L",
			"determinant(real_ring, r, λi j:num. u(j, i)) ≠ &0",
		},
		Conclusion: "∃v:(num → num → real). " +
			"    (∀j:num. j < r ⇒ v(j) ∈ L) ∧ " +
			"    determinant(real_ring, r, λi j:num. v(j, i)) ≠ &0 ∧ " +
			"    (∀x:num → real. " +
			"        x ∈ L ⇒ ∃k:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<r} real_of_int(k(j)) * v(j, i))",
	}, func(
		a *Argument,
		r *Expr[Nat],
		L *Expr[Set[Fun[Nat, Real]]],
		u *Expr[Fun2[Nat, Nat, Real]],
		subgroup, reference, nonsingular Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(subgroup, RealDiscreteSubgroupDef),
			"0 lies in L",
			"L holds the difference of any two of its points",
			"the points of L vanish from r on",
			"a box holds finitely many points of L")
		zero, differences, discrete := parts[0], parts[1], parts[3]
		U := a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. u(j, i)")
		below := a.TermAs[Set[Nat]]("{i:num | i < r}")
		Q, inverted := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"the matrix U of the u(j) has a two-sided inverse Q",
			"∃Q:num → num → real. "+
				"    (∀i j:num. i < r ∧ j < r ⇒ Σ_{k<r} u(k, i) * Q(k, j) = COND(i = j, &1, &0)) ∧ "+
				"    (∀i j:num. i < r ∧ j < r ⇒ Σ_{k<r} Q(i, k) * u(j, k) = COND(i = j, &1, &0))",
			By(determinant.RealMatrixInverse.At(r, U), nonsingular))
		inv := a.Conjuncts(
			inverted,
			"UQ = I",
			"QU = I")
		linear := a.Have(
			"each coordinate x ↦ Σ_i Q(k, i)·x(i) is linear",
			"∀k:num. ∀x y:num → real. ∀a:real. "+
				"    Σ_{i<r} Q(k, i) * (x(i) - a * y(i)) = Σ_{i<r} Q(k, i) * x(i) - a * Σ_{i<r} Q(k, i) * y(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun[Nat, Real]]("y")
				scalar := b.FixAs[Real]("a")
				pointwise := b.Have(
					"termwise",
					"∀i:num. Q(k, i) * (x(i) - a * y(i)) = Q(k, i) * x(i) - a * (Q(k, i) * y(i))",
					StripQuant(),
					ByArith())
				qx := b.TermAs[Fun[Nat, Real]]("λi:num. Q(k, i) * x(i)")
				b.Show(
					"a sum of differences, the scalar pulled out",
					ByArith(
						pointwise,
						real_sum.CongruenceEverywhere.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(k, i) * (x(i) - a * y(i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Q(k, i) * x(i) - a * (Q(k, i) * y(i))")),
						real_sum.Sub.At(below, qx, b.TermAs[Fun[Nat, Real]]("λi:num. a * (Q(k, i) * y(i))")),
						real_sum.ScalarLeft.At(scalar, b.TermAs[Fun[Nat, Real]]("λi:num. Q(k, i) * y(i)"), below),
						num_segment.FiniteBelowStrict.At(r)))
			}))
		reconstruct := a.Have(
			"a vector is recovered from its coordinates",
			"∀x:num → real. ∀i:num. i < r ⇒ Σ_{k<r} u(k, i) * Σ_{l<r} Q(k, l) * x(l) = x(i)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				i := b.FixAs[Nat]("i")
				iBelow := b.Assume()
				b.Show(
					"U is a left inverse of Q, so it undoes Q",
					By(inv[0], iBelow, determinant.LeftInverseRecoversVector.At(r, Q, U, x, i)))
			}))
		separating := a.Have(
			"the coordinates separate L",
			Statement{
				Binders:    "∀x:num → real.",
				Hypotheses: []string{"x ∈ L", "∀k:num. k < r ⇒ Σ_{i<r} Q(k, i) * x(i) = &0"},
				Conclusion: "∀i:num. i < r ⇒ x(i) = &0",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				vanishing := b.Assume()
				i := b.FixAs[Nat]("i")
				iBelow := b.Assume()
				b.Show(
					"x(i) is a combination of zero coordinates",
					By(
						reconstruct.At(x, i),
						iBelow,
						vanishing,
						real_sum.EqZero.At(below, b.TermAs[Fun[Nat, Real]]("λk:num. u(k, i) * Σ_{l<r} Q(k, l) * x(l)")),
						real_ring.MulRightZero))
			}))
		bounded := a.Have(
			"coordinates in [0, 1] bound every entry by the total of the |u(k, j)|",
			Statement{
				Binders: "∀x:num → real. ∀i:num.",
				Hypotheses: []string{
					"i < r",
					"∀k:num. k < r ⇒ &0 ≤ Σ_{l<r} Q(k, l) * x(l) ∧ Σ_{l<r} Q(k, l) * x(l) ≤ &1",
				},
				Conclusion: "|x(i)| ≤ Σ_{j<r} Σ_{k<r} |u(k, j)|",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				i := b.FixAs[Nat]("i")
				given := b.Conjuncts(
					b.Assume(),
					"i < r",
					"the coordinates of x lie in [0, 1]")
				termwise := b.Have(
					"each term is at most |u(k, i)|",
					"∀k:num. k < r ⇒ |u(k, i) * Σ_{l<r} Q(k, l) * x(l)| ≤ |u(k, i)|",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						kBelow := c.Assume()
						c.Show(
							"a coordinate in [0, 1] shrinks the factor",
							ByArith(given[1].At(k), kBelow))
					}))
				dominated := b.Have(
					"so the combination is at most the column total",
					"|Σ_{k<r} u(k, i) * Σ_{l<r} Q(k, l) * x(l)| ≤ Σ_{k<r} |u(k, i)|",
					By(
						termwise,
						real_sum.Dominated.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λk:num. u(k, i) * Σ_{l<r} Q(k, l) * x(l)"),
							b.TermAs[Fun[Nat, Real]]("λk:num. |u(k, i)|")),
						num_segment.FiniteBelowStrict))
				columns := b.TermAs[Fun[Nat, Real]]("λj:num. Σ_{k<r} |u(k, j)|")
				nonnegative := b.Have(
					"the column totals are nonnegative",
					"∀j:num. j ∈ {j:num | j < r} ⇒ &0 ≤ Σ_{k<r} |u(k, j)|",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Show(
							"a sum of absolute values",
							By(
								real_sum.Nonneg.At(below, c.TermAs[Fun[Nat, Real]]("λk:num. |u(k, j)|")),
								real_sgn_abs.AbsNonneg))
					}))
				column := b.Have(
					"the column total at i is at most the sum of all of them",
					"Σ_{k<r} |u(k, i)| ≤ Σ_{j<r} Σ_{k<r} |u(k, j)|",
					By(
						nonnegative,
						given[0],
						real_sum.TermBound.At(below, columns, b.TermAs[Real]("Σ_{j<r} Σ_{k<r} |u(k, j)|"), i),
						num_segment.FiniteBelowStrict,
						real_order_ring.LessEqRefl))
				b.Show(
					"x(i) is that combination",
					ByArith(reconstruct.At(x, i), given[0], dominated, column))
			}))
		inBall := a.Have(
			"the vectors with coordinates in [0, 1] lie in a ball",
			"{x:num → real | "+
				"    x ∈ L ∧ (∀k:num. k < r ⇒ &0 ≤ Σ_{i<r} Q(k, i) * x(i) ∧ Σ_{i<r} Q(k, i) * x(i) ≤ &1)} ⊆ "+
				"{x:num → real | x ∈ L ∧ (∀i:num. i < r ⇒ |x(i)| ≤ Σ_{j<r} Σ_{k<r} |u(k, j)|)}",
			BySets(bounded))
		finiteBox := a.Have(
			"so they are finitely many",
			"finite({x:num → real | "+
				"        x ∈ L ∧ (∀k:num. k < r ⇒ &0 ≤ Σ_{i<r} Q(k, i) * x(i) ∧ Σ_{i<r} Q(k, i) * x(i) ≤ &1)})",
			By(discrete.At(a.TermAs[Real]("Σ_{j<r} Σ_{k<r} |u(k, j)|")), inBall, finite_set.FiniteSubset))
		_, basis := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"the coordinates give L a basis b",
			"∃b:(num → num → real). "+
				"    (∀j:num. j < r ⇒ b(j) ∈ L) ∧ "+
				"    (∀x:num → real. "+
				"        x ∈ L ⇒ ∃c:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<r} real_of_int(c(j)) * b(j, i))",
			By(
				At(
					CoordinateTriangularBasis,
					r,
					L,
					u,
					a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λk:num. λx:num → real. Σ_{i<r} Q(k, i) * x(i)")),
				zero,
				differences,
				reference,
				linear,
				inv[1],
				separating,
				finiteBox))
		spans := a.Conjuncts(
			basis,
			"each b(j) lies in L",
			"every vector of L is an integer combination of them")
		_, coefficients := a.ObtainAs[Fun2[Nat, Nat, Int]](
			"in particular each u(j) is",
			"∃K:num → num → int. ∀j:num. "+
				"    j < r ⇒ ∀i:num. i < r ⇒ u(j, i) = Σ_{k<r} real_of_int(K(j, k)) * b(k, i)",
			By(reference, spans[1]))
		B, bDef := a.LetAs[Fun2[Nat, Nat, Real]]("B", "λi:num. λk:num. COND(i < r ∧ k < r, b(k, i), &0)")
		M, mDef := a.LetAs[Fun2[Nat, Nat, Real]](
			"M", "λk:num. λj:num. COND(k < r ∧ j < r, real_of_int(K(j, k)), &0)")
		square := a.Have(
			"B and M are matrices over the reals",
			"matrix_over(real_ring, r, B) ∧ matrix_over(real_ring, r, M)",
			bDef.Rw(),
			mDef.Rw(),
			Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		product := a.Have(
			"U = BM below r",
			"∀i j:num. i < r ∧ j < r ⇒ matrix_product(real_ring, r, B, M, i, j) = u(j, i)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				inside := b.Assume()
				termwise := b.Have(
					"termwise",
					"∀k:num. k ∈ {k:num | k < r} ⇒ B(i, k) * M(k, j) = real_of_int(K(j, k)) * b(k, i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						kIn := c.Assume()
						c.Show(
							"inside the block",
							ByArith(bDef, mDef, kIn, inside))
					}))
				b.Show(
					"the entry is the expansion of u(j) at i",
					Simp(Fwd(matrix.MatrixProductDef), Fwd(real_ring.RealRingDef)),
					By(
						coefficients.At(j, i),
						termwise,
						inside,
						real_sum.RealModuleSum,
						num_segment.FiniteBelowStrict,
						real_sum.Congruence.At(
							below,
							b.TermAs[Fun[Nat, Real]]("λk:num. B(i, k) * M(k, j)"),
							b.TermAs[Fun[Nat, Real]]("λk:num. real_of_int(K(j, k)) * b(k, i)"))))
			}))
		realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
		multiplied := a.Have(
			"det U = det B · det M",
			"determinant(real_ring, r, λi j:num. u(j, i)) = "+
				"determinant(real_ring, r, B) * determinant(real_ring, r, M)",
			By(
				product,
				square,
				determinant.DeterminantSquareAgree.At(
					realRing, r, U, a.TermAs[Fun2[Nat, Nat, Real]]("matrix_product(real_ring, r, B, M)")),
				determinant.DeterminantMultiplicative.Read(real_ring.CommRingOn).At(r, B, M)))
		same := a.Have(
			"B is the matrix of the b(j) cut to r × r",
			"determinant(real_ring, r, λi j:num. b(j, i)) = determinant(real_ring, r, B)",
			By(
				bDef,
				determinant.DeterminantSquareAgree.At(
					realRing, r, a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. b(j, i)"), B)))
		nonsingularB := a.Have(
			"so det B ≠ 0",
			"determinant(real_ring, r, λi j:num. b(j, i)) ≠ &0",
			By(nonsingular, same, multiplied, real_ring.MulLeftZero))
		a.Show(
			"b is the basis",
			Witness(a.TermAs[Fun2[Nat, Nat, Real]]("b")),
			By(spans[0], nonsingularB, spans[1]))
	}),
})}

// DiscreteLatticeBasis — a discrete subgroup of ℝʳ that comes within R of
// every point, coordinate by coordinate, has a basis of r vectors of nonzero
// determinant: its vectors within R of N·e(j), N = r·R + 1, form a matrix
// within R of N times the identity, nonsingular by diagonal dominance, and
// DiscreteFullRankBasis turns them into a basis.
var DiscreteLatticeBasis = discreteLatticeBasisThm{family.Add(registry.ProofEntry{
	Name: "DiscreteLatticeBasis",
	Key:  "prop_7d17956d637f6ea5",
	Build: family.Theorem(Statement{
		Binders: "∀r:num. ∀L:set(num → real). ∀R:real.",
		Hypotheses: []string{
			"real_discrete_subgroup(r, L)",
			"∀y:num → real. ∃x:num → real. x ∈ L ∧ (∀i:num. i < r ⇒ |x(i) - y(i)| ≤ R)",
		},
		Conclusion: "∃v:(num → num → real). " +
			"    (∀j:num. j < r ⇒ v(j) ∈ L) ∧ " +
			"    determinant(real_ring, r, λi j:num. v(j, i)) ≠ &0 ∧ " +
			"    (∀x:num → real. " +
			"        x ∈ L ⇒ ∃k:(num → int). ∀i:num. i < r ⇒ x(i) = Σ_{j<r} real_of_int(k(j)) * v(j, i))",
	}, func(
		a *Argument,
		r *Expr[Nat],
		L *Expr[Set[Fun[Nat, Real]]],
		R *Expr[Real],
		subgroup, dense Fact,
	) {
		approximated := a.Have(
			"L has a vector within R of N·e(j) for each j",
			"∀j:num. ∃x:num → real. x ∈ L ∧ (∀i:num. i < r ⇒ |x(i) - COND(i = j, &r * R + &1, &0)| ≤ R)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"approximate N·e(j)",
					By(dense.At(b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, &r * R + &1, &0)"))))
			}))
		_, chosen := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"choose one such vector u(j) for every j",
			"∃u:num → num → real. ∀j:num. "+
				"    u(j) ∈ L ∧ (∀i:num. i < r ⇒ |u(j, i) - COND(i = j, &r * R + &1, &0)| ≤ R)",
			By(approximated))
		u := a.TermAs[Fun2[Nat, Nat, Real]]("u")
		gap := a.Have(
			"r·R < N",
			"&r * R < &r * R + &1",
			ByArith())
		nonsingular := a.Have(
			"the matrix of the u(j) is within R of N times the identity, so nonsingular",
			"determinant(real_ring, r, λi j:num. u(j, i)) ≠ &0",
			By(
				At(
					determinant.DiagonalDominanceNonsingular,
					r,
					a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λk:num. u(k, i)"),
					a.TermAs[Real]("&r * R + &1"),
					R),
				chosen,
				gap))
		members := a.Have(
			"each u(j) lies in L",
			"∀j:num. j < r ⇒ u(j) ∈ L",
			By(chosen))
		a.Show(
			"a discrete subgroup with r independent vectors has a basis",
			By(DiscreteFullRankBasis.At(r, L, u), subgroup, members, nonsingular))
	}),
})}
