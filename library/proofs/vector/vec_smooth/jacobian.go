// jacobian.go — the Jacobian: the matrix of partial derivatives, an m × n
// matrix, acts as the derivative, the Jacobian of a composite is the
// product of the Jacobians, and the square Jacobian, a matrix over ℝ's
// ring, has a determinant that multiplies along composites. A
// diffeomorphism has an inverse that is one, and its Jacobian determinant
// has no zero; a smooth map whose Jacobian determinant is not zero at a
// point is a diffeomorphism near it, the inverse function theorem.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// JacobianDerivative — the Jacobian matrix of a map of class C¹ acts as its
// derivative: row i of the matrix is the gradient of the coordinate fᵢ for
// i < m and zero past m, so acting on u it pairs u with each gradient, the
// derivative ContinuouslyDifferentiableDerivative gives.
var JacobianDerivative = jacobianDerivativeThm{family.Add(registry.ProofEntry{
	Name: "JacobianDerivative",
	Key:  "prop_1ad3170157f55301",
	Reading: "Only the first m coordinates of f are read, by both sides; " +
		"U open gives the ball about x on which the partial derivatives exist.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"x ∈ U",
		},
		Conclusion: "vec_derivative_at⟨n, m⟩(f, x, matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, x)))",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			x *Vec[Real, DimN],
			openU, classOne, inU Fact,
		) {
			acts := a.Have(
				"the Jacobian matrix acts on u by pairing it with the "+
					"gradient of each coordinate fᵢ, i < m, and by 0 past m",
				"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, x)) = "+
					"λu:(num → real). λi:num. "+
					"    COND(i < m, ⟪λj:num. partial_derivative(λy:(num → real). f(y)(i), j, x), u⟫_n, &0)",
				Derive(func(b *Argument) {
					b.Do(Funext())
					b.FixAs[Fun[Nat, Real]]("u")
					b.FixAs[Nat]("i")
					b.Do(Simp(Fwd(matrix.MatrixActDef), Fwd(JacobianMatrixDef), Fwd(euclidean.DotIsSum)))
					b.Cases(b.Term("i < m"))
					b.When(
						"for i < m, row i is the gradient of fᵢ on the first n coordinates",
						func(c *Argument, below Fact) {
							c.Show(
								"so the two sums over j < n agree term by term",
								By(below, real_sum.Congruence))
						})
					b.Otherwise(
						"past m, row i is zero",
						func(c *Argument, past Fact) {
							c.Show(
								"so is its pairing with u, a sum of zeros",
								By(past, real_sum.EqZero, real_ring.MulLeftZero))
						})
				}))
			a.Show(
				"so the Jacobian matrix acting is the derivative of f at x that class C¹ of its coordinates gives",
				By(acts, openU, classOne, inU, ContinuouslyDifferentiableDerivative.At(U, f, x)))
		}),
})}

// JacobianChain — the Jacobian matrix of a composite of maps with
// coordinates of class C¹ is the product of their Jacobian matrices: entry
// by entry, inside the k × n block the chain rule at the coordinate hₗ
// gives row l of h's Jacobian at f(x) against column j of f's at x, and
// outside it both sides vanish, the left by definition and every term of
// the right through a zero factor.
var JacobianChain = jacobianChainThm{family.Add(registry.ProofEntry{
	Name: "JacobianChain",
	Key:  "prop_63e8ab9ee700bbfa",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. ∀U V:set(num → real). ∀f h:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(m)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
			"vec_continuously_differentiable_map_on⟨m, k⟩(V, 1, h)",
			"x ∈ U",
		},
		Conclusion: "vec_jacobian_matrix⟨n, k⟩(h ∘ f, x) = " +
			"matrix_mul(m, vec_jacobian_matrix⟨m, k⟩(h, f(x)), vec_jacobian_matrix⟨n, m⟩(f, x))",
		Abbrev: Abbrev{
			{Name: "outerJacobian", Text: "vec_jacobian_matrix⟨m, k⟩(h, f(x))"},
			{Name: "innerJacobian", Text: "vec_jacobian_matrix⟨n, m⟩(f, x)"},
		},
	},
		func(
			a *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			h *VecFun[Real, DimM, DimK],
			x *Vec[Real, DimN],
			openU, openV, classF, maps, classH, inU Fact,
		) {
			a.Do(Funext())
			l := a.FixAs[Nat]("l")
			j := a.FixAs[Nat]("j")
			fx := f.Apply(x)
			product := a.Have(
				"entry (l, j) of the product is row l of h's Jacobian against column j of f's",
				"matrix_mul(m, «outerJacobian», «innerJacobian», l, j) = "+
					"Σ_{i<m} «outerJacobian»(l, i) * «innerJacobian»(i, j)",
				Simp(Fwd(matrix.MatrixMulDef), Fwd(euclidean.DotIsSum), Fwd(matrix.TransposeDef)),
				Refl())
			a.Cases(a.Term("l < k ∧ j < n"))
			a.When(
				"inside the k × n block the entry is the chain rule at the coordinate hₗ",
				func(b *Argument, inside Fact) {
					coordinate := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). h(z)(l)")
					coordinatesH := b.Unfolded(classH, ContinuouslyDifferentiableMapOnDef)
					termwise := b.Have(
						"there each term of the chain rule's sum is an entry of h's Jacobian times one of f's",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < m"},
							Conclusion: "partial_derivative(λz:(num → real). h(z)(l), i, f(x)) * " +
								"partial_derivative(λy:(num → real). f(y)(i), j, x) = " +
								"«outerJacobian»(l, i) * «innerJacobian»(i, j)",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"both entries lie inside their blocks",
								By(below, inside, JacobianMatrixDef.At(h, fx, l, i), JacobianMatrixDef.At(f, x, i, j)))
						}))
					b.Show(
						"so the composite's entry is row l against column j",
						CalcEq(
							Leg(
								b.Term("partial_derivative(λy:(num → real). h(f(y))(l), j, x)"),
								"entry (l, j) of the Jacobian of h ∘ f is ∂ⱼ(hₗ ∘ f)(x)",
								Simp(Fwd(JacobianMatrixDef), Fwd(functions.ComposeApply))),
							Leg(
								b.Term("Σ_{i<m} partial_derivative(λz:(num → real). h(z)(l), i, f(x)) * "+
									"partial_derivative(λy:(num → real). f(y)(i), j, x)"),
								"the chain rule, hₗ and the coordinates of f being of class C¹",
								By(
									PartialDerivativeValue,
									PartialDerivativeChain.At(U, V, f, coordinate, j, x),
									openU,
									openV,
									maps,
									classF,
									coordinatesH.At(l),
									inU,
									inside)),
							Leg(
								b.Term("Σ_{i<m} «outerJacobian»(l, i) * «innerJacobian»(i, j)"),
								"the sums agree term by term",
								By(termwise, real_sum.Congruence)),
							FinalLeg(
								"which is entry (l, j) of the product",
								By(product))))
				})
			a.Otherwise(
				"outside the block the entry is zero, and so is every term of row l against column j",
				func(b *Argument, outside Fact) {
					composite := b.VecFunAs[Real, DimN, DimK]("h ∘ f")
					vanish := b.Have(
						"each term has a zero factor: row l of h's Jacobian is zero past k, column j of f's past n",
						"∀i:num. «outerJacobian»(l, i) * «innerJacobian»(i, j) = &0",
						b.ForEach(func(i *Expr[Nat]) Action {
							return By(
								outside,
								JacobianMatrixDef.At(h, fx, l, i),
								JacobianMatrixDef.At(f, x, i, j),
								real_ring.MulLeftZero,
								real_ring.MulRightZero)
						}))
					b.Show(
						"so both sides are zero",
						CalcEq(
							Leg(
								b.TermAs[Real]("&0"),
								"entry (l, j) of the Jacobian of h ∘ f lies outside its block",
								By(outside, JacobianMatrixDef.At(composite, x, l, j))),
							Leg(
								b.Term("Σ_{i<m} «outerJacobian»(l, i) * «innerJacobian»(i, j)"),
								"a sum of zeros",
								By(vanish, real_sum.EqZero)),
							FinalLeg(
								"which is entry (l, j) of the product",
								By(product))))
				})
		}),
})}

// JacobianMatrixOver — the square Jacobian matrix is a matrix over ℝ's
// ring, as the laws of determinants ask of their matrices: its entries
// are reals, and by definition it vanishes outside its n × n block.
var JacobianMatrixOver = jacobianMatrixOverThm{family.Add(registry.ProofEntry{
	Name: "JacobianMatrixOver",
	Key:  "prop_a5dc6e9e1e9a6876",
	Build: family.Theorem(
		"∀n:num. ∀f:((num → real) → num → real). ∀x:(num → real). "+
			"    matrix_over(real_ring, n, vec_jacobian_matrix⟨n, n⟩(f, x))",
		func(a *Argument, n *Expr[Nat], f *VecFun[Real, DimN, DimN], x *Vec[Real, DimN]) {
			a.Show(
				"its entries are reals, and an entry past n in either index lies outside the block",
				Simp(
					Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)),
					Fwd(JacobianMatrixDef),
					Fwd(real_ring.RealRingDef)),
				By(set_basic.InUniv, nat_order.NotLessThan))
		}),
})}

// JacobianIsMatrix — the Jacobian matrix of a map of ℝⁿ into ℝᵐ is an
// m × n matrix: by definition its rows past m are zero, and each row is an
// n-vector, zero past column n.
var JacobianIsMatrix = jacobianIsMatrixThm{family.Add(registry.ProofEntry{
	Name: "JacobianIsMatrix",
	Key:  "prop_dc63244242063212",
	Build: family.Theorem(
		"∀n m:num. ∀f:((num → real) → num → real). ∀x:(num → real). "+
			"    matrix⟨m, n⟩(vec_jacobian_matrix⟨n, m⟩(f, x))",
		func(a *Argument, n, m *Expr[Nat], f *VecFun[Real, DimN, DimM], x *Vec[Real, DimN]) {
			a.Do(
				Simp(Fwd(matrix.MatrixDef)),
				SplitConj(
					Case(
						"the rows past m vanish",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							outside := b.Assume()
							b.Do(
								Funext(),
								Simp(Fwd(JacobianMatrixDef), Fwd(vec_space.VecZeroDef)),
								ByArith(outside))
						})),
					Case(
						"each row is an n-vector",
						Simp(Fwd(JacobianMatrixDef), Fwd(vec_space.VecDef)),
						ByArith()),
				))
		}),
})}

// JacobianOpenLocal — two maps that agree on an open set have the same
// Jacobian matrix at each of its points: inside the m × n block an entry
// is a partial derivative at x of a coordinate of the map, and the
// coordinates of the two maps agree on the open set, so
// PartialDerivativeOpenLocal gives the same entry; outside the block both
// entries are zero.
var JacobianOpenLocal = jacobianOpenLocalThm{family.Add(registry.ProofEntry{
	Name: "JacobianOpenLocal",
	Key:  "prop_a01f2dbf3ca55a39",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f g:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). y ∈ U ⇒ f(y) = g(y)",
			"x ∈ U",
		},
		Conclusion: "vec_jacobian_matrix⟨n, m⟩(f, x) = vec_jacobian_matrix⟨n, m⟩(g, x)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f, g *VecFun[Real, DimN, DimM],
			x *Vec[Real, DimN],
			open, agree, inU Fact,
		) {
			a.Do(Funext())
			i := a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			a.Cases(a.Term("i < m ∧ j < n"))
			a.When(
				"inside the block both entries are ∂ⱼ at x of the i-th coordinates, which agree on U",
				func(b *Argument, inside Fact) {
					b.Show(
						"by PartialDerivativeOpenLocal at the two coordinates",
						By(
							open,
							agree,
							inU,
							inside,
							JacobianMatrixDef.At(f, x, i, j),
							JacobianMatrixDef.At(g, x, i, j),
							PartialDerivativeOpenLocal.At(
								n,
								U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(y)(i)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(y)(i)"),
								j,
								x)))
				})
			a.Otherwise(
				"outside the block both entries are zero",
				func(b *Argument, outside Fact) {
					b.Show(
						"by the definition of the Jacobian matrix",
						By(Normalized, outside, JacobianMatrixDef.At(f, x, i, j), JacobianMatrixDef.At(g, x, i, j)))
				})
		}),
})}

// JacobianConvexLocal — two maps of class C¹ on an open set U that agree on
// a convex set C have Jacobians at a point x of U and C that agree on every
// difference u − v of two n-vectors of C, though C may have no interior and
// the two Jacobians may differ in the directions that leave it. Each Jacobian
// acts as the derivative at x (JacobianDerivative); for y in C the segment
// from x to y lies in C (convex.Segment), where the maps agree, so the two
// derivatives agree at y − x (vec_derivative.DerivativeSegmentAgree); and
// u − v = (u − x) − (v − x), on which both linear actions split.
var JacobianConvexLocal = jacobianConvexLocalThm{family.Add(registry.ProofEntry{
	Name: "JacobianConvexLocal",
	Key:  "prop_d39fb8a29c10de33",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀U C:set(num → real). " +
			"∀f g:((num → real) → num → real). " +
			"∀x u v:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, g)",
			"convex(C)",
			"∀y:(num → real). y ∈ C ⇒ f(y) = g(y)",
			"x ∈ U",
			"x ∈ C",
			"u ∈ C",
			"v ∈ C",
			"vec⟨n⟩(u)",
			"vec⟨n⟩(v)",
		},
		Conclusion: "«Jf»(u - v) = «Jg»(u - v)",
		Abbrev: Abbrev{
			{Name: "Jf", Text: "matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(f, x))"},
			{Name: "Jg", Text: "matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(g, x))"},
		},
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		U, C *Expr[Set[Fun[Nat, Real]]],
		f, g *VecFun[Real, DimN, DimM],
		x, u, v *Vec[Real, DimN],
		open, classF, classG, convexity, agree, xInU, xInC, uIn, vIn, uVec, vVec Fact,
	) {
		derivativeF := a.Have(
			"the Jacobian of f at x acts as its derivative",
			"vec_derivative_at⟨n, m⟩(f, x, «Jf»)",
			By(open, classF, xInU, JacobianDerivative.At(U, f, x)))
		derivativeG := a.Have(
			"and the Jacobian of g as g's",
			"vec_derivative_at⟨n, m⟩(g, x, «Jg»)",
			By(open, classG, xInU, JacobianDerivative.At(U, g, x)))
		point := a.Have(
			"x is an n-vector",
			"vec⟨n⟩(x)",
			By(a.Unfolded(derivativeF, vec_derivative.VecDerivativeAtDef)))
		jf := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«Jf»")
		jg := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«Jg»")
		directions := a.Have(
			"the two Jacobians agree on the direction from x to each n-vector of C",
			"∀y:(num → real). y ∈ C ∧ vec⟨n⟩(y) ⇒ «Jf»(y - x) = «Jg»(y - x)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				held := b.Conjuncts(
					b.Assume(),
					"y lies in C",
					"y is an n-vector")
				segment := b.Have(
					"f and g agree on the segment from x to y, which lies in C",
					"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ f(x + t • (y - x)) = g(x + t • (y - x))",
					Derive(func(c *Argument) {
						c.FixAs[Real]("t")
						between := c.Assume()
						average := c.Have(
							"x + t • (y − x) is the average (1 − t) • x + t • y",
							"x + t • (y - x) = (&1 - t) • x + t • y",
							Funext(),
							Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.VecSubDef)),
							ByArith())
						inC := c.Have(
							"which C, being convex, holds",
							"x + t • (y - x) ∈ C",
							average.Rw(),
							By(convexity, xInC, held[0], between, convex.Segment.At(C)))
						c.Show(
							"and there f and g agree",
							By(inC, agree.At(c.TermAs[Fun[Nat, Real]]("x + t • (y - x)"))))
					}))
				direction := b.Have(
					"y − x is an n-vector",
					"vec⟨n⟩(y - x)",
					By(held[1], point, At(vec_space.VecSub.Read(real_ring.CommRing), n, y, x)))
				b.Show(
					"so the two derivatives agree at y − x",
					By(
						segment,
						direction,
						derivativeF,
						derivativeG,
						At(
							vec_derivative.DerivativeSegmentAgree, n, m, f, g, jf, jg, x, b.TermAs[Fun[Nat, Real]]("y - x"))))
			}))
		difference := a.Have(
			"u − v is the difference of the directions from x to u and to v",
			"u - v = (u - x) - (v - x)",
			Funext(),
			Simp(Fwd(vec_space.VecSubDef)),
			ByArith())
		a.Show(
			"each Jacobian acts linearly, so it carries u − v to the difference of its values there",
			difference.Rw(),
			By(
				directions.At(u),
				directions.At(v),
				uIn,
				vIn,
				uVec,
				vVec,
				At(
					matrix.MatrixActLinear.Read(real_ring.CommRing),
					n,
					a.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨n, m⟩(f, x)")),
				At(
					matrix.MatrixActLinear.Read(real_ring.CommRing),
					n,
					a.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨n, m⟩(g, x)")),
				At(
					vec_space.LinearSub.Read(real_ring.CommRing),
					jf,
					a.TermAs[Fun[Nat, Real]]("u - x"),
					a.TermAs[Fun[Nat, Real]]("v - x")),
				At(
					vec_space.LinearSub.Read(real_ring.CommRing),
					jg,
					a.TermAs[Fun[Nat, Real]]("u - x"),
					a.TermAs[Fun[Nat, Real]]("v - x"))))
	}),
})}

// JacobianDeterminantChain — the Jacobian determinant of a composite is
// the product of the Jacobian determinants: the Jacobian matrix of h ∘ f
// is the product of the two Jacobian matrices, which on ℝ, the whole
// carrier of its ring, is the ring's matrix product, and the determinant
// of a product of matrices over a commutative ring is the product of the
// determinants.
var JacobianDeterminantChain = jacobianDeterminantChainThm{family.Add(registry.ProofEntry{
	Name: "JacobianDeterminantChain",
	Key:  "prop_22917239238a1e69",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀f h:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_map_on⟨n, n⟩(U, 1, f)",
			"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
			"vec_continuously_differentiable_map_on⟨n, n⟩(V, 1, h)",
			"x ∈ U",
		},
		Conclusion: "vec_jacobian_determinant⟨n⟩(h ∘ f, x) = " +
			"vec_jacobian_determinant⟨n⟩(h, f(x)) * vec_jacobian_determinant⟨n⟩(f, x)",
		Abbrev: Abbrev{
			{Name: "outerJacobian", Text: "vec_jacobian_matrix⟨n, n⟩(h, f(x))"},
			{Name: "innerJacobian", Text: "vec_jacobian_matrix⟨n, n⟩(f, x)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f, h *VecFun[Real, DimN, DimN],
			x *Vec[Real, DimN],
			openU, openV, classF, maps, classH, inU Fact,
		) {
			outer := a.MatAs[Real, DimN, DimN]("«outerJacobian»")
			inner := a.MatAs[Real, DimN, DimN]("«innerJacobian»")
			a.Show(
				"the determinant carries the product of the Jacobians to the product of their determinants",
				CalcEq(
					Leg(
						a.TermAs[Real]("determinant(real_ring, n, matrix_mul(n, «outerJacobian», «innerJacobian»))"),
						"the Jacobian matrix of h ∘ f is the product of the Jacobian matrices",
						By(
							JacobianDeterminantDef,
							JacobianChain.At(U, V, f, h, x),
							openU,
							openV,
							classF,
							maps,
							classH,
							inU)),
					Leg(
						a.TermAs[Real](
							"determinant(real_ring, n, matrix_product(real_ring, n, «outerJacobian», «innerJacobian»))"),
						"ℝ's ring has all of ℝ for its carrier, so that product is the ring's matrix product",
						By(matrix.MatrixProductAgrees.Read(real_ring.CommRingOn), real_ring.RealRingDef)),
					Leg(
						a.TermAs[Real](
							"determinant(real_ring, n, «outerJacobian») * determinant(real_ring, n, «innerJacobian»)"),
						"the determinant is multiplicative, both Jacobians being matrices over ℝ's ring",
						By(
							determinant.DeterminantMultiplicative.Read(real_ring.CommRingOn).At(n, outer, inner),
							JacobianMatrixOver.At(h, f.Apply(x)),
							JacobianMatrixOver.At(f, x),
							real_ring.RealRingDef)),
					FinalLeg(
						"which are the two Jacobian determinants",
						By(JacobianDeterminantDef))))
		}),
})}

// DiffeomorphismJacobianNonzero — the Jacobian determinant of a
// diffeomorphism has no zero.
var DiffeomorphismJacobianNonzero = diffeomorphismJacobianNonzeroThm{family.Add(registry.ProofEntry{
	Name: "DiffeomorphismJacobianNonzero",
	Key:  "prop_2d341a1d02982195",
	Deps: []registry.EntryLike{
		DiffeomorphicMapDef,
		JacobianDeterminantChain,
		LinearSmoothMap,
		PartialDerivativeLocal,
		determinant.DeterminantIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀f:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(n)",
			"vec_diffeomorphic_map⟨n⟩(U, V, f)",
			"x ∈ U",
		},
		Conclusion: "vec_jacobian_determinant⟨n⟩(f, x) ≠ &0",
	},
		"with g the smooth inverse, g ∘ f is the identity on the open U, so its Jacobian at "+
			"x is the identity's (PartialDerivativeLocal, LinearSmoothMap at the identity map), "+
			"of determinant 1 (determinant.DeterminantIdentity); JacobianDeterminantChain "+
			"writes that 1 as a product with the Jacobian determinant of f at x as a factor"),
})}

// DiffeomorphismInverse — the inverse of a diffeomorphism is a
// diffeomorphism.
var DiffeomorphismInverse = diffeomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "DiffeomorphismInverse",
	Key:  "prop_79698e75216953cc",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"vec_diffeomorphic_map⟨n⟩(U, V, f)",
		},
		Conclusion: "∃g:((num → real) → num → real). " +
			"    vec_diffeomorphic_map⟨n⟩(V, U, g) ∧ " +
			"    (∀x:(num → real). x ∈ U ⇒ g(f(x)) = x) ∧ " +
			"    ∀y:(num → real). y ∈ V ⇒ f(g(y)) = y",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimN],
			diffeomorphism Fact,
		) {
			forward := a.Conjuncts(
				a.Unfolded(diffeomorphism, DiffeomorphicMapDef),
				"f is smooth on U",
				"f maps U into V",
				"f has a smooth inverse on V")
			g, inverse := a.UnpackAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]](forward[2], "g")
			backward := a.Conjuncts(
				inverse,
				"g is smooth on V",
				"on V, g lands in U and f(g(y)) = y",
				"on U, g(f(x)) = x")
			smoothF, mapsF := forward[0], forward[1]
			smoothG, inverseOnV, inverseOnU := backward[0], backward[1], backward[2]

			reverse := a.Have(
				"g is a diffeomorphism from V to U",
				"vec_diffeomorphic_map⟨n⟩(V, U, g)",
				Simp(Fwd(DiffeomorphicMapDef)),
				SplitConjAll(
					Case(
						"g is smooth on V",
						By(smoothG)),
					Case(
						"g maps V into U",
						By(inverseOnV)),
					Case(
						"f is a smooth inverse for g",
						Witness(f),
						By(smoothF, mapsF, inverseOnU, inverseOnV))))
			a.Show(
				"g is the required diffeomorphism with both inverse identities",
				Witness(g),
				By(reverse, inverseOnU, inverseOnV))
		}),
})}
