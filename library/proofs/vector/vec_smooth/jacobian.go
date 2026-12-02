// jacobian.go — the Jacobian: the matrix of partial derivatives acts as
// the derivative, the Jacobian of a composite is the product of the
// Jacobians, and the square Jacobian, a matrix over ℝ's ring, has a
// determinant that multiplies along composites. A diffeomorphism has an
// inverse that is one, and its Jacobian determinant has no zero; a smooth
// map whose Jacobian determinant is not zero at a point is a
// diffeomorphism near it, the inverse function theorem.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/inverse_function"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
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
					Fwd(determinant.MatrixOverEntries.Read(real_ring.CommRingOn)),
					Fwd(JacobianMatrixDef),
					Fwd(real_ring.RealRingDef)),
				By(set_basic.InUniv, nat_order.NotLessThan))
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
	Deps: []registry.EntryLike{DiffeomorphicMapDef},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"vec_diffeomorphic_map⟨n⟩(U, V, f)",
		},
		Conclusion: "∃g:((num → real) → num → real). " +
			"    vec_diffeomorphic_map⟨n⟩(V, U, g) ∧ " +
			"    (∀x:(num → real). x ∈ U ⇒ g(f(x)) = x) ∧ " +
			"    ∀y:(num → real). y ∈ V ⇒ f(g(y)) = y",
	},
		"the inverse g the definition supplies, with f for its own inverse"),
})}

// SmoothInverseFunction — the inverse function theorem: a smooth map is a
// diffeomorphism near a point where its Jacobian determinant is not zero.
var SmoothInverseFunction = smoothInverseFunctionThm{family.Add(registry.ProofEntry{
	Name: "SmoothInverseFunction",
	Key:  "prop_6502d9680c09cad6",
	Deps: []registry.EntryLike{
		inverse_function.InverseFunction,
		JacobianDerivative,
		vec_derivative.PartialFromDerivative,
		determinant.DeterminantZeroIffDependent,
		SmoothReciprocal,
		ContinuouslyDifferentiableCompose,
		DiffeomorphicMapDef,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀a:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, n⟩(U, f)",
			"a ∈ U",
			"vec_jacobian_determinant⟨n⟩(f, a) ≠ &0",
		},
		Conclusion: "∃V W:set(num → real). " +
			"    V ∈ euclidean_topology(n) ∧ " +
			"    W ∈ euclidean_topology(n) ∧ " +
			"    a ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    vec_diffeomorphic_map⟨n⟩(V, W, f)",
	},
		"f's derivative near a is its Jacobian acting (JacobianDerivative), continuous in operator "+
			"norm since the partial derivatives are continuous; the determinant is continuous too, so it "+
			"has no zero on a ball B about a inside U, and there the derivative is invertible "+
			"(determinant.DeterminantZeroIffDependent; the inverse by cofactors over the determinant). "+
			"inverse_function.InverseFunction, applied to f altered outside B so as to carry ℝⁿ into ℝⁿ, "+
			"gives a local inverse g with a derivative at f(a), hence continuous there: take W a ball "+
			"about f(a) small enough that g carries it into B and into the theorem's σ-ball, and V = B ∩ "+
			"f⁻¹(W); its uniqueness clause gives g(f(x)) = x on V. InverseFunction gives a derivative at "+
			"f(a) only, so apply it again at each b = g(y), y ∈ W: its inverse there is continuous at y, "+
			"so near y takes values in the first σ-ball and solves the same equations, and is g; so g "+
			"has at y the inverse of f's derivative at b, and its partial derivatives there are the "+
			"entries of the inverse Jacobian (vec_derivative.PartialFromDerivative), cofactors of f's "+
			"Jacobian at g(y) divided by its determinant. So g of class Cᵏ on W makes them of class Cᵏ "+
			"(ContinuouslyDifferentiableCompose, SmoothReciprocal), and g of class Cᵏ⁺¹; induction on k"),
})}
