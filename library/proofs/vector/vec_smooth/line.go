// Differentiation of scalar functions along affine lines.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarDerivativeAlongLine — differentiate a scalar function of class C¹
// along a line by pairing its partial derivatives with the direction.
var ScalarDerivativeAlongLine = scalarDerivativeAlongLineThm{family.Add(registry.ProofEntry{
	Name: "ScalarDerivativeAlongLine",
	Key:  "prop_bed454101c2a3b50",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real). ∀x w:(num → real). ∀t:real.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_on⟨n⟩(U, 1, g)",
			"vec⟨n⟩(x)",
			"vec⟨n⟩(w)",
			"x + t • w ∈ U",
		},
		Conclusion: "real_derivative_at(λs:real. g(x + s • w), " +
			"    t, " +
			"    Σ_{j<n} partial_derivative(g, j, x + t • w) * w(j))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Real],
		x, w *Arrow[Nat, Real],
		t *Expr[Real],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		parts := a.Conjuncts(
			given,
			"U is open",
			"g is of class C¹ on U",
			"x is an n-vector",
			"w is an n-vector",
			"the point at parameter t belongs to U")
		y, atLine := a.LetAs[point]("y", "x + t • w")
		F := a.TermAs[Fun2[point, Nat, Real]]("λz:(num → real). λi:num. g(z)")
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		liftClass := a.Have(
			"the only active coordinate of the lift is of class C¹",
			"vec_continuously_differentiable_map_on⟨n, 1⟩(U, 1, λz:(num → real). λi:num. g(z))",
			By(parts[1], At(ContinuouslyDifferentiableMapOnDef, n, one, U, one, F)))
		L, gradient := a.LetAs[Fun2[point, Nat, Real]](
			"L", "λu:(num → real). λi:num. COND(i < 1, ⟪λj:num. partial_derivative(g, j, y), u⟫_n, &0)")
		derivative := a.Have(
			"the derivative of the lift pairs a direction with the partial derivatives",
			"vec_derivative_at⟨n, 1⟩(λz:(num → real). λi:num. g(z), y, L)",
			By(
				Normalized,
				parts[0],
				parts[4],
				liftClass,
				gradient,
				At(ContinuouslyDifferentiableDerivative, n, one, U, F, y)))
		active := a.Have(
			"zero is the active coordinate of the lift",
			"0 < 1",
			ByArith())
		along := a.Have(
			"the derivative along the line is the zeroth coordinate applied to w",
			"real_derivative_at(λs:real. g(x + s • w), t, L(w, 0))",
			By(
				derivative,
				atLine,
				parts[2],
				parts[3],
				active,
				At(vec_derivative.DerivativeAlongLine, n, one, zero, F, L, x, w, t)))
		dot := a.Have(
			"the zeroth coordinate is the pairing with w",
			"L(w, 0) = ⟪λj:num. partial_derivative(g, j, y), w⟫_n",
			gradient.Rw(),
			CondRewrite(),
			ByArith(active))
		a.Show(
			"the pairing is the sum of the products of the coordinates",
			By(
				dot,
				along,
				At(euclidean.DotIsSum, n, a.TermAs[point]("λj:num. partial_derivative(g, j, y)"), w)))
	}),
})}
