// partials.go — the partial derivative as a function: it is the derivative
// where there is one, it is read near the point, and it follows the sum and
// the product rules. A map of class C¹ has a derivative, the map pairing u
// with the coordinates' gradients (ContinuouslyDifferentiableDerivative),
// and through it the partial derivatives follow the chain rule; for a
// function of class C² the order of two partial derivatives does not
// matter.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// PartialDerivativeValue — where f has a partial derivative, the function
// ∂ⱼf takes its value.
var PartialDerivativeValue = partialDerivativeValueThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeValue",
	Key:  "prop_78ab16861b12683c",
	Build: family.Theorem(Statement{
		Binders: "∀f:((num → real) → real). ∀j:num. ∀c:(num → real). ∀d:real.",
		Hypotheses: []string{
			"partial_derivative_at(f, j, c, d)",
		},
		Conclusion: "partial_derivative(f, j, c) = d",
	},
		func(
			a *Argument,
			f *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			d *Expr[Real],
			derivative Fact,
		) {
			value, chosen := a.ObtainChosen(
				"so the definition chooses a partial derivative of f at c along j",
				"∃e:real. partial_derivative_at(f, j, c, e)",
				derivative)
			line := a.TermAs[Fun[Real, Real]]("λt:real. f(c + t • basis_vector(j))")
			a.Show(
				"the chosen value and d are derivatives of f along the coordinate line, which has only one",
				Unfold(PartialDerivativeDef),
				By(
					chosen,
					derivative,
					At(vec_derivative.PartialDerivativeAtDef, f, j, c, value),
					vec_derivative.PartialDerivativeAtDef.At(f, j, c, d),
					At(real_derivative.DerivativeUnique, line, a.TermAs[Real]("&0"), value, d)))
		}),
})}

// PartialDerivativeLocal — two functions that agree near c have the same
// partial derivatives there: e_j is a unit n-vector, so the point c + t·e_j
// is an n-vector at distance |t| from c, and t ↦ f(c + t·e_j) and t ↦ g(c +
// t·e_j) agree for |t| < r; a derivative at 0 reads its function only near
// 0, so the two lines have the same derivatives there.
var PartialDerivativeLocal = partialDerivativeLocalThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeLocal",
	Key:  "prop_1dee42a363dabb8d",
	Reading: "vec⟨n⟩(c) and j < n keep the line c + t·e_j among the n-vectors, " +
		"where the agreement is asked; nothing is asked of either function's derivative.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀f g:((num → real) → real). ∀j:num. ∀c:(num → real). ∀r:real.",
		Hypotheses: []string{
			"vec⟨n⟩(c)",
			"j < n",
			"&0 < r",
			"∀x:(num → real). vec⟨n⟩(x) ∧ ‖x - c‖_n < r ⇒ f(x) = g(x)",
		},
		Conclusion: "(∀d:real. partial_derivative_at(f, j, c, d) ⇔ partial_derivative_at(g, j, c, d)) ∧ " +
			"partial_derivative(f, j, c) = partial_derivative(g, j, c)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			f, g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Vec[Real, DimN],
			r *Expr[Real],
			cIn, below, rPos, agree Fact,
		) {
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			direction := a.VecAs[Real, DimN]("basis_vector(j)")
			directionIn := a.Have(
				"the basis vector e_j is an n-vector, j being below n",
				"vec⟨n⟩(basis_vector(j))",
				By(below, vec_space.VecBasisVector.At(zero, one, n, j)))
			line := a.Conjuncts(
				euclidean.LineThroughPoint.At(proof.Inhabit(c, cIn), proof.Inhabit(direction, directionIn)),
				"the line through c along e_j, its start",
				"and its point at t, an n-vector at distance |t|·‖e_j‖ from c")
			onLine := a.Have(
				"so f and g agree on the line through c along e_j, within r of t = 0",
				"∀t:real. |t - &0| < r ⇒ f(c + t • basis_vector(j)) = g(c + t • basis_vector(j))",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					near := b.Assume()
					point := b.VecAs[Real, DimN]("c + t • basis_vector(j)")
					b.Show(
						"c + t·e_j is an n-vector at distance |t| < r from c, where f and g agree",
						ByArith(agree.At(point), line[1].At(t), below, euclidean.NormBasisVector.At(n, j), near))
				}))
			fLine := a.TermAs[Fun[Real, Real]]("λt:real. f(c + t • basis_vector(j))")
			gLine := a.TermAs[Fun[Real, Real]]("λt:real. g(c + t • basis_vector(j))")
			same := a.Have(
				"a derivative at 0 reads its function only near 0, so "+
					"f and g have the same partial derivatives at c along j",
				"∀d:real. partial_derivative_at(f, j, c, d) ⇔ partial_derivative_at(g, j, c, d)",
				Derive(func(b *Argument) {
					d := b.FixAs[Real]("d")
					b.Iff()
					b.Forward(
						"a derivative d of f's line at 0 is one of g's line",
						func(e *Argument, partial Fact) {
							e.Show(
								"t ↦ g(c + t·e_j) has derivative d at 0",
								By(
									partial,
									onLine,
									rPos,
									vec_derivative.PartialDerivativeAtDef,
									real_derivative.DerivativeLocal.At(gLine, fLine, zero, r, d)))
						})
					b.Backward(
						"a derivative d of g's line at 0 is one of f's line",
						func(e *Argument, partial Fact) {
							e.Show(
								"t ↦ f(c + t·e_j) has derivative d at 0",
								By(
									partial,
									onLine,
									rPos,
									vec_derivative.PartialDerivativeAtDef,
									real_derivative.DerivativeLocal.At(fLine, gLine, zero, r, d)))
						})
				}))
			a.Show(
				"the first half is the equivalence just shown, and by it the two "+
					"choices of PartialDerivativeDef choose among the same numbers",
				Simp(Fwd(PartialDerivativeDef), Fwd(same)),
				Refl())
		}),
})}

// PartialDerivativeAdd — the partial derivative of a sum is the sum of the
// partial derivatives: along coordinate j the line of f + g through c is
// the sum of the lines of f and of g, and the derivatives at 0 of two
// functions of one variable add.
var PartialDerivativeAdd = partialDerivativeAddThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeAdd",
	Key:  "prop_79189c298adac65b",
	Build: family.Theorem(Statement{
		Binders: "∀f g:((num → real) → real). ∀j:num. ∀c:(num → real). ∀a b:real.",
		Hypotheses: []string{
			"partial_derivative_at(f, j, c, a)",
			"partial_derivative_at(g, j, c, b)",
		},
		Conclusion: "partial_derivative_at(λx:(num → real). f(x) + g(x), j, c, a + b)",
	},
		func(
			arg *Argument,
			f, g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			a, b *Expr[Real],
			fPartial, gPartial Fact,
		) {
			fLine := arg.TermAs[Fun[Real, Real]]("λt:real. f(c + t • basis_vector(j))")
			gLine := arg.TermAs[Fun[Real, Real]]("λt:real. g(c + t • basis_vector(j))")
			arg.Show(
				"the line of f + g through c along e_j is the sum of "+
					"the lines of f and g, so its derivative at 0 is a + b",
				By(
					fPartial,
					gPartial,
					vec_derivative.PartialDerivativeAtDef,
					real_derivative.DerivativeAdd.At(fLine, gLine, arg.TermAs[Real]("&0"), a, b)))
		}),
})}

// PartialDerivativeMul — the partial derivative of a product, Leibniz's
// rule: along coordinate j the line of f·g through c is the product of the
// lines of f and of g, which pass f(c) and g(c) at 0, and the product rule
// for functions of one variable gives its derivative there.
var PartialDerivativeMul = partialDerivativeMulThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeMul",
	Key:  "prop_e03fae6909315ae2",
	Build: family.Theorem(Statement{
		Binders: "∀f g:((num → real) → real). ∀j:num. ∀c:(num → real). ∀a b:real.",
		Hypotheses: []string{
			"partial_derivative_at(f, j, c, a)",
			"partial_derivative_at(g, j, c, b)",
		},
		Conclusion: "partial_derivative_at(λx:(num → real). f(x) * g(x), j, c, a * g(c) + f(c) * b)",
	},
		func(
			arg *Argument,
			f, g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			a, b *Expr[Real],
			fPartial, gPartial Fact,
		) {
			fLine := arg.TermAs[Fun[Real, Real]]("λt:real. f(c + t • basis_vector(j))")
			gLine := arg.TermAs[Fun[Real, Real]]("λt:real. g(c + t • basis_vector(j))")
			start := arg.Have(
				"the line through c along e_j passes c at 0",
				"c + &0 • basis_vector(j) = c",
				Funext(),
				Unfold(vec_space.VecAddDef),
				Unfold(vec_space.VecScalarMulDef),
				ByArith())
			arg.Show(
				"the line of f·g through c along e_j is the product of the "+
					"lines of f and g, so its derivative at 0 is a·g(c) + f(c)·b",
				By(
					Normalized,
					fPartial,
					gPartial,
					start,
					vec_derivative.PartialDerivativeAtDef,
					real_derivative.DerivativeMul.At(fLine, gLine, arg.TermAs[Real]("&0"), a, b)))
		}),
})}

// ContinuouslyDifferentiableDerivative — a map of class C¹ on an open set
// U has a derivative at every point x of U, the linear map that pairs u
// with the gradient of each coordinate at x. U holds a ball about x, on
// which each coordinate fᵢ has its partial derivatives, the values ∂ⱼfᵢ
// takes there; each ∂ⱼfᵢ, of class C⁰ on U, is continuous at x, which is
// the ε–δ continuity (euclidean_topology.ContinuousAtEpsilonDelta)
// vec_derivative.ContinuousPartialsDerivative asks, and that theorem
// assembles the derivative.
var ContinuouslyDifferentiableDerivative = continuouslyDifferentiableDerivativeThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableDerivative",
	Key:  "prop_f7ba1be9bb911eb5",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"x ∈ U",
		},
		Conclusion: "vec_derivative_at⟨n, m⟩(f, " +
			"    x, " +
			"    λu:(num → real). λi:num. " +
			"        COND(i < m, ⟪λj:num. partial_derivative(λy:(num → real). f(y)(i), j, x), u⟫_n, &0))",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			x *Vec[Real, DimN],
			openU, classOne, inU Fact,
		) {
			xVec := a.Have(
				"x is an n-vector, as every point of the open set U",
				"vec⟨n⟩(x)",
				BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			r, ball := a.ObtainAs[Real](
				"and U holds a ball about x",
				"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
				By(openU, inU, euclidean_topology.OpenIffNorm))
			radius := a.Conjuncts(
				ball,
				"the radius is positive",
				"the ball lies in U")
			coordinates := a.Unfolded(classOne, ContinuouslyDifferentiableMapOnDef)
			classes := a.Have(
				"class C¹ of fᵢ gives the values of ∂ⱼfᵢ as its partial derivatives "+
					"at the points of U, and each ∂ⱼfᵢ of class C⁰, continuous there",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < m",
						"j < n",
					},
					Conclusion: "(∀y:(num → real). " +
						"    y ∈ U ⇒ " +
						"    partial_derivative_at(λz:(num → real). f(z)(i), " +
						"        j, " +
						"        y, " +
						"        partial_derivative(λz:(num → real). f(z)(i), j, y))) ∧ " +
						"∀y:(num → real). " +
						"    y ∈ U ⇒ " +
						"    continuous_map_at(euclidean_topology(n), " +
						"        real_topology, " +
						"        partial_derivative(λz:(num → real). f(z)(i), j), " +
						"        y)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					bounds := b.Conjuncts(
						b.Assume(),
						"i is below m",
						"j is below n")
					classOneI := b.Simplified(GroupPremises(bounds[0], coordinates.At(i)), Fwd(nat_arith.OneIsSucZero))
					coordinate := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). f(z)(i)")
					partial := b.Simplified(
						GroupPremises(
							classOneI,
							bounds[1],
							ContinuouslyDifferentiablePartial.At(n, U, b.TermAs[Nat]("0"), coordinate, j)),
						Fwd(ContinuouslyDifferentiableOnDef))
					b.Show(
						"class 1 is class 0 + 1, whose partial derivatives are of class 0, which is continuity",
						By(partial))
				}))
			partials := a.Have(
				"on the ball each coordinate fᵢ has its partial derivatives, the values ∂ⱼfᵢ takes there",
				Statement{
					Binders: "∀y:(num → real). ∀i j:num.",
					Hypotheses: []string{
						"vec⟨n⟩(y)",
						"‖y - x‖_n < r",
						"i < m",
						"j < n",
					},
					Conclusion: "partial_derivative_at(λz:(num → real). f(z)(i), " +
						"    j, " +
						"    y, " +
						"    partial_derivative(λz:(num → real). f(z)(i), j, y))",
				},
				Derive(func(b *Argument) {
					y := b.VecFixAs[Real, DimN]("y")
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"y is an n-vector",
						"within r of x",
						"i is below m",
						"j is below n")
					atPoints := b.Conjuncts(
						GroupPremises(given[2], given[3], classes.At(i, j)),
						"at every point of U, ∂ⱼfᵢ is the partial derivative of fᵢ along j",
						"and ∂ⱼfᵢ is continuous there")
					b.Show(
						"y lies in the ball, inside U",
						By(given[0], given[1], radius[1].At(y), atPoints[0].At(y)))
				}))
			continuity := a.Have(
				"and each ∂ⱼfᵢ is continuous at the point x of U",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < m",
						"j < n",
					},
					Conclusion: "∀ε:real. " +
						"    &0 < ε ⇒ " +
						"    ∃δ:real. " +
						"        &0 < δ ∧ " +
						"        ∀y:(num → real). " +
						"            vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ " +
						"            |partial_derivative(λz:(num → real). f(z)(i), j, y) - " +
						"            partial_derivative(λz:(num → real). f(z)(i), j, x)| < " +
						"            ε",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					atPoints := b.Conjuncts(
						GroupPremises(b.Assume(), classes.At(i, j)),
						"at every point of U, ∂ⱼfᵢ is the partial derivative of fᵢ along j",
						"and ∂ⱼfᵢ is continuous there")
					partial := b.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(λz:(num → real). f(z)(i), j)")
					b.Show(
						"∂ⱼfᵢ is continuous at x, a point of U",
						By(
							inU,
							atPoints[1].At(x),
							euclidean_topology.ContinuousAtEpsilonDelta.At(partial, proof.Inhabit(x, xVec))))
				}))
			gradients := a.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](
				"λy:(num → real). λi:num. λj:num. partial_derivative(λz:(num → real). f(z)(i), j, y)")
			a.Show(
				"so the partial derivatives, continuous at x, assemble the derivative there",
				By(
					radius[0],
					partials,
					continuity,
					vec_derivative.ContinuousPartialsDerivative.At(f, gradients, proof.Inhabit(x, xVec), r)))
		}),
})}

// PartialDerivativeChain — the chain rule for partial derivatives: the
// partial derivative of g ∘ f along j is Σᵢ ∂ᵢg(f(x))·∂ⱼfᵢ(x), for f and g
// of class C¹ on open sets. Both have derivatives
// (ContinuouslyDifferentiableDerivative): f at x, the map L pairing u with
// the gradient of each coordinate, and g, read as a map into ℝ¹ whose every
// coordinate is g, at f(x), the map K pairing w with ∇g(f(x)) in coordinate
// 0. The chain rule gives the composite the derivative K ∘ L, whose
// coordinate 0 at e_j is the partial derivative of g ∘ f along j
// (vec_derivative.PartialFromDerivative): the pairing of ∇g(f(x)) with the
// column L(e_j) of the partials ∂ⱼfᵢ(x).
var PartialDerivativeChain = partialDerivativeChainThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeChain",
	Key:  "prop_d83a6c390f5dab7",
	Reading: "V open in ℝᵐ makes f(y) an m-vector, which is what the " +
		"m-dimensional reading of g at f(y) asks; class C¹ is load-bearing " +
		"on both sides, partial derivatives alone giving no chain rule.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀g:((num → real) → real). " +
			"∀j:num. " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(m)",
			"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"vec_continuously_differentiable_on⟨m⟩(V, 1, g)",
			"x ∈ U",
			"j < n",
		},
		Conclusion: "partial_derivative_at(λy:(num → real). g(f(y)), " +
			"    j, " +
			"    x, " +
			"    Σ_{i<m} partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x))",
		Abbrev: Abbrev{
			{Name: "G", Text: "λy:(num → real). λi:num. g(y)"},
		},
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			x *Vec[Real, DimN],
			openU, openV, maps, classF, classG, inU, below Fact,
		) {
			zero := a.TermAs[Nat]("0")
			one := a.TermAs[Nat]("1")
			_, LDef := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"L",
				"λu:(num → real). λi:num. "+
					"    COND(i < m, ⟪λk:num. partial_derivative(λy:(num → real). f(y)(i), k, x), u⟫_n, &0)")
			derivF := a.Have(
				"f has at x the derivative L, pairing u with the gradient of each coordinate",
				"vec_derivative_at⟨n, m⟩(f, x, L)",
				By(openU, classF, inU, LDef, ContinuouslyDifferentiableDerivative.At(U, f, x)))
			_, KDef := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"K",
				"λw:(num → real). λi:num. COND(i < 1, ⟪λk:num. partial_derivative(g, k, f(x)), w⟫_m, &0)")
			derivG := a.Have(
				"g, read as the map «G» into ℝ¹ whose every coordinate is g, "+
					"has at f(x) the derivative K, pairing w with the gradient of g",
				"vec_derivative_at⟨m, 1⟩(«G», f(x), K)",
				By(
					Normalized,
					openV,
					classG,
					maps.At(x),
					inU,
					KDef,
					ContinuouslyDifferentiableMapOnDef,
					ContinuouslyDifferentiableDerivative.At(
						V, a.VecFunAt[Real](m, one, "«G»"), a.VecAt[Real](m, "f(x)"))))
			_, ball := a.ObtainAs[Real](
				"U holds a ball about x",
				"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
				By(openU, inU, euclidean_topology.OpenIffNorm))
			radius := a.Conjuncts(
				ball,
				"the radius is positive",
				"the ball lies in U")
			into := a.Have(
				"f carries the n-vectors within r of x into V, whose points are m-vectors",
				"∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ vec⟨m⟩(f(y))",
				Derive(func(b *Argument) {
					y := b.VecFixAs[Real, DimN]("y")
					within := b.Assume()
					b.Show(
						"y lies in the ball, so in U, and f(y) in V",
						BySets(within, radius[1].At(y), maps.At(y), openV, euclidean_topology.OpenSubsetSpace.At(m, V)))
				}))
			chain := a.Have(
				"so by the chain rule «G» ∘ f has at x the derivative K ∘ L",
				"vec_derivative_at⟨n, 1⟩(«G» ∘ f, x, K ∘ L)",
				By(derivF, derivG, radius[0], into, vec_derivative.VecDerivativeChain))
			partial := a.Have(
				"coordinate 0 of «G» ∘ f is g ∘ f, so its partial "+
					"derivative along j at x is coordinate 0 of (K ∘ L)(e_j)",
				"partial_derivative_at(λy:(num → real). g(f(y)), j, x, K(L(basis_vector(j)))(0))",
				By(
					chain,
					below,
					functions.ComposeApply,
					vec_derivative.PartialFromDerivative.At(
						zero,
						j,
						a.VecFunAt[Real](n, one, "«G» ∘ f"),
						a.VecFunAt[Real](n, one, "K ∘ L"),
						a.VecAt[Real](n, "x"))))
			termwise := a.Have(
				"term by term, coordinate i < m of L(e_j) is ⟪∇fᵢ(x), "+
					"e_j⟫, and e_j picks coordinate j of the gradient",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < m",
					},
					Conclusion: "partial_derivative(g, i, f(x)) * L(basis_vector(j))(i) = " +
						"partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					gradient := b.VecAs[Real, DimN]("λk:num. partial_derivative(λy:(num → real). f(y)(i), k, x)")
					direction := b.VecAs[Real, DimN]("basis_vector(j)")
					b.Show(
						"⟪∇fᵢ(x), e_j⟫ = ⟪e_j, ∇fᵢ(x)⟫ = ∂ⱼfᵢ(x)",
						Simp(Fwd(LDef)),
						By(
							below,
							dot.Sym.Read(real_ring.CommRing).At(gradient, direction),
							dot.BasisVectorLeft.Read(real_ring.CommRing).At(j, gradient)))
				}))
			paired := a.BigOpAs[Nat, Real]("Σ_{i<m} partial_derivative(g, i, f(x)) * L(basis_vector(j))(i)")
			summed := a.BigOpAs[Nat, Real](
				"Σ_{i<m} partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x)")
			value := a.Have(
				"K(L(e_j)) at coordinate 0 is the pairing of ∇g(f(x)) with the column L(e_j) of partials",
				"K(L(basis_vector(j)))(0) = "+
					"Σ_{i<m} partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x)",
				CalcEq(
					Leg(
						a.Term("⟪λk:num. partial_derivative(g, k, f(x)), L(basis_vector(j))⟫_m"),
						"K pairs its argument with ∇g(f(x)) in coordinate 0 < 1",
						Simp(Fwd(KDef)),
						ByArith()),
					Leg(
						paired,
						"a pairing is the sum of the products of coordinates",
						Cite(euclidean.DotIsSum)),
					FinalLeg(
						"and the two sums agree term by term",
						By(termwise, real_sum.Congruence.At(paired.Range(), paired.Summand(), summed.Summand())))))
			a.Show(
				"so the partial derivative of g ∘ f along j at x is that sum",
				By(partial, value))
		}),
})}

// PartialDerivativeComposeReal — the chain rule along a coordinate for a
// function of one variable after a function on ℝⁿ: the line of F ∘ g
// through c along e_j is F after the line of g, which passes g(c) at 0, so
// the chain rule of one variable gives its derivative there, F's derivative
// at g(c) times g's partial derivative at c.
var PartialDerivativeComposeReal = partialDerivativeComposeRealThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeComposeReal",
	Key:  "prop_a62b33a542d2fd6d",
	Build: family.Theorem(Statement{
		Binders: "∀F:(real → real). ∀g:((num → real) → real). ∀j:num. ∀c:(num → real). ∀d l:real.",
		Hypotheses: []string{
			"partial_derivative_at(g, j, c, d)",
			"real_derivative_at(F, g(c), l)",
		},
		Conclusion: "partial_derivative_at(λx:(num → real). F(g(x)), j, c, l * d)",
	},
		func(
			a *Argument,
			F *Arrow[Real, Real],
			g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			d, l *Expr[Real],
			gPartial, fDerivative Fact,
		) {
			gLine := a.TermAs[Fun[Real, Real]]("λt:real. g(c + t • basis_vector(j))")
			start := a.Have(
				"the line through c along e_j passes c at 0",
				"c + &0 • basis_vector(j) = c",
				Funext(),
				Unfold(vec_space.VecAddDef),
				Unfold(vec_space.VecScalarMulDef),
				ByArith())
			a.Show(
				"the line of F ∘ g through c along e_j is F after the line "+
					"of g, which passes g(c) at 0, so its derivative at 0 is l·d",
				By(
					start,
					gPartial,
					fDerivative,
					vec_derivative.PartialDerivativeAtDef,
					real_derivative.DerivativeChain.At(F, gLine, a.TermAs[Real]("&0"), l, d),
					functions.ComposeApply))
		}),
})}

// PartialDerivativeSymmetric — for a function of class C², two partial
// derivatives commute.
var PartialDerivativeSymmetric = partialDerivativeSymmetricThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeSymmetric",
	Key:  "prop_92fb6224cf8f199e",
	Deps: []registry.EntryLike{vec_derivative.MixedPartialsCommute, PartialDerivativeValue},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real). ∀i j:num. ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_on⟨n⟩(U, 2, g)",
			"i < n",
			"j < n",
			"x ∈ U",
		},
		Conclusion: "partial_derivative(partial_derivative(g, i), j, x) = " +
			"partial_derivative(partial_derivative(g, j), i, x)",
	},
		"for i = j there is nothing to show; otherwise U holds a square x + s·e_i + t·e_j, |s|, "+
			"|t| < r, on which g, ∂ᵢg, ∂ⱼg, ∂ⱼ∂ᵢg and ∂ᵢ∂ⱼg are what class C² gives, continuous at "+
			"x, and vec_derivative.MixedPartialsCommute equates the two mixed partials at x"),
})}
