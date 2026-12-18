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
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// PartialDerivativeOpenLocal — two functions that agree on an open set
// have the same partial derivatives at its points: a ball about the point
// lies in the set, and on it the two functions agree.
var PartialDerivativeOpenLocal = partialDerivativeOpenLocalThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeOpenLocal",
	Key:  "prop_6623afee0b91a7a2",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real). ∀j:num. ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). y ∈ U ⇒ g(y) = h(y)",
			"j < n",
			"x ∈ U",
		},
		Conclusion: "(∀d:real. partial_derivative_at(g, j, x, d) ⇔ partial_derivative_at(h, j, x, d)) ∧ " +
			"partial_derivative(g, j, x) = partial_derivative(h, j, x)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g, h *Arrow[Fun[Nat, Real], Real],
		j *Expr[Nat],
		x *Arrow[Nat, Real],
		open, agree, below, inU Fact,
	) {
		point := a.VecAs[Real, DimN]("x")
		isVector := a.Have(
			"x is an n-vector, as every point of the open set U",
			"vec⟨n⟩(x)",
			BySets(open, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
		r, ball := a.ObtainAs[Real](
			"some ball about x lies in U",
			"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
			By(open, inU, euclidean_topology.OpenIffNorm))
		a.Show(
			"two functions agreeing on a ball about x have the same partial derivatives at x",
			By(agree, below, ball, PartialDerivativeLocal.At(g, h, j, proof.Inhabit(point, isVector), r)))
	}),
})}

// PartialDerivativeConst — a constant function has partial derivative 0:
// its line along every coordinate is constant, with derivative 0.
var PartialDerivativeConst = partialDerivativeConstThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeConst",
	Key:  "prop_fbb68e0940766249",
	Build: family.Theorem(Statement{
		Binders:    "∀j:num. ∀c:(num → real). ∀k:real.",
		Conclusion: "partial_derivative_at(λx:(num → real). k, j, c, &0)",
	},
		func(a *Argument, j *Expr[Nat], c *Arrow[Nat, Real], k *Expr[Real]) {
			zero := a.TermAs[Real]("&0")
			a.Show(
				"along e_j the constant k has derivative 0",
				By(
					vec_derivative.PartialDerivativeAtDef.At(
						a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). k"), j, c, zero),
					real_derivative.DerivativeConst.At(k, zero)))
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

// PartialDerivativeSum — the partial derivative of a finite sum is the
// sum of the partial derivatives: by induction on N, the empty sum being
// the constant 0, whose partial derivative is 0, and Σ_{i<N+1} adding the
// term N to Σ_{i<N}, so PartialDerivativeAdd adds its partial derivative.
var PartialDerivativeSum = partialDerivativeSumThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeSum",
	Key:  "prop_49619b4aeed338e2",
	Build: family.Theorem(Statement{
		Binders:    "∀N:num. ∀h:(num → (num → real) → real). ∀D:(num → real). ∀j:num. ∀c:(num → real).",
		Hypotheses: []string{"∀i:num. i < N ⇒ partial_derivative_at(h(i), j, c, D(i))"},
		Conclusion: "partial_derivative_at(λx:(num → real). Σ_{i<N} h(i)(x), j, c, Σ_{i<N} D(i))",
	},
		func(a *Argument) {
			type point = Fun[Nat, Real]
			a.Induct("N")
			a.Base(
				"the empty sum is the constant 0, whose partial derivative is 0",
				func(b *Argument) {
					b.FixAs[Fun2[Nat, point, Real]]("h")
					b.FixAs[Fun[Nat, Real]]("D")
					j := b.FixAs[Nat]("j")
					c := b.FixAs[point]("c")
					b.Assume()
					b.Show(
						"a constant has partial derivative 0",
						Simp(Fwd(real_sum.BelowClauses)),
						By(At(PartialDerivativeConst, j, c, b.TermAs[Real]("&0"))))
				})
			a.Step(
				"Σ_{i<N+1} is Σ_{i<N} plus the term N, and PartialDerivativeAdd adds their partial derivatives",
				func(b *Argument, ih Fact) {
					h := b.FixAs[Fun2[Nat, point, Real]]("h")
					D := b.FixAs[Fun[Nat, Real]]("D")
					j := b.FixAs[Nat]("j")
					c := b.FixAs[point]("c")
					partials := b.Assume()
					b.Show(
						"the first N terms by the induction hypothesis, the term N by the hypothesis at N",
						Simp(Fwd(real_sum.BelowClauses)),
						ByArith(
							ih.At(h, D, j, c),
							partials,
							PartialDerivativeAdd.At(
								b.TermAs[Fun[point, Real]]("λx:(num → real). Σ_{i<N} h(i)(x)"),
								b.TermAs[Fun[point, Real]]("h(N)"),
								j,
								c,
								b.TermAs[Real]("Σ_{i<N} D(i)"),
								b.TermAs[Real]("D(N)"))))
				})
		}),
})}

// PartialDerivativeSetSum — the partial derivative of a sum over a finite
// index set is the sum of the partial derivatives: by induction on the set,
// the empty sum being the constant 0, whose partial derivative is 0, and a
// new index adding its term to the sum, so PartialDerivativeAdd adds its
// partial derivative.
var PartialDerivativeSetSum = partialDerivativeSetSumThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeSetSum",
	Key:  "prop_fa17411c1f03ce04",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). ∀h:(A → (num → real) → real). ∀D:(A → real). ∀j:num. ∀c:(num → real).",
		Hypotheses: []string{
			"finite(s)",
			"∀i:A. i ∈ s ⇒ partial_derivative_at(h(i), j, c, D(i))",
		},
		Conclusion: "partial_derivative_at(λx:(num → real). Σ_{i∈s} h(i)(x), j, c, Σ_{i∈s} D(i))",
	},
		func(
			a *Argument,
			s *Expr[Set[A]],
			h *Arrow[A, Fun[Fun[Nat, Real], Real]],
			D *Arrow[A, Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			finite, each Fact,
		) {
			a.Show(
				"one index at a time",
				ByInduction(finite_set.FiniteInductFresh, finite, Generalizing(each),
					Case(
						"the empty sum is the constant 0, whose partial derivative is 0",
						By(real_sum.Clauses, At(PartialDerivativeConst, j, c, a.TermAs[Real]("&0")))),
					Case(
						"a new index adds its term to the sum and its partial derivative to the partial derivative",
						Derive(func(b *Argument) {
							b.FixAs[A]("i")
							b.FixAs[Set[A]]("t")
							step := b.Conjuncts(
								b.Assume(),
								"the rule holds over t",
								"i is new to t",
								"t is finite")
							ih, fresh, finiteT := step[0], step[1], step[2]
							every := b.Assume()
							added := b.Have(
								"a sum over t with i inserted is the term at i plus the sum over t",
								"∀g:(A → real). Σ_{u∈insert(i, t)} g(u) = g(i) + Σ_{u∈t} g(u)",
								By(finiteT, fresh, real_sum.Clauses))
							pointwise := b.Have(
								"so the functions summed are the term at i plus the sum over t",
								"(λy:(num → real). Σ_{u∈insert(i, t)} h(u)(y)) = (λy:(num → real). h(i)(y) + Σ_{u∈t} h(u)(y))",
								Funext(),
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]("y")
									e.Show(
										"at y",
										By(added.At(e.TermAs[Fun[A, Real]]("λu:A. h(u)(y)"))))
								}))
							b.Show(
								"the sum rule for two terms",
								pointwise.Rw(),
								By(
									added.At(D),
									every,
									ih,
									set_basic.InInsert,
									PartialDerivativeAdd.At(
										b.TermAs[Fun[Fun[Nat, Real], Real]]("h(i)"),
										b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). Σ_{u∈t} h(u)(y)"),
										j,
										c,
										b.TermAs[Real]("D(i)"),
										b.TermAs[Real]("Σ_{u∈t} D(u)"))))
						}))))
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

// PartialDerivativeScale — a constant factor scales a partial derivative:
// along coordinate j the line of k·g through c is k times the line of g, and
// a constant factor scales a derivative in one variable.
var PartialDerivativeScale = partialDerivativeScaleThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeScale",
	Key:  "prop_efe8529ca8d043be",
	Build: family.Theorem(Statement{
		Binders:    "∀g:((num → real) → real). ∀j:num. ∀c:(num → real). ∀k d:real.",
		Hypotheses: []string{"partial_derivative_at(g, j, c, d)"},
		Conclusion: "partial_derivative_at(λx:(num → real). k * g(x), j, c, k * d)",
	},
		func(
			a *Argument,
			g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			c *Arrow[Nat, Real],
			k, d *Expr[Real],
			gPartial Fact,
		) {
			gLine := a.TermAs[Fun[Real, Real]]("λt:real. g(c + t • basis_vector(j))")
			a.Show(
				"the line of k·g through c along e_j is k times the line of g, so its derivative at 0 is k·d",
				By(
					gPartial,
					vec_derivative.PartialDerivativeAtDef,
					real_derivative.DerivativeScale.At(gLine, a.TermAs[Real]("&0"), d, k)))
		}),
})}

// PartialDerivativeProduct — the product rule for finitely many factors:
// the partial derivative of a product of N functions is the sum, over the
// factors l, of the product with factor l replaced by its partial
// derivative. By induction on N: the product of N + 1 factors is the
// product of the first N times the last, which PartialDerivativeMul
// differentiates.
var PartialDerivativeProduct = partialDerivativeProductThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeProduct",
	Key:  "prop_19b6e0d1f6a9e32",
	Build: family.Theorem(Statement{
		Binders:    "∀N:num. ∀h:(num → (num → real) → real). ∀D:(num → real). ∀j:num. ∀c:(num → real).",
		Hypotheses: []string{"∀i:num. i < N ⇒ partial_derivative_at(h(i), j, c, D(i))"},
		Conclusion: "partial_derivative_at(λx:(num → real). Π_{i<N} h(i)(x), " +
			"    j, " +
			"    c, " +
			"    Σ_{l<N} Π_{i<N} COND(i = l, D(i), h(i)(c)))",
	},
		func(a *Argument) {
			type point = Fun[Nat, Real]
			a.Induct("N")
			a.Base(
				"the empty product is the constant 1, whose partial derivative is the empty sum 0",
				func(b *Argument) {
					b.FixAs[Fun2[Nat, point, Real]]("h")
					b.FixAs[Fun[Nat, Real]]("D")
					j := b.FixAs[Nat]("j")
					c := b.FixAs[point]("c")
					b.Assume()
					b.Show(
						"a constant has partial derivative 0",
						Simp(Fwd(real_product.BelowClauses), Fwd(real_sum.BelowClauses)),
						By(At(PartialDerivativeConst, j, c, b.TermAs[Real]("&1"))))
				})
			a.Step(
				"the product of N + 1 factors is the product of the first N times the last",
				func(b *Argument, ih Fact) {
					h := b.FixAs[Fun2[Nat, point, Real]]("h")
					D := b.FixAs[Fun[Nat, Real]]("D")
					j := b.FixAs[Nat]("j")
					c := b.FixAs[point]("c")
					partials := b.Assume()
					first := b.Have(
						"the first N factors have their partial derivatives",
						"∀i:num. i < N ⇒ partial_derivative_at(h(i), j, c, D(i))",
						ByArith(partials))
					lastKept := b.Have(
						"differentiating one of the first N factors keeps the last one",
						Statement{
							Binders:    "∀l:num.",
							Hypotheses: []string{"l < N"},
							Conclusion: "(Π_{i<N} COND(i = l, D(i), h(i)(c))) * COND(l = N, D(N), h(N)(c)) = " +
								"(Π_{i<N} COND(i = l, D(i), h(i)(c))) * h(N)(c)",
						},
						ByArith())
					lastOut := b.Have(
						"so the last factor comes out of the sum over the first N",
						"Σ_{l<N} (Π_{i<N} COND(i = l, D(i), h(i)(c))) * COND(l = N, D(N), h(N)(c)) = "+
							"(Σ_{l<N} Π_{i<N} COND(i = l, D(i), h(i)(c))) * h(N)(c)",
						By(
							lastKept,
							real_sum.ScalarRight.At(
								b.TermAs[Real]("h(N)(c)"),
								b.TermAs[Fun[Nat, Real]]("λl:num. Π_{i<N} COND(i = l, D(i), h(i)(c))"),
								b.TermAs[Set[Nat]]("{l:num | l < N}")),
							real_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{l:num | l < N}"),
								b.TermAs[Fun[Nat, Real]](
									"λl:num. (Π_{i<N} COND(i = l, D(i), h(i)(c))) * COND(l = N, D(N), h(N)(c))"),
								b.TermAs[Fun[Nat, Real]]("λl:num. (Π_{i<N} COND(i = l, D(i), h(i)(c))) * h(N)(c)"))))
					firstKept := b.Have(
						"differentiating the last factor keeps the first N",
						"∀i:num. i < N ⇒ COND(i = N, D(i), h(i)(c)) = h(i)(c)",
						ByArith())
					firstUnchanged := b.Have(
						"so their product is unchanged",
						"Π_{i<N} COND(i = N, D(i), h(i)(c)) = Π_{i<N} h(i)(c)",
						By(
							firstKept,
							real_product.Congruence.At(
								b.TermAs[Set[Nat]]("{i:num | i < N}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = N, D(i), h(i)(c))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. h(i)(c)"))))
					b.Show(
						"the induction hypothesis differentiates the first N factors, the hypothesis at N the last",
						Simp(Fwd(real_product.BelowClauses), Fwd(real_sum.BelowClauses)),
						ByArith(
							ih.At(h, D, j, c),
							first,
							partials.At(b.TermAs[Nat]("N")),
							firstUnchanged,
							lastOut,
							PartialDerivativeMul.At(
								b.TermAs[Fun[point, Real]]("λx:(num → real). Π_{i<N} h(i)(x)"),
								b.TermAs[Fun[point, Real]]("h(N)"),
								j,
								c,
								b.TermAs[Real]("Σ_{l<N} Π_{i<N} COND(i = l, D(i), h(i)(c))"),
								b.TermAs[Real]("D(N)"))))
				})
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
					classOneI := b.Have(
						"class 1 of fᵢ is class 0 + 1",
						"vec_continuously_differentiable_on⟨n⟩(U, suc(0), λz:(num → real). f(z)(i))",
						By(bounds[0], coordinates.At(i)))
					coordinate := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). f(z)(i)")
					partial := b.Simplified(
						GroupPremises(
							classOneI,
							bounds[1],
							ContinuouslyDifferentiablePartial.At(n, U, b.TermAs[Nat]("0"), coordinate, j)),
						Fwd(ContinuouslyDifferentiableOnDef))
					b.Show(
						"its partial derivatives are of class 0, which is continuity",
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
						"                partial_derivative(λz:(num → real). f(z)(i), j, x)| < " +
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
// derivatives commute. U holds a ball of radius r about x, so the points
// «p»(s, t) = x + s·e_i + t·e_j with |s|, |t| < r/2 lie in U, being within
// |s| + |t| of x; there class C² gives ∂ᵢg and ∂ⱼg as g's partial
// derivatives and ∂ⱼ∂ᵢg and ∂ᵢ∂ⱼg as theirs, the last two continuous at x,
// and vec_derivative.MixedPartialsCommute equates the mixed partials at x.
var PartialDerivativeSymmetric = partialDerivativeSymmetricThm{family.Add(registry.ProofEntry{
	Name: "PartialDerivativeSymmetric",
	Key:  "prop_92fb6224cf8f199e",
	Build: family.Theorem(Statement{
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
		Abbrev: Abbrev{
			{Name: "p", Text: "λs:real. λt:real. x + s • basis_vector(i) + t • basis_vector(j)"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g *Arrow[Fun[Nat, Real], Real],
			i, j *Expr[Nat],
			x *Vec[Real, DimN],
			openU, classTwo, iBelow, jBelow, inU Fact,
		) {
			type point = Fun[Nat, Real]
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			gi := a.TermAs[Fun[point, Real]]("partial_derivative(g, i)")
			gj := a.TermAs[Fun[point, Real]]("partial_derivative(g, j)")
			gij := a.TermAs[Fun[point, Real]]("partial_derivative(partial_derivative(g, i), j)")
			gji := a.TermAs[Fun[point, Real]]("partial_derivative(partial_derivative(g, j), i)")

			// The square about x inside U.
			xVec := a.Have(
				"x is an n-vector, as every point of the open set U",
				"vec⟨n⟩(x)",
				BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
			xM := proof.Inhabit(x, xVec)
			_, ball := a.ObtainAs[Real](
				"U holds a ball about x",
				"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
				By(openU, inU, euclidean_topology.OpenIffNorm),
				Named("r"))
			radius := a.Conjuncts(
				ball,
				"the radius is positive",
				"the ball lies in U")
			eiVec := a.Have(
				"e_i is an n-vector, i being below n",
				"vec⟨n⟩(basis_vector(i))",
				By(iBelow, vec_space.VecBasisVector.At(zero, one, n, i)))
			ejVec := a.Have(
				"and so is e_j",
				"vec⟨n⟩(basis_vector(j))",
				By(jBelow, vec_space.VecBasisVector.At(zero, one, n, j)))
			alongI := a.Conjuncts(
				euclidean.LineThroughPoint.At(xM, proof.Inhabit(a.VecAs[Real, DimN]("basis_vector(i)"), eiVec)),
				"the line through x along e_i starts at x",
				"and its point at s is an n-vector at distance |s|·‖e_i‖ from x")
			square := a.Have(
				"the point «p»(s, t) is an n-vector within |s| + |t| of x",
				"∀s t:real. vec⟨n⟩(«p»(s, t)) ∧ ‖«p»(s, t) - x‖_n ≤ |s| + |t|",
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					t := b.FixAs[Real]("t")
					corner := b.VecAs[Real, DimN]("x + s • basis_vector(i)")
					far := b.VecAs[Real, DimN]("«p»(s, t)")
					first := b.Conjuncts(
						b.Have(
							"x + s·e_i is an n-vector at distance |s| from x",
							"vec⟨n⟩(x + s • basis_vector(i)) ∧ ‖x + s • basis_vector(i) - x‖_n = |s|",
							ByArith(alongI[1].At(s), iBelow, euclidean.NormBasisVector.At(n, i))),
						"x + s·e_i is an n-vector",
						"at distance |s| from x")
					alongJ := b.Conjuncts(
						euclidean.LineThroughPoint.At(
							proof.Inhabit(corner, first[0]), proof.Inhabit(b.VecAs[Real, DimN]("basis_vector(j)"), ejVec)),
						"the line through x + s·e_i along e_j starts there",
						"and its point at t is an n-vector at distance |t|·‖e_j‖ from it")
					b.Show(
						"«p»(s, t) is t·e_j further, so the triangle inequality bounds its distance to x",
						ByArith(
							alongJ[1].At(t),
							jBelow,
							first[1],
							euclidean.NormBasisVector.At(n, j),
							euclidean.DistTriangle.At(far, corner, x),
							euclidean.VecDistDef.At(far, corner),
							euclidean.VecDistDef.At(corner, x),
							euclidean.VecDistDef.At(far, x)))
				}))

			// What class C² gives at the points of U.
			twice := a.Have(
				"class 2 is class 0 + 1 + 1",
				"vec_continuously_differentiable_on⟨n⟩(U, suc(suc(0)), g)",
				By(classTwo))
			partialI := a.Conjuncts(
				GroupPremises(
					twice, iBelow, ContinuouslyDifferentiablePartial.At(n, U, a.TermAs[Nat]("suc(0)"), g, i)),
				"∂ᵢg is of class C¹ on U",
				"and is g's partial derivative along i at every point of U")
			partialJ := a.Conjuncts(
				GroupPremises(
					twice, jBelow, ContinuouslyDifferentiablePartial.At(n, U, a.TermAs[Nat]("suc(0)"), g, j)),
				"∂ⱼg is of class C¹ on U",
				"and is g's partial derivative along j at every point of U")
			mixedIJ := a.Conjuncts(
				a.Simplified(
					GroupPremises(
						partialI[0], jBelow, ContinuouslyDifferentiablePartial.At(n, U, a.TermAs[Nat]("0"), gi, j)),
					Fwd(ContinuouslyDifferentiableOnDef)),
				"∂ⱼ∂ᵢg is continuous at every point of U",
				"and is ∂ᵢg's partial derivative along j there")
			mixedJI := a.Conjuncts(
				a.Simplified(
					GroupPremises(
						partialJ[0], iBelow, ContinuouslyDifferentiablePartial.At(n, U, a.TermAs[Nat]("0"), gj, i)),
					Fwd(ContinuouslyDifferentiableOnDef)),
				"∂ᵢ∂ⱼg is continuous at every point of U",
				"and is ∂ⱼg's partial derivative along i there")

			// The hypotheses of MixedPartialsCommute on the square of half-side r/2.
			partialsOnSquare := a.Have(
				"for |s|, |t| < r/2 the point «p»(s, t) lies in U, where "+
					"the four partial derivatives are the ones class C² gives",
				Statement{
					Binders: "∀s t:real.",
					Hypotheses: []string{
						"|s| < r / &2",
						"|t| < r / &2",
					},
					Conclusion: "partial_derivative_at(g, i, «p»(s, t), partial_derivative(g, i, «p»(s, t))) ∧ " +
						"partial_derivative_at(g, j, «p»(s, t), partial_derivative(g, j, «p»(s, t))) ∧ " +
						"partial_derivative_at(partial_derivative(g, i), " +
						"    j, " +
						"    «p»(s, t), " +
						"    partial_derivative(partial_derivative(g, i), j, «p»(s, t))) ∧ " +
						"partial_derivative_at(partial_derivative(g, j), " +
						"    i, " +
						"    «p»(s, t), " +
						"    partial_derivative(partial_derivative(g, j), i, «p»(s, t)))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Real]("s")
					t := b.FixAs[Real]("t")
					small := b.Assume()
					z := b.TermAs[point]("«p»(s, t)")
					inSquare := b.Have(
						"«p»(s, t) lies in U, within |s| + |t| < r of x",
						"«p»(s, t) ∈ U",
						ByArith(radius[1].At(z), square.At(s, t), small))
					b.Show(
						"each partial derivative there is the one class C² gives",
						By(partialI[1].At(z), partialJ[1].At(z), mixedIJ[1].At(z), mixedJI[1].At(z), inSquare))
				}))
			continuity := a.Have(
				"∂ⱼ∂ᵢg and ∂ᵢ∂ⱼg are continuous at x, so within ε of their values at x on a small square",
				Statement{
					Binders: "∀ε:real.",
					Hypotheses: []string{
						"&0 < ε",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    ∀s t:real. " +
						"        |s| < δ ∧ |t| < δ ⇒ " +
						"        |partial_derivative(partial_derivative(g, i), j, «p»(s, t)) - " +
						"            partial_derivative(partial_derivative(g, i), j, x)| < " +
						"        ε ∧ " +
						"        |partial_derivative(partial_derivative(g, j), i, «p»(s, t)) - " +
						"            partial_derivative(partial_derivative(g, j), i, x)| < " +
						"        ε",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("ε")
					positive := b.Assume()
					_, nearIJ := b.ObtainAs[Real](
						"∂ⱼ∂ᵢg is continuous at x",
						"∃δ:real. "+
							"    &0 < δ ∧ "+
							"    ∀y:(num → real). "+
							"        vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ "+
							"        |partial_derivative(partial_derivative(g, i), j, y) - "+
							"            partial_derivative(partial_derivative(g, i), j, x)| < "+
							"        ε",
						By(mixedIJ[0].At(x), inU, positive, euclidean_topology.ContinuousAtEpsilonDelta.At(gij, xM)),
						Named("δ₁"))
					_, nearJI := b.ObtainAs[Real](
						"and so is ∂ᵢ∂ⱼg",
						"∃δ:real. "+
							"    &0 < δ ∧ "+
							"    ∀y:(num → real). "+
							"        vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ "+
							"        |partial_derivative(partial_derivative(g, j), i, y) - "+
							"            partial_derivative(partial_derivative(g, j), i, x)| < "+
							"        ε",
						By(mixedJI[0].At(x), inU, positive, euclidean_topology.ContinuousAtEpsilonDelta.At(gji, xM)),
						Named("δ₂"))
					withinIJ := b.Conjuncts(
						nearIJ,
						"δ₁ is positive",
						"and within δ₁ of x, ∂ⱼ∂ᵢg is within ε of its value at x")
					withinJI := b.Conjuncts(
						nearJI,
						"δ₂ is positive",
						"and within δ₂ of x, ∂ᵢ∂ⱼg is within ε of its value at x")
					b.Take(b.TermAs[Real]("min(δ₁, δ₂) / &2"))
					b.Show(
						"half the smaller radius serves",
						SplitConj(
							Case(
								"it is positive",
								ByArith(withinIJ[0], withinJI[0])),
							Case(
								"and the square of that half-side lies within both radii of x",
								Derive(func(c *Argument) {
									s := c.FixAs[Real]("s")
									t := c.FixAs[Real]("t")
									small := c.Assume()
									z := c.TermAs[point]("«p»(s, t)")
									c.Show(
										"«p»(s, t) is within |s| + |t| < min(δ₁, δ₂) of x",
										ByArith(withinIJ[1].At(z), withinJI[1].At(z), square.At(s, t), small))
								}))))
				}))
			a.Show(
				"so the two mixed partial derivatives agree at x",
				ByArith(
					partialsOnSquare,
					continuity,
					radius[0],
					vec_derivative.MixedPartialsCommute.At(g, gi, gj, gij, gji, i, j, x, a.TermAs[Real]("r / &2"))))
		}),
})}
