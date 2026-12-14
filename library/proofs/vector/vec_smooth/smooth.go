// smooth.go — smooth functions: the constants and the coordinates are
// smooth; sums, finite sums, products, reciprocals of a function without
// zeros and composites are smooth; smoothness, of a function and of a map
// alike, passes to subsets, across agreement on an open set, and is decided
// near each point; a smooth function or map is continuous on its set as a
// subspace of ℝⁿ, and a map smooth on all of ℝᵐ is continuous outright;
// smoothness is kept by the partial derivatives, and a smooth map is of class
// C¹. A linear map is smooth, with its own matrix for its Jacobian. That the square root of a smooth positive function is smooth
// is stated here as a card, its proof open.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothConst — a constant is smooth on a set of n-vectors: it is of
// every class there.
var SmoothConst = smoothConstThm{family.Add(registry.ProofEntry{
	Name: "SmoothConst",
	Key:  "prop_b709dd066bc2aae8",
	Reading: "U a set of n-vectors is load-bearing: " +
		"every class asks continuity at the points of U in ℝⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀c:real.",
		Hypotheses: []string{
			"U ⊆ {u:num → real | vec⟨n⟩(u)}",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). c)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			c *Expr[Real],
			vectors Fact,
		) {
			a.Show(
				"a constant is of every class on a set of n-vectors",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableConst, vectors))
		}),
})}

// SmoothCoordinate — each coordinate is a smooth function on a set of
// n-vectors. Along e_j the coordinate x ↦ x(i) is t ↦ x(i) + t·e_j(i), so
// its partial derivative ∂ⱼ is the constant e_j(i) at every point, of every
// class; and it is continuous on ℝⁿ, so at every point of U. So it is of
// class k + 1, and with it of class k, for every k.
var SmoothCoordinate = smoothCoordinateThm{family.Add(registry.ProofEntry{
	Name: "SmoothCoordinate",
	Key:  "prop_60ba124e1c768fa1",
	Reading: "Any i: for i ≥ n the coordinate is 0 on ℝⁿ, and still " +
		"its partial derivatives along each coordinate j < n are e_j(i) = 0.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀i:num.",
		Hypotheses: []string{
			"U ⊆ {u:num → real | vec⟨n⟩(u)}",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). x(i))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			i *Expr[Nat],
			vectors Fact,
		) {
			derivative := a.Have(
				"along e_j the coordinate moves at the rate e_j(i), its partial derivative at every point",
				"∀j:num. ∀x:(num → real). partial_derivative_at(λy:(num → real). y(i), j, x, basis_vector(j, i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.FixAs[Fun[Nat, Real]]("x")
					zero := b.TermAs[Real]("&0")
					one := b.TermAs[Real]("&1")
					b.Do(Simp(
						Fwd(vec_derivative.PartialDerivativeAtDef),
						Fwd(vec_space.VecAddDef),
						Fwd(vec_space.VecScalarMulDef)))
					b.Show(
						"t ↦ x(i) + t·e_j(i), a constant plus t times a constant, has the derivative e_j(i)",
						ByArith(
							real_derivative.DerivativeConst,
							real_derivative.DerivativeId,
							real_derivative.DerivativeMul.At(
								b.TermAs[Fun[Real, Real]]("λt:real. t"),
								b.TermAs[Fun[Real, Real]]("λt:real. basis_vector(j, i)"),
								zero,
								one,
								zero),
							real_derivative.DerivativeAdd.At(
								b.TermAs[Fun[Real, Real]]("λt:real. x(i)"),
								b.TermAs[Fun[Real, Real]]("λt:real. t * basis_vector(j, i)"),
								zero,
								zero,
								b.TermAs[Real]("basis_vector(j, i)"))))
				}))
			constant := a.Have(
				"so each ∂ⱼ of the coordinate is the constant e_j(i)",
				"∀j:num. partial_derivative(λy:(num → real). y(i), j) = (λy:(num → real). basis_vector(j, i))",
				Funext(),
				By(derivative, PartialDerivativeValue))
			continuity := a.Have(
				"the coordinate is continuous at every point of U",
				Statement{
					Binders: "∀x:(num → real).",
					Hypotheses: []string{
						"x ∈ U",
					},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). y(i), x)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					inU := b.Assume()
					point := b.Have(
						"x is a point of ℝⁿ, U being a set of n-vectors",
						"x ∈ ⋃euclidean_topology(n)",
						BySets(inU, vectors, euclidean_topology.EuclideanSpace.At(n)))
					b.Show(
						"a coordinate is continuous on ℝⁿ, so at each of its points",
						By(
							point,
							euclidean_topology.CoordinateContinuous.At(n, i),
							euclidean_topology.EuclideanTopology.At(n),
							continuous.ContinuousIffAt))
				}))
			a.Do(Simp(Fwd(SmoothOnDef)))
			k := a.FixAs[Nat]("k")
			coordinate := a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(i)")
			classSuc := a.Have(
				"the coordinate is of class k + 1 on U: continuous, with its "+
					"partial derivatives everywhere, each the constant e_j(i), of class k",
				"vec_continuously_differentiable_on⟨n⟩(U, suc(k), λx:(num → real). x(i))",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				Simp(Fwd(constant)),
				By(continuity, derivative, vectors, At(ContinuouslyDifferentiableConst, n, U, k)))
			a.Show(
				"so it is of class k, k being at most k + 1",
				ByArith(classSuc, ContinuouslyDifferentiableMono.At(n, U, k, a.TermAs[Nat]("suc(k)"), coordinate)))
		}),
})}

// SmoothCoordinateBlock — reading m consecutive coordinates starting at k
// gives a smooth map into ℝᵐ on any set of n-vectors. Each coordinate is
// smooth even when its index reaches the zero padding of the input.
var SmoothCoordinateBlock = smoothCoordinateBlockThm{family.Add(registry.ProofEntry{
	Name: "SmoothCoordinateBlock",
	Key:  "prop_f8e5f54ca2068225",
	Build: family.Theorem(Statement{
		Binders:    "∀n k m:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ⊆ {x:num → real | vec⟨n⟩(x)}"},
		Conclusion: "vec_smooth_map_on⟨n, m⟩(U, λx:(num → real). λi:num. COND(i < m, x(k + i), &0))",
	},
		func(a *Argument, n, k, m *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], vectors Fact) {
			a.Do(
				Simp(Fwd(SmoothMapOnDef)),
				SplitConj(
					Case(
						"the block vanishes from m on",
						Unfold(vec_space.VecDef),
						ByArith()),
					Case(
						"each coordinate below m is a coordinate of the input",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							b.Show(
								"coordinate k + i is smooth on U",
								Simp(Fwd(below)),
								By(vectors, SmoothCoordinate))
						}))))
		}),
})}

// SmoothAdd — a sum of smooth functions is smooth: at every class, a sum
// of functions of that class is of that class.
var SmoothAdd = smoothAddThm{family.Add(registry.ProofEntry{
	Name: "SmoothAdd",
	Key:  "prop_e263c6e60ca2175f",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"vec_smooth_on⟨n⟩(U, h)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). g(x) + h(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g, h *Arrow[Fun[Nat, Real], Real],
			isOpen, smoothG, smoothH Fact,
		) {
			everyClassG := a.Simplified(smoothG, Fwd(SmoothOnDef))
			everyClassH := a.Simplified(smoothH, Fwd(SmoothOnDef))
			a.Show(
				"at every class, g and h are of that class on U, and so is their sum",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableAdd, isOpen, everyClassG, everyClassH))
		}),
})}

// SmoothMul — a product of smooth functions is smooth: at every class, a
// product of functions of that class is of that class.
var SmoothMul = smoothMulThm{family.Add(registry.ProofEntry{
	Name: "SmoothMul",
	Key:  "prop_29027bc0bf7c978f",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"vec_smooth_on⟨n⟩(U, h)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). g(x) * h(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g, h *Arrow[Fun[Nat, Real], Real],
			isOpen, smoothG, smoothH Fact,
		) {
			everyClassG := a.Simplified(smoothG, Fwd(SmoothOnDef))
			everyClassH := a.Simplified(smoothH, Fwd(SmoothOnDef))
			a.Show(
				"at every class, g and h are of that class on U, and so is their product",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableMul, isOpen, everyClassG, everyClassH))
		}),
})}

// SmoothSub — a difference of smooth functions is smooth: g − h is
// g + (−1)·h, the constant −1 is smooth on the open set U, a set of
// n-vectors, and products and sums of smooth functions are smooth.
var SmoothSub = smoothSubThm{family.Add(registry.ProofEntry{
	Name: "SmoothSub",
	Key:  "prop_31916d76ed1b90a5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"vec_smooth_on⟨n⟩(U, h)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). g(x) - h(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g, h *Arrow[Fun[Nat, Real], Real],
			isOpen, smoothG, smoothH Fact,
		) {
			minusOne := a.Have(
				"the constant −1 is smooth on U, an open set of ℝⁿ being a set of n-vectors",
				"vec_smooth_on⟨n⟩(U, λx:(num → real). -&1)",
				By(
					isOpen,
					euclidean_topology.OpenSubsetSpace.At(n, U),
					SmoothConst.At(n, U, a.TermAs[Real]("-&1"))))
			difference := a.Have(
				"g − h is g + (−1)·h",
				"(λx:(num → real). g(x) - h(x)) = (λx:(num → real). g(x) + -&1 * h(x))",
				ByArith())
			a.Show(
				"(−1)·h is smooth on U, and so is its sum with g",
				By(
					difference,
					isOpen,
					smoothG,
					smoothH,
					minusOne,
					SmoothMul.At(n, U, a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). -&1"), h),
					SmoothAdd.At(n, U, g, a.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). -&1 * h(x)"))))
		}),
})}

// SmoothSum — a finite sum of smooth functions is smooth: at every class,
// a finite sum of functions of that class is of that class.
var SmoothSum = smoothSumThm{family.Add(registry.ProofEntry{
	Name: "SmoothSum",
	Key:  "prop_3df9cb4426958b75",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀i:num. i < N ⇒ vec_smooth_on⟨n⟩(U, h(i))",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). Σ_{i<N} h(i)(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			N *Expr[Nat],
			h *Arrow2[Nat, Fun[Nat, Real], Real],
			isOpen, smoothEach Fact,
		) {
			everyClass := a.Simplified(smoothEach, Fwd(SmoothOnDef))
			a.Show(
				"at every class, each h(i), i < N, is of that class on U, and so is their sum",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableSum, isOpen, everyClass))
		}),
})}

// SmoothSetSum — a sum of smooth functions over a finite index set is
// smooth: enumerate s without repetition (num_segment.FiniteEnumeration),
// reindex the sum by the enumeration (real_sum.Image), and SmoothSum applies
// to the sum over the indices below card(s), each listed function being
// smooth because its index lies in s.
var SmoothSetSum = smoothSetSumThm{family.Add(registry.ProofEntry{
	Name: "SmoothSetSum",
	Key:  "prop_65ca6bbe54cca15a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀s:set(A). ∀h:(A → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"finite(s)",
			"∀i:A. i ∈ s ⇒ vec_smooth_on⟨n⟩(U, h(i))",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). Σ_{i∈s} h(i)(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			s *Expr[Set[A]],
			h *Arrow2[A, Fun[Nat, Real], Real],
			openU, finiteS, smoothEach Fact,
		) {
			type point = Fun[Nat, Real]
			e, enumeration := a.ObtainAs[Fun[Nat, A]](
				"enumerate s without repetition",
				"∃e:(num → A). "+
					"    (∀k:num. k < card(s) ⇒ e(k) ∈ s) ∧ "+
					"    (∀i:A. i ∈ s ⇒ ∃k:num. k < card(s) ∧ e(k) = i) ∧ "+
					"    injective_on({k:num | k < card(s)}, e)",
				By(finiteS, num_segment.FiniteEnumeration.At(s)),
				Named("e"))
			image := a.Have(
				"the indices below card(s) enumerate exactly s",
				"image(e, {k:num | k < card(s)}) = s",
				BySets(enumeration))
			reindexed := a.Have(
				"the sum over s is the sum over its enumeration",
				"∀x:(num → real). Σ_{i∈s} h(i)(x) = Σ_{k<card(s)} h(e(k))(x)",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.Show(
						"reindex by the injective enumeration",
						By(
							enumeration,
							image,
							real_sum.Image.At(
								b.TermAs[Set[Nat]]("{k:num | k < card(s)}"),
								e,
								b.TermAs[Fun[A, Real]]("λi:A. h(i)(x)")),
							functions.ComposeApply))
				}))
			listed := a.Conjuncts(
				enumeration,
				"each listed index lies in s",
				"the list reaches all of s",
				"the list has no repetitions")[0]
			smoothListed := a.Have(
				"each listed function is smooth, its index lying in s",
				"∀k:num. k < card(s) ⇒ vec_smooth_on⟨n⟩(U, h(e(k)))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					below := b.Assume()
					b.Show(
						"e(k) lies in s",
						By(below, listed.At(k), smoothEach.At(b.TermAs[A]("e(k)"))))
				}))
			a.Show(
				"so the sum over the indices below card(s) is smooth, by SmoothSum",
				Simp(Fwd(reindexed)),
				By(
					openU,
					smoothListed,
					SmoothSum.At(
						n,
						U,
						a.TermAs[Nat]("card(s)"),
						a.TermAs[Fun2[Nat, point, Real]]("λk:num. λx:(num → real). h(e(k))(x)"))))
		}),
})}

// SmoothProduct — a finite product of smooth functions is smooth: by
// induction on the number of factors, the empty product being the constant
// 1 and each further factor multiplying a smooth function by a smooth one.
var SmoothProduct = smoothProductThm{family.Add(registry.ProofEntry{
	Name: "SmoothProduct",
	Key:  "prop_b94c699138cc0d94",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀i:num. i < N ⇒ vec_smooth_on⟨n⟩(U, h(i))",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). Π_{i<N} h(i)(x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			isOpen Fact,
		) {
			a.Induct("N")
			a.Base(
				"the product of no factors is the constant 1, smooth on U, whose points are n-vectors",
				Simp(Fwd(real_product.BelowClauses)),
				By(isOpen, euclidean_topology.OpenSubsetSpace.At(n, U), SmoothConst))
			a.Step(
				"the product of N + 1 factors is the product of the first N, smooth by induction, times h(N)",
				func(b *Argument, ih Fact) {
					N := b.TermAs[Nat]("N")
					h := b.FixAs[Fun2[Nat, Fun[Nat, Real], Real]]("h")
					factors := b.Assume()
					lower := b.Have(
						"the first N factors are smooth on U",
						"∀i:num. i < N ⇒ vec_smooth_on⟨n⟩(U, h(i))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"i, below N, is below N + 1",
								By(below, factors.At(i), nat_order.LessThanSucClause.At(i, N)))
						}))
					b.Show(
						"the product of N + 1 factors is the product of the first N times h(N), two smooth functions",
						Simp(Fwd(real_product.BelowClauses)),
						By(
							ih.At(h),
							lower,
							factors.At(N),
							nat_order.LessThanSucClause.At(N, N),
							isOpen,
							SmoothMul.At(
								n,
								U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). Π_{i<N} h(i, x)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("h(N)"))))
				})
		}),
})}

// SmoothCompose — a smooth function of a smooth map is smooth: at every
// class, a function of that class of a map whose coordinates are of that
// class is of that class.
var SmoothCompose = smoothComposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothCompose",
	Key:  "prop_3c84e2731247a4bb",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(m)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_smooth_on⟨m⟩(V, g)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). g(f(x)))",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			g *Arrow[Fun[Nat, Real], Real],
			openU, openV, smoothF, into, smoothG Fact,
		) {
			coordinates := a.Simplified(smoothF, Fwd(SmoothMapOnDef), Fwd(SmoothOnDef))
			everyClassG := a.Simplified(smoothG, Fwd(SmoothOnDef))
			everyClassF := a.Have(
				"its coordinates being smooth, f is a map of every class on U",
				"∀k:num. vec_continuously_differentiable_map_on⟨n, m⟩(U, k, f)",
				Simp(Fwd(ContinuouslyDifferentiableMapOnDef)),
				By(coordinates))
			a.Show(
				"at every class, f is a map of that class on U and "+
					"g of that class on V, so g ∘ f is of that class on U",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableCompose, openU, openV, into, everyClassF, everyClassG))
		}),
})}

// SmoothMapCompose — a composite of smooth maps is smooth: h carries the
// values f takes in V into ℝᵏ, and each coordinate of h ∘ f is a coordinate
// of h, smooth on V, of the smooth map f.
var SmoothMapCompose = smoothMapComposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCompose",
	Key:  "prop_6355dc251c9a8ef7",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. ∀U V:set(num → real). ∀f h:((num → real) → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(m)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_smooth_map_on⟨m, k⟩(V, h)",
		},
		Conclusion: "vec_smooth_map_on⟨n, k⟩(U, h ∘ f)",
	},
		func(
			a *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			h *VecFun[Real, DimM, DimK],
			openU, openV, smoothF, into, smoothH Fact,
		) {
			hParts := a.Conjuncts(
				a.Simplified(smoothH, Fwd(SmoothMapOnDef)),
				"h carries V into ℝᵏ",
				"each coordinate of h is smooth on V")
			a.Do(
				Simp(Fwd(SmoothMapOnDef), Fwd(functions.ComposeApply)),
				SplitConj(
					Case(
						"h ∘ f carries U into ℝᵏ, f carrying U into V",
						By(into, hParts[0])),
					Case(
						"the i-th coordinate of h ∘ f is the i-th coordinate of h, smooth on V, of the smooth map f",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							below := b.Assume()
							coordinate := b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). h(y)(i)")
							b.Show(
								"hᵢ is smooth on V and f a smooth map of U into V, so hᵢ ∘ f is smooth on U",
								By(SmoothCompose.At(U, V, f, coordinate), openU, openV, smoothF, into, hParts[1].At(i), below))
						}))))
		}),
})}

// SmoothMapConcat — joining the coordinates of two smooth maps on the
// same set gives a smooth map. Each coordinate comes from one of the
// two maps, and the result vanishes beyond the two blocks.
var SmoothMapConcat = smoothMapConcatThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapConcat",
	Key:  "prop_fb40942b12cb9d40",
	Build: family.Theorem(Statement{
		Binders:    "∀k m n:num. ∀U:set(num → real). ∀F G:((num → real) → num → real).",
		Hypotheses: []string{"vec_smooth_map_on⟨k, m⟩(U, F)", "vec_smooth_map_on⟨k, n⟩(U, G)"},
		Conclusion: "vec_smooth_map_on⟨k, m + n⟩(U, " +
			"    λx:(num → real). λi:num. COND(i < m, F(x, i), COND(i < m + n, G(x, i - m), &0)))",
	},
		func(
			a *Argument,
			k, m, n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			F *VecFun[Real, DimK, DimM],
			G *VecFun[Real, DimK, DimN],
			smoothF, smoothG Fact,
		) {
			a.Do(
				Simp(Fwd(SmoothMapOnDef)),
				SplitConj(
					Case(
						"the values vanish from m + n on",
						Unfold(vec_space.VecDef),
						ByArith()),
					Case(
						"each coordinate in either block is smooth",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							inRange := b.Assume()
							b.Cases(b.Term("i < m"))
							b.When(
								"the first block reads coordinate i of F",
								func(c *Argument, below Fact) {
									c.Show(
										"this coordinate is smooth on U",
										Simp(Fwd(below)),
										By(below, smoothF, SmoothMapOnDef))
								})
							b.Otherwise(
								"the second block reads coordinate i − m of G",
								func(c *Argument, notBelow Fact) {
									shifted := c.Have(
										"the shifted index lies below n",
										"i - m < n",
										ByArith(notBelow, inRange))
									c.Show(
										"this coordinate is smooth on U",
										Simp(Fwd(notBelow), Fwd(inRange)),
										By(shifted, smoothG, SmoothMapOnDef))
								})
						}))))
		}),
})}

// SmoothComposeReal — a function of one variable with derivatives of all
// orders, applied to a smooth function, gives a smooth function: at every
// class, D(0) after a function of that class is of that class
// (ContinuouslyDifferentiableComposeReal).
var SmoothComposeReal = smoothComposeRealThm{family.Add(registry.ProofEntry{
	Name: "SmoothComposeReal",
	Key:  "prop_9d578a7752ea9add",
	Reading: "D is the one-variable function D(0) with its derivatives D(1), D(2), … on s, the " +
		"form the corpus states higher derivatives in (real_taylor). s need not be open: the tower is " +
		"read only at the points g(x). U open is load-bearing through the congruence the induction uses.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀s:set(real). " +
			"∀D:(num → real → real). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀i:num. ∀t:real. t ∈ s ⇒ real_derivative_at(D(i), t, D(i + 1)(t))",
			"vec_smooth_on⟨n⟩(U, g)",
			"∀x:(num → real). x ∈ U ⇒ g(x) ∈ s",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). D(0)(g(x)))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			s *Expr[Set[Real]],
			D *Arrow2[Nat, Real, Real],
			g *Arrow[Fun[Nat, Real], Real],
			isOpen, tower, smoothG, maps Fact,
		) {
			everyClass := a.Simplified(smoothG, Fwd(SmoothOnDef))
			a.Show(
				"at every class, g is of that class on U, and so is D(0) after it",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableComposeReal, isOpen, tower, everyClass, maps))
		}),
})}

// SmoothReciprocal — the reciprocal of a smooth function without zeros is
// smooth: t ↦ 1/t has derivatives of every order on the nonzero reals,
// D(i)(t) = (−1)ⁱ·i!/tⁱ⁺¹, each the derivative of the one before by the
// quotient rule, so D(0) after g is smooth (SmoothComposeReal), and D(0)
// after g is 1/g.
var SmoothReciprocal = smoothReciprocalThm{family.Add(registry.ProofEntry{
	Name: "SmoothReciprocal",
	Key:  "prop_286d0c015544b694",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"∀x:(num → real). x ∈ U ⇒ g(x) ≠ &0",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). &1 / g(x))",
		Abbrev: Abbrev{
			{Name: "quotientValue", Text: "λi:num. λt:real. " +
				"    (&0 * t ^ (i + 1) - (-&1) ^ i * &factorial(i) * (&(i + 1) * t ^ i)) / (t ^ (i + 1)) ^ 2"},
		},
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g *Arrow[Fun[Nat, Real], Real],
			isOpen, smoothG, nonzero Fact,
		) {
			D, DDef := a.LetAs[Fun2[Nat, Real, Real]](
				"D", "λi:num. λt:real. (-&1) ^ i * &factorial(i) / t ^ (i + 1)")
			tower := a.Have(
				"D(i + 1) is the derivative of D(i) at every nonzero real",
				"∀i:num. ∀t:real. t ≠ &0 ⇒ real_derivative_at(D(i), t, D(i + 1)(t))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					t := b.FixAs[Real]("t")
					away := b.Assume()
					b.Do(DDef.Rw())
					coefficient := b.TermAs[Real]("(-&1) ^ i * &factorial(i)")
					quotient := b.Have(
						"the constant (−1)ⁱ·i! over xⁱ⁺¹, whose derivative is (i + "+
							"1)·xⁱ, has at t ≠ 0 the derivative the quotient rule writes",
						"real_derivative_at(λx:real. (-&1) ^ i * &factorial(i) / x ^ (i + 1), t, «quotientValue»(i, t))",
						ByArith(
							away,
							real_derivative.DerivativeDiv.At(
								b.TermAs[Fun[Real, Real]]("λx:real. (-&1) ^ i * &factorial(i)"),
								b.TermAs[Fun[Real, Real]]("λx:real. x ^ (i + 1)"),
								t,
								b.TermAs[Real]("&0"),
								b.TermAs[Real]("&(i + 1) * t ^ i")),
							real_derivative.DerivativeConst.At(coefficient, t),
							real_derivative.DerivativePowSuc.At(i, t)))
					value := b.Have(
						"that derivative is (−1)ⁱ⁺¹·(i + 1)!/tⁱ⁺², as (i + 1)! = (i + 1)·i! and t ≠ 0 cancels",
						"«quotientValue»(i, t) = (-&1) ^ (i + 1) * &factorial(i + 1) / t ^ (i + 1 + 1)",
						Simp(Rev(nat_arith.Add1), Fwd(real_pow.PowExpSucClause), Fwd(nat_arith.Factorial)),
						ByArith(DenotedAs("p", b.TermAs[Real]("t ^ i")), away))
					b.Show(
						"so D(i) has the derivative D(i + 1)(t) at t",
						By(value, quotient))
				}))
			reciprocal := a.Have(
				"1/g is D(0) after g, D(0)(t) being (−1)⁰·0!/t¹ = 1/t",
				"(λx:(num → real). &1 / g(x)) = (λx:(num → real). D(0)(g(x)))",
				ByArith(DDef, nat_arith.Factorial))
			a.Show(
				"g is smooth on U with its values among the nonzero reals, where D "+
					"is a tower of derivatives, so D(0) after g, which is 1/g, is smooth",
				reciprocal.Rw(),
				By(
					SmoothComposeReal.At(n, U, a.TermAs[Set[Real]]("{u:real | u ≠ &0}"), D, g),
					isOpen,
					tower,
					smoothG,
					nonzero))
		}),
})}

// SmoothSqrt — the square root of a smooth positive function is smooth.
var SmoothSqrt = smoothSqrtThm{family.Add(registry.ProofEntry{
	Name: "SmoothSqrt",
	Key:  "prop_5dd1734ae09c101b",
	Deps: []registry.EntryLike{SmoothComposeReal, real_rpow.RpowDerivativeBase, real_rpow.RpowSqrt},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, g)",
			"∀x:(num → real). x ∈ U ⇒ &0 < g(x)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). real_sqrt(g(x)))",
	},
		"SmoothComposeReal on the positive reals with D(k)(t) = cₖ·t^(1/2 − k), c₀ = "+
			"1 and cₖ₊₁ = (1/2 − k)·cₖ: real_sqrt is t^(1/2) there (real_rpow.RpowSqrt) "+
			"and the power rule (RpowDerivativeBase) gives each derivative"),
})}

// SmoothSubset — a function smooth on U is smooth on every subset of U:
// at every class, the class passes to the subset.
var SmoothSubset = smoothSubsetThm{family.Add(registry.ProofEntry{
	Name: "SmoothSubset",
	Key:  "prop_48f16ddf1e9078ac",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{
			"V ⊆ U",
			"vec_smooth_on⟨n⟩(U, g)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(V, g)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			g *Arrow[Fun[Nat, Real], Real],
			inside, smooth Fact,
		) {
			everyClass := a.Simplified(smooth, Fwd(SmoothOnDef))
			a.Show(
				"at every class, g is of that class on U, and so on V",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableSubset, inside, everyClass))
		}),
})}

// VecSmoothMapSubset — a map smooth on U is smooth on every subset of U:
// its values on V are values on U, and each coordinate passes to V
// (SmoothSubset).
var VecSmoothMapSubset = vecSmoothMapSubsetThm{family.Add(registry.ProofEntry{
	Name: "VecSmoothMapSubset",
	Key:  "prop_cc1effc927141d57",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"V ⊆ U",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "vec_smooth_map_on⟨n, m⟩(V, f)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			inside, smooth Fact,
		) {
			mapDef := SmoothMapOnDef.At(U, f)
			a.Show(
				"the values and the smooth coordinates of f on U restrict to V",
				Simp(Fwd(SmoothMapOnDef)),
				SplitConj(
					Case(
						"f carries V into ℝᵐ, V lying in U",
						BySets(inside, smooth, mapDef)),
					Case(
						"each coordinate of f is smooth on V",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							coordinate := b.Have(
								"the i-th coordinate is smooth on U",
								"vec_smooth_on⟨n⟩(U, λx:(num → real). f(x, i))",
								By(below, smooth, mapDef))
							b.Show(
								"so on its subset V",
								By(
									inside,
									coordinate,
									SmoothSubset.At(n, U, V, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). f(x, i)"))))
						}))))
		}),
})}

// SmoothCongruence — a function that agrees on an open set with a smooth
// one is smooth there: at every class, the class passes across the
// agreement.
var SmoothCongruence = smoothCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SmoothCongruence",
	Key:  "prop_6d4c7fee3af0cd61",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀x:(num → real). x ∈ U ⇒ g(x) = h(x)",
			"vec_smooth_on⟨n⟩(U, g)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, h)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g, h *Arrow[Fun[Nat, Real], Real],
			isOpen, agree, smooth Fact,
		) {
			everyClass := a.Simplified(smooth, Fwd(SmoothOnDef))
			a.Show(
				"at every class, g is of that class on U, and so is h, which agrees with it there",
				Simp(Fwd(SmoothOnDef)),
				By(ContinuouslyDifferentiableCongruence, isOpen, agree, everyClass))
		}),
})}

// VecSmoothMapCongruence — a map that agrees on an open set with a smooth
// map is smooth there: it takes the same values on U, and each of its
// coordinates agrees there with a smooth one (SmoothCongruence).
var VecSmoothMapCongruence = vecSmoothMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "VecSmoothMapCongruence",
	Key:  "prop_4e353d502710240",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f g:((num → real) → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀x:(num → real). x ∈ U ⇒ f(x) = g(x)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "vec_smooth_map_on⟨n, m⟩(U, g)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f, g *VecFun[Real, DimN, DimM],
			isOpen, agree, smooth Fact,
		) {
			a.Show(
				"g takes f's values on U, and each of its coordinates agrees there with f's, which is smooth",
				By(
					isOpen,
					agree,
					smooth,
					SmoothMapOnDef.At(U, f),
					SmoothMapOnDef.At(U, g),
					At(SmoothCongruence, n, U)))
		}),
})}

// SmoothLocal — smoothness is decided near each point: g is of every
// class on a set about each point of U, and a class is decided near each
// point (ContinuouslyDifferentiableLocal).
var SmoothLocal = smoothLocalThm{family.Add(registry.ProofEntry{
	Name: "SmoothLocal",
	Key:  "prop_2219c77ac3e10f92",
	Reading: "No openness is asked, of U or of the sets about its points, and those sets " +
		"need not lie in U: every class is asked point by point, of functions on all of ℝⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ U ⇒ ∃V:set(num → real). x ∈ V ∧ vec_smooth_on⟨n⟩(V, g)",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, g)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g *Arrow[Fun[Nat, Real], Real],
			local Fact,
		) {
			a.Do(Simp(Fwd(SmoothOnDef)))
			k := a.FixAs[Nat]("k")
			a.Show(
				"g is of class k on the set about each point of U, so of class k on U",
				By(local, SmoothOnDef, ContinuouslyDifferentiableLocal.At(n, U, k, g)))
		}),
})}

// VecSmoothMapLocal — a map's smoothness is decided near each point: at
// each point of U the map takes its value in ℝᵐ, read on the set about the
// point, and each coordinate is smooth on U by SmoothLocal.
var VecSmoothMapLocal = vecSmoothMapLocalThm{family.Add(registry.ProofEntry{
	Name: "VecSmoothMapLocal",
	Key:  "prop_a90026b6371e73c8",
	Reading: "No openness is asked, of U or of the sets about its " +
		"points, and those sets need not lie in U, as in SmoothLocal.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ U ⇒ ∃V:set(num → real). x ∈ V ∧ vec_smooth_map_on⟨n, m⟩(V, f)",
		},
		Conclusion: "vec_smooth_map_on⟨n, m⟩(U, f)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			near Fact,
		) {
			a.Show(
				"the values and the smoothness of each coordinate are read near each point",
				Simp(Fwd(SmoothMapOnDef)),
				SplitConj(
					Case(
						"f carries each point of U into ℝᵐ",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inU := b.Assume()
							V, around := b.ObtainAs[Set[Fun[Nat, Real]]](
								"a set about x on which f is smooth",
								"∃V:set(num → real). x ∈ V ∧ vec_smooth_map_on⟨n, m⟩(V, f)",
								By(near.At(x), inU))
							b.Show(
								"f, smooth on V, carries x into ℝᵐ",
								By(around, SmoothMapOnDef.At(V, f)))
						})),
					Case(
						"each coordinate of f is smooth on U",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							coordinateNear := b.Have(
								"the i-th coordinate is smooth on a set about each point of U",
								Statement{
									Binders:    "∀x:(num → real).",
									Hypotheses: []string{"x ∈ U"},
									Conclusion: "∃V:set(num → real). x ∈ V ∧ vec_smooth_on⟨n⟩(V, λz:(num → real). f(z, i))",
								},
								Derive(func(c *Argument) {
									x := c.FixAs[Fun[Nat, Real]]("x")
									inU := c.Assume()
									V, around := c.ObtainAs[Set[Fun[Nat, Real]]](
										"a set about x on which f is smooth",
										"∃V:set(num → real). x ∈ V ∧ vec_smooth_map_on⟨n, m⟩(V, f)",
										By(near.At(x), inU))
									c.Take(V)
									c.Show(
										"the i-th coordinate of f is smooth on V",
										By(around, below, SmoothMapOnDef.At(V, f)))
								}))
							b.Show(
								"so it is smooth on U",
								By(
									coordinateNear,
									SmoothLocal.At(n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). f(z, i)"))))
						}))))
		}),
})}

// SmoothOnContinuous — a function smooth on a set U is continuous on U as a
// subspace of ℝⁿ: its class-0 clause is continuity in ℝⁿ at each point of U,
// which passes to the subspace.
var SmoothOnContinuous = smoothOnContinuousThm{family.Add(registry.ProofEntry{
	Name: "SmoothOnContinuous",
	Key:  "prop_5a9c403588a2263d",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real).",
		Hypotheses: []string{"vec_smooth_on⟨n⟩(U, g)"},
		Conclusion: "continuous_map(subtopology(euclidean_topology(n), U), real_topology, g)",
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Real],
		smooth Fact,
	) {
		euclidean := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		reals := a.TermAs[Set[Set[Real]]]("real_topology")
		class0 := a.Have(
			"g is of class C⁰ on U",
			"vec_continuously_differentiable_on⟨n⟩(U, 0, g)",
			By(smooth, SmoothOnDef))
		ambient := a.Have(
			"so it is continuous in ℝⁿ at each point of U",
			"∀x:(num → real). x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, g, x)",
			By(class0, ContinuouslyDifferentiableOnDef))
		atPoints := a.Have(
			"and continuous in the subspace at each of its points",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ ⋃subtopology(euclidean_topology(n), U)"},
				Conclusion: "continuous_map_at(subtopology(euclidean_topology(n), U), real_topology, g, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				point := b.Assume()
				inU := b.Have(
					"x is a point of U",
					"x ∈ U",
					BySets(point, topological_space.SubtopologySpace.At(euclidean, U)))
				b.Show(
					"continuity at x in ℝⁿ passes to the subspace",
					By(inU, ambient.At(x), continuous.FromSubtopologyAt.At(euclidean, reals, g, U, x)))
			}))
		a.Show(
			"continuity at every point of the subspace, a topological space, is continuity on it",
			By(
				topological_space.SubtopologyTopology,
				euclidean_topology.EuclideanTopology.At(n),
				atPoints,
				continuous.ContinuousIffAt.At(
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), U)"),
					reals,
					g)))
	}),
})}

// VecSmoothMapContinuous — a map smooth on a set U is continuous from U, with
// the subspace topology it takes from ℝⁿ, into ℝᵐ: it takes the points of U
// to m-vectors, and each of its coordinates, smooth on U, is continuous on the
// subspace (SmoothOnContinuous), which is continuity into ℝᵐ read by
// coordinates (euclidean_topology.ContinuousIffCoordinates).
var VecSmoothMapContinuous = vecSmoothMapContinuousThm{family.Add(registry.ProofEntry{
	Name: "VecSmoothMapContinuous",
	Key:  "prop_108027fabc5affcb",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real).",
		Hypotheses: []string{"vec_smooth_map_on⟨n, m⟩(U, F)"},
		Conclusion: "continuous_map(subtopology(euclidean_topology(n), U), euclidean_topology(m), F)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			F *Arrow2[Fun[Nat, Real], Nat, Real],
			smooth Fact,
		) {
			ambient := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			subspace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), U)")
			parts := a.Conjuncts(
				a.Unfolded(smooth, SmoothMapOnDef),
				"F takes U into the m-vectors",
				"each coordinate of F is smooth on U")
			values := a.Have(
				"the points of the subspace lie in U, so F takes them to m-vectors",
				"∀x:(num → real). x ∈ ⋃subtopology(euclidean_topology(n), U) ⇒ vec⟨m⟩(F(x))",
				BySets(parts[0], topological_space.SubtopologySpace.At(ambient, U)))
			coordinates := a.Have(
				"each coordinate of F, smooth on U, is continuous on the subspace",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < m"},
					Conclusion: "continuous_map(subtopology(euclidean_topology(n), U), " +
						"    real_topology, " +
						"    λy:(num → real). F(y, i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"a function smooth on U is continuous on the subspace",
						By(
							below,
							parts[1],
							SmoothOnContinuous.At(n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). F(y, i)"))))
				}))
			a.Show(
				"a map with m-vector values and continuous coordinates is continuous into ℝᵐ",
				By(
					values,
					coordinates,
					euclidean_topology.EuclideanTopology.At(n),
					topological_space.SubtopologyTopology.At(ambient, U),
					euclidean_topology.ContinuousIffCoordinates.At(m, subspace, F)))
		}),
})}

// SmoothMapContinuous — a map smooth on all of ℝᵐ is continuous from ℝᵐ to
// ℝⁿ: it is continuous on the subspace ℝᵐ of itself
// (VecSmoothMapContinuous), which is the whole space.
var SmoothMapContinuous = smoothMapContinuousThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapContinuous",
	Key:  "prop_828f265b879ad187",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀F:((num → real) → num → real).",
		Hypotheses: []string{
			"vec_smooth_map_on⟨m, n⟩({x:num → real | vec⟨m⟩(x)}, F)",
		},
		Conclusion: "continuous_map(euclidean_topology(m), euclidean_topology(n), F)",
	}, func(a *Argument, m, n *Expr[Nat], F *VecFun[Real, DimM, DimN], smooth Fact) {
		a.Show(
			"continuous on ℝᵐ as a subspace of itself",
			By(
				smooth,
				VecSmoothMapContinuous.At(
					a.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨m⟩(x)}"), F),
				euclidean_topology.EuclideanSpace.At(m),
				topological_space.SubtopologySelf.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)"))))
	}),
})}

// SmoothPartial — the partial derivatives of a smooth function are smooth
// and are its derivatives at every point: ContinuouslyDifferentiablePartial
// at each class k + 1 of g.
var SmoothPartial = smoothPartialThm{family.Add(registry.ProofEntry{
	Name: "SmoothPartial",
	Key:  "prop_60cf41d49c4d0070",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀g:((num → real) → real). ∀j:num.",
		Hypotheses: []string{
			"vec_smooth_on⟨n⟩(U, g)",
			"j < n",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, partial_derivative(g, j)) ∧ " +
			"∀x:(num → real). x ∈ U ⇒ partial_derivative_at(g, j, x, partial_derivative(g, j, x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			smooth, below Fact,
		) {
			everyClass := a.Simplified(smooth, Fwd(SmoothOnDef))
			higher := a.Have(
				"class k + 1 of g gives ∂ⱼg of class k, and g's partial "+
					"derivative at each point of U, the value of ∂ⱼg there",
				"∀k:num. "+
					"    vec_continuously_differentiable_on⟨n⟩(U, k, partial_derivative(g, j)) ∧ "+
					"    ∀x:(num → real). x ∈ U ⇒ partial_derivative_at(g, j, x, partial_derivative(g, j, x))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Show(
						"g, smooth, is of class k + 1 on U",
						By(
							below,
							everyClass.At(b.TermAs[Nat]("suc(k)")),
							ContinuouslyDifferentiablePartial.At(n, U, k, g, j)))
				}))
			a.Show(
				"so ∂ⱼg is of every class, and class 1 of g already gives the values",
				Simp(Fwd(SmoothOnDef)),
				By(higher, higher.At(a.TermAs[Nat]("0"))))
		}),
})}

// VecSmoothMapClassOne — a smooth map is of class C¹ as a map: each of its
// coordinates, smooth, is of every class, so of class 1.
var VecSmoothMapClassOne = vecSmoothMapClassOneThm{family.Add(registry.ProofEntry{
	Name: "VecSmoothMapClassOne",
	Key:  "prop_bc794c2390d02392",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			smooth Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(a.Unfolded(smooth, SmoothMapOnDef), SmoothOnDef),
				"f carries U into ℝᵐ",
				"each coordinate of f is of every class on U")
			a.Show(
				"so each coordinate is of class 1",
				Unfold(ContinuouslyDifferentiableMapOnDef),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"the i-th coordinate, below m, is of every class",
						By(below, parts[1]))
				}))
		}),
})}

// LinearCoordinatePartial — a coordinate of a linear map has constant
// partial derivatives, at every sequence c and not only at the n-vectors:
// linearity holds on all sequences, so along e_j through c the i-th
// coordinate of L is L(c)(i) + t·L(e_j)(i), whose increment from 0 to t is
// exactly t·L(e_j)(i).
var LinearCoordinatePartial = linearCoordinatePartialThm{family.Add(registry.ProofEntry{
	Name: "LinearCoordinatePartial",
	Key:  "prop_92f35cdf9d23d8ff",
	Build: family.Theorem(Statement{
		Binders: "∀L:((num → real) → num → real). ∀i j:num. ∀c:(num → real).",
		Hypotheses: []string{
			"vec_linear(L)",
		},
		Conclusion: "partial_derivative_at(λx:(num → real). L(x)(i), j, c, L(basis_vector(j))(i))",
	},
		func(
			a *Argument,
			L *Expr[Fun2[Fun[Nat, Real], Nat, Real]],
			i, j *Expr[Nat],
			c *Expr[Fun[Nat, Real]],
			linear Fact,
		) {
			type point = Fun[Nat, Real]
			direction := a.TermAs[point]("basis_vector(j)")
			laws := a.Conjuncts(
				a.Unfolded(linear, vec_space.VecLinearDef),
				"L carries sums to sums",
				"and scalar multiples to scalar multiples")
			line := a.Have(
				"along e_j through c the i-th coordinate of L moves by t·L(e_j)(i)",
				"∀t:real. L(c + t • basis_vector(j))(i) = L(c)(i) + t * L(basis_vector(j))(i)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					b.Show(
						"L(c + t·e_j) = L(c) + t • L(e_j), read at coordinate i",
						laws[0].At(c, b.TermAs[point]("t • basis_vector(j)")).Rw(),
						laws[1].At(t, direction).Rw(),
						Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
						Refl())
				}))
			increment := a.Have(
				"given ε, every step s moves the i-th coordinate of L from c along e_j by exactly L(e_j)(i)·s",
				Statement{
					Binders: "∀ε:real.",
					Hypotheses: []string{
						"&0 < ε",
					},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    ∀s:real. " +
						"        &0 < |s| ∧ |s| < δ ⇒ " +
						"        |L(c + s • basis_vector(j))(i) - L(c)(i) - L(basis_vector(j))(i) * s| < ε * |s|",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("ε")
					positive := b.Assume()
					b.Take(b.TermAs[Real]("&1"))
					b.Show(
						"δ = 1 serves, the increment being exact",
						SplitConj(
							Case(
								"1 is positive",
								ByArith()),
							Case(
								"and the increment from 0 to s is exactly L(e_j)(i)·s",
								Derive(func(c *Argument) {
									s := c.FixAs[Real]("s")
									step := c.Assume()
									c.Show(
										"so its distance from L(e_j)(i)·s is 0, below ε·|s|",
										ByArith(line.At(s), positive, step))
								}))))
				}))
			start := a.Have(
				"the line through c along e_j passes c at 0",
				"c + &0 • basis_vector(j) = c",
				Funext(),
				Unfold(vec_space.VecAddDef),
				Unfold(vec_space.VecScalarMulDef),
				ByArith())
			a.Show(
				"which is the derivative of t ↦ L(c + t·e_j)(i) at 0",
				Simp(
					Fwd(vec_derivative.PartialDerivativeAtDef),
					Fwd(real_derivative.DerivativeIncrement),
					Fwd(real_ring.SubRightZero)),
				start.Rw(),
				By(increment))
		}),
})}

// LinearSmoothMap — a linear map of ℝⁿ into ℝᵐ is smooth, and its Jacobian
// matrix at every point is its matrix. By LinearCoordinatePartial the
// partial derivative of each coordinate along j is the constant L(e_j)(i);
// the coordinates are continuous, L being continuous on ℝⁿ
// (euclidean_topology.LinearContinuous). So each coordinate below m is of
// class k + 1 on U, its partial derivatives being constants, of class k, and
// with it of class k, for every k; and the Jacobian entry (i, j) is
// L(e_j)(i), which is matrix_of's, L(e_j) vanishing from coordinate m on.
var LinearSmoothMap = linearSmoothMapThm{family.Add(registry.ProofEntry{
	Name: "LinearSmoothMap",
	Key:  "prop_2dff3a129ae7dd7",
	Reading: "vec_linear is linearity on all sequences, so along every " +
		"line L moves by a constant vector and no openness of U is needed.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀L:((num → real) → num → real).",
		Hypotheses: []string{
			"U ⊆ {u:num → real | vec⟨n⟩(u)}",
			"vec_linear(L)",
			"∀u:(num → real). vec⟨n⟩(u) ⇒ vec⟨m⟩(L(u))",
		},
		Conclusion: "vec_smooth_map_on⟨n, m⟩(U, L) ∧ " +
			"∀x:(num → real). x ∈ U ⇒ vec_jacobian_matrix⟨n, m⟩(L, x) = matrix_of(n, L)",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			L *VecFun[Real, DimN, DimM],
			inSpace, linear, maps Fact,
		) {
			type point = Fun[Nat, Real]
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			derivative := a.Have(
				"along e_j the i-th coordinate of L moves at the "+
					"rate L(e_j)(i), its partial derivative at every point",
				"∀i j:num. ∀x:(num → real). "+
					"    partial_derivative_at(λy:(num → real). L(y)(i), j, x, L(basis_vector(j))(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					x := b.FixAs[point]("x")
					b.Show(
						"by LinearCoordinatePartial",
						By(linear, LinearCoordinatePartial.At(L, i, j, x)))
				}))
			constant := a.Have(
				"so ∂ⱼ of the i-th coordinate of L is the constant L(e_j)(i)",
				"∀i j:num. "+
					"    partial_derivative(λx:(num → real). L(x)(i), j) = (λx:(num → real). L(basis_vector(j))(i))",
				Funext(),
				By(derivative, PartialDerivativeValue))
			continuity := a.Have(
				"each coordinate below m is continuous at the points of U, L being continuous on ℝⁿ",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < m",
					},
					Conclusion: "∀x:(num → real). " +
						"    x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). L(y)(i), x)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.FixAs[point]("x")
					inU := b.Assume()
					coordinate := b.TermAs[Fun[point, Real]]("λy:(num → real). L(y)(i)")
					onSpace := b.Have(
						"the i-th coordinate of L is continuous on ℝⁿ",
						"continuous_map(euclidean_topology(n), real_topology, λy:(num → real). L(y)(i))",
						By(
							maps,
							below,
							linear,
							euclidean_topology.LinearContinuous.At(n, m, L),
							euclidean_topology.ContinuousIffCoordinates.At(m, space, L),
							euclidean_topology.EuclideanTopology.At(n)))
					xInSpace := b.Have(
						"x is a point of ℝⁿ",
						"x ∈ ⋃euclidean_topology(n)",
						BySets(inU, inSpace, euclidean_topology.EuclideanSpace.At(n)))
					b.Show(
						"so it is continuous at x",
						By(
							xInSpace,
							onSpace,
							euclidean_topology.EuclideanTopology.At(n),
							continuous.ContinuousIffAt.At(space, reals, coordinate)))
				}))
			classes := a.Have(
				"so each coordinate below m is of every class on U",
				"∀k i:num. i < m ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). L(x)(i))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					classSuc := b.Have(
						"the coordinate is of class k + 1 on U: continuous, with its partial "+
							"derivatives everywhere, each the constant L(e_j)(i), of class k",
						"vec_continuously_differentiable_on⟨n⟩(U, suc(k), λx:(num → real). L(x)(i))",
						Simp(Fwd(ContinuouslyDifferentiableOnDef)),
						Simp(Fwd(constant)),
						By(continuity.At(i), below, derivative, inSpace, At(ContinuouslyDifferentiableConst, n, U, k)))
					b.Show(
						"so it is of class k, k being at most k + 1",
						ByArith(
							classSuc,
							ContinuouslyDifferentiableMono.At(
								n, U, k, b.TermAs[Nat]("suc(k)"), b.TermAs[Fun[point, Real]]("λx:(num → real). L(x)(i)"))))
				}))
			smoothMap := a.Have(
				"L carries U into ℝᵐ and its coordinates below m are smooth on U",
				"vec_smooth_map_on⟨n, m⟩(U, L)",
				Simp(Fwd(SmoothMapOnDef), Fwd(SmoothOnDef)),
				SplitConj(
					Case(
						"L(x) is an m-vector for x ∈ U ⊆ ℝⁿ",
						BySets(maps, inSpace)),
					Case(
						"each coordinate below m is of every class",
						By(classes))))
			jacobian := a.Have(
				"the Jacobian entry (i, j) is L(e_j)(i) for i < m "+
					"and j < n and 0 otherwise, which is matrix_of's entry",
				"∀x:(num → real). vec_jacobian_matrix⟨n, m⟩(L, x) = matrix_of(n, L)",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.Do(Funext())
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Do(Simp(Fwd(JacobianMatrixDef), Fwd(matrix.MatrixOfDef)))
					b.Cases(b.Term("j < n"))
					b.When(
						"for j < n both entries are L(e_j)(i) below m, and from m on L(e_j), an m-vector, vanishes",
						func(c *Argument, below Fact) {
							column := c.Have(
								"L(e_j) vanishes from coordinate m on",
								"∀i:num. m ≤ i ⇒ L(basis_vector(j))(i) = &0",
								By(
									maps.At(c.TermAs[point]("basis_vector(j)")),
									below,
									vec_space.VecBasisVector.At(zero, one, n, j),
									vec_space.VecDef.At(zero, c.VecAs[Real, DimM]("L(basis_vector(j))"))))
							c.Show(
								"the two conditionals agree",
								constant.At(i, j).Rw(),
								ByArith(column.At(i), below))
						})
					b.Otherwise(
						"for j ≥ n both entries are 0",
						func(c *Argument, notBelow Fact) {
							c.Show(
								"both conditionals take their else branch",
								ByArith(notBelow))
						})
				}))
			a.Show(
				"so L is a smooth map whose Jacobian is its matrix",
				By(smoothMap, jacobian))
		}),
})}
