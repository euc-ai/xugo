package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pv "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/registry"
)

// FixedParameterFactors — fixing a chart element y makes the product of
// (y−cᵢ)(1−y dᵢ) a chart polynomial in the scalar parameters.
var FixedParameterFactors = fixedParameterFactorsThm{family.Add(registry.ProofEntry{
	Name: "FixedParameterFactors",
	Key:  "prop_a89f570666eb9e87",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "leftF", Text: "λi:B. " +
			"    polynomial_algebra_ring(T, S).sub(polynomial_algebra_const(T, y), c(i))"},
		{Name: "multD", Text: "λi:B. " +
			"    polynomial_algebra_ring(T, S).mul(polynomial_algebra_const(T, y), d(i))"},
		{Name: "rightF", Text: "λi:B. " +
			"    polynomial_algebra_ring(T, S).sub(polynomial_algebra_ring(T, S).one, «multD»(i))"},
		{Name: "factor", Text: "λi:B. polynomial_algebra_ring(T, S).mul(«leftF»(i), «rightF»(i))"},
		{Name: "allFactors", Text: "list_fold( " +
			"    λi:B. λv:((num → num) → A). polynomial_algebra_ring(T, S).mul(«factor»(i), v), " +
			"    l, " +
			"    polynomial_algebra_ring(T, S).one)"},
		{Name: "valp", Text: "λρ:(num → A). λv:((num → num) → A). " +
			"    polynomial_value(restrict_ring(T, k), v, ρ)"},
		{Name: "valT", Text: "λρ:(num → A). polynomial_algebra_eval(T, T, λu:A. u, ρ)"},
		{Name: "facVal", Text: "λρ:(num → A). λi:B. " +
			"    T.mul(T.sub(y, «valp»(ρ, c(i))), T.sub(T.one, T.mul(y, «valp»(ρ, d(i)))))"},
	}, Binders: "∀T:ring_ops(A). ∀k:set(A). ∀S:set(num). ∀y:A. ∀c d:(B → (num → num) → A). ∀l:list(B).",
		Hypotheses: []string{
			"comm_ring_on(T)",
			"k ⊆ T.carrier",
			"y ∈ T.carrier",
			"∀i:B. " +
				"    list_member(i, l) ⇒ " +
				"    c(i) ∈ polynomial_algebra(restrict_ring(T, k), S) ∧ " +
				"    d(i) ∈ polynomial_algebra(restrict_ring(T, k), S)",
		},
		Conclusion: "∃V:((num → num) → A). " +
			"    V ∈ polynomial_algebra(T, S) ∧ " +
			"    (∀ρ:(num → A). " +
			"        (∀j:num. j ∈ S ⇒ ρ(j) ∈ k) ⇒ " +
			"        polynomial_value(T, V, ρ) = list_fold(λi:B. λv:A. T.mul(«facVal»(ρ, i), v), l, T.one))",
	}, func(
		a *Argument,
		T *Expr[RingOps[A]],
		k *Expr[Set[A]],
		S *Expr[Set[Nat]],
		y *Expr[A],
		c, d *Arrow[B, Fun[Fun[Nat, Nat], A]],
		l *Expr[list.List[B]],
		ring, sub, yin, parameters Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		P := a.TermAs[RingOps[poly]]("polynomial_algebra_ring(T, S)")
		Y := a.TermAs[poly]("polynomial_algebra_const(T, y)")
		one := a.TermAs[poly]("polynomial_algebra_ring(T, S).one")
		factors := a.TermAs[Fun[B, poly]]("«factor»")
		all := a.TermAs[poly]("«allFactors»")
		id := a.TermAs[Fun[A, A]]("λu:A. u")
		fixed := a.Have(
			"the chart constant and unit belong to the parameter algebra",
			"comm_ring_on(polynomial_algebra_ring(T, S)) ∧ "+
				"polynomial_algebra_ring(T, S).carrier = polynomial_algebra(T, S) ∧ "+
				"polynomial_algebra_const(T, y) ∈ polynomial_algebra_ring(T, S).carrier ∧ "+
				"polynomial_algebra_ring(T, S).one ∈ polynomial_algebra_ring(T, S).carrier",
			By(
				ring,
				yin,
				pa.PolynomialAlgebraRingDef.At(T, S),
				pa.PolynomialAlgebraCommRingOn.At(T, S),
				pa.PolynomialAlgebraConstHom.At(T, S),
				rh.MapIn.At(T, P, a.TermAs[Fun[A, poly]]("polynomial_algebra_const(T)"), y),
				cr.OneIn.At(P)))
		in := a.Have(
			"each factor and its intermediate terms belong to the chart polynomial ring",
			Statement{
				Binders: "∀i:B.",
				Hypotheses: []string{
					"list_member(i, l)",
				},
				Conclusion: "c(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
					"d(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
					"«leftF»(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
					"«multD»(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
					"«rightF»(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
					"«factor»(i) ∈ polynomial_algebra_ring(T, S).carrier",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				mem := b.Assume()
				mul := b.TermAs[poly]("«multD»(i)")
				left := b.TermAs[poly]("«leftF»(i)")
				right := b.TermAs[poly]("«rightF»(i)")
				base := b.Have(
					"read the two scalar polynomials in the chart",
					"c(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ d(i) ∈ polynomial_algebra_ring(T, S).carrier",
					BySets(mem, parameters.At(i), sub, pa.PolynomialAlgebraOverMono.At(T, k, S)))
				lin := b.Have(
					"the first difference and the second monomial are chart polynomials",
					"«leftF»(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ "+
						"«multD»(i) ∈ polynomial_algebra_ring(T, S).carrier",
					By(base, fixed, cr.SubIn.At(P, Y, c.Apply(i)), cr.MulIn.At(P, Y, d.Apply(i))))
				rightIn := b.Have(
					"the second linear factor is a chart polynomial",
					"«rightF»(i) ∈ polynomial_algebra_ring(T, S).carrier",
					By(fixed, lin, cr.SubIn.At(P, one, mul)))
				b.Show(
					"multiply the two linear factors",
					By(base, lin, rightIn, fixed, cr.MulIn.At(P, left, right)))
			}))
		pid := a.TermAs[Fun[poly, poly]]("λv:((num → num) → A). v")
		closed := a.Have(
			"the finite product is a chart polynomial",
			"«allFactors» ∈ polynomial_algebra(T, S)",
			By(fixed, in, rh.RingHomIdentity.At(P), At(rh.ListFactorProduct, P, P, pid, factors, factors, l)))
		vals := a.Have(
			"the polynomial evaluates to the finite product",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ k",
				},
				Conclusion: "polynomial_value(T, «allFactors», ρ) = " +
					"list_fold(λi:B. λv:A. T.mul(«facVal»(ρ, i), v), l, T.one)",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				F := b.TermAs[Fun[poly, A]]("«valT»(ρ)")
				ok := b.Have(
					"all active coordinates are in the chart ring",
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ T.carrier",
					BySets(sub, valid))
				mapped := b.Have(
					"the chart evaluation is a homomorphism sending the specified constant to y",
					"ring_homomorphism(polynomial_algebra_ring(T, S), T, «valT»(ρ)) ∧ "+
						"«valT»(ρ, polynomial_algebra_const(T, y)) = y",
					By(
						ring,
						ok,
						yin,
						rh.RingHomIdentity.At(T),
						pv.PolynomialAlgebraEvalHom.At(T, T, id, rho, S),
						pv.PolynomialAlgebraEvalConst.At(T, T, id, rho, y)))
				same := b.Have(
					"scalar and chart evaluation use the same operations",
					"∀v:((num → num) → A). «valT»(ρ, v) = «valp»(ρ, v)",
					Simp(
						Fwd(PolynomialValueDef),
						Fwd(pv.PolynomialAlgebraEvalDef),
						Fwd(pv.MonomialEvalDef),
						Fwd(mr.RestrictRingDef)),
					Basic())
				images := b.Have(
					"each chart factor has the prescribed specialized value",
					Statement{
						Binders: "∀i:B.",
						Hypotheses: []string{
							"list_member(i, l)",
						},
						Conclusion: "«factor»(i) ∈ polynomial_algebra_ring(T, S).carrier ∧ " +
							"«valT»(ρ, «factor»(i)) = «facVal»(ρ, i)",
					},
					Derive(func(z *Argument) {
						i := z.FixAs[B]("i")
						mem := z.Assume()
						mul := z.TermAs[poly]("«multD»(i)")
						left := z.TermAs[poly]("«leftF»(i)")
						right := z.TermAs[poly]("«rightF»(i)")
						linear := z.Have(
							"evaluation takes the first difference and the second monomial to their values",
							"«valT»(ρ, «leftF»(i)) = T.sub(y, «valp»(ρ, c(i))) ∧ "+
								"«valT»(ρ, «multD»(i)) = T.mul(y, «valp»(ρ, d(i)))",
							By(
								mem,
								fixed,
								in.At(i),
								mapped,
								same.At(c.Apply(i)),
								same.At(d.Apply(i)),
								rh.MapSub.At(P, T, F, Y, c.Apply(i)),
								rh.MapMul.At(P, T, F, Y, d.Apply(i))))
						other := z.Have(
							"evaluate the second difference",
							"«valT»(ρ, «rightF»(i)) = T.sub(T.one, T.mul(y, «valp»(ρ, d(i))))",
							By(mem, in.At(i), mapped, fixed, linear, rh.MapOne.At(P, T, F), rh.MapSub.At(P, T, F, one, mul)))
						z.Show(
							"multiply the two specialized differences",
							By(mem, in.At(i), other, linear, mapped, rh.MapMul.At(P, T, F, left, right)))
					}))
				b.Show(
					"evaluation preserves their product",
					By(
						images,
						mapped,
						PolynomialValueDef.At(T, all, rho),
						At(rh.ListFactorProduct, P, T, F, factors, b.TermAs[Fun[B, A]]("«facVal»(ρ)"), l)))
			}))
		a.Take(all)
		a.Show(
			"take the chart-polynomial product",
			By(closed, vals))
	}),
})}
