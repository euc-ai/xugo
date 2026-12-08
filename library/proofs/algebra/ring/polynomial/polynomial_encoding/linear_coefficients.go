package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cm "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	fm "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	mh "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	ae "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// coefficientwiseLinearEvaluation — a scalar-linear map between subalgebras
// commutes with evaluation at scalar parameters when applied coefficient by
// coefficient, even when the map itself does not preserve products.
var coefficientwiseLinearEvaluation = coefficientwiseLinearEvaluationThm{family.Add(registry.ProofEntry{
	Name: "coefficientwiseLinearEvaluation",
	Key:  "prop_753ed5ed2742deae",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "fromSpace", Text: "restrict_module(regular_module(R), V)"},
			{Name: "toSpace", Text: "restrict_module(regular_module(R), W)"},
			{Name: "Q", Text: "λm:(num → num). q(P(m))"},
			{Name: "supportQ", Text: "fun_support(R.zero, «Q»)"},
			{Name: "valueM", Text: "λx:(num → A). λm:(num → num). monomial_eval(restrict_ring(R, k), x, m)"},
			{Name: "rowV", Text: "λx:(num → A). λm:(num → num). R.mul(P(m), «valueM»(x, m))"},
			{Name: "rowW", Text: "λx:(num → A). λm:(num → num). R.mul(q(P(m)), «valueM»(x, m))"},
		},
		Binders: "∀R:ring_ops(A). ∀k V W:set(A). ∀q:(A → A). ∀S:set(num). ∀P:((num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"subring(R, k)",
			"subring(R, V)",
			"subring(R, W)",
			"k ⊆ V",
			"k ⊆ W",
			"module_homomorphism(restrict_ring(R, k), «fromSpace», «toSpace», q)",
			"P ∈ polynomial_algebra(restrict_ring(R, V), S)",
		},
		Conclusion: "«Q» ∈ polynomial_algebra(restrict_ring(R, W), S) ∧ " +
			"(∀x:(num → A). " +
			"    (∀i:num. i ∈ S ⇒ x(i) ∈ k) ⇒ " +
			"    q(polynomial_value(restrict_ring(R, V), P, x)) = " +
			"    polynomial_value(restrict_ring(R, W), «Q», x))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k, V, W *Expr[Set[A]],
		q *Arrow[A, A],
		S *Expr[Set[Nat]],
		P *Arrow[Fun[Nat, Nat], A],
		ring, kSub, vSub, wSub, kV, kW, linear, given Fact,
	) {
		type mon = Fun[Nat, Nat]
		K := a.TermAs[RingOps[A]]("restrict_ring(R, k)")
		F := a.TermAs[RingOps[A]]("restrict_ring(R, V)")
		G := a.TermAs[RingOps[A]]("restrict_ring(R, W)")
		M := a.TermAs[mr.ModuleOps[A, A]]("«fromSpace»")
		N := a.TermAs[mr.ModuleOps[A, A]]("«toSpace»")
		zero := a.TermAs[A]("R.zero")
		mons := a.TermAs[Set[mon]]("monomials(S)")
		supp := a.TermAs[Set[mon]]("fun_support(R.zero, P)")
		suppQ := a.TermAs[Set[mon]]("«supportQ»")
		Q := a.TermAs[Fun[mon, A]]("«Q»")
		id := a.TermAs[Fun[A, A]]("λa:A. a")
		rings := a.Have(
			"all three restricted rings are commutative",
			"comm_ring_on(restrict_ring(R, k)) ∧ "+
				"comm_ring_on(restrict_ring(R, V)) ∧ "+
				"comm_ring_on(restrict_ring(R, W))",
			By(
				ring,
				kSub,
				vSub,
				wSub,
				cr.SubringRingOn.At(R, k),
				cr.SubringRingOn.At(R, V),
				cr.SubringRingOn.At(R, W)))
		ops := a.Have(
			"the three rings use the ambient operations",
			"restrict_ring(R, k).carrier = k ∧ "+
				"restrict_ring(R, V).carrier = V ∧ "+
				"restrict_ring(R, W).carrier = W ∧ "+
				"restrict_ring(R, k).mul = R.mul ∧ "+
				"restrict_ring(R, k).one = R.one ∧ "+
				"restrict_ring(R, V).mul = R.mul ∧ "+
				"restrict_ring(R, V).one = R.one ∧ "+
				"restrict_ring(R, V).add = R.add ∧ "+
				"restrict_ring(R, V).zero = R.zero ∧ "+
				"restrict_ring(R, W).mul = R.mul ∧ "+
				"restrict_ring(R, W).one = R.one ∧ "+
				"restrict_ring(R, W).add = R.add ∧ "+
				"restrict_ring(R, W).zero = R.zero",
			Simp(Fwd(mr.RestrictRingDef)),
			Basic())
		modules := a.Have(
			"the module scalar operations are multiplication",
			"«fromSpace».carrier = V ∧ "+
				"«fromSpace».zero = R.zero ∧ "+
				"«fromSpace».add = R.add ∧ "+
				"«fromSpace».smul = R.mul ∧ "+
				"«toSpace».carrier = W ∧ "+
				"«toSpace».zero = R.zero ∧ "+
				"«toSpace».add = R.add ∧ "+
				"«toSpace».smul = R.mul",
			Simp(Fwd(mr.RestrictModuleDef), Fwd(mr.RegularModuleDef)),
			Basic())
		src := a.Have(
			"the source coefficients are supported on finitely many monomials",
			"finite(fun_support(R.zero, P)) ∧ "+
				"fun_support(R.zero, P) ⊆ monomials(S) ∧ "+
				"(∀m:(num → num). P(m) ∈ V)",
			By(given, ops, pa.PolynomialAlgebraDef.At(F, S), fm.FiniteSuppMember.At(zero, V, mons, P)))
		maps := a.Have(
			"the linear map takes zero to zero and sends the coefficients into the target",
			"q(R.zero) = R.zero ∧ (∀m:(num → num). q(P(m)) ∈ W)",
			By(linear, modules, src, mh.HomZero.At(K, M, N, q), At(mh.HomIn, K, M, N, q)))
		inc := a.Have(
			"applying the linear map can only shrink the support",
			"«supportQ» ⊆ fun_support(R.zero, P)",
			BySets(maps, functions.FunSupportDef.At(zero, P), functions.FunSupportDef.At(zero, Q)))
		dest := a.Have(
			"the resulting coefficients form a polynomial in the same variables",
			"«Q» ∈ polynomial_algebra(restrict_ring(R, W), S)",
			BySets(
				ops,
				src,
				maps,
				inc,
				finite_set.FiniteSubset.At(suppQ, supp),
				pa.PolynomialAlgebraDef.At(G, S),
				fm.FiniteSuppMember.At(zero, W, mons, Q)))
		rule := a.Have(
			"evaluation on the scalars commutes with the linear map",
			Statement{
				Binders: "∀x:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ∈ S ⇒ x(i) ∈ k",
				},
				Conclusion: "q(polynomial_value(restrict_ring(R, V), P, x)) = " +
					"polynomial_value(restrict_ring(R, W), «Q», x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, A]]("x")
				params := b.Assume()
				agree := b.Have(
					"a monomial at scalar parameters has the same value in all three rings",
					"∀m:(num → num). "+
						"    monomial_eval(restrict_ring(R, V), x, m) = «valueM»(x, m) ∧ "+
						"    monomial_eval(restrict_ring(R, W), x, m) = «valueM»(x, m)",
					Simp(Fwd(ae.MonomialEvalDef)),
					By(ops))
				scalars := b.Have(
					"each monomial used by the polynomial evaluates in k",
					"∀m:(num → num). m ∈ fun_support(R.zero, P) ⇒ «valueM»(x, m) ∈ k",
					b.ForEach(func(m *Expr[mon]) Action {
						return BySets(ops, params, src, rings, ae.MonomialEvalIn.At(K, S, x, m))
					}))
				placed := b.Have(
					"every source summand belongs to its module",
					"∀m:(num → num). m ∈ fun_support(R.zero, P) ⇒ «rowV»(x, m) ∈ «fromSpace».carrier",
					Derive(func(d *Argument) {
						m := d.FixAs[mon]("m")
						member := d.Assume()
						d.Show(
							"the chart contains the coefficient and the scalar factor",
							BySets(
								src,
								scalars.At(m),
								member,
								kV,
								ops,
								modules,
								rings,
								At(cr.MulIn, F, P.Apply(m), d.TermAs[A]("«valueM»(x, m)"))))
					}))
				commute := b.Have(
					"the linear map commutes with each scalar factor",
					"∀m:(num → num). m ∈ fun_support(R.zero, P) ⇒ q(«rowV»(x, m)) = «rowW»(x, m)",
					Derive(func(d *Argument) {
						m := d.FixAs[mon]("m")
						inside := d.Assume()
						v := d.TermAs[A]("«valueM»(x, m)")
						qb := d.TermAs[A]("q(P(m))")
						members := d.Have(
							"the three factors lie in the ambient ring",
							"«valueM»(x, m) ∈ R.carrier ∧ P(m) ∈ R.carrier ∧ q(P(m)) ∈ R.carrier",
							BySets(
								inside,
								scalars.At(m),
								src,
								maps,
								kSub,
								vSub,
								wSub,
								cr.SubringSubset.At(R, k),
								cr.SubringSubset.At(R, V),
								cr.SubringSubset.At(R, W)))
						d.Show(
							"commute the coefficient and use scalar linearity",
							By(
								inside,
								scalars.At(m),
								src,
								maps,
								modules,
								ops,
								linear,
								members,
								mh.HomSmul.At(K, M, N, q, v, P.Apply(m)),
								cm.CommOn.Read(cr.MulMonoidOn.Read(ring)).AsFact().At(v, P.Apply(m)),
								cm.CommOn.Read(cr.MulMonoidOn.Read(ring)).AsFact().At(v, qb)))
					}))
				rowV := b.TermAs[Fun[mon, A]]("«rowV»(x)")
				rowW := b.TermAs[Fun[mon, A]]("«rowW»(x)")
				targetSum := b.Have(
					"summing the images gives the target sum",
					"module_sum(R.add, R.zero, fun_support(R.zero, P), λm:(num → num). q(«rowV»(x, m))) = "+
						"module_sum(R.add, R.zero, fun_support(R.zero, P), «rowW»(x))",
					By(
						commute,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							zero,
							supp,
							b.TermAs[Fun[mon, A]]("λm:(num → num). q(«rowV»(x, m))"),
							rowW)))
				add := b.Have(
					"the linear map carries the source sum to the sum of its images",
					"q(module_sum(R.add, R.zero, fun_support(R.zero, P), «rowV»(x))) = "+
						"module_sum(R.add, R.zero, fun_support(R.zero, P), «rowW»(x))",
					By(src, linear, placed, modules, targetSum, mh.HomSum.At(K, M, N, q, supp, rowV)))
				leftId := b.Have(
					"the identity maps the coefficient ring to itself",
					"ring_homomorphism(restrict_ring(R, V), restrict_ring(R, V), λa:A. a)",
					By(rings, rh.RingHomIdentity.At(F)))
				leftX := b.Have(
					"the parameters belong to the coefficient ring",
					"∀i:num. i ∈ S ⇒ x(i) ∈ restrict_ring(R, V).carrier",
					BySets(params, ops, kV))
				leftC := b.Have(
					"every coefficient belongs to its ring",
					"∀m:(num → num). P(m) ∈ restrict_ring(R, V).carrier",
					By(ops, src, maps))
				leftS := b.Have(
					"the common set contains the support",
					"fun_support(restrict_ring(R, V).zero, P) ⊆ fun_support(R.zero, P)",
					BySets(ops, inc))
				leftRaw := GroupPremises(
					leftId, leftX, leftC, src, leftS, ae.PolynomialAlgebraEvalOver.At(F, F, id, x, S, supp, P))
				leftFactors := b.Have(
					"the row uses the same monomial values as the scalar evaluation",
					"(λm:(num → num). restrict_ring(R, V).mul(P(m), monomial_eval(restrict_ring(R, V), x, m))) = "+
						"«rowV»(x)",
					Funext(),
					Derive(func(z *Argument) {
						m := z.FixAs[mon]("m")
						z.Show(
							"the operations and monomial values agree",
							By(ops, agree.At(m)))
					}))
				left := b.Have(
					"evaluate the polynomial using the common finite support",
					"polynomial_value(restrict_ring(R, V), P, x) = "+
						"module_sum(R.add, R.zero, fun_support(R.zero, P), «rowV»(x))",
					By(Normalized, ops, leftRaw, leftFactors, PolynomialValueDef.At(F, P, x)))
				rightId := b.Have(
					"the identity maps the coefficient ring to itself",
					"ring_homomorphism(restrict_ring(R, W), restrict_ring(R, W), λa:A. a)",
					By(rings, rh.RingHomIdentity.At(G)))
				rightX := b.Have(
					"the parameters belong to the coefficient ring",
					"∀i:num. i ∈ S ⇒ x(i) ∈ restrict_ring(R, W).carrier",
					BySets(params, ops, kW))
				rightC := b.Have(
					"every coefficient belongs to its ring",
					"∀m:(num → num). «Q»(m) ∈ restrict_ring(R, W).carrier",
					By(ops, src, maps))
				rightS := b.Have(
					"the common set contains the support",
					"fun_support(restrict_ring(R, W).zero, «Q») ⊆ fun_support(R.zero, P)",
					BySets(ops, inc))
				rightRaw := GroupPremises(
					rightId, rightX, rightC, src, rightS, ae.PolynomialAlgebraEvalOver.At(G, G, id, x, S, supp, Q))
				rightFactors := b.Have(
					"the row uses the same monomial values as the scalar evaluation",
					"(λm:(num → num). restrict_ring(R, W).mul(«Q»(m), monomial_eval(restrict_ring(R, W), x, m))) = "+
						"«rowW»(x)",
					Funext(),
					Derive(func(z *Argument) {
						m := z.FixAs[mon]("m")
						z.Show(
							"the operations and monomial values agree",
							By(ops, agree.At(m)))
					}))
				right := b.Have(
					"evaluate the polynomial using the common finite support",
					"polynomial_value(restrict_ring(R, W), «Q», x) = "+
						"module_sum(R.add, R.zero, fun_support(R.zero, P), «rowW»(x))",
					By(Normalized, ops, rightRaw, rightFactors, PolynomialValueDef.At(G, Q, x)))
				b.Show(
					"both evaluations are the corresponding finite sums",
					By(left, right, add))
			}))
		a.Show(
			"the coefficientwise image is a polynomial with the indicated values",
			By(dest, rule))
	}),
})}
