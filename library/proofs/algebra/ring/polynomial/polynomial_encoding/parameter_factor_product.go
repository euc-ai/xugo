package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	p "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/registry"
)

// ParameterFactorProduct — the product of the factors (X−cᵢ)(1−X dᵢ) is a
// polynomial in X over the polynomials in the parameters. Specializing its
// coefficients and evaluating X gives the product of the specialized factors.
var ParameterFactorProduct = parameterFactorProductThm{family.Add(registry.ProofEntry{
	Name: "ParameterFactorProduct",
	Key:  "prop_51c011598f250c10",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "outerRing", Text: "polynomial_ring(polynomial_algebra_ring(R, S))"},
		{Name: "outerVar", Text: "basis_vector(polynomial_algebra_ring(R, S).zero, " +
			"    polynomial_algebra_ring(R, S).one, " +
			"    1)"},
		{Name: "Cst", Text: "λv:((num → num) → A). " +
			"    vec_scalar_mul(polynomial_algebra_ring(R, S).mul, " +
			"        v, " +
			"        basis_vector(polynomial_algebra_ring(R, S).zero, polynomial_algebra_ring(R, S).one, 0))"},
		{Name: "leftF", Text: "λi:B. «outerRing».sub(«outerVar», «Cst»(c(i)))"},
		{Name: "multD", Text: "λi:B. «outerRing».mul(«outerVar», «Cst»(d(i)))"},
		{Name: "rightF", Text: "λi:B. «outerRing».sub(«outerRing».one, «multD»(i))"},
		{Name: "factor", Text: "λi:B. «outerRing».mul(«leftF»(i), «rightF»(i))"},
		{Name: "factorProduct", Text: "list_fold( " +
			"    λi:B. λv:(num → (num → num) → A). «outerRing».mul(«factor»(i), v), l, «outerRing».one)"},
		{Name: "valp", Text: "λρ:(num → A). λv:((num → num) → A). polynomial_value(R, v, ρ)"},
		{Name: "valX", Text: "λρ:(num → A). λy:A. λQ:(num → (num → num) → A). " +
			"    polynomial_eval(T.add, T.zero, T.mul, T.one, λj:num. «valp»(ρ, Q(j)), y)"},
		{Name: "facVal", Text: "λρ:(num → A). λy:A. λi:B. " +
			"    T.mul(T.sub(y, «valp»(ρ, c(i))), T.sub(T.one, T.mul(y, «valp»(ρ, d(i)))))"},
	}, Binders: "∀R T:ring_ops(A). ∀S:set(num). ∀c d:(B → (num → num) → A). ∀l:list(B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, λz:A. z)",
			"∀i:B. list_member(i, l) ⇒ c(i) ∈ polynomial_algebra(R, S) ∧ d(i) ∈ polynomial_algebra(R, S)",
		},
		Conclusion: "∃Q:(num → (num → num) → A). " +
			"    Q ∈ «outerRing».carrier ∧ " +
			"    (∀ρ:(num → A). ∀y:A. " +
			"        (∀j:num. j ∈ S ⇒ ρ(j) ∈ R.carrier) ∧ y ∈ T.carrier ⇒ " +
			"        «valX»(ρ, y, Q) = list_fold(λi:B. λv:A. T.mul(«facVal»(ρ, y, i), v), l, T.one))",
	}, func(
		a *Argument,
		R, T *Expr[RingOps[A]],
		S *Expr[Set[Nat]],
		c, d *Arrow[B, Fun[Fun[Nat, Nat], A]],
		l *Expr[list.List[B]],
		embedding, parameters Fact,
	) {
		type coeff = Fun[Fun[Nat, Nat], A]
		type poly = Fun[Nat, coeff]
		P := a.TermAs[RingOps[coeff]]("polynomial_algebra_ring(R, S)")
		U := a.TermAs[RingOps[poly]]("«outerRing»")
		id := a.TermAs[Fun[A, A]]("λz:A. z")
		X := a.TermAs[poly]("«outerVar»")
		one := a.TermAs[poly]("«outerRing».one")
		consts := a.TermAs[Fun[coeff, poly]]("«Cst»")
		factors := a.TermAs[Fun[B, poly]]("«factor»")
		product := a.TermAs[poly]("«factorProduct»")
		ring := a.Have(
			"the parameter algebra and its polynomial ring are commutative rings",
			"comm_ring_on(R) ∧ "+
				"comm_ring_on(polynomial_algebra_ring(R, S)) ∧ "+
				"comm_ring_on(«outerRing») ∧ "+
				"polynomial_algebra_ring(R, S).carrier = polynomial_algebra(R, S)",
			By(
				embedding,
				rh.Source.At(R, T, id),
				pa.PolynomialAlgebraCommRingOn.At(R, S),
				pa.PolynomialAlgebraRingDef.At(R, S),
				p.PolynomialRingOn.At(P)))
		fixed := a.Have(
			"the indeterminate and unit belong to the polynomial ring and constants embed in it",
			"«outerVar» ∈ «outerRing».carrier ∧ "+
				"«outerRing».one ∈ «outerRing».carrier ∧ "+
				"ring_homomorphism(polynomial_algebra_ring(R, S), «outerRing», «Cst»)",
			BySets(
				ring,
				p.BasisVectorOver.At(P, a.TermAs[Nat]("1")),
				cr.OneIn.At(U),
				p.ConstantPolynomialHomomorphism.At(P)))
		in := a.Have(
			"the two constants and all pieces of each factor are polynomials",
			Statement{
				Binders: "∀i:B.",
				Hypotheses: []string{
					"list_member(i, l)",
				},
				Conclusion: "«Cst»(c(i)) ∈ «outerRing».carrier ∧ " +
					"«Cst»(d(i)) ∈ «outerRing».carrier ∧ " +
					"«leftF»(i) ∈ «outerRing».carrier ∧ " +
					"«multD»(i) ∈ «outerRing».carrier ∧ " +
					"«rightF»(i) ∈ «outerRing».carrier ∧ " +
					"«factor»(i) ∈ «outerRing».carrier",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[B]("i")
				mem := b.Assume()
				ac := b.TermAs[poly]("«Cst»(c(i))")
				ad := b.TermAs[poly]("«Cst»(d(i))")
				mul := b.TermAs[poly]("«multD»(i)")
				left := b.TermAs[poly]("«leftF»(i)")
				right := b.TermAs[poly]("«rightF»(i)")
				base := b.Have(
					"embed both parameter polynomials as constants",
					"«Cst»(c(i)) ∈ «outerRing».carrier ∧ «Cst»(d(i)) ∈ «outerRing».carrier",
					By(
						mem,
						parameters.At(i),
						ring,
						fixed,
						rh.MapIn.At(P, U, consts, c.Apply(i)),
						rh.MapIn.At(P, U, consts, d.Apply(i))))
				lin := b.Have(
					"subtract the first constant and multiply the second by the indeterminate",
					"«leftF»(i) ∈ «outerRing».carrier ∧ «multD»(i) ∈ «outerRing».carrier",
					By(base, fixed, ring, cr.SubIn.At(U, X, ac), cr.MulIn.At(U, X, ad)))
				sub := b.Have(
					"subtract the second linear term from one",
					"«rightF»(i) ∈ «outerRing».carrier",
					By(fixed, lin, ring, cr.SubIn.At(U, one, mul)))
				b.Show(
					"multiply the two linear factors",
					By(base, lin, sub, ring, cr.MulIn.At(U, left, right)))
			}))
		uid := a.TermAs[Fun[poly, poly]]("λv:(num → (num → num) → A). v")
		closed := a.Have(
			"the finite product is a polynomial in the indeterminate",
			"«factorProduct» ∈ «outerRing».carrier",
			By(ring, in, rh.RingHomIdentity.At(U), At(rh.ListFactorProduct, U, U, uid, factors, factors, l)))
		values := a.Have(
			"specialization gives the product of the specialized factors",
			Statement{
				Binders: "∀ρ:(num → A). ∀y:A.",
				Hypotheses: []string{
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ R.carrier",
					"y ∈ T.carrier",
				},
				Conclusion: "«valX»(ρ, y, «factorProduct») = " +
					"list_fold(λi:B. λv:A. T.mul(«facVal»(ρ, y, i), v), l, T.one)",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				y := b.FixAs[A]("y")
				valid := b.Assume()
				ev := b.TermAs[Fun[coeff, A]]("«valp»(ρ)")
				F := b.TermAs[Fun[poly, A]]("«valX»(ρ, y)")
				scalar := b.Have(
					"specializing the parameters is a scalar ring map",
					"ring_homomorphism(polynomial_algebra_ring(R, S), R, «valp»(ρ))",
					By(valid, ring, PolynomialValueHom.At(R, rho, S)))
				extended := b.Have(
					"include the scalar values in the evaluation ring",
					"ring_homomorphism(polynomial_algebra_ring(R, S), T, «valp»(ρ))",
					By(scalar, embedding, rh.RingHomCompose.At(P, R, T, ev, id)))
				mapped := b.Have(
					"evaluation sends the indeterminate to its argument and acts on constants by specialization",
					"ring_homomorphism(«outerRing», T, «valX»(ρ, y)) ∧ "+
						"(∀v:((num → num) → A). "+
						"    v ∈ polynomial_algebra_ring(R, S).carrier ⇒ «valX»(ρ, y, «Cst»(v)) = «valp»(ρ, v)) ∧ "+
						"«valX»(ρ, y, «outerVar») = y",
					By(valid, extended, pe.MappedEvaluationHomomorphism.At(P, T, ev, y)))
				images := b.Have(
					"each factor specializes to the stated product of two differences",
					Statement{
						Binders: "∀i:B.",
						Hypotheses: []string{
							"list_member(i, l)",
						},
						Conclusion: "«factor»(i) ∈ «outerRing».carrier ∧ «valX»(ρ, y, «factor»(i)) = «facVal»(ρ, y, i)",
					},
					Derive(func(z *Argument) {
						i := z.FixAs[B]("i")
						mem := z.Assume()
						ac := z.TermAs[poly]("«Cst»(c(i))")
						ad := z.TermAs[poly]("«Cst»(d(i))")
						mul := z.TermAs[poly]("«multD»(i)")
						left := z.TermAs[poly]("«leftF»(i)")
						right := z.TermAs[poly]("«rightF»(i)")
						linear := z.Have(
							"evaluate the first difference and the second monomial",
							"«valX»(ρ, y, «leftF»(i)) = T.sub(y, «valp»(ρ, c(i))) ∧ "+
								"«valX»(ρ, y, «multD»(i)) = T.mul(y, «valp»(ρ, d(i)))",
							By(
								mem,
								parameters.At(i),
								ring,
								fixed,
								in.At(i),
								mapped,
								rh.MapSub.At(U, T, F, X, ac),
								rh.MapMul.At(U, T, F, X, ad)))
						other := z.Have(
							"evaluate the second difference",
							"«valX»(ρ, y, «rightF»(i)) = T.sub(T.one, T.mul(y, «valp»(ρ, d(i))))",
							By(mem, in.At(i), mapped, fixed, linear, rh.MapOne.At(U, T, F), rh.MapSub.At(U, T, F, one, mul)))
						z.Show(
							"multiply the two evaluated differences",
							By(mem, in.At(i), other, linear, mapped, rh.MapMul.At(U, T, F, left, right)))
					}))
				b.Show(
					"apply multiplicativity to the full list",
					By(
						images,
						mapped,
						At(rh.ListFactorProduct, U, T, F, factors, b.TermAs[Fun[B, A]]("«facVal»(ρ, y)"), l)))
			}))
		a.Take(product)
		a.Show(
			"the formal product is a polynomial whose specializations "+
				"are the products of the specialized factors",
			By(closed, values))
	}),
})}
