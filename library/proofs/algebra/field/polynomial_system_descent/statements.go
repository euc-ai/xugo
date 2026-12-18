package polynomial_system_descent

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"

	// algebraically_closed_field_transfer states EmbeddingElementary, which ByElementarity's
	// embedding mode reads by name: the import keeps this chapter above it in Go's import graph.
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraically_closed_field_transfer"
)

// PolynomialSystemDef — A tuple satisfying a finite list of equations and a finite list of inequations.
var PolynomialSystemDef = polynomialSystemDefThm{family.Define(registry.DefEntry{
	Name:  "PolynomialSystemDef",
	Const: "polynomial_system_solution",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → (num → num) → A) → " +
		"(num → (num → num) → A) → " +
		"(num → A) → " +
		"bool",
	Key: "prop_cac2de71f4de8b97",
	Equations: []string{
		"∀R:ring_ops(A). ∀n r s:num. ∀P Q:(num → (num → num) → A). ∀x:(num → A). " +
			"    polynomial_system_solution(R, n, r, s, P, Q, x) ⇔ " +
			"    ring_tuple(R, n, x) ∧ " +
			"    (∀j:num. j < r ⇒ polynomial_value(R, P(j), x) = R.zero) ∧ " +
			"    (∀j:num. j < s ⇒ polynomial_value(R, Q(j), x) ≠ R.zero)",
	},
})}

// SolutionDescent — finite polynomial systems with inequations descend along algebraically closed
// embeddings: both systems read as one formula with P and Q its parameters, bounded at the common
// degree bound of their memberships, encoded in one environment over F and their images in its
// image over G, and algebraically_closed_field_transfer.EmbeddingElementary makes the embedding
// elementary at it.
var SolutionDescent = solutionDescentThm{family.Add(registry.ProofEntry{
	Name: "SolutionDescent",
	Key:  "prop_b241084949111f6d",
	Reading: "The system over G applies i to every coefficient of P and Q. " +
		"Solvability goes both ways, inequations included, because i embeds one " +
		"algebraically closed field elementarily in the other. With no constraints " +
		"the zero tuple is a solution; dimension zero leaves only constant conditions.",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀G:field_ops(B). " +
			"∀i:(A → B). " +
			"∀n r s:num. " +
			"∀P Q:(num → (num → num) → A).",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"algebraically_closed_field_on(G)",
			"ring_homomorphism(field_ring(F), field_ring(G), i)",
			"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(F), {v:num | v < n})",
			"∀j:num. j < s ⇒ Q(j) ∈ polynomial_algebra(field_ring(F), {v:num | v < n})",
		},
		Conclusion: "(∃y:(num → B). " +
			"    polynomial_system_solution(field_ring(G), " +
			"        n, " +
			"        r, " +
			"        s, " +
			"        λj:num. λm:(num → num). i(P(j, m)), " +
			"        λj:num. λm:(num → num). i(Q(j, m)), " +
			"        y)) ⇔ " +
			"∃x:(num → A). polynomial_system_solution(field_ring(F), n, r, s, P, Q, x)",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		G *Expr[FieldOps[B]],
		i *Arrow[A, B],
		n, r, s *Expr[Nat],
		P, Q *Arrow2[Nat, Fun[Nat, Nat], A],
		closedF algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
		closedG algebraic_closure.AlgebraicallyClosedFieldFact[on.G],
		hom, pIn, qIn Fact,
	) {
		a.Show(
			"solvable over G exactly when over F, i being elementary "+
				"(algebraically_closed_field_transfer.EmbeddingElementary)",
			ByElementarity(nil, closedF, closedG, hom, pIn, qIn))
	}),
})}

// MatrixEquationsDescend — a finite system of equations c(y) = Σ_z (Π_s x(v(s, y, z)))·q(z)
// with coefficients in an algebraically closed field F, solvable in an algebraically
// closed field G that F maps into, is solvable in F. Each equation is a polynomial in
// finitely many variables over F, whose image in G vanishes at the solution there, so
// the descent of polynomial systems gives a common zero over F.
var MatrixEquationsDescend = matrixEquationsDescendThm{family.Add(registry.ProofEntry{
	Name: "MatrixEquationsDescend",
	Key:  "prop_4df5f3d4fa4ce655",
	Build: family.Sections(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀G:field_ops(C). " +
			"∀i:(A → C). " +
			"∀n:num. " +
			"∀J:set(B). " +
			"∀Y:set(E). " +
			"∀Z:set(D). " +
			"∀c:(E → A). " +
			"∀q:(D → A). " +
			"∀v:(B → E → D → num).",
		Hypotheses: []string{
			"algebraically_closed_field_on(F)",
			"algebraically_closed_field_on(G)",
			"ring_homomorphism(field_ring(F), field_ring(G), i)",
			"finite(J)",
			"finite(Y)",
			"finite(Z)",
			"∀y:E. y ∈ Y ⇒ c(y) ∈ field_ring(F).carrier",
			"∀z:D. z ∈ Z ⇒ q(z) ∈ field_ring(F).carrier",
			"∀s:B. ∀y:E. ∀z:D. s ∈ J ∧ y ∈ Y ∧ z ∈ Z ⇒ v(s, y, z) < n",
			"∃x:(num → C). " +
				"    ring_tuple(field_ring(G), n, x) ∧ " +
				"    (∀y:E. " +
				"        y ∈ Y ⇒ " +
				"        field_ring(G).sub(i(c(y)), " +
				"            module_sum(field_ring(G).add, " +
				"                field_ring(G).zero, " +
				"                Z, " +
				"                λz:D. " +
				"                    field_ring(G).mul(module_sum(field_ring(G).mul, " +
				"                            field_ring(G).one, " +
				"                            J, " +
				"                            λs:B. x(v(s, y, z))), " +
				"                        i(q(z))))) = " +
				"        field_ring(G).zero)",
		},
		Conclusion: "∃x:(num → A). " +
			"    ring_tuple(field_ring(F), n, x) ∧ " +
			"    (∀y:E. " +
			"        y ∈ Y ⇒ " +
			"        field_ring(F).sub(c(y), " +
			"            module_sum(field_ring(F).add, " +
			"                field_ring(F).zero, " +
			"                Z, " +
			"                λz:D. " +
			"                    field_ring(F).mul(module_sum(field_ring(F).mul, " +
			"                            field_ring(F).one, " +
			"                            J, " +
			"                            λs:B. x(v(s, y, z))), " +
			"                        q(z)))) = " +
			"        field_ring(F).zero)",
		Abbrev: Abbrev{
			{Name: "Variables", Text: "λn:num. {k:num | k < n}"},
			{Name: "PolynomialRing", Text: "λR:ring_ops(A). λn:num. " +
				"    polynomial_algebra_ring(R, «Variables»(n))"},
			{Name: "VariableProduct", Text: "λR:ring_ops(A). λn:num. λJ:set(B). λv:(B → num). " +
				"    module_sum(«PolynomialRing»(R, n).mul, " +
				"        «PolynomialRing»(R, n).one, " +
				"        J, " +
				"        λs:B. polynomial_algebra_var(R, v(s)))"},
			{Name: "PolynomialSum", Text: "λR:ring_ops(A). " +
				"λn:num. " +
				"λJ:set(B). " +
				"λZ:set(D). " +
				"λq:(D → A). " +
				"λv:(B → D → num). " +
				"    module_sum(«PolynomialRing»(R, n).add, " +
				"        «PolynomialRing»(R, n).zero, " +
				"        Z, " +
				"        λz:D. " +
				"            «PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), " +
				"                polynomial_algebra_const(R, q(z))))"},
			{Name: "PolynomialRow", Text: "λR:ring_ops(A). " +
				"λn:num. " +
				"λJ:set(B). " +
				"λZ:set(D). " +
				"λc:A. " +
				"λq:(D → A). " +
				"λv:(B → D → num). " +
				"    «PolynomialRing»(R, n).sub(polynomial_algebra_const(R, c), " +
				"        «PolynomialSum»(R, n, J, Z, q, v))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		rowTerms := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀n:num. ∀J:set(B). ∀Z:set(D). ∀c:A. ∀q:(D → A). ∀v:(B → D → num).",
			Hypotheses: []string{
				"finite(J)",
				"finite(Z)",
				"c ∈ R.carrier",
				"∀z:D. z ∈ Z ⇒ q(z) ∈ R.carrier",
				"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, z) < n",
			},
			Conclusion: "polynomial_algebra_const(R, c) ∈ «PolynomialRing»(R, n).carrier ∧ " +
				"(∀s:B. ∀z:D. " +
				"    s ∈ J ∧ z ∈ Z ⇒ polynomial_algebra_var(R, v(s, z)) ∈ «PolynomialRing»(R, n).carrier) ∧ " +
				"(∀z:D. z ∈ Z ⇒ «VariableProduct»(R, n, J, λs:B. v(s, z)) ∈ «PolynomialRing»(R, n).carrier) ∧ " +
				"(∀z:D. " +
				"    z ∈ Z ⇒ " +
				"    «PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), " +
				"        polynomial_algebra_const(R, q(z))) ∈ " +
				"    «PolynomialRing»(R, n).carrier) ∧ " +
				"«PolynomialSum»(R, n, J, Z, q, v) ∈ «PolynomialRing»(R, n).carrier ∧ " +
				"«PolynomialRow»(R, n, J, Z, c, q, v) ∈ polynomial_algebra(R, «Variables»(n))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			n *Expr[Nat],
			J *Expr[Set[B]],
			Z *Expr[Set[D]],
			c *Expr[A],
			q *Arrow[D, A],
			v *Arrow2[B, D, Nat],
			finiteJ, finiteZ, cIn, qIn, bounded Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			variables := a.TermAs[Set[Nat]]("«Variables»(n)")
			polynomials := a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("«PolynomialRing»(R, n)")
			polynomialRing := a.Have(
				"the polynomials in n variables over R form a commutative ring",
				"comm_ring_on(«PolynomialRing»(R, n))",
				By(
					R,
					At(
						polynomial_algebra.PolynomialAlgebraCommRingOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables)))
			carrier := a.Have(
				"its carrier is the polynomial algebra",
				"«PolynomialRing»(R, n).carrier = polynomial_algebra(R, «Variables»(n))",
				By(
					At(
						polynomial_algebra.PolynomialAlgebraRingDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables),
					module_record.RingCarrierDef))
			constant := a.Have(
				"the constant c is a polynomial",
				"polynomial_algebra_const(R, c) ∈ «PolynomialRing»(R, n).carrier",
				By(
					R,
					cIn,
					carrier,
					At(
						polynomial_algebra.PolynomialAlgebraConstIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables,
						c)))
			indices := a.Have(
				"the variable indices are below n",
				"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, z) ∈ «Variables»(n)",
				BySets(Normalized, bounded))
			variablesIn := a.Have(
				"the variables are polynomials",
				"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ polynomial_algebra_var(R, v(s, z)) ∈ «PolynomialRing»(R, n).carrier",
				By(
					R,
					carrier,
					indices,
					At(
						polynomial_algebra.PolynomialAlgebraVarIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables)))
			monomials := a.Have(
				"each monomial over J is a polynomial",
				"∀z:D. z ∈ Z ⇒ «VariableProduct»(R, n, J, λs:B. v(s, z)) ∈ «PolynomialRing»(R, n).carrier",
				Derive(func(b *Argument) {
					b.FixAs[D]("z")
					inZ := b.Assume()
					b.Show(
						"a finite product of polynomials is a polynomial",
						By(
							finiteJ,
							inZ,
							variablesIn,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(polynomialRing)),
								J,
								b.TermAs[Fun2[B, Fun[Nat, Nat], A]]("λs:B. polynomial_algebra_var(R, v(s, z))"))))
				}))
			constants := a.Have(
				"each q(z) is a constant polynomial",
				"∀z:D. z ∈ Z ⇒ polynomial_algebra_const(R, q(z)) ∈ «PolynomialRing»(R, n).carrier",
				By(
					R,
					qIn,
					carrier,
					At(
						polynomial_algebra.PolynomialAlgebraConstIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables)))
			terms := a.Have(
				"each term of the sum is a polynomial",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"z ∈ Z",
					},
					Conclusion: "«PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), " +
						"    polynomial_algebra_const(R, q(z))) ∈ " +
						"«PolynomialRing»(R, n).carrier",
				},
				By(
					polynomialRing,
					monomials,
					constants,
					At(comm_ring.MulIn.Inst[Fun[Fun[Nat, Nat], A]](), polynomials)))
			sum := a.Have(
				"so is their finite sum",
				"«PolynomialSum»(R, n, J, Z, q, v) ∈ «PolynomialRing»(R, n).carrier",
				By(
					finiteZ,
					terms,
					At(
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(polynomialRing)),
						Z,
						a.TermAs[Fun2[D, Fun[Nat, Nat], A]](
							"λz:D. "+
								"    «PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), "+
								"        polynomial_algebra_const(R, q(z)))"))))
			row := a.Have(
				"and so is the row c minus the sum",
				"«PolynomialRow»(R, n, J, Z, c, q, v) ∈ polynomial_algebra(R, «Variables»(n))",
				By(
					polynomialRing,
					carrier,
					constant,
					sum,
					At(comm_ring.SubIn.Inst[Fun[Fun[Nat, Nat], A]](), polynomials)))
			a.Show(
				"collect the memberships",
				By(constant, variablesIn, monomials, terms, sum, row))
		})
		evaluateRow := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀S:ring_ops(C). " +
				"∀i:(A → C). " +
				"∀n:num. " +
				"∀J:set(B). " +
				"∀Z:set(D). " +
				"∀c:A. " +
				"∀q:(D → A). " +
				"∀v:(B → D → num). " +
				"∀x:(num → C).",
			Hypotheses: []string{
				"finite(J)",
				"finite(Z)",
				"c ∈ R.carrier",
				"∀z:D. z ∈ Z ⇒ q(z) ∈ R.carrier",
				"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, z) < n",
				"ring_homomorphism(R, S, i)",
				"∀k:num. k < n ⇒ x(k) ∈ S.carrier",
			},
			Conclusion: "polynomial_algebra_eval(R, S, i, x, «PolynomialRow»(R, n, J, Z, c, q, v)) = " +
				"i(c) - " +
				"module_sum(S.add, S.zero, Z, λz:D. module_sum(S.mul, S.one, J, λs:B. x(v(s, z))) * i(q(z)))",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			S *Expr[RingOps[C]],
			i *Arrow[A, C],
			n *Expr[Nat],
			J *Expr[Set[B]],
			Z *Expr[Set[D]],
			c *Expr[A],
			q *Arrow[D, A],
			v *Arrow2[B, D, Nat],
			x *Arrow[Nat, C],
			finiteJ, finiteZ, cIn, qIn, bounded, hom, xIn Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			variables := a.TermAs[Set[Nat]]("«Variables»(n)")
			polynomials := a.TermAs[RingOps[Fun[Fun[Nat, Nat], A]]]("«PolynomialRing»(R, n)")
			eval, evalDef := a.LetAs[Fun[Fun[Fun[Nat, Nat], A], C]](
				"eval", "polynomial_algebra_eval(R, S, i, x)")
			rows := a.Conjuncts(
				GroupPremises(
					R,
					finiteJ,
					finiteZ,
					cIn,
					qIn,
					bounded,
					At(
						ctx.AtTypeVars(rowTerms, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
						ring,
						n,
						J,
						Z,
						c,
						q,
						v)),
				"c is a polynomial",
				"the variables are polynomials",
				"the monomials are polynomials",
				"the terms are polynomials",
				"the sum is a polynomial",
				"the row is a polynomial")
			polynomialRing := a.Have(
				"the polynomials in n variables over R form a commutative ring",
				"comm_ring_on(«PolynomialRing»(R, n))",
				By(
					R,
					At(
						polynomial_algebra.PolynomialAlgebraCommRingOn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables)))
			xOnVariables := a.Have(
				"x takes values in S on the variables",
				"∀k:num. k ∈ «Variables»(n) ⇒ x(k) ∈ S.carrier",
				BySets(Normalized, xIn))
			evalHom := a.Have(
				"evaluation at x is a ring homomorphism from the polynomials to S",
				"ring_homomorphism(«PolynomialRing»(R, n), S, eval)",
				By(
					hom,
					evalDef,
					xOnVariables,
					At(
						polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
						ring,
						S,
						i,
						x,
						variables)))
			atVariables := a.Have(
				"evaluation sends each variable to its value",
				"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ eval(polynomial_algebra_var(R, v(s, z))) = x(v(s, z))",
				By(
					Normalized,
					hom,
					evalDef,
					bounded,
					xIn,
					At(
						polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
						ring,
						S,
						i,
						x)))
			atConstants := a.Have(
				"and each constant q(z) to i(q(z))",
				"∀z:D. z ∈ Z ⇒ eval(polynomial_algebra_const(R, q(z))) = i(q(z))",
				By(
					Normalized,
					hom,
					evalDef,
					qIn,
					At(
						polynomial_algebra_evaluation.PolynomialAlgebraEvalConst.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
						ring,
						S,
						i,
						x)))
			atC := a.Have(
				"and the constant c to i(c)",
				"eval(polynomial_algebra_const(R, c)) = i(c)",
				By(
					Normalized,
					hom,
					evalDef,
					cIn,
					At(
						polynomial_algebra_evaluation.PolynomialAlgebraEvalConst.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[C](), TypeBinder.BindD[Nat]()),
						ring,
						S,
						i,
						x,
						c)))
			one := a.Have(
				"evaluation keeps one",
				"eval(«PolynomialRing»(R, n).one) = S.one",
				By(evalHom, ring_homomorphism.MapOne.Read(evalHom)))
			products := a.Have(
				"evaluation keeps products",
				Statement{
					Binders: "∀a b:((num → num) → A).",
					Hypotheses: []string{
						"a ∈ «PolynomialRing»(R, n).carrier",
						"b ∈ «PolynomialRing»(R, n).carrier",
					},
					Conclusion: "eval(«PolynomialRing»(R, n).mul(a, b)) = eval(a) * eval(b)",
				},
				By(evalHom, ring_homomorphism.MapMul.Read(evalHom)))
			monomials := a.Have(
				"evaluation sends each monomial to the product of the values of its variables",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"z ∈ Z",
					},
					Conclusion: "eval(«VariableProduct»(R, n, J, λs:B. v(s, z))) = " +
						"module_sum(S.mul, S.one, J, λs:B. x(v(s, z)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[D]("z")
					inZ := b.Assume()
					product := b.Have(
						"evaluation is multiplicative over the finite product",
						"eval(«VariableProduct»(R, n, J, λs:B. v(s, z))) = "+
							"module_sum(S.mul, S.one, J, λs:B. eval(polynomial_algebra_var(R, v(s, z))))",
						By(
							finiteJ,
							inZ,
							rows[1],
							one,
							products,
							At(
								finite_sum.ModuleSumMonoidHomomorphism.Read(comm_ring.MulMonoidOn.Read(polynomialRing)),
								b.TermAs[Op[C]]("S.mul"),
								b.TermAs[C]("S.one"),
								eval,
								J,
								b.TermAs[Fun2[B, Fun[Nat, Nat], A]]("λs:B. polynomial_algebra_var(R, v(s, z))"))))
					b.Show(
						"which is the product of the values",
						By(
							product,
							atVariables,
							inZ,
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[C]]("S.mul"),
								b.TermAs[C]("S.one"),
								J,
								b.TermAs[Fun[B, C]]("λs:B. eval(polynomial_algebra_var(R, v(s, z)))"),
								b.TermAs[Fun[B, C]]("λs:B. x(v(s, z))"))))
				}))
			carrier := a.Have(
				"the carrier of the polynomial ring is the polynomial algebra",
				"«PolynomialRing»(R, n).carrier = polynomial_algebra(R, «Variables»(n))",
				By(
					At(
						polynomial_algebra.PolynomialAlgebraRingDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables),
					module_record.RingCarrierDef))
			constants := a.Have(
				"each q(z) is a constant polynomial",
				"∀z:D. z ∈ Z ⇒ polynomial_algebra_const(R, q(z)) ∈ «PolynomialRing»(R, n).carrier",
				By(
					R,
					qIn,
					carrier,
					At(
						polynomial_algebra.PolynomialAlgebraConstIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[Nat]()),
						ring,
						variables)))
			termValues := a.Have(
				"evaluation sends each term to the monomial value times i(q(z))",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"z ∈ Z",
					},
					Conclusion: "eval(«PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), " +
						"        polynomial_algebra_const(R, q(z)))) = " +
						"S.mul(module_sum(S.mul, S.one, J, λs:B. x(v(s, z))), i(q(z)))",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[D]("z")
					inZ := b.Assume()
					b.Show(
						"evaluation is multiplicative",
						By(
							inZ,
							evalHom,
							rows[2].At(z),
							constants.At(z),
							monomials.At(z),
							atConstants.At(z),
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Fun[Fun[Nat, Nat], A]](), TypeBinder.BindB[C]()),
								polynomials,
								S,
								eval,
								b.TermAs[Fun[Fun[Nat, Nat], A]]("«VariableProduct»(R, n, J, λs:B. v(s, z))"),
								b.TermAs[Fun[Fun[Nat, Nat], A]]("polynomial_algebra_const(R, q(z))"))))
				}))
			sumValue := a.Have(
				"evaluation sends the sum to the sum of the term values",
				"eval(«PolynomialSum»(R, n, J, Z, q, v)) = "+
					"module_sum(S.add, "+
					"    S.zero, "+
					"    Z, "+
					"    λz:D. "+
					"        eval(«PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), "+
					"                polynomial_algebra_const(R, q(z)))))",
				By(
					finiteZ,
					evalHom,
					rows[3],
					At(
						ring_homomorphism.MapSum.Inst(
							TypeBinder.BindA[Fun[Fun[Nat, Nat], A]](), TypeBinder.BindB[C](), TypeBinder.BindD[D]()),
						polynomials,
						S,
						eval,
						Z,
						a.TermAs[Fun2[D, Fun[Nat, Nat], A]](
							"λz:D. "+
								"    «PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), "+
								"        polynomial_algebra_const(R, q(z)))"))))
			sumTerms := a.Have(
				"which is the sum of monomial values times i(q(z))",
				"module_sum(S.add, "+
					"    S.zero, "+
					"    Z, "+
					"    λz:D. "+
					"        eval(«PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), "+
					"                polynomial_algebra_const(R, q(z))))) = "+
					"module_sum(S.add, S.zero, Z, λz:D. S.mul(module_sum(S.mul, S.one, J, λs:B. x(v(s, z))), i(q(z))))",
				By(
					termValues,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[C]]("S.add"),
						a.TermAs[C]("S.zero"),
						Z,
						a.TermAs[Fun[D, C]](
							"λz:D. "+
								"    eval(«PolynomialRing»(R, n).mul(«VariableProduct»(R, n, J, λs:B. v(s, z)), "+
								"            polynomial_algebra_const(R, q(z))))"),
						a.TermAs[Fun[D, C]]("λz:D. module_sum(S.mul, S.one, J, λs:B. x(v(s, z))) * i(q(z))"))))
			a.Show(
				"evaluation keeps the difference of c and the sum",
				By(
					evalHom,
					rows[0],
					rows[4],
					sumValue,
					atC,
					sumTerms,
					At(
						ring_homomorphism.MapSub.Inst(TypeBinder.BindA[Fun[Fun[Nat, Nat], A]](), TypeBinder.BindB[C]()),
						polynomials,
						S,
						eval,
						a.TermAs[Fun[Fun[Nat, Nat], A]]("polynomial_algebra_const(R, c)"),
						a.TermAs[Fun[Fun[Nat, Nat], A]]("«PolynomialSum»(R, n, J, Z, q, v)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F *Expr[FieldOps[A]],
			G *Expr[FieldOps[C]],
			i *Arrow[A, C],
			n *Expr[Nat],
			J *Expr[Set[B]],
			Y *Expr[Set[E]],
			Z *Expr[Set[D]],
			c *Arrow[E, A],
			q *Arrow[D, A],
			v *Expr[Fun3[B, E, D, Nat]],
			closedF, closedG, hom, finiteJ, finiteY, finiteZ, cIn, qIn, bounded, ambient Fact,
		) {
			baseRing := a.TermAs[RingOps[A]]("field_ring(F)")
			ambientRing := a.TermAs[RingOps[C]]("field_ring(G)")
			variables := a.TermAs[Set[Nat]]("«Variables»(n)")
			count := a.TermAs[Nat]("card(Y)")
			none := a.TermAs[Nat]("0")
			isField := a.Have(
				"an algebraically closed field is a field",
				"field_on(F)",
				By(closedF, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(F)))
			baseComm := a.Have(
				"its ring is commutative",
				"comm_ring_on(field_ring(F))",
				By(isField, At(field.RingOn.Inst[A](), F)))
			_, enumeration := a.ObtainAs[Fun[Nat, E]](
				"enumerate the finite set Y by the numbers below card(Y)",
				"∃e:(num → E). "+
					"    (∀k:num. k < card(Y) ⇒ e(k) ∈ Y) ∧ "+
					"    (∀x:E. x ∈ Y ⇒ ∃k:num. k < card(Y) ∧ e(k) = x) ∧ "+
					"    injective_on(«Variables»(card(Y)), e)",
				By(finiteY, num_segment.FiniteEnumeration.At(Y)),
				Named("e"))
			enumerates := a.Conjuncts(
				enumeration,
				"e lands in Y",
				"e reaches every element of Y",
				"e is injective")
			lands, reaches := enumerates[0], enumerates[1]
			P, PDef := a.LetAs[Fun2[Nat, Fun[Nat, Nat], A]](
				"P", "λj:num. «PolynomialRow»(field_ring(F), n, J, Z, c(e(j)), q, λs:B. λz:D. v(s, e(j), z))")
			polynomialsP := a.Have(
				"each P(j) is a polynomial in n variables over F",
				"∀j:num. j < card(Y) ⇒ P(j) ∈ polynomial_algebra(field_ring(F), «Variables»(n))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					inY := b.Have(
						"e(j) is in Y",
						"e(j) ∈ Y",
						By(below, lands.At(j)))
					cInF := b.Have(
						"c(e(j)) is in F",
						"c(e(j)) ∈ field_ring(F).carrier",
						By(inY, cIn.At(b.TermAs[E]("e(j)"))))
					boundedJ := b.Have(
						"its variable indices are below n",
						"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, e(j), z) < n",
						By(inY, bounded))
					b.Show(
						"so the row for e(j) is a polynomial",
						PDef.Rw(),
						By(
							baseComm,
							finiteJ,
							finiteZ,
							cInF,
							qIn,
							boundedJ,
							At(
								ctx.AtTypeVars(rowTerms, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
								baseRing,
								n,
								J,
								Z,
								b.TermAs[A]("c(e(j))"),
								q,
								b.TermAs[Fun2[B, D, Nat]]("λs:B. λz:D. v(s, e(j), z)"))))
				}))
			ambientSolution, ambientFacts := a.UnpackAs[Fun[Nat, C]](ambient, "ambientSolution")
			solution := a.Conjuncts(
				ambientFacts,
				"the ambient solution is an n-tuple over G",
				"it solves every equation over G")
			tuple, solves := solution[0], solution[1]
			ambientIn := a.Have(
				"the entries of the ambient solution lie in G",
				"∀k:num. k < n ⇒ ambientSolution(k) ∈ field_ring(G).carrier",
				By(tuple, At(polynomial_encoding.RingTupleDef.Inst[C](), ambientRing, n, ambientSolution)))
			ambientOnVariables := a.Have(
				"so they do on the variables",
				"∀k:num. k ∈ «Variables»(n) ⇒ ambientSolution(k) ∈ field_ring(G).carrier",
				BySets(Normalized, ambientIn))
			vanishes := a.Have(
				"each polynomial P(j), mapped into G, vanishes at the ambient solution",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < card(Y)",
					},
					Conclusion: "polynomial_value(field_ring(G), λm:(num → num). i(P(j, m)), ambientSolution) = " +
						"field_ring(G).zero",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					polynomial := b.Have(
						"P(j) is a polynomial",
						"P(j) ∈ polynomial_algebra(field_ring(F), «Variables»(n))",
						By(below, polynomialsP.At(j)))
					inY := b.Have(
						"e(j) is in Y",
						"e(j) ∈ Y",
						By(below, lands.At(j)))
					cInF := b.Have(
						"c(e(j)) is in F",
						"c(e(j)) ∈ field_ring(F).carrier",
						By(inY, cIn.At(b.TermAs[E]("e(j)"))))
					boundedJ := b.Have(
						"its variable indices are below n",
						"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, e(j), z) < n",
						By(inY, bounded))
					value := b.Have(
						"the value of the mapped P(j) is the evaluation of P(j) through i",
						"polynomial_value(field_ring(G), λm:(num → num). i(P(j, m)), ambientSolution) = "+
							"polynomial_algebra_eval(field_ring(F), field_ring(G), i, ambientSolution, P(j))",
						By(
							hom,
							polynomial,
							ambientOnVariables,
							polynomial_encoding.PolynomialValueDef.At(
								ambientRing,
								b.TermAs[Fun[Fun[Nat, Nat], C]]("λm:(num → num). i(P(j, m))"),
								ambientSolution),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
								baseRing,
								ambientRing,
								i,
								variables,
								ambientSolution,
								b.TermAs[Fun[Fun[Nat, Nat], A]]("P(j)"))))
					evaluated := b.Have(
						"which is the equation for e(j) read in G",
						"polynomial_algebra_eval(field_ring(F), field_ring(G), i, ambientSolution, P(j)) = "+
							"field_ring(G).sub(i(c(e(j))), "+
							"    module_sum(field_ring(G).add, "+
							"        field_ring(G).zero, "+
							"        Z, "+
							"        λz:D. "+
							"            field_ring(G).mul(module_sum(field_ring(G).mul, "+
							"                    field_ring(G).one, "+
							"                    J, "+
							"                    λs:B. ambientSolution(v(s, e(j), z))), "+
							"                i(q(z)))))",
						By(
							PDef,
							baseComm,
							hom,
							finiteJ,
							finiteZ,
							qIn,
							cInF,
							boundedJ,
							ambientIn,
							At(
								ctx.AtTypeVars(
									evaluateRow,
									TypeBinder.BindA[A](),
									TypeBinder.BindB[B](),
									TypeBinder.BindC[C](),
									TypeBinder.BindD[D]()),
								baseRing,
								ambientRing,
								i,
								n,
								J,
								Z,
								b.TermAs[A]("c(e(j))"),
								q,
								b.TermAs[Fun2[B, D, Nat]]("λs:B. λz:D. v(s, e(j), z)"),
								ambientSolution)))
					b.Show(
						"which vanishes, since the ambient solution solves it",
						By(value, evaluated, inY, solves.At(b.TermAs[E]("e(j)"))))
				}))
			system := a.Have(
				"the mapped polynomials have a common zero in G",
				"∃x:(num → C). "+
					"    polynomial_system_solution(field_ring(G), "+
					"        n, "+
					"        card(Y), "+
					"        0, "+
					"        λj:num. λm:(num → num). i(P(j, m)), "+
					"        λj:num. λm:(num → num). i(P(j, m)), "+
					"        x)",
				Witness(ambientSolution),
				Simp(Fwd(PolynomialSystemDef)),
				SplitConjAll(
					Case(
						"it is an n-tuple over G",
						By(tuple)),
					Case(
						"it is a zero of every mapped polynomial",
						By(vanishes)),
					Case(
						"there are no inequations",
						ByArith(Normalized))))
			x, descended := a.ObtainAs[Fun[Nat, A]](
				"by the descent of polynomial systems, the polynomials P(j) have a common zero x in F",
				"∃x:(num → A). polynomial_system_solution(field_ring(F), n, card(Y), 0, P, P, x)",
				Derive(func(b *Argument) {
					noInequations := b.Have(
						"there are no inequations",
						"∀j:num. j < 0 ⇒ P(j) ∈ polynomial_algebra(field_ring(F), «Variables»(n))",
						ByArith(Normalized))
					b.Show(
						"descend the common zero from G to F",
						By(
							closedF,
							closedG,
							hom,
							polynomialsP,
							noInequations,
							system,
							SolutionDescent.At(F, G, i, n, count, none, P, P)))
				}),
				Named("x"))
			systemAtX := PolynomialSystemDef.At(baseRing, n, count, none, P, P, x)
			a.Show(
				"x solves the equations over F",
				Witness(x),
				SplitConj(
					Case(
						"x is an n-tuple over F",
						By(descended, systemAtX)),
					Case(
						"x solves the equation of each y in Y",
						Derive(func(b *Argument) {
							y := b.FixAs[E]("y")
							inY := b.Assume()
							cInF := b.Have(
								"c(y) is in F",
								"c(y) ∈ field_ring(F).carrier",
								By(inY, cIn.At(y)))
							boundedY := b.Have(
								"its variable indices are below n",
								"∀s:B. ∀z:D. s ∈ J ∧ z ∈ Z ⇒ v(s, y, z) < n",
								By(inY, bounded))
							_, indexed := b.ObtainAs[Nat](
								"y is e(j) for some j below card(Y)",
								"∃j:num. j < card(Y) ∧ e(j) = y",
								By(inY, reaches.At(y)),
								Named("j"))
							index := b.Conjuncts(
								indexed,
								"j is below card(Y)",
								"e(j) is y")
							zeroOfP := b.Have(
								"x is a zero of P(j)",
								"polynomial_value(field_ring(F), P(j), x) = field_ring(F).zero",
								By(descended, index[0], systemAtX))
							xIn := b.Have(
								"the entries of x lie in F",
								"∀k:num. k < n ⇒ x(k) ∈ field_ring(F).carrier",
								By(descended, systemAtX, At(polynomial_encoding.RingTupleDef.Inst[A](), baseRing, n, x)))
							identity := b.Have(
								"the identity is a ring homomorphism of F",
								"ring_homomorphism(field_ring(F), field_ring(F), λa:A. a)",
								By(baseComm, ring_homomorphism.RingHomIdentity.At(baseRing)))
							rowOfY := b.Have(
								"P(j) is the row of y",
								"P(j) = «PolynomialRow»(field_ring(F), n, J, Z, c(y), q, λs:B. v(s, y))",
								By(Normalized, PDef, index[1]))
							zeroOfRow := b.Have(
								"so x is a zero of that row",
								"polynomial_value(field_ring(F), "+
									"    «PolynomialRow»(field_ring(F), n, J, Z, c(y), q, λs:B. v(s, y)), "+
									"    x) = "+
									"field_ring(F).zero",
								By(rowOfY, zeroOfP))
							rowValue := b.Have(
								"and the value of the row at x is the equation of y over F",
								"polynomial_value(field_ring(F), "+
									"    «PolynomialRow»(field_ring(F), n, J, Z, c(y), q, λs:B. v(s, y)), "+
									"    x) = "+
									"field_ring(F).sub(c(y), "+
									"    module_sum(field_ring(F).add, "+
									"        field_ring(F).zero, "+
									"        Z, "+
									"        λz:D. "+
									"            field_ring(F).mul( "+
									"                module_sum(field_ring(F).mul, field_ring(F).one, J, λs:B. x(v(s, y, z))), q(z))))",
								By(
									baseComm,
									identity,
									finiteJ,
									finiteZ,
									qIn,
									cInF,
									boundedY,
									xIn,
									polynomial_encoding.PolynomialValueDef.At(
										baseRing,
										b.TermAs[Fun[Fun[Nat, Nat], A]]("«PolynomialRow»(field_ring(F), n, J, Z, c(y), q, λs:B. v(s, y))"),
										x),
									At(
										ctx.AtTypeVars(
											evaluateRow,
											TypeBinder.BindA[A](),
											TypeBinder.BindB[B](),
											TypeBinder.BindC[A](),
											TypeBinder.BindD[D]()),
										baseRing,
										baseRing,
										b.TermAs[Fun[A, A]]("λa:A. a"),
										n,
										J,
										Z,
										b.TermAs[A]("c(y)"),
										q,
										b.TermAs[Fun2[B, D, Nat]]("λs:B. λz:D. v(s, y, z)"),
										x)))
							b.Show(
								"which therefore vanishes",
								By(zeroOfRow, rowValue))
						}))))
		})
	}),
})}

// NonzeroSolutionDescent — forms P(j) over an algebraically closed field M,
// carried by a ring homomorphism σ into a field K, with a common zero y in K
// that is 1 at a variable i ≤ n and zero past n, have a common zero x in M
// with a nonzero coordinate. K maps into an algebraically closed field L
// (algebraic_closure.ClosedFieldEmbedding), where the image of y solves the
// system P(j) = 0, Xᵢ ≠ 0 carried along σ, and SolutionDescent brings a
// solution of the system down to M.
var NonzeroSolutionDescent = nonzeroSolutionDescentThm{family.Add(registry.ProofEntry{
	Name: "NonzeroSolutionDescent",
	Key:  "prop_aedf226c8e8422e5",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:field_ops(B). " +
			"∀σ:(A → B). " +
			"∀n r i:num. " +
			"∀P:(num → (num → num) → A). " +
			"∀y:(num → B).",
		Hypotheses: []string{
			"algebraically_closed_field_on(M)",
			"field_on(K)",
			"ring_homomorphism(field_ring(M), field_ring(K), σ)",
			"i ≤ n",
			"∀v:num. y(v) ∈ K.carrier",
			"y(i) = K.one",
			"∀v:num. n < v ⇒ y(v) = K.zero",
			"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(M), {v:num | v ≤ n})",
			"∀j:num. j < r ⇒ polynomial_algebra_eval(field_ring(M), field_ring(K), σ, y, P(j)) = K.zero",
		},
		Conclusion: "∃x:(num → A). " +
			"    (∀v:num. v ≤ n ⇒ x(v) ∈ M.carrier) ∧ " +
			"    (∃v:num. v ≤ n ∧ x(v) ≠ M.zero) ∧ " +
			"    (∀j:num. j < r ⇒ polynomial_value(field_ring(M), P(j), x) = M.zero)",
		Abbrev: Abbrev{
			{Name: "embed", Text: "λb:B. {(0, λk:num. b)}"},
			{Name: "carried", Text: "λa:A. «embed»(σ(a))"},
			{Name: "image", Text: "λv:num. «embed»(y(v))"},
			{Name: "inequation", Text: "λj:num. polynomial_algebra_var(field_ring(M), i)"},
		},
	},
		func(
			a *Argument,
			M *Expr[FieldOps[A]],
			K *Expr[FieldOps[B]],
			σ *Arrow[A, B],
			n, r, i *Expr[Nat],
			P *Arrow2[Nat, Fun[Nat, Nat], A],
			y *Arrow[Nat, B],
			closedM algebraic_closure.AlgebraicallyClosedFieldFact[on.M],
			fieldK field.FieldFact[on.K],
			hom, iBelow, inK, normalized, padded, polynomials, zeros Fact,
		) {
			type point = algebraic_closure.ClosurePoint[B]
			type polynomial = Fun[Fun[Nat, Nat], A]
			L, closure := a.UnpackAs[FieldOps[point]](algebraic_closure.ClosedFieldEmbedding.Read(fieldK), "L")
			parts := a.Conjuncts(
				closure,
				"L is an algebraically closed field",
				"and K maps into it")
			closedL, embedding := parts[0], parts[1]
			MRing := a.TermAs[RingOps[A]]("field_ring(M)")
			KRing := a.TermAs[RingOps[B]]("field_ring(K)")
			LRing := a.TermAs[RingOps[point]]("field_ring(L)")
			embed := a.TermAs[Fun[B, point]]("«embed»")
			carriedMap := a.TermAs[Fun[A, point]]("«carried»")
			image := a.TermAs[Fun[Nat, point]]("«image»")
			inequation := a.TermAs[Fun2[Nat, Fun[Nat, Nat], A]]("«inequation»")
			variables := a.TermAs[Set[Nat]]("{v:num | v ≤ n}")
			carried := a.Have(
				"σ followed by the embedding maps M into L",
				"ring_homomorphism(field_ring(M), field_ring(L), «carried»)",
				By(hom, embedding, ring_homomorphism.RingHomCompose.At(MRing, KRing, LRing, σ, embed)))
			one := a.Have(
				"the image of y is one at i",
				"«embed»(y(i)) = L.one",
				By(
					Normalized,
					normalized,
					embedding,
					ring_homomorphism.MapOne.Read(embedding),
					field.FieldRingDef.At(K),
					field.FieldRingDef.At(L)))
			zero := a.Have(
				"the embedding keeps the zero",
				"«embed»(K.zero) = L.zero",
				By(embedding, ring_homomorphism.MapZero.Read(embedding)))
			inL := a.Have(
				"and carries the coordinates of y into L",
				"∀v:num. «embed»(y(v)) ∈ field_ring(L).carrier",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					b.Show(
						"the embedding carries K into L",
						By(inK.At(v), embedding, ring_homomorphism.MapIn.Read(embedding), field.FieldRingDef.At(K)))
				}))
			nontrivial := a.Have(
				"L is a field, where one is not zero",
				"field_ring(L).one ≠ field_ring(L).zero",
				By(field.OneNotZeroOn.Read(algebraic_closure.FieldOn.Read(closedL)), field.FieldRingDef.At(L)))
			tuple := a.Have(
				"the image of y is a point of L in the variables up to n",
				"ring_tuple(field_ring(L), n + 1, «image»)",
				By(
					inL,
					padded,
					zero,
					field.FieldRingDef.At(L),
					polynomial_encoding.RingTupleDef.Inst[point]().At(LRing, a.TermAs[Nat]("n + 1"), image),
					vec_space.VecDef.Inst[point]().At(
						a.TermAs[point]("field_ring(L).zero"), a.TermAs[Nat]("n + 1"), image),
					At(nat_order.SucLessEqIffLessThan, n),
					nat_arith.Add1.At(n)))
			sameVariables := a.Have(
				"the variables below n + 1 are those up to n",
				"{v:num | v < n + 1} = {v:num | v ≤ n}",
				BySets(nat_order.LessThanSucIffLessEq, nat_arith.Add1))
			polynomialsBelow := a.Have(
				"so the P(j) are polynomials in the variables below n + 1",
				"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra(field_ring(M), {v:num | v < n + 1})",
				By(polynomials, sameVariables))
			ring := a.Have(
				"M's ring is commutative",
				"comm_ring_on(field_ring(M))",
				By(field.RingOn.Read(algebraic_closure.FieldOn.Read(closedM))))
			variableIn := a.Have(
				"the variable Xᵢ, a form of degree one, is a polynomial in the variables up to n",
				"polynomial_algebra_var(field_ring(M), i) ∈ polynomial_algebra(field_ring(M), {v:num | v ≤ n})",
				By(
					ring,
					iBelow,
					homogeneous_polynomial.FormVariable.At(MRing, n, i),
					homogeneous_polynomial.FormPolynomial.At(
						MRing, n, a.TermAs[Nat]("1"), a.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)"))))
			variableBelow := a.Have(
				"so it is one in the variables below n + 1",
				"∀j:num. j < 1 ⇒ «inequation»(j) ∈ polynomial_algebra(field_ring(M), {v:num | v < n + 1})",
				By(variableIn, sameVariables))
			coordinates := a.Have(
				"the coordinates of y up to n lie in K",
				"∀v:num. v ∈ {v:num | v ≤ n} ⇒ y(v) ∈ field_ring(K).carrier",
				By(inK, field.FieldRingDef.At(K)))
			zerosL := a.Have(
				"carried to L, the forms vanish at the image of y",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < r",
					},
					Conclusion: "polynomial_value(field_ring(L), λm:(num → num). «carried»(P(j, m)), «image») = " +
						"field_ring(L).zero",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					form := b.TermAs[polynomial]("P(j)")
					b.Show(
						"evaluating along σ and then embedding is evaluating along the carried map at the image of y",
						By(
							zeros.At(j),
							polynomials.At(j),
							below,
							coordinates,
							inL,
							zero,
							embedding,
							hom,
							carried,
							field.FieldRingDef.At(L),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalNatural.At(
								MRing, KRing, LRing, σ, embed, carriedMap, variables, y, form),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
								MRing, LRing, carriedMap, variables, image, form),
							polynomial_encoding.PolynomialValueDef.At(
								LRing, b.TermAs[Fun[Fun[Nat, Nat], point]]("λm:(num → num). «carried»(P(j, m))"), image)))
				}))
			nonzeroL := a.Have(
				"and the variable Xᵢ, carried to L, is one there",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < 1",
					},
					Conclusion: "polynomial_value(field_ring(L), " +
						"    λm:(num → num). «carried»(«inequation»(j, m)), " +
						"    «image») ≠ " +
						"field_ring(L).zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Assume()
					form := b.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)")
					b.Show(
						"its value is the coordinate of the image of y at i, which is one",
						By(
							nontrivial,
							inL,
							inL.At(i),
							variableIn,
							one,
							carried,
							field.FieldRingDef.At(L),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(MRing, LRing, carriedMap, image, i),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalMapCoefficients.At(
								MRing, LRing, carriedMap, variables, image, form),
							polynomial_encoding.PolynomialValueDef.At(
								LRing,
								b.TermAs[Fun[Fun[Nat, Nat], point]](
									"λm:(num → num). «carried»(polynomial_algebra_var(field_ring(M), i, m))"),
								image)))
				}))
			solvedInL := a.Have(
				"so the carried system P(j) = 0, Xᵢ ≠ 0 has a solution in L",
				"∃u:(num → set(prod(num, num → B))). "+
					"    polynomial_system_solution(field_ring(L), "+
					"        n + 1, "+
					"        r, "+
					"        1, "+
					"        λj:num. λm:(num → num). «carried»(P(j, m)), "+
					"        λj:num. λm:(num → num). «carried»(«inequation»(j, m)), "+
					"        u)",
				Derive(func(b *Argument) {
					b.Take(image)
					b.Show(
						"the image of y",
						By(
							zerosL,
							nonzeroL,
							tuple,
							PolynomialSystemDef.At(
								LRing,
								b.TermAs[Nat]("n + 1"),
								r,
								b.TermAs[Nat]("1"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], point]]("λj:num. λm:(num → num). «carried»(P(j, m))"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], point]]("λj:num. λm:(num → num). «carried»(«inequation»(j, m))"),
								image)))
				}))
			x, solvedInM := a.ObtainAs[Fun[Nat, A]](
				"the system descends to M along the carried map",
				"∃x:(num → A). polynomial_system_solution(field_ring(M), n + 1, r, 1, P, «inequation», x)",
				By(
					closedM,
					closedL,
					carried,
					polynomialsBelow,
					variableBelow,
					solvedInL,
					SolutionDescent.At(M, L, carriedMap, a.TermAs[Nat]("n + 1"), r, a.TermAs[Nat]("1"), P, inequation)))
			system := PolynomialSystemDef.At(
				MRing, a.TermAs[Nat]("n + 1"), r, a.TermAs[Nat]("1"), P, inequation, x)
			a.Take(x)
			inM := a.Have(
				"the coordinates of x up to n lie in M",
				"∀v:num. v ≤ n ⇒ x(v) ∈ M.carrier",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					upTo := b.Assume()
					b.Show(
						"x is a point of M in the variables below n + 1",
						By(
							upTo,
							solvedInM,
							field.FieldRingDef.At(M),
							system,
							polynomial_encoding.RingTupleDef.Inst[A]().At(MRing, b.TermAs[Nat]("n + 1"), x),
							nat_order.LessThanSucIffLessEq.At(v, n),
							nat_arith.Add1.At(n)))
				}))
			nonzero := a.Have(
				"Xᵢ does not vanish at x",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < 1",
					},
					Conclusion: "polynomial_value(field_ring(M), polynomial_algebra_var(field_ring(M), i), x) ≠ M.zero",
				},
				By(solvedInM, field.FieldRingDef.At(M), system))
			zerosM := a.Have(
				"and the forms do",
				"∀j:num. j < r ⇒ polynomial_value(field_ring(M), P(j), x) = M.zero",
				By(solvedInM, field.FieldRingDef.At(M), system))
			coordinate := a.Have(
				"Xᵢ takes the value x(i) at x",
				"polynomial_value(field_ring(M), polynomial_algebra_var(field_ring(M), i), x) = x(i)",
				By(
					ring,
					iBelow,
					inM.At(i),
					field.FieldRingDef.At(M),
					ring_homomorphism.RingHomIdentity.Read(ring),
					polynomial_encoding.PolynomialValueDef.At(
						MRing, a.TermAs[polynomial]("polynomial_algebra_var(field_ring(M), i)"), x),
					polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(
						MRing, MRing, a.TermAs[Fun[A, A]]("λa:A. a"), x, i)))
			inequationIndex := a.Have(
				"the inequation Xᵢ ≠ 0 is the one at index 0",
				"0 < 1",
				ByArith())
			atI := a.Have(
				"so x(i) is not zero",
				"x(i) ≠ M.zero",
				By(coordinate, inequationIndex, nonzero.At(a.TermAs[Nat]("0"))))
			a.Show(
				"x is a common zero in M with x(i) ≠ 0",
				By(Normalized, inM, iBelow, atI, zerosM))
		}),
})}
