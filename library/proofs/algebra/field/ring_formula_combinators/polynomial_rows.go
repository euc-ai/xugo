package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

type coefficientExpression = Fun[Nat, IntegerPolynomial]

// QuantifiedPolynomialRows converts finitely many univariate polynomial
// equations w_i = Σ_g u_g T_gi + q v_i into a field formula. Coefficients
// are integer polynomial expressions in the free and quantified slots.
var QuantifiedPolynomialRows = quantifiedPolynomialRowsThm{family.Add(registry.ProofEntry{
	Name: "QuantifiedPolynomialRows", Key: "prop_2d253353cdcfd4cd", Build: family.Theorem(
		Statement{
			Abbrev: Abbrev{
				{Name: "B", Text: "polynomial_ring(«parameterRing»(𝕌))"},
				{Name: "PF", Text: "polynomial_ring(field_ring(F))"},
				{Name: "row", Text: "λi:num. module_sum(«B».add,«B».zero,G,λg:B. «B».mul(u(g),T(g,i)))"},
				{Name: "H", Text: "λi:num. «B».sub(w(i),«B».add(«row»(i),«B».mul(q,v(i))))"},
				{Name: "eq", Text: "λτ:(num→A). λi:num. " +
					"    «specialized»(field_ring(F),τ,w(i))=«PF».add( " +
					"        module_sum(«PF».add,«PF».zero,G,λg:B. «PF».mul(«specialized»(field_ring(F),τ,u(g)),«specialized»(field_ring(F),τ,T(g,i)))),«PF».mul( " +
					"            «specialized»(field_ring(F),τ,q),«specialized»(field_ring(F),τ,v(i))))"},
			},
			Binders: "∀F:field_on(A). " +
				"∀s n r:num. " +
				"∀G:set(B). " +
				"∀T:(B→num→num→(num→num)→int). " +
				"∀u:(B→num→(num→num)→int). " +
				"∀w v:(num→num→(num→num)→int). " +
				"∀q:(num→(num→num)→int).",
			Hypotheses: []string{
				"finite(G)",
				"q∈«B».carrier",
				"∀g:B. g∈G ⇒ u(g)∈«B».carrier",
				"∀i:num. i<r ⇒ w(i)∈«B».carrier ∧ v(i)∈«B».carrier",
				"∀g:B. ∀i:num. g∈G ∧ i<r ⇒ T(g,i)∈«B».carrier",
			},
			Conclusion: "∃φ:fo_formula((num→num)→int). " +
				"    polynomial_formula_wf(φ) ∧ " +
				"    (∀ρ:(num→A). " +
				"        fo_env_ok(F.carrier,𝕌,ρ) ⇒ " +
				"        (ring_formula_eval(F,ρ,φ) ⇔ " +
				"            ∃x:(num→A). " +
				"                (∀j:num. j<n ⇒ x(j)∈F.carrier) ∧ " +
				"                (∀i:num. i<r ⇒ «eq»(fo_update_range(ρ,s,n,x),i))))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			s, n, r *Expr[Nat],
			G *Expr[Set[B]],
			T *Arrow2[B, Nat, coefficientExpression],
			u *Arrow[B, coefficientExpression],
			w, v *Arrow[Nat, coefficientExpression],
			q *Expr[coefficientExpression],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"there are finitely many columns",
				"the modulus is polynomial",
				"the column weights are polynomial",
				"the target and additional coordinates are polynomial",
				"the matrix entries are polynomial")
			univ := a.TermAs[Set[Nat]]("𝕌")
			Z := a.TermAs[module_record.RingOps[IntegerPolynomial]]("«parameterRing»(𝕌)")
			Bpol := a.TermAs[module_record.RingOps[coefficientExpression]]("«B»")
			FF := a.TermAs[field.FieldOps[A]]("F")
			R := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
			P := a.TermAs[module_record.RingOps[Fun[Nat, A]]]("«PF»")
			carrier := a.TermAs[Set[A]]("F.carrier")
			zr := polynomial_formula.ParameterRingCommutative.At(univ)
			br := a.Have(
				"univariate polynomials in the parameter expressions form a ring",
				"comm_ring_on(«B»)",
				By(zr, polynomial.PolynomialRingOn.At(Z)))
			product := a.Have(
				"products of symbolic polynomials stay in the ring",
				"∀b c:(num→(num→num)→int). b∈«B».carrier ∧ c∈«B».carrier ⇒ «B».mul(b,c)∈«B».carrier",
				By(br, comm_ring.MulIn.AsFact().At(Bpol)))
			add := a.Have(
				"the row sums use the finite additive monoid",
				"comm_monoid_on(«B».carrier,«B».add,«B».zero)",
				By(br, comm_ring.AddMonoidOn.At(Bpol)))
			rangeTerms := a.Have(
				"all row summands are symbolic polynomials",
				"∀i:num. ∀g:B. i<r ∧ g∈G ⇒ «B».mul(u(g),T(g,i))∈«B».carrier",
				By(h[2], h[4], product))
			rows := a.Have(
				"all the row sums are polynomials",
				"∀i:num. i<r ⇒ «row»(i)∈«B».carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					in := b.Assume()
					summands := b.TermAs[Fun[B, coefficientExpression]]("λg:B. «B».mul(u(g),T(g,i))")
					b.Show(
						"fold the row in the additive monoid",
						By(
							add,
							h[0],
							in,
							rangeTerms.At(i),
							finite_sum.ModuleSumIn.At(
								b.TermAs[Set[coefficientExpression]]("«B».carrier"),
								b.TermAs[Op[coefficientExpression]]("«B».add"),
								b.TermAs[coefficientExpression]("«B».zero"),
								G,
								summands)))
				}))
			rhs := a.Have(
				"the extra term and the complete right-hand side are polynomials",
				"∀i:num. i<r ⇒ «B».mul(q,v(i))∈«B».carrier ∧ «B».add(«row»(i),«B».mul(q,v(i)))∈«B».carrier",
				By(h[1], h[3], product, rows, br, comm_ring.AddIn.AsFact().At(Bpol)))
			residuals := a.Have(
				"every row difference is a polynomial",
				"∀i:num. i<r ⇒ «H»(i)∈«B».carrier",
				By(h[3], rhs, br, comm_ring.SubIn.AsFact().At(Bpol)))
			z0 := a.TermAs[IntegerPolynomial]("«parameterRing»(𝕌).zero")
			zc := a.TermAs[Set[IntegerPolynomial]]("«parameterRing»(𝕌).carrier")
			poly := a.Have(
				"the row differences have finitely many nonzero coefficient expressions",
				"∀i:num. i<r ⇒ polynomial_over(«parameterRing»(𝕌).zero,«parameterRing»(𝕌).carrier,«H»(i))",
				By(residuals, polynomial.PolynomialRingDef))
			atoms := a.Have(
				"every row coefficient is an integer polynomial",
				"∀i j:num. i<r ⇒ integer_polynomial(«H»(i,j))",
				By(
					poly,
					polynomial.PolynomialOverDef,
					polynomial_formula.IntegerPolynomialDef,
					module_record.RestrictRingDef))
			mDef := a.Let(
				"m",
				a.Term("suc(nat_sum({i:num | i<r},λi:num. polynomial_degree(«parameterRing»(𝕌).zero,«H»(i))))"))
			m := a.TermAs[Nat]("m")
			deg := a.TermAs[Fun[Nat, Nat]]("λi:num. polynomial_degree(«parameterRing»(𝕌).zero,«H»(i))")
			indices := a.TermAs[Set[Nat]]("{i:num | i<r}")
			cutoff := a.Have(
				"one finite cutoff bounds every row difference",
				"∀i:num. i<r ⇒ vec⟨m⟩(«parameterRing»(𝕌).zero,«H»(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					in := b.Assume()
					p := b.TermAs[coefficientExpression]("«H»(i)")
					term := b.Have(
						"a row degree is at most the sum of the row degrees",
						"polynomial_degree(«parameterRing»(𝕌).zero,«H»(i))≤nat_sum( "+
							"    {i:num|i<r},λi:num. polynomial_degree(«parameterRing»(𝕌).zero,«H»(i)))",
						BySets(Normalized, in, num_segment.FiniteBelowStrict.At(r), nat_sum.TermLeSum.At(deg, indices, i)))
					grows := b.Have(
						"the successor of this degree fits under the cutoff",
						"suc(polynomial_degree(«parameterRing»(𝕌).zero,«H»(i)))≤m",
						ByArith(term, mDef))
					b.Show(
						"a polynomial vanishes past its degree",
						By(
							in,
							poly.At(i),
							grows,
							polynomial.DegreeVec.At(z0, zc, p),
							vec_space.VecMono.At(
								z0, b.TermAs[Nat]("suc(polynomial_degree(«parameterRing»(𝕌).zero,«H»(i)))"), m, p)))
				}))
			H := a.TermAs[Fun[Nat, coefficientExpression]]("«H»")
			phi, system := a.ObtainAs[first_order.Formula[IntegerPolynomial]](
				"quantify the coefficients of these finitely many zero tests",
				"∃φ:fo_formula((num→num)→int). "+
					"    polynomial_formula_wf(φ) ∧ "+
					"    (∀ρ:(num→A). "+
					"        ring_formula_eval(F,ρ,φ) ⇔ "+
					"        ∃x:(num→A). "+
					"            (∀j:num. j<n ⇒ x(j)∈F.carrier) ∧ "+
					"            (∀i j:num. "+
					"                i<r ∧ j<m ⇒ "+
					"                integer_polynomial_eval(field_ring(F),fo_update_range(ρ,s,n,x),«H»(i,j))=F.zero))",
				By(atoms, At(quantifiedCoefficientEquations, FF, s, n, r, m, H)))
			specializes := symbolicRowSpecialization(a, F, G, q, h, rangeTerms, rows, rhs, R, P, Z, Bpol)
			tests := a.Have(
				"vanishing of the finitely many coefficient values detects precisely the specialized equations",
				Statement{
					Binders: "∀τ:(num → A).",
					Hypotheses: []string{
						"fo_env_ok(F.carrier, 𝕌, τ)",
					},
					Conclusion: "(∀i j:num. " +
						"    i < r ∧ j < m ⇒ integer_polynomial_eval(field_ring(F), τ, «H»(i, j)) = F.zero) ⇔ " +
						"∀i:num. i < r ⇒ «eq»(τ, i)",
				},
				Derive(func(b *Argument) {
					tau := b.FixAs[Fun[Nat, A]]("τ")
					env := b.Assume()
					eval := b.TermAs[Fun[IntegerPolynomial, A]](
						"λz:((num→num)→int). integer_polynomial_eval(field_ring(F),τ,z)")
					hom := b.Have(
						"specialization is a homomorphism on coefficient expressions",
						"ring_homomorphism( "+
							"    «parameterRing»(𝕌),field_ring(F),λz:((num→num)→int). integer_polynomial_eval(field_ring(F),τ,z))",
						By(
							env,
							field.RingOn.Read(F),
							polynomial_formula.IntegerPolynomialEvalHom.At(R, univ, tau),
							field.FieldRingDef))
					zero := b.Have(
						"the zero coefficient specializes to zero",
						"integer_polynomial_eval(field_ring(F),τ,«parameterRing»(𝕌).zero)=F.zero",
						By(hom, ring_homomorphism.MapZero.At(Z, R, eval), field.FieldRingDef))
					all := b.Have(
						"after the cutoff every coefficient value is zero",
						"∀i j:num. i<r ∧ m≤j ⇒ integer_polynomial_eval(field_ring(F),τ,«H»(i,j))=F.zero",
						By(cutoff, zero, vec_space.VecDef))
					zeroInputs := b.Have(
						"every coefficient of the field zero polynomial is zero",
						"∀j:num. «PF».zero(j)=F.zero",
						b.ForEach(func(j *Expr[Nat]) Action {
							return By(
								polynomial.PolynomialRingDef.At(R),
								field.FieldRingDef.At(FF),
								vec_space.VecZeroDef.At(b.TermAs[A]("F.zero"), j))
						}))
					detected := b.Have(
						"testing up to the cutoff is testing the whole coefficient sequence",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < r",
							},
							Conclusion: "(∀j:num. j < m ⇒ integer_polynomial_eval(field_ring(F), τ, «H»(i, j)) = F.zero) ⇔ " +
								"«specialized»(field_ring(F),τ, «H»(i)) = «PF».zero",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							active := c.Assume()
							c.Iff()
							c.Forward(
								"extend the coefficient test past the cutoff",
								func(d *Argument, below Fact) {
									d.Show(
										"the coefficients agree in every degree",
										Funext(),
										Derive(func(z *Argument) {
											j := z.FixAs[Nat]("j")
											z.Cases(z.Term("j<m"))
											z.When(
												"the index is below the cutoff",
												func(b *Argument, lt Fact) {
													b.Show(
														"use the finite list of tests",
														By(below.At(j), lt, zeroInputs.At(j)))
												})
											z.Otherwise(
												"the index is at or beyond the cutoff",
												func(b *Argument, nlt Fact) {
													past := b.Have(
														"the cutoff has been reached",
														"m≤j",
														ByArith(nlt))
													b.Show(
														"use polynomial padding",
														By(active, past, all.At(i, j), zeroInputs.At(j)))
												})
										}))
								})
							c.Backward(
								"the zero sequence has zero entries",
								func(d *Argument, equal Fact) {
									d.Show(
										"read the zero polynomial at any index below the cutoff",
										d.ForEach(func(j *Expr[Nat]) Action { return By(equal, zeroInputs.At(j)) }))
								})
						}))
					rowTest := b.Have(
						"each row equation is equivalent to the finite list of its coefficient tests",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < r",
							},
							Conclusion: "(∀j:num. j < m ⇒ integer_polynomial_eval(field_ring(F), τ, «H»(i, j)) = F.zero) ⇔ " +
								"«eq»(τ, i)",
						},
						b.ForEach(func(i *Expr[Nat]) Action { return By(env, detected.At(i), specializes.At(tau)) }))
					b.Iff()
					b.Forward(
						"impose the coefficient tests of each fixed row",
						func(c *Argument, allTests Fact) {
							c.Show(
								"obtain each row equation",
								Derive(func(z *Argument) {
									i := z.FixAs[Nat]("i")
									active := z.Assume()
									coefs := z.Have(
										"all coefficients in this row vanish",
										"∀j:num. j<m ⇒ integer_polynomial_eval(field_ring(F),τ,«H»(i,j))=F.zero",
										z.ForEach(func(j *Expr[Nat]) Action { return By(active, allTests.At(i, j)) }))
									z.Show(
										"the finite list detects this row equation",
										By(active, coefs, rowTest.At(i)))
								}))
						})
					b.Backward(
						"read the coefficients of each valid row equation",
						func(c *Argument, equations Fact) {
							c.Show(
								"test any coefficient in the rectangle",
								Derive(func(z *Argument) {
									i := z.FixAs[Nat]("i")
									j := z.FixAs[Nat]("j")
									rectangle := z.Assume()
									coefs := z.Have(
										"the chosen row passes its coefficient tests",
										"∀j:num. j<m ⇒ integer_polynomial_eval(field_ring(F),τ,«H»(i,j))=F.zero",
										By(rectangle, equations.At(i), rowTest.At(i)))
									z.Show(
										"read the coefficient at this index",
										By(rectangle, coefs.At(j)))
								}))
						})
				}))
			const carrierValues = "(∀j:num. j<n ⇒ x(j)∈F.carrier)"
			const coefficientTests = "(∀i j:num. i<r ∧ j<m ⇒ " +
				"integer_polynomial_eval(field_ring(F),fo_update_range(ρ,s,n,x),«H»(i,j))=F.zero)"
			const finalRows = "(∀i:num. i<r ⇒ «eq»(fo_update_range(ρ,s,n,x),i))"
			semantic := a.Have(
				"the compiled formula tests all the specialized rows",
				"∀ρ:(num→A). fo_env_ok(F.carrier,𝕌,ρ) ⇒ (ring_formula_eval(F,ρ,φ) ⇔ ∃x:(num→A). "+carrierValues+" ∧ "+finalRows+")",
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					ok := b.Assume()
					iff := b.Have(
						"the formula reads the coefficient equations at this environment",
						"ring_formula_eval(F,ρ,φ) ⇔ ∃x:(num→A). "+carrierValues+" ∧ "+coefficientTests,
						By(system))
					b.Iff()
					b.Forward(
						"extract a tuple satisfying the coefficient formula",
						func(c *Argument, holds Fact) {
							x, data := c.ObtainAs[Fun[Nat, A]](
								"take a tuple from the coefficient tests",
								"∃x:(num→A). "+carrierValues+" ∧ "+coefficientTests,
								By(holds, iff))
							env := c.Have(
								"this tuple preserves the environment condition",
								"fo_env_ok(F.carrier,𝕌,fo_update_range(ρ,s,n,x))",
								By(ok, data, first_order.UpdateRangeEnvironment.At(carrier, rho, s, n, x)))
							c.Show(
								"the same tuple satisfies the specialized rows",
								Witness(x),
								By(env, data, tests.At(c.TermAs[Fun[Nat, A]]("fo_update_range(ρ,s,n,x)"))))
						})
					b.Backward(
						"use a tuple from the specialized row equations",
						func(c *Argument, sol Fact) {
							x, data := c.UnpackAs[Fun[Nat, A]](sol, "x")
							env := c.Have(
								"this tuple gives a valid updated environment",
								"fo_env_ok(F.carrier,𝕌,fo_update_range(ρ,s,n,x))",
								By(ok, data, first_order.UpdateRangeEnvironment.At(carrier, rho, s, n, x)))
							witness := c.Have(
								"the same tuple passes the coefficient tests",
								"∃x:(num→A). "+carrierValues+" ∧ "+coefficientTests,
								Witness(x),
								By(env, data, tests.At(c.TermAs[Fun[Nat, A]]("fo_update_range(ρ,s,n,x)"))))
							c.Show(
								"the quantified coefficient formula holds",
								By(witness, iff))
						})
				}))
			a.Show(
				"use the compiled coefficient formula",
				Witness(phi),
				By(system, semantic))
		}),
})}

// symbolicRowSpecialization evaluates a polynomial identity coefficientwise.
// A coefficient-ring homomorphism induces a polynomial-ring homomorphism,
// which commutes with the finite sum and the additional product.
func symbolicRowSpecialization(
	a *Argument,
	F field.FieldFact[on.F],
	G *Expr[Set[B]],
	q *Expr[coefficientExpression],
	h []Fact,
	rangeTerms, rows, rhs Fact,
	R *Expr[module_record.RingOps[A]],
	P *Expr[module_record.RingOps[Fun[Nat, A]]],
	Z *Expr[module_record.RingOps[IntegerPolynomial]],
	Bpol *Expr[module_record.RingOps[coefficientExpression]],
) Fact {
	return a.Have(
		"specialization sends every symbolic residual to its field row difference",
		"∀τ:(num→A). "+
			"    fo_env_ok(F.carrier,𝕌,τ) ⇒ "+
			"    ∀i:num. i<r ⇒ («specialized»(field_ring(F),τ,«H»(i))=«PF».zero ⇔ «eq»(τ,i))",
		Derive(func(b *Argument) {
			tau := b.FixAs[Fun[Nat, A]]("τ")
			env := b.Assume()
			ev := b.TermAs[Fun[IntegerPolynomial, A]](
				"λz:((num→num)→int). integer_polynomial_eval(field_ring(F),τ,z)")
			evPoly := b.TermAs[Fun[coefficientExpression, Fun[Nat, A]]]("«specialized»(field_ring(F),τ)")
			eval := b.Have(
				"evaluation is a homomorphism on the symbolic coefficients",
				"ring_homomorphism( "+
					"    «parameterRing»(𝕌),field_ring(F),λz:((num→num)→int). integer_polynomial_eval(field_ring(F),τ,z))",
				By(
					env,
					field.RingOn.Read(F),
					polynomial_formula.IntegerPolynomialEvalHom.At(R, b.TermAs[Set[Nat]]("𝕌"), tau),
					field.FieldRingDef))
			hom := b.Have(
				"coefficientwise evaluation is a polynomial-ring homomorphism",
				"ring_homomorphism(«B»,«PF»,«specialized»(field_ring(F),τ))",
				By(eval, polynomial_evaluation.CoefficientMapHomomorphism.At(Z, R, ev)))
			i := b.FixAs[Nat]("i")
			in := b.Assume()
			terms := b.TermAs[Fun[B, coefficientExpression]]("λg:B. «B».mul(u(g),T(g,i))")
			actual := b.TermAs[Fun[B, Fun[Nat, A]]](
				"λg:B. «PF».mul(«specialized»(field_ring(F),τ,u(g)),«specialized»(field_ring(F),τ,T(g,i)))")
			mapped := b.TermAs[Fun[B, Fun[Nat, A]]]("λg:B. «specialized»(field_ring(F),τ,«B».mul(u(g),T(g,i)))")
			keeps := b.Have(
				"the coefficient map preserves every matrix entry product",
				Statement{
					Binders: "∀g:B.",
					Hypotheses: []string{
						"g ∈ G",
					},
					Conclusion: "«specialized»(field_ring(F), τ, «B».mul(u(g), T(g, i))) = " +
						"«PF».mul(«specialized»(field_ring(F), τ, u(g)), «specialized»(field_ring(F), τ, T(g, i)))",
				},
				b.ForEach(func(g *Expr[B]) Action {
					return By(hom, h[2].At(g), in, h[4].At(g, i), ring_homomorphism.MapMul.AsFact().At(Bpol, P, evPoly))
				}))
			row := b.Have(
				"the symbolic row specializes to the sum of actual field polynomial products",
				"«specialized»(field_ring(F),τ,«row»(i))=module_sum( "+
					"    «PF».add,«PF».zero,G,λg:B. «PF».mul(«specialized»(field_ring(F),τ,u(g)),«specialized»(field_ring(F),τ,T(g,i))))",
				By(
					hom,
					h[0],
					in,
					rangeTerms.At(i),
					keeps,
					ring_homomorphism.MapSum.At(Bpol, P, evPoly, G, terms),
					finite_sum.ModuleSumCongruence.At(
						b.TermAs[Op[Fun[Nat, A]]]("«PF».add"), b.TermAs[Fun[Nat, A]]("«PF».zero"), G, mapped, actual)))
			vi := b.TermAs[coefficientExpression]("v(i)")
			wi := b.TermAs[coefficientExpression]("w(i)")
			rowI := b.TermAs[coefficientExpression]("«row»(i)")
			qv := b.TermAs[coefficientExpression]("«B».mul(q,v(i))")
			right := b.TermAs[coefficientExpression]("«B».add(«row»(i),«B».mul(q,v(i)))")
			qprod := b.Have(
				"the additional product specializes termwise",
				"«specialized»(field_ring(F),τ,«B».mul(q,v(i)))=«PF».mul( "+
					"    «specialized»(field_ring(F),τ,q),«specialized»(field_ring(F),τ,v(i)))",
				By(hom, in, h[1], h[3].At(i), ring_homomorphism.MapMul.At(Bpol, P, evPoly, q, vi)))
			plus := b.Have(
				"the two right-hand terms specialize additively",
				"«specialized»(field_ring(F),τ,«B».add(«row»(i),«B».mul(q,v(i))))=«PF».add( "+
					"    «specialized»(field_ring(F),τ,«row»(i)),«specialized»(field_ring(F), τ,«B».mul(q,v(i))))",
				By(in, rows.At(i), rhs.At(i), hom, ring_homomorphism.MapAdd.At(Bpol, P, evPoly, rowI, qv)))
			minus := b.Have(
				"the specialized residual is the difference of the two specialized sides",
				"«specialized»(field_ring(F),τ,«H»(i))=«PF».sub( "+
					"    «specialized»(field_ring(F),τ,w(i)),«specialized»(field_ring(F),τ,«B».add(«row»(i),«B».mul( "+
					"                q,v(i)))))",
				By(in, h[3].At(i), rhs.At(i), hom, ring_homomorphism.MapSub.At(Bpol, P, evPoly, wi, right)))
			values := b.Have(
				"the images of both sides belong to the polynomial ring",
				"«specialized»(field_ring(F),τ,w(i))∈«PF».carrier ∧ "+
					"«specialized»(field_ring(F),τ,«B».add(«row»(i),«B».mul(q,v(i))))∈«PF».carrier",
				By(in, h[3].At(i), rhs.At(i), hom, ring_homomorphism.MapIn.AsFact().At(Bpol, P, evPoly)))
			diff := b.Have(
				"the difference vanishes exactly when the two sides agree",
				"«PF».sub(«specialized»(field_ring(F),τ,w(i)),«specialized»(field_ring(F),τ,«B».add(«row»(i),«B».mul(q,v(i)))))=«PF».zero ⇔ "+
					"«specialized»(field_ring(F),τ,w(i))=«specialized»(field_ring(F),τ,«B».add(«row»(i),«B».mul(q,v( "+
					"                i))))",
				ByArith(polynomial.PolynomialRingOn.Read(field.RingOn.Read(F)), values))
			b.Show(
				"rewrite both sides using the evaluated products and sum",
				By(row, qprod, plus, minus, diff))
		}))
}
